module

public import DepthReduction.Uniform.ShorCountCombine

/-! # Balanced coherent one-hot counting

At level zero the two root wires store a one-bit count. A parent
computes its two children in parallel and then writes their sum. The
entire forward evaluation retains the input and both child states,
so a consumer can copy the root and reverse this schedule.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open Circuit NativeBank
open Exact.WeightFlagDecoder (oneHot)
open ShorCountCombine (countWord sumIndex)

def size : ℕ → ℕ
  | 0 => 1
  | d+1 => size d + size d

theorem size_pow (d : ℕ) : size d = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [size,ih,pow_succ,Nat.mul_two]

def Assignment : ℕ → Type
  | 0 => Bool
  | d+1 => Assignment d × Assignment d

def count : (d : ℕ) → Assignment d → Fin (size d+1)
  | 0, b => ⟨b.toNat,by cases b <;> decide⟩
  | d+1, x => sumIndex (count d x.1) (count d x.2)

def leafRows (k : Fin 2) : Bank.Poly Unit :=
  if k = 0 then [[],[()]] else [[()]]

noncomputable abbrev leafBank : Bank.Poly (Unit ⊕ Fin 2) :=
  CoherentWrite.polynomial leafRows CoherentWrite.controls

def Rest : ℕ → Type
  | 0 => Unit ⊕ Work leafBank
  | d+1 => ((Fin (size d+1) ⊕ Rest d) ⊕ (Fin (size d+1) ⊕ Rest d)) ⊕
    Work (ShorCountCombine.bank (size d) (size d))

abbrev Wires (d : ℕ) := Fin (size d+1) ⊕ Rest d

noncomputable instance restEq : (d : ℕ) → DecidableEq (Rest d)
  | 0 => inferInstanceAs (DecidableEq (Unit ⊕ Work leafBank))
  | d+1 => letI := restEq d
    inferInstanceAs (DecidableEq ((Wires d ⊕ Wires d) ⊕
      Work (ShorCountCombine.bank (size d) (size d))))

noncomputable instance restFinite : (d : ℕ) → Fintype (Rest d)
  | 0 => inferInstanceAs (Fintype (Unit ⊕ Work leafBank))
  | d+1 => letI := restFinite d
    inferInstanceAs (Fintype ((Wires d ⊕ Wires d) ⊕
      Work (ShorCountCombine.bank (size d) (size d))))

def leafChart : ((Unit ⊕ Fin 2) ⊕ Work leafBank) ≃ Wires 0 :=
  (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

abbrev NodeWork (d : ℕ) := Work (ShorCountCombine.bank (size d) (size d))
abbrev Node (d : ℕ) := ShorCountCombine.Wires (size d) (size d) ⊕ NodeWork d

def nodeChart (d : ℕ) : (Node d ⊕ (Rest d ⊕ Rest d)) ≃ Wires (d+1) where
  toFun
    | .inl (.inl (.inl (.inl q))) => .inr (.inl (.inl (.inl q)))
    | .inl (.inl (.inl (.inr q))) => .inr (.inl (.inr (.inl q)))
    | .inl (.inl (.inr q)) => .inl q
    | .inl (.inr q) => .inr (.inr q)
    | .inr (.inl q) => .inr (.inl (.inl (.inr q)))
    | .inr (.inr q) => .inr (.inl (.inr (.inr q)))
  invFun
    | .inl q => .inl (.inl (.inr q))
    | .inr (.inl (.inl (.inl q))) => .inl (.inl (.inl (.inl q)))
    | .inr (.inl (.inr (.inl q))) => .inl (.inl (.inl (.inr q)))
    | .inr (.inr q) => .inl (.inr q)
    | .inr (.inl (.inl (.inr q))) => .inr (.inl q)
    | .inr (.inl (.inr (.inr q))) => .inr (.inr q)
  left_inv := by rintro ((((a|b)|c)|z)|(u|v)) <;> rfl
  right_inv := by rintro (c|(((a|u)|(b|v))|z)) <;> rfl

noncomputable def leafProgram : Program (Wires 0) :=
  (CoherentWrite.compile leafRows).map (Layer.rename leafChart.toEmbedding)

noncomputable def nodeStage (d : ℕ) : Program (Wires (d+1)) :=
  (parallel (ShorCountCombine.program (size d) (size d)) ([] : Program (Rest d ⊕ Rest d))).map
    (Layer.rename (nodeChart d).toEmbedding)

noncomputable def children (d : ℕ) (p : Program (Wires d)) : Program (Wires (d+1)) :=
  parallel ([] : Program (Fin (size (d+1)+1)))
    (parallel (parallel p p) ([] : Program (NodeWork d)))

noncomputable def program : (d : ℕ) → Program (Wires d)
  | 0 => leafProgram
  | d+1 => children d (program d) ++ nodeStage d

def startWord : (d : ℕ) → Assignment d → Wires d → Bool
  | 0, b => Sum.elim (fun _ => false) (Sum.elim (fun _ => b) (fun _ => false))
  | d+1, x => Sum.elim (fun _ => false)
      (Sum.elim (Sum.elim (startWord d x.1) (startWord d x.2)) (fun _ => false))

def readyWord : (d : ℕ) → Assignment d → Wires d → Bool
  | 0, b => Sum.elim (oneHot (count 0 b)) (Sum.elim (fun _ => b) (fun _ => false))
  | d+1, x => Sum.elim (oneHot (count (d+1) x))
      (Sum.elim (Sum.elim (readyWord d x.1) (readyWord d x.2)) (fun _ => false))

theorem readyWord_root (d : ℕ) (x : Assignment d) (q : Fin (size d+1)) :
    readyWord d x (.inl q) = oneHot (count d x) q := by
  cases d <;> rfl

private theorem relabel_basis {A B : Type} (e : A ≃ B) (x : A → Bool) :
    relabel e (basis x) = basis (x ∘ e.symm) := by
  funext y
  have h : y ∘ e = x ↔ y = x ∘ e.symm :=
    ⟨fun he => by rw [← he]; simp [Function.comp_assoc],fun he => by rw [he]; simp [Function.comp_assoc]⟩
  unfold relabel basis
  split
  · rename_i m
    rw [ite_eq_left (h.mp m)]
  · rename_i m
    rw [ite_eq_right (mt h.mpr m)]

private theorem xor_write_basis {W A : Type} [Fintype A] [DecidableEq W] [DecidableEq A]
    (p : Program (W ⊕ A)) (f : (W → Bool) → W → Bool) (fInv : Function.Involutive f)
    (act : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ f)) (x : W → Bool) :
    run p (basis (Sum.elim x (fun _ => false))) = basis (Sum.elim (f x) (fun _ => false)) := by
  rw [tensor_basis,← clean_tensor,act,clean_tensor,tensor_basis]
  have changeBasis : basis x ∘ f = basis (f x) := by
    funext y
    have hit : f y = x ↔ y = f x :=
      ⟨fun e => by rw [← e,fInv],fun e => by rw [e,fInv]⟩
    simp only [basis,Function.comp_apply]
    split
    · rename_i m
      rw [ite_eq_left (hit.mp m)]
    · rename_i m
      rw [ite_eq_right (mt hit.mpr m)]
  rw [changeBasis]

private theorem leaf_basis (x : Bool) :
    run leafProgram (basis (startWord 0 x)) = basis (readyWord 0 x) := by
  let xs : Unit ⊕ Fin 2 → Bool := Sum.elim (fun _ => x) (fun _ => false)
  let f := CoherentWrite.move (CoherentWrite.values leafRows) CoherentWrite.controls
  have inv : Function.Involutive f := by
    intro y
    have source (z : Unit ⊕ Fin 2 → Bool) : f z ∘ Sum.inl = z ∘ Sum.inl := rfl
    funext q
    rcases q with q|q
    · rfl
    · let b := CoherentWrite.values leafRows (y ∘ Sum.inl) q
      have same (z : Unit ⊕ Fin 2 → Bool) : f z (.inr q) =
          xor (z (.inr q)) (CoherentWrite.values leafRows (z ∘ Sum.inl) q) := by
        simp [f,CoherentWrite.move,CoherentWrite.controls]
      rw [same,same,source]
      change xor (xor (y (.inr q)) b) b = _
      cases y (.inr q) <;> cases b <;> rfl
  have inWord : Sum.elim xs (fun _ : Work leafBank => false) ∘ leafChart.symm =
      startWord 0 x := by
    funext q
    rcases q with q | q | q <;> rfl
  have outWord : Sum.elim (f xs) (fun _ : Work leafBank => false) ∘ leafChart.symm =
      readyWord 0 x := by
    funext q
    rcases q with q | q | q
    · change Fin 2 at q
      change f xs (.inr q) = oneHot (count 0 x) q
      have h : f xs (.inr q) = Bank.eval (leafRows q) (fun _ => x) := by
        have mem : q ∈ (CoherentWrite.controls (B := Fin 2)) :=
          Finset.mem_toList.mpr (Finset.mem_univ q)
        have input : xs ∘ Sum.inl = (fun _ : Unit => x) := rfl
        have output : xs (.inr q) = false := rfl
        change xor (xs (.inr q))
          (if q ∈ CoherentWrite.controls then CoherentWrite.values leafRows (xs ∘ Sum.inl) q else false) = _
        rw [ite_eq_left mem,input,output,Bool.false_xor]
        rfl
      rw [h]
      fin_cases q <;> cases x <;> decide
    · rfl
    · rfl
  rw [← inWord,← relabel_basis,leafProgram,rename_run,
    xor_write_basis (CoherentWrite.compile leafRows) f inv (CoherentWrite.write_exact leafRows),
    relabel_basis,outWord]

private def childWord (d : ℕ) (x : Assignment (d+1)) : Wires (d+1) → Bool :=
  Sum.elim (fun _ => false)
    (Sum.elim (Sum.elim (readyWord d x.1) (readyWord d x.2)) (fun _ => false))

set_option backward.isDefEq.respectTransparency false in
private theorem children_basis (d : ℕ) (p : Program (Wires d))
    (act : ∀ x : Assignment d, run p (basis (startWord d x)) = basis (readyWord d x))
    (x : Assignment (d+1)) :
    run (children d p) (basis (startWord (d+1) x)) = basis (childWord d x) := by
  have shaped (left right : Wires d → Bool) :
      basis (Sum.elim (fun _ : Fin (size (d+1)+1) => false)
        (Sum.elim (Sum.elim left right) (fun _ : NodeWork d => false))) =
      tensor (basis (fun _ : Fin (size (d+1)+1) => false))
        (tensor (tensor (basis left) (basis right)) (basis (fun _ : NodeWork d => false))) := by
    rw [tensor_basis,tensor_basis,tensor_basis]
  rw [children,startWord,childWord,shaped,shaped]
  rw [parallel_run,parallel_run,parallel_run,run_nil,run_nil,act,act]

private theorem node_basis (d : ℕ) (x : Assignment (d+1)) :
    run (nodeStage d) (basis (childWord d x)) = basis (readyWord (d+1) x) := by
  let n := size d
  let l := count d x.1
  let r := count d x.2
  let logical : ShorCountCombine.Wires n n → Bool := Sum.elim (countWord l r) (fun _ => false)
  let rest : Rest d ⊕ Rest d → Bool :=
    Sum.elim (fun q => readyWord d x.1 (.inr q)) (fun q => readyWord d x.2 (.inr q))
  let before : Node d → Bool := Sum.elim logical (fun _ => false)
  let after : Node d → Bool := Sum.elim (ShorCountCombine.move logical) (fun _ => false)
  have inputPlacement : Sum.elim before rest ∘ (nodeChart d).symm = childWord d x := by
    funext q
    rcases q with (c|(((a|u)|(b|v))|z))
    · rfl
    · exact (readyWord_root d x.1 a).symm
    · rfl
    · exact (readyWord_root d x.2 b).symm
    · rfl
    · rfl
  have outputPlacement : Sum.elim after rest ∘ (nodeChart d).symm = readyWord (d+1) x := by
    have step : ShorCountCombine.move logical =
        Sum.elim (countWord l r) (oneHot (sumIndex l r)) := by
      simpa [logical] using ShorCountCombine.move_oneHot l r (fun _ => false)
    funext q
    dsimp only [after]
    rw [step]
    rcases q with (c|(((a|u)|(b|v))|z))
    · rfl
    · exact (readyWord_root d x.1 a).symm
    · rfl
    · exact (readyWord_root d x.2 b).symm
    · rfl
    · rfl
  rw [← inputPlacement,← relabel_basis,nodeStage,rename_run,tensor_basis,parallel_run,run_nil]
  have step : run (ShorCountCombine.program n n) (basis before) = basis after := by
    dsimp only [before,after]
    rw [tensor_basis,← clean_tensor,ShorCountCombine.program_basis,clean_tensor,tensor_basis]
  rw [step,← tensor_basis,relabel_basis,outputPlacement]

/-- Every basis word is counted coherently, with its data retained in
both the leaves and the internal count banks for reversal. -/
theorem program_basis (d : ℕ) (x : Assignment d) :
    run (program d) (basis (startWord d x)) = basis (readyWord d x) := by
  induction d with
  | zero => exact leaf_basis x
  | succ d ih =>
    rw [program,run_append,children_basis d _ ih,node_basis]

set_option backward.isDefEq.respectTransparency false in
theorem program_depth (d : ℕ) : depth (program d) ≤ 7+13*d := by
  induction d with
  | zero =>
    have bound : depth (CoherentWrite.compile leafRows) ≤ 7 := by
      apply CoherentWrite.depth_linear
      intro q
      by_cases h : q = 0 <;> simp [leafRows,h,Bank.degreeLE]
    simpa only [program,leafProgram,depth,List.length_map] using bound
  | succ d ih =>
    have dep : depth (nodeStage d) ≤ 13 := by
      have h := ShorCountCombine.program_depth (size d) (size d)
      have len : depth (nodeStage d) = depth (parallel (ShorCountCombine.program (size d) (size d))
          ([] : Program (Rest d ⊕ Rest d))) := List.length_map _
      rw [len,parallel_depth,show depth ([] : Program (Rest d ⊕ Rest d)) = 0 from rfl,max_zero]
      exact h
    have ch : depth (children d (program d)) = depth (program d) := by
      rw [children,parallel_depth,parallel_depth,parallel_depth,max_self]
      simp [depth]
    change depth (children d (program d) ++ nodeStage d) ≤ _
    rw [show depth (children d (program d) ++ nodeStage d) =
      depth (children d (program d)) + depth (nodeStage d) by simp [depth],ch]
    omega


private theorem size_pos (d : ℕ) : 0 < size d := by
  rw [size_pow]
  positivity

theorem workspace_le (d : ℕ) : Fintype.card (Wires d) ≤ 100*(size d)^4 := by
  induction d with
  | zero =>
    have each (q : Fin 2) : Bank.degreeLE (leafRows q) 1 := by
      by_cases h : q = 0 <;> simp [leafRows,h,Bank.degreeLE]
    have bankDegree : Bank.degreeLE leafBank 2 :=
      CoherentWrite.write_degree leafRows 1 each _
    have extent := work_width leafBank 2 bankDegree
    have len (q : Fin 2) : (leafRows q).length ≤ 2 := by by_cases h : q = 0 <;> simp [leafRows,h]
    have terms : leafBank.length ≤ 4 := by
      rw [CoherentWrite.write_sites]
      have h := List.sum_le_sum (l := CoherentWrite.controls (B := Fin 2)) (fun q _ => len q)
      simpa [CoherentWrite.controls] using h
    change Fintype.card (Fin 2 ⊕ (Unit ⊕ Work leafBank)) ≤ 100 * 1^4
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  | succ d ih =>
    let n := size d
    have nPos : 0 < n := size_pos d
    have nPow : n ≤ n^4 := Nat.le_self_pow (by decide) _
    have cube : n^3 ≤ n^4 := Nat.pow_le_pow_right nPos (by decide)
    have work := ShorCountCombine.program_workspace n n
    have workBound : Fintype.card (NodeWork d) ≤ 84*n^4 := by
      calc
        _ ≤ (n+n+1)*((n+1)*(n+1))*7 := work
        _ ≤ (3*n)*((2*n)*(2*n))*7 :=
          Nat.mul_le_mul_right 7 (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega) (by omega)))
        _ = 84*n^3 := by ring
        _ ≤ 84*n^4 := Nat.mul_le_mul_left 84 cube
    have flags : n+n+1 ≤ 3*n^4 := (show n+n+1 ≤ 3*n by omega).trans
      (Nat.mul_le_mul_left 3 nPow)
    change Fintype.card (Fin (n+n+1) ⊕ ((Wires d ⊕ Wires d) ⊕ NodeWork d)) ≤ 100*(n+n)^4
    simp only [Fintype.card_sum,Fintype.card_fin]
    have h : 100*(n+n)^4 = 1600*n^4 := by ring
    rw [h]
    change Fintype.card (Wires d) ≤ 100*n^4 at ih
    simp only [Fintype.card_sum,Fintype.card_fin] at ih
    omega

end DepthReduction.Uniform.ShorCountTree
