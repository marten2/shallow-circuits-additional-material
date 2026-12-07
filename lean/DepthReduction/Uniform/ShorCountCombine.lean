module

public import DepthReduction.Exact.WeightFlagDecoder

/-! # A fixed native XOR write for merging two one-hot counts

Each output counts, modulo two, the pairs of lit flags with the
required sum. On the one-hot subspace exactly one pair contributes.
Every term has two input literals and one Fourier target. The lists
have a fixed numeric order to support source-driven emission.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountCombine

open Circuit NativeBank
open Exact.WeightFlagDecoder (oneHot)

abbrev Inputs (a b : ℕ) := Fin (a+1) ⊕ Fin (b+1)
abbrev Result (a b : ℕ) := Fin (a+b+1)
abbrev Wires (a b : ℕ) := Inputs a b ⊕ Result a b

def sumIndex {a b : ℕ} (i : Fin (a+1)) (j : Fin (b+1)) : Result a b :=
  ⟨i.val+j.val,by have hi := i.isLt; have hj := j.isLt; omega⟩

def pairAt (a b : ℕ) (i : Fin ((a+1)*(b+1))) : Fin (a+1) × Fin (b+1) :=
  finProdFinEquiv.symm i

def pairs (a b : ℕ) : List (Fin (a+1) × Fin (b+1)) :=
  (List.finRange ((a+1)*(b+1))).map (pairAt a b)

theorem pairs_nodup (a b : ℕ) : (pairs a b).Nodup :=
  (List.nodup_finRange _).map finProdFinEquiv.symm.injective

theorem mem_pairs {a b : ℕ} (i : Fin (a+1)) (j : Fin (b+1)) : (i,j) ∈ pairs a b := by
  exact List.mem_map.mpr ⟨finProdFinEquiv (i,j),List.mem_finRange _,finProdFinEquiv.symm_apply_apply _⟩

def rows {a b : ℕ} (k : Result a b) : Bank.Poly (Inputs a b) :=
  ((pairs a b).filter fun ij => sumIndex ij.1 ij.2 == k).map fun ij =>
    [.inl ij.1,.inr ij.2]

theorem rows_degree {a b : ℕ} (k : Result a b) : Bank.degreeLE (rows k) 2 := by
  intro t ht
  obtain ⟨ij,_,rfl⟩ := List.mem_map.mp ht
  rfl

def countWord {a b : ℕ} (i : Fin (a+1)) (j : Fin (b+1)) : Inputs a b → Bool :=
  Sum.elim (oneHot i) (oneHot j)

private theorem pairEval {a b : ℕ} (ls : List (Fin (a+1) × Fin (b+1))) (nd : ls.Nodup)
    (i : Fin (a+1)) (j : Fin (b+1)) :
    Bank.eval (ls.map fun ij => [Sum.inl ij.1, Sum.inr ij.2]) (countWord i j) =
      decide ((i,j) ∈ ls) := by
  induction ls with
  | nil => rfl
  | cons q ls ih =>
    obtain ⟨x,y⟩ := q
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have one : ([Sum.inl x,Sum.inr y] : List (Inputs a b)).all (countWord i j) =
        decide ((x,y) = (i,j)) := by
      apply Bool.eq_iff_iff.mpr
      simp [countWord,oneHot,Prod.mk.injEq]
    change xor (([Sum.inl x,Sum.inr y] : List (Inputs a b)).all (countWord i j))
      (Bank.eval (ls.map _) (countWord i j)) = _
    rw [one,ih tail]
    by_cases h : (x,y) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [fresh]
    · simp only [h,decide_false,Bool.false_xor,List.mem_cons,Ne.symm h,false_or]

/-- A single input pair selects one exact output flag. -/
theorem rows_oneHot {a b : ℕ} (i : Fin (a+1)) (j : Fin (b+1)) :
    CoherentWrite.values (rows (a:=a) (b:=b)) (countWord i j) = oneHot (sumIndex i j) := by
  funext k
  unfold CoherentWrite.values rows
  rw [pairEval _ ((pairs_nodup a b).filter _) i j]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.mem_filter,mem_pairs i j,true_and,beq_iff_eq,oneHot]
  exact eq_comm

def orderedTargets (a b : ℕ) : List (Result a b) := List.finRange (a+b+1)

def bank (a b : ℕ) : Bank.Poly (Wires a b) := CoherentWrite.polynomial rows (orderedTargets a b)

theorem bank_degree (a b : ℕ) : Bank.degreeLE (bank a b) 3 :=
  CoherentWrite.write_degree rows 2 rows_degree (orderedTargets a b)

theorem bank_nonempty (a b : ℕ) : ∀ t ∈ bank a b, t ≠ [] := by
  intro t ht
  obtain ⟨r,hr,hm⟩ := List.mem_flatten.mp ht
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
  simp

def beginLayer (a b : ℕ) : Layer (Wires a b) :=
  CoherentWrite.boundary (orderedTargets a b) (List.nodup_finRange _)

def endLayer (a b : ℕ) : Layer (Wires a b) :=
  CoherentWrite.boundary (orderedTargets a b).reverse
    (List.nodup_reverse.mpr (List.nodup_finRange _))

noncomputable def program (a b : ℕ) : Program (Wires a b ⊕ Work (bank a b)) :=
  parallel [beginLayer a b] ([] : Program (Work (bank a b))) ++ compile (bank a b) ++
    parallel [endLayer a b] []

def move {a b : ℕ} : (Wires a b → Bool) → (Wires a b → Bool) :=
  CoherentWrite.move (CoherentWrite.values rows) (orderedTargets a b)

/-- The physical merge is an exact XOR write, with arbitrary dirty
targets and arbitrary entanglement. Only private compile work is zero. -/
theorem program_action (a b : ℕ) (ψ : Ket (Wires a b)) :
    run (program a b) (cleanInput ψ) = cleanInput (ψ ∘ move) := by
  simp only [program,run_append,logical_action,compile_exact,run_singleton,beginLayer,endLayer]
  apply congrArg cleanInput
  funext x
  have sign (φ : Ket (Wires a b)) : action (bank a b) φ =
      fun y => CoherentWrite.signs (CoherentWrite.values rows) (orderedTargets a b) y * φ y := by
    funext y
    exact congrArg (· * φ y) (CoherentWrite.eval_signs rows (orderedTargets a b) y)
  rw [sign]
  exact CoherentWrite.conjugate _ (orderedTargets a b) (List.nodup_finRange _) ψ x

theorem program_depth (a b : ℕ) : depth (program a b) ≤ 13 := by
  have d := compile_depth_cubic (bank a b) (bank_degree a b) (bank_nonempty a b)
  simp only [program,depth,List.length_append,parallel,List.length_cons,List.length_nil,
    List.map_nil] at *
  omega

theorem move_oneHot {a b : ℕ} (i : Fin (a+1)) (j : Fin (b+1)) (out : Result a b → Bool) :
    move (Sum.elim (countWord i j) out) =
      Sum.elim (countWord i j) (fun k => xor (out k) (oneHot (sumIndex i j) k)) := by
  funext q
  rcases q with q|q
  · rfl
  · have input : Sum.elim (countWord i j) out ∘ Sum.inl = countWord i j := rfl
    simp [move,CoherentWrite.move,input,rows_oneHot,orderedTargets]

theorem move_involutive {a b : ℕ} : Function.Involutive (move (a:=a) (b:=b)) := by
  intro x
  have same (y : Wires a b → Bool) : move y ∘ Sum.inl = y ∘ Sum.inl := rfl
  funext q
  rcases q with q|q
  · rfl
  · let f := CoherentWrite.values rows (x ∘ Sum.inl) q
    have update (y : Wires a b → Bool) : move y (.inr q) =
        xor (y (.inr q)) (CoherentWrite.values rows (y ∘ Sum.inl) q) := by
      simp [move,CoherentWrite.move,orderedTargets]
    rw [update,update,same]
    change xor (xor (x (.inr q)) f) f = x (.inr q)
    cases f <;> cases x (.inr q) <;> rfl

theorem program_basis (a b : ℕ) (x : Wires a b → Bool) :
    run (program a b) (cleanInput (basis x)) = cleanInput (basis (move x)) := by
  rw [program_action]
  apply congrArg cleanInput
  funext y
  have same : move y = x ↔ y = move x :=
    ⟨fun h => by rw [← h,move_involutive],fun h => by rw [h,move_involutive]⟩
  simp [basis,Function.comp_apply,same]

theorem bank_size_le (a b : ℕ) : (bank a b).length ≤ (a+b+1)*((a+1)*(b+1)) := by
  rw [bank,CoherentWrite.write_sites]
  have each (q : Result a b) : (rows q).length ≤ (a+1)*(b+1) := by
    rw [rows,List.length_map]
    exact (List.length_filter_le _ _).trans (by simp [pairs])
  have h := List.sum_le_sum (l := orderedTargets a b) (fun q _ => each q)
  simpa [orderedTargets] using h

theorem program_workspace (a b : ℕ) :
    Fintype.card (Work (bank a b)) ≤ (a+b+1)*((a+1)*(b+1))*7 :=
  (work_width _ 3 (bank_degree a b)).trans (Nat.mul_le_mul_right 7 (bank_size_le a b))

end DepthReduction.Uniform.ShorCountCombine
