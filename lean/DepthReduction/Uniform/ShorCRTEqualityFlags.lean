module

public import DepthReduction.Uniform.ShorRawCRTArm
public import DepthReduction.Uniform.ShorCountingReadout
public import DepthReduction.Uniform.ShorResidueSite

/-! # Phase-one equality flags for a short CRT address -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityFlags

open Circuit NativeBank ShorUniform Exact.DyadicCatalysis Exact.SmallArithmetic
open Exact.PlacedReversibleRows
open Exact.VasconcelosWideCircuit (relabel_basis)
open ShorResidueSource (residuePlaced_basis residueScatter_basis)
open Manuscript.Pair (placeProg placeProg_depth)

set_option backward.isDefEq.respectTransparency false

abbrev Address (n : ℕ) := Fin n
abbrev Candidate (n : ℕ) := Fin (2^n)
abbrev Data (n : ℕ) := Address n ⊕ Candidate n
abbrev RowInput (n : ℕ) := Candidate n × Fin (n+1)
abbrev RowWork (n : ℕ) := Fin (ShorCountingReadout.nodes (ShorCountingReadout.height n))
abbrev Scratch (n : ℕ) := RowInput n ⊕ (Candidate n × RowWork n)
abbrev Wires (n : ℕ) := Data n ⊕ Scratch n
abbrev Local (n : ℕ) := (Fin (n+1) ⊕ Unit) ⊕ RowWork n

def padded {n : ℕ} (x : Address n → Bool) (j : Fin (n+1)) : Bool :=
  if h : j.val<n then x ⟨j.val,h⟩ else false

def pattern {n : ℕ} (v : Candidate n) (j : Fin (n+1)) : Bool :=
  if j.val<n then v.val.testBit j.val else false

def copyOrigin {n : ℕ} (j : RowInput n) : Option (Address n) :=
  if h : j.2.val<n then some ⟨j.2.val,h⟩ else none

def copyPorts (n : ℕ) : Address n ⊕ RowInput n ↪ Wires n where
  toFun := Sum.elim (fun i => .inl (.inl i)) (fun j => .inr (.inl j))
  inj' := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))

noncomputable def copy (n : ℕ) : Program (Wires n) :=
  placeProg (copyPorts n) [Scatter.layer copyOrigin]

def maskPorts (n : ℕ) : Fin ((2^n)*(n+1)) ↪ Wires n where
  toFun := fun j => .inr (.inl (finProdFinEquiv.symm j))
  inj' := fun _ _ h => finProdFinEquiv.symm.injective (Sum.inl.inj (Sum.inr.inj h))

def maskBits (n : ℕ) (j : Fin ((2^n)*(n+1))) : Bool :=
  let v : RowInput n := finProdFinEquiv.symm j
  pattern v.1 v.2

noncomputable def mask (n : ℕ) : Program (Wires n) :=
  placeProg (maskPorts n) (NativePauli.program (maskBits n) (fun _ => false))

def centerPorts (n : ℕ) : (Σ _ : Candidate n, Local n) ↪ Wires n where
  toFun
    | ⟨v,.inl (.inl j)⟩ => .inr (.inl (v,j))
    | ⟨v,.inl (.inr _)⟩ => .inl (.inr v)
    | ⟨v,.inr j⟩ => .inr (.inr (v,j))
  inj' := by
    rintro ⟨v,((j|j)|j)⟩ ⟨w,((k|k)|k)⟩ h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)); rfl
    · cases h
    · cases Sum.inr.inj h
    · cases h
    · have eq := Sum.inr.inj (Sum.inl.inj h); subst w; cases j; cases k; rfl
    · cases h
    · cases Sum.inr.inj h
    · cases h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h)); rfl

noncomputable def center (n : ℕ) : Program (Wires n) :=
  FamilyPreparation.program (fun _ : Candidate n => Local n) (centerPorts n) (List.finRange _)
    (List.nodup_finRange _) (fun _ => ShorCountingReadout.program n)

/-- Compute a bank of equality flags, with the original address wires and all
scratch preserved. The same schedule uncomputes the flags. -/
noncomputable def program (n : ℕ) : Program (Wires n) :=
  copy n ++ mask n ++ center n ++ mask n ++ copy n

def state {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (buf : RowInput n → Bool) : Wires n → Bool :=
  Sum.elim (Sum.elim x f) (Sum.elim buf (fun _ => false))

private theorem copy_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool) (u : RowInput n → Bool) :
    run (copy n) (basis (state x f u)) =
      basis (state x f (fun j => xor (u j) (padded x j.2))) := by
  unfold copy
  apply residuePlaced_basis
  · rw [residueScatter_basis]
    congr 1
    funext j
    rcases j with j|j
    · rfl
    · rcases j with ⟨i,j⟩
      by_cases h : j.val<n <;> simp [Scatter.copyWord,copyOrigin,padded,h,state,copyPorts,Function.comp_def]
  · intro j off
    rcases j with (j|j)|(j|j)
    · exact (off ⟨.inl j,rfl⟩).elim
    · rfl
    · exact (off ⟨.inr j,rfl⟩).elim
    · rfl

private theorem flip_basis {w : ℕ} (m u : Fin w → Bool) :
    run (NativePauli.program m (fun _ => false)) (basis u) =
      basis (fun i => xor (u i) (m i)) := by
  rw [NativePauli.exact_action]
  funext v
  have inv (z : Fin w → Bool) : PauliRigidity.shift m (PauliRigidity.shift m z) = z := by
    funext i
    simp [PauliRigidity.shift]
  have e : PauliRigidity.shift m v = u ↔ v = PauliRigidity.shift m u :=
    ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩
  have q : PauliRigidity.shift m u = fun i => xor (u i) (m i) := rfl
  simp [PauliRigidity.pauli,PauliRigidity.weight,Slots.phase,basis,e,q]

private theorem mask_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool) (u : RowInput n → Bool) :
    run (mask n) (basis (state x f u)) =
      basis (state x f (fun j => xor (u j) (pattern j.1 j.2))) := by
  unfold mask
  apply residuePlaced_basis
  · exact flip_basis _ _
  · intro j off
    rcases j with (j|j)|(j|j)
    · rfl
    · rfl
    · exact (off ⟨finProdFinEquiv j,by
        change Sum.inr (Sum.inl (finProdFinEquiv.symm (finProdFinEquiv j))) = _
        rw [Equiv.symm_apply_apply]⟩).elim
    · rfl

private theorem zero_basis (n : ℕ) (u : Fin (n+1) → Bool) (b : Bool) :
    run (ShorCountingReadout.program n) (basis (Sum.elim (Sum.elim u (fun _ : Unit => b)) (fun _ => false))) =
      basis (Sum.elim (Sum.elim u (fun _ : Unit => xor b (decide (∀ j, u j = false)))) (fun _ => false)) := by
  let l := Sum.elim u (fun _ : Unit => b)
  have action := ShorCountingReadout.program_exact n (basis l)
  rw [clean_basis,zeroExtend] at action
  have move : zeroTest (basis l) =
      basis (Sum.elim u (fun _ : Unit => xor b (decide (∀ j, u j = false)))) := by
    funext v
    have inv (z : Fin (n+1) ⊕ Unit → Bool) : zeroWord (zeroWord z) = z := by
      funext i
      rcases i with i|i
      · rfl
      · simp [zeroWord,toggleWord]
    have word : zeroWord l = Sum.elim u (fun _ : Unit => xor b (decide (∀ j, u j = false))) := by
      funext j
      rcases j with j|j <;> rfl
    have eq : zeroWord v = l ↔ v = zeroWord l :=
      ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩
    rw [← word]
    simp [zeroTest,basis,eq]
  rw [move,clean_basis,zeroExtend] at action
  exact action

private theorem center_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool) (u : RowInput n → Bool) :
    run (center n) (basis (state x f u)) =
      basis (state x (fun v => xor (f v) (decide (∀ j, u (v,j) = false))) u) := by
  unfold center
  apply Exact.PlacedReversibleRows.run_basis
  · intro v
    have st (z : Candidate n → Bool) :
        (fun j => state x z u (centerPorts n ⟨v,j⟩)) =
          Sum.elim (Sum.elim (fun j => u (v,j)) (fun _ : Unit => z v)) (fun _ => false) := by
      funext j
      rcases j with (j|j)|j <;> rfl
    rw [st,st]
    exact zero_basis _ _ _
  · intro j
    rcases j with ⟨j,h⟩
    rcases j with (j|j)|(j|j)
    · rfl
    · exfalso
      apply h
      -- Every row target appears in the placed family.
      have lift (is : List (Candidate n)) (mem : j ∈ is) :
          ∃ w : FamilyPreparation.Bundle (fun _ : Candidate n => Local n) is,
            FamilyPreparation.index (fun _ : Candidate n => Local n) is w = ⟨j,.inl (.inr ())⟩ := by
        induction is with
        | nil => simp at mem
        | cons i is ih =>
          rcases List.mem_cons.mp mem with rfl|mem
          · exact ⟨.inl (.inl (.inr ())),rfl⟩
          · obtain ⟨w,hw⟩ := ih mem
            exact ⟨.inr w,hw⟩
      obtain ⟨w,hw⟩ := lift (List.finRange _) (List.mem_finRange _)
      exact ⟨w,by change centerPorts n (FamilyPreparation.index _ _ w) = _; rw [hw]; rfl⟩
    · rfl
    · rfl

private theorem phase_match {n : ℕ} (x : Address n → Bool) (v : Candidate n) :
    (decide (∀ j, xor (padded x j) (pattern v j) = false)) =
      decide ((wordValue x).toNat = v.val) := by
  apply Bool.decide_congr
  rw [show (wordValue x).toNat = v.val ↔ wordValue x = BitVec.ofNat n v.val by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt v.isLt]]
  rw [← (wordEquiv n).injective.eq_iff,wordValue,Equiv.apply_symm_apply]
  change (∀ j, xor (padded x j) (pattern v j) = false) ↔ x = (wordEquiv n) (BitVec.ofNat n v.val)
  constructor
  · intro h
    funext k
    have t := h k.castSucc
    have s : k.val<n := k.isLt
    have e : x k = v.val.testBit k.val := by
      simp only [padded,pattern,Fin.val_castSucc,dite_eq_left s,ite_eq_left s] at t
      cases h₁ : x k <;> cases h₂ : v.val.testBit k.val <;> simp_all
    rw [e]
    change v.val.testBit k.val = (BitVec.ofNat n v.val).getLsbD k.val
    simp [k.isLt]
  · intro eq j
    by_cases h : j.val<n
    · have e := congrFun eq ⟨j.val,h⟩
      change x ⟨j.val,h⟩ = (BitVec.ofNat n v.val).getLsbD j.val at e
      rw [BitVec.getLsbD_ofNat] at e
      simp [padded,pattern,h,e]
    · simp [padded,pattern,h]

noncomputable def flag {n : ℕ} (x : Address n → Bool) (v : Candidate n) : Bool :=
  decide ((wordValue x).toNat = v.val)

noncomputable def move {n : ℕ} (x : Data n → Bool) : Data n → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun v => xor (x (.inr v)) (flag (x ∘ Sum.inl) v))

theorem move_involutive (n : ℕ) : Function.Involutive (move (n := n)) := by
  intro x
  funext j
  rcases j with j|j
  · rfl
  · let f := flag (x ∘ Sum.inl) j
    change xor (xor (x (.inr j)) f) f = x (.inr j)
    simp

/-- Every flag receives its own equality predicate, exactly and without a
phase, on a joint computational-basis state of the address and dirty flags. -/
theorem program_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool) :
    run (program n) (basis (state x f (fun _ => false))) =
      basis (state x (fun v => xor (f v) (flag x v)) (fun _ => false)) := by
  rw [program,run_append,run_append,run_append,run_append,
    copy_basis,mask_basis,center_basis,mask_basis,copy_basis]
  congr 2
  · funext v
    simp only [Bool.false_xor,flag,phase_match]
  · funext j
    simp

theorem program_clean {n : ℕ} (ψ : Ket (Data n)) :
    run (program n) (cleanInput (A := Scratch n) ψ) = cleanInput (ψ ∘ move) := by
  refine of_basis (program n) (move_involutive n).toPerm (fun x => ?_) ψ
  rw [clean_basis,clean_basis]
  have z (y : Data n → Bool) : zeroExtend (A := Scratch n) y =
      state (y ∘ Sum.inl) (y ∘ Sum.inr) (fun _ => false) := by
    funext j
    rcases j with (j|j)|(j|j) <;> rfl
  rw [z,z]
  change run (program n) (basis (state (x ∘ Sum.inl) (x ∘ Sum.inr) (fun _ => false))) = _
  rw [program_basis]
  rfl

theorem program_unprepare {n : ℕ} (ψ : Ket (Data n)) :
    run (program n ++ program n) (cleanInput (A := Scratch n) ψ) = cleanInput ψ := by
  rw [run_append,program_clean,program_clean]
  exact congrArg cleanInput (funext fun x => congrArg ψ (move_involutive n x))

theorem flag_oneHot {n : ℕ} (x : Address n → Bool) :
    flag x = fun v => decide (v = ⟨(wordValue x).toNat,(wordValue x).isLt⟩) := by
  funext v
  apply Bool.decide_congr
  exact ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩

theorem program_depth (n : ℕ) :
    depth (program n) ≤ 20*ShorCountingReadout.height n+29 := by
  have c : depth (copy n) = 1 := by rw [copy,placeProg_depth]; rfl
  have m : depth (mask n) = 6 := by rw [mask,placeProg_depth]; rfl
  have p : depth (center n) ≤ 20*ShorCountingReadout.height n+15 := by
    unfold center
    exact FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => (ShorCountingReadout.program_depth n).le)
  simp only [program,depth,List.length_append]
  change depth (copy n)+depth (mask n)+depth (center n)+depth (mask n)+depth (copy n) ≤ _
  omega

theorem program_width (n : ℕ) : Fintype.card (Wires n) ≤ n+2^n*(5*(n+1)) := by
  have each := ShorCountingReadout.program_width n
  simp only [Exact.SmallArithmetic.Logical,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at each
  simp only [Data,Address,Candidate,Scratch,RowInput,RowWork,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  calc
    _ = n+2^n*((n+1)+1+ShorCountingReadout.nodes (ShorCountingReadout.height n)) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ each) _

def width (n : ℕ) :=
  n+2^n+(2^n*(n+1)+2^n*ShorCountingReadout.nodes (ShorCountingReadout.height n))

/-- The order is address, flags, row-major comparison copies and row-major
private trees. This chart fixes the ports for the later truth-cell fanout. -/
def chart (n : ℕ) : Wires n ≃ Fin (width n) :=
  (Equiv.sumCongr finSumFinEquiv
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

theorem chart_address (n : ℕ) (i : Address n) : (chart n (.inl (.inl i))).val = i.val := rfl

theorem chart_flag (n : ℕ) (i : Candidate n) : (chart n (.inl (.inr i))).val = n+i.val := rfl

noncomputable def flatProgram (n : ℕ) : Program (Fin (width n)) :=
  (program n).map (Layer.rename (chart n).toEmbedding)

theorem flatProgram_clean {n : ℕ} (ψ : Ket (Data n)) :
    run (flatProgram n) (relabel (chart n) (cleanInput (A := Scratch n) ψ)) =
      relabel (chart n) (cleanInput (ψ ∘ move)) := by
  rw [flatProgram,rename_run,program_clean]

theorem flatProgram_unprepare {n : ℕ} (ψ : Ket (Data n)) :
    run (flatProgram n ++ flatProgram n) (relabel (chart n) (cleanInput (A := Scratch n) ψ)) =
      relabel (chart n) (cleanInput ψ) := by
  rw [run_append,flatProgram_clean,flatProgram_clean]
  exact congrArg (relabel (chart n) ∘ cleanInput) (funext fun x => congrArg ψ (move_involutive n x))

theorem flatProgram_depth (n : ℕ) : depth (flatProgram n) ≤ 20*ShorCountingReadout.height n+29 := by
  rw [flatProgram,depth,List.length_map]
  exact program_depth n

theorem flatWidth_bound (n : ℕ) :
    width n ≤ n+2^n*(5*(n+1)) := by
  have card := Fintype.card_congr (chart n)
  rw [Fintype.card_fin] at card
  rw [← card]
  exact program_width n

open ShorRawCRTArm

theorem sourceWidth_bound (src : Source) :
    width (addressWidth src) ≤ addressWidth src + 10*(src.crtBound+1)*(addressWidth src+1) := by
  apply (flatWidth_bound (addressWidth src)).trans
  have h := Nat.mul_le_mul_right (5*(addressWidth src+1)) (addressRows_bound src)
  exact Nat.add_le_add_left (h.trans_eq (by ring)) _

end DepthReduction.Uniform.ShorCRTEqualityFlags
