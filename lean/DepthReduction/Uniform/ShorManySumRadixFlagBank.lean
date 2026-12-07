module

public import DepthReduction.Exact.PlacedReversibleRows
public import DepthReduction.Exact.SuppliedCircuit

/-! # Exact clean disjoint row replacement on a numbered count frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagBank

open Circuit NativeBank
open Exact.PlacedReversibleRows (clean_basis zeroExtend of_basis_scaled)
open Exact.RadixNode (placedMove placedMove_on placedMove_off)

noncomputable section

variable {I B : Type} {L A : I → Type}
variable [Fintype I] [Fintype B] [DecidableEq B]
variable [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (A i)]

def wire (port : (Σ i, L i) ↪ B) : (Σ i, L i ⊕ A i) → B ⊕ (Σ i, A i)
  | ⟨i,.inl j⟩ => .inl (port ⟨i,j⟩)
  | ⟨i,.inr a⟩ => .inr ⟨i,a⟩

def rowPorts (port : (Σ i, L i) ↪ B) : (Σ i, L i ⊕ A i) ↪ B ⊕ (Σ i, A i) where
  toFun := wire port
  inj' := by
    rintro ⟨i,j|a⟩ ⟨k,l|b⟩ h
    · have eq := port.injective (Sum.inl.inj h)
      exact congrArg (fun z : Σ i,L i => (⟨z.1,.inl z.2⟩ : Σ i,L i ⊕ A i)) eq
    · cases h
    · cases h
    · exact congrArg (fun z : Σ i,A i => (⟨z.1,.inr z.2⟩ : Σ i,L i ⊕ A i)) (Sum.inr.inj h)

def rowWord (f : (i : I) → (L i → Bool) → L i → Bool)
    (x : (Σ i,L i) → Bool) (a : Σ i,L i) : Bool :=
  f a.1 (fun j => x ⟨a.1,j⟩) a.2

def rowPermutation (port : (Σ i,L i) ↪ B)
    (e : (i : I) → Equiv.Perm (L i → Bool)) : Equiv.Perm (B → Bool) where
  toFun := placedMove port (rowWord (fun i => e i))
  invFun := placedMove port (rowWord (fun i => (e i).symm))
  left_inv := by
    intro x
    funext j
    by_cases h : j ∈ Set.range port
    · obtain ⟨a,rfl⟩ := h
      rw [show ∀ y, placedMove port (rowWord (fun i => (e i).symm)) y (port a) =
        rowWord (fun i => (e i).symm) (y ∘ port) a from
        fun y => congrFun (placedMove_on port _ y) a, placedMove_on]
      exact congrFun ((e a.1).symm_apply_apply (fun k => x (port ⟨a.1,k⟩))) a.2
    · rw [placedMove_off _ _ _ _ h,placedMove_off _ _ _ _ h]
  right_inv := by
    intro x
    funext j
    by_cases h : j ∈ Set.range port
    · obtain ⟨a,rfl⟩ := h
      rw [show ∀ y, placedMove port (rowWord (fun i => e i)) y (port a) =
        rowWord (fun i => e i) (y ∘ port) a from
        fun y => congrFun (placedMove_on port _ y) a, placedMove_on]
      exact congrFun ((e a.1).apply_symm_apply (fun k => x (port ⟨a.1,k⟩))) a.2
    · rw [placedMove_off _ _ _ _ h,placedMove_off _ _ _ _ h]

omit [Fintype I] [Fintype B] [DecidableEq B] [∀ i, DecidableEq (L i)] in
theorem rowPermutation_on (port : (Σ i,L i) ↪ B)
    (e : (i : I) → Equiv.Perm (L i → Bool)) (x : B → Bool) (i : I) (j : L i) :
    rowPermutation port e x (port ⟨i,j⟩) = e i (fun k => x (port ⟨i,k⟩)) j :=
  congrFun (placedMove_on port (rowWord (fun i => e i)) x) ⟨i,j⟩

omit [Fintype I] [Fintype B] [DecidableEq B] [∀ i, DecidableEq (L i)] in
theorem rowPermutation_off (port : (Σ i,L i) ↪ B)
    (e : (i : I) → Equiv.Perm (L i → Bool)) (x : B → Bool) (j : B) (h : j ∉ Set.range port) :
    rowPermutation port e x j = x j := placedMove_off _ _ _ _ h

omit [Fintype I] [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (A i)] in
private theorem index_exists (q : Σ i,L i ⊕ A i) (is : List I) (h : q.1 ∈ is) :
    ∃ b, FamilyPreparation.index (fun i => L i ⊕ A i) is b = q := by
  rcases q with ⟨i,j⟩
  induction is with
  | nil => simp at h
  | cons k ks ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨.inl j,rfl⟩
    · obtain ⟨b,eq⟩ := ih h
      exact ⟨.inr b,eq⟩

variable [DecidableEq (Σ i,A i)]

/-- Use a fixed row traversal to determine the exact gate order in every clock. -/
def program (port : (Σ i,L i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (L i ⊕ A i)) : Program (B ⊕ (Σ i,A i)) :=
  FamilyPreparation.program _ (rowPorts port) is nd p

omit [Fintype I] [Fintype B] in
theorem program_depth (port : (Σ i,L i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (L i ⊕ A i)) (d : ℕ) (bound : ∀ i, depth (p i) ≤ d) :
    depth (program port is nd p) ≤ d :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun i _ => bound i)

private theorem basis_pullback {W : Type} (e : Equiv.Perm (W → Bool)) (x : W → Bool) :
    basis x ∘ e.symm = basis (e x) := by
  funext y
  classical
  by_cases h : y = e x
  · rw [h]
    simp [basis]
  · have ne : e.symm y ≠ x := fun q => h (by simpa using congrArg e q)
    simp [basis,h,ne]

theorem program_clean [∀ i,Fintype (L i)] [∀ i,Fintype (A i)] (port : (Σ i,L i) ↪ B)
    (is : List I) (nd : is.Nodup) (complete : ∀ i, i ∈ is)
    (p : (i : I) → Program (L i ⊕ A i))
    (e : (i : I) → Equiv.Perm (L i → Bool)) (z : I → ℂ)
    (row : ∀ i ψ, run (p i) (cleanInput ψ) = z i • cleanInput (ψ ∘ (e i).symm))
    (ψ : Ket B) :
    run (program port is nd p) (cleanInput ψ) =
      (is.map z).prod • cleanInput (ψ ∘ (rowPermutation port e).symm) := by
  apply of_basis_scaled
  intro x
  simp only [clean_basis]
  apply Exact.PlacedReversibleRows.run_basis_scaled
  · intro i
    have wi (k : L i ⊕ A i) :
        zeroExtend (A := Σ i,A i) x (rowPorts port ⟨i,k⟩) =
          zeroExtend (A := A i) (fun j => x (port ⟨i,j⟩)) k := by
      cases k <;> rfl
    have wo (k : L i ⊕ A i) :
        zeroExtend (A := Σ i,A i) (rowPermutation port e x) (rowPorts port ⟨i,k⟩) =
          zeroExtend (A := A i) (e i (fun j => x (port ⟨i,j⟩))) k := by
      cases k with
      | inl j => exact rowPermutation_on port e x i j
      | inr j => rfl
    rw [funext wi,funext wo,← clean_basis,← clean_basis,row,basis_pullback]
  · intro j
    obtain ⟨c,h⟩ := j
    cases c with
    | inr a => rfl
    | inl v =>
      apply Eq.symm
      apply rowPermutation_off
      rintro ⟨⟨i,b⟩,eq⟩
      obtain ⟨w,hw⟩ := index_exists (A := A) ⟨i,.inl b⟩ is (complete i)
      apply h
      exact ⟨w,by
        change rowPorts port (FamilyPreparation.index _ is w) = .inl v
        rw [hw]
        exact congrArg Sum.inl eq⟩

end
end DepthReduction.Uniform.ShorManySumRadixFlagBank
