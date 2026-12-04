module

public import DepthReduction.Exact.SelectAddress
public import DepthReduction.Exact.SelectOneHot

/-! # Native SELECT addressed by binary words -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank SmallRegister CatalyticQFT
open Paper.Composition (Register)

noncomputable section

/-- A fixed binary address with zero flag and slot banks and arbitrary data. -/
def binarySlotKet {m M : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (j : Fin M) (ψ : Ket I) : Ket (AddressedSlots m M I) :=
  ∑ x : I → Bool, ψ x • basis (binarySlotWord j x)

def addressedOneHot {m M : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (j : Fin M) (ψ : Ket I) : Ket (AddressedSlots m M I) :=
  tensor (basis (IntervalFlags.addressWord m j.val))
    (demuxSector demuxInput (fun k : Fin M => if k = j then ψ else 0))

private theorem addressedOneHot_expansion {m M : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (j : Fin M) (ψ : Ket I) : addressedOneHot (m := m) j ψ =
      ∑ x : I → Bool, ψ x • basis (Sum.elim (IntervalFlags.addressWord m j.val) (demuxInput j x)) := by
  have one : demuxSector demuxInput (fun k : Fin M => if k = j then ψ else 0) =
      ∑ x : I → Bool, ψ x • basis (demuxInput j x) := by
    classical
    unfold demuxSector
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · simp
  rw [addressedOneHot,one]
  funext y
  simp only [tensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [tensor_basis]
  unfold tensor
  ring

theorem decode_binary_slot_ket {m M : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (j : Fin M) (bound : j.val < 2^m) (ψ : Ket I) :
    binarySlotKet (m := m) j ψ ∘ decodeSlotAddress = addressedOneHot (m := m) j ψ := by
  rw [addressedOneHot_expansion]
  funext y
  simp only [binarySlotKet,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  have meet : decodeSlotAddress y = binarySlotWord j x ↔
      y = Sum.elim (IntervalFlags.addressWord m j.val) (demuxInput j x) := by
    rw [← decodeSlotAddress_word j bound x]
    exact decodeSlotAddress_twice.eq_iff
  by_cases h : decodeSlotAddress y = binarySlotWord j x
  · have hy := meet.mp h
    simp only [basis,ite_eq_left h,ite_eq_left hy]
  · have hn := mt meet.mpr h
    simp only [basis,ite_eq_right h,ite_eq_right hn]

/-- Physically compute the binary address flags, dispatch the branches in
parallel, then erase the flags. The explicit result holds on all valid
binary addresses, with the original address and every extra wire restored. -/
theorem native_select_binary_slots :
    ∃ C K B A X E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      (m M : ℕ) (p : Fin M → Program I) (d : ℕ), (∀ j, depth (p j) ≤ d) →
      ∃ (R : Register) (q : Program (AddressedSlots m M I ⊕ R.Wire)),
        depth q ≤ K*d+10*(70*Manuscript.depthBound+246)+2*(2*manySumDepth+70*Manuscript.depthBound+246) ∧
        Fintype.card R.Wire ≤ 2*(B*(M*Fintype.card I)) +
          ((Finset.univ.toList.map fun j => ((p j).map fun l => l.gates.length).sum).sum) * (Fintype.card I*C+2) +
          2*(2*m+2*m*A+(M*(2*(m+1)))*(X*(m+6)^E)) ∧
        ∀ j : Fin M, j.val < 2^m → ∀ ψ : Ket I,
          run q (cleanInput (binarySlotKet j ψ)) = cleanInput (binarySlotKet j (run (p j) ψ)) := by
  obtain ⟨C,K,B,H⟩ := native_select_one_hot
  obtain ⟨A,X,E,flags⟩ := address_flags_on_slots
  refine ⟨C,K,B,A,X,E,fun {I} _ _ m M p d dp => ?_⟩
  obtain ⟨T,u,du,wu,hu⟩ := H p d dp
  obtain ⟨R,f,df,wf,hf⟩ := flags (I := I) m M
  let W := DemuxWires (Fin M) I
  let e := (Equiv.sumAssoc (Fin m) W T.Wire).symm
  let v := (parallel ([] : Program (Fin m)) u).map (Layer.rename e.toEmbedding)
  let q := onSharedData (onSharedData f v) f
  let Out := (R.sum T).sum R
  have dv : depth v = depth u := by
    rw [show depth v = depth (parallel ([] : Program (Fin m)) u) from List.length_map _,parallel_depth]
    exact max_eq_right (Nat.zero_le _)
  have middle (j : Fin M) (ψ : Ket I) : run v (cleanInput (addressedOneHot j ψ)) =
      cleanInput (addressedOneHot j (run (p j) ψ)) := by
    let addr := basis (IntervalFlags.addressWord m j.val)
    have place (χ : Ket W) : relabel e (tensor addr (cleanInput χ)) = cleanInput (tensor addr χ) := by
      funext y
      by_cases h : ∀ i : T.Wire, y (.inr i) = false <;>
        simp [e,relabel,tensor,cleanInput,h,Function.comp_def]
    have runOne (χ : Ket I) : (fun k : Fin M => run (p k) (if k = j then χ else 0)) =
        fun k : Fin M => if k = j then run (p j) χ else 0 := by
      funext k
      by_cases hk : k = j
      · subst k
        simp
      · simp [hk,← linearRun_apply]
    change run v (cleanInput (tensor addr (demuxSector demuxInput (fun k => if k = j then ψ else 0)))) = _
    rw [← place,show v = _ from rfl,rename_run,parallel_run,run_nil,hu,runOne,place]
    rfl
  refine ⟨Out,q,?_,?_,fun j bound ψ => ?_⟩
  · unfold q
    rw [onSharedData_depth,onSharedData_depth,dv]
    omega
  · change Fintype.card ((R.Wire ⊕ T.Wire) ⊕ R.Wire) ≤ _
    rw [Fintype.card_sum,Fintype.card_sum]
    rw [Fintype.card_fin] at wu
    omega
  · have prep (χ : Ket I) : run f (cleanInput (binarySlotKet j χ)) = cleanInput (addressedOneHot j χ) := by
      rw [hf,decode_binary_slot_ket j bound χ]
    have clear (χ : Ket I) : run f (cleanInput (addressedOneHot j χ)) = cleanInput (binarySlotKet j χ) := by
      rw [hf,← decode_binary_slot_ket j bound χ]
      congr 1
      funext x
      exact congrArg (binarySlotKet j χ) (decodeSlotAddress_twice x)
    exact OrdinarySelect.onSharedData_exact_at _ _ _ _ _
      (OrdinarySelect.onSharedData_exact_at _ _ _ _ _ (prep ψ) (middle j ψ)) (clear (run (p j) ψ))

end
end DepthReduction.Exact.Select
