module

public import DepthReduction.Exact.SelectDemux
public import DepthReduction.Exact.ShorReconstruction

/-! # Clean binary address decoding for multiway SELECT -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit ThresholdLayer CatalyticQFT
open SmallRegister

noncomputable section

/-- The first M addresses have one flag each. Other address words
have all flags off, so they can be assigned the identity arm. -/
def addressFlags (m M : ℕ) (x : Fin m → Bool) (j : Fin M) : Bool :=
  decide (j.val = IntervalFlags.addressValue m x)

theorem addressFlags_one_hot (m M : ℕ) (j : Fin M) (bound : j.val < 2^m) :
    addressFlags m M (IntervalFlags.addressWord m j.val) = fun k => decide (k = j) := by
  funext k
  rw [addressFlags,IntervalFlags.addressValue_word m j.val bound]
  exact decide_eq_decide.mpr Fin.val_inj

/-- Compute and erase all address flags at constant depth. The bound is
polynomial in the address length and the number of requested branches. -/
theorem address_flags_clean : ∃ B C E : ℕ, ∀ m M,
    DecoderOracle (addressFlags m M) (2*manySumDepth+70*Manuscript.depthBound+246)
      (2*m+2*m*B+(M*(2*(m+1)))*(C*(m+6)^E)) := by
  obtain ⟨A,F,compileRails⟩ := maskLayer_clean
  obtain ⟨C,E,compileFlags⟩ := IntervalFlags.native_interval_flags
  refine ⟨A*6^F,C,E,fun m M => ?_⟩
  let lo (j : Fin M) := j.val
  let hi (j : Fin M) := j.val+1
  obtain ⟨R,p,d,w,act,sem⟩ := compileFlags m lo hi
  let f := CoherentWrite.values (fun j => IntervalFlags.intervalPoly m (lo j) (hi j))
  have flags : DecoderOracle f (70*Manuscript.depthBound+246)
      ((M*(2*(m+1)))*(C*(m+6)^E)) := by
    refine ⟨R,p,d,?_,fun ψ => ?_⟩
    · rw [Fintype.card_sum (α := IntervalFlags.Literal m ⊕ Fin M),Fintype.card_fin (n := M)] at w
      exact Nat.le_of_add_le_add_left w
    · rw [act]
      apply congrArg cleanInput
      funext x
      apply congrArg ψ
      funext j
      cases j <;> simp [f,CoherentWrite.controls,CoherentWrite.move,writeMove]
  have rails := compileRails (ShorModExp.railsLayer m) 1 (fun _ => le_rfl)
  rw [ShorModExp.railsLayer_value] at rails
  have assembly := rails.comp flags
  have value : f ∘ IntervalFlags.literalValues = addressFlags m M := by
    funext x j
    change f (IntervalFlags.literalValues x) j = _
    rw [show f (IntervalFlags.literalValues x) j =
      decide (lo j ≤ IntervalFlags.addressValue m x ∧ IntervalFlags.addressValue m x < hi j) from
        sem x j (Nat.le_succ _)]
    apply decide_eq_decide.mpr
    change j.val ≤ IntervalFlags.addressValue m x ∧ IntervalFlags.addressValue m x < j.val+1 ↔ _
    omega
  rw [value] at assembly
  obtain ⟨S,q,d,w,h⟩ := assembly
  refine ⟨S,q,d.trans_eq (by ring),w.trans_eq ?_,h⟩
  simp only [IntervalFlags.Literal,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

open Paper.Composition (Register)

abbrev AddressedSlots (m M : ℕ) (I : Type) := Fin m ⊕ DemuxWires (Fin M) I

/-- Write the address flags on the same layout as the one-hot SELECT. -/
def decodeSlotAddress {m M : ℕ} {I : Type} (x : AddressedSlots m M I → Bool) :
    AddressedSlots m M I → Bool :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim
    (Sum.elim (fun j => xor (x (.inr (.inl (.inl j)))) (addressFlags m M (x ∘ Sum.inl) j))
      (fun i => x (.inr (.inl (.inr i))))) (fun pair => x (.inr (.inr pair))))

theorem decodeSlotAddress_twice {m M : ℕ} {I : Type} :
    Function.Involutive (decodeSlotAddress (m := m) (M := M) (I := I)) := by
  intro x
  funext l
  rcases l with l|((j|i)|p)
  · rfl
  · change xor (xor (x (.inr (.inl (.inl j)))) (addressFlags m M (x ∘ Sum.inl) j))
        (addressFlags m M (x ∘ Sum.inl) j) = _
    cases x (.inr (.inl (.inl j))) <;> cases addressFlags m M (x ∘ Sum.inl) j <;> rfl
  · rfl
  · rfl

def binarySlotWord {m M : ℕ} {I : Type} (j : Fin M) (x : I → Bool) : AddressedSlots m M I → Bool :=
  Sum.elim (IntervalFlags.addressWord m j.val) (Sum.elim (Sum.elim (fun _ => false) x) (fun _ => false))

theorem decodeSlotAddress_word {m M : ℕ} {I : Type} (j : Fin M) (bound : j.val < 2^m) (x : I → Bool) :
    decodeSlotAddress (binarySlotWord (m := m) j x) =
      Sum.elim (IntervalFlags.addressWord m j.val) (demuxInput j x) := by
  funext k
  rcases k with k|((k|i)|p)
  · rfl
  · change xor false (addressFlags m M (IntervalFlags.addressWord m j.val) k) = decide (k = j)
    rw [addressFlags_one_hot m M j bound,Bool.false_xor]
  · rfl
  · rfl

/-- Phase-one preparation and erasure of the selector flags directly on
an arbitrary ambient ket in the routed SELECT layout. -/
theorem address_flags_on_slots : ∃ B C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I] (m M : ℕ),
    ∃ (R : Register) (q : Program (AddressedSlots m M I ⊕ R.Wire)),
      depth q ≤ 2*manySumDepth+70*Manuscript.depthBound+246 ∧
      Fintype.card R.Wire ≤ 2*m+2*m*B+(M*(2*(m+1)))*(C*(m+6)^E) ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (ψ ∘ decodeSlotAddress) := by
  obtain ⟨B,C,E,build⟩ := address_flags_clean
  refine ⟨B,C,E,fun {I} _ _ m M => ?_⟩
  obtain ⟨R,p,d,w,act⟩ := build m M
  let embed : Fin m ⊕ Fin M ↪ AddressedSlots m M I :=
    ⟨Sum.elim Sum.inl (fun j => .inr (.inl (.inl j))),by
      rintro (i|j) (i'|j') e <;> cases e <;> rfl⟩
  obtain ⟨q,f,dq,on,off,law⟩ := Manuscript.Classical.place_phased embed p _ 1
    (fun ψ => by rw [one_smul]; exact act ψ)
  have eq : f = decodeSlotAddress := by
    funext x k
    rcases k with i|((j|i)|p)
    · exact congrFun (on x) (.inl i)
    · exact congrFun (on x) (.inr j)
    · exact off x _ (by rintro ⟨i|j,h⟩ <;> cases h)
    · exact off x _ (by rintro ⟨i|j,h⟩ <;> cases h)
  refine ⟨R,q,dq ▸ d,w,fun ψ => ?_⟩
  simpa only [eq,one_smul] using law ψ

end
end DepthReduction.Exact.Select
