module

public import DepthReduction.Uniform.TerminalMergeFreshLayout

/-! # Preserve a physical prefix while numbering a selected suffix

The selected suffix positions are ordered by injective arithmetic descriptors.
The rank of a descriptor is precisely the count of smaller descriptors.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type} [Fintype A]

private def numberedKeys (key : A → ℕ) : Finset ℕ := Finset.univ.image key

private theorem numberedKeys_card (key : A → ℕ) (inj : Function.Injective key) :
    (numberedKeys key).card = Fintype.card A := by
  rw [numberedKeys,Finset.card_image_of_injective _ inj,Finset.card_univ]

private def numberedKeysEquiv (key : A → ℕ) (inj : Function.Injective key) : A ≃ numberedKeys key :=
  (Equiv.ofInjective key inj).trans (Equiv.subtypeEquivRight (fun i => by simp [numberedKeys]))

/-- The order on the selected wires comes from the source descriptor, rather
than an arbitrary enumeration of the dependent wire type. -/
@[no_expose] def descriptorRank (key : A → ℕ) (inj : Function.Injective key) : A ≃ Fin (Fintype.card A) :=
  (numberedKeysEquiv key inj).trans ((numberedKeys key).orderIsoOfFin (numberedKeys_card key inj)).symm.toEquiv

private theorem descriptorRank_lt (key : A → ℕ) (inj : Function.Injective key) (a b : A) :
    descriptorRank key inj a < descriptorRank key inj b ↔ key a < key b := by
  unfold descriptorRank
  rw [Equiv.trans_apply,Equiv.trans_apply]
  exact ((numberedKeys key).orderIsoOfFin (numberedKeys_card key inj)).symm.lt_iff_lt

theorem descriptorRank_val (key : A → ℕ) (inj : Function.Injective key) (a : A) :
    (descriptorRank key inj a).val = (Finset.univ.filter fun p => key p < key a).card := by
  let e := descriptorRank key inj
  let k := (e a).val
  let em : {p : A // key p < key a} ≃ Fin k :=
    { toFun := fun p => ⟨(e p.val).val,(descriptorRank_lt key inj p.val a).2 p.property⟩
      invFun := fun i => ⟨e.symm (i.castLE (e a).isLt.le),by
        apply (descriptorRank_lt key inj _ a).1
        rw [Equiv.apply_symm_apply]
        exact i.isLt⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p.val)
      right_inv := fun i => Fin.ext (by
        change (e (e.symm (i.castLE (e a).isLt.le))).val = i.val
        rw [Equiv.apply_symm_apply]
        rfl) }
  exact ((Fintype.card_subtype _).symm.trans
    ((Fintype.card_congr em).trans (Fintype.card_fin _))).symm

/-- The selected region begins in the suffix of the existing physical layout. -/
abbrev NumberedSuffix {n : ℕ} (e : A ≃ Fin n) (p : ℕ) := {a : A // p ≤ (e a).val}

abbrev SelectedSuffix {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (sel : A → Bool) :=
  {a : NumberedSuffix e p // sel a.val = true}

private def splitNumberedPrefix {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (fit : p ≤ n) :
    A ≃ Fin p ⊕ NumberedSuffix e p :=
  (Equiv.sumCompl (fun a => (e a).val < p)).symm.trans
    (Equiv.sumCongr
      { toFun := fun a => ⟨(e a.val).val,a.property⟩
        invFun := fun i => ⟨e.symm (i.castLE fit),by rw [Equiv.apply_symm_apply]; exact i.isLt⟩
        left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
        right_inv := fun i => Fin.ext (by
          change (e (e.symm (i.castLE fit))).val = i.val
          rw [Equiv.apply_symm_apply]
          rfl) }
      (Equiv.subtypeEquivRight (fun _ => not_lt)))

private theorem splitNumberedPrefix_pos {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (fit : p ≤ n)
    (a : A) (early : (e a).val < p) :
    splitNumberedPrefix e p fit a = .inl ⟨(e a).val,early⟩ := by
  have initial : (Equiv.sumCompl (fun x : A => (e x).val < p)).symm a = .inl ⟨a,early⟩ :=
    Equiv.sumCompl_symm_apply_of_pos (p := fun x : A => (e x).val < p) (a := a) early
  unfold splitNumberedPrefix
  rw [Equiv.trans_apply,initial]
  rfl

private theorem splitNumberedPrefix_neg {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (fit : p ≤ n)
    (a : NumberedSuffix e p) : splitNumberedPrefix e p fit a.val = .inr a := by
  let late : ¬ (e a.val).val < p := not_lt_of_ge a.property
  have initial : (Equiv.sumCompl (fun x : A => (e x).val < p)).symm a.val = .inr ⟨a.val,late⟩ :=
    Equiv.sumCompl_symm_apply_of_neg (p := fun x : A => (e x).val < p) (a := a.val) late
  unfold splitNumberedPrefix
  rw [Equiv.trans_apply,initial]
  rfl

private def rankedSuffixChart {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (fit : p ≤ n)
    (sel : A → Bool) (key : SelectedSuffix e p sel → ℕ) (inj : Function.Injective key) :
    A ≃ Fin p ⊕ Fin (Fintype.card (SelectedSuffix e p sel)) ⊕
      Fin (Fintype.card {a : NumberedSuffix e p // ¬ sel a.val = true}) :=
  (splitNumberedPrefix e p fit).trans
    (Equiv.sumCongr (Equiv.refl _) <|
      (Equiv.sumCompl (fun a : NumberedSuffix e p => sel a.val = true)).symm.trans
        (Equiv.sumCongr (descriptorRank key inj) (Fintype.equivFin _)))

private theorem rankedSuffixCard {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (fit : p ≤ n)
    (sel : A → Bool) (key : SelectedSuffix e p sel → ℕ) (inj : Function.Injective key) :
    p + (Fintype.card (SelectedSuffix e p sel) + Fintype.card {a : NumberedSuffix e p // ¬ sel a.val = true}) = n := by
  have lhs := Fintype.card_congr (rankedSuffixChart e p fit sel key inj)
  have rhs := Fintype.card_congr e
  simpa only [Fintype.card_sum,Fintype.card_fin] using lhs.symm.trans rhs

/-- Keep the physical indices below `p` and reserve the next block for the
selected wires, in source descriptor order. -/
@[no_expose] def refineNumberedSuffix {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (fit : p ≤ n)
    (sel : A → Bool) (key : SelectedSuffix e p sel → ℕ) (inj : Function.Injective key) : A ≃ Fin n :=
  (rankedSuffixChart e p fit sel key inj).trans <|
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (rankedSuffixCard e p fit sel key inj)))

theorem refineNumberedSuffix_prefix {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (fit : p ≤ n)
    (sel : A → Bool) (key : SelectedSuffix e p sel → ℕ) (inj : Function.Injective key)
    (a : A) (early : (e a).val < p) :
    refineNumberedSuffix e p fit sel key inj a = e a := by
  apply Fin.ext
  have first := splitNumberedPrefix_pos e p fit a early
  simp only [refineNumberedSuffix,rankedSuffixChart,Equiv.trans_apply,first,Equiv.sumCongr_apply,
    Sum.map_inl,Equiv.refl_apply,finSumFinEquiv_apply_left,finCongr_apply,Fin.val_cast,Fin.val_castAdd]


theorem refineNumberedSuffix_selected {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (fit : p ≤ n)
    (sel : A → Bool) (key : SelectedSuffix e p sel → ℕ) (inj : Function.Injective key)
    (a : SelectedSuffix e p sel) :
    (refineNumberedSuffix e p fit sel key inj a.val.val).val = p + (descriptorRank key inj a).val := by
  have first := splitNumberedPrefix_neg e p fit a.val
  have second : (Equiv.sumCompl (fun x : NumberedSuffix e p => sel x.val = true)).symm a.val = .inl a :=
    Equiv.sumCompl_symm_apply_of_pos (p := fun x : NumberedSuffix e p => sel x.val = true)
      (a := a.val) a.property
  simp only [refineNumberedSuffix,rankedSuffixChart,Equiv.trans_apply,first,Equiv.sumCongr_apply,Sum.map_inr,
    second,Sum.map_inl,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,finCongr_apply,Fin.val_cast,
    Fin.val_castAdd,Fin.val_natAdd]


/-- The selected block ends inside the existing physical width. -/
theorem refineNumberedSuffix_tailFits {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (fit : p ≤ n)
    (sel : A → Bool) (key : SelectedSuffix e p sel → ℕ) (inj : Function.Injective key) :
    p + Fintype.card (SelectedSuffix e p sel) ≤ n := by
  have cards := rankedSuffixCard e p fit sel key inj
  omega

theorem refineNumberedSuffix_after {n : ℕ} (e : A ≃ Fin n) (p : ℕ) (fit : p ≤ n)
    (sel : A → Bool) (key : SelectedSuffix e p sel → ℕ) (inj : Function.Injective key)
    (a : NumberedSuffix e p) (notSelected : ¬ sel a.val = true) :
    p + Fintype.card (SelectedSuffix e p sel) ≤ (refineNumberedSuffix e p fit sel key inj a.val).val := by
  have first := splitNumberedPrefix_neg e p fit a
  have second : (Equiv.sumCompl (fun x : NumberedSuffix e p => sel x.val = true)).symm a = .inr ⟨a,notSelected⟩ :=
    Equiv.sumCompl_symm_apply_of_neg (p := fun x : NumberedSuffix e p => sel x.val = true)
      (a := a) notSelected
  simp only [refineNumberedSuffix,rankedSuffixChart,Equiv.trans_apply,first,Equiv.sumCongr_apply,Sum.map_inr,
    second,finSumFinEquiv_apply_right,finCongr_apply,Fin.val_cast,Fin.val_natAdd]
  omega


end

end DepthReduction.Uniform.TerminalMergeReceiver
