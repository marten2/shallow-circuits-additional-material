module

public import DepthReduction.Efficient.SmallPaperRows

/-! # Disjoint physical output ports for the small paper resource -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.SmallPaper
open Circuit Schedule Schedule.Rows

noncomputable section

variable {k : ℕ}

abbrev FactoryWork (c : Coordinates k) := Rows.Work (phaseForests c) (writeForests c)

theorem writes_length (c : Coordinates k) : (writeForests c).length = (columns k).length := by
  simp [writeForests]

noncomputable def columnOrder (c : Coordinates k) : Fin (writeForests c).length ≃ Site k :=
  (finCongr (writes_length c)).trans <| Equiv.ofBijective (columns k).get <| by
    constructor
    · exact (Finset.nodup_toList _).injective_get
    · intro a
      exact List.mem_iff_get.mp (by simp [columns] : a ∈ columns k)

private theorem get_map_map {A B C : Type} (xs : List A) (f : A → B) (g : B → C)
    (i : Fin ((xs.map f).map g).length) :
    ((xs.map f).map g).get i = g (f (xs.get ⟨i.val, by simpa only [List.length_map] using i.isLt⟩)) := by
  simp only [List.get_eq_getElem, List.getElem_map]

theorem write_get (c : Coordinates k) (i : Fin (writeForests c).length) :
    (writeForests c).get i = ofPoly (writeRows c (columnOrder c i)) := by
  exact get_map_map (columns k) (writeRows c) ofPoly i

noncomputable def address (c : Coordinates k) : Site k ↪ FactoryWork c where
  toFun i := .inr (writeAddress (phaseForests c) (writeForests c) ((columnOrder c).symm i))
  inj' := by
    intro i j he
    apply (columnOrder c).symm.injective
    exact Option.some.inj <| by
      have h := congrArg (writeIndex (phaseForests c) (writeForests c)) (Sum.inr.inj he)
      simpa only [write_index] using h

abbrev Scratch (c : Coordinates k) := {w : FactoryWork c // w ∉ Set.range (address c)}

noncomputable def layout (c : Coordinates k) : Site k ⊕ Scratch c ≃ FactoryWork c :=
  (Equiv.sumCongr (Equiv.ofInjective (address c) (address c).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (address c)))

noncomputable def unbiased (c : Coordinates k) (x : Seed k → Bool) (i : Site k) : Bool :=
  value x (ofPoly (writeRows c i))

noncomputable def columnBias (c : Coordinates k) (i : Site k) : Bool := bias (writeRows c i)

theorem write_word (c : Coordinates k) (x : Seed k → Bool) :
    (Sum.elim (fun _ => false) (writeBits x (phaseForests c) (writeForests c))) ∘ layout c =
      Sum.elim (unbiased c x) (fun _ => false) := by
  funext q
  cases q with
  | inl i =>
    change writeBits x (phaseForests c) (writeForests c)
      (writeAddress (phaseForests c) (writeForests c) ((columnOrder c).symm i)) = _
    rw [write_bits_index, write_index]
    change value x ((writeForests c).get ((columnOrder c).symm i)) = unbiased c x i
    rw [write_get, Equiv.apply_symm_apply, unbiased]
  | inr w =>
    change (Sum.elim (fun _ => false) (writeBits x (phaseForests c) (writeForests c))) w.val = false
    rcases w with ⟨w|w,hw⟩
    · exact nomatch w
    · change writeBits x (phaseForests c) (writeForests c) w = false
      rw [write_bits_index]
      cases h : writeIndex (phaseForests c) (writeForests c) w with
      | none => rfl
      | some j =>
        exfalso
        apply hw
        refine ⟨columnOrder c j, ?_⟩
        change Sum.inr (writeAddress (phaseForests c) (writeForests c)
          ((columnOrder c).symm (columnOrder c j))) = _
        rw [Equiv.symm_apply_apply, write_address _ _ _ _ h]

end
end DepthReduction.Efficient.Factory.SmallPaper
