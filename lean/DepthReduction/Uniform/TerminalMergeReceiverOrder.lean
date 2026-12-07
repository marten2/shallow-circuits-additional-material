module

public import DepthReduction.Uniform.TerminalMergeReceiverPosition

/-! # Exact order of position-name substitution

The numeric placement chart commutes with list substitution. This
preserves each monomial and its multiplicity in the order used by the
symbolic banks and the copy families. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Manuscript.Merge

/-- All positions with an output name are distinguished by that name. -/
theorem positionName_unique {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) {p q : Merge.Pos c} {n : ℕ}
    (hp : positionName old p = some n) (hq : positionName old q = some n) : p = q := by
  have equal := hp.trans hq.symm
  rcases p with a | w | ⟨w,r⟩ | x | s <;> rcases q with b | w' | ⟨w',r'⟩ | x' | s' <;>
    simp [positionName, (pairName_injective old inj).eq_iff,
      (retName_injective old inj).eq_iff, inj.eq_iff] at hp hq equal ⊢
  all_goals try exact equal
  obtain ⟨hw, hr⟩ := equal
  subst w'
  exact ⟨rfl, heq_of_eq (Fin.ext hr)⟩

theorem encodePosPoly_mul {c : ActiveChain} (old : c.Register → ℕ) (p q : Poly (Merge.Pos c)) :
    encodePosPoly old (mul p q) = mul (encodePosPoly old p) (encodePosPoly old q) := by
  simp only [encodePosPoly, mul, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
    List.filterMap_append]

theorem encodePosPoly_prod {c : ActiveChain} (old : c.Register → ℕ)
    (ps : List (Poly (Merge.Pos c))) :
    encodePosPoly old (prodPoly ps) = prodPoly (ps.map (encodePosPoly old)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simpa only [prodPoly, List.foldr_cons, encodePosPoly_mul, List.map_cons] using
      congrArg (mul (encodePosPoly old p)) ih

theorem encodePosPoly_subst {c : ActiveChain} {A : Type} (old : c.Register → ℕ)
    (assign : A → Poly (Merge.Pos c)) (poly : Poly A) :
    encodePosPoly old (subst assign poly) =
      subst (fun s => encodePosPoly old (assign s)) poly := by
  change (sum (poly.map fun t => prodPoly (t.map assign))).map
    (List.filterMap (positionName old)) = _
  simp only [subst, sum, List.map_flatten, List.map_map, Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro term _
  have h := encodePosPoly_prod old (term.map assign)
  simpa only [List.map_map, Function.comp_def, encodePosPoly] using h

noncomputable def namedSubstitution {c : ActiveChain} (old : c.Register → ℕ) : Merge.Sym c → Poly ℕ
  | .old a => lit (Nat.pair 0 (old a))
  | .wire w => lit (Nat.pair 1 (pairName old w))
  | .all w => (Nat.pair 1 (pairName old w) ::
      (List.range ((Merge.receivers c w).length-1)).map
        (fun k => Nat.pair 2 (Nat.pair (pairName old w) k))).map (fun v => [v])
  | .recv w d => lit (copyName (pairName old w) (Merge.receivers c w).length
      ((Merge.receivers c w).idxOf d))
  | .ret x => lit (Nat.pair 3 (retName old x))

theorem namedSubstitution_exact {c : ActiveChain} (old : c.Register → ℕ) (s : Merge.Sym c) :
    namedSubstitution old s = encodePosPoly old (Merge.toPos c s) :=
  (toPos_name_chart old s).symm

/-- The numeric chart agrees with the actual merged polynomial lists,
with exact order under the given original symbolic order. -/
theorem mergeBanks_named_exact {c : ActiveChain} (old : c.Register → ℕ) :
    (Merge.mergeBanks c).map (encodePosPoly old) =
      (Merge.symBanks c).map (subst (namedSubstitution old)) := by
  unfold Merge.mergeBanks
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  change encodePosPoly old (subst (Merge.toPos c) p) = _
  rw [encodePosPoly_subst]
  congr 1
  funext s
  exact (namedSubstitution_exact old s).symm

end DepthReduction.Uniform.TerminalMergeReceiver
