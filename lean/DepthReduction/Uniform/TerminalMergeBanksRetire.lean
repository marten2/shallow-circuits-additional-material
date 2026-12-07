module

public import DepthReduction.Uniform.TerminalMergeBanksCatalyst

/-! # Indexed summands of first-stage retirement

Each retained occurrence comes from the source monomial, subset and
literal occurrence in the actual merge. Receiver identity stays tied
to that sending monomial through both the quadratic and switched terms.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Bank Manuscript Pair PairData Merge

noncomputable section

abbrev FirstOccurrence (P : PairData) :=
  Σ i : P.T1, CatalystSplitting.Subsets (P.k1 i) × Fin (P.k1 i)

def firstOccurrences (P : PairData) (a : P.Y) : List (FirstOccurrence P) :=
  ((Finset.univ : Finset (FirstOccurrence P)).filter
    fun x => x.2.2 ∈ x.2.1.1 ∧ P.wire1 x.1 x.2.2 = a).toList

/-- Each source occurrence is kept with its genuine receiver and target. -/
def firstRetireTerms (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : ActiveY c J) : Poly (Merge.Sym c) :=
  (firstOccurrences (pairData c J) a).flatMap fun occ =>
    rename (recvOr c J (.retM r J a.1 (mono1 c J occ.1)))
      (m1Terms (pairData c J) occ.1 occ.2.1)

theorem firstRetireTerms_perm (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) :
    (firstRetireTerms c J r a).Perm (m1AtRM c J r a) := by
  simp only [firstRetireTerms,firstOccurrences,m1AtRM,sum,← List.flatMap_def]
  refine List.Perm.flatMap ?_ ?_
  · apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (Finset.nodup_toList _)).2
    intro occ
    simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  · intro occ _
    exact (m1Terms_perm (pairData c J) occ.1 occ.2.1).map
      (List.map (recvOr c J (.retM r J a.val (mono1 c J occ.1))))

/-- First-stage writes append one retirement target. The second-stage
arms use the existing frame polynomial. -/
def retireTerms (c : ActiveChain) (J : Fin (nPairs c))
    (x : {x : Ret × ActiveY c J // retActive c J x.1 x.2 = true}) : Poly (Merge.Sym c) :=
  let frame := match x.val.1 with
    | .w0Z => firstRetireTerms c J .w0Z x.val.2
    | .w1X => firstRetireTerms c J .w1X x.val.2
    | .w1Z | .w2X => retFrame c J x
  frame.map fun term => term ++ [.ret ⟨J,x⟩]

theorem retireTerms_perm (c : ActiveChain) (J : Fin (nPairs c))
    (x : {x : Ret × ActiveY c J // retActive c J x.1 x.2 = true}) :
    (retireTerms c J x).Perm (Bank.mul (retFrame c J x) (lit (.ret ⟨J,x⟩))) := by
  obtain ⟨⟨r,a⟩,active⟩ := x
  have e : ∀ p : Poly (Merge.Sym c), Bank.mul p (lit (.ret ⟨J,⟨(r,a),active⟩⟩)) =
      p.map (· ++ [.ret ⟨J,⟨(r,a),active⟩⟩]) := by
    intro p
    induction p with
    | nil => rfl
    | cons t p ih => simp [Bank.mul,lit] at ih ⊢; exact ih
  rw [e]
  apply List.Perm.map
  cases r
  · exact firstRetireTerms_perm c J .w0Z a
  · exact firstRetireTerms_perm c J .w1X a
  · rfl
  · rfl

/-- The retirement writer with indexed first-stage terms. -/
def indexedRetWriter (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Merge.Sym c) :=
  (Finset.univ : Finset {x : Ret × ActiveY c J // retActive c J x.1 x.2 = true}).toList.flatMap
    (retireTerms c J)

theorem indexedRetWriter_perm (c : ActiveChain) (J : Fin (nPairs c)) :
    (indexedRetWriter c J).Perm (retWriter c J) := by
  rw [indexedRetWriter,retWriter,sum,List.flatten_eq_flatMap,List.flatMap_map]
  apply (List.Perm.refl _).flatMap
  exact fun x _ => retireTerms_perm c J x

end

end DepthReduction.Uniform.TerminalMergeBanks
