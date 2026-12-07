module

public import DepthReduction.Uniform.TerminalMergeGraphControl

/-! # Each fixed endpoint of the source graph is assigned to just one port -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem matching_mate {k : ℕ} (hk : 1 ≤ k) (s : CatalystSplitting.Subsets k)
    (e : GraphEdges hk s) : e.val.2 = (Popout.catReg hk s).B e.val.1 := by
  rcases e with ⟨⟨u,v⟩,mem⟩
  unfold SwitchedReadout.Register.matchEdges at mem
  obtain ⟨a,_,same⟩ := Finset.mem_image.mp mem
  have p := congrArg Prod.fst same
  change a = u at p
  subst a
  exact (congrArg Prod.snd same).symm

private theorem graphEdge_endpoint_injective (P : PairData) (second : Bool) :
    Function.Injective (if second then P.qV else P.qU) := by
  intro e e' eq
  rcases e with ⟨ρ,S,⟨⟨u,v⟩,hu⟩⟩
  rcases e' with ⟨ρ',S',⟨⟨u',v'⟩,hu'⟩⟩
  cases second with
  | false =>
    have coords : (⟨ρ,(S,u)⟩ : Σ r : P.CatIdx, CatalystSplitting.Reg (P.catArity r)) = ⟨ρ',(S',u')⟩ :=
      P.catWire_injective (congrArg Subtype.val eq)
    obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp coords
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_heq same)
    have mv : v = (Popout.catReg (P.catArity_pos ρ) S).B u := matching_mate _ _ ⟨⟨u,v⟩,hu⟩
    have mv' : v' = (Popout.catReg (P.catArity_pos ρ) S).B u := matching_mate _ _ ⟨⟨u,v'⟩,hu'⟩
    have same := mv'.trans mv.symm
    cases same
    rfl
  | true =>
    have coords : (⟨ρ,(S,v)⟩ : Σ r : P.CatIdx, CatalystSplitting.Reg (P.catArity r)) = ⟨ρ',(S',v')⟩ :=
      P.catWire_injective (congrArg Subtype.val eq)
    obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp coords
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_heq same)
    have mv : v = (Popout.catReg (P.catArity_pos ρ) S).B u := matching_mate _ _ ⟨⟨u,v⟩,hu⟩
    have mv' : v = (Popout.catReg (P.catArity_pos ρ) S).B u' := matching_mate _ _ ⟨⟨u',v⟩,hu'⟩
    have same := (Popout.catReg (P.catArity_pos ρ) S).B.injective (mv.symm.trans mv')
    subst u'
    rfl

/-- Each case of the GraphPhase scatter has singleton or empty fibers.
The loading and erasing clocks use the second endpoint. The middle clock
uses the first endpoint. -/
theorem graphControlHead_injective (c : ActiveChain) (second : Bool) :
    Function.Injective (graphControlHead (c := c) second) := by
  rintro ⟨J,e⟩ ⟨K,e'⟩ equal
  have pairs := congrArg Sigma.fst equal
  change J = K at pairs
  subst K
  have heads := eq_of_heq (Sigma.mk.inj_iff.mp equal).2
  have same := graphEdge_endpoint_injective (pairData c J) second (by
    cases second <;> exact heads)
  change e = e' at same
  exact congrArg (Sigma.mk J) same

theorem graphControlHead_tags {c : ActiveChain} (second : Bool) (p : GraphPort c) :
    isCutPairHead (.inl (graphControlHead second p)) = true ∧
      isSimplePrepHead (.inl (graphControlHead second p)) = false := by
  rcases p with ⟨J,ρ,S,e⟩
  cases second <;> rcases ρ with _ | _ | _ <;> exact ⟨rfl,rfl⟩


private def matchingEdgeFromEven {k : ℕ} (hk : 1 ≤ k) (s : CatalystSplitting.Subsets k)
    (u : (Popout.catReg hk s).Even) : GraphEdges hk s :=
  ⟨(u.val,(Popout.catReg hk s).B u.val), Finset.mem_image.mpr
    ⟨u.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.property⟩,rfl⟩⟩

/-- Every catalyst coordinate is the first or second endpoint of an actual
source edge. This provides a complete enumeration for its allocation scan. -/
theorem graphControlHead_covers_coordinate (c : ActiveChain) (J : Fin (nPairs c))
    (ρ : (pairData c J).CatIdx) (w : CatalystSplitting.Reg ((pairData c J).catArity ρ)) :
    ∃ (second : Bool) (p : GraphPort c),
      graphControlHead second p = ⟨J,(pairData c J).catRes ρ w⟩ := by
  let P := pairData c J
  let K := Popout.catReg (P.catArity_pos ρ) w.1
  let ij := K.pairs.symm w.2
  let e := matchingEdgeFromEven (P.catArity_pos ρ) w.1 ij.1
  let p : GraphPort c := ⟨J,⟨ρ,w.1,e⟩⟩
  refine ⟨ij.2,p,?_⟩
  have ctl : graphControlHead ij.2 p = ⟨J,P.catRes ρ (w.1,K.pairs ij)⟩ := by
    change (⟨J, if ij.2 then P.catRes ρ (w.1,K.B ij.1.val) else P.catRes ρ (w.1,ij.1.val)⟩ : PairRes c) = _
    rcases ij with ⟨u,b⟩
    cases b <;> rfl
  rw [ctl,show K.pairs ij = w.2 from K.pairs.apply_symm_apply _]

def inactiveGraphControl {c : ActiveChain} {rows : List (Poly (Pos c))}
    (second : Bool) (p : GraphPort c) (unused : Sum.inl (graphControlHead second p) ∉ retireRoster rows) :
    InactiveCatalystHead rows :=
  ⟨⟨.inl (graphControlHead second p),(graphControlHead_tags second p).1,unused⟩,
    fun no => Bool.false_ne_true ((graphControlHead_tags second p).2.symm.trans no)⟩

/-- A fixed endpoint appears at most once in the inactive catalyst-rank scan.
This result keeps the actual source multiplicity rather than discarding
equal endpoint names after the scan. -/
theorem inactiveGraphControl_injective {c : ActiveChain} {rows : List (Poly (Pos c))} (second : Bool) :
    Function.Injective (fun p : {p : GraphPort c // Sum.inl (graphControlHead second p) ∉ retireRoster rows} =>
      inactiveGraphControl second p.val p.property) := by
  intro p q eq
  apply Subtype.ext
  exact graphControlHead_injective c second (Sum.inl.inj (congrArg (fun r : InactiveCatalystHead rows => r.val.val) eq))

end

end DepthReduction.Uniform.TerminalMergeReceiver
