module

public import DepthReduction.Uniform.TerminalMergeGraphMatching

/-! # The two graph endpoint orientations enumerate all catalyst heads once -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem matching_first_even {k : ℕ} (hk : 1 ≤ k) (s : CatalystSplitting.Subsets k)
    (e : GraphEdges hk s) : (Popout.catReg hk s).odd e.val.1 = false := by
  obtain ⟨u,mem,eq⟩ := Finset.mem_image.mp e.property
  have good := (Finset.mem_filter.mp mem).2
  rw [← congrArg Prod.fst eq]
  exact good

private theorem matching_second_odd {k : ℕ} (hk : 1 ≤ k) (s : CatalystSplitting.Subsets k)
    (e : GraphEdges hk s) : (Popout.catReg hk s).odd e.val.2 = true := by
  obtain ⟨u,mem,eq⟩ := Finset.mem_image.mp e.property
  have good := (Finset.mem_filter.mp mem).2
  rw [← congrArg Prod.snd eq]
  exact (Popout.catReg hk s).odd_B_even ⟨u,good⟩

private theorem graphControlHead_orientation (c : ActiveChain) (p q : GraphPort c)
    (eq : graphControlHead false p = graphControlHead true q) : False := by
  rcases p with ⟨J,ρ,S,e⟩
  rcases q with ⟨K,ρ',S',f⟩
  have pairs := congrArg Sigma.fst eq
  change J = K at pairs
  subst K
  let P := pairData c J
  have fields : P.catRes ρ (S,e.val.1) = P.catRes ρ' (S',f.val.2) :=
    eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  have coords : (⟨ρ,(S,e.val.1)⟩ : Σ r : P.CatIdx, CatalystSplitting.Reg (P.catArity r)) = ⟨ρ',(S',f.val.2)⟩ :=
    P.catWire_injective (congrArg Subtype.val fields)
  obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp coords
  obtain ⟨rfl,wire⟩ := Prod.mk.inj (eq_of_heq same)
  have even := matching_first_even (P.catArity_pos ρ) S e
  have odd := matching_second_odd (P.catArity_pos ρ) S f
  rw [wire,odd] at even
  contradiction

theorem graphOrientedHead_injective (c : ActiveChain) :
    Function.Injective (fun x : Bool × GraphPort c => graphControlHead x.1 x.2) := by
  rintro ⟨_ | _,p⟩ ⟨_ | _,q⟩ eq
  · exact Prod.ext rfl (graphControlHead_injective c false eq)
  · exact (graphControlHead_orientation c p q eq).elim
  · exact (graphControlHead_orientation c q p eq.symm).elim
  · exact Prod.ext rfl (graphControlHead_injective c true eq)

theorem inactiveCatalystHead_isCoordinate {c : ActiveChain} {rows : List (Poly (Pos c))}
    (w : InactiveCatalystHead rows) :
    ∃ (J : Fin (nPairs c)) (ρ : (pairData c J).CatIdx) (v : CatalystSplitting.Reg ((pairData c J).catArity ρ)),
      w.val.val = .inl ⟨J,(pairData c J).catRes ρ v⟩ := by
  rcases w with ⟨⟨r,cut,unused⟩,other⟩
  rcases r with ⟨J,⟨r,wire⟩⟩ | b | x | z
  · cases r with
    | outer1 i w => exact ⟨J,.inl i,w,rfl⟩
    | outer2 i w => exact ⟨J,.inr (.inl i),w,rfl⟩
    | inner i S τ f w => exact ⟨J,.inr (.inr ⟨i,S,τ,f⟩),w,rfl⟩
    | pre _ | lab _ => exact False.elim (other rfl)
    | data _ | port _ | work _ => contradiction
  all_goals contradiction

/-- All inactive catalyst heads, with their actual occurrence multiplicities,
are exactly the unused endpoints of the original graph-source edge records. -/
def inactiveCatalystHeadsFromGraph (c : ActiveChain) (rows : List (Poly (Pos c))) :
    {x : Bool × GraphPort c // Sum.inl (graphControlHead x.1 x.2) ∉ retireRoster rows} ≃ InactiveCatalystHead rows := by
  let f := fun x : {x : Bool × GraphPort c // Sum.inl (graphControlHead x.1 x.2) ∉ retireRoster rows} =>
    inactiveGraphControl x.val.1 x.val.2 x.property
  apply Equiv.ofBijective f
  constructor
  · intro p q eq
    apply Subtype.ext
    apply graphOrientedHead_injective c
    exact Sum.inl.inj (congrArg (fun r : InactiveCatalystHead rows => r.val.val) eq)
  · intro w
    obtain ⟨J,ρ,v,asCoord⟩ := inactiveCatalystHead_isCoordinate w
    obtain ⟨second,p,asEnd⟩ := graphControlHead_covers_coordinate c J ρ v
    have same : Sum.inl (graphControlHead second p) = w.val.val := (congrArg Sum.inl asEnd).trans asCoord.symm
    refine ⟨⟨(second,p),?_⟩,?_⟩
    · intro live
      exact w.val.property.2 (same ▸ live)
    · exact Subtype.ext (Subtype.ext same)

/-- The order statistic for an unused catalyst control is the number of
smaller unused endpoint descriptors on the source graph. The matching
bijection supplies both coverage and multiplicity for this count. -/
theorem inactiveCatalystHeadRank_from_graph {c : ActiveChain} (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (w : InactiveCatalystHead rows) :
    (descriptorRank (inactiveCatalystHeadDescriptor old) (inactiveCatalystHeadDescriptor_injective old inj) w).val =
      (Finset.univ.filter fun p : Bool × GraphPort c =>
        Sum.inl (graphControlHead p.1 p.2) ∉ retireRoster rows ∧
        factorPositionCode old (.inr (.inl (graphControlHead p.1 p.2))) < inactiveCatalystHeadDescriptor old w).card := by
  let unused := fun p : Bool × GraphPort c => Sum.inl (graphControlHead p.1 p.2) ∉ retireRoster rows
  let below := fun p : Bool × GraphPort c =>
    factorPositionCode old (.inr (.inl (graphControlHead p.1 p.2))) < inactiveCatalystHeadDescriptor old w
  let E := inactiveCatalystHeadsFromGraph c rows
  have exactCode (p : Subtype unused) :
      inactiveCatalystHeadDescriptor old (E p) =
        factorPositionCode old (.inr (.inl (graphControlHead p.val.1 p.val.2))) := rfl
  let cut : {p : Subtype unused // below p.val} ≃
      {r : InactiveCatalystHead rows // inactiveCatalystHeadDescriptor old r < inactiveCatalystHeadDescriptor old w} :=
    E.subtypeEquiv (fun p => by simp only [below,exactCode])
  rw [descriptorRank_val,← Fintype.card_subtype,← Fintype.card_subtype]
  exact (Fintype.card_congr cut).symm.trans (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter unused below))

end

end DepthReduction.Uniform.TerminalMergeReceiver
