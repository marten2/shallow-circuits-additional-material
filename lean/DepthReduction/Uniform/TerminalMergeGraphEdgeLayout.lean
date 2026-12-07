module

public import DepthReduction.Uniform.TerminalMergeEndpointLayout
public import DepthReduction.Uniform.TerminalMergeGraphEdgeRank
public import DepthReduction.Uniform.TerminalMergeFactorExpansion

/-! # Physical positions of the actual GraphPhase scratch wires -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

abbrev GraphPort (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).QEdge

/-- The extra wire allocated by `GraphPhase` for the actual `QEdge`. -/
def graphPortRes {c : ActiveChain} (p : GraphPort c) : Res c :=
  .inr (.inr (.inr ⟨p.1,.inr (.inr (.inr (.inr p.2)))⟩))

private def graphPortOf {c : ActiveChain} : Res c → Option (GraphPort c)
  | .inr (.inr (.inr ⟨J,.inr (.inr (.inr (.inr e)))⟩)) => some ⟨J,e⟩
  | _ => none

private theorem graphPortOf_res {c : ActiveChain} (r : Res c) (ok : (graphPortOf r).isSome) :
    graphPortRes ((graphPortOf r).get ok) = r := by
  rcases r with w | w | w | ⟨J,a | a | a | a | a⟩ <;> first | rfl | cases ok

/-- A graph port is specified by the pair and the two catalyst controls
which it connects. No enumeration of arbitrary scratch positions is used. -/
def graphPortKey {c : ActiveChain} (old : c.Register → ℕ) (p : GraphPort c) : ℕ :=
  let P := pairData c p.1
  let control := fun w : P.Res => factorPositionCode old (.inr (.inl ⟨p.1,w⟩))
  Nat.pair (control (P.qU p.2)) (control (P.qV p.2))

private theorem graphEdge_endpoints_injective (P : PairData) :
    Function.Injective (fun e : P.QEdge => (P.qU e,P.qV e)) := by
  rintro ⟨ρ,S,⟨⟨u,v⟩,hu⟩⟩ ⟨ρ',S',⟨⟨u',v'⟩,hu'⟩⟩ equal
  have first : (⟨ρ,(S,u)⟩ : Σ r : P.CatIdx, CatalystSplitting.Reg (P.catArity r)) = ⟨ρ',(S',u')⟩ :=
    P.catWire_injective (congrArg (fun pair : P.Res × P.Res => pair.1.val) equal)
  have next : (⟨ρ,(S,v)⟩ : Σ r : P.CatIdx, CatalystSplitting.Reg (P.catArity r)) = ⟨ρ',(S',v')⟩ :=
    P.catWire_injective (congrArg (fun pair : P.Res × P.Res => pair.2.val) equal)
  obtain ⟨rfl,h1⟩ := Sigma.mk.inj_iff.mp first
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_heq h1)
  have h2 := sigma_mk_injective next
  have vv : v = v' := congrArg Prod.snd h2
  subst v'
  rfl

theorem graphPortKey_injective {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) :
    Function.Injective (graphPortKey old) := by
  rintro ⟨J,e⟩ ⟨J',e'⟩ equal
  obtain ⟨left,right⟩ := Nat.pair_eq_pair.mp equal
  have injPos := factorPositionCode_injective old inj
  have arm1 := Sum.inl_injective (Sum.inr_injective (injPos left))
  have arm2 := Sum.inl_injective (Sum.inr_injective (injPos right))
  change (⟨J,(pairData c J).qU e⟩ : PairRes c) = ⟨J',(pairData c J').qU e'⟩ at arm1
  change (⟨J,(pairData c J).qV e⟩ : PairRes c) = ⟨J',(pairData c J').qV e'⟩ at arm2
  have jEq : J = J' := congrArg Sigma.fst arm1
  subst J'
  have first : (pairData c J).qU e = (pairData c J).qU e' := eq_of_heq (Sigma.mk.inj_iff.mp arm1).2
  have second : (pairData c J).qV e = (pairData c J).qV e' := eq_of_heq (Sigma.mk.inj_iff.mp arm2).2
  have eEq := graphEdge_endpoints_injective (pairData c J) (Prod.ext first second)
  subst e'
  rfl


private theorem graphPort_not_read {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (p : GraphPort c) : graphPortRes p ∉ retireRoster rows := by
  have fixed : resourceRelabel h (graphPortRes p) = graphPortRes p := rfl
  intro live
  have hw := (retireRoster_mem_of_transport h rows order (graphPortRes p)).mp (fixed.symm ▸ live)
  have ht := (transported_wires h (.inr (graphPortRes p))).mpr hw
  rw [receiverRelabel_fresh,fixed] at ht
  have appears : (Sum.inr (graphPortRes p) : Pos c) ∈ (transportedChain bs h).banks.flatMap List.flatten :=
    List.mem_toFinset.mp ht
  have named := transportedPosition_named h old appears
  change none = some _ at named
  contradiction

@[no_expose] def isGraphPortRes {c : ActiveChain} (r : Res c) : Bool := (graphPortOf r).isSome

abbrev InactiveGraphPort {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) :=
  SelectedSuffix (endpointFreshNumbering h rows old inj) (endpointTail h rows) isGraphPortRes

@[no_expose] def graphScratchKey {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    {h : List.Forall₂ List.Perm bs (symBanks c)} {rows : List (Poly (Pos c))}
    {old : c.Register → ℕ} {inj : Function.Injective old} (r : InactiveGraphPort h rows old inj) : ℕ :=
  graphPortKey old ((graphPortOf r.val.val).get r.property)

private theorem graphScratchKey_injective {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    {h : List.Forall₂ List.Perm bs (symBanks c)} {rows : List (Poly (Pos c))}
    {old : c.Register → ℕ} {inj : Function.Injective old} :
    Function.Injective (graphScratchKey (h := h) (rows := rows) (old := old) (inj := inj)) := by
  intro r s eq
  have eq := congrArg graphPortRes (graphPortKey_injective old inj eq)
  rw [graphPortOf_res r.val.val r.property,graphPortOf_res s.val.val s.property] at eq
  exact Subtype.ext (Subtype.ext eq)

/-- Place graph scratch after Bell endpoints, preserving the already
established active, retire, and inactive Bell endpoint placements. -/
@[no_expose] def graphFreshNumbering {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) : Res c ≃ Fin (Fintype.card (Res c)) :=
  refineNumberedSuffix (endpointFreshNumbering h rows old inj) (endpointTail h rows)
    (endpointTail_fits h rows old inj) isGraphPortRes graphScratchKey graphScratchKey_injective

theorem graphFreshNumbering_prefix {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (early : (endpointFreshNumbering h rows old inj r).val < endpointTail h rows) :
    graphFreshNumbering h rows old inj r = endpointFreshNumbering h rows old inj r :=
  refineNumberedSuffix_prefix _ _ _ _ _ _ r early

/-- Every GraphPhase port belongs to the new block on the emitted chart. -/
theorem graphPort_inactive {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (p : GraphPort c) :
    endpointTail h rows ≤ (endpointFreshNumbering h rows old inj (graphPortRes p)).val :=
  endpointFreshNumbering_tail h rows old inj (graphPortRes p)
    (graphPort_not_read h rows order old p) rfl rfl

theorem graphFreshNumbering_selected {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : InactiveGraphPort h rows old inj) :
    (graphFreshNumbering h rows old inj r.val.val).val = endpointTail h rows +
      (Finset.univ.filter fun q : InactiveGraphPort h rows old inj => graphScratchKey q < graphScratchKey r).card := by
  have rank := refineNumberedSuffix_selected (endpointFreshNumbering h rows old inj)
    (endpointTail h rows) (endpointTail_fits h rows old inj) isGraphPortRes graphScratchKey graphScratchKey_injective r
  rw [show (graphFreshNumbering h rows old inj r.val.val).val = _ from rank,descriptorRank_val]

/-- The selected suffix is exhausted by the concrete graph scratch ports. -/
@[no_expose] def graphPortChart {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) : GraphPort c ≃ InactiveGraphPort h rows old inj where
  toFun p := ⟨⟨graphPortRes p,graphPort_inactive h rows order old inj p⟩,rfl⟩
  invFun r := (graphPortOf r.val.val).get r.property
  left_inv := by rintro ⟨J,e⟩; rfl
  right_inv := fun r => Subtype.ext (Subtype.ext (graphPortOf_res r.val.val r.property))

theorem graphFreshNumbering_port_eq {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (p : GraphPort c) :
    (graphFreshNumbering h rows old inj (graphPortRes p)).val = endpointTail h rows +
      (Finset.univ.filter fun q : GraphPort c => graphPortKey old q < graphPortKey old p).card := by
  let e := graphPortChart h rows order old inj
  have rank := graphFreshNumbering_selected h rows old inj (e p)
  have exactKey (q : GraphPort c) : graphScratchKey (e q) = graphPortKey old q := by
    rcases q with ⟨J,r⟩
    rfl
  have placed : (e p).val.val = graphPortRes p := rfl
  let lift := e.subtypeEquiv (p := fun q => graphPortKey old q < graphPortKey old p)
    (q := fun q => graphScratchKey q < graphScratchKey (e p)) (fun q => by rw [exactKey,exactKey])
  have count : (Finset.univ.filter fun q : GraphPort c => graphPortKey old q < graphPortKey old p).card =
      (Finset.univ.filter fun q : InactiveGraphPort h rows old inj => graphScratchKey q < graphScratchKey (e p)).card :=
    (Fintype.card_subtype _).symm.trans ((Fintype.card_congr lift).trans (Fintype.card_subtype _))
  rw [← placed,rank,count]


/-- Use the graph scratch block in the same ambient register as the Bell
endpoints. Existing old and active coordinates remain at the prefix. -/
def graphAmbient (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ≃
      Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  (Equiv.sumCongr (retainedLayout s.chain s.spectators (Fintype.equivFin _))
    (graphFreshNumbering h rows old inj)).trans finSumFinEquiv

theorem graphAmbient_prefix (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain)
    (early : (endpointFreshNumbering h rows old inj r).val < endpointTail h rows) :
    graphAmbient s h rows old inj (.inr r) = endpointAmbient s h rows old inj (.inr r) := by
  change finSumFinEquiv (.inr (graphFreshNumbering h rows old inj r)) =
    finSumFinEquiv (.inr (endpointFreshNumbering h rows old inj r))
  rw [graphFreshNumbering_prefix h rows old inj r early]


end

end DepthReduction.Uniform.TerminalMergeReceiver
