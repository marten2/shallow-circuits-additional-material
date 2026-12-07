module

public import DepthReduction.Uniform.TerminalMergeGraphKeyBound
public import DepthReduction.Uniform.TerminalMergeGraphScatterRow

/-! # One raw-source graph record per canonical catalyst site -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev CatalystSite (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).CatIdx

def catalystSiteArity {c : ActiveChain} (a : CatalystSite c) : ℕ := (pairData c a.1).catArity a.2

theorem catalystSiteArity_pos {c : ActiveChain} (a : CatalystSite c) : 1 ≤ catalystSiteArity a :=
  (pairData c a.1).catArity_pos a.2

theorem catalystSiteArity_le {c : ActiveChain} {bound : ℕ} (a : CatalystSite c) (fit : DegreeLE c bound) :
    catalystSiteArity a ≤ max bound 5 := by
  rcases a with ⟨J,m | m | x⟩
  · exact (Width.k1_le fit J.val m).trans (Nat.le_max_left ..)
  · exact (Width.k2_le fit J.val m).trans (Nat.le_max_left ..)
  · have h := (pairData c J).tOf_le x
    change (pairData c J).tOf x+2 ≤ max bound 5
    exact (show (pairData c J).tOf x+2 ≤ 5 by omega).trans (Nat.le_max_right ..)

def graphCatalystSite {c : ActiveChain} (p : GraphPort c) : CatalystSite c := ⟨p.1,p.2.1⟩

def catalystSiteSubset {c : ActiveChain} (a : CatalystSite c) : CatalystSplitting.Subsets (catalystSiteArity a) :=
  subsetFromName _ 1 (by decide) (by
    have ge : 2 ≤ 2^catalystSiteArity a := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (catalystSiteArity_pos a)
    omega)

/-- The mask-one edge with even endpoint zero identifies the site. -/
def catalystSiteEdge {c : ActiveChain} (a : CatalystSite c) : GraphPort c := by
  let S := catalystSiteSubset a
  let K := Popout.catReg (catalystSiteArity_pos a) S
  have h : K.odd 0 = false := by change Popout.oddBit (catalystSiteArity_pos a) 0 = _; rw [oddBit_eq]; simp
  exact ⟨a.1,⟨a.2,S,⟨(0,K.B 0),Finset.mem_image.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩⟩⟩⟩

theorem graphCatalystSite_roundtrip {c : ActiveChain} (a : CatalystSite c) :
    graphCatalystSite (catalystSiteEdge a) = a := by rcases a with ⟨J,ρ⟩; rfl

def catalystRepTest {c : ActiveChain} (p : GraphPort c) : Bool :=
  decide (subsetName p.2.2.1 = 1 ∧ p.2.2.2.val.1.val = 0)

theorem catalystRepTest_iff {c : ActiveChain} (p : GraphPort c) :
    catalystRepTest p = true ↔ catalystSiteEdge (graphCatalystSite p) = p := by
  rcases p with ⟨J,ρ,S,e⟩
  let a : CatalystSite c := ⟨J,ρ⟩
  have exactMask : subsetName (catalystSiteSubset a) = 1 := subsetFromName_spec ..
  constructor
  · intro test
    obtain ⟨mask,zero⟩ := decide_eq_true_eq.mp test
    have set : catalystSiteSubset a = S := subsetName_injective (exactMask.trans mask.symm)
    have base : e.val.1 = 0 := ZMod.val_injective _ (zero.trans ZMod.val_zero.symm)
    rcases e with ⟨⟨u,v⟩,mem⟩
    change u = 0 at base
    subst u
    obtain ⟨y,_,matchEdge⟩ := Finset.mem_image.mp mem
    have left := congrArg Prod.fst matchEdge
    change y = 0 at left
    subst y
    have right := congrArg Prod.snd matchEdge
    change (Popout.catReg ((pairData c J).catArity_pos ρ) S).B 0 = v at right
    subst v
    simp only [catalystSiteEdge,graphCatalystSite]
    change (⟨J,⟨ρ,catalystSiteSubset a,⟨(0,(Popout.catReg (catalystSiteArity_pos a) (catalystSiteSubset a)).B 0),_⟩⟩⟩ : GraphPort c) = _
    rw [set]
    rfl
  · intro h
    rw [← h]
    change decide (subsetName (catalystSiteSubset a) = 1 ∧ (0 : ZMod (2^catalystSiteArity a)).val = 0) = true
    rw [exactMask,ZMod.val_zero]
    decide

/-- Source ordering of the catalyst sites, with one occurrence per site. -/
def catalystSiteRoster {c : ActiveChain} (old : c.Register → ℕ) (cap : ℕ) : List (CatalystSite c) :=
  ((graphEdgesInKeyOrder old cap).filter catalystRepTest).map graphCatalystSite

theorem catalystSiteRoster_nodup {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) (cap : ℕ) :
    (catalystSiteRoster old cap).Nodup := by
  apply (List.nodup_map_iff_inj_on ((graphEdgesInKeyOrder_nodup old inj cap).filter _)).mpr
  intro p hp q hq eq
  have p' := (catalystRepTest_iff p).mp (List.mem_filter.mp hp).2
  have q' := (catalystRepTest_iff q).mp (List.mem_filter.mp hq).2
  exact p'.symm.trans (eq ▸ q')

theorem catalystSiteRoster_mem {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (cap : ℕ) (a : CatalystSite c) : a ∈ catalystSiteRoster old cap ↔ graphPortKey old (catalystSiteEdge a) < cap := by
  simp only [catalystSiteRoster,List.mem_map,List.mem_filter,graphEdgesInKeyOrder_mem old inj,
    catalystRepTest_iff]
  constructor
  · rintro ⟨p,⟨small,rep⟩,rfl⟩
    rw [rep]
    exact small
  · intro fit
    refine ⟨catalystSiteEdge a,⟨fit,?_⟩,graphCatalystSite_roundtrip a⟩
    rw [graphCatalystSite_roundtrip]

theorem catalystSiteRoster_perm {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (cap : ℕ) (covers : ∀ p : GraphPort c, graphPortKey old p < cap) :
    (catalystSiteRoster old cap).Perm (Finset.univ : Finset (CatalystSite c)).toList := by
  apply (List.perm_ext_iff_of_nodup (catalystSiteRoster_nodup old inj cap) (Finset.nodup_toList _)).mpr
  intro a
  simp only [catalystSiteRoster_mem old inj,Finset.mem_toList,Finset.mem_univ,iff_true]
  exact covers _

private def catalystWireQuery (edge : Query) : Query := secondAt (secondAt (graphControlKey false edge))
private def catalystWireTail (edge : Query) : Query := secondAt (catalystWireQuery edge)
private def catalystWireTag (edge : Query) : Query := firstAt (catalystWireQuery edge)
private def catalystInner (edge : Query) : Query :=
  secondAt (secondAt (secondAt (catalystWireTail edge)))
private def catalystSuffix (edge : Query) : Query :=
  chooseQuery (eqQuery (catalystWireTag edge) (smallQuery 7))
    (secondAt (catalystInner edge)) (secondAt (catalystWireTail edge))

/-- This predicate recognises the one site seed from a checked graph key. -/
@[no_expose] def catalystRepQuery (edge : Query) : Query :=
  let suffix := catalystSuffix edge
  andQuery (eqQuery (firstAt suffix) (smallQuery 1)) (eqQuery (secondAt suffix) (smallQuery 0))

private theorem catalystSuffix_eval (edge : Query) {c : ActiveChain} (old : c.Register → ℕ)
    (p : GraphPort c) (t : Input) (i : ℕ) (key : edge.eval t i = graphPortKey old p) :
    (catalystSuffix edge).eval t i = Nat.pair (subsetName p.2.2.1) p.2.2.2.val.1.val := by
  rcases p with ⟨J,ρ,S,e⟩
  have code := graphControlKey_eval false edge t i c old ⟨J,ρ,S,e⟩ key
  have flag : (eqQuery (catalystWireTag edge) (smallQuery 7)).eval t i ≤ 1 := by
    rw [eqQuery_eval]
    exact Bool.toNat_le _
  rw [catalystSuffix,chooseQuery_eval _ _ _ _ _ flag,eqQuery_eval,smallQuery_eval]
  simp only [catalystWireTag,catalystInner,catalystWireTail,catalystWireQuery,firstAt_eval, secondAt_eval,code,
    graphControlHead,ite_false,Bool.false_eq_true]
  rcases ρ with _ | _ | _ <;> simp [factorPositionCode,factorPairName,factorWireName, PairData.qU,
    PairData.catRes,PairData.catWire,PairData.kinWire, pairWireName,catalystName]

theorem catalystRepQuery_eval (edge : Query) {c : ActiveChain} (old : c.Register → ℕ)
    (p : GraphPort c) (t : Input) (i : ℕ) (key : edge.eval t i = graphPortKey old p) :
    (catalystRepQuery edge).eval t i = (catalystRepTest p).toNat := by
  have left : (eqQuery (firstAt (catalystSuffix edge)) (smallQuery 1)).eval t i =
      (decide (subsetName p.2.2.1 = 1)).toNat := by
    rw [eqQuery_eval,firstAt_eval,catalystSuffix_eval edge old p t i key,Nat.unpair_pair,smallQuery_eval]
  have right : (eqQuery (secondAt (catalystSuffix edge)) (smallQuery 0)).eval t i =
      (decide (p.2.2.2.val.1.val = 0)).toNat := by
    rw [eqQuery_eval,secondAt_eval,catalystSuffix_eval edge old p t i key,Nat.unpair_pair,smallQuery_eval]
  rw [catalystRepQuery,andQuery_eval left right,catalystRepTest,Bool.decide_and]


/-- Read the arity carried by the original monomial or literal descriptor.
The outer cases re-read the corresponding source term. -/
@[no_expose] def catalystSiteArityQuery (k : ℕ) (edge : Query) : Query :=
  let pair := firstAt (secondAt (graphControlKey false edge))
  let mono := firstAt (catalystWireTail edge)
  let tag := catalystWireTag edge
  let factor := firstAt (catalystInner edge)
  chooseQuery (eqQuery tag (smallQuery 7)) (.arithAt .add (factorArityQuery factor) (smallQuery 2))
    (chooseQuery (eqQuery tag (smallQuery 6))
      (allocationTermArity true k pair mono) (allocationTermArity false k pair mono))

theorem catalystSiteArityQuery_eval (k : ℕ) (edge : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (p : GraphPort c) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^k) (key : edge.eval t i = graphPortKey (fun a : c.Register => name a.val) p) :
    (catalystSiteArityQuery k edge).eval t i = catalystSiteArity (graphCatalystSite p) := by
  rcases p with ⟨J,ρ,S,e⟩
  let old := fun a : c.Register => name a.val
  let P := pairData c J
  let ctl := graphControlKey false edge
  let pair := firstAt (secondAt ctl)
  let mono := firstAt (catalystWireTail edge)
  let tag := catalystWireTag edge
  let factor := firstAt (catalystInner edge)
  let word := fun a : P.Y => old a.val
  have code : ctl.eval t i = Nat.pair 1 (Nat.pair J.val (factorWireName word (P.catWire ρ (S,e.val.1)))) :=
    graphControlKey_eval false edge t i c old ⟨J,ρ,S,e⟩ key
  have joint : (secondAt (secondAt ctl)).eval t i = factorWireName word (P.catWire ρ (S,e.val.1)) := by
    rw [secondAt_eval, secondAt_eval,code,Nat.unpair_pair,Nat.unpair_pair]
  have jVal : pair.eval t i = J.val := by rw [firstAt_eval,secondAt_eval,code,Nat.unpair_pair,Nat.unpair_pair]
  have bin (b : ℕ) : (eqQuery tag (smallQuery b)).eval t i ≤ 1 := by
    rw [eqQuery_eval]; exact Bool.toNat_le _
  change (chooseQuery (eqQuery tag (smallQuery 7)) (.arithAt .add (factorArityQuery factor) (smallQuery 2))
    (chooseQuery (eqQuery tag (smallQuery 6)) (allocationTermArity true k pair mono)
      (allocationTermArity false k pair mono))).eval t i = _
  rw [chooseQuery_eval _ _ _ _ _ (bin 7),chooseQuery_eval _ _ _ _ _ (bin 6),eqQuery_eval,eqQuery_eval,
    smallQuery_eval,smallQuery_eval]
  have tagVal : tag.eval t i = (Nat.unpair (factorWireName word (P.catWire ρ (S,e.val.1)))).1 := by
    change (firstAt (secondAt (secondAt ctl))).eval t i = _
    rw [firstAt_eval,joint]
  have tail : (catalystWireTail edge).eval t i = (Nat.unpair (factorWireName word (P.catWire ρ (S,e.val.1)))).2 := by
    change (secondAt (secondAt (secondAt ctl))).eval t i = _
    rw [secondAt_eval,joint]
  rcases ρ with m | m | ⟨m,T,u,r⟩
  · have mVal : mono.eval t i = m.val.val := by
      rw [firstAt_eval,tail]; simp only [PairData.catWire,factorWireName,pairWireName,Nat.unpair_pair]
    rw [tagVal]
    simp only [PairData.catWire,factorWireName,pairWireName,Nat.unpair_pair,show (5:ℕ) ≠ 7 by decide,
      show (5:ℕ) ≠ 6 by decide,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false]
    rw [allocationTermArity_eval false k pair mono c name cuts hd hro J.val t i m.val.val raw room jVal mVal]
    change ((P.D1[m.val.val]?).getD []).length = (P.D1.get m.val).length
    rw [List.getElem?_eq_getElem m.val.isLt,Option.getD_some]
    rfl
  · have mVal : mono.eval t i = m.val.val := by
      rw [firstAt_eval,tail]; simp only [PairData.catWire,factorWireName,pairWireName,Nat.unpair_pair]
    rw [tagVal]
    simp only [PairData.catWire,factorWireName,pairWireName,Nat.unpair_pair,show (6:ℕ) ≠ 7 by decide,
      decide_false,decide_true,Bool.toNat_false,Bool.toNat_true,Nat.zero_ne_one,ite_false,ite_true]
    rw [allocationTermArity_eval true k pair mono c name cuts hd hro J.val t i m.val.val raw room jVal mVal]
    change ((P.D2[m.val.val]?).getD []).length = (P.D2.get m.val).length
    rw [List.getElem?_eq_getElem m.val.isLt,Option.getD_some]
    rfl
  · have fVal : factor.eval t i = factorName word ((P.hPrime m T).get r) := by
      simp only [factor,catalystInner,firstAt_eval,secondAt_eval,tail,
        PairData.catWire,PairData.kinWire,factorWireName,Nat.unpair_pair]
    rw [tagVal]
    simp only [PairData.catWire,PairData.kinWire,factorWireName,Nat.unpair_pair,decide_true,Bool.toNat_true,ite_true]
    change (factorArityQuery factor).eval t i + (smallQuery 2).eval t i = _
    rw [factorArityQuery_eval word factor t i ((P.hPrime m T).get r) fVal,smallQuery_eval]
    rfl

/-- A natural slot is occupied exactly at the distinguished key of a
real graph edge; the representation of non-edges is irrelevant. -/
@[no_expose] def catalystSiteAdmitted (k bound : ℕ) (edge : Query) : Query :=
  andQuery (graphEdgeAdmitted k bound edge) (catalystRepQuery edge)

theorem catalystSiteAdmitted_eval (k bound : ℕ) (edge : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun a : c.Register => name a.val
    (catalystSiteAdmitted k bound edge).eval t i =
      (((graphEdgeAtKey old (edge.eval t i)).map catalystRepTest).getD false).toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  have actual : (graphEdgeAdmitted k bound edge).eval t i = (graphEdgeAtKey old (edge.eval t i)).isSome.toNat :=
    graphEdgeAdmitted_eval k bound edge c name inj cuts table hd hro bounded i room
  change (andQuery (graphEdgeAdmitted k bound edge) (catalystRepQuery edge)).eval t i = _
  cases found : graphEdgeAtKey old (edge.eval t i) with
  | none =>
    rw [found] at actual
    rw [andQuery,Query.eval,Arith.eval,actual]
    simp
  | some p =>
    rw [found] at actual
    have key := (graphEdgeAtKey_eq_some old (inj.comp Subtype.val_injective) (edge.eval t i) p).mp found
    rw [andQuery_eval actual (catalystRepQuery_eval edge old p t i key.symm)]
    rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
