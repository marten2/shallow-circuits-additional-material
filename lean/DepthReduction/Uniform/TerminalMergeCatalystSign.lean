module

public import DepthReduction.Uniform.TerminalMergeCatalystSeedH

/-! # Emit the two canonical catalyst seed sign clocks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The only gate in each of the second and third template clocks is
an S on the distinguished binary seed wire. -/
theorem canonicalKappaProgram_sign (k : ℕ) (j : Fin 2) :
    ((canonicalKappaProgram k)[j.val+1]?.getD idle).gates = [.S (.inr (.inl (.inl ())))] := by
  fin_cases j <;> rfl

/-- The ordinal is read from the fixed explicit template chart. -/
def canonicalSignOrdinal (arity : ℕ) : ℕ :=
  (Fintype.equivFin (CatalystSplitting.PrepInput (arity-1)) (.inl ())).val

def canonicalSignSlot {c : ActiveChain} (a : CatalystSite c) : CanonicalSeedSlots c := ⟨a,.inl ()⟩

private def canonicalSignGate (k : ℕ) (address : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 1)) (indexedUnaryValue k address)

/-- Either sign clock reads one original graph key per catalyst and applies
S on the canonical template's sign seed at its computed physical address. -/
@[no_expose] def rawCanonicalSignS (bound : ℕ) (ambient : Query) : Transducer :=
  let limit := graphKeyLimitQuery bound
  let k := limit.outputDegree
  let edge := positionQuery k
  let ordinal := catalystSizeQuery (catalystSiteArityQuery k edge) canonicalSignOrdinal (max bound 5)
  let address := rawCanonicalSeedAddress k bound ambient edge ordinal
  selectedGateRowSerializer limit (catalystSiteAdmitted k bound edge) (canonicalSignGate k address)

private theorem catalystIndexToRoster {c : ActiveChain} (old : c.Register → ℕ) (n : ℕ) :
    (List.range n).filterMap (catalystSiteAtKey old) = catalystSiteRoster old n := by
  unfold catalystSiteRoster graphEdgesInKeyOrder
  generalize List.range n = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons]
    cases found : graphEdgeAtKey old i with
    | none => simpa only [catalystSiteAtKey,found,Option.filter_none,Option.map_none] using ih
    | some p =>
      by_cases good : catalystRepTest p = true
      · simp only [catalystSiteAtKey,found,Option.filter_some,good,ite_true,Option.map_some,List.filter_cons,
          eq_self,List.map_cons]
        exact congrArg (graphCatalystSite p :: ·) ih
      · have bad := Bool.eq_false_iff.mpr good
        simpa only [catalystSiteAtKey,found,Option.filter_some,bad,Bool.false_eq_true,ite_false,
          Option.map_none,List.filter_cons] using ih

/-- The literal native row is the uniform parallel sign stage on every
canonical catalyst site, with no supplied site or scratch-description tape. -/
theorem rawCanonicalSignS_output (bound : ℕ) (ambient : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (n : ℕ) (base : ambient.eval (mergeTape cuts (encodedBanks c name)) 0 = n) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun a : c.Register => name a.val
    let place := canonicalCatalystAllocation old (inj.comp Subtype.val_injective) n
    let sites := catalystSiteRoster old ((graphKeyLimitQuery bound).eval t 0)
    (rawCanonicalSignS bound ambient).output t = Input.ofList (putList putGate
      (sites.map fun a => GateCode.S (place (.inr (.inl (canonicalSignSlot a)))).val)) := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let place := canonicalCatalystAllocation old oldInj n
  let limit := graphKeyLimitQuery bound
  let k := limit.outputDegree
  let edge := positionQuery k
  let ordinal := catalystSizeQuery (catalystSiteArityQuery k edge) canonicalSignOrdinal (max bound 5)
  let address := rawCanonicalSeedAddress k bound ambient edge ordinal
  let count := limit.eval t 0
  let flag := catalystSiteAdmitted k bound edge
  let gate (a : CatalystSite c) := GateCode.S (place (.inr (.inl (canonicalSignSlot a)))).val
  let codes (i : Fin count) := ((catalystSiteAtKey old i.val).map gate).toList
  have room (i : Fin count) : i.val < (t.length+2)^k := i.isLt.trans (limit.eval_lt t 0)
  have selected (i : Fin count) : flag.eval t i.val = (decide (codes i ≠ [])).toNat := by
    change (catalystSiteAdmitted k bound edge).eval t i.val = _
    rw [catalystSiteAdmitted_eval k bound edge c name inj cuts table hd hro bounded i.val (room i),positionQuery_eval _ _ _ (room i)]
    unfold codes catalystSiteAtKey
    cases found : graphEdgeAtKey old i.val with
    | none => rfl
    | some p => cases decideEq : catalystRepTest p <;> simp only [Option.filter_some, decideEq, Bool.false_eq_true,
        ite_false,ite_true,Option.map_none,Option.map_some,Option.toList_none,Option.toList_some,
        Option.getD_some,reduceCtorEq,ne_eq,not_true_eq_false,decide_false,not_false_eq_true,decide_true]
  have atMostOne (i : Fin count) : (codes i).length ≤ 1 := by
    unfold codes
    cases catalystSiteAtKey old i.val <;> simp
  have exactAt (i : Fin count) (nonempty : codes i ≠ []) :
      indexedOutput k (canonicalSignGate k address) t i.val = Input.ofList ((codes i).flatMap putGate) := by
    cases found : catalystSiteAtKey old i.val with
    | none => exact False.elim (nonempty (by simp [codes,found]))
    | some a =>
      have key := (catalystSiteAtKey_eq_some old oldInj i.val a).mp found
      have pos : edge.eval t i.val = catalystSiteKey old a := (positionQuery_eval _ _ _ (room i)).trans key.symm
      have ar : (catalystSiteArityQuery k edge).eval t i.val = catalystSiteArity a := by
        rw [catalystSiteArityQuery_eval k edge c name cuts hd hro (catalystSiteEdge a) t i.val rfl (room i) pos,
          graphCatalystSite_roundtrip]
      have ord : ordinal.eval t i.val = (Fintype.equivFin _ (canonicalSignSlot a).2).val := by
        change (catalystSizeQuery (catalystSiteArityQuery k edge) canonicalSignOrdinal (max bound 5)).eval t i.val = _
        rw [catalystSizeQuery_eval _ _ _ _ _ (ar.symm ▸ catalystSiteArity_le a bounded),ar]
        rfl
      have addr : address.eval t i.val = (place (.inr (.inl (canonicalSignSlot a)))).val :=
        rawCanonicalSeedAddress_eval k bound ambient edge ordinal c name inj cuts table hd hro bounded i.val (room i)
          n (canonicalSignSlot a) base pos ord
      rw [canonicalSignGate,indexedJoin_output _ _ _ _ _ (room i),indexedUnaryValue_output _ _ _ _ (room i),
        indexedUnaryValue_output _ _ _ _ (room i),smallQuery_eval,addr,Input.append_ofList]
      simp only [codes,found,Option.map_some,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
  change (selectedGateRowSerializer limit flag (canonicalSignGate k address)).output t = _
  rw [selectedGateRowSerializer_output limit flag (canonicalSignGate k address) t codes selected atMostOne exactAt]
  congr 2
  change (List.finRange count).flatMap codes = (catalystSiteRoster old count).map gate
  rw [← catalystIndexToRoster,List.map_filterMap,← List.map_coe_finRange_eq_range]
  simp only [List.filterMap_map,Function.comp_def]
  exact (List.filterMap_eq_flatMap_toList _ _).symm

theorem rawCanonicalSignS_workspace (bound : ℕ) (ambient : Query) :
    ∃ C, ∀ n, (rawCanonicalSignS bound ambient).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawCanonicalSignS bound ambient).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
