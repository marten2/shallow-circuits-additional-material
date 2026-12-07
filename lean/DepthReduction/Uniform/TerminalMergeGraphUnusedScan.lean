module

public import DepthReduction.Uniform.TerminalMergeIndexedGraphPosition
public import DepthReduction.Uniform.TerminalMergeGraphEndpointCoverage

/-! # Count smaller unused catalyst heads by a finite source-key scan -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def lowerUnusedGraphEndpoint (k : ℕ) (banks : Transducer) (target edge : Query) (second : Bool) : Query :=
  let ctrl := graphControlKey second edge
  andQuery (notQuery (mergeNameOccursQuery k banks ctrl)) (lessQuery ctrl target)

private def unusedGraphContribution (k bound : ℕ) (banks : Transducer) (limit target : Query) : Query :=
  let d := limit.outputDegree
  let edge := packedOffset k d
  let upper := Query.arithAt .add edge (smallQuery 1)
  let focus := Query.reindex target (packedRequest k d)
  let degree := k+d
  let on := Query.arithAt .sub (indexedGraphPortRank degree bound upper) (indexedGraphPortRank degree bound edge)
  .arithAt .mul on (.arithAt .add (lowerUnusedGraphEndpoint degree banks focus edge false)
    (lowerUnusedGraphEndpoint degree banks focus edge true))

/-- The scan uses no edge records as advice. A bounded key is an actual
source graph edge exactly when its source rank rises at the next key. -/
@[no_expose] def unusedGraphCountBefore (k bound : ℕ) (banks : Transducer) (limit target : Query) : Query :=
  indexedAllocationSum k limit (unusedGraphContribution k bound banks limit target)

theorem unusedGraphCountBefore_eval (k bound : ℕ) (banks : Transducer) (limit target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (rows : List (Poly (Pos c)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : c.Register => name x.val))))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (covers : ∀ p : GraphPort c, graphPortKey (fun x : c.Register => name x.val) p <
      limit.eval (mergeTape cuts (encodedBanks c name)) r) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun x : c.Register => name x.val
    (unusedGraphCountBefore k bound banks limit target).eval t r =
      (Finset.univ.filter fun p : Bool × GraphPort c =>
        Sum.inl (graphControlHead p.1 p.2) ∉ retireRoster rows ∧
        factorPositionCode old (.inr (.inl (graphControlHead p.1 p.2))) < target.eval t r).card := by
  classical
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let d := limit.outputDegree
  let degree := k+d
  let lo := packedOffset k d
  let hi := Query.arithAt .add lo (smallQuery 1)
  let focus := Query.reindex target (packedRequest k d)
  let E := GraphPort c
  let key := graphPortKey old
  let goal (p : Bool × E) :=
    Sum.inl (graphControlHead p.1 p.2) ∉ retireRoster rows ∧
      factorPositionCode old (.inr (.inl (graphControlHead p.1 p.2))) < target.eval t r
  let weight (p : E) := (decide (goal (false,p))).toNat + (decide (goal (true,p))).toNat
  have room' : r < (t.length+2)^k := room
  have per (i : ℕ) (valid : i < limit.eval t r) :
      (unusedGraphContribution k bound banks limit target).eval t (addressOf t d r i) =
        ∑ p : E, if key p = i then weight p else 0 := by
    let j := addressOf t d r i
    have fit : i < (t.length+2)^d := valid.trans (limit.eval_lt t r)
    have packed : j < (t.length+2)^degree := by
      simpa only [j,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room',degree] using
        Query.requestAddress_lt (degree := k) (request := r) fit
    have values := packedSplit_eval k d t r i room' fit
    have lower : lo.eval t j = i := values.2
    have upper : hi.eval t j = i+1 := by
      change lo.eval t j + (smallQuery 1).eval t j = _
      rw [lower,smallQuery_eval]
    have front : focus.eval t j = target.eval t r := by
      change target.eval t ((packedRequest k d).eval t j) = _
      rw [show (packedRequest k d).eval t j = r from values.1]
    let lowSet := Finset.univ.filter fun p : E => key p < i
    let eqSet := Finset.univ.filter fun p : E => key p = i
    have either : (Finset.univ.filter fun p : E => key p < i+1) = lowSet ∪ eqSet := by
      ext p
      simp only [lowSet,eqSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
      omega
    have separate : Disjoint lowSet eqSet := by
      rw [Finset.disjoint_left]
      simp only [lowSet,eqSet,Finset.mem_filter,Finset.mem_univ,true_and]
      intro p h₁ h₂
      omega
    have rankDiff :
        (indexedGraphPortRank degree bound hi).eval t j - (indexedGraphPortRank degree bound lo).eval t j = eqSet.card := by
      rw [show (indexedGraphPortRank degree bound hi).eval t j = _ from
        indexedGraphPortRank_eval degree bound hi c name inj cuts table hd hro bounded j packed,upper,
        show (indexedGraphPortRank degree bound lo).eval t j = _ from
          indexedGraphPortRank_eval degree bound lo c name inj cuts table hd hro bounded j packed,lower]
      change (Finset.univ.filter fun p : E => key p < i+1).card - lowSet.card = _
      rw [either,Finset.card_union_of_disjoint separate,Nat.add_sub_cancel_left]
    change ((indexedGraphPortRank degree bound hi).eval t j - (indexedGraphPortRank degree bound lo).eval t j) *
      ((lowerUnusedGraphEndpoint degree banks focus lo false).eval t j +
        (lowerUnusedGraphEndpoint degree banks focus lo true).eval t j) = _
    rw [rankDiff,← Finset.sum_filter]
    change eqSet.card * ((lowerUnusedGraphEndpoint degree banks focus lo false).eval t j +
      (lowerUnusedGraphEndpoint degree banks focus lo true).eval t j) = ∑ p ∈ eqSet, weight p
    by_cases present : ∃ p : E, key p = i
    · obtain ⟨p,hp⟩ := present
      have unique : eqSet = {p} := by
        ext q
        simp only [eqSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        exact ⟨fun h => graphPortKey_injective old oldInj (h.trans hp.symm),fun h => h ▸ hp⟩
      have found (b : Bool) : (lowerUnusedGraphEndpoint degree banks focus lo b).eval t j = (decide (goal (b,p))).toNat := by
        let ctl := graphControlKey b lo
        let w : Res c := .inl (graphControlHead b p)
        let actual := encodedBanks (factorChildChain rows) (factorPositionCode old)
        have code : ctl.eval t j = factorPositionCode old (.inr w) := graphControlKey_eval b lo t j c old p (lower.trans hp.symm)
        have live : (mergeNameOccursQuery degree banks ctl).eval t j = (decide (w ∈ retireRoster rows)).toNat := by
          rw [mergeNameOccursQuery_eval degree banks ctl t actual bankExact j packed,code,
            decide_eq_decide.mpr (prepHeadBank_mem rows old oldInj w)]
        have less : (lessQuery ctl focus).eval t j = (decide (factorPositionCode old (.inr w) < target.eval t r)).toNat := by
          rw [lessQuery_eval,code,front]
        change (andQuery (notQuery (mergeNameOccursQuery degree banks ctl)) (lessQuery ctl focus)).eval t j = _
        rw [andQuery_eval (notQuery_eval live) less]
        rw [Bool.decide_and]
        rfl
      rw [unique,Finset.card_singleton,Nat.one_mul,Finset.sum_singleton,found false,found true]
    · have empty : eqSet = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p mem
        exact present ⟨p,(Finset.mem_filter.mp mem).2⟩
      rw [empty,Finset.card_empty,Nat.zero_mul,Finset.sum_empty]
  change (indexedAllocationSum k limit _).eval t r = _
  rw [indexedAllocationSum_eval _ _ _ _ _ room,
    Finset.sum_congr rfl (fun i hi => per i (Finset.mem_range.mp hi)),Finset.sum_comm]
  have once (p : E) : (∑ i ∈ Finset.range (limit.eval t r), if key p = i then weight p else 0) = weight p := by
    rw [Finset.sum_eq_single (key p)]
    · simp
    · intro i _ ne
      exact ite_eq_right (Ne.symm ne)
    · intro off
      exact (off (Finset.mem_range.mpr (covers p))).elim
  rw [Finset.sum_congr rfl (fun p _ => once p),Finset.card_filter,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  change weight p = ∑ b : Bool, if goal (b,p) then 1 else 0
  rw [Fintype.sum_bool]
  by_cases a : goal (false,p) <;> by_cases b : goal (true,p) <;> simp [weight,a,b]

theorem unusedGraphCountBefore_workspace (k bound : ℕ) (banks : Transducer) (limit target : Query) :
    ∃ C, ∀ n, (unusedGraphCountBefore k bound banks limit target).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(unusedGraphCountBefore k bound banks limit target).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
