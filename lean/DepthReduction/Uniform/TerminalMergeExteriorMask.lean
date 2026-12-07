module

public import DepthReduction.Uniform.TerminalMergeExteriorPair
public import DepthReduction.Uniform.TerminalMergeExteriorRouting

/-! # Scan fresh work descriptors for the whole routing Hadamard mask -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Pair PairData TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalNamedCut TerminalMergeSchedule TerminalSeedSerialize PairingQueries
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The factor-coded work descriptor denotes this actual fresh resource. -/
def exteriorWorkResource {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J) : Res c :=
  .inl ⟨J,⟨PairWire.work (P := pairData c J) a,rfl⟩⟩

private def workRoutingCandidate (outgoing : Bool) (k : ℕ) (resolve : ℕ → Query → Query) : Query :=
  let d := exteriorPairCount.outputDegree
  let slot := packedOffset k d
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire (k+d) slot
  let code := exteriorWorkCode pair wire
  andQuery (exteriorPairAdmitted pair wire)
    (andQuery (exteriorWorkRouting outgoing code) (eqQuery (resolve (k+d) code) (packedRequest k d)))

/-- Match a physical wire against the source-derived work roster. This
uses a forward endpoint resolver, including its inactive-work branch. -/
@[no_expose] def freshWorkRoutingMask (outgoing : Bool) (k : ℕ) (resolve : ℕ → Query → Query) : Query :=
  lessQuery (smallQuery 0) (indexedAllocationSum k exteriorPairCount (workRoutingCandidate outgoing k resolve))

def exteriorWorkHadamard (c : ActiveChain) (outgoing : Bool) (w : Res c) : Bool :=
  if outgoing then retiringW2 c (.inr w) else cInHadamard c (.inr w)

set_option maxHeartbeats 650000 in
theorem freshWorkRoutingMask_eval (outgoing : Bool) (k n : ℕ) (resolve : ℕ → Query → Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c)
    (place : Res c ↪ Fin n) (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (resolveWork : let d := exteriorPairCount.outputDegree
      let t := mergeTape cuts (encodedBanks c name)
      ∀ (J : Fin (nPairs c)) (a : ActiveY c J) (p : ℕ),
        p < (t.length+2)^(k+d) →
        (exteriorWorkCode (exteriorSlotPair (packedOffset k d))
          (exteriorSlotWire (k+d) (packedOffset k d))).eval t p =
          factorPositionCode (fun x : c.Register => name x.val) (workPos J a) →
        (resolve (k+d) (exteriorWorkCode (exteriorSlotPair (packedOffset k d))
          (exteriorSlotWire (k+d) (packedOffset k d)))).eval t p = (place (exteriorWorkResource J a)).val) :
    (freshWorkRoutingMask outgoing k resolve).eval (mergeTape cuts (encodedBanks c name)) r =
      (decide (∃ w : Res c, (place w).val = r ∧ exteriorWorkHadamard c outgoing w = true)).toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  let d := exteriorPairCount.outputDegree
  let both := fun J : Fin (nPairs c) => fun q : Fin (activeNames c).length =>
    let x := (activeDepthLayout c).symm q
    if valid : inPair c J.val x.val = true then
      let a : ActiveY c J := ⟨x,valid⟩
      exteriorWorkHadamard c outgoing (exteriorWorkResource J a) &&
        decide ((place (exteriorWorkResource J a)).val = r)
    else false
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin (nPairs c * (activeNames c).length) :=
    finProdFinEquiv
  have size := exteriorPairCount_eval c name inj cuts r
  have atSlot (j : Fin (nPairs c * (activeNames c).length)) :
      (workRoutingCandidate outgoing k resolve).eval t (addressOf t d r j.val) =
        (both (E.symm j).1 (E.symm j).2).toNat := by
    let J := (E.symm j).1
    let q := (E.symm j).2
    let x := (activeDepthLayout c).symm q
    let p := addressOf t d r j.val
    let slot := packedOffset k d
    let code := exteriorWorkCode (exteriorSlotPair slot) (exteriorSlotWire (k+d) slot)
    have bounds : j.val < (t.length+2)^d := j.isLt.trans (size ▸ exteriorPairCount.eval_lt t r)
    have room' : p < (t.length+2)^(k+d) := by
      have hr : r < (t.length+2)^k := room
      simpa only [p,addressOf,Query.requestAddress,Nat.mod_eq_of_lt hr] using
        Query.requestAddress_lt (degree := k) (request := r) bounds
    obtain ⟨parent,loc⟩ := packedSplit_eval k d t r j.val room bounds
    have split : J.val * (activeNames c).length+q.val = j.val := by
      have ordinal := congrArg Fin.val (E.apply_symm_apply j)
      change q.val + (activeNames c).length * J.val = j.val at ordinal
      simpa only [Nat.add_comm,Nat.mul_comm] using ordinal
    obtain ⟨jVal,qVal,wVal⟩ := exteriorSlot_eval (k+d) slot c name inj cuts p room' J q (loc.trans split.symm)
    have guard := exteriorPairAdmitted_eval (exteriorSlotPair slot) (exteriorSlotWire (k+d) slot)
      c name inj cuts table J x p jVal wVal
    change (andQuery (exteriorPairAdmitted (exteriorSlotPair slot) (exteriorSlotWire (k+d) slot))
      (andQuery (exteriorWorkRouting outgoing code) (eqQuery (resolve (k+d) code) (packedRequest k d)))).eval
        t p = (both J q).toNat
    by_cases inside : inPair c J.val x.val = true
    · let a : ActiveY c J := ⟨x,inside⟩
      have nameVal := exteriorWorkCode_eval (exteriorSlotPair slot) (exteriorSlotWire (k+d) slot)
        c (fun u => name u.val) J a t p jVal wVal
      have computed : (exteriorWorkRouting outgoing code).eval t p =
          (exteriorWorkHadamard c outgoing (exteriorWorkResource J a)).toNat :=
        exteriorWorkRouting_eval outgoing code c name inj cuts table hd _ p nameVal
      have assigned := resolveWork J a p room' nameVal
      have eq : (eqQuery (resolve (k+d) code) (packedRequest k d)).eval t p =
          (decide ((place (exteriorWorkResource J a)).val = r)).toNat := by
        rw [eqQuery_eval,assigned,parent]
      rw [andQuery_eval guard (andQuery_eval computed eq)]
      simp only [inside,Bool.true_and,both,J,q,x,a,dite_eq_left]
    · change (exteriorPairAdmitted (exteriorSlotPair slot) (exteriorSlotWire (k+d) slot)).eval t p * _ = _
      rw [guard,Bool.eq_false_iff.mpr inside]
      simp [both,J,q,x,inside]
  have total : (indexedAllocationSum k exteriorPairCount (workRoutingCandidate outgoing k resolve)).eval t r =
      ∑ j : Fin (nPairs c * (activeNames c).length), (both (E.symm j).1 (E.symm j).2).toNat := by
    rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => atSlot j
  change (lessQuery (smallQuery 0) (indexedAllocationSum k exteriorPairCount
    (workRoutingCandidate outgoing k resolve))).eval t r = _
  rw [lessQuery_eval,smallQuery_eval,total]
  apply congrArg Bool.toNat
  apply decide_eq_decide.mpr
  rw [exteriorPositiveNatBools]
  constructor
  · rintro ⟨j,on⟩
    let J := (E.symm j).1
    let x := (activeDepthLayout c).symm (E.symm j).2
    change (if v : inPair c J.val x.val = true then _ else false) = true at on
    split at on
    · rename_i valid
      let a : ActiveY c J := ⟨x,valid⟩
      have ⟨route,eq⟩ := Bool.and_eq_true_iff.mp on
      exact ⟨exteriorWorkResource J a,of_decide_eq_true eq,route⟩
    · contradiction
  · rintro ⟨w,eq,on⟩
    rcases w with ⟨J,⟨w,notData⟩⟩ | ⟨w,j⟩ | b | x
    case inl =>
      cases w
      case work a =>
        let q := activeDepthLayout c (show ActiveY c J from a).val
        let j := E (J,q)
        refine ⟨j,?_⟩
        have hit : E.symm j = (J,q) := E.symm_apply_apply _
        rw [hit]
        have rank : (activeDepthLayout c).symm q = (show ActiveY c J from a).val :=
          (activeDepthLayout c).symm_apply_apply _
        simpa only [both,rank,dite_eq_left a.property,Bool.and_eq_true,decide_eq_true_eq,exteriorWorkResource] using And.intro on eq
      all_goals cases outgoing <;> simp [exteriorWorkHadamard,cInHadamard,retiringW2] at on
    all_goals cases outgoing <;> simp [exteriorWorkHadamard,cInHadamard,retiringW2] at on

end

end DepthReduction.Uniform.TerminalMergeReceiver
