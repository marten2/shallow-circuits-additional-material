module

public import DepthReduction.Uniform.NativeSeedFrame
public import DepthReduction.Uniform.TerminalOrdinaryElimination

/-! # Read-only names from a native source's own cut table -/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedReadOnly

open Circuit CircuitCode SerializedScan Manuscript TerminalMergeRecords TerminalNameFlatten
  TerminalMergeReceiver TerminalSerializedChain TerminalSeedSerialize TerminalSourceNamedFrame
  SerializedSeedNames TerminalOrdinaryElimination NativeSeedFrame

def nativeRelayRaw : Transducer := sourceMergeFrame logicalWidthQuery emitBanks

theorem nativeRelayRaw_output {n : ℕ} (p : Program (Fin n))
    (pos : 0 < n) :
    let values := numericSeedBanks (relayBanks p)
    nativeRelayRaw.output (Input.ofList (encode p).bits) = mergeTape (sourceCuts true n values) values :=
  sourceMergeFrame_output logicalWidthQuery emitBanks _ n _ (sourceWidth_accepted (read_encode_bits p))
    (emitBanks_output p pos)

def nativeAnyCut : Query := .pullback probeAnyCut nativeRelayRaw.lengthQuery nativeRelayRaw.bitQuery

private theorem nativeRelay_name_fits {n : ℕ} (p : Program (Fin n))
    (w : (relayChain (ofOrdinary p)).Register) :
    let values := numericSeedBanks (relayBanks p)
    wireName w.val < (mergeTape (sourceCuts true n values) values).length+1 := by
  let raw := relayBanks p
  let values := numericSeedBanks raw
  let cuts := sourceCuts true n values
  have mem : w.val ∈ (relayChain (ofOrdinary p)).banks.flatMap List.flatten :=
    List.mem_toFinset.mp w.property
  have rawMem : w.val ∈ raw.flatMap List.flatten :=
    (supportPerm (relayBanks_perm p)).mem_iff.mpr mem
  have names : wireName w.val ∈ flatNames values := by
    rw [flatNames_numericSeedBanks]
    exact List.mem_map_of_mem rawMem
  have inside : wireName w.val ∈ flatNames (cuts::values) := List.mem_append_right _ names
  have h := (payloadNameBound _ inside).trans (nested_payload_bound (cuts::values))
  exact h.trans (Nat.le_succ _)

theorem nativeAnyCut_eval {n : ℕ} (p : Program (Fin n))
    (pos : 0 < n)
    (w : (relayChain (ofOrdinary p)).Register) :
    let t := Input.ofList (encode p).bits
    nativeAnyCut.eval t (wireName w.val) = 0 ↔ Elim.ReadOnly (relayChain (ofOrdinary p)) w.val := by
  dsimp only
  let values := numericSeedBanks (relayBanks p)
  let cuts := sourceCuts true n values
  change probeAnyCut.eval (nativeRelayRaw.output (Input.ofList (encode p).bits)) (wireName w.val) = 0 ↔ _
  rw [nativeRelayRaw_output p pos,
    probeAnyCut_eval cuts values (wireName w.val) (nativeRelay_name_fits p w)]
  have exactCut (i : ℕ) :
      rawCut cuts i (wireName w.val) = (relayChain (ofOrdinary p)).cut i w.val :=
    rawCut_relay_perm (ofOrdinary p) (relayBanks p) (relayBanks_perm p) i w
  constructor
  · intro h i
    by_contra! on
    have yes := (anyCut_iff cuts (wireName w.val)).mpr
      ⟨i,(exactCut i).trans (Bool.eq_true_of_not_eq_false on)⟩
    simp [yes] at h
  · intro h
    cases hit : cuts.any (usesTerm (wireName w.val)) with
    | false => rfl
    | true =>
      obtain ⟨i,on⟩ := (anyCut_iff cuts (wireName w.val)).mp hit
      exact (Bool.false_ne_true ((h i).symm.trans ((exactCut i).symm.trans on))).elim


def nativeEliminatedLiteral (wire bank mono : Query) : Query :=
  chooseQuery (eqQuery (.reindex nativeAnyCut wire) (smallQuery 0))
    (pairQuery (smallQuery 1) (pairQuery wire (pairQuery bank mono)))
    (pairQuery (smallQuery 0) wire)

/-- One read-only elimination payload from the native source. The
bank and monomial queries refer to the same exact site as the literal. -/
theorem nativeEliminatedLiteral_eval {n : ℕ} (p : Program (Fin n))
    (pos : 0 < n)
    (v : OccurrenceGraph.Site (relayChain (ofOrdinary p)).banks)
    (a : {a // a ∈ OccurrenceGraph.term (relayChain (ofOrdinary p)).banks v})
    (wire bank mono : Query) (i : ℕ)
    (wVal : wire.eval (Input.ofList (encode p).bits) i = wireName a.val)
    (bVal : bank.eval (Input.ofList (encode p).bits) i = v.1.val)
    (mVal : mono.eval (Input.ofList (encode p).bits) i = v.2.val) :
    (nativeEliminatedLiteral wire bank mono).eval (Input.ofList (encode p).bits) i =
      eliminatedName wireName (Elim.lit (relayChain (ofOrdinary p)) v a) := by
  classical
  let t := Input.ofList (encode p).bits
  change wire.eval t i = _ at wVal
  change bank.eval t i = _ at bVal
  change mono.eval t i = _ at mVal
  let key := eqQuery (.reindex nativeAnyCut wire) (smallQuery 0)
  have test : key.eval t i = (decide (Elim.ReadOnly (relayChain (ofOrdinary p)) a.val)).toNat := by
    rw [show key = eqQuery (.reindex nativeAnyCut wire) (smallQuery 0) from rfl,
      eqQuery_eval,smallQuery_eval]
    change (decide (nativeAnyCut.eval t (wire.eval t i) = 0)).toNat = _
    rw [wVal]
    have same : nativeAnyCut.eval t (wireName a.val) = 0 ↔
        Elim.ReadOnly (relayChain (ofOrdinary p)) a.val :=
      nativeAnyCut_eval p pos ⟨a.val, Elim.wire_of_term a.property⟩
    exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using same))
  have fit : key.eval t i ≤ 1 := test ▸ Bool.toNat_le _
  change (chooseQuery key _ _).eval t i = _
  rw [chooseQuery_eval _ _ _ _ _ fit,test]
  by_cases h : Elim.ReadOnly (relayChain (ofOrdinary p)) a.val
  · rw [Elim.lit,dite_eq_left h]
    simp only [h,decide_true,Bool.toNat_true,ite_true,
      eliminatedName,pairQuery_eval,smallQuery_eval,wVal,bVal,mVal,monoName,siteMono]
  · rw [Elim.lit,dite_eq_right h]
    simp only [h,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false,
      eliminatedName,pairQuery_eval,smallQuery_eval,wVal]

end DepthReduction.Uniform.NativeSeedReadOnly
