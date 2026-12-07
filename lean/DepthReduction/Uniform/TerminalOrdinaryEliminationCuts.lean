module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationOrder

/-! # Exact cut membership after ordinary read-only elimination

Old wires keep their cut membership. A literal copy's unique cut
comes from the source bank of its occurrence. These checks operate
on the emitted source cut table and the same ordered copy coordinates
as the eliminated bank compiler.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode Manuscript TerminalNameFlatten TerminalSourceOrdinaryFrame TerminalSourceNamedFrame
  TerminalSeedSerialize SerializedSeedNames TerminalMergeRecords

def oldCutAddress (boundary name : Query) : Query :=
  let width : Query := .arithAt .add (.reindex ordinaryRelayRaw.lengthQuery (smallQuery 0)) (smallQuery 1)
  .arithAt .add (.arithAt .mul boundary width) name

def orderedOldCutQuery (boundary name : Query) : Query :=
  .reindex (.pullback probeCut ordinaryRelayRaw.lengthQuery ordinaryRelayRaw.bitQuery)
    (oldCutAddress boundary name)

private theorem oldName_bound {n : ℕ} (p : Program (Fin n))
    (a : (orderedRelayChain p).Register) :
    let values := numericSeedBanks (tapeRelayBanks p)
    wireName a.val < (mergeTape (sourceCuts true n values) values).length+1 := by
  let values := numericSeedBanks (tapeRelayBanks p)
  let cuts := sourceCuts true n values
  have mem : a.val ∈ (tapeRelayBanks p).flatMap List.flatten := List.mem_toFinset.mp a.property
  have numeric : wireName a.val ∈ flatNames values := by
    rw [flatNames_numericSeedBanks]
    exact List.mem_map_of_mem mem
  have inside : wireName a.val ∈ flatNames (cuts::values) := List.mem_append_right _ numeric
  have h := (payloadNameBound _ inside).trans (nested_payload_bound (cuts::values))
  exact h.trans (Nat.le_succ _)

theorem orderedOldCutQuery_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (a : (orderedRelayChain p).Register) (boundary name : Query) (idx b : ℕ)
    (bFit : b ≤ (tapeRelayBanks p).length)
    (bVal : boundary.eval (Input.ofList (encode p).bits) idx = b)
    (aVal : name.eval (Input.ofList (encode p).bits) idx = wireName a.val) :
    (orderedOldCutQuery boundary name).eval (Input.ofList (encode p).bits) idx =
      ((orderedRelayChain p).cut b a.val).toNat := by
  let t := Input.ofList (encode p).bits
  let values := numericSeedBanks (tapeRelayBanks p)
  let cuts := sourceCuts true n values
  let raw := mergeTape cuts values
  have parsed : ordinaryRelayRaw.output t = raw := ordinaryRelayRaw_output p ordinary
  have length : ordinaryRelayRaw.lengthQuery.eval t 0 = raw.length := congrArg Input.length parsed
  have bRoom : b ≤ raw.length := by
    have enough : values.length+1 ≤ raw.length := by
      simp [raw,mergeTape,nestedNameTape,Input.ofList,putList,putNat]
    have same : values.length = (tapeRelayBanks p).length := by simp [values,numericSeedBanks]
    omega
  have index : (oldCutAddress boundary name).eval t idx = mergePosition raw b (wireName a.val) := by
    change boundary.eval t idx = b at bVal
    change name.eval t idx = _ at aVal
    simp only [oldCutAddress,Query.eval,Arith.eval,bVal,aVal,smallQuery_eval,length,mergePosition]
  change probeCut.eval (ordinaryRelayRaw.output t) ((oldCutAddress boundary name).eval t idx) = _
  have nm := oldName_bound p a
  have posFit : mergePosition raw b (wireName a.val) < (raw.length+2)^4 :=
    mergePosition_bound raw b (wireName a.val) (by omega) nm
  rw [parsed,index,probeCut_eval cuts values b (wireName a.val) nm posFit]
  have wire : a.val ∈ (relayChain (ofOrdinary p)).wires := by
    rw [← orderedRelay_wires p ordinary]
    exact a.property
  exact congrArg Bool.toNat (rawCut_relay_perm (ofOrdinary p) (tapeRelayBanks p)
    (tapeRelayBanks_perm p ordinary) b ⟨a.val,wire⟩)

def eliminatedCutQuery (tag boundary name origin : Query) : Query :=
  chooseQuery tag (eqQuery boundary (.arithAt .add origin (smallQuery 1)))
    (orderedOldCutQuery boundary name)

theorem eliminatedCutQuery_old {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (a : (orderedRelayChain p).Register) (tag boundary name origin : Query) (idx b : ℕ)
    (bFit : b ≤ (tapeRelayBanks p).length)
    (tagVal : tag.eval (Input.ofList (encode p).bits) idx = 0)
    (bVal : boundary.eval (Input.ofList (encode p).bits) idx = b)
    (aVal : name.eval (Input.ofList (encode p).bits) idx = wireName a.val) :
    (eliminatedCutQuery tag boundary name origin).eval (Input.ofList (encode p).bits) idx =
      (Elim.elimCut (orderedRelayChain p) b (.inl a)).toNat := by
  unfold eliminatedCutQuery
  rw [chooseQuery_eval _ _ _ _ _ (by rw [tagVal]; decide),tagVal,ite_eq_right Nat.zero_ne_one]
  exact orderedOldCutQuery_eval p ordinary a boundary name idx b bFit bVal aVal

theorem eliminatedCutQuery_copy {n : ℕ} (p : Program (Fin n))
    (a : Elim.roCopies (orderedRelayChain p)) (tag boundary name origin : Query) (idx b : ℕ)
    (tagVal : tag.eval (Input.ofList (encode p).bits) idx = 1)
    (bVal : boundary.eval (Input.ofList (encode p).bits) idx = b)
    (oVal : origin.eval (Input.ofList (encode p).bits) idx = a.val.2.1.val) :
    (eliminatedCutQuery tag boundary name origin).eval (Input.ofList (encode p).bits) idx =
      (Elim.elimCut (orderedRelayChain p) b (.inr a)).toNat := by
  unfold eliminatedCutQuery
  rw [chooseQuery_eval _ _ _ _ _ (by rw [tagVal]),tagVal,ite_eq_left rfl,
    eqQuery_eval,bVal]
  change (decide (b = origin.eval (Input.ofList (encode p).bits) idx +
    (smallQuery 1).eval (Input.ofList (encode p).bits) idx)).toNat =
    (b == a.val.2.1.val+1).toNat
  rw [oVal,smallQuery_eval]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,beq_iff_eq]


/-- Canonical cut rows of the eliminated ordered chain. This gives a
framing specification for the cut queries. -/
noncomputable def orderedEliminatedCuts {n : ℕ} (p : Program (Fin n)) : List (List ℕ) :=
  encodedCuts (Elim.elimChain (orderedRelayChain p)) (eliminatedName wireName)

theorem orderedEliminatedCuts_valid {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    CutTable (Elim.elimChain (orderedRelayChain p)) (eliminatedName wireName)
      (orderedEliminatedCuts p) :=
  encodedCuts_valid _ _ (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective)
    (orderedEliminated_isHD p ordinary)

theorem orderedEliminatedCuts_length {n : ℕ} (p : Program (Fin n)) :
    (orderedEliminatedCuts p).length = (orderedEliminatedBanks p).length+1 := by
  simp only [orderedEliminatedCuts,encodedCuts,List.length_map,List.length_range,Elim.elim_length,
    orderedEliminatedBanks_length,orderedRelayChain,tapeRelayBanks_length]

end DepthReduction.Uniform.TerminalOrdinaryElimination
