module

public import DepthReduction.Uniform.TerminalMergeRetiredRecord
public import DepthReduction.Uniform.TerminalSourceNamedFrame

/-! # Read merge records from emitted relayed banks and cuts

The cut table is generated directly from the actual relayed name
encoding. A supplied checked bank transducer may permute monomials
within a bank, since the merge fields here only query name membership.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeRecords

open CircuitCode Manuscript Paper.Composition TerminalNameFlatten TerminalSerializedChain TerminalSourceNamedFrame
  SerializedSeedNames

def sourceMergeFrame (width : Query) (banks : Transducer) : Transducer :=
  (((unaryStream (.addLengths (emittedBankCount banks) oneValue)).append
    (sourceCutTable true width banks))).append (bankPayload.comp banks)

theorem sourceMergeFrame_output (width : Query) (banks : Transducer) (input : Input) (n : ℕ)
    (values : NamedBanks) (exactWidth : width.eval input 0 = n)
    (exactBanks : banks.output input = nestedNameTape values) :
    (sourceMergeFrame width banks).output input = mergeTape (sourceCuts true n values) values := by
  have one : oneValue.eval input 0 = 1 := by
    change 1 % (input.length+2)^1 = 1
    rw [Nat.pow_one,Nat.mod_eq_of_lt (by omega : 1 < input.length+2)]
  have body : (bankPayload.comp banks).output input = Input.ofList (values.flatMap putBank) := by
    rw [Transducer.comp_output,exactBanks,bankPayload_output]
  simp only [sourceMergeFrame,Transducer.append_output,unaryStream_output,Query.eval,
    emittedBankCount_eval banks input values exactBanks,one,
    sourceCutTable_output true width banks input n values exactWidth exactBanks,
    body,Input.append_ofList,mergeTape,nestedNameTape,putList,List.length_cons,List.flatMap_cons,List.append_assoc]

def sourcePairRecordQuery (width : Query) (banks : Transducer) : Query :=
  let raw := sourceMergeFrame width banks
  .pullback pairRecordQuery raw.lengthQuery raw.bitQuery

theorem sourcePairRecordQuery_eval (width : Query) (banks : Transducer) (input : Input) (n : ℕ)
    (values : NamedBanks) (exactWidth : width.eval input 0 = n)
    (exactBanks : banks.output input = nestedNameTape values) (j name : ℕ)
    (idx : j ≤ (mergeTape (sourceCuts true n values) values).length)
    (wire : name < (mergeTape (sourceCuts true n values) values).length+1) :
    let cuts := sourceCuts true n values
    let raw := mergeTape cuts values
    (sourcePairRecordQuery width banks).eval input (mergePosition raw j name) =
      encodePairRecord (rawInPair cuts values j name) (rawTwoSided cuts values j name)
        (rawOwnedBy cuts values j name) (rawRouteCode values j name) := by
  change pairRecordQuery.eval ((sourceMergeFrame width banks).output input) _ = _
  rw [sourceMergeFrame_output width banks input n values exactWidth exactBanks]
  exact pairRecordQuery_eval _ _ j name idx wire

private theorem anyPairPerm {α : Type} (f : α → Bool) {xs ys : List (List α)}
    (perm : List.Forall₂ List.Perm xs ys) (i : ℕ) :
    ((xs[i]?).getD []).any f = ((ys[i]?).getD []).any f := by
  induction perm generalizing i with
  | nil => rfl
  | cons head tail ih =>
    cases i with
    | zero => exact head.any_eq
    | succ i => exact ih i

theorem rawUse_relay_perm {n : ℕ} (S : Source n) (raw : List (Bank.Poly (Seed.Wire n)))
    (related : List.Forall₂ List.Perm raw (relayChain S).banks) (index : ℕ) (w : Seed.Wire n) :
    rawUse (numericSeedBanks raw) index (wireName w) = uses (relayChain S) index w := by
  unfold rawUse numericSeedBanks uses bankAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  have left : (((raw[index]?).map (List.map (List.map wireName))).getD []).any
      (usesTerm (wireName w)) = ((raw[index]?).getD []).any (·.contains w) := by
    cases raw[index]? <;> simp [usesTerm_encoded wireName wireName_injective,Function.comp_def]
  unfold usesBank
  rw [left]
  exact anyPairPerm _ related index

theorem rawCut_relay_perm {n : ℕ} (S : Source n) (raw : List (Bank.Poly (Seed.Wire n)))
    (related : List.Forall₂ List.Perm raw (relayChain S).banks) (index : ℕ)
    (w : (relayChain S).Register) :
    rawCut (sourceCuts true n (numericSeedBanks raw)) index (wireName w.val) = (relayChain S).cut index w.val := by
  let values := numericSeedBanks raw
  let cuts := sourceCuts true n values
  have length : values.length = (relayChain S).banks.length := (List.length_map ..).trans related.length_eq
  have total : cuts.length = values.length+1 := sourceCuts_length true n values
  change usesTerm (wireName w.val) (cuts[index]?.getD []) = _
  by_cases indexFit : index < values.length+1
  · have hi : index < cuts.length := by rwa [total]
    rw [List.getElem?_eq_getElem hi,Option.getD_some,usesTerm_eq_contains]
    apply Bool.eq_iff_iff.mpr
    have cut := sourceCuts_relay_perm S true raw related w.val ⟨index,indexFit⟩
    simp only [ite_true,Nat.zero_add] at cut
    rw [List.contains_iff_mem]
    change wireName w.val ∈ cuts[index] ↔ relayCut S index w.val = true
    exact ⟨fun hc => (cut.mp hc).2,fun hc => cut.mpr ⟨w.property,hc⟩⟩
  · have hi : cuts.length ≤ index := by rw [total]; omega
    have zero : (relayChain S).cut index w.val = false := by
      have hd := relayChain_isHD S
      cases b : (relayChain S).cut index w.val
      · rfl
      · have h := (hd.inRange w.val index b).2
        omega
    simp [List.getElem?_eq_none hi,usesTerm,zero]

theorem supportPerm {α : Type} {raw original : List (Bank.Poly α)}
    (h : List.Forall₂ List.Perm raw original) :
    (raw.flatMap List.flatten).Perm (original.flatMap List.flatten) := by
  induction h with
  | nil => rfl
  | cons hp _ ih => exact hp.flatten.append ih

private theorem literal_fit (names : List ℕ) (a : ℕ) (mem : a ∈ names) :
    a+1 ≤ (literalFields names).length := by
  induction names with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [literalFields,putNat]
    · have h := ih tail
      simp only [literalFields,List.flatMap_cons,List.length_append] at h ⊢
      exact h.trans (Nat.le_add_left ..)

theorem sourcePairRecordQuery_relayed {n : ℕ} (S : Source n)
    (width : Query) (banks : Transducer) (input : Input) (raw : List (Bank.Poly (Seed.Wire n)))
    (exactWidth : width.eval input 0 = n)
    (exactBanks : banks.output input = nestedNameTape (numericSeedBanks raw))
    (related : List.Forall₂ List.Perm raw (relayChain S).banks)
    (j : Fin (nPairs (relayChain S))) (w : (relayChain S).Register) :
    let values := numericSeedBanks raw
    let tape := mergeTape (sourceCuts true n values) values
    (sourcePairRecordQuery width banks).eval input (mergePosition tape j.val (wireName w.val)) =
      encodePairRecord (Merge.inPair (relayChain S) j.val w.val) (isTwoSided (relayChain S) j.val w.val)
        (ownedBy (relayChain S) j.val w.val) (routeTag (route (relayChain S) j.val w.val)) := by
  let values := numericSeedBanks raw
  let cuts := sourceCuts true n values
  let tape := mergeTape cuts values
  have size : values.length = (relayChain S).banks.length := (List.length_map ..).trans related.length_eq
  have enough : values.length+1 ≤ tape.length := by
    simp only [tape,mergeTape,nestedNameTape,putList,List.length_cons,Input.ofList,List.length_append,
      putNat,List.length_replicate]
    omega
  have pick : j.val ≤ tape.length := by
    have jlt : j.val < ((relayChain S).banks.length+1)/2 := j.isLt
    omega
  have original : w.val ∈ (relayChain S).banks.flatMap List.flatten := by
    simpa only [ActiveChain.wires,List.mem_toFinset] using w.property
  have rawMem : w.val ∈ raw.flatMap List.flatten := (supportPerm related).mem_iff.mpr original
  have nameMem : wireName w.val ∈ flatNames values := by
    change wireName w.val ∈ flatNames (numericSeedBanks raw)
    rw [flatNames_numericSeedBanks]
    exact List.mem_map_of_mem rawMem
  have allNames : wireName w.val ∈ flatNames (cuts::values) := List.mem_append_right _ nameMem
  have fit : wireName w.val+1 ≤ tape.length :=
    (literal_fit _ _ allNames).trans (nested_payload_bound (cuts::values))
  have wFit : wireName w.val < tape.length+1 := by omega
  change (sourcePairRecordQuery width banks).eval input (mergePosition tape j.val (wireName w.val)) = _
  rw [sourcePairRecordQuery_eval width banks input n values exactWidth exactBanks j.val (wireName w.val) pick wFit]
  have cut (i : ℕ) : rawCut (sourceCuts true n values) i (wireName w.val) = (relayChain S).cut i w.val :=
    rawCut_relay_perm S raw related i w
  have use (i : ℕ) : rawUse values i (wireName w.val) = uses (relayChain S) i w.val :=
    rawUse_relay_perm S raw related i w.val
  simp only [rawInPair,rawTwoSided,rawOwnedBy,rawRouteCode,cut,use,Merge.inPair,isTwoSided,ownedBy,route]
  cases uses (relayChain S) (2*j.val+1) w.val <;> cases uses (relayChain S) (2*j.val+2) w.val <;> rfl

end DepthReduction.Uniform.TerminalMergeRecords
