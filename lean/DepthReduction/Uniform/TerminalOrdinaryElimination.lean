module

public import DepthReduction.Uniform.TerminalSourceOrdinaryComplete
public import DepthReduction.Uniform.TerminalMergeReceiverNames
public import DepthReduction.Manuscript.Elimination

/-! # Source-driven read-only classification

The leading cut bank is consumed in one bounded scan. Each occurrence
of a name can then select its ordinary wire or its monomial-private
copy before the first merge.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode SerializedScan Manuscript TerminalMergeRecords TerminalNameFlatten
  TerminalMergeReceiver TerminalSerializedChain TerminalSeedSerialize TerminalSourceOrdinaryComplete
  TerminalSourceOrdinaryFrame TerminalSourceNamedFrame SerializedSeedNames

def probeAnyCutCode : Code 12 :=
  .seq (unary 0 1) (.seq (markList 2 markTerm) (.set 0 (.reg 7)))

def probeAnyCut : Query := .counter ⟨11,3,probeAnyCutCode⟩

theorem probeAnyCut_eval (cuts : List (List ℕ)) (banks : NamedBanks) (name : ℕ)
    (nameBound : name < (mergeTape cuts banks).length+1) :
    probeAnyCut.eval (mergeTape cuts banks) name = (cuts.any (usesTerm name)).toNat := by
  let t := mergeTape cuts banks
  let cap := (t.length+2)^4
  have room : t.length+1 < cap := by
    have h : t.length+2 ≤ cap := by
      simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < t.length+2) (by decide : 1 ≤ (4:ℕ))
    omega
  let hp : 0 < cap := by omega
  let large : 1 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  have fit : t.length < cap := by omega
  have pos : mergePosition t 0 name = name := by simp [mergePosition]
  have key (h : 0 < cap) (u : Fin 12 → Fin cap) :
      (mergeName.eval h t name u).val = name := by
    have bound : name < t.length+1 := nameBound
    have posFits : mergePosition t 0 name < cap := by rw [pos]; exact bound.trans room
    simpa only [pos] using (mergeIndices t 0 name h u room nameBound posFits).2
  have header : t = Input.ofList ([] ++ putNat (banks.length+1) ++ (cuts::banks).flatMap putBank) := by
    simp only [t,mergeTape,nestedNameTape,putList,List.nil_append,List.length_cons]
  obtain ⟨cur,_,frame⟩ := unary_correct t name large s 0 1 (by decide) []
    ((cuts::banks).flatMap putBank) (banks.length+1) header fit rfl
  let u := (unary 0 1).run hp t name s
  let pre := putNat (banks.length+1)
  have tape : t = Input.ofList (pre ++ putBank cuts ++ banks.flatMap putBank) := by
    simp only [header,List.nil_append,List.flatMap_cons,List.append_assoc,pre]
  have start : (u 0).val = pre.length := by simpa [pre] using cur
  have flag : (u 7).val = false.toNat := congrArg Fin.val (frame 7 (by decide) (by decide))
  have scan := (markList_correct t name putTerm (usesTerm name) markTerm
    (markTerm_correct t name name key) 2 (by decide) (by decide) large u pre
    (banks.flatMap putBank) cuts false tape fit start flag).2
  let v := (markList 2 markTerm).run hp t name u
  change ((Function.update v 0 (v 7)) 0).val = _
  rw [Function.update_self]
  simpa only [Bool.false_or] using scan

theorem anyCut_iff (cuts : List (List ℕ)) (name : ℕ) :
    cuts.any (usesTerm name) = true ↔ ∃ i, rawCut cuts i name = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨row,mem,on⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨i,by simp [rawCut,hi,on]⟩
  · rintro ⟨i,on⟩
    cases h : cuts[i]? with
    | none => simp [rawCut,h,usesTerm] at on
    | some row => exact ⟨row,List.mem_iff_getElem?.mpr ⟨i,h⟩,by simpa [rawCut,h] using on⟩

def ordinaryRelayRaw : Transducer := sourceMergeFrame logicalWidthQuery ordinaryBanks

theorem ordinaryRelayRaw_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let values := numericSeedBanks (tapeRelayBanks p)
    ordinaryRelayRaw.output (Input.ofList (encode p).bits) = mergeTape (sourceCuts true n values) values :=
  sourceMergeFrame_output logicalWidthQuery ordinaryBanks _ n _ (sourceWidth_accepted (read_encode_bits p))
    (ordinaryBanks_output p ordinary)

def ordinaryAnyCut : Query := .pullback probeAnyCut ordinaryRelayRaw.lengthQuery ordinaryRelayRaw.bitQuery

private theorem ordinaryRelay_name_fits {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (w : (relayChain (ofOrdinary p)).Register) :
    let values := numericSeedBanks (tapeRelayBanks p)
    wireName w.val < (mergeTape (sourceCuts true n values) values).length+1 := by
  let raw := tapeRelayBanks p
  let values := numericSeedBanks raw
  let cuts := sourceCuts true n values
  have mem : w.val ∈ (relayChain (ofOrdinary p)).banks.flatMap List.flatten :=
    List.mem_toFinset.mp w.property
  have rawMem : w.val ∈ raw.flatMap List.flatten :=
    (supportPerm (tapeRelayBanks_perm p ordinary)).mem_iff.mpr mem
  have names : wireName w.val ∈ flatNames values := by
    rw [flatNames_numericSeedBanks]
    exact List.mem_map_of_mem rawMem
  have inside : wireName w.val ∈ flatNames (cuts::values) := List.mem_append_right _ names
  have h := (payloadNameBound _ inside).trans (nested_payload_bound (cuts::values))
  exact h.trans (Nat.le_succ _)

theorem ordinaryAnyCut_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (w : (relayChain (ofOrdinary p)).Register) :
    let t := Input.ofList (encode p).bits
    ordinaryAnyCut.eval t (wireName w.val) = 0 ↔ Elim.ReadOnly (relayChain (ofOrdinary p)) w.val := by
  dsimp only
  let values := numericSeedBanks (tapeRelayBanks p)
  let cuts := sourceCuts true n values
  change probeAnyCut.eval (ordinaryRelayRaw.output (Input.ofList (encode p).bits)) (wireName w.val) = 0 ↔ _
  rw [ordinaryRelayRaw_output p ordinary,
    probeAnyCut_eval cuts values (wireName w.val) (ordinaryRelay_name_fits p ordinary w)]
  have exactCut (i : ℕ) :
      rawCut cuts i (wireName w.val) = (relayChain (ofOrdinary p)).cut i w.val :=
    rawCut_relay_perm (ofOrdinary p) (tapeRelayBanks p) (tapeRelayBanks_perm p ordinary) i w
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


/-- Numeric address of an eliminated literal. A private copy records
its source wire and its complete source site. -/
def eliminatedName {c : ActiveChain} (old : c.Name → ℕ) : Elim.EName c → ℕ
  | .inl w => Nat.pair 0 (old w.val)
  | .inr x => Nat.pair 1 (Nat.pair (old x.val.1.val) (monoName (siteMono c x.val.2)))

theorem eliminatedName_injective {c : ActiveChain} (old : c.Name → ℕ)
    (inj : Function.Injective old) : Function.Injective (eliminatedName old) := by
  intro a b h
  rcases a with a|a <;> rcases b with b|b <;>
    simp only [eliminatedName,Nat.pair_eq_pair,zero_ne_one,one_ne_zero,true_and,false_and] at h
  · exact congrArg Sum.inl (Subtype.ext (inj h))
  · obtain ⟨wire,site⟩ := h
    exact congrArg Sum.inr (Subtype.ext (Prod.ext (Subtype.ext (inj wire))
      (siteMono_injective (c := c) (monoName_injective site))))

def eliminatedLiteralQuery (wire bank mono : Query) : Query :=
  chooseQuery (eqQuery (.reindex ordinaryAnyCut wire) (smallQuery 0))
    (pairQuery (smallQuery 1) (pairQuery wire (pairQuery bank mono)))
    (pairQuery (smallQuery 0) wire)

/-- One read-only elimination payload from the ordinary source. The
bank and monomial queries refer to the same exact site as the literal. -/
theorem eliminatedLiteralQuery_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (v : OccurrenceGraph.Site (relayChain (ofOrdinary p)).banks)
    (a : {a // a ∈ OccurrenceGraph.term (relayChain (ofOrdinary p)).banks v})
    (wire bank mono : Query) (i : ℕ)
    (wVal : wire.eval (Input.ofList (encode p).bits) i = wireName a.val)
    (bVal : bank.eval (Input.ofList (encode p).bits) i = v.1.val)
    (mVal : mono.eval (Input.ofList (encode p).bits) i = v.2.val) :
    (eliminatedLiteralQuery wire bank mono).eval (Input.ofList (encode p).bits) i =
      eliminatedName wireName (Elim.lit (relayChain (ofOrdinary p)) v a) := by
  classical
  let t := Input.ofList (encode p).bits
  change wire.eval t i = _ at wVal
  change bank.eval t i = _ at bVal
  change mono.eval t i = _ at mVal
  let key := eqQuery (.reindex ordinaryAnyCut wire) (smallQuery 0)
  have test : key.eval t i = (decide (Elim.ReadOnly (relayChain (ofOrdinary p)) a.val)).toNat := by
    rw [show key = eqQuery (.reindex ordinaryAnyCut wire) (smallQuery 0) from rfl,
      eqQuery_eval,smallQuery_eval]
    change (decide (ordinaryAnyCut.eval t (wire.eval t i) = 0)).toNat = _
    rw [wVal]
    have same : ordinaryAnyCut.eval t (wireName a.val) = 0 ↔
        Elim.ReadOnly (relayChain (ofOrdinary p)) a.val :=
      ordinaryAnyCut_eval p ordinary ⟨a.val, Elim.wire_of_term a.property⟩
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

end DepthReduction.Uniform.TerminalOrdinaryElimination
