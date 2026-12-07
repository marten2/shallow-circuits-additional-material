module

public import DepthReduction.Uniform.TerminalMergeFactorActiveRank
public import DepthReduction.Uniform.TerminalMergeAllocationSum
public import DepthReduction.Uniform.TerminalMergeRetireLayout

/-! # Resolve an active fresh descriptor without supplied occurrence ranks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalNamedCut TerminalSourceNamedFrame TerminalCompose CircuitCode
  TerminalNameRank TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries TerminalMergeSchedule TerminalSerializedChain

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private def freshReadCount (banks : Transducer) : Query :=
  queryThrough logicalWidthQuery (mergeTagNames true 0 banks)

private def freshReadCode (k : ℕ) (banks : Transducer) : Query :=
  let off := packedOffset k (freshReadCount banks).outputDegree
  .reindex (queryThrough ordinalField (mergeTagNames true 0 banks)) (.arithAt .add off (smallQuery 1))

private def freshReadMatches (k : ℕ) (banks : Transducer) (target : Query) : Query :=
  let req := packedRequest k (freshReadCount banks).outputDegree
  eqQuery (freshReadCode k banks) (.reindex target req)

private def freshReadPhysical (k : ℕ) (banks : Transducer) (oldWidth : Query) : Query :=
  .reindex (mergeFactorFreshPositionQuery banks oldWidth) (packedOffset k (freshReadCount banks).outputDegree)

/-- Read the physical rank by scanning for the descriptor. All matching
occurrences return the same rank, so the sum divided by their number is exact. -/
@[no_expose] def mergeFactorDescriptorPositionQuery (k : ℕ) (banks : Transducer)
    (oldWidth target : Query) : Query :=
  let count := freshReadCount banks
  let keep := freshReadMatches k banks target
  let pos := freshReadPhysical k banks oldWidth
  .arithAt .div (indexedAllocationSum k count (.arithAt .mul keep pos)) (indexedAllocationSum k count keep)

theorem mergeFactorDescriptorPositionQuery_eval (k : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (old : s.chain.Register → ℕ)
    (inj : Function.Injective old) (banks : Transducer) (oldWidth target : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k)
    (bankExact : banks.output t = nestedNameTape (factorEncodedBanks h old))
    (oldWidthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (w : Merge.Res s.chain) (live : Sum.inr w ∈ (Merge.mergeChain s.chain).wires)
    (code : target.eval t r = factorPositionCode old (.inr (resourceRelabel h w))) :
    (mergeFactorDescriptorPositionQuery k banks oldWidth target).eval t r =
      (mergeFreshAmbient s h (.inr w)).val := by
  let names := (flatNames (factorEncodedBanks h old)).filter (hasMergeTag true 0)
  let count := freshReadCount banks
  let d := count.outputDegree
  let keep := freshReadMatches k banks target
  let pos := freshReadPhysical k banks oldWidth
  let final := (mergeFreshAmbient s h (.inr w)).val
  let key := factorPositionCode old (.inr (resourceRelabel h w))
  have tape := mergeTagNames_output true 0 banks t _ bankExact
  have size : count.eval t r = names.length := by
    change logicalWidthQuery.eval ((mergeTagNames true 0 banks).output t) r = _
    rw [tape]
    exact readFirstUnary _ _
  have fits (j : Fin names.length) : j.val < (t.length+2)^d := j.isLt.trans (size ▸ count.eval_lt t r)
  have matchAt (j : Fin names.length) : keep.eval t (addressOf t d r j.val) =
      (decide (names.get j = key)).toNat := by
    let a := addressOf t d r j.val
    have read : (freshReadCode k banks).eval t a = names.get j := by
      change ordinalField.eval ((mergeTagNames true 0 banks).output t)
        ((packedOffset k d).eval t a + (smallQuery 1).eval t a) = _
      rw [tape,(packedSplit_eval k d t r j.val room (fits j)).2,smallQuery_eval]
      let i : Fin (names.length :: names).length := ⟨j.val+1,by simp [Nat.add_lt_add_right j.isLt 1]⟩
      change ordinalField.eval (Input.ofList ((names.length :: names).flatMap putNat)) i.val = _
      rw [ordinalField_eval]
      rfl
    change (eqQuery (freshReadCode k banks) (.reindex target (packedRequest k d))).eval t a = _
    rw [eqQuery_eval,read]
    change (decide (names.get j = target.eval t ((packedRequest k d).eval t a))).toNat = _
    rw [(packedSplit_eval k d t r j.val room (fits j)).1,code]
  have termAt (j : Fin names.length) :
    (Query.arithAt .mul keep pos).eval t (addressOf t d r j.val) = (decide (names.get j = key)).toNat * final := by
    let a := addressOf t d r j.val
    change keep.eval t a * (mergeFactorFreshPositionQuery banks oldWidth).eval t ((packedOffset k d).eval t a) = _
    rw [matchAt j,(packedSplit_eval k d t r j.val room (fits j)).2]
    by_cases hj : names.get j = key
    · rw [decide_eq_true hj,mergeFactorFreshPositionQuery_eval s h old inj banks oldWidth t bankExact
        oldWidthExact w live j hj]
    · rw [decide_eq_false hj,Bool.toNat_false,Nat.zero_mul,Nat.zero_mul]
  have member : key ∈ names := by
    have placed : Sum.inr (resourceRelabel h w) ∈ (transportedChain bs h).wires := by
      rw [← receiverRelabel_fresh,transported_wires]
      exact live
    have inLog : Sum.inr (resourceRelabel h w) ∈ (transportedChain bs h).banks.flatMap List.flatten :=
      List.mem_toFinset.mp placed
    apply List.mem_filter.mpr
    constructor
    · change key ∈ flatNames (encodedBanks (transportedChain bs h) (factorPositionCode old))
      rw [flatNames_encodedBanks]
      exact List.mem_map_of_mem inLog
    · have fresh (v : Merge.Res s.chain) :
          hasMergeTag true 0 (factorPositionCode old (.inr v)) = true := by
        rcases v with p | ⟨p,j⟩ | b | x <;> simp [factorPositionCode,hasMergeTag]
      exact fresh (resourceRelabel h w)
  have positive : 0 < ∑ j : Fin names.length, (decide (names.get j = key)).toNat := by
    obtain ⟨j,hj⟩ := List.get_of_mem member
    have one : (decide (names.get j = key)).toNat = 1 := by rw [decide_eq_true hj]; rfl
    have bound := Finset.single_le_sum (f := fun j : Fin names.length => (decide (names.get j = key)).toNat)
      (fun a _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [one] at bound
    exact bound
  have numerator : (indexedAllocationSum k count (.arithAt .mul keep pos)).eval t r =
      ∑ j : Fin names.length, (decide (names.get j = key)).toNat * final := by
    rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => termAt j
  have denominator : (indexedAllocationSum k count keep).eval t r =
      ∑ j : Fin names.length, (decide (names.get j = key)).toNat := by
    rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => matchAt j
  change (indexedAllocationSum k count (.arithAt .mul keep pos)).eval t r /
    (indexedAllocationSum k count keep).eval t r = final
  rw [numerator,denominator,← Finset.sum_mul,Nat.mul_div_cancel_left _ positive]


theorem mergeFactorDescriptorPositionQuery_workspace (k : ℕ) (banks : Transducer) (oldWidth target : Query) :
    ∃ C, ∀ n, (mergeFactorDescriptorPositionQuery k banks oldWidth target).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(mergeFactorDescriptorPositionQuery k banks oldWidth target).workspaceBits_le⟩

/-- The same query uses the exact emitted row order for the refined ambient
chart. Only the active prefix is accessed. -/
theorem mergeFactorFreshPositionQuery_retire_eval (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (rows : List (Poly (Merge.Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (banks : Transducer) (oldWidth : Query) (t : Input)
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (oldWidthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (w : Merge.Res s.chain) (live : resourceRelabel h w ∈ retireRoster rows)
    (i : Fin ((flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old))).filter
      (hasMergeTag true 0)).length)
    (code : ((flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old))).filter
      (hasMergeTag true 0)).get i = factorPositionCode old (.inr (resourceRelabel h w))) :
    (mergeFactorFreshPositionQuery banks oldWidth).eval t i.val =
      (retireAmbient s h rows (.inr w)).val := by
  let names := (flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old))).filter (hasMergeTag true 0)
  rw [retireAmbient_fresh_val s h rows w,mergeFactorFreshPositionQuery_read,oldWidthExact,
    mergeTagNames_output _ _ _ _ _ bankExact,
    nameRankQuery_eval names i,code,retireRoster_codes rows old inj,
    retireFreshNumbering_active h rows w live]
  have inject : Function.Injective fun (w : Merge.Res s.chain) => factorPositionCode old (.inr w) :=
    (factorPositionCode_injective old inj).comp Sum.inr_injective
  rw [idxOf_map_injective _ inject]

theorem mergeFactorDescriptorPositionQuery_retire_eval (k : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (rows : List (Poly (Merge.Pos s.chain)))
    (old : s.chain.Register → ℕ)
    (inj : Function.Injective old) (banks : Transducer) (oldWidth target : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k)
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (oldWidthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (w : Merge.Res s.chain) (live : resourceRelabel h w ∈ retireRoster rows)
    (code : target.eval t r = factorPositionCode old (.inr (resourceRelabel h w))) :
    (mergeFactorDescriptorPositionQuery k banks oldWidth target).eval t r =
      (retireAmbient s h rows (.inr w)).val := by
  let names := (flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old))).filter (hasMergeTag true 0)
  let count := freshReadCount banks
  let d := count.outputDegree
  let keep := freshReadMatches k banks target
  let pos := freshReadPhysical k banks oldWidth
  let final := (retireAmbient s h rows (.inr w)).val
  let key := factorPositionCode old (.inr (resourceRelabel h w))
  have tape := mergeTagNames_output true 0 banks t _ bankExact
  have size : count.eval t r = names.length := by
    change logicalWidthQuery.eval ((mergeTagNames true 0 banks).output t) r = _
    rw [tape]
    exact readFirstUnary _ _
  have fits (j : Fin names.length) : j.val < (t.length+2)^d := j.isLt.trans (size ▸ count.eval_lt t r)
  have matchAt (j : Fin names.length) : keep.eval t (addressOf t d r j.val) =
      (decide (names.get j = key)).toNat := by
    let a := addressOf t d r j.val
    have read : (freshReadCode k banks).eval t a = names.get j := by
      change ordinalField.eval ((mergeTagNames true 0 banks).output t)
        ((packedOffset k d).eval t a + (smallQuery 1).eval t a) = _
      rw [tape,(packedSplit_eval k d t r j.val room (fits j)).2,smallQuery_eval]
      let i : Fin (names.length :: names).length := ⟨j.val+1,by simp [Nat.add_lt_add_right j.isLt 1]⟩
      change ordinalField.eval (Input.ofList ((names.length :: names).flatMap putNat)) i.val = _
      rw [ordinalField_eval]
      rfl
    change (eqQuery (freshReadCode k banks) (.reindex target (packedRequest k d))).eval t a = _
    rw [eqQuery_eval,read]
    change (decide (names.get j = target.eval t ((packedRequest k d).eval t a))).toNat = _
    rw [(packedSplit_eval k d t r j.val room (fits j)).1,code]
  have termAt (j : Fin names.length) :
    (Query.arithAt .mul keep pos).eval t (addressOf t d r j.val) = (decide (names.get j = key)).toNat * final := by
    let a := addressOf t d r j.val
    change keep.eval t a * (mergeFactorFreshPositionQuery banks oldWidth).eval t ((packedOffset k d).eval t a) = _
    rw [matchAt j,(packedSplit_eval k d t r j.val room (fits j)).2]
    by_cases hj : names.get j = key
    · rw [decide_eq_true hj,mergeFactorFreshPositionQuery_retire_eval s h rows old inj banks oldWidth t bankExact
        oldWidthExact w live j hj]
    · rw [decide_eq_false hj,Bool.toNat_false,Nat.zero_mul,Nat.zero_mul]
  have member : key ∈ names := by
    apply List.mem_dedup.mp
    rw [show names.dedup = (retireRoster rows).map (fun v => factorPositionCode old (.inr v)) from
      retireRoster_codes rows old inj]
    exact List.mem_map_of_mem live
  have positive : 0 < ∑ j : Fin names.length, (decide (names.get j = key)).toNat := by
    obtain ⟨j,hj⟩ := List.get_of_mem member
    have one : (decide (names.get j = key)).toNat = 1 := by rw [decide_eq_true hj]; rfl
    have bound := Finset.single_le_sum (f := fun j : Fin names.length => (decide (names.get j = key)).toNat)
      (fun a _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [one] at bound
    exact bound
  have numerator : (indexedAllocationSum k count (.arithAt .mul keep pos)).eval t r =
      ∑ j : Fin names.length, (decide (names.get j = key)).toNat * final := by
    rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => termAt j
  have denominator : (indexedAllocationSum k count keep).eval t r =
      ∑ j : Fin names.length, (decide (names.get j = key)).toNat := by
    rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => matchAt j
  change (indexedAllocationSum k count (.arithAt .mul keep pos)).eval t r /
    (indexedAllocationSum k count keep).eval t r = final
  rw [numerator,denominator,← Finset.sum_mul,Nat.mul_div_cancel_left _ positive]


end DepthReduction.Uniform.TerminalMergeReceiver
