module

public import DepthReduction.Uniform.ShorResidueLeafLevelRow
public import DepthReduction.Uniform.ShorResidueNodeLevelRow
public import DepthReduction.Uniform.TerminalSeedSerializeChain

/-! # Source-indexed forward and reverse count-tree traversals -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode ShorCountTree ShorUniform
open ShorWideCorrectionTape TerminalSeedSerialize TerminalOrigins SerializedScan
open ShorProductCoefficientStream ShorProductExtensionPacking

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section

private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def k := smallQuery

/-- A fixed-size forward or inverse leaf template contributes this many clocks. -/
def leafClockCount (up : Bool) : ℕ := (leafCodeSpec up).clocks.length

private def mergeCount : Query := mul (k 13) sourceSiteHeight
private def count (up : Bool) : Query := add mergeCount (k (leafClockCount up))

private def isLeaf (up : Bool) (pos : Query) : Query :=
  if up then lessQuery pos (k (leafClockCount up)) else
    sub (k 1) (lessQuery pos mergeCount)

private def leafTick (up : Bool) (pos : Query) : Query :=
  if up then pos else sub pos mergeCount

private def mergeOffset (up : Bool) (pos : Query) : Query :=
  if up then sub pos (k (leafClockCount up)) else pos

private def mergeTick (up : Bool) (pos : Query) : Query :=
  mod (mergeOffset up pos) (k 13)

private def mergeHeight (up : Bool) (pos : Query) : Query :=
  let step := div (mergeOffset up pos) (k 13)
  if up then step else sub (sub sourceSiteHeight (k 1)) step

private theorem select_eval (q a b : Query) (t : Input) (i : ℕ) (bnd : q.eval t i ≤ 1) :
    (chooseQuery q a b).eval t i = if q.eval t i = 1 then a.eval t i else b.eval t i :=
  chooseQuery_eval _ _ _ _ _ bnd

/-- Both branches select from the same source, but use their own bit
addresses and output degree after the selector chooses a row. -/
@[no_expose] def selectIndexedClock (degree : ℕ) (choice : Query) (left right : Transducer) : Transducer :=
  let len := chooseQuery choice left.lengthQuery right.lengthQuery
  let row := packedRequest degree len.outputDegree
  let offset := packedOffset degree len.outputDegree
  ⟨len,chooseQuery (.reindex choice row)
    (.reindex left.bitQuery (packAddress left.lengthQuery.outputDegree row offset))
    (.reindex right.bitQuery (packAddress right.lengthQuery.outputDegree row offset))⟩

theorem selectIndexedClock_output (degree : ℕ) (choice : Query) (left right : Transducer) (t : Input)
    (r : ℕ) (fit : r < (t.length+2)^degree) (sel : choice.eval t r ≤ 1) :
    indexedOutput degree (selectIndexedClock degree choice left right) t r =
      if choice.eval t r = 1 then indexedOutput degree left t r else indexedOutput degree right t r := by
  let len := chooseQuery choice left.lengthQuery right.lengthQuery
  let row := packedRequest degree len.outputDegree
  let off := packedOffset degree len.outputDegree
  let out := indexedOutput degree (selectIndexedClock degree choice left right) t r
  let target := if choice.eval t r = 1 then indexedOutput degree left t r else indexedOutput degree right t r
  have length : out.length = target.length := by
    change len.eval t (r%(t.length+2)^degree) = _
    rw [Nat.mod_eq_of_lt fit,select_eval _ _ _ _ _ sel]
    dsimp [target]
    split <;> simp [indexedOutput,Nat.mod_eq_of_lt fit]
  change out = target
  apply Input.eq_of_read length
  intro i
  by_cases hi : i < target.length
  · have inOut : i < out.length := length ▸ hi
    have fieldFit : i < (t.length+2)^len.outputDegree := inOut.trans (len.eval_lt t _)
    obtain ⟨eline,eoff⟩ := packedSplit_eval degree len.outputDegree t r i fit fieldFit
    change row.eval t (addressOf t len.outputDegree r i) = r at eline
    change off.eval t (addressOf t len.outputDegree r i) = i at eoff
    rw [Input.read,dite_eq_left inOut]
    change ((chooseQuery (.reindex choice row)
      (.reindex left.bitQuery (packAddress left.lengthQuery.outputDegree row off))
      (.reindex right.bitQuery (packAddress right.lengthQuery.outputDegree row off))).eval t
        (Query.requestAddress degree len.outputDegree t.length r i)).testBit 0 = _
    rw [show Query.requestAddress degree len.outputDegree t.length r i = addressOf t len.outputDegree r i by
      simp [indexedOutput,Query.requestAddress,addressOf,Nat.mod_eq_of_lt fit]]
    have chosen : (Query.reindex choice row).eval t (addressOf t len.outputDegree r i) = choice.eval t r := by
      change choice.eval t (row.eval t _) = _
      rw [eline]
    rw [select_eval _ _ _ _ _ (chosen.symm ▸ sel),chosen]
    by_cases h : choice.eval t r = 1
    · have lt : i < (indexedOutput degree left t r).length := by simpa [target,h] using hi
      simp only [target,h,ite_true]
      rw [Input.read,dite_eq_left lt]
      change (left.bitQuery.eval t ((packAddress left.lengthQuery.outputDegree row off).eval t _)).testBit 0 = _
      rw [packAddress_eval,eline,eoff]
      simp [indexedOutput,Query.requestAddress,addressOf,Nat.mod_eq_of_lt fit]
    · have lt : i < (indexedOutput degree right t r).length := by simpa [target,h] using hi
      simp only [target,h,ite_false]
      rw [Input.read,dite_eq_left lt]
      change (right.bitQuery.eval t ((packAddress right.lengthQuery.outputDegree row off).eval t _)).testBit 0 = _
      rw [packAddress_eval,eline,eoff]
      simp [indexedOutput,Query.requestAddress,addressOf,Nat.mod_eq_of_lt fit]
  · have outOf : ¬ i < out.length := by rwa [length]
    rw [Input.read,dite_eq_right outOf,Input.read,dite_eq_right hi]

private def emitTick (up : Bool) : Transducer :=
  let degree := (count up).outputDegree
  let pos := positionQuery degree
  selectIndexedClock degree (isLeaf up pos)
    (emitLeafLevelIndexed degree up (leafTick up pos))
    (emitNodeLevelIndexed degree (mergeHeight up pos) (mergeTick up pos))

/-- The up pass emits all leaves followed by increasing merge heights.
The down pass emits decreasing merge heights followed by the inverse leaves. -/
@[no_expose] def emitResidueTree (up : Bool) : Transducer :=
  (emitUnary sourceResidueBankWidth).append (indexedRecordList (count up) (emitTick up))

def residueTreeDepth (src : Source) (up : Bool) : ℕ := 13*siteHeight src+leafClockCount up

def residueTreeRowAt (src : Source) (up : Bool) (j : ℕ) : List GateCode :=
  if up then
    if h : j < leafClockCount up then placedLeafRows src up ⟨j,h⟩
    else
      let off := j-leafClockCount up
      let d := off/13
      if h : off%13 < (nodeCodeSpec d).clocks.length then
        placedNodeRows src d (siteHeight src-(d+1)) ⟨off%13,h⟩ else []
  else
    if j < 13*siteHeight src then
      let d := siteHeight src-1-j/13
      if h : j%13 < (nodeCodeSpec d).clocks.length then
        placedNodeRows src d (siteHeight src-(d+1)) ⟨j%13,h⟩ else []
    else
      if h : j-13*siteHeight src < leafClockCount up then placedLeafRows src up ⟨j-13*siteHeight src,h⟩ else []

def residueTreeCode (src : Source) (up : Bool) : CircuitCode :=
  ⟨residueNumberedWidth src, (List.range (residueTreeDepth src up)).map (residueTreeRowAt src up)⟩

private theorem count_eval (src : Source) (up : Bool) (i : ℕ) :
    (count up).eval src.tape i = residueTreeDepth src up := by
  simp [count,mergeCount,add,mul,k,Query.eval,Arith.eval,smallQuery_eval,sourceSiteHeight_eval,residueTreeDepth]

private theorem mergeCode_depth (d : ℕ) : (nodeCodeSpec d).clocks.length = 13 := by
  simpa [nodeCodeSpec,CircuitCode.encode,depth] using numberedNode_depth_exact (size d) (size d)

private theorem depthFits (src : Source) : siteHeight src < (src.tape.length+2)^3 := by
  let B := src.tape.length+2
  have sizeB : 3 ≤ B := by dsimp [B]; rw [src.tape_length]; omega
  have occ : siteOccurrences src ≤ B^5 := (Nat.le_add_left _ _).trans (copyWidth_le src)
  have fit : B^5 ≤ 2^(5*Nat.clog 2 B) := by
    rw [Nat.mul_comm 5,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) B) 5
  have H : siteHeight src ≤ 5*Nat.clog 2 B :=
    Nat.clog_le_of_le_pow (occ.trans fit)
  have HB : Nat.clog 2 B ≤ B := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := B)).le
  have small : 5*B < B^3 := by
    have b : 9 ≤ B*B := Nat.mul_le_mul sizeB sizeB
    rw [pow_succ,pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact (H.trans (Nat.mul_le_mul_left _ HB)).trans_lt small

private theorem emitTick_output (src : Source) (up : Bool) (i : ℕ) (bound : i < residueTreeDepth src up) :
    indexedOutput (count up).outputDegree (emitTick up) src.tape i =
      Input.ofList (putList putGate (residueTreeRowAt src up i)) := by
  let degree := (count up).outputDegree
  let pos := positionQuery degree
  have fit : i < (src.tape.length+2)^degree := by
    have cap := (count up).eval_lt src.tape 0
    rw [count_eval] at cap
    exact bound.trans cap
  have ep : pos.eval src.tape i = i := positionQuery_eval _ _ _ fit
  have em : mergeCount.eval src.tape i = 13*siteHeight src := by
    simp [mergeCount,mul,k,Query.eval,Arith.eval,smallQuery_eval,sourceSiteHeight_eval]
  have select : (isLeaf up pos).eval src.tape i ≤ 1 := by
    cases up with
    | false => change 1-(lessQuery pos mergeCount).eval src.tape i ≤ 1; omega
    | true => change (lessQuery pos (k (leafClockCount true))).eval src.tape i ≤ 1
              rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [emitTick,selectIndexedClock_output _ _ _ _ _ _ fit select]
  cases up with
  | true =>
    have t : (isLeaf true pos).eval src.tape i = (decide (i < leafClockCount true)).toNat := by
      simp [isLeaf,lessQuery_eval,ep,k,smallQuery_eval]
    by_cases h : i < leafClockCount true
    · rw [t,show (decide (i < leafClockCount true)).toNat = 1 by simp [h],ite_eq_left rfl]
      rw [emitLeafLevelIndexed_output _ _ _ _ _ fit ⟨i,h⟩ (by exact ep)]
      simp [residueTreeRowAt,h]
    · rw [t,show (decide (i < leafClockCount true)).toNat = 0 by simp [h],ite_eq_right (by decide : (0:ℕ) ≠ 1)]
      let off := i-leafClockCount true
      let d := off/13
      have inside : off < 13*siteHeight src := by dsimp [residueTreeDepth,off] at *; omega
      have hd : d+1 ≤ siteHeight src := by
        exact (Nat.div_lt_iff_lt_mul (by decide : 0<13)).mpr (by simpa [Nat.mul_comm] using inside)
      have ht : off%13 < (nodeCodeSpec d).clocks.length := by rw [mergeCode_depth]; exact Nat.mod_lt _ (by decide)
      have dr : d < (src.tape.length+2)^3 := (Nat.le_of_succ_le hd).trans_lt (depthFits src)
      have hh : (mergeHeight true pos).eval src.tape i = d := by
        simp [mergeHeight,mergeOffset,sub,div,k,Query.eval,Arith.eval,smallQuery_eval,ep,d,off]
      have htick : (mergeTick true pos).eval src.tape i = off%13 := by
        simp [mergeTick,mergeOffset,sub,mod,k,Query.eval,Arith.eval,smallQuery_eval,ep,off]
      rw [emitNodeLevelIndexed_output _ _ _ _ _ d _ fit hh htick hd dr ⟨off%13,ht⟩ rfl]
      simp [residueTreeRowAt,h,d,off,ht]
  | false =>
    have t : (isLeaf false pos).eval src.tape i = 1-(decide (i < 13*siteHeight src)).toNat := by
      change 1 - (lessQuery pos mergeCount).eval src.tape i = _
      rw [lessQuery_eval,ep,em]
    by_cases h : i < 13*siteHeight src
    · rw [t,show 1-(decide (i < 13*siteHeight src)).toNat = 0 by simp [h],ite_eq_right (by decide : (0:ℕ) ≠ 1)]
      let d := siteHeight src-1-i/13
      have hd : d+1 ≤ siteHeight src := by
        have positive : 0 < siteHeight src := by omega
        dsimp [d]
        omega
      have ht : i%13 < (nodeCodeSpec d).clocks.length := by rw [mergeCode_depth]; exact Nat.mod_lt _ (by decide)
      have dr : d < (src.tape.length+2)^3 := (Nat.le_of_succ_le hd).trans_lt (depthFits src)
      have hh : (mergeHeight false pos).eval src.tape i = d := by
        simp [mergeHeight,mergeOffset,sub,div,k,Query.eval,Arith.eval,smallQuery_eval,ep,sourceSiteHeight_eval,d]
      have htick : (mergeTick false pos).eval src.tape i = i%13 := by
        simp [mergeTick,mergeOffset,mod,k,Query.eval,Arith.eval,smallQuery_eval,ep]
      rw [emitNodeLevelIndexed_output _ _ _ _ _ d _ fit hh htick hd dr ⟨i%13,ht⟩ rfl]
      simp [residueTreeRowAt,h,d,ht]
    · rw [t,show 1-(decide (i < 13*siteHeight src)).toNat = 1 by simp [h],ite_eq_left rfl]
      have hl : i-13*siteHeight src < leafClockCount false := by dsimp [residueTreeDepth] at bound; omega
      have e : (leafTick false pos).eval src.tape i = i-13*siteHeight src := by
        change pos.eval src.tape i-mergeCount.eval src.tape i = _
        rw [ep,em]
      rw [emitLeafLevelIndexed_output _ _ _ _ _ fit ⟨_,hl⟩ e]
      simp [residueTreeRowAt,h,hl]

theorem emitResidueTree_output (src : Source) (up : Bool) :
    (emitResidueTree up).output src.tape = Input.ofList (residueTreeCode src up).bits := by
  rw [emitResidueTree,Transducer.append_output,emitUnary_output,residueNumberedWidth_eval,
    indexedRecordList_output,count_eval,Input.append_ofList]
  apply congrArg Input.ofList
  simp only [residueTreeCode,CircuitCode.bits,putList,List.length_map,List.length_range,List.flatMap_map]
  congr 2
  apply List.flatMap_congr
  intro j hj
  rw [emitTick_output _ _ _ (List.mem_range.mp hj),Input.toList_ofList]
  rfl

theorem residueTreeDepth_log (src : Source) (up : Bool) :
    residueTreeDepth src up ≤ 28+65*Nat.clog 2 (src.tape.length+2) := by
  let B := src.tape.length+2
  have occ : siteOccurrences src ≤ B^5 := (Nat.le_add_left _ _).trans (copyWidth_le src)
  have fit : B^5 ≤ 2^(5*Nat.clog 2 B) := by
    rw [Nat.mul_comm 5,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) B) 5
  have H : siteHeight src ≤ 5*Nat.clog 2 B := Nat.clog_le_of_le_pow (occ.trans fit)
  have L : leafClockCount up ≤ 28 := by
    cases up with
    | false => simpa [leafClockCount,leafCodeSpec,encode,depth] using emittedCountDown_depth 0
    | true =>
      have bound := emittedCountUp_depth 0
      have L : leafClockCount true ≤ 7 := by simpa [leafClockCount,leafCodeSpec,encode,depth] using bound
      exact L.trans (by decide)
  change 13*siteHeight src+leafClockCount up ≤ 28+65*Nat.clog 2 B
  omega

theorem emitResidueTree_workspace (up : Bool) :
    ∃ C, ∀ n, (emitResidueTree up).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitResidueTree up).workspaceBits_le⟩

end

end DepthReduction.Uniform.ShorResidueSource
