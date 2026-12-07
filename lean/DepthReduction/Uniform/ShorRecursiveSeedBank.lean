module

public import DepthReduction.Uniform.ShorCountingSeedEmit
public import DepthReduction.Uniform.ShorCountRadixLevel
public import DepthReduction.Exact.SumCosetPolynomial
public import DepthReduction.Uniform.ShorManySumRadixCountDecode

/-! # Emit all signed seeds for one recursive radix parent

The parent height is the fixed height in the signed-coset width proof.
The runtime source length and level determine the radix, node count and
each child's seed coordinates.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorRecursiveSeedBank

open Circuit CircuitCode ShorCountScale ShorCountRadixLevel ShorCountPrepRadix ShorCountingSeed
  ShorWideStream ShorProductExtensionPacking TerminalNamedCut TerminalSerializedChain TerminalSeedSerialize
open Exact
open ShorProductCoefficientStream
open ShorWideCorrectionTape (blankLength)

def parentHeight (F : ℕ) := 2*cutoffExponent F

private def exponent : Query := .reindex logicalWidthQuery (smallQuery 0)

private def radix : Query := .reindex twoPowAt exponent

private def dataWidth : Query :=
  .arithAt .sub (.arithAt .mul radix radix) (smallQuery 1)

private def probes : Query := .arithAt .mul (smallQuery 2) exponent

/-- Horner recurrence for the exact internal-node count of the complete
tree. The expansion depends only on the fixed parent height. -/
def nodeCountQuery (B : Query) : ℕ → Query
  | 0 => smallQuery 0
  | h+1 => .arithAt .add (.arithAt .mul B (nodeCountQuery B h)) (smallQuery 1)

theorem nodeCountQuery_eval (B : Query) (h : ℕ) (t : Input) (i : ℕ) :
    (nodeCountQuery B h).eval t i = SumTree.nodes (B.eval t i) h := by
  induction h with
  | zero => simp [nodeCountQuery,SumTree.nodes]
  | succ h ih =>
    simp only [nodeCountQuery,Query.eval,Arith.eval,smallQuery_eval,SumTree.nodes,ih]

/-- At the selected level generate the H/S clocks for every internal
node's complete radix-column child resource bank. -/
@[no_expose] def emitParentSeeds (F : ℕ) : Transducer :=
  indexedComp 1 (emitRepeatedSeed (nodeCountQuery radix (parentHeight F)) dataWidth probes)
    (radixLevelTape F)

theorem emitParentSeeds_output (F : ℕ) (positive : 0 < F) (t : Input) (size : 2 ≤ t.length)
    (level : ℕ) (fit : level ≤ t.length.log2) :
    let b := radixDigits F t.length level
    let B := 2^b
    let copies := SumTree.nodes B (parentHeight F)
    indexedOutput 1 (emitParentSeeds F) t level =
      Input.ofList (encode (repeatedProgram copies (RadixColumn.Size b) (2*b))).bits := by
  intro b B copies
  have levelRoom : level < (t.length+2)^1 := by rw [pow_one]; have := Nat.log2_le_self t.length; omega
  let view := indexedOutput 1 (radixLevelTape F) t level
  have bound : B ≤ t.length :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.div_le_self ..).trans (levelExponent_le F _ _ positive))).trans
        (Nat.log2_self_le (by omega))
  let padding := List.replicate (t.length-(b+1)) false
  have tape : view = Input.ofList (putNat b ++ padding) := radixLevelTape_output F positive t size level fit
  have bFit : b+1 ≤ t.length := (Nat.lt_two_pow_self (n := b)).trans_le bound
  have width : view.length = t.length := by
    rw [tape]
    simp [Input.ofList,putNat,padding]
    omega
  have readB : exponent.eval view 0 = b := by
    change logicalWidthQuery.eval view ((smallQuery 0).eval view 0) = b
    rw [smallQuery_eval,tape]
    exact readFirstUnary _ _
  have readR : radix.eval view 0 = B := by
    change twoPowAt.eval view (exponent.eval view 0) = B
    rw [readB]
    exact twoPowAt_eval view b (by rw [width]; omega)
  rw [emitParentSeeds,indexedComp_output _ _ _ _ _ levelRoom,emitRepeatedSeed_output]
  have dw : dataWidth.eval view 0 = RadixColumn.Size b := by
    change radix.eval view 0 * radix.eval view 0 - (smallQuery 1).eval view 0 = _
    rw [readR,smallQuery_eval,← pow_two]
  have pw : probes.eval view 0 = 2*b := by
    change (smallQuery 2).eval view 0 * exponent.eval view 0 = _
    rw [smallQuery_eval,readB]
  rw [nodeCountQuery_eval,readR,dw,pw]

/-- Decoded native depth, child state, and a polynomial-width envelope
on the growing radix branch of the signed-coset construction. -/
theorem emitParentSeeds_prepares (F : ℕ) (positive : 0 < F) (t : Input) (size : 2 ≤ t.length)
    (level : ℕ) (fit : level ≤ t.length.log2)
    (grow : 1 ≤ radixDigits F t.length level) :
    let b := radixDigits F t.length level
    let B := 2^b
    let a := SumTree.nodes B (parentHeight F)
    let u := RadixColumn.Size b
    let κ := WeightProbe.Probes u
    let W := a*width u (2*b)
    let p := repeatedProgram a u (2*b)
    CircuitCode.read ((indexedOutput 1 (emitParentSeeds F) t level).toList) = some ⟨W,p⟩ ∧
      depth p = 3 ∧ W ≤ t.length^(parentHeight F+8) ∧
      Fintype.card κ = 2*b ∧
      relabel (repeatedChart a u (2*b)).symm (run p (NativeBank.basis (fun _ => false))) =
        fun x => ∏ n : Fin a, ∏ site : Terms u (2*b),
          paddedSeed u (2*b) site.2 (fun d => x (n,(site,d))) := by
  intro b B a u κ W p
  have bound : B ≤ t.length :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.div_le_self ..).trans (levelExponent_le F _ _ positive))).trans
        (Nat.log2_self_le (by omega))
  have radixPos : 2 ≤ B := by
    change 2^1 ≤ 2^b
    exact Nat.pow_le_pow_right (by decide) grow
  have probeCount : Nat.clog 2 (u+1) = 2*b := SumCosetPrep.child_probe_width b
  have words : u+1 = B^2 := by
    change B^2-1+1 = B^2
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  have count : a ≤ t.length^(parentHeight F) :=
    (Nat.le_succ _).trans ((SumCosetPrep.node_count_le B _ radixPos).trans (Nat.pow_le_pow_left bound _))
  have one : width u (2*b) ≤ t.length^8 := by
    rw [← probeCount]
    refine (counting_seed_width u).trans ?_
    rw [words,← pow_mul]
    exact Nat.pow_le_pow_left bound 8
  refine ⟨?_,repeatedProgram_depth _ _ _,?_,?_,repeatedProgram_prepares _ _ _⟩
  · rw [emitParentSeeds_output F positive t size level fit,Input.toList_ofList,read_encode_bits]
  · rw [pow_add]
    exact Nat.mul_le_mul count one
  · change Fintype.card (Fin (Nat.clog 2 (u+1))) = _
    rw [Fintype.card_fin,probeCount]

theorem emitParentSeeds_workspace (F : ℕ) :
    ∃ C, ∀ n, (emitParentSeeds F).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitParentSeeds F).workspaceBits_le⟩

private def selectedScale (scale : Query) : Query := .reindex scale (smallQuery 0)

private def scaledRadixView (F : ℕ) (scale : Query) : Transducer :=
  let L := selectedScale scale
  let e := L.outputDegree
  let blank := blankLength L
  let b := Query.pullback (radixDigitsQuery F) blank.lengthQuery blank.bitQuery
  ⟨L, .arithAt .less (packedOffset 1 e) (.reindex b (packedRequest 1 e))⟩

private theorem scaledRadixView_eq (F : ℕ) (positive : 0 < F) (scale : Query) (t : Input)
    (level : ℕ) (inside : level < t.length+2) (large : 2 ≤ scale.eval t 0)
    (fit : level ≤ (scale.eval t 0).log2) :
    let root := (blankLength (selectedScale scale)).output t
    indexedOutput 1 (scaledRadixView F scale) t level = indexedOutput 1 (radixLevelTape F) root level := by
  intro root
  let L := selectedScale scale
  let out := indexedOutput 1 (scaledRadixView F scale) t level
  have len (i : ℕ) : L.eval t i = scale.eval t 0 := by
    change scale.eval t ((smallQuery 0).eval t i) = _
    rw [smallQuery_eval]
  have rl : root.length = scale.eval t 0 := len 0
  have localTape := radixLevelTape_output F positive root (rl.symm ▸ large) level (rl.symm ▸ fit)
  let b := radixDigits F root.length level
  let pad := List.replicate (root.length-(b+1)) false
  let target := Input.ofList (putNat b ++ pad)
  have size : out.length = root.length := (len _).trans rl.symm
  have bound : 2^b ≤ root.length :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.div_le_self ..).trans (levelExponent_le F _ _ positive))).trans
        (Nat.log2_self_le (by rw [rl]; omega))
  have bFit : b+1 ≤ root.length := Nat.lt_two_pow_self.trans_le bound
  have targetSize : target.length = root.length := by
    simp [target,Input.ofList,putNat,pad]
    omega
  rw [localTape]
  change out = target
  apply Input.eq_of_read (size.trans targetSize.symm)
  intro j
  by_cases hit : j < root.length
  · have jFit : j < (t.length+2)^L.outputDegree := hit.trans (rl.symm ▸ (len 0 ▸ L.eval_lt t 0))
    let pos := Query.requestAddress 1 L.outputDegree t.length level j
    have split := packedSplit_eval 1 L.outputDegree t level j (by simp; exact inside) jFit
    have addr : pos = addressOf t L.outputDegree level j := by
      simp [pos,Query.requestAddress,addressOf,Nat.mod_eq_of_lt inside]
    have read : out.read j = decide (j < b) := by
      rw [Input.read,dite_eq_left (size.symm ▸ hit)]
      change ((if (packedOffset 1 L.outputDegree).eval t pos <
        (radixDigitsQuery F).eval root ((packedRequest 1 L.outputDegree).eval t pos)
        then 1 else 0) : ℕ).testBit 0 = _
      rw [addr,split.1,split.2,radixDigitsQuery_eval F positive root (rl.symm ▸ large) level (rl.symm ▸ fit)]
      split <;> simp_all [b]
    rw [read]
    by_cases hj : j ≤ b
    · simpa [target] using (SerializedScan.read_unary_field [] pad b j hj).symm
    · have hJ : j < (putNat b ++ pad).length := by
        change j < target.length
        rwa [targetSize]
      rw [Input.read,dite_eq_left (targetSize.symm ▸ hit)]
      change decide (j < b) = (putNat b ++ pad)[j]'hJ
      rw [List.getElem_append_right (by simp [putNat]; omega)]
      simp [pad,show ¬j < b by omega]
  · rw [Input.read,dite_eq_right (size.symm ▸ hit),Input.read,dite_eq_right (targetSize.symm ▸ hit)]

/-- Direct source generation for a top-level count behind either
Shor sum. The initial recursion scale is exactly `2*(u+1)`, as in
the zero-input coset-bank construction. -/
@[no_expose] def emitShorParentSeeds (F : ℕ) (subtotal : Bool) : Transducer :=
  let Arity := ShorManySumRadixCountDecode.sourceArity subtotal
  let scale := Query.arithAt .mul (smallQuery 2) (.arithAt .add Arity (smallQuery 1))
  indexedComp 1 (emitRepeatedSeed (nodeCountQuery radix (parentHeight F)) dataWidth probes)
    (scaledRadixView F scale)

theorem emitShorParentSeeds_output (F : ℕ) (positive : 0 < F) (subtotal : Bool)
    (src : ShorUniform.Source) (level : ℕ) (inside : level < src.tape.length+2)
    (fit : level ≤ (2*(ShorManySumRadixCountDecode.arity (ShorManySumRadixScatter.rows subtotal src)+1)).log2) :
    let N := 2*(ShorManySumRadixCountDecode.arity (ShorManySumRadixScatter.rows subtotal src)+1)
    let b := radixDigits F N level
    let a := SumTree.nodes (2^b) (parentHeight F)
    indexedOutput 1 (emitShorParentSeeds F subtotal) src.tape level =
      Input.ofList (encode (repeatedProgram a (RadixColumn.Size b) (2*b))).bits := by
  intro N b a
  let Arity := ShorManySumRadixCountDecode.sourceArity subtotal
  let scale := Query.arithAt .mul (smallQuery 2) (.arithAt .add Arity (smallQuery 1))
  let t := src.tape
  have size : scale.eval t 0 = N := by
    change (smallQuery 2).eval t 0 * (Arity.eval t 0+(smallQuery 1).eval t 0) = _
    rw [smallQuery_eval,smallQuery_eval,show Arity.eval t 0 = _ from
      ShorManySumRadixCountDecode.sourceArity_eval subtotal src 0]
  have room : level < (t.length+2)^1 := by simpa only [pow_one] using inside
  let root := (blankLength (selectedScale scale)).output t
  have rootSize : root.length = N := by
    change scale.eval t ((smallQuery 0).eval t 0) = N
    rwa [smallQuery_eval]
  have large : 2 ≤ N := by dsimp [N]; omega
  have localRoom : level < (root.length+2)^1 := by
    rw [pow_one,rootSize]
    have le := (show level ≤ N.log2 from fit).trans (Nat.log2_le_self N)
    omega
  rw [emitShorParentSeeds,indexedComp_output _ _ _ _ _ room]
  change (emitRepeatedSeed _ _ _).output (indexedOutput 1 (scaledRadixView F scale) t level) = _
  rw [scaledRadixView_eq F positive scale t level inside (size.symm ▸ large) (size.symm ▸ fit)]
  change (emitRepeatedSeed _ _ _).output (indexedOutput 1 (radixLevelTape F) root level) = _
  have roots : indexedOutput 1 (emitParentSeeds F) root level =
      (emitRepeatedSeed (nodeCountQuery radix (parentHeight F)) dataWidth probes).output
        (indexedOutput 1 (radixLevelTape F) root level) := by
    rw [emitParentSeeds,indexedComp_output _ _ _ _ _ localRoom]
  rw [← roots,emitParentSeeds_output F positive root (rootSize.symm ▸ large) level (rootSize.symm ▸ fit),rootSize]

/-- Semantic endpoint on the actual supplied-table source tape. The
child seed bank itself requires only the dimensions of that tape. -/
theorem emitShorParentSeeds_prepares (F : ℕ) (positive : 0 < F) (subtotal : Bool)
    (src : ShorUniform.Source) (level : ℕ) (inside : level < src.tape.length+2)
    (fit : level ≤ (2*(ShorManySumRadixCountDecode.arity (ShorManySumRadixScatter.rows subtotal src)+1)).log2)
    (grow : 1 ≤ radixDigits F (2*(ShorManySumRadixCountDecode.arity
      (ShorManySumRadixScatter.rows subtotal src)+1)) level) :
    let N := 2*(ShorManySumRadixCountDecode.arity (ShorManySumRadixScatter.rows subtotal src)+1)
    let b := radixDigits F N level
    let a := SumTree.nodes (2^b) (parentHeight F)
    let u := RadixColumn.Size b
    let W := a*width u (2*b)
    let p := repeatedProgram a u (2*b)
    CircuitCode.read ((indexedOutput 1 (emitShorParentSeeds F subtotal) src.tape level).toList) = some ⟨W,p⟩ ∧
      depth p = 3 ∧ W ≤ N^(parentHeight F+8) ∧
      relabel (repeatedChart a u (2*b)).symm (run p (NativeBank.basis (fun _ => false))) =
        fun x => ∏ n : Fin a, ∏ site : Terms u (2*b),
          paddedSeed u (2*b) site.2 (fun d => x (n,(site,d))) := by
  intro N b a u W p
  let root : Input := ⟨N,fun _ => false⟩
  have large : 2 ≤ root.length := by change 2 ≤ N; dsimp [N]; omega
  obtain ⟨_,dep,wide,_,action⟩ := emitParentSeeds_prepares F positive root large level fit grow
  refine ⟨?_,dep,wide,action⟩
  rw [emitShorParentSeeds_output F positive subtotal src level inside fit,Input.toList_ofList,read_encode_bits]

theorem emitShorParentSeeds_workspace (F : ℕ) (subtotal : Bool) :
    ∃ C, ∀ n, (emitShorParentSeeds F subtotal).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitShorParentSeeds F subtotal).workspaceBits_le⟩

end DepthReduction.Uniform.ShorRecursiveSeedBank
