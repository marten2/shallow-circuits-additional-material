module

public import DepthReduction.Uniform.ShorCRTEqualityCopyEmit
public import DepthReduction.Uniform.ShorIntervalLeafQuery

/-! # Emit the comparison tree load and unload clock -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityLeavesEmit

open Circuit CircuitCode ShorUniform
open ShorCRTEqualityCopyEmit ShorRawCRTArm ShorCountingReadout ShorWideCorrectionTape ShorFrameSerial
open TerminalSeedSerialize TerminalSource ShorIntervalSource

private def N := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

abbrev prefixWidth (n : ℕ) := n+2^n+2^n*(n+1)
abbrev treeWidth (n : ℕ) := 2^n*nodes (height n)
abbrev localWidth (n : ℕ) := prefixWidth n+treeWidth n

private def rowSize := add sourceAddressWidth (N 1)
private def literalBase := add sourceAddressWidth sourceAddressRows
private def prefixQuery := add literalBase (mul sourceAddressRows rowSize)
private def treeQuery := mul sourceAddressRows sourceNodeCount

private theorem prefix_eval (src : Source) (i : ℕ) : prefixQuery.eval src.tape i = prefixWidth (addressWidth src) := by
  simp [prefixQuery,literalBase,rowSize,add,mul,N,Query.eval,Arith.eval,sourceAddressWidth_eval,sourceAddressRows_eval]

private theorem tree_eval (src : Source) (i : ℕ) : treeQuery.eval src.tape i = treeWidth (addressWidth src) := by
  simp [treeQuery,mul,Query.eval,Arith.eval,sourceAddressRows_eval,sourceNodeCount_eval]

theorem nodes_pos (h : ℕ) : 0 < nodes h := by cases h <;> simp [nodes]

private def leaves := div (add sourceNodeCount (N 1)) (N 2)

private theorem leaves_eval (src : Source) (i : ℕ) : leaves.eval src.tape i = 2^height (addressWidth src) := by
  change ((sourceNodeCount.eval src.tape i)+(N 1).eval src.tape i)/(N 2).eval src.tape i = _
  rw [sourceNodeCount_eval,show (N 1).eval src.tape i = 1 from smallQuery_eval 1 _ _,
    show (N 2).eval src.tape i = 2 from smallQuery_eval 2 _ _,nodes_formula,pow_succ]
  exact Nat.mul_div_left _ (by decide)

def literal (n : ℕ) (r : Fin (2^n)) (k : Fin (n+1)) : Fin (prefixWidth n) :=
  ⟨n+2^n+r.val*(n+1)+k.val,by
    have h := Nat.mul_le_mul_right (n+1) (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at h
    have hk := k.isLt
    change n+2^n+r.val*(n+1)+k.val < n+2^n+2^n*(n+1)
    omega⟩

def row (n : ℕ) (j : Fin (treeWidth n)) : Fin (2^n) :=
  ⟨j.val/nodes (height n),(Nat.div_lt_iff_lt_mul (nodes_pos _)).mpr j.isLt⟩

/-- Load only leaves, repeating real literal zero for the padded part of a
complete tree. All internal targets receive no copy. -/
def origin (n : ℕ) (j : Fin (treeWidth n)) : Option (Fin (prefixWidth n)) :=
  (leafOfWire (height n) 0 (j.val%nodes (height n))).map (fun i => literal n (row n j) (paddedLabel n i))

theorem origin_numbered (n : ℕ) (r : Fin (2^n)) (j : (tree n).Wires) :
    origin n (finProdFinEquiv (r,workChart n j)) = ((tree n).origin j).map (literal n r) := by
  let k := workChart n j
  have fit : k.val < nodes (height n) := k.isLt
  have off : (finProdFinEquiv (r,k)).val % nodes (height n) = k.val := by
    change (k.val+nodes (height n)*r.val)%nodes (height n) = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit]
  have rid : row n (finProdFinEquiv (r,k)) = r := by
    apply Fin.ext
    change (k.val+nodes (height n)*r.val)/nodes (height n) = r.val
    rw [Nat.add_mul_div_left _ _ (nodes_pos _),Nat.div_eq_of_lt fit,Nat.zero_add]
  rw [origin,off,rid]
  have p := numbered_origin (paddedLabel n) (height n) 0 j
  change (tree n).origin j = (leafOfWire (height n) 0 k.val).map (paddedLabel n) at p
  rw [p,Option.map_map]
  rfl

private def j := positionQuery 6
private def node := mod j sourceNodeCount
private def leaf : Query := .reindex (.pullback postorderLeaf leaves (blankLength leaves).bitQuery) node
private def literalIndex := chooseQuery (lessQuery (sub leaf (N 1)) rowSize) (sub leaf (N 1)) (N 0)
private def field := chooseQuery (lessQuery (N 0) leaf)
  (add (add (add literalBase (mul (div j sourceNodeCount) rowSize)) literalIndex) (N 1)) (N 0)

private theorem tree_fit (src : Source) :
    treeWidth (addressWidth src) ≤ (src.tape.length+2)^6 := by
  let n := addressWidth src
  let L := src.tape.length+2
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have KL : src.crtBound+1 ≤ L := K.trans (by dsimp [L]; omega)
  have b : addressWidth src+1 ≤ L := (Nat.add_le_add_right (addressWidth_le src) 1).trans (by
    change src.crtBound+1+1 ≤ L
    omega)
  calc
    treeWidth n ≤ ShorCRTEqualityFlags.width n := by
      change treeWidth n ≤ n+2^n+(2^n*(n+1)+treeWidth n)
      exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
    _ ≤ n+10*(src.crtBound+1)*(n+1) := ShorCRTEqualityFlags.sourceWidth_bound src
    _ ≤ L+10*L*L :=
      Nat.add_le_add (by dsimp [n]; omega) (Nat.mul_le_mul (Nat.mul_le_mul_left _ KL) b)
    _ ≤ L^6 := by
      have low : 9 ≤ L := by dsimp [L]; omega
      have one : L ≤ L^2 := by nlinarith
      have c : 11 ≤ L^4 := by have := Nat.pow_le_pow_left low 4; omega
      calc
        _ ≤ 11*L^2 := by nlinarith
        _ ≤ L^4*L^2 := Nat.mul_le_mul_right _ c
        _ = _ := by ring

private theorem field_eval (src : Source) (i : Fin (treeWidth (addressWidth src))) :
    field.eval src.tape i.val = (origin (addressWidth src) i).elim 0 (fun k => k.val+1) := by
  let n := addressWidth src
  let a := leafOfWire (height n) 0 (i.val%nodes (height n))
  have jp : j.eval src.tape i.val = i.val := positionQuery_eval 6 src.tape _ (i.isLt.trans_le (tree_fit src))
  have np : node.eval src.tape i.val = i.val%nodes (height n) := by
    change j.eval src.tape i.val % sourceNodeCount.eval src.tape i.val = _
    rw [jp,sourceNodeCount_eval]
  have lp : leaf.eval src.tape i.val = a.elim 0 (·+1) := by
    let t := (blankLength leaves).output src.tape
    change postorderLeaf.eval t (node.eval src.tape i.val) = _
    rw [np]
    have len : t.length = 2^height n := leaves_eval src _
    exact postorderLeaf_eval t _ _ len (Nat.mod_lt _ (nodes_pos _))
  have live (x y : Query) : (lessQuery x y).eval src.tape i.val ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [field,chooseQuery_eval _ _ _ _ _ (live _ _),lessQuery_eval,lp]
  simp only [N,smallQuery_eval]
  cases h : a with
  | none =>
    have hh : leafOfWire (height (addressWidth src)) 0 (i.val%nodes (height (addressWidth src))) = none := h
    simp [origin,hh]
  | some k =>
    have calcLiteral : literalIndex.eval src.tape i.val = (paddedLabel n k).val := by
      rw [literalIndex,chooseQuery_eval _ _ _ _ _ (live _ _),lessQuery_eval]
      have d : (sub leaf (N 1)).eval src.tape i.val = k := by
        change leaf.eval src.tape i.val - (N 1).eval src.tape i.val = _
        rw [lp,h]
        simp [N]
      rw [d]
      change (if (decide (k<rowSize.eval src.tape i.val)).toNat = 1 then k else (N 0).eval src.tape i.val) = _
      have size : rowSize.eval src.tape i.val = n+1 := by simp [rowSize,add,N,Query.eval,Arith.eval,sourceAddressWidth_eval,n]
      rw [size]
      by_cases good : k<n+1 <;> simp [paddedLabel,good,N]
    simp only [Option.elim_some,Nat.zero_lt_succ,decide_true,Bool.toNat_true,ite_true]
    simp only [add,mul,div,literalBase,rowSize,Query.eval,Arith.eval,N,smallQuery_eval,
      sourceAddressWidth_eval,sourceAddressRows_eval,jp,sourceNodeCount_eval,calcLiteral]
    have hh : leafOfWire (height n) 0 (i.val%nodes (height n)) = some k := h
    simp only [origin,hh,Option.map_some,Option.elim_some,n,row,literal]

@[no_expose] def emit : Transducer := emitScatter prefixQuery treeQuery field

def leafClock (n : ℕ) : Program (Fin (localWidth n)) :=
  [(generatedLayer (origin n)).rename finSumFinEquiv.toEmbedding]

theorem emit_output (src : Source) :
    emit.output src.tape = Input.ofList (encode (leafClock (addressWidth src))).bits := by
  exact emitScatter_output _ _ _ _ _ (prefix_eval src 0) (tree_eval src 0) (field_eval src)

theorem emit_read (src : Source) : read (emit.output src.tape).toList =
    some ⟨_,leafClock (addressWidth src)⟩ := by
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCRTEqualityLeavesEmit
