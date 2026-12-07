module

public import DepthReduction.Uniform.ShorCRTEqualityTreeCode
public import DepthReduction.Uniform.ShorIntervalTreeOffsetQuery
public import DepthReduction.Uniform.ShorCountPrepRadixEmit

/-! # Source queries for each occupied equality-tree Toffoli site -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityTreeQuery

open Circuit ShorUniform ShorRawCRTArm ShorCRTEqualityCopyEmit ShorCountingReadout
open ShorCRTEqualityLeavesEmit (prefixWidth)
open ShorCRTEqualityTreeCode (clockAddress)
open ShorIntervalTreeClock ShorWideCorrectionTape TerminalSeedSerialize

private def N := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div

@[no_expose] def sourceLeafCount : Query := div (add sourceNodeCount (N 1)) (N 2)

theorem sourceLeafCount_eval (src : Source) (i : ℕ) :
    sourceLeafCount.eval src.tape i = 2^height (addressWidth src) := by
  change (sourceNodeCount.eval src.tape i+(N 1).eval src.tape i)/(N 2).eval src.tape i = _
  rw [sourceNodeCount_eval,show (N 1).eval src.tape i = 1 from smallQuery_eval 1 _ _,
    show (N 2).eval src.tape i = 2 from smallQuery_eval 2 _ _,nodes_formula,pow_succ]
  exact Nat.mul_div_left _ (by decide)

@[no_expose] def sourcePrefix : Query :=
  add (add sourceAddressWidth sourceAddressRows) (mul sourceAddressRows (add sourceAddressWidth (N 1)))

theorem sourcePrefix_eval (src : Source) (i : ℕ) :
    sourcePrefix.eval src.tape i = prefixWidth (addressWidth src) := by
  simp [sourcePrefix,add,mul,N,Query.eval,Arith.eval,sourceAddressWidth_eval,sourceAddressRows_eval]

/-- At each live level `p`, the native left-to-right enumeration has
exactly `2^p` Toffoli sites. Only the original tape and the level query
are involved. -/
@[no_expose] def levelSize (p : Query) : Query :=
  .reindex (.pullback ShorCountPrepRadix.twoPowAt sourceLeafCount (blankLength sourceLeafCount).bitQuery) p

theorem levelSize_eval (p : Query) (src : Source) (i : ℕ)
    (live : p.eval src.tape i ≤ height (addressWidth src)) :
    (levelSize p).eval src.tape i = 2^p.eval src.tape i := by
  let t := (blankLength sourceLeafCount).output src.tape
  have len : t.length = 2^height (addressWidth src) := sourceLeafCount_eval src 0
  change ShorCountPrepRadix.twoPowAt.eval t (p.eval src.tape i) = _
  apply ShorCountPrepRadix.twoPowAt_eval
  rw [len]
  exact (Nat.pow_le_pow_right (by decide) live).trans (by omega)

/-- Actual wire ordinal of a port of a native Toffoli in a source equality
tree. Row, level and site coordinates are queries of the same tape. -/
@[no_expose] def portAt (p row site : Query) (k : Fin 3) : Query :=
  let position := add (mul (N 3) (add (mul (add sourceLeafCount (N 2)) (levelSize p)) site)) (N k.val)
  add (add sourcePrefix (mul sourceNodeCount row))
    (.reindex (.pullback subtreePortAt sourceLeafCount (blankLength sourceLeafCount).bitQuery) position)

theorem portAt_eval (p row site : Query) (k : Fin 3) (src : Source) (i d a : ℕ)
    (level : p.eval src.tape i = a) (shape : d+1+a = height (addressWidth src))
    (inside : site.eval src.tape i < 2^a) :
    (portAt p row site k).eval src.tape i =
      clockAddress (addressWidth src) d a (row.eval src.tape i) (site.eval src.tape i) k := by
  let t := (blankLength sourceLeafCount).output src.tape
  have len : t.length = 2^height (addressWidth src) := sourceLeafCount_eval src 0
  have live : p.eval src.tape i ≤ height (addressWidth src) := by rw [level,← shape]; omega
  have s := levelSize_eval p src i live
  rw [level] at s
  have atPort : subtreePortAt.eval t (portPosition t (2^a) (site.eval src.tape i) k) =
      subtreeOffset d a (site.eval src.tape i)+localPort d k :=
    subtreePortAt_eval t d a _ k (len.trans (congrArg (fun h => (2 : ℕ)^h) shape.symm)) inside
  change sourcePrefix.eval src.tape i+sourceNodeCount.eval src.tape i*row.eval src.tape i+
    subtreePortAt.eval t ((add (mul (N 3) (add (mul (add sourceLeafCount (N 2)) (levelSize p)) site))
      (N k.val)).eval src.tape i) = _
  have addr :
      (add (mul (N 3) (add (mul (add sourceLeafCount (N 2)) (levelSize p)) site)) (N k.val)).eval src.tape i =
        portPosition t (2^a) (site.eval src.tape i) k := by
    simp [add,mul,N,Query.eval,Arith.eval,sourceLeafCount_eval,s,len,portPosition,
      ShorIntervalTreeClock.offsetPosition]
  rw [addr,atPort,sourcePrefix_eval,sourceNodeCount_eval,clockAddress,shape]
  omega

open ShorCleanAdder (Atom toffoliFields seek seek_eval)
open CircuitCode

def gateFields (a b t : ℕ) : List (List ℕ) :=
  (toffoliFields .left .right .hi).map (fun xs => xs.drop 1 |>.map (fun x =>
    match x with | .left => a | .right => b | .hi => t | .tag v => v.val | _ => 0))

theorem gateFields_bytes (a b t k : ℕ) (hk : k < toffoliDepth) :
    ((gateFields a b t)[k]?.getD []).flatMap putNat =
      ((toffoliCode a b t)[k]?.getD []).flatMap putGate := by
  change k < 10 at hk
  interval_cases k <;> simp [gateFields,toffoliFields,toffoliCode,putGate,putList,List.append_assoc]

private def gateField (p row site : Query) : Atom → Query
  | .left => portAt p row site 0
  | .right => portAt p row site 1
  | .hi => portAt p row site 2
  | .tag k => N k.val
  | _ => N 0

/-- Query any padded unary payload field in a selected native Toffoli
clock. The enclosing stream uses the actual row length to discard padding. -/
@[no_expose] def fieldAt (p row site clock slot : Query) : Query :=
  seek clock ((toffoliFields .left .right .hi).map fun xs =>
    seek slot ((xs.drop 1).map (gateField p row site)))

theorem fieldAt_eval (p row site clock slot : Query) (src : Source) (i d a : ℕ)
    (level : p.eval src.tape i = a) (shape : d+1+a = height (addressWidth src))
    (inside : site.eval src.tape i < 2^a) :
    let n := addressWidth src
    let r := row.eval src.tape i
    let j := site.eval src.tape i
    (fieldAt p row site clock slot).eval src.tape i =
      (((gateFields (clockAddress n d a r j 0) (clockAddress n d a r j 1)
        (clockAddress n d a r j 2))[clock.eval src.tape i]?.getD [])[slot.eval src.tape i]?).getD 0 := by
  dsimp only
  rw [fieldAt,seek_eval]
  simp only [gateFields,List.getElem?_map,Option.map_map,Function.comp_def]
  cases h : (toffoliFields Atom.left Atom.right Atom.hi)[clock.eval src.tape i]? with
  | none => simp
  | some xs =>
    simp only [Option.map_some,Option.getD_some]
    rw [seek_eval]
    simp only [List.getElem?_map,Option.map_map,Function.comp_def]
    cases h₀ : (xs.drop 1)[slot.eval src.tape i]? with
    | none => simp
    | some x =>
      cases x <;> simp [gateField,N,portAt_eval _ _ _ _ src i d a level shape inside]

end DepthReduction.Uniform.ShorCRTEqualityTreeQuery
