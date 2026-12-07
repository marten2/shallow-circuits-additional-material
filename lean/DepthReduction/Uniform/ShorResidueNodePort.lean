module

public import DepthReduction.Uniform.ShorResidueBankNumbering
public import DepthReduction.Uniform.ShorCountTreeClockCount
public import DepthReduction.Uniform.SerializedNativeGateRows

/-! # Globally placed count-node wire queries from source data -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode ShorUniform ShorCountTree ShorCountCombine ShorProductCoefficientStream
open SerializedNativeGateRows TerminalSeedSerialize

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private def field (j : ℕ) : Query := .reindex unaryFieldQuery (smallQuery j)

private theorem field_eval (before after : List ℕ) (v : ℕ) :
    (field before.length).eval (Input.ofList ((before ++ v :: after).flatMap putNat)) 0 = v := by
  simp only [field,Query.eval,smallQuery_eval,List.flatMap_append,List.flatMap_cons]
  simpa only [List.nil_append,List.length_nil,Nat.zero_mul,Nat.zero_add,List.append_assoc] using
    unaryFieldQuery_eval [] (after.flatMap putNat) before v

private def localCoordinates : Query :=
  .arithAt .add (subtreeBaseAt (.arithAt .add (field 1) (smallQuery 1)) (field 2) (field 3))
    (nodeOffsetAt (field 1) (field 4))

private theorem localCoordinates_eval (room d p j q : ℕ) (valid : j < 2^p)
    (fit : 2^((d+1)+p) ≤ room) :
    localCoordinates.eval (Input.ofList ([room,d,p,j,q].flatMap putNat)) 0 =
      subtreeBase (d+1) p j+nodeOffset d q := by
  let t := Input.ofList ([room,d,p,j,q].flatMap putNat)
  have readD : (field 1).eval t 0 = d := field_eval [room] [p,j,q] d
  have readP : (field 2).eval t 0 = p := field_eval [room,d] [j,q] p
  have readJ : (field 3).eval t 0 = j := field_eval [room,d,p] [q] j
  have readQ : (field 4).eval t 0 = q := field_eval [room,d,p,j] [] q
  have cut : (.arithAt .add (field 1) (smallQuery 1) : Query).eval t 0 = d+1 := by
    change (field 1).eval t 0 + (smallQuery 1).eval t 0 = _
    rw [readD,smallQuery_eval]
  have len : room ≤ t.length := by
    simp [t,Input.ofList,putNat,List.flatMap_cons]
  have cap : 2^((d+1)+p) ≤ t.length+2 := fit.trans (by omega)
  have capD : 2^d ≤ room := (Nat.pow_le_pow_right (by decide) (by omega : d ≤ d+1+p)).trans fit
  have addr := subtreeBaseAt_eval (.arithAt .add (field 1) (smallQuery 1))
    (field 2) (field 3) t 0 (by rw [cut,readP]; exact cap) rfl rfl
    (by rw [readJ,readP]; exact valid)
  have port := nodeOffsetAt_eval (field 1) (field 4) t 0 (by rw [readD]; omega)
  change (subtreeBaseAt (.arithAt .add (field 1) (smallQuery 1)) (field 2) (field 3)).eval t 0 +
    (nodeOffsetAt (field 1) (field 4)).eval t 0 = _
  rw [addr,port,cut,readP,readJ,readD,readQ]

/-- The extra unary field supplies polynomial size room, computed
from the actual leaf count. It carries no externally supplied layout. -/
@[no_expose] def sourceNodeTreeOffset (degree : ℕ) (d p j wire : Query) : Query :=
  readRecordAt degree localCoordinates [sourcePaddedLeaves,d,p,j,wire]

theorem sourceNodeTreeOffset_eval (src : Source) (degree : ℕ) (d p j wire : Query) (i : ℕ)
    (fit : i < (src.tape.length+2)^degree)
    (level : (d.eval src.tape i+1)+p.eval src.tape i ≤ siteHeight src)
    (rank : j.eval src.tape i < 2^p.eval src.tape i) :
    (sourceNodeTreeOffset degree d p j wire).eval src.tape i =
      subtreeBase (d.eval src.tape i+1) (p.eval src.tape i) (j.eval src.tape i) +
        nodeOffset (d.eval src.tape i) (wire.eval src.tape i) := by
  rw [sourceNodeTreeOffset,readRecordAt_eval _ _ _ _ _ fit]
  simp only [List.flatMap_cons,List.flatMap_nil,sourcePaddedLeaves_eval,size_pow]
  exact localCoordinates_eval _ _ _ _ _ rank (Nat.pow_le_pow_right (by decide) level)

/-- The wire of a checked count node in the final row-major bank,
including the selected CRT site's copies and private subtree work. -/
@[no_expose] def sourcePlacedNodeWire (degree : ℕ) (d p site rank wire : Query) : Query :=
  sourceSiteBankAddress site (.arithAt .add (.arithAt .add factorCount sourceBankColumns)
    (sourceNodeTreeOffset degree d p rank wire))

theorem sourcePlacedNodeWire_eval (src : Source) (degree : ℕ) (d p site rank wire : Query) (i : ℕ)
    (fit : i < (src.tape.length+2)^degree)
    (level : (d.eval src.tape i+1)+p.eval src.tape i ≤ siteHeight src)
    (rankFit : rank.eval src.tape i < 2^p.eval src.tape i) :
    (sourcePlacedNodeWire degree d p site rank wire).eval src.tape i =
      siteBankAddress src (site.eval src.tape i)
        (src.exponentWidth+lookupColumns src+
          (subtreeBase (d.eval src.tape i+1) (p.eval src.tape i) (rank.eval src.tape i) +
            nodeOffset (d.eval src.tape i) (wire.eval src.tape i))) := by
  rw [sourcePlacedNodeWire,sourceSiteBankAddress_eval]
  change siteBankAddress src _ (factorCount.eval src.tape i+sourceBankColumns.eval src.tape i+_) = _
  rw [factorCount_eval,sourceBankColumns_eval,sourceNodeTreeOffset_eval _ _ _ _ _ _ _ fit level rankFit]

theorem sourcePlacedNodeWire_workspace (degree : ℕ) (d p site rank wire : Query) :
    ∃ C, ∀ n, (sourcePlacedNodeWire degree d p site rank wire).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(sourcePlacedNodeWire degree d p site rank wire).workspaceBits_le⟩

end DepthReduction.Uniform.ShorResidueSource
