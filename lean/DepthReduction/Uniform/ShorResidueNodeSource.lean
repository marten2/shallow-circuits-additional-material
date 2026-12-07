module

public import DepthReduction.Uniform.ShorCountTreeClockCount
public import DepthReduction.Uniform.ShorCountTreeGateFields
public import DepthReduction.Uniform.ShorResidueSiteDimensions
public import DepthReduction.Uniform.ShorProductReciprocalRows
public import DepthReduction.Uniform.ShorWideStream

/-! # Source-indexed count-node bytes and gate queries -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Circuit CircuitCode ShorUniform ShorCountTree ShorCountCombine
open ShorWideCorrectionTape ShorWideStream ShorProductReciprocalRows ShorProductCoefficientStream
open ShorProductExtensionPacking NativeTransferScan SerializedNativeGateRows TerminalSeedSerialize

private def childSize : Query :=
  .pullback ShorCountPrepRadix.twoPowAt sourcePaddedLeaves (blankLength sourcePaddedLeaves).bitQuery

private def childDimensions : Transducer :=
  indexedAppend 3 (indexedUnary 3 childSize) (indexedUnary 3 childSize)

/-- A node's clean gate bytes are generated directly from the original
source tape and its child-level ordinal. No program is a source field. -/
@[no_expose] def emitSourceCountNode : Transducer := ShorWideStream.indexedComp 3 emitNode childDimensions

theorem emitSourceCountNode_output (src : Source) (d : ℕ) (fits : d ≤ siteHeight src)
    (request : d < (src.tape.length+2)^3) :
    indexedOutput 3 emitSourceCountNode src.tape d =
      Input.ofList (encode (numberedNode (size d) (size d))).bits := by
  let t := (blankLength sourcePaddedLeaves).output src.tape
  have length : t.length = 2^siteHeight src := by
    change sourcePaddedLeaves.eval src.tape 0 = _
    rw [sourcePaddedLeaves_eval,size_pow]
  have room : 2^d ≤ t.length+2 := by rw [length]; exact (Nat.pow_le_pow_right (by decide) fits).trans (by omega)
  have sizeEq : childSize.eval src.tape d = size d := by
    change ShorCountPrepRadix.twoPowAt.eval t d = _
    rw [ShorCountPrepRadix.twoPowAt_eval _ _ room,size_pow]
  rw [emitSourceCountNode,ShorWideStream.indexedComp_output _ _ _ _ _ request,childDimensions,
    indexedAppend_output _ _ _ _ _ request,indexedUnary_output _ _ _ _ request,sizeEq,Input.append_ofList]
  exact emitNode_output _ _

theorem emitSourceCountNode_workspace :
    ∃ C, ∀ n, emitSourceCountNode.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitSourceCountNode.workspaceBits_le⟩

/-- On the original tape, the value provided by `child` names a
node program and `address` names a query position inside that program. -/
@[no_expose] def sourceNodeQuery (addressDegree : ℕ) (outer child address : Query) : Query :=
  let raw := emitSourceCountNode
  .reindex (.pullbackIndexed 3 addressDegree outer raw.lengthQuery raw.bitQuery)
    (packAddress addressDegree child address)

private theorem indexedNativeQuery_eval (k d : ℕ) (outer : Query) (raw : Transducer)
    (t : Input) (r a : ℕ) (posFit : a < (t.length+2)^d) :
    (Query.pullbackIndexed k d outer raw.lengthQuery raw.bitQuery).eval t
      (Query.requestAddress k d t.length r a) = outer.eval (indexedOutput k raw t r) a := by
  let addr := Query.requestAddress k d t.length r a
  obtain ⟨req,off⟩ := Query.requestAddress_decode (degree := k) (request := r) posFit
  have fit : addr < (t.length+2)^(k+d) :=
    Query.requestAddress_lt (degree := k) (request := r) posFit
  change (Query.pullbackIndexed k d outer raw.lengthQuery raw.bitQuery).eval t addr = _
  rw [Query.eval,Nat.mod_eq_of_lt fit]
  change outer.eval _ (addr%(t.length+2)^d) = _
  rw [show addr/(t.length+2)^d = r%(t.length+2)^k from req,
    show addr%(t.length+2)^d = a from off]
  unfold indexedOutput
  simp only [Query.requestAddress,Nat.mod_mod]

theorem sourceNodeQuery_eval (src : Source) (addressDegree : ℕ) (outer child address : Query) (i d a : ℕ)
    (hc : child.eval src.tape i = d) (ha : address.eval src.tape i = a)
    (level : d ≤ siteHeight src) (request : d < (src.tape.length+2)^3)
    (fit : a < (src.tape.length+2)^addressDegree) :
    (sourceNodeQuery addressDegree outer child address).eval src.tape i =
      outer.eval (Input.ofList (encode (numberedNode (size d) (size d))).bits) a := by
  have eqAdr : (packAddress addressDegree child address).eval src.tape i =
      Query.requestAddress 3 addressDegree src.tape.length d a := by
    rw [packAddress_eval,hc,ha,Query.requestAddress,Nat.mod_eq_of_lt request]
    rfl
  change (Query.pullbackIndexed 3 addressDegree outer emitSourceCountNode.lengthQuery
      emitSourceCountNode.bitQuery).eval src.tape ((packAddress addressDegree child address).eval src.tape i) = _
  rw [eqAdr,indexedNativeQuery_eval _ _ _ _ _ _ _ fit,
    emitSourceCountNode_output src d level request]

theorem sourceNodeQuery_workspace (addressDegree : ℕ) (outer child address : Query) :
    ∃ C, ∀ n, (sourceNodeQuery addressDegree outer child address).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(sourceNodeQuery addressDegree outer child address).workspaceBits_le⟩

end DepthReduction.Uniform.ShorResidueSource
