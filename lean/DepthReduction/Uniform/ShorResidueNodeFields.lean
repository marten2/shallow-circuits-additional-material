module

public import DepthReduction.Uniform.ShorResidueNodeSource

/-! # Gate fields read from the actual source-indexed count node -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Circuit CircuitCode ShorUniform ShorCountTree ShorCountCombine
open ShorProductExtensionPacking NativeTransferScan TerminalSeedSerialize

private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def k := smallQuery

private def byteLength : Query := .counter ⟨0,0,.set 0 .length⟩

private theorem byteLength_eval (t : Input) (i : ℕ) : byteLength.eval t i = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

private def radix := add byteLength (k 1)
private def localPos := positionQuery 4
private def localField := mod localPos radix
private def localGate := mod (div localPos radix) radix
private def localClock := div (div localPos radix) radix

private def nodeRecordRadix (child : Query) :=
  add (.reindex emitSourceCountNode.lengthQuery child) (k 1)

private def sourceAddress (child clock slot field : Query) :=
  let r := nodeRecordRadix child
  add (mul (add (mul clock r) slot) r) field

private def addressDegree := 3*(emitSourceCountNode.lengthQuery.outputDegree+1)

private def nodeAt (inner child clock slot field : Query) :=
  sourceNodeQuery addressDegree inner child (sourceAddress child clock slot field)

/-- The gate count can vary with the native clock and exact node size. -/
@[no_expose] def sourceNodeGateCount (child clock : Query) : Query :=
  nodeAt (gateCountAt localClock) child clock (k 0) (k 0)

@[no_expose] def sourceNodeFieldCount (child clock slot : Query) : Query :=
  nodeAt (nativeGateLengthAt localClock localGate) child clock slot (k 0)

@[no_expose] def sourceNodeFieldValue (child clock slot field : Query) : Query :=
  nodeAt (nativeGateFieldAt localClock localGate localField) child clock slot field

private theorem packed (n c g f : ℕ) (gFit : g < n) (fFit : f < n) :
    ((c*n+g)*n+f)/n/n = c ∧ ((c*n+g)*n+f)/n%n = g ∧ ((c*n+g)*n+f)%n = f := by
  have p : 0 < n := by omega
  have divA : ((c*n+g)*n+f)/n = c*n+g := by
    rw [Nat.mul_comm (c*n+g),Nat.add_comm,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt fFit,Nat.zero_add]
  have divB : (c*n+g)/n = c := by
    rw [Nat.mul_comm c,Nat.add_comm,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt gFit,Nat.zero_add]
  have modA : ((c*n+g)*n+f)%n = f := by
    rw [Nat.mul_comm (c*n+g),Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fFit]
  have modB : (c*n+g)%n = g := by
    rw [Nat.mul_comm c,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt gFit]
  rw [divA,divB,modA,modB]
  exact ⟨rfl,rfl,rfl⟩

private theorem localPosition (t : Input) (c g f : ℕ)
    (hc : c < t.length+1) (hg : g < t.length+1) (hf : f < t.length+1) :
    let n := t.length+1
    let a := (c*n+g)*n+f
    localClock.eval t a = c ∧ localGate.eval t a = g ∧ localField.eval t a = f := by
  let n := t.length+1
  let a := (c*n+g)*n+f
  have inner : c*n+g < n^2 := by
    rw [pow_two]
    have hi : c*n+g < (c+1)*n := by rw [Nat.succ_mul]; omega
    exact hi.trans_le (Nat.mul_le_mul_right _ hc)
  have size : a < n^3 := by
    rw [pow_succ]
    have hi : (c*n+g)*n+f < (c*n+g+1)*n := by rw [Nat.succ_mul]; omega
    exact hi.trans_le (Nat.mul_le_mul_right _ inner)
  have fit : a < (t.length+2)^4 := size.trans_le
    ((Nat.pow_le_pow_left (by omega : n ≤ t.length+2) _).trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have rd : ∀ i, radix.eval t i = n := by
    simp [radix,add,k,Query.eval,Arith.eval,byteLength_eval,smallQuery_eval,n]
  change localClock.eval t a = _ ∧ localGate.eval t a = _ ∧ localField.eval t a = _
  simp only [localClock,localGate,localField,div,mod,Query.eval,Arith.eval,rd]
  rw [show localPos.eval t a = a from positionQuery_eval 4 t a fit]
  exact packed n c g f hg hf

private theorem nodeAt_eval (src : Source) (inner child clock slot field : Query)
    (i d c g f : ℕ) (hd : child.eval src.tape i = d) (hc : clock.eval src.tape i = c)
    (hg : slot.eval src.tape i = g) (hf : field.eval src.tape i = f)
    (level : d ≤ siteHeight src) (request : d < (src.tape.length+2)^3)
    (inside : let tape := Input.ofList (encode (numberedNode (size d) (size d))).bits
      c < tape.length+1 ∧ g < tape.length+1 ∧ f < tape.length+1) :
    let tape := Input.ofList (encode (numberedNode (size d) (size d))).bits
    let n := tape.length+1
    let a := (c*n+g)*n+f
    (nodeAt inner child clock slot field).eval src.tape i = inner.eval tape a ∧
      localClock.eval tape a = c ∧ localGate.eval tape a = g ∧ localField.eval tape a = f := by
  let tape := Input.ofList (encode (numberedNode (size d) (size d))).bits
  let n := tape.length+1
  let a := (c*n+g)*n+f
  have hlen : emitSourceCountNode.lengthQuery.eval src.tape d = tape.length := by
    have e := congrArg Input.length (emitSourceCountNode_output src d level request)
    change emitSourceCountNode.lengthQuery.eval src.tape (d%(src.tape.length+2)^3) = _ at e
    simpa only [Nat.mod_eq_of_lt request] using e
  have hn : n ≤ (src.tape.length+2)^(emitSourceCountNode.lengthQuery.outputDegree+1) := by
    have h := emitSourceCountNode.lengthQuery.eval_lt src.tape d
    rw [hlen] at h
    apply h.trans_le
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have rd : (nodeRecordRadix child).eval src.tape i = n := by
    change emitSourceCountNode.lengthQuery.eval src.tape (child.eval src.tape i) +
      (k 1).eval src.tape i = _
    rw [hd,hlen,show (k 1).eval src.tape i = 1 from smallQuery_eval ..]
  have addr : (sourceAddress child clock slot field).eval src.tape i = a := by
    change ((clock.eval src.tape i*(nodeRecordRadix child).eval src.tape i+slot.eval src.tape i)*
      (nodeRecordRadix child).eval src.tape i+field.eval src.tape i) = _
    rw [hc,rd,hg,hf]
  obtain ⟨ic,ig,fi⟩ := inside
  change c < n at ic
  change g < n at ig
  change f < n at fi
  have initial : c*n+g < n^2 := by
    rw [pow_two]
    have hi : c*n+g < (c+1)*n := by rw [Nat.succ_mul]; omega
    exact hi.trans_le (Nat.mul_le_mul_right _ ic)
  have fit : a < (src.tape.length+2)^addressDegree := calc
    _ < n^3 := by
      rw [pow_succ]
      have hi : (c*n+g)*n+f < (c*n+g+1)*n := by rw [Nat.succ_mul]; omega
      exact hi.trans_le (Nat.mul_le_mul_right _ initial)
    _ ≤ _ := by
      rw [addressDegree,Nat.mul_comm 3,pow_mul]
      exact Nat.pow_le_pow_left hn _
  exact ⟨sourceNodeQuery_eval src _ _ _ _ _ _ _ hd addr level request fit,localPosition tape c g f ic ig fi⟩

theorem sourceNodeGateCount_eval (src : Source) (child clock : Query) (i d : ℕ)
    (level : d ≤ siteHeight src) (request : d < (src.tape.length+2)^3)
    (hc : child.eval src.tape i = d)
    (r : Fin (encode (numberedNode (size d) (size d))).clocks.length)
    (hr : clock.eval src.tape i = r.val)
    (inside : r.val < (encode (numberedNode (size d) (size d))).bits.length+1) :
    (sourceNodeGateCount child clock).eval src.tape i =
      (encode (numberedNode (size d) (size d))).clocks[r.val].length := by
  have h := nodeAt_eval src (gateCountAt localClock) child clock (k 0) (k 0) i d r.val 0 0
    hc hr (smallQuery_eval ..) (smallQuery_eval ..) level request (by exact ⟨inside,by omega,by omega⟩)
  rw [sourceNodeGateCount,h.1]
  exact gateCountAt_eval _ r _ _ h.2.1

theorem sourceNodeFieldCount_eval (src : Source) (child clock slot : Query) (i d : ℕ)
    (level : d ≤ siteHeight src) (request : d < (src.tape.length+2)^3)
    (hc : child.eval src.tape i = d)
    (r : Fin (encode (numberedNode (size d) (size d))).clocks.length)
    (g : Fin (encode (numberedNode (size d) (size d))).clocks[r.val].length)
    (hr : clock.eval src.tape i = r.val) (hg : slot.eval src.tape i = g.val)
    (ri : r.val < (encode (numberedNode (size d) (size d))).bits.length+1)
    (gi : g.val < (encode (numberedNode (size d) (size d))).bits.length+1) :
    (sourceNodeFieldCount child clock slot).eval src.tape i =
      (nativeGateFields (encode (numberedNode (size d) (size d))).clocks[r.val][g.val]).length := by
  have h := nodeAt_eval src (nativeGateLengthAt localClock localGate) child clock slot (k 0) i d r.val g.val 0
    hc hr hg (smallQuery_eval ..) level request (by exact ⟨ri,gi,by omega⟩)
  rw [sourceNodeFieldCount,h.1]
  exact nativeGateLengthAt_eval _ r g _ _ _ h.2.1 h.2.2.1

theorem sourceNodeFieldValue_eval (src : Source) (child clock slot field : Query) (i d : ℕ)
    (level : d ≤ siteHeight src) (request : d < (src.tape.length+2)^3)
    (hc : child.eval src.tape i = d)
    (r : Fin (encode (numberedNode (size d) (size d))).clocks.length)
    (g : Fin (encode (numberedNode (size d) (size d))).clocks[r.val].length)
    (f : Fin (nativeGateFields (encode (numberedNode (size d) (size d))).clocks[r.val][g.val]).length)
    (hr : clock.eval src.tape i = r.val) (hg : slot.eval src.tape i = g.val)
    (hf : field.eval src.tape i = f.val)
    (ri : r.val < (encode (numberedNode (size d) (size d))).bits.length+1)
    (gi : g.val < (encode (numberedNode (size d) (size d))).bits.length+1)
    (fi : f.val < (encode (numberedNode (size d) (size d))).bits.length+1) :
    (sourceNodeFieldValue child clock slot field).eval src.tape i =
      (nativeGateFields (encode (numberedNode (size d) (size d))).clocks[r.val][g.val])[f.val] := by
  have h := nodeAt_eval src (nativeGateFieldAt localClock localGate localField) child clock slot field
    i d r.val g.val f.val hc hr hg hf level request (by exact ⟨ri,gi,fi⟩)
  rw [sourceNodeFieldValue,h.1]
  exact nativeGateFieldAt_eval _ r g _ _ _ _ h.2.1 h.2.2.1 f h.2.2.2

end DepthReduction.Uniform.ShorResidueSource
