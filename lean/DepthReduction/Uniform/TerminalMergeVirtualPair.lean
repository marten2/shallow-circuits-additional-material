module

public import DepthReduction.Uniform.ShorProductExtensionFrames
public import DepthReduction.Uniform.TerminalSerializedChainQueries

/-! # A framed pair of virtual input tapes -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeVirtualPair

open CircuitCode TerminalSerializedChain

/-- The unary header contains the left payload length. The remaining bits
are exactly the two tapes in order. -/
abbrev frame (l r : Input) : Input := ShorProductExtensionFrames.comparisonFrame l r

@[no_expose] def left : Transducer := ShorProductExtensionFrames.arm false
@[no_expose] def right : Transducer := ShorProductExtensionFrames.arm true

@[simp] theorem left_output (l r : Input) : left.output (frame l r) = l :=
  ShorProductExtensionFrames.arm_output l r false

@[simp] theorem right_output (l r : Input) : right.output (frame l r) = r :=
  ShorProductExtensionFrames.arm_output l r true

@[simp] theorem frame_length (l r : Input) :
    (frame l r).length = l.length+1+l.length+r.length := by
  change (putNat l.length).length + (l.length + r.length) = _
  simp only [putNat,List.length_append,List.length_replicate,List.length_singleton]
  omega

/-- The header can be read directly through the frame's true addresses. -/
theorem frame_read_header (l r : Input) (i : ℕ) (fits : i ≤ l.length) :
    (frame l r).read i = decide (i < l.length) := by
  let h := Input.ofList (putNat l.length)
  have width : h.length = l.length+1 := by simp [h,Input.ofList,putNat]
  change (h.append (l.append r)).read i = _
  rw [Input.read_append,ite_eq_left (by rw [width]; omega)]
  simpa only [h,List.nil_append,List.append_nil,List.length_nil,Nat.zero_add] using
    SerializedScan.read_unary_field [] [] l.length i fits

/-- The left scan never enters the right payload at a valid left index. -/
theorem frame_read_left (l r : Input) (i : ℕ) (fits : i < l.length) :
    (frame l r).read (l.length+1+i) = l.read i := by
  let h := Input.ofList (putNat l.length)
  have width : h.length = l.length+1 := by simp [h,Input.ofList,putNat]
  change (h.append (l.append r)).read (l.length+1+i) = _
  rw [Input.read_append,ite_eq_right (by rw [width]; omega),
    show l.length+1+i-h.length = i by rw [width]; omega,Input.read_append,ite_eq_left fits]

/-- After the right offset, out-of-range reads retain the usual end marker. -/
theorem frame_read_right (l r : Input) (i : ℕ) :
    (frame l r).read (l.length+1+l.length+i) = r.read i := by
  let h := Input.ofList (putNat l.length)
  have width : h.length = l.length+1 := by simp [h,Input.ofList,putNat]
  change (h.append (l.append r)).read (l.length+1+l.length+i) = _
  rw [Input.read_append,ite_eq_right (by rw [width]; omega),
    show l.length+1+l.length+i-h.length = l.length+i by rw [width]; omega,
    Input.read_append,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem frame_left_address_lt (l r : Input) (i : ℕ) (fits : i < l.length) :
    l.length+1+i < (frame l r).length := by simp only [frame_length]; omega

theorem frame_right_address_lt (l r : Input) (i : ℕ) (fits : i < r.length) :
    l.length+1+l.length+i < (frame l r).length := by simp only [frame_length]; omega

/-- The decoded tapes are strictly shorter than their framing. This includes
both empty-payload cases. -/
theorem projections_length (l r : Input) :
    (left.output (frame l r)).length = l.length ∧ (right.output (frame l r)).length = r.length ∧
    l.length < (frame l r).length ∧ r.length < (frame l r).length := by
  simp only [left_output,right_output,frame_length,true_and]
  omega

/-- Compute the frame of two source-generated tapes by recomputation. -/
@[no_expose] def emit (l r : Transducer) : Transducer :=
  (unaryStream l.lengthQuery).append (l.append r)

@[simp] theorem emit_output (l r : Transducer) (t : Input) :
    (emit l r).output t = frame (l.output t) (r.output t) := by
  rw [emit,Transducer.append_output,Transducer.append_output,unaryStream_output]
  rfl

end DepthReduction.Uniform.TerminalMergeVirtualPair
