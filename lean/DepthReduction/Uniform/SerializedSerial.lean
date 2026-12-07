module

public import DepthReduction.Uniform.SerializedScan

/-! # A fixed transducer for serial composition of encoded circuits

The input is the concatenation of two complete self-delimiting circuit
descriptions of equal width. The transducer locates the right-hand
header by scanning the complete left circuit. It writes one width and
the combined clock count, then streams the two clock payloads in order.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open CircuitCode

/-- The portion of the tape after the width and clock-count fields. -/
def payload (c : CircuitCode) : List Bool := c.clocks.flatMap (putList putGate)

theorem bits_header_payload (c : CircuitCode) :
    c.bits = putNat c.width ++ putNat c.clocks.length ++ payload c := by
  simp [bits, putList, payload, List.append_assoc]

/-- Retain the left width, count, and end offset. Read the right width
and count and leave the cursor at the first right-hand clock. -/
def pairedHeader : Code 8 :=
  .seq circuit (.seq (.set 2 (.reg 0)) (.seq (unary 0 1) (unary 0 3)))

theorem pairedHeader_correct {cap : ℕ} (p q : CircuitCode) (pos : ℕ) (hcap : 4 < cap)
    (fits : (p.bits ++ q.bits).length < cap) (s : Fin 8 → Fin cap) (start : (s 0).val = 0) :
    let t := Input.ofList (p.bits ++ q.bits)
    let out := pairedHeader.run (by omega : 0 < cap) t pos s
    (out 0).val = p.bits.length + (putNat q.width).length + (putNat q.clocks.length).length ∧
      (out 1).val = q.width ∧ (out 2).val = p.bits.length ∧
      (out 3).val = q.clocks.length ∧ (out 5).val = p.clocks.length ∧ (out 7).val = p.width := by
  let t := Input.ofList (p.bits ++ q.bits)
  have hp : 0 < cap := by omega
  let a := circuit.run hp t pos s
  let b := Function.update a 2 (a 0)
  let d := (unary 0 1).run hp t pos b
  have tfits : t.length < cap := fits
  have leftTape : t = Input.ofList ([] ++ p.bits ++ q.bits) := rfl
  obtain ⟨ac, ar, aw⟩ := circuit_correct t pos hcap s p [] q.bits leftTape tfits start
  have bc : (b 0).val = p.bits.length := by
    simpa only [b, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
      List.length_nil, Nat.zero_add] using ac
  have bend : (b 2).val = p.bits.length := by
    simpa only [b, Function.update_self, List.length_nil, Nat.zero_add] using ac
  have br : (b 5).val = p.clocks.length := by
    simpa only [b, Function.update_of_ne (by decide : (5 : Fin 8) ≠ 2)] using ar
  have bw : (b 7).val = p.width := by
    simpa only [b, Function.update_of_ne (by decide : (7 : Fin 8) ≠ 2)] using aw
  have widthTape : t = Input.ofList
      (p.bits ++ putNat q.width ++ (putNat q.clocks.length ++ payload q)) := by
    simp [t, bits_header_payload q, List.append_assoc]
  obtain ⟨dc, dw, dk⟩ := unary_correct t pos (by omega : 1 < cap) b 0 1 (by decide) p.bits
    (putNat q.clocks.length ++ payload q) q.width widthTape tfits bc
  have countTape : t = Input.ofList
      ((p.bits ++ putNat q.width) ++ putNat q.clocks.length ++ payload q) := by
    simp [t, bits_header_payload q, List.append_assoc]
  obtain ⟨ec, er, ek⟩ := unary_correct t pos (by omega : 1 < cap) d 0 3 (by decide)
    (p.bits ++ putNat q.width) (payload q) q.clocks.length countTape tfits
    (by simpa only [List.length_append] using dc)
  simp only [pairedHeader, Code.run, Expr.eval]
  refine ⟨by simpa only [List.length_append] using ec, ?_, ?_, er, ?_, ?_⟩
  · exact (congrArg Fin.val (ek 1 (by decide) (by decide))).trans dw
  · exact (congrArg Fin.val ((ek 2 (by decide) (by decide)).trans
      (dk 2 (by decide) (by decide)))).trans bend
  · exact (congrArg Fin.val ((ek 5 (by decide) (by decide)).trans
      (dk 5 (by decide) (by decide)))).trans br
  · exact (congrArg Fin.val ((ek 7 (by decide) (by decide)).trans
      (dk 7 (by decide) (by decide)))).trans bw

def arrangeSerialMetadata : Code 8 :=
  .seq
    (.set 4 (.arith .add (.arith .add (.reg 7) (.reg 5)) (.const 2))) (.seq
    (.set 5 (.arith .add (.reg 5) (.reg 3))) (.seq
    (.set 1 (.arith .add (.arith .add (.reg 7) (.reg 5)) (.const 2)))
    (.set 6 (.arith .sub (.reg 2) (.reg 4)))))

/-- After the pair scan, register 0 holds the right payload offset,
1 holds the output header length, 4 holds the left payload offset,
6 holds the left payload length, and 7 holds the common width. -/
def serialMetadata : Code 8 := .seq pairedHeader arrangeSerialMetadata

private theorem payload_length_eq (c : CircuitCode) :
    c.bits.length = c.width + c.clocks.length + 2 + (payload c).length := by
  rw [bits_header_payload]
  simp [putNat]
  omega

theorem serialMetadata_correct {cap : ℕ} (p q : CircuitCode) (pos : ℕ) (hcap : 4 < cap)
    (fits : (p.bits ++ q.bits).length < cap) (s : Fin 8 → Fin cap) (start : (s 0).val = 0) :
    let out := serialMetadata.run (by omega : 0 < cap) (Input.ofList (p.bits ++ q.bits)) pos s
    (out 0).val = p.bits.length + q.width + q.clocks.length + 2 ∧
      (out 1).val = p.width + (p.clocks.length + q.clocks.length) + 2 ∧
      (out 4).val = p.width + p.clocks.length + 2 ∧
      (out 6).val = (payload p).length ∧
      (out 7).val = p.width := by
  let t := Input.ofList (p.bits ++ q.bits)
  have hp : 0 < cap := by omega
  let u := pairedHeader.run hp t pos s
  obtain ⟨u0, _, u2, u3, u5, u7⟩ := pairedHeader_correct p q pos hcap fits s start
  have left : p.bits.length = p.width + p.clocks.length + 2 + (payload p).length :=
    payload_length_eq p
  have right : q.bits.length = q.width + q.clocks.length + 2 + (payload q).length :=
    payload_length_eq q
  have two : 2 < cap := by omega
  have inputLen : p.bits.length + q.bits.length < cap := by simpa using fits
  have b1 : p.width + p.clocks.length < cap := by omega
  have b2 : p.width + p.clocks.length + 2 < cap := by omega
  have b3 : p.clocks.length + q.clocks.length < cap := by omega
  have b4 : p.width + (p.clocks.length + q.clocks.length) < cap := by omega
  have b5 : p.width + (p.clocks.length + q.clocks.length) + 2 < cap := by omega
  have b6 : p.bits.length - (p.width + p.clocks.length + 2) < cap := by omega
  have u0' : (u 0).val = p.bits.length + q.width + q.clocks.length + 2 := by
    have h : (u 0).val = p.bits.length + (putNat q.width).length +
        (putNat q.clocks.length).length := u0
    simp [putNat] at h
    omega
  have u2' : (u 2).val = p.bits.length := u2
  have u3' : (u 3).val = q.clocks.length := u3
  have u5' : (u 5).val = p.clocks.length := u5
  have u7' : (u 7).val = p.width := u7
  change (let out := arrangeSerialMetadata.run hp t pos u
          (out 0).val = p.bits.length + q.width + q.clocks.length + 2 ∧
          (out 1).val = p.width + (p.clocks.length + q.clocks.length) + 2 ∧
          (out 4).val = p.width + p.clocks.length + 2 ∧
          (out 6).val = (payload p).length ∧ (out 7).val = p.width)
  simp [arrangeSerialMetadata, Code.run, Expr.eval, Arith.eval, u0', u2', u3', u5', u7',
    Nat.mod_eq_of_lt two, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2, Nat.mod_eq_of_lt b3,
    Nat.mod_eq_of_lt b4, Nat.mod_eq_of_lt b5, Nat.mod_eq_of_lt b6]
  omega

def serialLeftAddress : Expr 8 := .arith .add (.reg 4) (.arith .sub .position (.reg 1))

def serialRightAddress : Expr 8 :=
  .arith .add (.reg 0) (.arith .sub .position (.arith .add (.reg 1) (.reg 6)))

def serialBit : Code 8 :=
  .branch (.arith .less .position (.reg 7)) (.set 0 (.const 1))
    (.branch (.arith .less .position (.arith .add (.reg 7) (.const 1))) (.set 0 (.const 0))
      (.branch (.arith .less .position (.arith .sub (.reg 1) (.const 1))) (.set 0 (.const 1))
        (.branch (.arith .less .position (.reg 1)) (.set 0 (.const 0))
          (.branch (.arith .less .position (.arith .add (.reg 1) (.reg 6)))
            (.set 0 (.bit serialLeftAddress)) (.set 0 (.bit serialRightAddress))))))

def serialTransducer : Transducer where
  lengthQuery := .counter ⟨7, 2, .seq serialMetadata
    (.set 0 (.arith .sub .length (.arith .add (.reg 7) (.const 2))))⟩
  bitQuery := .counter ⟨7, 2, .seq serialMetadata serialBit⟩

/-- The bound includes scratch words and the output counter. -/
theorem serialTransducer_workspaceBits (n : ℕ) :
    serialTransducer.workspaceBits n ≤ 8619 * Nat.clog 2 (n+2) := by
  exact serialTransducer.workspaceBits_le n

/-- The output tape's width field, clock count and payload cases. The
two payload addresses refer back to the original read-only tape. -/
def serialBitSpec (input : Input) (w header leftLen leftAt rightAt i : ℕ) : Bool :=
  if i < w then true
  else if i < w+1 then false
  else if i < header-1 then true
  else if i < header then false
  else if i < header+leftLen then input.read (leftAt+(i-header))
  else input.read (rightAt+(i-(header+leftLen)))

private theorem branch_less {r cap : ℕ} (hp : 0 < cap) (hcap : 1 < cap) (input : Input) (i : ℕ)
    (s : Fin r → Fin cap) (a b : Expr r) (yes no : Code r) :
    (Code.branch (.arith .less a b) yes no).run hp input i s =
      if (a.eval hp input i s).val < (b.eval hp input i s).val then yes.run hp input i s else no.run hp input i s := by
  change (if ((if (a.eval hp input i s).val < (b.eval hp input i s).val then 1 else 0) % cap) = 0
      then no.run hp input i s else yes.run hp input i s) = _
  split <;> simp [Nat.mod_eq_of_lt hcap]

private theorem serialBit_correct {cap : ℕ} (hp : 0 < cap) (input : Input) (i : ℕ)
    (s : Fin 8 → Fin cap) (w header leftLen leftAt rightAt : ℕ)
    (hw : (s 7).val = w) (hh : (s 1).val = header) (hl : (s 6).val = leftLen)
    (ha : (s 4).val = leftAt) (hb : (s 0).val = rightAt)
    (hcap : 1 < cap) (iFit : i < cap) (wFit : w+1 < cap) (hFit : header+leftLen < cap)
    (lFit : leftAt+i < cap) (rFit : rightAt+i < cap) :
    ((serialBit.run hp input i s) 0).val = (serialBitSpec input w header leftLen leftAt rightAt i).toNat := by
  have subh : header - 1 < cap := by omega
  have subl : i - header < cap := by omega
  have subr : i - (header+leftLen) < cap := by omega
  have la : leftAt+(i-header) < cap := by omega
  have ra : rightAt+(i-(header+leftLen)) < cap := by omega
  have bit (addr : ℕ) : (input.read addr).toNat % cap = (input.read addr).toNat := by
    cases input.read addr <;> simp [Nat.mod_eq_of_lt hcap]
  have first : ((Expr.position : Expr 8).eval hp input i s).val <
      ((Expr.reg 7 : Expr 8).eval hp input i s).val ↔ i < w := by
    change i % cap < (s 7).val ↔ _
    rw [Nat.mod_eq_of_lt iFit, hw]
  simp only [serialBit, branch_less hp hcap, serialBitSpec, first]
  simp only [Code.run, Expr.eval, Arith.eval,
    serialLeftAddress, serialRightAddress, hh, hw, hl, ha, hb, Nat.mod_eq_of_lt hcap,
    Nat.mod_eq_of_lt iFit, Nat.mod_eq_of_lt wFit, Nat.mod_eq_of_lt subh, Nat.mod_eq_of_lt subl,
    Nat.mod_eq_of_lt subr, Nat.mod_eq_of_lt hFit, Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt ra,
    Nat.zero_mod, bit]
  split_ifs <;> simp

private theorem read_list (bs : List Bool) (i : ℕ) :
    (Input.ofList bs).read i = bs[i]?.getD false := by
  by_cases hi : i < bs.length
  · simp [Input.read, Input.ofList, hi]
  · simp [Input.read, Input.ofList, hi]

private theorem read_concat (a b : List Bool) (i : ℕ) :
    (Input.ofList (a ++ b)).read i =
      if i < a.length then (Input.ofList a).read i else (Input.ofList b).read (i - a.length) := by
  simp only [read_list, List.getElem?_append]
  split <;> rfl

private theorem read_field (n i : ℕ) (h : i ≤ n) :
    (Input.ofList (putNat n)).read i = decide (i < n) := by
  simpa only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] using
    read_unary_field [] [] n i h

private theorem leftPayload_read (p q : CircuitCode) (j : ℕ) (bound : j < (payload p).length) :
    (Input.ofList (p.bits ++ q.bits)).read (p.width + p.clocks.length + 2 + j) =
      (Input.ofList (payload p)).read j := by
  let h := putNat p.width ++ putNat p.clocks.length
  have len : h.length = p.width+p.clocks.length+2 := by simp [h, putNat]; omega
  have bound' : h.length+j < p.bits.length := by rw [len, payload_length_eq]; omega
  rw [← len, read_concat, ite_eq_left bound']
  have e : p.bits = h ++ payload p := bits_header_payload p
  rw [e, read_concat, ite_eq_right (by omega)]
  simp

private theorem rightPayload_read (p q : CircuitCode) (j : ℕ) :
    (Input.ofList (p.bits ++ q.bits)).read (p.bits.length + q.width + q.clocks.length + 2 + j) =
      (Input.ofList (payload q)).read j := by
  let h := putNat q.width ++ putNat q.clocks.length
  have len : h.length = q.width+q.clocks.length+2 := by simp [h, putNat]; omega
  have addr : p.bits.length + q.width + q.clocks.length + 2 + j =
      p.bits.length + (h.length + j) := by rw [len]; omega
  rw [addr, read_concat, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have e : q.bits = h ++ payload q := bits_header_payload q
  rw [e, read_concat, ite_eq_right (by omega)]
  simp

theorem serialBitSpec_read (p q : CircuitCode) (i : ℕ) :
    serialBitSpec (Input.ofList (p.bits ++ q.bits)) p.width
      (p.width + (p.clocks.length + q.clocks.length) + 2) (payload p).length
      (p.width + p.clocks.length + 2) (p.bits.length + q.width + q.clocks.length + 2) i =
    (Input.ofList (⟨p.width, p.clocks ++ q.clocks⟩ : CircuitCode).bits).read i := by
  let d := p.clocks.length+q.clocks.length
  let h := p.width+d+2
  let l := (payload p).length
  have headLen : (putNat p.width ++ putNat d).length = h := by simp [putNat, h]; omega
  have widthLen : (putNat p.width).length = p.width+1 := by simp [putNat]
  have target : (⟨p.width, p.clocks ++ q.clocks⟩ : CircuitCode).bits =
      (putNat p.width ++ putNat d) ++ (payload p ++ payload q) := by
    simp only [bits_header_payload, List.length_append, payload, List.flatMap_append, d]
  rw [target, read_concat, headLen]
  change serialBitSpec _ p.width h l _ _ i = _
  by_cases inHeader : i < h
  · rw [ite_eq_left inHeader, read_concat, widthLen]
    by_cases inWidth : i < p.width + 1
    · rw [ite_eq_left inWidth, read_field _ _ (by omega)]
      by_cases b : i < p.width <;> simp [serialBitSpec, b, inWidth]
    · rw [ite_eq_right inWidth, read_field _ _ (by omega)]
      have nw : ¬ i < p.width := by omega
      have n : i - (p.width+1) < d ↔ i < h-1 := by omega
      simp [serialBitSpec, nw, inWidth, inHeader, n]
  · rw [ite_eq_right inHeader, read_concat]
    have nHeader : ¬ i < h-1 := by omega
    have nw : ¬ i < p.width := by omega
    have nWidth : ¬ i < p.width+1 := by omega
    by_cases inLeft : i < h+l
    · have leftBound : i-h < (payload p).length := by omega
      rw [ite_eq_left leftBound]
      simpa [serialBitSpec, nw, nWidth, nHeader, inHeader, inLeft] using
        leftPayload_read p q (i-h) leftBound
    · have rightBound : ¬ i-h < (payload p).length := by omega
      have sub : i-h-(payload p).length = i-(h+l) := by omega
      rw [ite_eq_right rightBound, sub]
      simpa [serialBitSpec, nw, nWidth, nHeader, inHeader, inLeft] using
        rightPayload_read p q (i-(h+l))

private theorem merged_length (p q : CircuitCode) (width : p.width = q.width) :
    (⟨p.width, p.clocks ++ q.clocks⟩ : CircuitCode).bits.length =
      (p.bits ++ q.bits).length - (p.width + 2) := by
  have payloadLen : (payload ⟨p.width, p.clocks ++ q.clocks⟩).length =
      (payload p).length + (payload q).length := by simp [payload]
  have left := payload_length_eq p
  have right := payload_length_eq q
  rw [payload_length_eq, payloadLen]
  simp only [List.length_append]
  omega

private theorem capacity_large (n : ℕ) : 2*n+2 < (n+2)^3 := by
  have h : 4 ≤ (n+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2
  rw [Nat.pow_succ]
  calc
    2*n+2 < 4*(n+2) := by omega
    _ ≤ (n+2)^2*(n+2) := Nat.mul_le_mul_right _ h

theorem serialTransducer_length (p q : CircuitCode) (width : p.width = q.width) :
    (serialTransducer.output (Input.ofList (p.bits ++ q.bits))).length =
      (⟨p.width, p.clocks ++ q.clocks⟩ : CircuitCode).bits.length := by
  let t := Input.ofList (p.bits ++ q.bits)
  let cap := (t.length+2)^3
  have big : 2*t.length+2 < cap := capacity_large t.length
  have left := payload_length_eq p
  have total : t.length = p.bits.length + q.bits.length := List.length_append
  have cap4 : 4 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) 3
    omega
  have hp : 0 < cap := by omega
  let init : Fin 8 → Fin cap := fun _ => ⟨0, hp⟩
  let u := serialMetadata.run hp t 0 init
  have hu : (u 7).val = p.width :=
    (serialMetadata_correct p q 0 cap4 (by change t.length < cap; omega) init rfl).2.2.2.2
  have fitsN : t.length < cap := by omega
  have bound : p.width + 2 < cap := by omega
  have two : 2 < cap := by omega
  have diff : t.length - (p.width + 2) < cap := by omega
  simp only [Transducer.output, serialTransducer, Query.eval, CounterMachine.eval,
    CounterMachine.capacity, Code.run, Function.update_self]
  change ((Expr.arith .sub .length (.arith .add (.reg 7) (.const 2))).eval hp t 0 u).val = _
  simp only [Expr.eval, Arith.eval, Nat.mod_eq_of_lt fitsN, hu, Nat.mod_eq_of_lt two,
    Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt diff, merged_length p q width]
  rfl

theorem serialTransducer_read (p q : CircuitCode) (width : p.width = q.width) (i : ℕ) :
    (serialTransducer.output (Input.ofList (p.bits ++ q.bits))).read i =
      (Input.ofList (⟨p.width, p.clocks ++ q.clocks⟩ : CircuitCode).bits).read i := by
  let t := Input.ofList (p.bits ++ q.bits)
  let bs := (⟨p.width, p.clocks ++ q.clocks⟩ : CircuitCode).bits
  have len : (serialTransducer.output t).length = bs.length := serialTransducer_length p q width
  by_cases hi : i < bs.length
  · let cap := (t.length+2)^3
    have big : 2*t.length+2 < cap := capacity_large t.length
    have left := payload_length_eq p
    have right := payload_length_eq q
    have total : t.length = p.bits.length + q.bits.length := List.length_append
    have shorter : bs.length ≤ t.length := by
      rw [show bs.length = t.length - (p.width+2) from merged_length p q width]
      exact Nat.sub_le ..
    have cap4 : 4 < cap := by
      have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) 3
      omega
    have hp : 0 < cap := by omega
    let init : Fin 8 → Fin cap := fun _ => ⟨0, hp⟩
    let u := serialMetadata.run hp t i init
    obtain ⟨u0, u1, u4, u6, u7⟩ := serialMetadata_correct p q i cap4
      (by change t.length < cap; omega) init rfl
    have bit := serialBit_correct hp t i u p.width
      (p.width + (p.clocks.length + q.clocks.length) + 2) (payload p).length
      (p.width + p.clocks.length + 2) (p.bits.length + q.width + q.clocks.length + 2)
      u7 u1 u6 u4 u0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have raw : (serialTransducer.bitQuery.eval t i).testBit 0 =
        (serialBitSpec t p.width (p.width + (p.clocks.length + q.clocks.length) + 2)
          (payload p).length (p.width + p.clocks.length + 2)
          (p.bits.length + q.width + q.clocks.length + 2) i) := by
      change (((serialBit.run hp t i u) 0).val).testBit 0 = _
      rw [bit]
      cases serialBitSpec t p.width _ _ _ _ i <;> rfl
    change (serialTransducer.output t).read i = _
    rw [Input.read, dite_eq_left (by rwa [len])]
    exact raw.trans (serialBitSpec_read p q i)
  · change (serialTransducer.output t).read i = (Input.ofList bs).read i
    have hL : ¬ i < (serialTransducer.output t).length := by rwa [len]
    have hR : ¬ i < (Input.ofList bs).length := hi
    rw [Input.read, Input.read, dite_eq_right hL, dite_eq_right hR]

/-- The fixed bounded-counter transducer emits the canonical tape for
serial composition on equal-width normalized descriptions. -/
theorem serialTransducer_compute (p q : CircuitCode) (width : p.width = q.width) :
    serialTransducer.compute (p.bits ++ q.bits) =
      (⟨p.width, p.clocks ++ q.clocks⟩ : CircuitCode).bits := by
  have tape : serialTransducer.output (Input.ofList (p.bits ++ q.bits)) =
      Input.ofList (⟨p.width, p.clocks ++ q.clocks⟩ : CircuitCode).bits :=
    Input.eq_of_read (serialTransducer_length p q width) (serialTransducer_read p q width)
  exact (congrArg Input.toList tape).trans (Input.toList_ofList _)

/-- For actual native programs the transducer output is their
canonical serial encoding and decodes to the append program. -/
theorem serialTransducer_encode {w : ℕ} (p q : Circuit.Program (Fin w)) :
    let bs := serialTransducer.compute ((encode p).bits ++ (encode q).bits)
    bs = (encode (p ++ q)).bits ∧ read bs = some ⟨w, p ++ q⟩ := by
  have e := serialTransducer_compute (encode p) (encode q) rfl
  have h : (⟨(encode p).width, (encode p).clocks ++ (encode q).clocks⟩ : CircuitCode) =
      encode (p ++ q) := by simp [encode]
  exact ⟨e.trans (congrArg CircuitCode.bits h),
    (congrArg read (e.trans (congrArg CircuitCode.bits h))).trans (read_encode_bits _)⟩

end DepthReduction.Uniform.SerializedScan
