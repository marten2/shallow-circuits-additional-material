module

public import DepthReduction.Uniform.ShorManySumRadixCountSite
public import DepthReduction.Uniform.ShorCountDecodeSource
public import DepthReduction.Uniform.ShorFrameSerial

/-! # Source-emitted truncated decoder for a radix count site -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixCountDecode

open Circuit CircuitCode ShorUniform ShorManySum ShorManySumRadixScatter
open ShorManySumRadixPrepare (LocalInput LocalOutput digitCountBit)
open ShorCountDecode (rowDigits digitOrigin loadLayer loadEmbed loadEmbed_val)
open ShorWideCorrectionTape (blankLength rowCountPower rowCountPower_eval emitUnary emitUnary_output)
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output)
open ShorFrameSerial (emitScatter emitScatter_output)
open ShorParityEmit (serialGen serialGen_output)
open TerminalSeedSerialize TerminalSource
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

noncomputable section

/-- The count has `u+1` possible values. The physical result only retains
its low `2b` bits, even when the all-ones count is larger. -/
abbrev arity (r : ℕ) := r*(digitBits r*2^digitBits r)
abbrev flags (r : ℕ) := arity r+1
abbrev resultWidth (r : ℕ) := 2*digitBits r
abbrev width (r : ℕ) := flags r+flags r*resultWidth r+resultWidth r

private abbrev N := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def atZero (q : Query) : Query := .reindex q (N 0)

private def rowCount (subtotal : Bool) : Query := atZero (if subtotal then subtotalRowsQuery else sourceCRTCount)

private theorem rowCount_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (rowCount subtotal).eval src.tape i = rows subtotal src := by
  cases subtotal <;> simp [rowCount,atZero,N,Query.eval,subtotalRowsQuery_eval,sourceCRTCount_eval,rows]

private def radix (subtotal : Bool) : Query :=
  let r := rowCount subtotal
  div (.pullback (atZero rowCountPower) r (blankLength r).bitQuery) (N 2)

private theorem radix_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (radix subtotal).eval src.tape i = 2^digitBits (rows subtotal src) := by
  let t := (blankLength (rowCount subtotal)).output src.tape
  change rowCountPower.eval t ((N 0).eval t i)/(N 2).eval src.tape i = _
  rw [smallQuery_eval,rowCountPower_eval,smallQuery_eval]
  change 2^(digitBits ((rowCount subtotal).eval src.tape 0)+1)/2 = _
  rw [rowCount_eval,pow_succ]
  exact Nat.mul_div_cancel _ (by decide)

/-- The size of one count operand is derived from the source dimensions. -/
@[no_expose] def sourceArity (subtotal : Bool) : Query :=
  mul (rowCount subtotal) (mul (digitBitsQuery subtotal) (radix subtotal))

theorem sourceArity_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (sourceArity subtotal).eval src.tape i = arity (rows subtotal src) := by
  simp only [sourceArity,mul,Query.eval,Arith.eval,rowCount_eval,digitBitsQuery_eval,radix_eval]

private def flagCount (s : Bool) := add (sourceArity s) (N 1)
private def outWidth (s : Bool) := mul (N 2) (digitBitsQuery s)
private def cells (s : Bool) := mul (flagCount s) (outWidth s)

private theorem flagCount_eval (s : Bool) (src : Source) (i : ℕ) :
    (flagCount s).eval src.tape i = flags (rows s src) := by
  simp only [flagCount,add,Query.eval,Arith.eval,sourceArity_eval,N,smallQuery_eval]

private theorem outWidth_eval (s : Bool) (src : Source) (i : ℕ) :
    (outWidth s).eval src.tape i = resultWidth (rows s src) := by
  simp only [outWidth,mul,Query.eval,Arith.eval,N,smallQuery_eval,digitBitsQuery_eval]

private theorem cells_eval (s : Bool) (src : Source) (i : ℕ) :
    (cells s).eval src.tape i = flags (rows s src)*resultWidth (rows s src) := by
  simp only [cells,mul,Query.eval,Arith.eval,flagCount_eval,outWidth_eval]

private def slot (s : Bool) := positionQuery (cells s).outputDegree
private def row (s : Bool) := div (slot s) (outWidth s)
private def col (s : Bool) := mod (slot s) (outWidth s)
private def expandedLength (s : Bool) := mul (radix s) (radix s)
private def place (s : Bool) : Query :=
  let len := expandedLength s
  .reindex (.pullback ShorCountPrepRadix.twoPowAt len (blankLength len).bitQuery) (col s)
private def bit (s : Bool) := mod (div (row s) (place s)) (N 2)
private def incidence (s : Bool) := mul (bit s) (add (row s) (N 1))

private theorem incidence_eval (s : Bool) (src : Source)
    (j : Fin (flags (rows s src)*resultWidth (rows s src))) :
    (incidence s).eval src.tape j.val = (digitOrigin j).elim 0 (fun q => q.val+1) := by
  let r := rows s src
  let b := digitBits r
  have room := (cells s).eval_lt src.tape j.val
  rw [cells_eval] at room
  have fit : j.val < (src.tape.length+2)^(cells s).outputDegree := j.isLt.trans room
  have flat : (slot s).eval src.tape j.val = j.val := positionQuery_eval _ _ _ fit
  have rr : (row s).eval src.tape j.val = (rowDigits j).1.val := by
    change (slot s).eval src.tape j.val / (outWidth s).eval src.tape j.val = _
    rw [flat,outWidth_eval]
    rfl
  have cc : (col s).eval src.tape j.val = (rowDigits j).2.val := by
    change (slot s).eval src.tape j.val % (outWidth s).eval src.tape j.val = _
    rw [flat,outWidth_eval]
    rfl
  let t := (blankLength (expandedLength s)).output src.tape
  have tape : t.length = (2^b)*(2^b) := by
    change (expandedLength s).eval src.tape 0 = _
    simp only [expandedLength,mul,Query.eval,Arith.eval,radix_eval,r,b]
  have powFit : 2^(rowDigits j).2.val ≤ t.length+2 := by
    have bound := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (rowDigits j).2.isLt.le
    change 2^(rowDigits j).2.val ≤ 2^(2*b) at bound
    rw [show 2*b=b+b by omega,pow_add] at bound
    rw [tape]
    omega
  have p : (place s).eval src.tape j.val = 2^(rowDigits j).2.val := by
    change ShorCountPrepRadix.twoPowAt.eval t ((col s).eval src.tape j.val) = _
    rw [cc,ShorCountPrepRadix.twoPowAt_eval _ _ powFit]
  have parity : (bit s).eval src.tape j.val = ((rowDigits j).1.val.testBit (rowDigits j).2.val).toNat := by
    change (row s).eval src.tape j.val / (place s).eval src.tape j.val % (N 2).eval src.tape j.val = _
    rw [rr,p,smallQuery_eval,Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one ((rowDigits j).1.val/2^(rowDigits j).2.val) with h|h <;> simp [h]
  change (bit s).eval src.tape j.val * ((row s).eval src.tape j.val + (N 1).eval src.tape j.val) = _
  rw [parity,rr,smallQuery_eval]
  unfold digitOrigin
  dsimp only
  cases h : (rowDigits j).1.val.testBit (rowDigits j).2.val <;> simp

private def load (subtotal : Bool) : Transducer :=
  parallelFrame (emitScatter (flagCount subtotal) (cells subtotal) (incidence subtotal))
    (idleFrame (outWidth subtotal))

private theorem parallelRows_nil (raw : List (List GateCode)) : parallelRows raw [] = raw := by
  cases raw <;> rfl

private theorem load_output (s : Bool) (src : Source) :
    (load s).output src.tape = Input.ofList
      (encode [loadLayer (flags (rows s src)) (resultWidth (rows s src))]).bits := by
  let r := flags (rows s src)
  let c := resultWidth (rows s src)
  let p := [(generatedLayer (digitOrigin (r := r) (c := c))).rename finSumFinEquiv.toEmbedding]
  let idles : CircuitCode := ⟨c,[]⟩
  have loadBits : (emitScatter (flagCount s) (cells s) (incidence s)).output src.tape = Input.ofList (encode p).bits :=
    emitScatter_output _ _ _ _ _ (flagCount_eval s src 0) (cells_eval s src 0) (incidence_eval s src)
  have idleBits : (idleFrame (outWidth s)).output src.tape = Input.ofList idles.bits := by
    rw [idleFrame_output,outWidth_eval]
  have embed : (finSumFinEquiv : Fin r ⊕ Fin (r*c) ≃ Fin (r+r*c)).toEmbedding.trans
      (Fin.castAddEmb c) = loadEmbed r c := by
    apply Function.Embedding.ext
    intro j
    exact Fin.ext (loadEmbed_val r c j).symm
  have same : [loadLayer r c] = p.map (Layer.rename (Fin.castAddEmb c)) := by
    simp only [p,List.map_cons,List.map_nil,Manuscript.Pair.layer_rename_rename,embed]
    rfl
  have addr (g : Gate (Fin (r+r*c))) : GateCode.encode (g.rename (Fin.castAddEmb c)) = GateCode.encode g := by
    rw [TerminalMiddleBank.encode_rename_offset 0 (Fin.castAddEmb c) (by intro j; simp)]
    cases GateCode.encode g <;> simp [GateCode.mapWires]
  rw [load,parallelFrame_output _ _ _ _ _ loadBits idleBits,same]
  simp only [parallelCode,idles,List.map_nil,parallelRows_nil,encode,List.map_map,Function.comp_def,Layer.rename,addr]
  rfl

private def gatherShape (s : Bool) : Transducer :=
  (emitUnary (flagCount s)).append ((emitUnary (flagCount s)).append (emitUnary (outWidth s)))
private def gather (s : Bool) : Transducer := ShorParityEmit.emit.comp (gatherShape s)

private theorem gather_output (s : Bool) (src : Source) :
    (gather s).output src.tape = Input.ofList
      (ShorParityEmit.schedule (flags (rows s src)) (flags (rows s src)) (resultWidth (rows s src))).bits := by
  rw [gather,Transducer.comp_output,show (gatherShape s).output src.tape =
      ShorParityEmit.dimensions (flags (rows s src)) (flags (rows s src)) (resultWidth (rows s src)) by
    simp [gatherShape,Transducer.append_output,emitUnary_output,flagCount_eval,outWidth_eval,Input.append_ofList,
      ShorParityEmit.dimensions,List.append_assoc],ShorParityEmit.emit_output]

/-- The five-clock decoder on the original supplied-square tape. -/
@[no_expose] def emit (s : Bool) : Transducer := serialGen (serialGen (load s) (gather s)) (load s)

def code (r : ℕ) : CircuitCode :=
  let l := encode [loadLayer (flags r) (resultWidth r)]
  let g := ShorParityEmit.schedule (flags r) (flags r) (resultWidth r)
  ⟨width r,l.clocks++g.clocks++l.clocks⟩

theorem emit_output (s : Bool) (src : Source) : (emit s).output src.tape = Input.ofList (code (rows s src)).bits := by
  let r := rows s src
  let l := encode [loadLayer (flags r) (resultWidth r)]
  let g := ShorParityEmit.schedule (flags r) (flags r) (resultWidth r)
  have first := serialGen_output _ _ _ l g rfl (load_output s src) (gather_output s src)
  exact serialGen_output _ _ _ (⟨width r,l.clocks++g.clocks⟩ : CircuitCode) l rfl first (load_output s src)

theorem code_decode (r : ℕ) : (code r).decode = some (ShorCountDecode.program (flags r) (resultWidth r)) := by
  let l := encode [loadLayer (flags r) (resultWidth r)]
  let g := ShorParityEmit.schedule (flags r) (flags r) (resultWidth r)
  have first : l.clocks.mapM (decodeClock (width r)) = some [loadLayer (flags r) (resultWidth r)] :=
    decode_encode _
  have middle : g.clocks.mapM (decodeClock (width r)) = some (ShorParityEmit.nativeProgram (flags r) (flags r) (resultWidth r)) :=
    ShorParityEmit.schedule_decode _ _ _
  change (l.clocks++g.clocks++l.clocks).mapM (decodeClock (width r)) = _
  rw [List.mapM_append,List.mapM_append,first,middle]
  rfl

theorem emit_read (s : Bool) (src : Source) : read ((emit s).output src.tape).toList =
    some ⟨width (rows s src),ShorCountDecode.program (flags (rows s src)) (resultWidth (rows s src))⟩ := by
  rw [emit_output,Input.toList_ofList,read_bits,code_decode]
  rfl

theorem emit_workspace (s : Bool) : ∃ C, ∀ n, (emit s).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit s).workspaceBits_le⟩

/-- The count reads the same row, bit, copy ordering as the physical radix site. -/
def occurrenceChart (r : ℕ) : LocalInput r ≃ Fin (arity r) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The first half is the low digit and the second half is the carry. -/
def outputChart (r : ℕ) : LocalOutput r ≃ Fin (resultWidth r) :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv

theorem outputChart_val {r : ℕ} (j : LocalOutput r) :
    (outputChart r j).val = j.2.val+j.1.toNat*digitBits r := by
  rcases j with ⟨side,j⟩
  cases side <;> simp [outputChart,finTwoEquiv]

/-- The flag index is the Hamming count on the actual numbered operand. -/
def count (r : ℕ) (x : LocalInput r → Bool) : Fin (flags r) :=
  ⟨Exact.WeightProbe.weight (x ∘ (occurrenceChart r).symm),
    Nat.lt_succ_of_le (Exact.WeightProbe.weight_le _)⟩

theorem count_val (r : ℕ) (x : LocalInput r → Bool) :
    (count r x).val = ∑ row : Fin r, ∑ j : Fin (digitBits r), ∑ q : Fin (2^digitBits r), (x (row,j,q)).toNat := by
  simp only [count,Exact.WeightProbe.weight,Function.comp_apply]
  rw [(occurrenceChart r).symm.sum_comp (fun j => (x j).toNat)]
  simp only [Fintype.sum_prod_type]

theorem count_result_bit (r : ℕ) (x : LocalInput r → Bool) (j : LocalOutput r) :
    (count r x).val.testBit (outputChart r j).val = digitCountBit r x j := by
  rw [outputChart_val]
  let a := (count r x).val
  have word := count_val r x
  change a = _ at word
  rw [digitCountBit,← word]
  rcases j with ⟨side,j⟩
  cases side
  · simp [Nat.testBit_mod_two_pow,j.isLt,a]
  · simp [Nat.testBit_div_two_pow,a]

/-- The emitted decoder works on flags coherently correlated with the
entire site input. It preserves those flags and restores the copy bank. -/
theorem emit_count_action (s : Bool) (src : Source)
    (ψ : Ket (LocalInput (rows s src) ⊕ Fin (resultWidth (rows s src)))) :
    let r := rows s src
    let p := ShorCountDecode.program (flags r) (resultWidth r)
    read ((emit s).output src.tape).toList = some ⟨width r,p⟩ ∧ depth p = 5 ∧
      run (parallel ([] : Program (LocalInput r)) p) (ShorCountDecode.encoded (count r) ψ) =
        ShorCountDecode.encoded (count r) (ψ ∘ ShorCountDecode.countMove (count r)) := by
  exact ⟨emit_read s src,ShorCountDecode.program_depth _ _,ShorCountDecode.decode_batched _ ψ⟩

/-- The uniform three-clock seed bank for the actual count-site arity.
The virtual tape has the derived length and a fixed zero payload. -/
@[no_expose] def emitSeed (s : Bool) : Transducer :=
  ShorCountingSeed.emitCountingSeed.comp (blankLength (sourceArity s))

theorem emitSeed_prepares (s : Bool) (src : Source) :
    let u := arity (rows s src)
    let k := Nat.clog 2 (u+1)
    let p := ShorCountingSeed.program u k
    read ((emitSeed s).output src.tape).toList = some ⟨ShorCountingSeed.width u k,p⟩ ∧
      depth p = 3 ∧ ShorCountingSeed.width u k ≤ (u+1)^4 ∧
      relabel (ShorCountingSeed.chart u k).symm (run p (NativeBank.basis (fun _ => false))) =
        fun x => ∏ site : ShorCountingSeed.Terms u k, ShorCountingSeed.paddedSeed u k site.2 (fun d => x (site,d)) := by
  let t := (blankLength (sourceArity s)).output src.tape
  have ar : t.length = arity (rows s src) := sourceArity_eval s src 0
  have h := ShorCountingSeed.emitCountingSeed_prepares t
  dsimp only at h
  rw [ar] at h
  simpa only [emitSeed,Transducer.comp_output,t] using h

theorem emitSeed_workspace (s : Bool) : ∃ C, ∀ n, (emitSeed s).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitSeed s).workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorManySumRadixCountDecode
