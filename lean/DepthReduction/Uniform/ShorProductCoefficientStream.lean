module

public import DepthReduction.Uniform.ShorProductScaledDigit
public import DepthReduction.Uniform.CounterExecution
public import DepthReduction.Uniform.ShorCRTBankRank
public import DepthReduction.Uniform.ShorCRTParameters
public import DepthReduction.Uniform.ShorProductCoefficientSlice
public import DepthReduction.Uniform.ShorProductExtensionPacking

/-! # Short CRT coefficient records from indexed numerical queries

Build each four-field record on demand: its prime, observed residue, zero
remainder, and short cofactor residue. The record is virtual and its bits
are computed from numerical queries on the original tape.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductCoefficientStream

open CircuitCode ShorProductDivisionResidue ShorProductScaledDigit

private def constQuery (a : ℕ) : Query :=
  .counter ⟨0, a, .set 0 (.const a)⟩

private theorem constQuery_eval (a : ℕ) (t : Input) (i : ℕ) :
    (constQuery a).eval t i = a := by
  change a % (t.length+2)^(a+1) = a
  have h : a < 2^(a+1) := by
    induction a with
    | zero => decide
    | succ a ih => rw [Nat.pow_succ]; omega
  exact Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_left (by omega) _))

private def positionQuery (degree : ℕ) : Query := .counter ⟨0, degree, .set 0 .position⟩

private def strideExpr : ℕ → Expr 1
  | 0 => .const 1
  | k+1 => .arith .mul (strideExpr k) (.arith .add .length (.const 2))

private def strideQuery (degree : ℕ) : Query :=
  .counter ⟨0, degree+1, .set 0 (strideExpr degree)⟩

private theorem strideExpr_eval (k : ℕ) (t : Input) (i cap : ℕ) (hc : 2 < cap)
    (len : t.length+2 < cap) (fit : (t.length+2)^k < cap) (s : Fin 1 → Fin cap) :
    ((strideExpr k).eval (by omega) t i s).val = (t.length+2)^k := by
  induction k with
  | zero => change 1 % cap = 1; exact Nat.mod_eq_of_lt (by omega)
  | succ k ih =>
    have prev : (t.length+2)^k < cap :=
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)).trans_lt fit
    change (((strideExpr k).eval (by omega) t i s).val *
      ((t.length % cap + 2 % cap) % cap)) % cap = _
    rw [ih prev, Nat.mod_eq_of_lt (show t.length < cap by omega),
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt len, ← Nat.pow_succ,
      Nat.mod_eq_of_lt fit]

private theorem strideQuery_eval (degree : ℕ) (t : Input) (i : ℕ) :
    (strideQuery degree).eval t i = (t.length+2)^degree := by
  let cap := (t.length+2) ^ (degree+1+1)
  have len : t.length+2 < cap := by
    simpa only [Nat.pow_one] using
      (Nat.pow_lt_pow_right (show 1 < t.length+2 by omega) (show 1 < degree+1+1 by omega))
  have fit : (t.length+2)^degree < cap :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  change ((strideExpr degree).eval (by omega) t i (fun _ => ⟨0, by omega⟩ : Fin 1 → Fin cap)).val = _
  exact strideExpr_eval _ _ _ _ (by omega) len fit _

private def recordLength : List Query → Query
  | [] => constQuery 0
  | q :: qs => .arithAt .add (.arithAt .add q (constQuery 1)) (recordLength qs)

private theorem recordLength_eval (qs : List Query) (t : Input) (i : ℕ) :
    (recordLength qs).eval t i = (qs.flatMap fun q => putNat (q.eval t i)).length := by
  induction qs with
  | nil => simp [recordLength, constQuery_eval]
  | cons q qs ih =>
    simp [recordLength, Query.eval, Arith.eval, constQuery_eval, ih, putNat]
    omega

private def unaryBit (request offset : Query) (start : Query) : List Query → Query
  | [] => constQuery 0
  | q :: qs =>
      let atOrAfter : Query := .arithAt .sub (constQuery 1) (.arithAt .less offset start)
      let within : Query := .arithAt .less (.arithAt .sub offset start) (.reindex q request)
      let next : Query := .arithAt .add start (.arithAt .add (.reindex q request) (constQuery 1))
      .arithAt .add (.arithAt .mul atOrAfter within) (unaryBit request offset next qs)

private theorem read_putNat (a j : ℕ) :
    (Input.ofList (putNat a)).read j = decide (j < a) := by
  by_cases h : j ≤ a
  · simpa using SerializedScan.read_unary_field [] [] a j h
  · have out : ¬ j < (putNat a).length := by simp [putNat]; omega
    simp [Input.read, Input.ofList, out, show ¬ j < a by omega]

private theorem unaryBit_eval (qs : List Query) (request offset start : Query)
    (t : Input) (i : ℕ) :
    (unaryBit request offset start qs).eval t i =
      if offset.eval t i < start.eval t i then 0 else
        ((Input.ofList (qs.flatMap fun q => putNat (q.eval t (request.eval t i)))).read
          (offset.eval t i-start.eval t i)).toNat := by
  induction qs generalizing start with
  | nil => simp [unaryBit, constQuery_eval, Input.read, Input.ofList]
  | cons q qs ih =>
    let p := start.eval t i
    let j := offset.eval t i
    let r := request.eval t i
    let a := q.eval t r
    simp only [unaryBit, Query.eval, Arith.eval, ih, constQuery_eval]
    change (1 - (if j < p then 1 else 0)) * (if j-p < a then 1 else 0) +
      (if j < p+(a+1) then 0 else
        ((Input.ofList (qs.flatMap fun q => putNat (q.eval t r))).read (j-(p+(a+1)))).toNat) =
      if j < p then 0 else
        ((Input.ofList (putNat a ++ qs.flatMap fun q => putNat (q.eval t r))).read (j-p)).toNat
    by_cases h : j < p
    · simp [h, show j < p+(a+1) by omega]
    have splitAt : (Input.ofList (putNat a)).length = a+1 := by simp [Input.ofList, putNat]
    rw [← Input.append_ofList, Input.read_append, splitAt]
    by_cases hj : j < p+(a+1)
    · simp [h, hj, show j-p < a+1 by omega, read_putNat]
      by_cases inside : j-p < a <;> simp [inside]
    · simp [h, hj, show ¬ j-p < a+1 by omega, show ¬ j-p < a by omega,
        show j-p-(a+1) = j-(p+(a+1)) by omega]

/-- Feed a fixed query scalar fields that all use the same bounded
request on the original tape. -/
@[no_expose] def readRecordAt (degree : ℕ) (outer : Query) (fields : List Query) : Query :=
  let len := recordLength fields
  let stride := strideQuery len.outputDegree
  let packed := positionQuery (degree + len.outputDegree)
  let request := Query.arithAt .div packed stride
  let offset := Query.arithAt .mod packed stride
  .pullbackAt degree outer len (unaryBit request offset (constQuery 0) fields)

theorem readRecordAt_eval (degree : ℕ) (outer : Query) (fields : List Query)
    (t : Input) (i : ℕ) (fit : i < (t.length + 2) ^ degree) :
    (readRecordAt degree outer fields).eval t i =
      outer.eval (Input.ofList (fields.flatMap fun q => putNat (q.eval t i))) 0 := by
  let len := recordLength fields
  let a := Input.ofList (fields.flatMap fun q => putNat (q.eval t i))
  let address := Query.requestAddress degree len.outputDegree t.length i
  let position := positionQuery (degree + len.outputDegree)
  let stride := strideQuery len.outputDegree
  let request := Query.arithAt .div position stride
  let offset := Query.arithAt .mod position stride
  let bits := unaryBit request offset (constQuery 0) fields
  rw [readRecordAt, Query.eval, Nat.mod_eq_of_lt fit]
  change outer.eval ⟨len.eval t i, fun j => (bits.eval t (address j.val)).testBit 0⟩ 0 =
    outer.eval a 0
  congr 1
  have same : len.eval t i = a.length := recordLength_eval fields t i
  apply Input.eq_of_read same
  intro j
  by_cases hj : j < len.eval t i
  · have bound : j < (t.length+2)^len.outputDegree := hj.trans (len.eval_lt t i)
    have addr := Query.requestAddress_lt (degree := degree) (request := i) bound
    have val : position.eval t (address j) = address j := by
      change address j % (t.length+2)^(degree + len.outputDegree + 1) = _
      exact Nat.mod_eq_of_lt (addr.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
    obtain ⟨left, right⟩ := Query.requestAddress_decode (degree := degree) (request := i) bound
    have req : request.eval t (address j) = i := by
      change position.eval t _ / stride.eval t _ = _
      rw [val, strideQuery_eval, left, Nat.mod_eq_of_lt fit]
    have off : offset.eval t (address j) = j := by
      change position.eval t _ % stride.eval t _ = _
      rw [val, strideQuery_eval, right]
    rw [Input.read, dite_eq_left hj]
    change ((unaryBit request offset (constQuery 0) fields).eval t (address j)).testBit 0 = _
    rw [unaryBit_eval, req, off, constQuery_eval]
    change ((if j < 0 then 0 else (a.read (j-0)).toNat) : ℕ).testBit 0 = _
    cases a.read j <;> simp
  · rw [Input.read, dite_eq_right hj, Input.read, dite_eq_right (by rwa [← same])]

/-- Evaluate the exact local CRT inverse using the three short fields. -/
@[no_expose] def coefficientAt (degree : ℕ) (prime observation cofactor : Query) : Query :=
  readRecordAt degree quotientResidueQuery [prime, observation, constQuery 0, cofactor]

theorem coefficientAt_eval (degree : ℕ) (prime observation cofactor : Query)
    (t : Input) (i p X Q : ℕ) (fit : i < (t.length+2)^degree)
    (positive : 0 < p) (coprime : Q.Coprime p)
    (modulus : prime.eval t i = p) (observed : observation.eval t i = X % p)
    (cofactorResidue : cofactor.eval t i = Q % p) :
    (coefficientAt degree prime observation cofactor).eval t i =
      DepthReduction.Exact.CatalyticQFT.maskCRTTable p Q (X%p) coprime := by
  rw [coefficientAt, readRecordAt_eval _ _ _ _ _ fit]
  simpa [residueTape, modulus, observed, cofactorResidue, constQuery_eval] using
    coefficientFromShortResidues_eval p X Q positive coprime

theorem coefficientAt_workspace (degree : ℕ) (prime observation cofactor : Query) :
    ∃ C, ∀ n, (coefficientAt degree prime observation cofactor).workspaceBits n ≤
      C * Nat.clog 2 (n+2) :=
  ⟨_, (coefficientAt degree prime observation cofactor).workspaceBits_le⟩

/-- The quotient route uses the same formatter with a nonzero
remainder field obtained by extending the denominator's basis. -/
theorem quotientAt_eval (degree : ℕ) (prime numerator remainder divisor : Query)
    (t : Input) (i p X P : ℕ) (fit : i < (t.length+2)^degree)
    (positive : 0 < p) (coprime : P.Coprime p)
    (modulus : prime.eval t i = p) (num : numerator.eval t i = X % p)
    (rem : remainder.eval t i = (X % P) % p) (den : divisor.eval t i = P % p) :
    (readRecordAt degree quotientResidueQuery [prime, numerator, remainder, divisor]).eval t i =
      (X/P)%p := by
  rw [readRecordAt_eval _ _ _ _ _ fit]
  simpa [residueTape, modulus, num, rem, den] using
    quotientResidueQuery_quotient p X P positive coprime

/-- Compose the generated block-product query with the short indexed
coordinates. Its original tape holds no generated prime matrix. -/
theorem blockResidueAt_eval
    (degree : ℕ) (lowerQ countQ widthQ blockQ deletedQ modulusQ : Query)
    (t : Input) (i lower blocks width : ℕ) (block : Fin blocks) (deleted p : ℕ)
    (fit : i < (t.length+2)^degree) (valid : deleted ≤ width) (positive : 0 < p)
    (pFit : p ≤ ShorProductPrimePool.primePoolBound lower (blocks*width))
    (hLower : lowerQ.eval t i = lower) (hCount : countQ.eval t i = blocks*width)
    (hWidth : widthQ.eval t i = width) (hBlock : blockQ.eval t i = block.val)
    (hDeleted : deletedQ.eval t i = deleted) (hModulus : modulusQ.eval t i = p) :
    (readRecordAt degree ShorProductCoefficientSlice.recordedBlockResidue
      [lowerQ, countQ, widthQ, blockQ, deletedQ, modulusQ]).eval t i =
      (∏ j : Fin width, if j.val = deleted then 1
        else ShorProductPrimePool.auxiliaryBlock lower blocks width block j)%p := by
  rw [readRecordAt_eval _ _ _ _ _ fit]
  simpa [ShorProductCoefficientSlice.blockRecordTape, hLower, hCount, hWidth, hBlock,
    hDeleted, hModulus] using ShorProductCoefficientSlice.recordedBlockResidue_eval
      lower blocks width block deleted p valid positive pFit

open ShorCRTBankRank

def selected (mask : Input) (n : ℕ) : List ℕ :=
  (List.range n).filter mask.read

private theorem selected_length (mask : Input) (n : ℕ) :
    (selected mask n).length = hits mask n := by
  unfold selected
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  rw [List.toFinset_filter, List.toFinset_range]
  rfl

private theorem selected_rank (mask : Input) (i : Fin (selected mask mask.length).length) :
    let p := (selected mask mask.length)[i.val]
    p < mask.length ∧ mask.read p = true ∧ hits mask p = i.val := by
  let p := (selected mask mask.length)[i.val]
  have member : p ∈ selected mask mask.length := List.getElem_mem i.isLt
  have facts : p < mask.length ∧ mask.read p = true := by simpa [selected] using member
  refine ⟨facts.1, facts.2, ?_⟩
  have ordered : selected mask mask.length =
      selected mask p ++ p :: ((List.range (mask.length-(p+1))).map ((p+1)+·)).filter mask.read := by
    change (List.range mask.length).filter mask.read = _
    conv_lhs => rw [show mask.length = (p+1)+(mask.length-(p+1)) by omega, List.range_add]
    simp only [List.range_succ (n := p), List.filter_append, List.filter_cons, facts.2,
      ite_true, List.append_assoc, List.singleton_append, selected]
  have rankFit : (selected mask p).length < (selected mask mask.length).length := by
    rw [ordered]
    simp
  have atRank : (selected mask mask.length)[(selected mask p).length]'rankFit = p := by
    have optional := congrArg (fun xs : List ℕ => xs[(selected mask p).length]?) ordered
    simpa [List.getElem?_eq_getElem rankFit, List.getElem?_append_right (Nat.le_refl _)] using optional
  have distinct : (selected mask mask.length).Nodup := List.Nodup.filter _ List.nodup_range
  rw [← selected_length]
  exact distinct.eq_of_getElem_eq rankFit i.isLt (atRank.trans rfl)

private def maskTape (length mask : Query) (t : Input) : Input :=
  ⟨length.eval t 0, fun j => (mask.eval t j.val).testBit 0⟩

private def compact (length mask value : Query) : Transducer :=
  ⟨.pullback countOuter length mask, .reindex value (.pullback selectOuter length mask)⟩

private theorem compact_output (length mask value : Query) (t : Input) :
    let bits := maskTape length mask t
    (compact length mask value).output t =
      Input.ofList ((selected bits bits.length).map (fun p => (value.eval t p).testBit 0)) := by
  let bits := maskTape length mask t
  let indices := selected bits bits.length
  let out := (compact length mask value).output t
  let expected := Input.ofList (indices.map (fun p => (value.eval t p).testBit 0))
  have lengths : out.length = indices.length := by
    change countOuter.eval bits 0 = _
    rw [countOuter_eval, selected_length]
  apply Input.eq_of_read (by simpa only [expected, Input.ofList, List.length_map] using lengths)
  intro i
  by_cases h : i < indices.length
  · have inside : i < out.length := by rwa [lengths]
    have expectedInside : i < expected.length := by simpa [expected, Input.ofList] using h
    obtain ⟨hp, hit, rank⟩ := selected_rank bits ⟨i, h⟩
    have index : selectOuter.eval bits i = indices[i] := by
      change hits bits indices[i] = i at rank
      have chosen := selectOuter_eval bits indices[i] hp hit
      rw [rank] at chosen
      exact chosen
    rw [Input.read, dite_eq_left inside, Input.read, dite_eq_left expectedInside]
    change (value.eval t (selectOuter.eval bits i)).testBit 0 = (indices.map _)[i]
    rw [index]
    exact (List.getElem_map (f := fun p => (value.eval t p).testBit 0) (l := indices)
      (i := i)).symm
  · rw [Input.read, dite_eq_right (by rwa [lengths]), Input.read,
      dite_eq_right (by simpa [expected, Input.ofList] using h)]

/-- A constant-stride cover of a polynomial number of short unary
records. The keep tape selects each value's true bits and terminator. -/
@[no_expose] def unaryBankWithStride (count field width : Query) : Transducer :=
  let stride : Query := .reindex width (constQuery 0)
  let length := Query.arithAt .mul count stride
  let pos := positionQuery length.outputDegree
  let row := Query.arithAt .div pos stride
  let offset := Query.arithAt .mod pos stride
  let width := Query.reindex field row
  compact length (.arithAt .less offset (.arithAt .add width (constQuery 1)))
    (.arithAt .less offset width)

@[no_expose] def unaryBank (count field : Query) : Transducer :=
  unaryBankWithStride count field (strideQuery field.outputDegree)

private theorem filter_range_le (k n : ℕ) (h : k ≤ n) :
    (List.range n).filter (fun j => decide (j < k)) = List.range k := by
  rw [show n = k + (n-k) by omega, List.range_add, List.filter_append]
  have first : (List.range k).filter (fun j => decide (j < k)) = List.range k := by
    apply List.filter_eq_self.mpr
    intro j hj
    exact decide_eq_true (List.mem_range.mp hj)
  have second : ((List.range (n-k)).map (k+·)).filter (fun j => decide (j < k)) = [] := by
    rw [List.filter_map]
    suffices (List.range (n-k)).filter ((fun j => decide (j < k)) ∘ (k+·)) = [] by simp [this]
    apply List.filter_eq_nil_iff.mpr
    intro j _
    simp
  rw [first, second, List.append_nil]

private theorem unaryBank_range (count stride : ℕ) (hstride : 0 < stride)
    (a : ℕ → ℕ) (small : ∀ i < count, a i < stride) :
    (((List.range (count*stride)).filter (fun p => decide (p % stride < a (p / stride)+1))).map
      (fun p => decide (p % stride < a (p / stride)))) =
      (List.range count).flatMap (fun i => putNat (a i)) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.filter_append, List.map_append,
      List.range_succ, List.flatMap_append, ih (fun i hi => small i (by omega))]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map, List.map_map]
    have split (j : ℕ) (hj : j < stride) :
        (n*stride+j) / stride = n ∧ (n*stride+j) % stride = j := by
      rw [Nat.mul_comm, Nat.add_comm (stride*n), Nat.add_mul_div_left _ _ hstride,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.zero_add]
      exact ⟨rfl, rfl⟩
    have trunc :
        (List.range stride).filter ((fun p => decide (p % stride < a (p / stride) + 1)) ∘ (n*stride+·)) =
          List.range (a n+1) := by
      rw [← filter_range_le (a n+1) stride (small n (by omega))]
      apply List.filter_congr
      intro j hj
      simp [(split j (List.mem_range.mp hj)).1,
        (split j (List.mem_range.mp hj)).2]
    rw [trunc]
    calc
      _ = (List.range (a n+1)).map (fun j => decide (j < a n)) := by
        apply List.map_congr_left
        intro j hj
        obtain ⟨left, right⟩ := split j ((List.mem_range.mp hj).trans_le (small n (by omega)))
        simp [left, right]
      _ = putNat (a n) := by
        rw [List.range_succ, List.map_append]
        have ones : (List.range (a n)).map (fun j => decide (j < a n)) = List.replicate (a n) true := by
          have const : (List.range (a n)).map (fun _ => true) = List.replicate (a n) true := by simp
          rw [← const]
          apply List.map_congr_left
          intro j hj
          simp [List.mem_range.mp hj]
        simp [ones, putNat]

theorem unaryBankWithStride_output (count field widthQuery : Query) (t : Input)
    (positive : 0 < widthQuery.eval t 0)
    (small : ∀ i < count.eval t 0, field.eval t i < widthQuery.eval t 0) :
    (unaryBankWithStride count field widthQuery).output t =
      Input.ofList ((List.range (count.eval t 0)).flatMap (fun i => putNat (field.eval t i))) := by
  let stride : Query := .reindex widthQuery (constQuery 0)
  let length := Query.arithAt .mul count stride
  let pos := positionQuery length.outputDegree
  let row := Query.arithAt .div pos stride
  let offset := Query.arithAt .mod pos stride
  let width := Query.reindex field row
  let keepBit := Query.arithAt .less offset (.arithAt .add width (constQuery 1))
  let value := Query.arithAt .less offset width
  let mask := maskTape length keepBit t
  let B := widthQuery.eval t 0
  let n := count.eval t 0
  change (compact length keepBit value).output t = _
  rw [compact_output]
  have strideEval (j : ℕ) : stride.eval t j = B := by
    change widthQuery.eval t ((constQuery 0).eval t j) = _
    rw [constQuery_eval]
  have len : mask.length = n*B := by
    change count.eval t 0 * stride.eval t 0 = _
    rw [strideEval]
  have position (i : ℕ) (hi : i < n*B) : pos.eval t i = i := by
    change i % (t.length+2)^(length.outputDegree+1) = i
    exact Nat.mod_eq_of_lt ((hi.trans (len ▸ length.eval_lt t 0)).trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  have maskBit (i : ℕ) (hi : i ∈ List.range (n*B)) :
      mask.read i = decide (i%B < field.eval t (i/B)+1) := by
    rw [Input.read, dite_eq_left (by rwa [len, ← List.mem_range])]
    change ((if pos.eval t i % stride.eval t i <
        field.eval t (pos.eval t i / stride.eval t i) + (constQuery 1).eval t i then 1 else 0) : ℕ).testBit 0 = _
    rw [position i (List.mem_range.mp hi), strideEval, constQuery_eval]
    split <;> simp_all
  have dataBit (i : ℕ) (hi : i < n*B) : (value.eval t i).testBit 0 =
      decide (i%B < field.eval t (i/B)) := by
    change ((if pos.eval t i % stride.eval t i <
        field.eval t (pos.eval t i / stride.eval t i) then 1 else 0) : ℕ).testBit 0 = _
    rw [position i hi, strideEval]
    split <;> simp_all
  change Input.ofList ((selected mask mask.length).map (fun p => (value.eval t p).testBit 0)) = _
  unfold selected
  rw [len, List.filter_congr maskBit]
  congr 1
  have readValues :
      ((List.range (n*B)).filter (fun p => decide (p % B < field.eval t (p/B)+1))).map
        (fun p => (value.eval t p).testBit 0) =
        ((List.range (n*B)).filter (fun p => decide (p % B < field.eval t (p/B)+1))).map
          (fun p => decide (p % B < field.eval t (p/B))) := by
    apply List.map_congr_left
    intro p hp
    exact dataBit p (List.mem_range.mp (List.mem_filter.mp hp).1)
  rw [readValues]
  exact unaryBank_range n B positive _ small

theorem unaryBank_output (count field : Query) (t : Input) :
    (unaryBank count field).output t =
      Input.ofList ((List.range (count.eval t 0)).flatMap (fun i => putNat (field.eval t i))) := by
  unfold unaryBank
  apply unaryBankWithStride_output
  · rw [strideQuery_eval]
    exact Nat.pow_pos (by omega)
  · intro i _
    rw [strideQuery_eval]
    exact field.eval_lt t i

open ShorProductExtensionPacking

def addressOf (t : Input) (degree request offset : ℕ) : ℕ :=
  request*(t.length+2)^degree+offset

private theorem addressOf_lt (t : Input) {k d request offset : ℕ}
    (hr : request < (t.length+2)^k) (hj : offset < (t.length+2)^d) :
    addressOf t d request offset < (t.length+2)^(k+d) := by
  simpa only [addressOf, Query.requestAddress, Nat.mod_eq_of_lt hr] using
    Query.requestAddress_lt (degree := k) (request := request) hj

private theorem addressOf_split (t : Input) {d request offset : ℕ}
    (h : offset < (t.length+2)^d) :
    addressOf t d request offset / (t.length+2)^d = request ∧
      addressOf t d request offset % (t.length+2)^d = offset := by
  let stride := (t.length+2)^d
  have hp : 0 < stride := Nat.pow_pos (by omega)
  change (request*stride+offset)/stride = _ ∧ (request*stride+offset)%stride = _
  rw [Nat.mul_comm request stride, Nat.add_comm (stride*request),
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  exact ⟨rfl, rfl⟩

private def outerLength (k : ℕ) (length mask : Query) : Query :=
  .pullbackAt k countOuter length mask

@[no_expose] def packedRequest (k d : ℕ) : Query :=
  .arithAt .div (positionQuery (k+d)) (strideQuery d)

@[no_expose] def packedOffset (k d : ℕ) : Query :=
  .arithAt .mod (positionQuery (k+d)) (strideQuery d)

theorem packedSplit_eval (k d : ℕ) (t : Input) (request offset : ℕ)
    (hr : request < (t.length+2)^k) (hj : offset < (t.length+2)^d) :
    (packedRequest k d).eval t (addressOf t d request offset) = request ∧
      (packedOffset k d).eval t (addressOf t d request offset) = offset := by
  let i := addressOf t d request offset
  have pos : (positionQuery (k+d)).eval t i = i := by
    change i % (t.length+2)^(k+d+1) = i
    exact Nat.mod_eq_of_lt ((addressOf_lt t hr hj).trans_le (Nat.pow_le_pow_right (by omega)
      (Nat.le_succ _)))
  change (positionQuery (k+d)).eval t i / (strideQuery d).eval t i = _ ∧
    (positionQuery (k+d)).eval t i % (strideQuery d).eval t i = _
  rw [pos, strideQuery_eval]
  exact addressOf_split t hj

@[no_expose] def packAddress (d : ℕ) (request offset : Query) : Query :=
  .arithAt .add (.arithAt .mul request (strideQuery d)) offset

theorem packAddress_eval (d : ℕ) (request offset : Query) (t : Input) (i : ℕ) :
    (packAddress d request offset).eval t i =
      addressOf t d (request.eval t i) (offset.eval t i) := by
  change request.eval t i*(strideQuery d).eval t i+offset.eval t i = _
  rw [strideQuery_eval]
  rfl

@[no_expose] def indexedCompact (k : ℕ) (length mask value : Query) : Transducer :=
  let outLength := outerLength k length mask
  let outDegree := outLength.outputDegree
  let find : Query := .pullbackIndexed k outDegree selectOuter length mask
  let record := packedRequest k outDegree
  ⟨outLength, .reindex value (packAddress length.outputDegree record find)⟩

theorem indexedCompact_output (k : ℕ) (length mask value : Query) (t : Input) (r : ℕ)
    (hr : r < (t.length+2)^k) :
    let m := indexedOutput k ⟨length, mask⟩ t r
    indexedOutput k (indexedCompact k length mask value) t r =
      Input.ofList ((selected m m.length).map (fun p =>
        (value.eval t (addressOf t length.outputDegree r p)).testBit 0)) := by
  let m := indexedOutput k ⟨length, mask⟩ t r
  let bank := indexedCompact k length mask value
  let out := indexedOutput k bank t r
  let indices := selected m m.length
  let bit := fun p => (value.eval t (addressOf t length.outputDegree r p)).testBit 0
  let expected := Input.ofList (indices.map bit)
  have lengths : out.length = indices.length := by
    change (outerLength k length mask).eval t (r%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt hr]
    change countOuter.eval m 0 = _
    rw [countOuter_eval, selected_length]
  apply Input.eq_of_read (by simpa only [expected, Input.ofList, List.length_map] using lengths)
  intro i
  by_cases h : i < indices.length
  · have inside : i < out.length := by rwa [lengths]
    have target : i < expected.length := by simpa [expected, Input.ofList] using h
    obtain ⟨hp, hit, rank⟩ := selected_rank m ⟨i, h⟩
    change hits m indices[i] = i at rank
    have chosen := selectOuter_eval m indices[i] hp hit
    rw [rank] at chosen
    let d := bank.lengthQuery.outputDegree
    have hi : i < (t.length+2)^d := inside.trans (bank.lengthQuery.eval_lt _ _)
    let j := addressOf t d r i
    obtain ⟨atRecord, atOffset⟩ := addressOf_split t hi (request := r)
    have selectedPos : (Query.pullbackIndexed k d selectOuter length mask).eval t j =
        selectOuter.eval m i := by
      rw [Query.eval, Nat.mod_eq_of_lt (show j < (t.length+2)^(k+d) from addressOf_lt t hr hi),
        atRecord, atOffset]
      dsimp only [m, indexedOutput]
      rw [Nat.mod_eq_of_lt hr]
    rw [Input.read, dite_eq_left inside, Input.read, dite_eq_left target]
    change (value.eval t ((packAddress length.outputDegree (packedRequest k d)
      (.pullbackIndexed k d selectOuter length mask)).eval t
      (Query.requestAddress k d t.length r i))).testBit 0 = _
    rw [show Query.requestAddress k d t.length r i = j by simp [j, Query.requestAddress,
      addressOf, Nat.mod_eq_of_lt hr], packAddress_eval, (packedSplit_eval k d t r i hr hi).1,
      selectedPos, chosen]
    exact (List.getElem_map (f := bit) (l := indices) (i := i)).symm
  · rw [Input.read, dite_eq_right (by rwa [lengths]), Input.read,
      dite_eq_right (by simpa [expected, Input.ofList] using h)]

private def bankLength (count width : Query) : Query := .arithAt .mul count width

private def bankSlot (k : ℕ) (count width field : Query) (keepTerminator : Bool) : Query :=
  let d := (bankLength count width).outputDegree
  let request := packedRequest k d
  let offset := packedOffset k d
  let step := Query.reindex width request
  let row := Query.arithAt .div offset step
  let rowOffset := Query.arithAt .mod offset step
  let a := Query.reindex field (packAddress count.outputDegree request row)
  let limit := if keepTerminator then Query.arithAt .add a (constQuery 1) else a
  .arithAt .less rowOffset limit

/-- Serialize a polynomial number of unary fields for each bounded
request. Field queries take the same request followed by the field's
index, with a stride given by the count query's polynomial bound. -/
@[no_expose] def indexedUnaryBank (k : ℕ) (count width field : Query) : Transducer :=
  indexedCompact k (bankLength count width)
    (bankSlot k count width field true) (bankSlot k count width field false)

private theorem bankSlot_eval (k : ℕ) (count width field : Query) (keep : Bool)
    (t : Input) (r p : ℕ) (hr : r < (t.length+2)^k)
    (hp : p < (t.length+2)^(bankLength count width).outputDegree) :
    let B := width.eval t r
    let a := field.eval t (addressOf t count.outputDegree r (p/B))
    ((bankSlot k count width field keep).eval t
      (addressOf t (bankLength count width).outputDegree r p)).testBit 0 =
      decide (p%B < a+keep.toNat) := by
  let d := (bankLength count width).outputDegree
  let j := addressOf t d r p
  let req := packedRequest k d
  let off := packedOffset k d
  let factor : Query := .reindex width req
  let row : Query := .arithAt .div off factor
  let rowOffset : Query := .arithAt .mod off factor
  let a : Query := .reindex field (packAddress count.outputDegree req row)
  obtain ⟨rEq, offEq⟩ := packedSplit_eval k d t r p hr hp
  have widthAt : factor.eval t j = width.eval t r := by
    change width.eval t (req.eval t j) = _
    rw [rEq]
  have rowEq : row.eval t j = p/width.eval t r := by
    change off.eval t j / factor.eval t j = _
    rw [offEq, widthAt]
  have rowOff : rowOffset.eval t j = p%width.eval t r := by
    change off.eval t j % factor.eval t j = _
    rw [offEq, widthAt]
  have valEq : a.eval t j = field.eval t (addressOf t count.outputDegree r (p/width.eval t r)) := by
    change field.eval t ((packAddress count.outputDegree req row).eval t j) = _
    rw [packAddress_eval, rEq, rowEq]
  cases keep
  · change ((if rowOffset.eval t j < a.eval t j then 1 else 0) : ℕ).testBit 0 = _
    rw [rowOff, valEq]
    simp only [Bool.toNat_false, Nat.add_zero]
    split <;> simp_all
  · change ((if rowOffset.eval t j < a.eval t j+(constQuery 1).eval t j then 1 else 0) : ℕ).testBit 0 = _
    rw [rowOff, valEq, constQuery_eval]
    simp only [Bool.toNat_true]
    split <;> simp_all

theorem indexedUnaryBank_output (k : ℕ) (count width field : Query) (t : Input) (r : ℕ)
    (hr : r < (t.length+2)^k) (positive : 0 < width.eval t r)
    (small : ∀ i < count.eval t r,
      field.eval t (r*(t.length+2)^count.outputDegree+i) < width.eval t r) :
    indexedOutput k (indexedUnaryBank k count width field) t r =
      Input.ofList ((List.range (count.eval t r)).flatMap
        (fun i => putNat (field.eval t (r*(t.length+2)^count.outputDegree+i)))) := by
  let lenQ := bankLength count width
  let keep := bankSlot k count width field true
  let value := bankSlot k count width field false
  let m := indexedOutput k ⟨lenQ, keep⟩ t r
  let n := count.eval t r
  let B := width.eval t r
  let a := fun i => field.eval t (addressOf t count.outputDegree r i)
  let b := fun p => (value.eval t (addressOf t lenQ.outputDegree r p)).testBit 0
  change indexedOutput k (indexedCompact k lenQ keep value) t r = _
  rw [indexedCompact_output _ _ _ _ _ _ hr]
  change Input.ofList ((selected m m.length).map b) = _
  have len : m.length = n*B := by
    change lenQ.eval t (r%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt hr]
    rfl
  have pBound (p : ℕ) (hp : p < n*B) : p < (t.length+2)^lenQ.outputDegree := by
    exact hp.trans (lenQ.eval_lt t r)
  have tape (p : ℕ) (hp : p ∈ List.range (n*B)) :
      m.read p = decide (p%B < a (p/B)+1) := by
    have hit := List.mem_range.mp hp
    rw [Input.read, dite_eq_left (by rwa [len])]
    change (keep.eval t (Query.requestAddress k lenQ.outputDegree t.length r p)).testBit 0 = _
    rw [show Query.requestAddress k lenQ.outputDegree t.length r p =
      addressOf t lenQ.outputDegree r p by simp [addressOf, Query.requestAddress, Nat.mod_eq_of_lt hr]]
    exact bankSlot_eval _ _ _ _ true _ _ _ hr (pBound p hit)
  have payload (p : ℕ) (hp : p < n*B) : b p = decide (p%B < a (p/B)) := by
    simpa only [Bool.toNat_false, Nat.add_zero] using bankSlot_eval _ _ _ _ false _ _ _ hr (pBound p hp)
  unfold selected
  rw [len, List.filter_congr tape]
  congr 1
  have data :
      ((List.range (n*B)).filter (fun p => decide (p % B < a (p/B)+1))).map b =
        ((List.range (n*B)).filter (fun p => decide (p % B < a (p/B)+1))).map
          (fun p => decide (p % B < a (p/B))) := by
    apply List.map_congr_left
    intro p hp
    exact payload p (List.mem_range.mp (List.mem_filter.mp hp).1)
  rw [data]
  exact unaryBank_range n B positive a small

open ShorCRTParameters ShorProductHalve

private def origin (f : Query) : Query := .reindex f (constQuery 0)

private def numeratorFields
    (modulus dividend blockCount blockResidue : Query) : Query :=
  let p := origin modulus
  let x := origin dividend
  let slot := positionQuery (max blockCount.outputDegree 3 + 2)
  let before := fun n => Query.arithAt .less slot (constQuery n)
  let select := fun n value => Query.arithAt .mul (.arithAt .sub (before (n+1)) (before n)) value
  let a := Query.reindex blockResidue (.arithAt .sub slot (constQuery 3))
  let half := Query.arithAt .div (.arithAt .add p (constQuery 1)) (constQuery 2)
  let term := Query.arithAt .mod (.arithAt .mul (.arithAt .add a (constQuery 1)) half) p
  .arithAt .add (select 0 p) (.arithAt .add
    (select 1 (.arithAt .add (origin blockCount) (constQuery 1)))
    (.arithAt .add (select 2 x)
      (.arithAt .mul (.arithAt .sub (constQuery 1) (before 3)) term)))

/-- Form the inflated numerator residue from one short dividend
coordinate and one short residue per odd block. The machine uses the
same formula at primes dividing a block and primes outside the blocks. -/
@[no_expose] def numeratorResidue
    (modulus dividend blockCount blockResidue : Query) : Query :=
  let count := Query.arithAt .add (origin blockCount) (constQuery 3)
  let width := Query.arithAt .add (origin modulus) count
  let tape := unaryBankWithStride count (numeratorFields modulus dividend blockCount blockResidue) width
  .pullback productQuery tape.lengthQuery tape.bitQuery

private theorem numeratorFields_prefix (modulus dividend blockCount blockResidue : Query)
    (t : Input) (j : ℕ) (h : j < 3) :
    (numeratorFields modulus dividend blockCount blockResidue).eval t j =
      if j = 0 then modulus.eval t 0 else if j = 1 then blockCount.eval t 0+1
      else dividend.eval t 0 := by
  have pos : (positionQuery (max blockCount.outputDegree 3 + 2)).eval t j = j := by
    change j % (t.length+2)^(max blockCount.outputDegree 3+2+1) = j
    exact Nat.mod_eq_of_lt (h.trans_le ((show 3 ≤ 2^2 by decide).trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl | rfl | rfl <;>
    simp [numeratorFields, origin, Query.eval, Arith.eval, constQuery_eval, pos]

private theorem numeratorFields_block (modulus dividend blockCount blockResidue : Query)
    (t : Input) (i : ℕ) (h : i < blockCount.eval t 0) :
    (numeratorFields modulus dividend blockCount blockResidue).eval t (3+i) =
      (blockResidue.eval t i+1) * ((modulus.eval t 0+1)/2) % modulus.eval t 0 := by
  let B := t.length+2
  let d := blockCount.outputDegree
  have hi : i < B^d := h.trans (blockCount.eval_lt t 0)
  have bound : 3+i < B^(max d 3+2+1) := by
    have md : i < B^(max d 3) := hi.trans_le (Nat.pow_le_pow_right (by dsimp [B]; omega) (le_max_left ..))
    have small : 3 < B^(max d 3) := by
      exact (show 3 < 2^3 by decide).trans_le ((Nat.pow_le_pow_left (by dsimp [B]; omega) _).trans
        (Nat.pow_le_pow_right (by dsimp [B]; omega) (le_max_right ..)))
    have two : 2 ≤ B^3 := (show 2 ≤ 2^3 by decide).trans
      (Nat.pow_le_pow_left (by dsimp [B]; omega) _)
    rw [show max d 3+2+1 = max d 3+3 by omega, Nat.pow_add]
    exact (show 3+i < B^(max d 3)*2 by omega).trans_le (Nat.mul_le_mul_left _ two)
  have pos : (positionQuery (max blockCount.outputDegree 3 + 2)).eval t (3+i) = 3+i := by
    change (3+i) % B^(max d 3+2+1) = 3+i
    exact Nat.mod_eq_of_lt bound
  simp [numeratorFields, origin, Query.eval, Arith.eval, constQuery_eval, pos,
    show ¬ 3+i < 1 by omega, show ¬ 3+i < 2 by omega, show ¬ 3+i < 3 by omega,
    show ¬ 3+i < 0 by omega]

theorem numeratorResidue_eval (modulus dividend blockCount blockResidue : Query)
    (t : Input) (p X : ℕ) (blocks : List ℕ) (ppos : 0 < p) (pOdd : Odd p)
    (odd : ∀ a ∈ blocks, Odd a)
    (modulusValue : modulus.eval t 0 = p) (dividendValue : dividend.eval t 0 = X%p)
    (countValue : blockCount.eval t 0 = blocks.length)
    (blockValue : ∀ i : Fin blocks.length, blockResidue.eval t i.val = blocks[i.val]%p) :
    (numeratorResidue modulus dividend blockCount blockResidue).eval t 0 =
      (X * halvedProduct blocks)%p := by
  let fields := numeratorFields modulus dividend blockCount blockResidue
  let count : Query := .arithAt .add (origin blockCount) (constQuery 3)
  let width := Query.arithAt .add (origin modulus) count
  let term := fun a : ℕ => ((a%p+1)*((p+1)/2))%p
  have term_mod (a : ℕ) (ha : Odd a) : term a ≡ (a+1)/2 [MOD p] := by
    change term a % p = ((a+1)/2) % p
    rw [← ZMod.natCast_eq_natCast_iff']
    simp only [term, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact (halvedBlockResidue a p ha pOdd).symm
  have entries :
      (List.range blocks.length).map (fun j => fields.eval t (3+j)) = blocks.map term := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      have inside : j < blocks.length := by simpa using hj
      simp only [List.getElem_map, List.getElem_range]
      rw [show fields.eval t (3+j) = _ from
        numeratorFields_block _ _ _ _ _ _ (by rwa [countValue]),
        blockValue ⟨j, inside⟩, modulusValue]
  have countEval : count.eval t 0 = 3+blocks.length := by
    change blockCount.eval t 0 + (constQuery 3).eval t 0 = _
    rw [countValue, constQuery_eval, Nat.add_comm]
  have widthEval : width.eval t 0 = p+3+blocks.length := by
    change modulus.eval t ((constQuery 0).eval t 0) + count.eval t 0 = _
    rw [constQuery_eval, modulusValue, countEval, Nat.add_assoc]
  have fieldBound (i : ℕ) (hi : i < count.eval t 0) : fields.eval t i < width.eval t 0 := by
    rw [widthEval]
    by_cases h : i < 3
    · change (numeratorFields modulus dividend blockCount blockResidue).eval t i < _
      rw [numeratorFields_prefix _ _ _ _ _ _ h, modulusValue, dividendValue, countValue]
      have res := Nat.mod_lt X ppos
      have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases cases with rfl | rfl | rfl <;> simp <;> omega
    · let j := i-3
      have idx : j < blockCount.eval t 0 := by
        rw [countEval] at hi
        rw [countValue]
        dsimp [j]
        omega
      have slot : i = 3+j := by dsimp [j]; omega
      rw [slot]
      change (numeratorFields modulus dividend blockCount blockResidue).eval t (3+j) < _
      rw [numeratorFields_block _ _ _ _ _ _ idx, modulusValue]
      exact (Nat.mod_lt _ ppos).trans_le (by omega)
  have full : (unaryBankWithStride count fields width).output t = productTape p (X%p :: blocks.map term) := by
    rw [unaryBankWithStride_output _ _ _ _ (by rw [widthEval]; omega) fieldBound]
    rw [countEval, List.range_add, List.flatMap_append, List.flatMap_map]
    have rest :
        (List.range blocks.length).flatMap (fun j => putNat (fields.eval t (3+j))) =
          (blocks.map term).flatMap putNat := by
      rw [← entries, List.flatMap_map]
    rw [rest]
    have v0 := numeratorFields_prefix modulus dividend blockCount blockResidue t 0 (by decide)
    have v1 := numeratorFields_prefix modulus dividend blockCount blockResidue t 1 (by decide)
    have v2 := numeratorFields_prefix modulus dividend blockCount blockResidue t 2 (by decide)
    change fields.eval t 0 = _ at v0
    change fields.eval t 1 = _ at v1
    change fields.eval t 2 = _ at v2
    change Input.ofList ((putNat (fields.eval t 0) ++
      (putNat (fields.eval t 1) ++ (putNat (fields.eval t 2) ++ []))) ++
        (blocks.map term).flatMap putNat) = _
    simp [v0, v1, v2, productTape, putList, modulusValue, dividendValue, countValue, List.append_assoc]
  change productQuery.eval ((unaryBankWithStride count fields width).output t) 0 = _
  rw [full, productQuery_eval _ _ ppos, List.prod_cons]
  have productMod : ∀ xs : List ℕ, (∀ a ∈ xs, Odd a) →
      (xs.map term).prod ≡ halvedProduct xs [MOD p] := by
    intro xs h
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change term a * (xs.map term).prod ≡ _ [MOD p]
      exact (term_mod a (h a (by simp))).mul (ih (fun b hb => h b (by simp [hb])))
  exact (Nat.mod_modEq X p).mul (productMod blocks odd)

/-- Shift a short quotient coordinate without storing the binary power
or multiplying any wide word. The same bounded product scan applies
with each lifted factor equal to two. -/
@[no_expose] def shiftedResidue (modulus quotient shift : Query) : Query :=
  numeratorResidue modulus quotient shift
    (.arithAt .mod (constQuery 3) (origin modulus))

theorem shiftedResidue_eval (modulus quotient shift : Query) (t : Input) (p Q j : ℕ)
    (ppos : 0 < p) (pOdd : Odd p) (primeValue : modulus.eval t 0 = p)
    (quotientValue : quotient.eval t 0 = Q%p) (shiftValue : shift.eval t 0 = j) :
    (shiftedResidue modulus quotient shift).eval t 0 = (Q*2^j)%p := by
  have residue := numeratorResidue_eval modulus quotient shift
    (.arithAt .mod (constQuery 3) (origin modulus)) t p Q (List.replicate j 3)
      ppos pOdd (by
        intro a ha
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
        exact ⟨1, rfl⟩)
      primeValue quotientValue (by simpa using shiftValue) (by
        intro i
        change (constQuery 3).eval t i.val % modulus.eval t 0 = _
        rw [constQuery_eval, primeValue, List.getElem_replicate])
  simpa [shiftedResidue, halvedProduct, List.map_replicate, List.prod_replicate] using residue

end DepthReduction.Uniform.ShorProductCoefficientStream
