module

public import DepthReduction.Uniform.ShorProductExtensionFrames

/-! # Combining indexed coefficient tape producers

Both producers use the same candidate request and their own bounded
offset stride. Their two virtual tapes are packed in the comparison
frame expected by the exact extension selector.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductExtensionPacking

open CircuitCode SerializedScan ShorProductExtensionFrames ShorProductReconstruct

/-- The indexed tape interface used by `Query.pullbackAt`.
The query degree bounds the requested record number; the length
query's output degree bounds each record's local bit address. -/
def indexedOutput (degree : ℕ) (producer : Transducer) (source : Input) (request : ℕ) : Input :=
  ⟨producer.lengthQuery.eval source (request%(source.length+2)^degree),
    fun j => (producer.bitQuery.eval source
      (Query.requestAddress degree producer.lengthQuery.outputDegree source.length request j.val)).testBit 0⟩

private def one : Query := .counter ⟨0,1,.set 0 (.const 1)⟩
private def two : Query := .counter ⟨0,1,.set 0 (.const 2)⟩
private def base : Query := .counter ⟨0,1,.set 0 (.arith .add .length (.const 2))⟩
private def radix : ℕ → Query
  | 0 => one
  | k+1 => .arithAt .mul (radix k) base

private theorem one_eval (t : Input) (i : ℕ) : one.eval t i = 1 := by
  have h : (2 : ℕ)^2 ≤ (t.length+2)^2 := Nat.pow_le_pow_left (by omega) _
  change 1%(t.length+2)^2 = 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem two_eval (t : Input) (i : ℕ) : two.eval t i = 2 := by
  have h : (2 : ℕ)^2 ≤ (t.length+2)^2 := Nat.pow_le_pow_left (by omega) _
  change 2%(t.length+2)^2 = 2
  exact Nat.mod_eq_of_lt (by omega)

private theorem base_eval (t : Input) (i : ℕ) : base.eval t i = t.length+2 := by
  let cap := (t.length+2)^2
  have h : t.length+2 < cap := by dsimp [cap]; nlinarith
  change ((t.length%cap)+(2%cap))%cap = _
  rw [Nat.mod_eq_of_lt (show t.length < cap by omega),
    Nat.mod_eq_of_lt (show 2 < cap by omega), Nat.mod_eq_of_lt h]

private theorem radix_eval (k : ℕ) (t : Input) (i : ℕ) :
    (radix k).eval t i = (t.length+2)^k := by
  induction k with
  | zero => simp only [radix, one_eval, pow_zero]
  | succ k ih =>
    simp only [radix, Query.eval, Arith.eval, ih, base_eval, pow_succ]

private def address (degree : ℕ) : Query :=
  .counter ⟨0,degree,.set 0 .position⟩

private theorem address_eval (degree : ℕ) (t : Input) (i : ℕ)
    (small : i < (t.length+2)^degree) : (address degree).eval t i = i := by
  change i%(t.length+2)^(degree+1) = i
  exact Nat.mod_eq_of_lt (small.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Framed length at the raw candidate index. -/
@[no_expose] def frameLengthAt (left right : Query) : Query :=
  .arithAt .add (.arithAt .add (.arithAt .add left one) left) right

private def readdress (len : Query) (request offset : Query) : Query :=
  .arithAt .add (.arithAt .mul request (radix len.outputDegree)) offset

/-- Compute the framed bit from the two indexed source tapes. The
numeric masks select the unary header, left tape, or right tape.
No bit of either tape needs to be stored. -/
@[no_expose] def frameBitAt (degree : ℕ) (left right : Transducer) : Query :=
  let frameSize := (frameLengthAt left.lengthQuery right.lengthQuery).outputDegree
  let index := address (degree+frameSize)
  let request : Query := .arithAt .div index (radix frameSize)
  let offset : Query := .arithAt .mod index (radix frameSize)
  let a : Query := .reindex left.lengthQuery request
  let header : Query := .arithAt .add a one
  let endLeft : Query := .arithAt .add header a
  let leftMask : Query := .arithAt .sub (.arithAt .less offset endLeft) (.arithAt .less offset header)
  let rightMask : Query := .arithAt .sub one (.arithAt .less offset endLeft)
  let leftIndex := readdress left.lengthQuery request (.arithAt .sub offset header)
  let rightIndex := readdress right.lengthQuery request (.arithAt .sub offset endLeft)
  let l : Query := .arithAt .mod (.reindex left.bitQuery leftIndex) two
  let r : Query := .arithAt .mod (.reindex right.bitQuery rightIndex) two
  .arithAt .add (.arithAt .less offset a)
    (.arithAt .add (.arithAt .mul leftMask l) (.arithAt .mul rightMask r))

/-- Pair two independent indexed coefficient tape producers. -/
def packFrames (degree : ℕ) (left right : Transducer) : Transducer :=
  ⟨frameLengthAt left.lengthQuery right.lengthQuery, frameBitAt degree left right⟩

private theorem packedValue (degree : ℕ) (left right : Transducer) (t : Input) (c j : ℕ)
    (hj : j < (t.length+2)^(frameLengthAt left.lengthQuery right.lengthQuery).outputDegree) :
    let base := t.length+2
    let normalized := c%base^degree
    let a := left.lengthQuery.eval t normalized
    let header := a+1
    let endLeft := header+a
    let l := left.bitQuery.eval t (normalized*base^left.lengthQuery.outputDegree+(j-header))
    let r := right.bitQuery.eval t (normalized*base^right.lengthQuery.outputDegree+(j-endLeft))
    (frameBitAt degree left right).eval t
      (Query.requestAddress degree (frameLengthAt left.lengthQuery right.lengthQuery).outputDegree
        t.length c j) =
      (if j < a then 1 else 0) +
        (((if j < endLeft then 1 else 0) - (if j < header then 1 else 0))*(l%2) +
          (1-(if j < endLeft then 1 else 0))*(r%2)) := by
  let strideDegree := (frameLengthAt left.lengthQuery right.lengthQuery).outputDegree
  let i := Query.requestAddress degree strideDegree t.length c j
  have bounded : i < (t.length+2)^(degree+strideDegree) := Query.requestAddress_lt hj
  obtain ⟨request,offset⟩ := Query.requestAddress_decode (degree := degree) (request := c) hj
  simp only [frameBitAt, readdress, Query.eval, Arith.eval, radix_eval, one_eval, two_eval]
  rw [show (address (degree+strideDegree)).eval t i = i from address_eval _ _ _ bounded]
  rw [show i/(t.length+2)^strideDegree = c%(t.length+2)^degree from request,
    show i%(t.length+2)^strideDegree = j from offset]

/-- Every candidate-local comparison frame is built by the indexed
producers. The input relations are only for the two short coefficient
streams, not for framed or precomputed candidate answers. -/
theorem packFrames_output (degree : ℕ) (left right : Transducer) (t : Input) (c : ℕ) :
    indexedOutput degree (packFrames degree left right) t c =
      comparisonFrame (indexedOutput degree left t c) (indexedOutput degree right t c) := by
  let combined := packFrames degree left right
  let source := indexedOutput degree combined t c
  let l := indexedOutput degree left t c
  let r := indexedOutput degree right t c
  let frame := comparisonFrame l r
  let a := l.length
  let header := a+1
  let endLeft := header+a
  have exactLen : source.length = frame.length := by
    change (frameLengthAt left.lengthQuery right.lengthQuery).eval t (c%(t.length+2)^degree) =
      (putNat a).length+(a+r.length)
    simp only [frameLengthAt, Query.eval, one_eval, Arith.eval, putNat,
      List.length_append,List.length_replicate,List.length_singleton]
    show a+1+a+r.length = _
    omega
  apply Input.eq_of_read exactLen
  intro j
  by_cases hj : j < frame.length
  · have jsrc : j < source.length := by rwa [exactLen]
    have high : source.length < (t.length+2)^combined.lengthQuery.outputDegree :=
      combined.lengthQuery.eval_lt t _
    have h := packedValue degree left right t c j (jsrc.trans high)
    have headLength : (Input.ofList (putNat a)).length = header := by
      simp [Input.ofList,putNat,header]
    change source.read j = frame.read j
    rw [Input.read, dite_eq_left jsrc]
    change ((frameBitAt degree left right).eval t (Query.requestAddress degree
      (frameLengthAt left.lengthQuery right.lengthQuery).outputDegree t.length c j)).testBit 0 = _
    rw [h]
    let L := left.bitQuery.eval t ((c%(t.length+2)^degree)*(t.length+2)^left.lengthQuery.outputDegree+
      (j-header))
    let R := right.bitQuery.eval t ((c%(t.length+2)^degree)*(t.length+2)^right.lengthQuery.outputDegree+
      (j-endLeft))
    change ((if j<a then 1 else 0) + (((if j<endLeft then 1 else 0)-(if j<header then 1 else 0))*
      (L%2) + (1-(if j<endLeft then 1 else 0))*(R%2))).testBit 0 = frame.read j
    let pre := Input.ofList (putNat a)
    by_cases head : j < header
    · have exactRead : frame.read j = pre.read j := by
        change (pre.append (l.append r)).read j = _
        rw [Input.read_append, ite_eq_left (show j < pre.length by rwa [headLength])]
      have last : j ≤ a := by dsimp [header] at head; omega
      have live : j < endLeft := head.trans_le (Nat.le_add_right ..)
      rw [exactRead]
      simp only [head,live,ite_true,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
      have raw := read_unary_field [] [] a j last
      rw [show pre.read j = decide (j < a) by simpa only [pre, List.nil_append, List.append_nil,
        List.length_nil, Nat.zero_add] using raw]
      by_cases h : j < a <;> simp [h]
    · have rest : ¬ j < a := by dsimp [header] at head; omega
      have side : j-header < a ↔ j < endLeft := by dsimp [endLeft]; omega
      have reduce : frame.read j = (l.append r).read (j-header) := by
        change (pre.append (l.append r)).read j = _
        rw [Input.read_append, ite_eq_right (show ¬ j < pre.length by rwa [headLength]), headLength]
      rw [reduce, Input.read_append]
      by_cases lt : j < endLeft
      · have i : j-header < l.length := side.mpr lt
        have hbit : l.read (j-header) = L.testBit 0 := by
          rw [Input.read, dite_eq_left i]
          rfl
        rw [ite_eq_left i, hbit]
        simp only [rest,head,lt,ite_true,ite_false,Nat.sub_zero,Nat.sub_self,one_mul,
          Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.testBit_zero,Nat.mod_mod]
      · have il : ¬ j-header < l.length := fun h => lt (side.mp h)
        have last : j-endLeft < r.length := by
          have range : j < header+(a+r.length) := by
            change j < pre.length+(a+r.length) at hj
            rwa [headLength] at hj
          dsimp [endLeft]
          omega
        have spot : j-header-l.length = j-endLeft := by dsimp [endLeft,a]; omega
        have hbit : r.read (j-endLeft) = R.testBit 0 := by
          rw [Input.read, dite_eq_left last]
          rfl
        rw [ite_eq_right il,spot,hbit]
        simp only [rest,head,lt,ite_false,Nat.sub_zero,Nat.sub_self,one_mul,
          Nat.zero_mul,Nat.zero_add,Nat.testBit_zero,Nat.mod_mod]
  · have hsrc : ¬ j < source.length := by rwa [exactLen]
    change source.read j = frame.read j
    rw [Input.read, dite_eq_right hsrc, Input.read, dite_eq_right hj]

/-- The complete extension scanner for two indexed short-pair
producers, including per-candidate framing and virtual comparison. -/
def packedExtension (count : Query) (left right : Transducer) : Query :=
  let packed := packFrames count.outputDegree left right
  selectExtension count packed.lengthQuery packed.bitQuery

theorem packedExtension_workspace (count : Query) (left right : Transducer) :
    ∃ C, ∀ n, (packedExtension count left right).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, (packedExtension count left right).workspaceBits_le⟩

theorem packedExtension_eval {s : ℕ} (q : Fin s → ℕ) (p d X : ℕ)
    (pair : Pairwise (fun i j => (extensionModuli q p i).Coprime (extensionModuli q p j)))
    (odd : ∀ i, extensionModuli q p i % 2 = 1)
    (precision : (s+1)*product (extensionModuli q p) < 2^d)
    (proper : 1 < p) (coprime : (product q).Coprime p) (range : X < product q)
    (count : Query) (left right : Transducer) (source : Input)
    (pCount : count.eval source 0 = p)
    (l : ∀ c : Fin p, indexedOutput count.outputDegree left source c.val =
      ShorProductGrid.coefficientTape d (ShorProductGrid.coefficientRows (extensionModuli q p)
        (coefficients (extensionModuli q p) pair (Fin.cases c.val (fun i => X%q i)))))
    (r : ∀ c : Fin p, indexedOutput count.outputDegree right source c.val =
      ShorProductGrid.coefficientTape d (ShorProductGrid.coefficientRows (extensionModuli q p)
        (coefficients (extensionModuli q p) pair (Fin.cases (product q%p) (fun _ => 0))))) :
    (packedExtension count left right).eval source 0 = X%p := by
  let packed := packFrames count.outputDegree left right
  have layout (c : Fin p) : indexedOutput count.outputDegree packed source c.val =
      trialFrame q p d X pair c := by
    rw [packFrames_output count.outputDegree left right source c.val, l c, r c]
    rfl
  have pFit : p < (source.length+2)^count.outputDegree := pCount ▸ count.eval_lt source 0
  apply selectExtension_eval q p d X pair odd precision proper coprime range count
    packed.lengthQuery packed.bitQuery source pCount
  · intro c
    have h := congrArg Input.length (layout c)
    change packed.lengthQuery.eval source (c.val%(source.length+2)^count.outputDegree) = _ at h
    rwa [Nat.mod_eq_of_lt (c.isLt.trans pFit)] at h
  · intro c j
    have same := layout c
    have hi : j.val < (indexedOutput count.outputDegree packed source c.val).length := same.symm ▸ j.isLt
    have h := congrArg (fun t : Input => t.read j.val) same
    rw [Input.read, dite_eq_left hi, Input.read, dite_eq_left j.isLt] at h
    exact h

/-- The benchmark for extension from the old basis has a single
coefficient one. Its producer can omit the wide old-basis product. -/
theorem extensionBenchmark_coefficients {s : ℕ} (q : Fin s → ℕ) (p : ℕ)
    (proper : 1 < p)
    (pair : Pairwise (fun i j => (extensionModuli q p i).Coprime (extensionModuli q p j))) :
    coefficients (extensionModuli q p) pair (Fin.cases (product q%p) (fun _ => 0)) =
      Fin.cases 1 (fun _ => 0) := by
  open DepthReduction.Exact.CatalyticQFT in
  let e := extensionModuli q p
  have cofactorZero : cofactor e 0 = product q := by
    have h : p * cofactor e 0 = product e := Finset.mul_prod_erase _ e (Finset.mem_univ 0)
    rw [extensionProduct, Nat.mul_comm (product q) p] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · let B := product q
    change maskCRTTable p (cofactor e 0) (B%p) _ = 1
    have unit {D : ℕ} (cop : D.Coprime p) (same : D = B) :
        maskCRTTable p D (B%p) cop = 1 := by
      subst D
      obtain ⟨small, test⟩ := maskCRTTable_modEq p B (B%p) cop (by omega)
      have one : maskCRTTable p B (B%p) cop * B ≡ 1*B [MOD p] := by
        simpa only [Nat.one_mul] using test.trans (Nat.mod_modEq B p)
      exact (Nat.ModEq.cancel_right_of_coprime cop.symm one).eq_of_lt_of_lt small proper
    exact unit _ cofactorZero
  · change maskCRTTable _ _ 0 _ = 0
    simp [maskCRTTable]

theorem packedExtension_unitBenchmark_eval {s : ℕ} (q : Fin s → ℕ) (p d X : ℕ)
    (pair : Pairwise (fun i j => (extensionModuli q p i).Coprime (extensionModuli q p j)))
    (odd : ∀ i, extensionModuli q p i % 2 = 1)
    (precision : (s+1)*product (extensionModuli q p) < 2^d)
    (proper : 1 < p) (coprime : (product q).Coprime p) (range : X < product q)
    (count : Query) (left right : Transducer) (source : Input)
    (pCount : count.eval source 0 = p)
    (l : ∀ c : Fin p, indexedOutput count.outputDegree left source c.val =
      ShorProductGrid.coefficientTape d (ShorProductGrid.coefficientRows (extensionModuli q p)
        (coefficients (extensionModuli q p) pair (Fin.cases c.val (fun i => X%q i)))))
    (r : ∀ c : Fin p, indexedOutput count.outputDegree right source c.val =
      ShorProductGrid.coefficientTape d (ShorProductGrid.coefficientRows (extensionModuli q p)
        (Fin.cases 1 (fun _ => 0)))) :
    (packedExtension count left right).eval source 0 = X%p := by
  apply packedExtension_eval q p d X pair odd precision proper coprime range count left right source
    pCount l
  simpa only [extensionBenchmark_coefficients q p proper pair] using r

end DepthReduction.Uniform.ShorProductExtensionPacking
