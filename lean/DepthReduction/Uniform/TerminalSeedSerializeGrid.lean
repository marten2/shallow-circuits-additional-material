module

public import DepthReduction.Uniform.ShorProductCoefficientStream

/-! # Unary emission with absent fields

The rectangle keeps a field only when its bounded presence query is
true. For that field it emits the unary ones and terminating zero.
The grid slots, including absent slots, are computed on demand. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedSerialize

open CircuitCode ShorProductCoefficientStream ShorProductExtensionPacking

def smallQuery (v : ℕ) : Query := .counter ⟨0,v,.set 0 (.const v)⟩

@[simp] theorem smallQuery_eval (v : ℕ) (t : Input) (i : ℕ) : (smallQuery v).eval t i = v := by
  change v % (t.length+2)^(v+1) = v
  have h : v+1 < 2^(v+1) := Nat.lt_two_pow_self
  exact Nat.mod_eq_of_lt ((Nat.lt_succ_self v).trans
    (h.trans_le (Nat.pow_le_pow_left (by omega) _)))

@[no_expose] def gridLength (count stride : Query) : Query := .arithAt .mul count stride

@[no_expose] def gridBit (k : ℕ) (count stride present field : Query) (keep : Bool) : Query :=
  let d := (gridLength count stride).outputDegree
  let rq := packedRequest k d
  let off := packedOffset k d
  let width := Query.reindex stride rq
  let row := Query.arithAt .div off width
  let localOffset := Query.arithAt .mod off width
  let index := packAddress count.outputDegree rq row
  let v := Query.reindex field index
  let used := Query.reindex present index
  if keep then
    .arithAt .mul (.arithAt .less (smallQuery 0) used)
      (.arithAt .less localOffset (.arithAt .add v (smallQuery 1)))
  else .arithAt .less localOffset v

/-- Serialize only the fields selected by the presence query. Field
and presence queries take the bank request and the slot number. -/
@[no_expose] def maskedUnaryBank (k : ℕ) (count stride present field : Query) : Transducer :=
  indexedCompact k (gridLength count stride) (gridBit k count stride present field true)
    (gridBit k count stride present field false)

private theorem gridBit_eval (k : ℕ) (count stride present field : Query) (keep : Bool)
    (t : Input) (r p : ℕ) (hr : r < (t.length+2)^k)
    (hp : p < (t.length+2)^(gridLength count stride).outputDegree) :
    let width := stride.eval t r
    let index := addressOf t count.outputDegree r (p/width)
    ((gridBit k count stride present field keep).eval t
      (addressOf t (gridLength count stride).outputDegree r p)).testBit 0 =
      if keep then decide (0 < present.eval t index) && decide (p%width < field.eval t index + 1)
      else decide (p%width < field.eval t index) := by
  let d := (gridLength count stride).outputDegree
  let j := addressOf t d r p
  let req := packedRequest k d
  let off := packedOffset k d
  let factor : Query := .reindex stride req
  let row : Query := .arithAt .div off factor
  let rowOffset : Query := .arithAt .mod off factor
  let slot := packAddress count.outputDegree req row
  have h := packedSplit_eval k d t r p hr hp
  have strideEq : factor.eval t j = stride.eval t r := by
    change stride.eval t (req.eval t j) = _
    rw [h.1]
  have rowEq : row.eval t j = p/stride.eval t r := by
    change off.eval t j / factor.eval t j = _
    rw [h.2, strideEq]
  have offEq : rowOffset.eval t j = p%stride.eval t r := by
    change off.eval t j % factor.eval t j = _
    rw [h.2, strideEq]
  have slotEq : slot.eval t j = addressOf t count.outputDegree r (p/stride.eval t r) := by
    rw [packAddress_eval, h.1, rowEq]
  cases keep
  · change ((if rowOffset.eval t j < field.eval t (slot.eval t j) then 1 else 0) : ℕ).testBit 0 = _
    rw [offEq, slotEq]
    split <;> simp_all
  · change (((if (smallQuery 0).eval t j < present.eval t (slot.eval t j) then 1 else 0) *
      (if rowOffset.eval t j < field.eval t (slot.eval t j)+(smallQuery 1).eval t j then 1 else 0)) :
        ℕ).testBit 0 = _
    rw [offEq, slotEq, smallQuery_eval, smallQuery_eval]
    split <;> split <;> simp_all

private theorem filter_range_le (k n : ℕ) (h : k ≤ n) :
    (List.range n).filter (fun j => decide (j < k)) = List.range k := by
  conv_lhs => rw [show n = k+(n-k) by omega, List.range_add, List.filter_append]
  have pre : (List.range k).filter (fun j => decide (j < k)) = List.range k :=
    List.filter_eq_self.mpr fun j hj => decide_eq_true (List.mem_range.mp hj)
  have post : ((List.range (n-k)).map (k+·)).filter (fun j => decide (j < k)) = [] := by
    rw [List.filter_map]
    suffices (List.range (n-k)).filter ((fun j => decide (j < k)) ∘ (k+·)) = [] by simp [this]
    apply List.filter_eq_nil_iff.mpr
    intro j _
    simp
  rw [pre, post, List.append_nil]

private theorem unary_slot_exact (n : ℕ) :
    (List.range (n+1)).map (fun j => decide (j < n)) = putNat n := by
  rw [List.range_succ, List.map_append]
  have ones : (List.range n).map (fun j => decide (j < n)) = List.replicate n true := by
    have const : (List.range n).map (fun _ => true) = List.replicate n true := by simp
    rw [← const]
    apply List.map_congr_left
    intro j hj
    simp [List.mem_range.mp hj]
  simp [ones, putNat]

private theorem maskedRange (N B : ℕ) (hB : 0 < B) (v : ℕ → ℕ) (a : ℕ → Bool)
    (small : ∀ i < N, a i = true → v i < B) :
    (((List.range (N*B)).filter
        (fun p => a (p/B) && decide (p%B < v (p/B)+1))).map
      (fun p => decide (p%B < v (p/B)))) =
      (List.range N).flatMap (fun i => if a i then putNat (v i) else []) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.filter_append, List.map_append,
      List.range_succ, List.flatMap_append, ih (fun i hi ai => small i (by omega) ai)]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map, List.map_map]
    have route (j : ℕ) (hj : j < B) :
        (n*B+j) / B = n ∧ (n*B+j) % B = j := by
      rw [Nat.mul_comm, Nat.add_comm (B*n), Nat.add_mul_div_left _ _ hB,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.zero_add]
      exact ⟨rfl,rfl⟩
    have mask : (List.range B).filter ((fun p => a (p/B) && decide (p%B < v (p/B)+1)) ∘ (n*B+·)) =
        (List.range B).filter (fun j => a n && decide (j < v n+1)) := by
      apply List.filter_congr
      intro j hj
      simp [route j (List.mem_range.mp hj)]
    rw [mask]
    cases present : a n
    · simp
    · have fit := small n (by omega) present
      simp only [Bool.true_and, ite_true]
      rw [filter_range_le (v n+1) B fit, ← unary_slot_exact]
      apply List.map_congr_left
      intro j hj
      simp [route j ((List.mem_range.mp hj).trans_le fit)]

theorem maskedUnaryBank_output (k : ℕ) (count stride present field : Query) (t : Input) (r : ℕ)
    (hr : r < (t.length+2)^k) (positive : 0 < stride.eval t r)
    (small : ∀ i < count.eval t r,
      0 < present.eval t (addressOf t count.outputDegree r i) →
      field.eval t (addressOf t count.outputDegree r i) < stride.eval t r) :
    indexedOutput k (maskedUnaryBank k count stride present field) t r =
      Input.ofList ((List.range (count.eval t r)).flatMap
        (fun i => if 0 < present.eval t (addressOf t count.outputDegree r i)
          then putNat (field.eval t (addressOf t count.outputDegree r i)) else [])) := by
  let len := gridLength count stride
  let mask := gridBit k count stride present field true
  let value := gridBit k count stride present field false
  let m := indexedOutput k ⟨len, mask⟩ t r
  let N := count.eval t r
  let B := stride.eval t r
  let a := fun i => decide (0 < present.eval t (addressOf t count.outputDegree r i))
  let v := fun i => field.eval t (addressOf t count.outputDegree r i)
  rw [maskedUnaryBank, indexedCompact_output _ _ _ _ _ _ hr]
  change Input.ofList ((selected m m.length).map fun p =>
    (value.eval t (addressOf t len.outputDegree r p)).testBit 0) = _
  have lenEq : m.length = N*B := by
    change len.eval t (r%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt hr]
    rfl
  have pBound (p : ℕ) (hp : p < N*B) : p < (t.length+2)^len.outputDegree :=
    hp.trans (len.eval_lt t r)
  have keep (p : ℕ) (hp : p ∈ List.range (N*B)) :
      m.read p = (a (p/B) && decide (p%B < v (p/B)+1)) := by
    have hit := List.mem_range.mp hp
    rw [Input.read, dite_eq_left (by rwa [lenEq])]
    change (mask.eval t (Query.requestAddress k len.outputDegree t.length r p)).testBit 0 = _
    rw [show Query.requestAddress k len.outputDegree t.length r p =
      addressOf t len.outputDegree r p by simp [addressOf, Query.requestAddress, Nat.mod_eq_of_lt hr]]
    exact gridBit_eval _ _ _ _ _ true _ _ _ hr (pBound p hit)
  have payload (p : ℕ) (hp : p < N*B) :
      (value.eval t (addressOf t len.outputDegree r p)).testBit 0 = decide (p%B < v (p/B)) :=
    gridBit_eval _ _ _ _ _ false _ _ _ hr (pBound p hp)
  unfold selected
  rw [lenEq, List.filter_congr keep]
  congr 1
  calc
    _ = ((List.range (N*B)).filter (fun p => a (p/B) && decide (p%B < v (p/B)+1))).map
      (fun p => decide (p%B < v (p/B))) := by
      apply List.map_congr_left
      intro p hp
      exact payload p (List.mem_range.mp (List.mem_filter.mp hp).1)
    _ = _ := by
      simpa only [a, decide_eq_true_eq] using maskedRange N B positive v a
        (fun i hi hv => small i hi (of_decide_eq_true hv))

end DepthReduction.Uniform.TerminalSeedSerialize
