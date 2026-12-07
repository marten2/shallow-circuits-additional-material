module

public import DepthReduction.Uniform.ShorProductCoefficientStream

/-! # Indexed coefficient tapes and source-context candidate scans -/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductCandidateTape

open CircuitCode ShorProductGrid ShorProductReconstruct
open ShorProductCoefficientStream ShorProductExtensionPacking ShorProductExtensionFrames

def smallConstant (n : ℕ) : Query := .counter ⟨0, 4, .set 0 (.const n)⟩

theorem smallConstant_eval (n : ℕ) (t : Input) (i : ℕ) (h : n < 32) :
    (smallConstant n).eval t i = n := by
  change n % (t.length+2)^5 = n
  exact Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_left (show 2 ≤ t.length+2 by omega) 5))

private def fieldCount (count : Query) : Query :=
  .arithAt .add (smallConstant 2) (.arithAt .mul (smallConstant 2) count)

private def pairField (k : ℕ) (count precision prime coefficient : Query) : Query :=
  let slot := packedOffset k (fieldCount count).outputDegree
  let request := packedRequest k (fieldCount count).outputDegree
  let lane := Query.arithAt .sub slot (smallConstant 2)
  let row := Query.arithAt .div lane (smallConstant 2)
  let odd := Query.arithAt .mod lane (smallConstant 2)
  let rowRequest := packAddress count.outputDegree request row
  let before := fun n => Query.arithAt .less slot (smallConstant n)
  let entry := Query.arithAt .add
    (.arithAt .mul (.arithAt .sub (smallConstant 1) odd) (.reindex prime rowRequest))
    (.arithAt .mul odd (.reindex coefficient rowRequest))
  .arithAt .add
    (.arithAt .mul (before 1) (.arithAt .add (.reindex count request) (smallConstant 1)))
    (.arithAt .add (.arithAt .mul (.arithAt .sub (before 2) (before 1)) (.reindex precision request))
      (.arithAt .mul (.arithAt .sub (smallConstant 1) (before 2)) entry))

/-- Each row query receives the outer request followed by a row index,
packed with the degree of the row-count query. -/
@[no_expose] def pairTape (k : ℕ) (count precision width prime coefficient : Query) : Transducer :=
  indexedUnaryBank k (fieldCount count) width (pairField k count precision prime coefficient)

private theorem fieldCount_eval (count : Query) (t : Input) (r : ℕ) :
    (fieldCount count).eval t r = 2+2*count.eval t r := by
  change (smallConstant 2).eval t r + (smallConstant 2).eval t r*count.eval t r = _
  rw [smallConstant_eval _ _ _ (by decide)]

private theorem pairField_eval (k : ℕ) (count precision prime coefficient : Query)
    (t : Input) (r j : ℕ) (hr : r < (t.length+2)^k)
    (hj : j < 2+2*count.eval t r) :
    let row := addressOf t count.outputDegree r ((j-2)/2)
    (pairField k count precision prime coefficient).eval t
      (addressOf t (fieldCount count).outputDegree r j) =
      if j < 1 then count.eval t r+1 else if j < 2 then precision.eval t r
      else if (j-2)%2=0 then prime.eval t row else coefficient.eval t row := by
  let d := (fieldCount count).outputDegree
  let slot := packedOffset k d
  let request := packedRequest k d
  let lane := Query.arithAt .sub slot (smallConstant 2)
  let row := Query.arithAt .div lane (smallConstant 2)
  let odd := Query.arithAt .mod lane (smallConstant 2)
  let rowRequest := packAddress count.outputDegree request row
  let before := fun n => Query.arithAt .less slot (smallConstant n)
  let i := addressOf t d r j
  have jFit : j < (t.length+2)^d :=
    (hj.trans_eq (fieldCount_eval count t r).symm).trans ((fieldCount count).eval_lt t r)
  obtain ⟨req, off⟩ := packedSplit_eval k d t r j hr jFit
  have beforeEval (n : ℕ) (hn : n < 32) : (before n).eval t i = if j < n then 1 else 0 := by
    change (if slot.eval t i < (smallConstant n).eval t i then 1 else 0) = _
    rw [off, smallConstant_eval n t i hn]
  have laneEq : lane.eval t i = j-2 := by
    change slot.eval t i - (smallConstant 2).eval t i = _
    rw [off, smallConstant_eval _ _ _ (by decide)]
  have rowEq : row.eval t i = (j-2)/2 := by
    change lane.eval t i / (smallConstant 2).eval t i = _
    rw [laneEq, smallConstant_eval _ _ _ (by decide)]
  have oddEq : odd.eval t i = (j-2)%2 := by
    change lane.eval t i % (smallConstant 2).eval t i = _
    rw [laneEq, smallConstant_eval _ _ _ (by decide)]
  have addr : rowRequest.eval t i = addressOf t count.outputDegree r ((j-2)/2) := by
    rw [packAddress_eval, req, rowEq]
  change (before 1).eval t i * (count.eval t (request.eval t i)+(smallConstant 1).eval t i) +
    (((before 2).eval t i - (before 1).eval t i)*precision.eval t (request.eval t i) +
      ((smallConstant 1).eval t i-(before 2).eval t i)*
        (((smallConstant 1).eval t i-odd.eval t i)*prime.eval t (rowRequest.eval t i)+
          odd.eval t i*coefficient.eval t (rowRequest.eval t i))) = _
  rw [beforeEval 1 (by decide), beforeEval 2 (by decide), req, addr, oddEq,
    smallConstant_eval _ _ _ (by decide)]
  by_cases first : j < 1
  · simp [first, show j < 2 by omega]
  by_cases second : j < 2
  · simp [first, second]
  rcases Nat.mod_two_eq_zero_or_one (j-2) with h | h <;> simp [first, second, h]

private theorem twoSlots {α : Type} (F : ℕ → List α) (n : ℕ) :
    (List.range (2*n)).flatMap F =
      (List.range n).flatMap (fun i => F (2*i) ++ F (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [List.range_succ (n := n), List.flatMap_append]
    rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih, show List.range 2 = [0,1] by decide]
    simp

theorem pairTape_output (k : ℕ) (count precision width prime coefficient : Query)
    (t : Input) (r d : ℕ) (hr : r < (t.length+2)^k)
    {n : ℕ} (q u : Fin n → ℕ) (hc : count.eval t r = n) (hd : precision.eval t r = d)
    (headCount : n+1 < width.eval t r) (headPrecision : d < width.eval t r)
    (hq : ∀ i, prime.eval t (addressOf t count.outputDegree r i.val) = q i)
    (hu : ∀ i, coefficient.eval t (addressOf t count.outputDegree r i.val) = u i)
    (bounded : ∀ i, q i < width.eval t r ∧ u i < width.eval t r) :
    indexedOutput k (pairTape k count precision width prime coefficient) t r =
      coefficientTape d (coefficientRows q u) := by
  let a := fun j => (pairField k count precision prime coefficient).eval t
    (addressOf t (fieldCount count).outputDegree r j)
  have get (j : ℕ) (hj : j < 2+2*n) :=
    pairField_eval k count precision prime coefficient t r j hr (by rwa [hc])
  have small (j : ℕ) (hj : j < (fieldCount count).eval t r) : a j < width.eval t r := by
    rw [fieldCount_eval, hc] at hj
    rw [show a j = _ from get j hj, hc, hd]
    by_cases first : j < 1
    · simpa [first] using headCount
    by_cases second : j < 2
    · simpa [first, second] using headPrecision
    let i : Fin n := ⟨(j-2)/2, by omega⟩
    change (if j < 1 then n+1 else if j < 2 then d
      else if (j-2)%2=0 then prime.eval t (addressOf t count.outputDegree r i.val)
      else coefficient.eval t (addressOf t count.outputDegree r i.val)) < _
    rw [hq, hu]
    simp only [first, second, ite_false]
    split
    · exact (bounded i).1
    · exact (bounded i).2
  rw [pairTape, indexedUnaryBank_output _ _ _ _ _ _ hr (by omega) small, fieldCount_eval, hc]
  change Input.ofList ((List.range (2+2*n)).flatMap (putNat ∘ a)) = _
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  change Input.ofList ((List.range 2).flatMap (putNat ∘ a) ++
    (List.range (2*n)).flatMap (fun j => putNat (a (2+j)))) = _
  rw [twoSlots]
  have head0 : a 0 = n+1 := by simpa [a, hc] using get 0 (by omega)
  have head1 : a 1 = d := by simpa [a, hd] using get 1 (by omega)
  have rows :
      (List.range n).flatMap (fun i => putNat (a (2+2*i)) ++ putNat (a (2+(2*i+1)))) =
        (coefficientRows q u).flatMap pairBits := by
    have field0 (i : Fin n) : a (2+2*i.val) = q i := by
      rw [show a (2+2*i.val) = _ from get _ (by have hi := i.isLt; omega)]
      simpa only [show ¬ 2+2*i.val < 1 by omega, show ¬ 2+2*i.val < 2 by omega,
        ite_false, show (2+2*i.val-2)%2=0 by omega, ite_true, show (2+2*i.val-2)/2=i.val by omega]
        using hq i
    have field1 (i : Fin n) : a (2+(2*i.val+1)) = u i := by
      rw [show a (2+(2*i.val+1)) = _ from get _ (by have hi := i.isLt; omega)]
      simpa only [show ¬ 2+(2*i.val+1) < 1 by omega, show ¬ 2+(2*i.val+1) < 2 by omega,
        ite_false, show ¬ (2+(2*i.val+1)-2)%2=0 by omega, show (2+(2*i.val+1)-2)/2=i.val by omega]
        using hu i
    have zip :
        (List.range n).map (fun i => putNat (a (2+2*i)) ++ putNat (a (2+(2*i+1)))) =
          (coefficientRows q u).map pairBits := by
      apply List.ext_getElem
      · simp [coefficientRows]
      · intro j hj _
        let i : Fin n := ⟨j, by simpa using hj⟩
        simp only [List.getElem_map, List.getElem_range, coefficientRows, List.getElem_finRange]
        change _ = pairBits (q i,u i)
        rw [pairBits, field0 i, field1 i]
    exact congrArg List.flatten zip
  rw [rows, show List.range 2 = [0,1] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, Function.comp_apply, head0, head1, List.append_nil,
    coefficientTape, header, coefficientRows, List.length_map, List.length_finRange]

/-- Run the one-hot comparison scan with a bounded outer request on
the source. Each trial record is indexed by that request and a short
candidate, leaving the source tape intact. -/
@[no_expose] def contextualExtension (k d : ℕ) (count : Query) (left right : Transducer) : Query :=
  let frame := packFrames (k+d) left right
  let compare := Query.pullbackAt (k+d) compareFrame frame.lengthQuery frame.bitQuery
  let req := packedRequest k count.outputDegree
  let candidate := packedOffset k count.outputDegree
  .pullbackAt k scanMarks count (.reindex compare (packAddress d req candidate))

theorem contextualExtension_eval (k e : ℕ) (count : Query) (left right : Transducer)
    (t : Input) (r : ℕ) (hr : r < (t.length+2)^k)
    {s : ℕ} (q : Fin s → ℕ) (p d X : ℕ)
    (pair : Pairwise (fun i j => (extensionModuli q p i).Coprime (extensionModuli q p j)))
    (odd : ∀ i, extensionModuli q p i % 2 = 1)
    (precision : (s+1)*product (extensionModuli q p) < 2^d)
    (proper : 1 < p) (coprime : (product q).Coprime p) (range : X < product q)
    (pCount : count.eval t r = p)
    (l : ∀ c : Fin p, indexedOutput (k+e) left t (addressOf t e r c.val) =
      coefficientTape d (coefficientRows (extensionModuli q p)
        (coefficients (extensionModuli q p) pair (Fin.cases c.val (fun i => X%q i)))))
    (b : ∀ c : Fin p, indexedOutput (k+e) right t (addressOf t e r c.val) =
      coefficientTape d (coefficientRows (extensionModuli q p) (Fin.cases 1 (fun _ => 0)))) :
    (contextualExtension k e count left right).eval t r = X%p := by
  let frame := packFrames (k+e) left right
  let compare := Query.pullbackAt (k+e) compareFrame frame.lengthQuery frame.bitQuery
  let req := packedRequest k count.outputDegree
  let candidate := packedOffset k count.outputDegree
  let decisions := Query.reindex compare (packAddress e req candidate)
  let tape : Input := indexedOutput k ⟨count, decisions⟩ t r
  have size : tape.length = p := by
    change count.eval t (r%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt hr, pCount]
  let answer : Fin tape.length := ⟨X%p, by rw [size]; exact Nat.mod_lt _ (by omega)⟩
  have all (j : Fin tape.length) : tape.read j.val = decide (j = answer) := by
    let c : Fin p := ⟨j.val, size ▸ j.isLt⟩
    have fit : c.val < (t.length+2)^count.outputDegree :=
      c.isLt.trans (pCount ▸ count.eval_lt t r)
    obtain ⟨rr, cc⟩ := packedSplit_eval k count.outputDegree t r c.val hr fit
    have framed : indexedOutput (k+e) frame t (addressOf t e r c.val) = trialFrame q p d X pair c := by
      rw [packFrames_output, l c, b c, trialFrame, extensionBenchmark_coefficients q p proper pair]
    rw [Input.read, dite_eq_left j.isLt]
    change (compare.eval t ((packAddress e req candidate).eval t
      (Query.requestAddress k count.outputDegree t.length r c.val))).testBit 0 = _
    rw [show Query.requestAddress k count.outputDegree t.length r c.val =
      addressOf t count.outputDegree r c.val by simp [Query.requestAddress, addressOf, Nat.mod_eq_of_lt hr],
      packAddress_eval, rr, cc]
    change (compareFrame.eval (indexedOutput (k+e) frame t (addressOf t e r c.val)) 0).testBit 0 = _
    rw [framed]
    have tested : (compareFrame.eval (trialFrame q p d X pair c) 0).testBit 0 =
        decide (c.val = X%p) := by
      unfold compareFrame trialFrame
      exact ShorProductGridCompare.compareExtension_eval q p d X c pair odd precision proper coprime range
        (arm false) (arm true) _ (arm_output _ _ false) (arm_output _ _ true)
    have eq : c.val = X%p ↔ j = answer := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [tested, eq]
  change scanMarks.eval tape 0 = _
  exact scanMarks_eval tape answer all

/-- Change the bounded request of a producer while preserving the local
position within its emitted tape. -/
def reindexTape (k : ℕ) (m : Transducer) (index : Query) : Transducer :=
  let d := m.lengthQuery.outputDegree
  ⟨.reindex m.lengthQuery index,
    .reindex m.bitQuery (packAddress d (.reindex index (packedRequest k d)) (packedOffset k d))⟩

theorem reindexTape_output (k l : ℕ) (m : Transducer) (index : Query) (t : Input) (r j : ℕ)
    (hr : r < (t.length+2)^k) (hj : j < (t.length+2)^l) (same : index.eval t r = j) :
    indexedOutput k (reindexTape k m index) t r = indexedOutput l m t j := by
  let a := indexedOutput k (reindexTape k m index) t r
  let b := indexedOutput l m t j
  let d := m.lengthQuery.outputDegree
  have len : a.length = b.length := by
    change m.lengthQuery.eval t (index.eval t (r%(t.length+2)^k)) =
      m.lengthQuery.eval t (j%(t.length+2)^l)
    rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hj, same]
  apply Input.eq_of_read len
  intro i
  by_cases hi : i < b.length
  · have ai : i < a.length := by rwa [len]
    have fits : i < (t.length+2)^d := hi.trans (m.lengthQuery.eval_lt _ _)
    rw [Input.read, dite_eq_left ai, Input.read, dite_eq_left hi]
    change (m.bitQuery.eval t ((packAddress d (.reindex index (packedRequest k d)) (packedOffset k d)).eval t
      (Query.requestAddress k d t.length r i))).testBit 0 =
      (m.bitQuery.eval t (Query.requestAddress l d t.length j i)).testBit 0
    rw [show Query.requestAddress k d t.length r i = addressOf t d r i by
          simp [Query.requestAddress, addressOf, Nat.mod_eq_of_lt hr],
        show Query.requestAddress l d t.length j i = addressOf t d j i by
          simp [Query.requestAddress, addressOf, Nat.mod_eq_of_lt hj],
        packAddress_eval]
    obtain ⟨rq, off⟩ := packedSplit_eval k d t r i hr fits
    change (m.bitQuery.eval t (addressOf t d (index.eval t
      ((packedRequest k d).eval t (addressOf t d r i)))
      ((packedOffset k d).eval t (addressOf t d r i)))).testBit 0 = _
    rw [rq, off, same]
  · rw [Input.read, dite_eq_right (by rwa [len]), Input.read, dite_eq_right hi]

end DepthReduction.Uniform.ShorProductCandidateTape
