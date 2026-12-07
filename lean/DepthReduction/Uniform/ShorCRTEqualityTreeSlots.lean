module

public import DepthReduction.Uniform.ShorCRTEqualityTreeQuery
public import DepthReduction.Uniform.ShorResidueGateRow

/-! # The gate-to-field offsets of the ten comparator Toffoli clocks -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityTreeSlots

open Circuit CircuitCode ShorCountTree ShorIntervalTreeClock ShorCRTEqualityTreeQuery

/-- The gate-wise field lengths inside each native Toffoli clock. -/
def lengths : List (List ℕ) :=
  [[2,3],[2,3],[5],[2,2,2],[2,3],[2,3],[2,3],[2,3],[2,2,2],[2]]

def rowWidths (k : ℕ) : List ℕ := lengths[k]?.getD []

def fieldOffset (k g : ℕ) : ℕ := ((rowWidths k).take g).sum

theorem rowWidths_length (k : ℕ) (hk : k < toffoliDepth) :
    (rowWidths k).length = siteClockGateCount k := by
  change k<10 at hk
  interval_cases k <;> rfl

theorem siteClockGateCount_pos (k : ℕ) (hk : k < toffoliDepth) :
    0 < siteClockGateCount k := by
  change k<10 at hk
  interval_cases k <;> decide

theorem rowWidths_correct (a b t k : ℕ) (hk : k < toffoliDepth) :
    (((toffoliCode a b t)[k]?.getD []).map (List.length ∘ nativeGateFields)) = rowWidths k := by
  change k<10 at hk
  interval_cases k <;> rfl

theorem flatFields_correct (a b t k : ℕ) (hk : k < toffoliDepth) :
    ((toffoliCode a b t)[k]?.getD []).flatMap nativeGateFields = (gateFields a b t)[k]?.getD [] := by
  change k<10 at hk
  interval_cases k <;> rfl

private theorem listField {α β : Type*} (xs : List α) (f : α → List β) (g j : ℕ)
    (hg : g < xs.length) (hj : j < (f xs[g]).length) :
    (xs.flatMap f)[(((xs.map (List.length ∘ f)).take g).sum)+j]? = (f xs[g])[j]? := by
  induction xs generalizing g with
  | nil => simp at hg
  | cons x xs ih =>
    cases g with
    | zero =>
      simp only [List.flatMap_cons,List.take_zero,List.sum_nil,Nat.zero_add,List.getElem_cons_zero]
      change j < (f x).length at hj
      rw [List.getElem?_append_left hj]
    | succ g =>
      have h : g < xs.length := by simpa using hg
      rw [List.map_cons,List.take_succ_cons,List.sum_cons,Function.comp_apply,List.flatMap_cons,
        List.getElem?_append_right (by omega)]
      rw [show (f x).length + ((List.map (List.length ∘ f) xs).take g).sum + j - (f x).length =
        ((List.map (List.length ∘ f) xs).take g).sum + j by omega]
      exact ih g h hj

/-- The field query's flat clock tape and the native gate scanner's field
list agree at the exact gate-relative position. -/
theorem fieldOffset_correct (a b t k : ℕ) (hk : k < toffoliDepth)
    (g : Fin (((toffoliCode a b t)[k]?.getD []).length))
    (j : Fin ((nativeGateFields (((toffoliCode a b t)[k]?.getD [])[g.val])).length)) :
    (((gateFields a b t)[k]?.getD [])[fieldOffset k g.val+j.val]?).getD 0 =
      (nativeGateFields (((toffoliCode a b t)[k]?.getD [])[g.val]))[j.val] := by
  let row := (toffoliCode a b t)[k]?.getD []
  have h := listField row nativeGateFields g.val j.val g.isLt j.isLt
  rw [rowWidths_correct a b t k hk,flatFields_correct a b t k hk] at h
  change (((gateFields a b t)[k]?.getD [])[fieldOffset k g.val+j.val]?).getD 0 =
    (nativeGateFields row[g.val])[j.val]
  rw [fieldOffset,h,List.getElem?_eq_getElem j.isLt]
  rfl

open ShorCRTEqualityTreeCode (rowCode clockCode rowCode_length clockAddress)

/-- Index a row in the concatenation of uniformly sized nested rows. -/
private theorem rectElem {α β} (xs : List α) (f : α → List β) (L r j : ℕ)
    (len : ∀ a ∈ xs, (f a).length = L) (rr : r < xs.length) (jr : j<L) :
    (xs.flatMap f)[r*L+j]? = (f xs[r])[j]? := by
  induction xs generalizing r with
  | nil => simp at rr
  | cons a xs ih =>
    cases r with
    | zero =>
      simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [len a (by simp)]; exact jr)]
    | succ r =>
      have h : r < xs.length := by simpa using rr
      rw [List.flatMap_cons,Nat.succ_mul,List.getElem?_append_right (by rw [len a (by simp)]; omega),
        len a (by simp),show r*L+L+j-L = r*L+j by omega]
      exact ih r (fun x hx => len x (by simp [hx])) h

/-- The gate number obtained by row-major splitting is its actual position
in the checked, parallel source Toffoli clock. -/
theorem clockCode_get (n d p k : ℕ) (r : Fin (2^n)) (s : Fin (2^p))
    (g : Fin (siteClockGateCount k)) :
    (clockCode n d p k)[r.val*(2^p*siteClockGateCount k)+s.val*siteClockGateCount k+g.val]? =
      ((toffoliCode (clockAddress n d p r.val s.val 0) (clockAddress n d p r.val s.val 1)
        (clockAddress n d p r.val s.val 2))[k]?.getD [])[g.val]? := by
  let c := siteClockGateCount k
  let gid := s.val*c+g.val
  have fit : gid < 2^p*c := by
    have a := Nat.mul_le_mul_right c (Nat.succ_le_of_lt s.isLt)
    rw [Nat.succ_mul] at a
    exact (Nat.add_lt_add_left g.isLt _).trans_le a
  rw [Nat.add_assoc]
  change (clockCode n d p k)[r.val*(2^p*c)+gid]? = _
  unfold clockCode
  have ri : r.val < (List.finRange (2^n)).length := by simpa using r.isLt
  rw [rectElem (List.finRange (2^n)) (fun v => rowCode n d p v.val k) (2^p*c) r.val gid
    (fun v _ => rowCode_length n d p v.val k) ri fit]
  simp only [List.getElem_finRange]
  change (rowCode n d p r.val k)[gid]? = _
  unfold rowCode
  rw [rectElem (List.range (2^p)) _ c s.val g.val
    (fun _ _ => toffoliCode_clock_length _ _ _ _) (by simpa using s.isLt) g.isLt]
  simp

end DepthReduction.Uniform.ShorCRTEqualityTreeSlots
