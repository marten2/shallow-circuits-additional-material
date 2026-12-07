module

public import DepthReduction.Uniform.TerminalSeedBank
public import DepthReduction.Uniform.SerializedSeedFrame
public import DepthReduction.Uniform.TerminalNameFlatten

/-! # Record order for the ordinary relayed seed

Every coordinate has one native source term and up to two transferred
frames of six terms each. Crossing those slots with the nine phase slots
gives a bounded grid in the physical bank's monomial order. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedSerialize

open Seed Bank

/-- Source term, followed by two fixed groups of six previous-frame
slots. The groups may contain empty candidate slots. -/
def leftSlot {n : ℕ} (l : Seed.Layer n) (j : ℕ) (i : Coord n)
    (prev : Coord n → Poly (Wire n)) (k : ℕ) : Option (List (Wire n)) :=
  if k = 0 then some [.source j i] else
    (l.transfer i)[(k-1)/6]?.bind (fun c => (prev c)[(k-1)%6]?)

def termSlot {n : ℕ} (l : Seed.Layer n) (j : ℕ) (i : Coord n)
    (prev : Coord n → Poly (Wire n)) (s : ℕ) : Option (List (Wire n)) :=
  (leftSlot l j i prev (s/9)).bind (fun a => (Seed.phase l j i)[s%9]?.map (a ++ ·))

theorem filterMap_range_getElem {α : Type} (xs : List α) (N : ℕ) (fits : xs.length ≤ N) :
    (List.range N).filterMap (fun k => xs[k]?) = xs := by
  induction N generalizing xs with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)]
  | succ N ih =>
    by_cases h : xs.length ≤ N
    · rw [List.range_succ, List.filterMap_append, ih xs h]
      simp [List.getElem?_eq_none h]
    · have hl : xs.length = N+1 := by omega
      have hm : N < xs.length := by omega
      obtain ⟨a, ha, he⟩ := List.drop_eq_getElem_cons hm, List.take_append_drop N xs,
        List.length_take (l := xs) (i := N)
      have hend : xs.drop (N+1) = [] := List.drop_eq_nil_of_le (by omega)
      have htake : (xs.take N).length ≤ N := by simp
      have agree : (List.range N).filterMap (fun k => xs[k]?) = xs.take N := by
        rw [← ih (xs.take N) htake]
        apply List.filterMap_congr
        intro k hk
        have hk' : k < N := List.mem_range.mp hk
        simp [hk']
      rw [List.range_succ, List.filterMap_append, agree]
      rw [a, hend] at ha
      simpa [List.getElem?_eq_getElem hm] using ha

theorem filterMap_grouped {α : Type} (N B : ℕ) (hb : 0 < B)
    (f : ℕ → ℕ → Option α) :
    (List.range (N*B)).filterMap (fun k => f (k/B) (k%B)) =
      (List.range N).flatMap (fun j => (List.range B).filterMap (f j)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, List.range_add, List.filterMap_append, ih,
      List.range_succ, List.flatMap_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_map]
    apply List.filterMap_congr
    intro k hk
    have hk' := List.mem_range.mp hk
    rw [Function.comp_apply, Nat.mul_comm N B, Nat.add_comm _ k,
      Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hk',
      Nat.zero_add, Nat.mod_eq_of_lt hk']

private theorem frameSlot_present {α β : Type} (xs : List α) (N : ℕ)
    (size : xs.length ≤ N) (f : α → List β) :
    (List.range N).flatMap (fun k => (xs[k]?.map f).getD []) = xs.flatMap f := by
  calc
    _ = ((List.range N).filterMap fun k => xs[k]?).flatMap f := by
      induction List.range N with
      | nil => rfl
      | cons k ks ih =>
        simp only [List.flatMap_cons]
        cases hk : xs[k]? <;> simp [hk, ih]
    _ = _ := congrArg (List.flatMap f) (filterMap_range_getElem xs N size)

private theorem leftSlot_exact {n : ℕ} (l : Seed.Layer n) (j : ℕ) (i : Coord n)
    (prev : Coord n → Poly (Wire n)) (transfer : (l.transfer i).length ≤ 2)
    (frame : ∀ c, (prev c).length ≤ 6) :
    (List.range 13).filterMap (leftSlot l j i prev) =
      lit (.source j i) ++ sum ((l.transfer i).map prev) := by
  rw [show List.range 13 = 0 :: (List.range 12).map (·+1) by decide]
  simp only [leftSlot, List.filterMap_cons, ite_true, List.filterMap_map, Function.comp_def,
    Nat.add_sub_cancel]
  change [.source j i] :: (List.range (2*6)).filterMap
    (fun k => (l.transfer i)[k/6]?.bind (fun c => (prev c)[k%6]?)) = _
  rw [filterMap_grouped 2 6 (by decide) (fun k r =>
    (l.transfer i)[k]?.bind fun c => (prev c)[r]?)]
  simp only [lit, List.singleton_append, List.cons.injEq, true_and, sum, ← List.flatMap_def]
  rw [← frameSlot_present (l.transfer i) 2 transfer prev]
  apply List.flatMap_congr
  intro k _
  cases h : (l.transfer i)[k]? with
  | none => simp
  | some c => simpa [h] using filterMap_range_getElem (prev c) 6 (frame c)

private theorem phase_length_le {n : ℕ} (l : Seed.Layer n) (j : ℕ) (i : Coord n) :
    (Seed.phase l j i).length ≤ 9 := by
  obtain ⟨q,a⟩ := i
  rw [SerializedSeedPhase.phase_length]
  split <;> decide

/-- The grid yields exactly the original order, including multiplicities.
Unused transfer/phase slots are absent and do not introduce zero terms. -/
theorem termSlots_exact {n : ℕ} (l : Seed.Layer n) (j : ℕ) (i : Coord n)
    (prev : Coord n → Poly (Wire n)) (transfer : (l.transfer i).length ≤ 2)
    (frame : ∀ c, (prev c).length ≤ 6) :
    (List.range 117).filterMap (termSlot l j i prev) =
      mul (lit (.source j i) ++ sum ((l.transfer i).map prev)) (Seed.phase l j i) := by
  unfold termSlot
  change (List.range (13*9)).filterMap
    (fun k => (leftSlot l j i prev (k/9)).bind
      (fun a => (Seed.phase l j i)[k%9]?.map (a ++ ·))) = _
  rw [filterMap_grouped 13 9 (by decide) (fun k s =>
    (leftSlot l j i prev k).bind fun a => (Seed.phase l j i)[s]?.map (a ++ ·))]
  unfold mul
  rw [← leftSlot_exact l j i prev transfer frame]
  have helper (ks : List ℕ) :
      ks.flatMap (fun r => (List.range 9).filterMap (fun s =>
          (leftSlot l j i prev r).bind (fun a => (Seed.phase l j i)[s]?.map (a ++ ·)))) =
        (ks.filterMap (leftSlot l j i prev)).flatMap
          (fun a => (Seed.phase l j i).map (a ++ ·)) := by
    induction ks with
    | nil => rfl
    | cons r rs ih =>
      cases h : leftSlot l j i prev r with
      | none => simp [h, ih]
      | some a =>
        have exactRow := filterMap_range_getElem
          ((Seed.phase l j i).map (a ++ ·)) 9
          (by simpa using phase_length_le l j i)
        simp only [List.getElem?_map] at exactRow
        simp [h, ih, exactRow]
  exact helper _

end DepthReduction.Uniform.TerminalSeedSerialize
