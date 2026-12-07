module

public import DepthReduction.Uniform.NativePhysicalTransferRows
public import DepthReduction.Uniform.TerminalSeedSerializeSchedule

/-! # Exact seed grid with a variable transfer bound

A complete grid uses six slots per target coordinate. Inactive slots do
not create new occurrences, and the original occurrence order is kept. -/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedGrid

open Seed Bank TerminalSeedSerialize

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
    (prev : Coord n → Poly (Wire n)) (cap : ℕ) (transfer : (l.transfer i).length ≤ cap)
    (frame : ∀ c, (prev c).length ≤ 6) :
    (List.range (cap*6+1)).filterMap (leftSlot l j i prev) =
      lit (.source j i) ++ sum ((l.transfer i).map prev) := by
  rw [List.range_succ_eq_map]
  simp only [leftSlot, List.filterMap_cons, ite_true, List.filterMap_map, Function.comp_def,
    Nat.add_sub_cancel]
  change [.source j i] :: (List.range (cap*6)).filterMap
    (fun k => (l.transfer i)[k/6]?.bind (fun c => (prev c)[k%6]?)) = _
  rw [filterMap_grouped cap 6 (by decide) (fun k r =>
    (l.transfer i)[k]?.bind fun c => (prev c)[r]?)]
  simp only [lit, List.singleton_append, List.cons.injEq, true_and, sum, ← List.flatMap_def]
  rw [← frameSlot_present (l.transfer i) cap transfer prev]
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
theorem nativeTermSlots_exact {n : ℕ} (l : Seed.Layer n) (j : ℕ) (i : Coord n)
    (prev : Coord n → Poly (Wire n)) (cap : ℕ) (transfer : (l.transfer i).length ≤ cap)
    (frame : ∀ c, (prev c).length ≤ 6) :
    (List.range ((cap*6+1)*9)).filterMap (termSlot l j i prev) =
      mul (lit (.source j i) ++ sum ((l.transfer i).map prev)) (Seed.phase l j i) := by
  unfold termSlot
  change (List.range ((cap*6+1)*9)).filterMap
    (fun k => (leftSlot l j i prev (k/9)).bind
      (fun a => (Seed.phase l j i)[k%9]?.map (a ++ ·))) = _
  rw [filterMap_grouped (cap*6+1) 9 (by decide) (fun k s =>
    (leftSlot l j i prev k).bind fun a => (Seed.phase l j i)[s]?.map (a ++ ·))]
  unfold mul
  rw [← leftSlot_exact l j i prev cap transfer frame]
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



end DepthReduction.Uniform.NativeSeedGrid
