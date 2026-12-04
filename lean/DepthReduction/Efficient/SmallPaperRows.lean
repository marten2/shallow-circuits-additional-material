module

public import DepthReduction.Efficient.FactoryRowPlacement
public import DepthReduction.Efficient.SmallPaperSeed
public import DepthReduction.Efficient.FactoryTranspose
public import DepthReduction.LinearWriteFast

/-! # Truth tables for the small paper resource

The physical coordinates record the Bell controls, the nonpivot binary
positions, and one pivot bit. The codec's seed can be reset with a linear
read from the site. The truth tables use at most seven input bits.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.SmallPaper

open Circuit Bank CoherentWrite ResourceEncoding
open Catalyst SignResource Encoding SiteCompiler
open Schedule Schedule.Rows
open Pairing.PreparationUndo

noncomputable section

abbrev Seed (k : ℕ) := SignResource.SeedBit k
abbrev Site (k : ℕ) := SignResource.Physical k

noncomputable abbrev readRows := SmallPaperSeed.readRows

theorem linear_read (k : ℕ) (i : Seed k) (m : List (Site k)) (h : m ∈ readRows k i) : m.length = 1 :=
  SmallPaperSeed.readRows_monomial k i m h

structure Coordinates (k : ℕ) where
  order : (Seed k → Bool) ≃ (Seed k → Bool)
  read_eq : ∀ x, values (readRows k) (SignResource.load k x) = order x
  zero : order (fun _ => false) = (fun _ => false)

def paperCoordinates (k : ℕ) : Coordinates k where
  order := SmallPaperSeed.equiv k
  read_eq := SmallPaperSeed.readRows_exact k
  zero := SmallPaperSeed.transform_zero k

variable {k : ℕ} (c : Coordinates k)

def encode (s : Seed k → Bool) : Site k → Bool := SignResource.load k (c.order.symm s)

def signBit (s : Seed k → Bool) : Bool := c.order.symm s (.inr (.inl ()))

theorem read_inverse (s : Seed k → Bool) : values (readRows k) (encode c s) = s := by
  rw [encode, c.read_eq, Equiv.apply_symm_apply]

theorem sign_zero : signBit c (fun _ => false) = false := by
  unfold signBit
  rw [← c.zero, Equiv.symm_apply_apply]

def phaseRow : Poly (Seed k) := rows (fun s : Seed k → Bool => fun _ : Unit => signBit c s) ()

def writeRows : Site k → Poly (Seed k) := rows (encode c)

theorem phase_row_exact (s : Seed k → Bool) : eval (phaseRow c) s = signBit c s :=
  congrFun (rows_correct (fun z : Seed k → Bool => fun _ : Unit => signBit c z) s) ()

theorem write_rows_exact (s : Seed k → Bool) (j : Site k) : eval (writeRows c j) s = encode c s j :=
  congrFun (rows_correct (encode c) s) j

def phaseTables : List (Poly (Seed k)) := List.replicate 4 (phaseRow c)

def phaseForests : Polys (Seed k) := phasePolys (phaseTables c)

def columns (k : ℕ) : List (Site k) := Finset.univ.toList

def writeForests : Polys (Seed k) := ((columns k).map (writeRows c)).map ofPoly

private theorem all_false {X : Type} (t : AndTree X) : t.all (fun _ => false) = false := by
  induction t with
  | leaf x => rfl
  | node l r hl hr => simp [AndTree.all, hl, hr]

private theorem value_false {X : Type} (ts : Trees X) : value (fun _ => false) ts = false := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [value, Junction.parity, all_false] using ih

theorem phase_weight (s : Seed k → Bool) : eighthRoot ^ power s (phaseForests c) = Slots.phase (signBit c s) := by
  have hb := ofPoly_value (fun _ => false) (phaseRow c)
  rw [value_false, Bool.xor_false, phase_row_exact, sign_zero] at hb
  have constant : phaseConstant (phaseTables c) = 0 := by
    simp [phaseConstant, phaseTables, hb]
  have h := phasePolys_power s (phaseTables c)
  rw [constant, pow_zero, one_mul] at h
  change eighthRoot ^ power s (phaseForests c) = _ at h
  rw [h]
  cases hs : signBit c s <;> simp [phaseTables, phase_row_exact, hs, root_four, Slots.phase]

private theorem seed_count (k : ℕ) (hk : k ≤ 1) : Fintype.card (Seed k) ≤ 7 := by
  have emp (m : ℕ) : maskPositions m (emptyMask m) = [] := by
    induction m with
    | zero => rfl
    | succ m ih => simp [emptyMask, maskPositions, ih]
  have live := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : SignResource.Rows k → BitMask (k+1)) Subtype.val_injective (by
      intro h
      obtain ⟨m,hm⟩ := h (emptyMask (k+1))
      exact m.property (by rw [hm,emp]))
  rw [mask_card] at live
  change Fintype.card (SignResource.Rows k) < 2^(k+1) at live
  have nonpivot := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : {i : SignResource.Rows k // i ≠ pivotMask k} → SignResource.Rows k) Subtype.val_injective (by
      intro h
      obtain ⟨m,hm⟩ := h (pivotMask k)
      exact m.property hm)
  have masks : 2^(k+1) ≤ 4 := Nat.pow_le_pow_right (by decide) (by omega : k+1 ≤ 2)
  have small : Fintype.card {i : SignResource.Rows k // i ≠ pivotMask k} ≤ 2 := by omega
  change Fintype.card (SignResource.SeedBit k) ≤ 7
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  have top : k+1 ≤ 2 := by omega
  exact Nat.add_le_add top (Nat.add_le_add_left (Nat.mul_le_mul small top) 1)

theorem height_three (hk : k ≤ 1) : ∀ ts ∈ phaseForests c ++ writeForests c, ∀ t ∈ ts, t.height ≤ 3 := by
  have cap : Fintype.card (Seed k) ≤ 2^3 := (seed_count k hk).trans (by decide)
  intro ts h
  rcases List.mem_append.mp h with hp|hw
  · apply phasePolys_height _ _ _ _ hp
    intro p hp
    have eq := List.eq_of_mem_replicate hp
    rw [eq]
    exact degree_mono (rows_degree _ _) cap
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact ofPoly_height _ _ (degree_mono (rows_degree _ _) cap)

/-- Reindex the original paper sum by the physical seed order. -/
theorem state_sum : SignResource.state k =
    ∑ s : Seed k → Bool,
      (Slots.scale ^ Fintype.card (Seed k) * Slots.phase (signBit c s)) • NativeBank.basis (encode c s) := by
  classical
  funext y
  rw [SignResource.state, ← Equiv.sum_comp c.order.symm]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NativeBank.basis, encode, signBit, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

theorem paper_real (k : ℕ) : conjKet (SignResource.state k) = SignResource.state k := by
  classical
  funext y
  simp only [conjKet, SignResource.state, star_sum]
  apply Finset.sum_congr rfl
  intro x _
  split <;> cases x (.inr (.inl ())) <;> simp [Slots.phase, Slots.scale]

end
end DepthReduction.Efficient.Factory.SmallPaper
