module

public import DepthReduction.SignResource

/-! # Reflected coordinates for the paper catalyst

The reflected nonpivot positions can be independent binary coordinates.
At the pivot, the highest bit carries the single remaining sector bit.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.SmallPaperSeed

open Circuit Catalyst Encoding SignResource SiteCompiler

private theorem binary_testBit (w : ℕ) (q : ZMod (2^w)) (j : Fin w) :
    binary w q j = q.val.testBit j.val := by
  have value (n : ℕ) [NeZero n] (z : ZMod n) : ((ZMod.finEquiv n).symm z).val = z.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  unfold binary
  change ((ZMod.finEquiv (2^w)).symm q).val.testBit j.val = _
  rw [value]

/-- The highest binary bit of a physical one-hot column. -/
noncomputable def high (k : ℕ) (q : Position k) : Bool := binary (k+1) q (Fin.last k)

theorem high_add_half (k : ℕ) (q : Position k) : high k (q + half k) = !(high k q) := by
  have lt : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  have vh : (half k).val = 2^k := by
    rw [show half k = ((2^k : ℕ) : Position k) by simp [half], ZMod.val_natCast, Nat.mod_eq_of_lt lt]
  simp only [high, binary_testBit, Fin.val_last, ZMod.val_add, vh, Nat.testBit_mod_two_pow,
    Nat.lt_succ_self, decide_true, Bool.true_and]
  simpa only [Nat.add_comm] using Nat.testBit_two_pow_add_eq q.val k

private theorem half_neg (k : ℕ) : -(half k) = half k := by
  have h : half k + half k = 0 := by
    change (2 : Position k)^k + (2 : Position k)^k = 0
    rw [← two_mul, ← pow_succ']
    exact_mod_cast ZMod.natCast_self (2^(k+1))
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- Reflection preserves translation by half the residue ring. -/
theorem reflection_add_half (k : ℕ) (x : Fin (k+1) → Bool) (i : Rows k) (q : Position k) :
    reflection k x i (q + half k) = reflection k x i q + half k := by
  unfold reflection
  rcases controlWord (k+1) x false false i.val with ⟨p,b⟩
  cases b
  · rfl
  · change Catalyst.A p (q + half k) = Catalyst.A p q + half k
    simp only [Catalyst.A, sub_eq_add_neg, neg_add_rev, half_neg]
    ac_rfl

private theorem high_reflection_sector (k : ℕ) (x : Fin (k+1) → Bool) (i : Rows k)
    (r : Position k) (b : Bool) :
    high k (reflection k x i (sector k b - r)) = xor b (high k (reflection k x i (-r))) := by
  cases b
  · simp [sector]
  · rw [show sector k true - r = -r + half k by simp [sector, sub_eq_add_neg, add_comm],
      reflection_add_half, high_add_half]
    simp

/-- Keep the Bell bits and use binary coordinates of the reflected rows. The
nonpivot rows use all position bits and the pivot uses only its highest bit. -/
noncomputable def transform (k : ℕ) (s : SeedBit k → Bool) : SeedBit k → Bool
  | .inl a => s (.inl a)
  | .inr (.inl _) =>
    high k (reflection k (s ∘ Sum.inl) (pivotMask k) (positions (pivotMask k) k (s ∘ Sum.inr) (pivotMask k)))
  | .inr (.inr (i,j)) =>
    binary (k+1) (reflection k (s ∘ Sum.inl) i.val (positions (pivotMask k) k (s ∘ Sum.inr) i.val)) j

theorem transform_injective (k : ℕ) : Function.Injective (transform k) := by
  intro s t e
  have bell : s ∘ Sum.inl = t ∘ Sum.inl := funext fun a => congrFun e (.inl a)
  have free : freeRow (pivotMask k) k (s ∘ Sum.inr) = freeRow (pivotMask k) k (t ∘ Sum.inr) := by
    funext i
    apply (reflect_twice k (t ∘ Sum.inl) i.val).injective
    apply (binary (k+1)).injective
    funext j
    have h := congrFun e (.inr (.inr (i,j)))
    change binary (k+1)
        (reflection k (s ∘ Sum.inl) i.val (positions (pivotMask k) k (s ∘ Sum.inr) i.val)) j =
      binary (k+1) (reflection k (t ∘ Sum.inl) i.val (positions (pivotMask k) k (t ∘ Sum.inr) i.val)) j at h
    simpa only [bell, positions, dite_eq_right i.property] using h
  have sectorBit : s (.inr (.inl ())) = t (.inr (.inl ())) := by
    have h := congrFun e (.inr (.inl ()))
    change high k (reflection k (s ∘ Sum.inl) (pivotMask k) (positions (pivotMask k) k (s ∘ Sum.inr) (pivotMask k))) =
      high k (reflection k (t ∘ Sum.inl) (pivotMask k) (positions (pivotMask k) k (t ∘ Sum.inr) (pivotMask k))) at h
    have pivot (u : SeedBit k → Bool) :
        positions (pivotMask k) k (u ∘ Sum.inr) (pivotMask k) =
          sector k (u (.inr (.inl ()))) - ∑ r, freeRow (pivotMask k) k (u ∘ Sum.inr) r := by
      simp [positions]
    rw [bell, pivot s, pivot t, free, high_reflection_sector, high_reflection_sector] at h
    exact Bool.xor_left_inj.mp h
  funext i
  rcases i with a | (_ | ⟨i,j⟩)
  · exact congrFun bell a
  · exact sectorBit
  · have h := congrFun free i
    change (binary (k+1)).symm (fun m => s (.inr (.inr (i,m)))) =
      (binary (k+1)).symm (fun m => t (.inr (.inr (i,m)))) at h
    exact congrFun ((binary (k+1)).symm.injective h) j

/-- Both sets of independent bits have the same finite wire type. -/
noncomputable def equiv (k : ℕ) : (SeedBit k → Bool) ≃ (SeedBit k → Bool) :=
  Equiv.ofBijective (transform k) (transform_injective k).bijective_of_finite

@[simp] theorem equiv_apply (k : ℕ) (s : SeedBit k → Bool) : equiv k s = transform k s := rfl

private theorem binary_zero (w : ℕ) : binary w 0 = fun _ => false := by
  funext j
  simp [binary_testBit]

private theorem positions_zero (k : ℕ) : positions (pivotMask k) k (fun _ => false) = fun _ => 0 := by
  have free : freeRow (pivotMask k) k (fun _ => false) = fun _ => 0 := by
    funext i
    change (binary (k+1)).symm (fun _ => false) = 0
    rw [← binary_zero (k+1), Equiv.symm_apply_apply]
  funext i
  by_cases h : i = pivotMask k <;> simp [positions, h, sector, free]

private theorem control_zero (m : ℕ) (b p : Bool) (mask : BitMask m) :
    (controlWord m (fun _ => false) p b mask).2 = b := by
  induction m generalizing b p with
  | zero => rfl
  | succ m ih =>
    obtain ⟨a,mask⟩ := mask
    cases a <;> simp [controlWord, Function.comp_def, ih]

private theorem reflection_zero (k : ℕ) (i : Rows k) :
    reflection k (fun _ => false) i 0 = 0 := by
  unfold reflection
  have h := control_zero (k+1) false false i.val
  rcases eq : controlWord (k+1) (fun _ => false) false false i.val with ⟨p,b⟩
  rw [eq] at h
  change b = false at h
  subst b
  rfl

@[simp] theorem transform_zero (k : ℕ) : transform k (fun _ => false) = fun _ => false := by
  funext i
  rcases i with a | (_ | ⟨i,j⟩)
  · rfl
  · change high k (reflection k (fun _ => false) (pivotMask k)
      (positions (pivotMask k) k (fun _ => false) (pivotMask k))) = false
    rw [positions_zero, reflection_zero]
    simp [high, binary_zero]
  · change binary (k+1) (reflection k (fun _ => false) i.val
      (positions (pivotMask k) k (fun _ => false) i.val)) j = false
    rw [positions_zero, reflection_zero, binary_zero]

@[simp] theorem equiv_symm_zero (k : ℕ) : (equiv k).symm (fun _ => false) = fun _ => false := by
  apply (equiv k).injective
  rw [Equiv.apply_symm_apply, equiv_apply, transform_zero]

/-- The physical one-hot coordinates needed to recover the new seed. -/
def gatherIndex (k : ℕ) : SeedBit k → Compact k
  | .inl a => .inl a
  | .inr (.inl _) => .inr (pivotMask k, Fin.last k)
  | .inr (.inr (i,j)) => .inr (i.val,j)

/-- Gather the Bell positions, the nonpivot rows, and the highest pivot bit. -/
noncomputable def readRows (k : ℕ) (i : SeedBit k) : Bank.Poly (Physical k) :=
  gatherRows k (gatherIndex k i)

theorem readRows_degree (k : ℕ) (i : SeedBit k) : Bank.degreeLE (readRows k i) 1 :=
  gatherRows_degree k (gatherIndex k i)

theorem readRows_monomial (k : ℕ) (i : SeedBit k) (m : List (Physical k))
    (hm : m ∈ readRows k i) : m.length = 1 := by
  unfold readRows at hm
  generalize gatherIndex k i = q at hm
  rcases q with a | ⟨r,j⟩
  · simp [gatherRows, Bank.lit] at hm
    subst m
    rfl
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    rfl

theorem readRows_exact (k : ℕ) (s : SeedBit k → Bool) :
    CoherentWrite.values (readRows k) (load k s) = transform k s := by
  have e := gatherRows_exact k (s ∘ Sum.inl) (fun i =>
    reflection k (s ∘ Sum.inl) i (positions (pivotMask k) k (s ∘ Sum.inr) i))
  funext i
  have h := congrFun e (gatherIndex k i)
  rcases i with a | (_ | ⟨r,j⟩) <;> exact h

/-- The restricted gather erases the new seed directly from the physical load. -/
theorem readRows_load_inverse (k : ℕ) (s : SeedBit k → Bool) :
    CoherentWrite.values (readRows k) (load k ((equiv k).symm s)) = s := by
  rw [readRows_exact, ← equiv_apply, Equiv.apply_symm_apply]

end DepthReduction.Efficient.Factory.SmallPaperSeed
