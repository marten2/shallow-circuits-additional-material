module

public import DepthReduction.Uniform.ShorRecursiveSeedBank
public import DepthReduction.CircuitInverseCompact

/-! # Depth of serial signed-coset preparation across all radix levels

The radix at one level and the number of active recursion levels are
different parameters. The parent sum tree has a fixed height, but the
child preparation decreases the scale and can recurse arbitrarily far.
These depth statements concern the clock-preserving serial assembly.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorRecursivePrepDepth

open Circuit ShorCountScale ShorCountingSeed

/-- `levels` is the exact number of growing-branch calls along one
recursive preparation. Its last position is in the finite base. -/
def ActivePrefix (F scale levels : ℕ) : Prop :=
  (∀ i < levels, cutoffExponent F ≤ levelExponent F scale i) ∧
    levelExponent F scale levels < cutoffExponent F

theorem activePrefix_exists (F scale : ℕ) (positive : 0 < F) :
    ∃ levels, ActivePrefix F scale levels ∧ levels ≤ Nat.clog 2 (scale.log2+1) := by
  let stop := Nat.clog 2 (scale.log2+1)
  have cutoffPositive : 0 < cutoffExponent F := by unfold cutoffExponent; omega
  have found : ∃ i, levelExponent F scale i < cutoffExponent F :=
    ⟨stop, by rw [levelExponent_zero F scale stop positive le_rfl]; exact cutoffPositive⟩
  exact ⟨Nat.find found,
    ⟨fun i hi => Nat.le_of_not_gt (Nat.find_min found hi), Nat.find_spec found⟩,
    Nat.find_min' found (by rw [levelExponent_zero F scale stop positive le_rfl]; exact cutoffPositive)⟩

/-- Choose even exponents so that truncating the radix division has an
exact preimage. This reaches the finite base after any prescribed
number of growing-branch calls. -/
def witnessHalfExponent (F : ℕ) : ℕ → ℕ
  | 0 => 1
  | levels+1 => (cutoffExponent F*witnessHalfExponent F levels+1)/2

theorem witnessHalfExponent_positive (F levels : ℕ) : 0 < witnessHalfExponent F levels := by
  induction levels with
  | zero => exact Nat.zero_lt_one
  | succ levels ih =>
    change 0 < (cutoffExponent F*witnessHalfExponent F levels+1)/2
    have bound := Nat.mul_le_mul_left (cutoffExponent F) (show 1 ≤ witnessHalfExponent F levels by omega)
    rw [mul_one] at bound
    unfold cutoffExponent at *
    omega

theorem witnessExponent_step (F : ℕ) (positive : 0 < F) (levels : ℕ) :
    nextExponent F (2*witnessHalfExponent F (levels+1)) = 2*witnessHalfExponent F levels := by
  let q := cutoffExponent F
  let half := witnessHalfExponent F levels
  have qpos : 0 < q := by dsimp [q,cutoffExponent]; omega
  have qlarge : 1 < q := by dsimp [q,cutoffExponent]; omega
  have bounds : q*half ≤ 2*((q*half+1)/2) ∧ 2*((q*half+1)/2) < q*(half+1) := by
    rw [Nat.mul_add,mul_one]
    omega
  change 2*((2*((q*half+1)/2))/q) = 2*half
  have low : half ≤ (2*((q*half+1)/2))/q := by
    apply (Nat.le_div_iff_mul_le qpos).mpr
    simpa only [Nat.mul_comm half q] using bounds.1
  have high : (2*((q*half+1)/2))/q < half+1 := by
    apply (Nat.div_lt_iff_lt_mul qpos).mpr
    simpa only [Nat.mul_comm (half+1) q] using bounds.2
  omega

theorem witnessExponent_growing (F : ℕ) (levels : ℕ) :
    cutoffExponent F ≤ 2*witnessHalfExponent F (levels+1) := by
  let q := cutoffExponent F
  let half := witnessHalfExponent F levels
  have bound : q ≤ q*half := by
    simpa only [mul_one] using Nat.mul_le_mul_left q (show 1 ≤ half from witnessHalfExponent_positive F levels)
  change q ≤ 2*((q*half+1)/2)
  omega

def witnessScale (F levels : ℕ) : ℕ := 2^(2*witnessHalfExponent F levels)

theorem witnessExponent_iterate (F : ℕ) (positive : 0 < F) (levels i : ℕ) (fit : i ≤ levels) :
    levelExponent F (witnessScale F levels) i = 2*witnessHalfExponent F (levels-i) := by
  induction i with
  | zero => simp [witnessScale,levelExponent]
  | succ i ih =>
    have step : levels-i = (levels-(i+1))+1 := by omega
    rw [levelExponent,Function.iterate_succ_apply',← levelExponent,
      ih (by omega),step,witnessExponent_step F positive]

theorem witnessScale_activePrefix (F : ℕ) (positive : 0 < F) (levels : ℕ) :
    ActivePrefix F (witnessScale F levels) levels := by
  constructor
  · intro i hi
    rw [witnessExponent_iterate F positive levels i hi.le,show levels-i = (levels-i-1)+1 by omega]
    exact witnessExponent_growing F _
  · rw [witnessExponent_iterate F positive levels levels le_rfl,Nat.sub_self,witnessHalfExponent]
    unfold cutoffExponent
    omega

/-- The witness lies even on the initial scale `2*(u+1)` used by the
numbered signed-coset construction. -/
theorem witnessScale_even (F levels : ℕ) : ∃ u, witnessScale F levels = 2*(u+1) := by
  let e := 2*witnessHalfExponent F levels
  have pos : 0 < e := by dsimp [e]; have := witnessHalfExponent_positive F levels; omega
  refine ⟨2^(e-1)-1,?_⟩
  change 2^e = _
  rw [Nat.sub_add_cancel (Nat.two_pow_pos (e-1)),← pow_succ',Nat.sub_add_cancel pos]

variable {W : Type} [DecidableEq W]

/-- One raw parent on a common layout. `child` is the complete parallel
child bank. The enclosing parent starts with the native signed seed,
runs the child bank and the online permutation, then reverses the
child bank with the four-clock-per-layer native inverse used in
`Exact.RadixNode.prepare_use_erase`. -/
def rawParent (seed child online : Program W) : Program W :=
  seed ++ (child ++ online ++ Inverse.program child)

theorem rawParent_depth (seed child online : Program W) :
    depth (rawParent seed child online) = depth seed + depth online + 5*depth child := by
  have expanded : depth (rawParent seed child online) =
      depth seed + (depth child + depth online + depth (Inverse.program child)) := by
    simp only [rawParent,depth,List.length_append]
  rw [expanded,Inverse.depth_program]
  omega

/-- Physical placement and padding by an idle side do not alter this
count. This is the exact placement in the supplied-resource sandwich. -/
theorem placedRawParent_depth {L R S : Type} [DecidableEq L] [DecidableEq R] [DecidableEq S]
    (seed : Program (L ⊕ (R ⊕ S))) (child : Program (R ⊕ S)) (online : Program (L ⊕ R)) :
    depth (rawParent seed (parallel ([] : Program L) child) (appendWork (B := S) online)) =
      depth seed + depth online + 5*depth child := by
  rw [rawParent_depth,parallel_depth,show depth ([] : Program L) = 0 from rfl,zero_max,appendWork]
  have mapDepth : depth (List.map (Layer.rename (Equiv.sumAssoc L R S).toEmbedding)
      (parallel online ([] : Program S))) = depth (parallel online ([] : Program S)) := List.length_map _
  rw [mapDepth,parallel_depth,show depth ([] : Program S) = 0 from rfl,max_zero]

/-- Expand the raw clock sequence recursively, without inserting a
compiler at any parent boundary. `place` restores a shared physical
layout for the complete child bank at each level. -/
def rawSchedule (place : ℕ → Program W → Program W) (seed online : ℕ → Program W)
    (base : Program W) : ℕ → ℕ → Program W
  | 0, _ => base
  | levels+1, i => rawParent (seed i) (place i (rawSchedule place seed online base levels (i+1))) (online i)

theorem rawSchedule_depth_step (place : ℕ → Program W → Program W)
    (placement : ∀ i p, depth (place i p) = depth p) (seed online : ℕ → Program W)
    (base : Program W) (levels i : ℕ) :
    depth (rawSchedule place seed online base (levels+1) i) =
      depth (seed i) + depth (online i) + 5*depth (rawSchedule place seed online base levels (i+1)) := by
  rw [rawSchedule,rawParent_depth,placement]

/-- The signed seed charge alone forces the raw clock count to grow
with the number of active levels. The stronger exponential estimate
counts the unchanged inverse bookends at each level. -/
theorem rawSchedule_depth_lower (place : ℕ → Program W → Program W)
    (placement : ∀ i p, depth (place i p) = depth p) (seed online : ℕ → Program W)
    (base : Program W) (seeds : ∀ i, depth (seed i) = 3) (levels i : ℕ) :
    3*levels ≤ depth (rawSchedule place seed online base levels i) ∧
    (4*depth base+3)*5^levels ≤ 4*depth (rawSchedule place seed online base levels i)+3 := by
  induction levels generalizing i with
  | zero => simp [rawSchedule]
  | succ levels ih =>
    obtain ⟨linear,exponential⟩ := ih (i+1)
    rw [rawSchedule_depth_step place placement, seeds]
    constructor
    · omega
    · rw [pow_succ,← Nat.mul_assoc]
      have lower := Nat.mul_le_mul_right 5 exponential
      omega

/-- A fixed upper bound on the number of active levels gives an
explicit depth cap if each local online block has bounded depth. -/
theorem rawSchedule_depth_upper (place : ℕ → Program W → Program W)
    (placement : ∀ i p, depth (place i p) = depth p) (seed online : ℕ → Program W)
    (base : Program W) (seeds : ∀ i, depth (seed i) = 3) (D : ℕ)
    (lim : ∀ i, depth (online i) ≤ D) (levels i : ℕ) :
    4*depth (rawSchedule place seed online base levels i)+3+D ≤
      (4*depth base+3+D)*5^levels := by
  induction levels generalizing i with
  | zero => simp [rawSchedule]
  | succ levels ih =>
    have bound := Nat.mul_le_mul_right 5 (ih (i+1))
    have on := lim i
    rw [rawSchedule_depth_step place placement,seeds,pow_succ,← Nat.mul_assoc]
    omega

/-- There is no uniform clock bound for this expanded schedule across
all initial recursion scales. This is a property of the specified
physical block sequence with clock-preserving placement. -/
theorem rawSchedule_no_constant_depth (F : ℕ) (positive : 0 < F)
    (place : ℕ → Program W → Program W) (placement : ∀ i p, depth (place i p) = depth p)
    (seed online : ℕ → Program W) (base : Program W) (seeds : ∀ i, depth (seed i) = 3)
    (bound : ℕ) : ∃ u levels,
    ActivePrefix F (2*(u+1)) levels ∧ bound < depth (rawSchedule place seed online base levels 0) := by
  obtain ⟨u,scale⟩ := witnessScale_even F (bound+1)
  refine ⟨u,bound+1,scale ▸ witnessScale_activePrefix F positive (bound+1),?_⟩
  have lower := (rawSchedule_depth_lower place placement seed online base seeds (bound+1) 0).1
  omega

private theorem compact_depth_lower (p : Program W) : depth p ≤ depth (Inverse.compact p) := by
  induction p with
  | nil => exact le_rfl
  | cons l p ih =>
    rw [Inverse.compact,Inverse.compactLayer]
    simp only [depth,List.length_cons,List.length_append] at ih ⊢
    omega

/-- Even deleting idle inverse correction clocks retains both physical
uses of the complete child sequence in each serial sandwich. -/
theorem compactRawParent_depth_bounds (seed child online : Program W) :
    depth seed + depth online + 2*depth child ≤
      depth (seed ++ (child ++ online ++ Inverse.compact child)) ∧
    depth (seed ++ (child ++ online ++ Inverse.compact child)) ≤
      depth seed + depth online + 5*depth child := by
  have low := compact_depth_lower child
  have high := Inverse.compact_depth_le child
  simp only [depth,List.length_append] at *
  omega

/-- The logical seed and child preparation can share clocks when
placed on disjoint registers. This local regrouping preserves the
prepared product on every logical input and costs a maximum of depths. -/
theorem overlaySeedChild {L R : Type} [DecidableEq L] [DecidableEq R]
    (seed : Program L) (child : Program R) (ρ : Ket R)
    (prepared : run child (NativeBank.basis (fun _ => false)) = ρ) (ψ : Ket L) :
    run (parallel seed child) (tensor ψ (NativeBank.basis (fun _ => false))) = tensor (run seed ψ) ρ ∧
      depth (parallel seed child) = max (depth seed) (depth child) := by
  exact ⟨by rw [parallel_run,prepared], parallel_depth _ _⟩

end DepthReduction.Uniform.ShorRecursivePrepDepth
