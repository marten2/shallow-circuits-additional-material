module

public import DepthReduction.LinearAction

/-! # A Toffoli in ten clock layers

Gates without Hadamards act on an amplitude function by a classical change
of the word and a phase. Composing these two pieces along a gate list gives
the action of a whole layered circuit by evaluation. The doubly controlled
sign accumulates its phase polynomial during a reversible linear schedule.
Its first CNOT runs in parallel with the first Hadamard of the Toffoli.
-/

@[expose] public section

namespace DepthReduction.Circuit

variable {W : Type*} [DecidableEq W]

theorem run_flatten (p : Program W) (ψ : Ket W) : run p ψ = sweep (p.flatMap Layer.gates) ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih => rw [run_cons, ih, List.flatMap_cons, sweep_append]

/-- The classical change of the word made by a gate other than a Hadamard. -/
def Gate.frame : Gate W → (W → Bool) → W → Bool
  | .cnot c t _, x => flipTargets c {t} x
  | .fanout c qs _, x => flipTargets c qs x
  | _, x => x

noncomputable def Gate.weight : Gate W → (W → Bool) → ℂ
  | .S q, x => if x q then Complex.I else 1
  | .T q, x => if x q then eighthRoot else 1
  | _, _ => 1

def Gate.classical : Gate W → Prop
  | .H _ => False
  | _ => True

theorem Gate.act_frame (g : Gate W) (hg : g.classical) (ψ : Ket W) (x : W → Bool) :
    g.act ψ x = g.weight x * ψ (g.frame x) := by
  cases g with
  | H q => exact hg.elim
  | S q | T q => rfl
  | cnot c t h => simp [Gate.act, Gate.weight, Gate.frame]
  | fanout c qs h => simp [Gate.act, Gate.weight, Gate.frame]

def frames : List (Gate W) → (W → Bool) → W → Bool
  | [], x => x
  | g :: gs, x => g.frame (frames gs x)

noncomputable def weights : List (Gate W) → (W → Bool) → ℂ
  | [], _ => 1
  | g :: gs, x => weights gs x * g.weight (frames gs x)

/-- A Hadamard-free gate list multiplies by its accumulated phase and reads
the amplitude at the accumulated word. -/
theorem sweep_frames (gs : List (Gate W)) (h : ∀ g ∈ gs, g.classical) (ψ : Ket W) (x : W → Bool) :
    sweep gs ψ x = weights gs x * ψ (frames gs x) := by
  induction gs generalizing ψ with
  | nil => simp [frames, weights]
  | cons g gs ih =>
    rw [sweep_cons, ih (fun k hk => h k (List.mem_cons_of_mem _ hk)),
      Gate.act_frame g (h g List.mem_cons_self)]
    simp only [frames, weights, mul_assoc]

theorem root_pow_eq {m n : ℕ} (h : m % 8 = n % 8) : eighthRoot ^ m = eighthRoot ^ n := by
  rw [← Nat.div_add_mod m 8, ← Nat.div_add_mod n 8, pow_add, pow_add, pow_mul, pow_mul,
    root_eight, one_pow, one_pow, h]

theorem root_twelve : eighthRoot ^ 12 = -1 := (root_pow_eq (m := 12) (n := 4) rfl).trans root_four
theorem root_sixteen : eighthRoot ^ 16 = 1 := (root_pow_eq (m := 16) (n := 0) rfl).trans (pow_zero _)
theorem root_twenty : eighthRoot ^ 20 = -1 := (root_pow_eq (m := 20) (n := 4) rfl).trans root_four
theorem root_twentyfour : eighthRoot ^ 24 = 1 := (root_pow_eq (m := 24) (n := 0) rfl).trans (pow_zero _)

/-- The controlled sign is a CNOT conjugated by Hadamards on its target. -/
def czLayers (a b : W) (ab : a ≠ b) : Program W :=
  serial [.H b, .cnot a b ab, .H b]

theorem czLayers_depth (a b : W) (ab : a ≠ b) : depth (czLayers a b ab) = 3 := rfl

theorem czLayers_act (a b : W) (ab : a ≠ b) (ψ : Ket W) (x : W → Bool) :
    run (czLayers a b ab) ψ x = Slots.phase (x a && x b) * ψ x := by
  rw [czLayers, run_serial]
  have flip (c : Bool) : flipTargets a {b} (Function.update x b c) =
      Function.update x b (xor c (x a)) := by
    funext j
    by_cases e : j = b
    · subst j; simp [flipTargets, Function.update_of_ne ab]
    · simp [flipTargets, e]
  simp only [sweep_cons, sweep_nil, Gate.act, Slots.H, flip,
    Function.update_self, Function.update_idem]
  conv_rhs => rw [show ψ x = ψ (Function.update x b (x b)) from
    congrArg ψ (Function.update_eq_self b x).symm]
  cases x a <;> cases x b <;> simp [Slots.phase] <;>
    first
    | linear_combination (2 * ψ (Function.update x b false)) * Slots.scale_sq
    | linear_combination (2 * ψ (Function.update x b true)) * Slots.scale_sq
    | linear_combination (-2 * ψ (Function.update x b true)) * Slots.scale_sq

variable (a b t : W) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)

/-- The gates of the doubly controlled sign, one list per clock. The
linear changes cancel, and the accumulated phase in units of `π/4` is
zero on `000`, twelve on `111` and eight on every other input. -/
def cczClocks : List (List (Gate W)) :=
  [[.cnot a b ab],
   [.S a, .cnot t b bt.symm],
   [.fanout b {a,t} (by simp [ab.symm, bt])],
   [.T a, .T b, .T t],
   [.S b, .cnot t a at'.symm],
   [.T a, .cnot b t bt],
   [.S t, .cnot a b ab],
   [.S b, .cnot t a at'.symm],
   [.T a, .T b, .T t]]

theorem cczClocks_disjoint : ∀ gs ∈ cczClocks a b t ab at' bt,
    gs.Pairwise (fun g h => Disjoint g.support h.support) := by
  intro gs hgs
  simp only [cczClocks, List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Gate.support, ab, ab.symm, at', at'.symm, bt, bt.symm]

/-- The doubly controlled sign in nine clock layers. -/
def cczLayers : Program W :=
  (cczClocks a b t ab at' bt).attach.map fun gs => ⟨gs.val, cczClocks_disjoint a b t ab at' bt gs.val gs.property⟩

theorem cczLayers_gates :
    (cczLayers a b t ab at' bt).flatMap Layer.gates = (cczClocks a b t ab at' bt).flatten := by
  simp [cczLayers, List.flatMap_def, List.map_map, Function.comp_def]

theorem cczLayers_depth : depth (cczLayers a b t ab at' bt) = 9 := by
  simp [cczLayers, depth, cczClocks]

theorem cczLayers_act (ψ : Ket W) (x : W → Bool) :
    run (cczLayers a b t ab at' bt) ψ x = Slots.phase (x a && x b && x t) * ψ x := by
  rw [run_flatten, cczLayers_gates, sweep_frames _ (by simp [cczClocks, Gate.classical])]
  have ba := ab.symm
  have ta := at'.symm
  have tb := bt.symm
  have word : frames (cczClocks a b t ab at' bt).flatten x = x := by
    funext j
    by_cases ha : j = a
    · subst j
      cases hA : x a <;> cases hB : x b <;> cases hT : x t <;>
        simp [cczClocks, frames, Gate.frame, flipTargets, hA, hB, hT, ab, ba, at', ta, bt, tb]
    · by_cases hb : j = b
      · subst j
        cases hA : x a <;> cases hB : x b <;> cases hT : x t <;>
          simp [cczClocks, frames, Gate.frame, flipTargets, hA, hB, hT, ab, ba, at', ta, bt, tb]
      · by_cases ht : j = t
        · subst j
          cases hA : x a <;> cases hB : x b <;> cases hT : x t <;>
            simp [cczClocks, frames, Gate.frame, flipTargets, hA, hB, hT, ba, ta, bt, tb]
        · simp [cczClocks, frames, Gate.frame, flipTargets, ha, hb, ht]
  rw [word]
  congr 1
  have sq : Complex.I = eighthRoot ^ 2 := root_sq.symm
  cases hA : x a <;> cases hB : x b <;> cases hT : x t <;>
    simp [cczClocks, weights, frames, Gate.frame, Gate.weight, flipTargets, Slots.phase,
      hA, hB, hT, ab, ba, at', ta, bt, tb]
  all_goals simp only [sq]
  all_goals ring_nf
  all_goals norm_num [root_eight, root_twelve]

/-- The Toffoli conjugates the sign by Hadamards on its target. The first
Hadamard is disjoint from the sign circuit's first CNOT. -/
def toffoliLayers : Program W :=
  [⟨[.H t, .cnot a b ab], by simp [Gate.support, at'.symm, bt.symm]⟩] ++
    (cczLayers a b t ab at' bt).drop 1 ++ [⟨[.H t], by simp⟩]

def toffoliDepth : ℕ := 10

theorem toffoliLayers_depth : depth (toffoliLayers a b t ab at' bt) = toffoliDepth := by
  have h := cczLayers_depth a b t ab at' bt
  simp only [toffoliLayers, toffoliDepth, depth, List.length_append, List.length_cons,
    List.length_nil, List.length_drop] at *
  omega

theorem toffoliLayers_act (ψ : Ket W) (x : W → Bool) :
    run (toffoliLayers a b t ab at' bt) ψ x = ψ (Function.update x t (xor (x t) (x a && x b))) := by
  let H : Program W := [⟨[.H t], by simp⟩]
  have expand : run (toffoliLayers a b t ab at' bt) ψ =
      run (H ++ cczLayers a b t ab at' bt ++ H) ψ := by
    rw [run_flatten, run_flatten]
    rfl
  rw [expand, run_append, run_append]
  simp only [H, run_singleton]
  change Slots.H (fun v => run (cczLayers a b t ab at' bt) ((Gate.H t).act ψ)
    (Function.update x t v)) (x t) = _
  simp only [Slots.H, cczLayers_act, Gate.act, Function.update_of_ne at', Function.update_of_ne bt,
    Function.update_self, Function.update_idem]
  cases x a <;> cases x b <;> cases x t <;> simp [Slots.phase] <;>
    first | linear_combination (2 * ψ (Function.update x t false)) * Slots.scale_sq
          | linear_combination (2 * ψ (Function.update x t true)) * Slots.scale_sq

end DepthReduction.Circuit
