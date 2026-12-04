module

public import DepthReduction.Circuit

/-! # Toffoli in the native gate alphabet

The diagonal core computes four XORs into existing wires, phases them and
undoes the changes. The proof is an equality on arbitrary ambient amplitudes.
-/

@[expose] public section

namespace DepthReduction.Circuit

variable {W : Type*} [DecidableEq W]

def serial (gates : List (Gate W)) : Program W :=
  gates.map (fun g => ⟨[g], by simp⟩)

noncomputable def sweep (gs : List (Gate W)) (ψ : Ket W) :=
  gs.foldl (fun v g => g.act v) ψ

@[simp] theorem sweep_nil (ψ : Ket W) : sweep [] ψ = ψ := rfl

theorem sweep_cons (g : Gate W) (gs : List (Gate W)) (ψ : Ket W) :
    sweep (g :: gs) ψ = sweep gs (g.act ψ) := rfl

theorem sweep_append (gs hs : List (Gate W)) (ψ : Ket W) :
    sweep (gs ++ hs) ψ = sweep hs (sweep gs ψ) := List.foldl_append

theorem run_serial (gs : List (Gate W)) (ψ : Ket W) : run (serial gs) ψ = sweep gs ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => exact ih (g.act ψ)

theorem root_sq : eighthRoot ^ 2 = Complex.I := by
  have h := Slots.scale_sq
  rw [eighthRoot, mul_pow, add_sq, Complex.I_sq, sq]
  linear_combination (2 * Complex.I) * h

theorem root_four : eighthRoot ^ 4 = -1 := by
  rw [show 4 = 2*2 by decide, pow_mul, root_sq, Complex.I_sq]

theorem root_eight : eighthRoot ^ 8 = 1 := by
  rw [show 8 = 4*2 by decide, pow_mul, root_four]; norm_num

/-- Apply T for an odd subset and its inverse for an even subset. -/
def signedT (q : W) (pos : Bool) : List (Gate W) :=
  if pos then [.T q] else List.replicate 7 (.T q)

theorem sweep_repeat_T (n : ℕ) (q : W) (ψ : Ket W) (x : W → Bool) :
    sweep (List.replicate n (.T q)) ψ x = (if x q then eighthRoot else 1)^n * ψ x := by
  induction n generalizing ψ with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, sweep_cons, ih, pow_succ]; simp [Gate.act, mul_assoc]

theorem signedT_act (q : W) (pos : Bool) (ψ : Ket W) (x : W → Bool) :
    sweep (signedT q pos) ψ x = eighthRoot ^ (if x q then (if pos then 1 else 7) else 0) * ψ x := by
  cases pos <;> cases h : x q <;> simp [signedT, sweep_cons, Gate.act, h]; ring

def cnotWord (c t : W) (x : W → Bool) := flipTargets c {t} x

theorem cnotWord_at (c t : W) (x : W → Bool) : cnotWord c t x t = xor (x t) (x c) := by
  simp [cnotWord, flipTargets]

theorem cnotWord_off {c t q : W} (h : q ≠ t) (x : W → Bool) : cnotWord c t x q = x q := by
  simp [cnotWord, flipTargets, h]

private theorem cnot_cancel {c t : W} (h : c ≠ t) (x : W → Bool) :
    cnotWord c t (cnotWord c t x) = x := flipTargets_twice c {t} (by simpa using h) x

/-- Phase the parity of two or three specified wires, returning the target to its original bit. -/
def pairPhase (c t : W) (h : c ≠ t) : List (Gate W) :=
  [.cnot c t h] ++ signedT t false ++ [.cnot c t h]

def triplePhase (a b t : W) (ha : a ≠ t) (hb : b ≠ t) : List (Gate W) :=
  [.cnot a t ha, .cnot b t hb] ++ signedT t true ++ [.cnot b t hb, .cnot a t ha]

private theorem pair_act (c t : W) (h : c ≠ t) (ψ : Ket W) (x : W → Bool) :
    sweep (pairPhase c t h) ψ x = eighthRoot ^ (if xor (x t) (x c) then 7 else 0) * ψ x := by
  simp only [pairPhase, sweep_append, sweep_cons, sweep_nil]
  change sweep (signedT t false) (fun x => ψ (cnotWord c t x)) (cnotWord c t x) = _
  rw [signedT_act, cnotWord_at, cnot_cancel h]; rfl

private theorem triple_act (a b t : W) (ha : a ≠ t) (hb : b ≠ t) (ψ : Ket W) (x : W → Bool) :
    sweep (triplePhase a b t ha hb) ψ x =
      eighthRoot ^ (if xor (xor (x t) (x a)) (x b) then 1 else 0) * ψ x := by
  simp only [triplePhase, sweep_append, sweep_cons, sweep_nil]
  change sweep (signedT t true) (fun x => ψ (cnotWord a t (cnotWord b t x)))
    (cnotWord b t (cnotWord a t x)) = _
  simp only [signedT_act, cnot_cancel hb, cnot_cancel ha, cnotWord_at, cnotWord_off hb]
  rfl

def ccz (a b t : W) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) : List (Gate W) :=
  signedT a true ++ signedT b true ++ signedT t true ++ pairPhase a b ab ++
    pairPhase a t at' ++ pairPhase b t bt ++ triplePhase a b t at' bt

theorem ccz_act (a b t : W) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (ψ : Ket W)
    (x : W → Bool) : sweep (ccz a b t ab at' bt) ψ x =
      Slots.phase (x a && x b && x t) * ψ x := by
  simp only [ccz, sweep_append, signedT_act, pair_act, triple_act]
  cases x a <;> cases x b <;> cases x t <;> norm_num [Slots.phase] <;>
    ring_nf <;> norm_num [show eighthRoot ^ 24 = 1 by
      rw [show 24 = 8*3 by decide, pow_mul, root_eight]; norm_num,
      show eighthRoot ^ 16 = 1 by rw [show 16 = 8*2 by decide, pow_mul, root_eight]; norm_num,
      show eighthRoot ^ 20 = -1 by rw [show 20 = 8*2+4 by decide, pow_add, pow_mul, root_eight, root_four]; norm_num,
      root_four, root_eight]

def toffoli (a b t : W) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) : List (Gate W) :=
  [.H t] ++ ccz a b t ab at' bt ++ [.H t]

theorem toffoli_act (a b t : W) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (ψ : Ket W)
    (x : W → Bool) : sweep (toffoli a b t ab at' bt) ψ x =
      ψ (Function.update x t (xor (x t) (x a && x b))) := by
  simp only [toffoli, sweep_append, sweep_cons, sweep_nil]
  change Slots.H (fun v => sweep (ccz a b t ab at' bt) ((Gate.H t).act ψ) (Function.update x t v)) (x t) = _
  simp only [Slots.H, ccz_act, Gate.act, Function.update_of_ne at', Function.update_of_ne bt,
    Function.update_self, Function.update_idem]
  cases x a <;> cases x b <;> cases x t <;> simp [Slots.phase] <;>
    first | linear_combination (2 * ψ (Function.update x t false)) * Slots.scale_sq
          | linear_combination (2 * ψ (Function.update x t true)) * Slots.scale_sq

def zGate (q : W) : List (Gate W) := [.S q, .S q]

theorem zGate_act (q : W) (ψ : Ket W) (x : W → Bool) :
    sweep (zGate q) ψ x = Slots.phase (x q) * ψ x := by
  cases h : x q <;> simp [zGate, sweep_cons, Gate.act, h, Slots.phase, ← mul_assoc]

def xGate (q : W) : List (Gate W) := [.H q] ++ zGate q ++ [.H q]

theorem xGate_act (q : W) (ψ : Ket W) (x : W → Bool) :
    sweep (xGate q) ψ x = ψ (Function.update x q (!x q)) := by
  simp only [xGate, sweep_append, sweep_cons, sweep_nil]
  change Slots.H (fun v => sweep (zGate q) ((Gate.H q).act ψ) (Function.update x q v)) (x q) = _
  simp only [Slots.H, zGate_act, Gate.act, Function.update_self, Function.update_idem]
  cases x q <;> simp [Slots.phase] <;>
    first | linear_combination (2 * ψ (Function.update x q false)) * Slots.scale_sq
          | linear_combination (2 * ψ (Function.update x q true)) * Slots.scale_sq

end DepthReduction.Circuit
