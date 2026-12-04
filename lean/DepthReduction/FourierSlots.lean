module

public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.Basic

/-! # A Hadamard boundary with private destination slots

`Word k` contains one local slot and `k` further slots. States are amplitude
functions. All identities are linear and hold pointwise on spectator indices.
-/

@[expose] public section

namespace DepthReduction.Slots

def Word : ℕ → Type
  | 0 => Bool
  | n+1 => Bool × Word n

def parity : (n : ℕ) → Word n → Bool
  | 0, b => b
  | n+1, (b, w) => xor b (parity n w)

def copies : (n : ℕ) → Bool → Word n
  | 0, b => b
  | n+1, b => (b, copies n b)

noncomputable def scale : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) / 2

theorem scale_sq : scale * scale = 1 / 2 := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold scale
  linear_combination h / 4

def phase (b : Bool) : ℂ := if b then -1 else 1

noncomputable def H (f : Bool → ℂ) (b : Bool) : ℂ :=
  scale * (f false + phase b * f true)

theorem H_twice (f : Bool → ℂ) : H (H f) = f := by
  funext b
  cases b
  · simp [H, phase]; linear_combination (2 * f false) * scale_sq
  · simp [H, phase]; linear_combination (2 * f true) * scale_sq

/-- Hadamard on every physical slot. -/
noncomputable def walsh : (k : ℕ) → (Word k → ℂ) → Word k → ℂ
  | 0, f => H f
  | k+1, f => fun (b, w) =>
    H (fun a => walsh k (fun v => f (a, v)) w) b

/-- Repetition isometry in computational coordinates. -/
def repeatBit : (k : ℕ) → (Bool → ℂ) → Word k → ℂ
  | 0, f => f
  | k+1, f => fun (b, w) =>
    repeatBit k (fun c => if b = c then f c else 0) w

private theorem walsh_add (k : ℕ) (f g : Word k → ℂ) (w : Word k) :
    walsh k (fun v => f v + g v) w = walsh k f w + walsh k g w := by
  induction k with
  | zero => simp [walsh, H]; ring
  | succ k ih => obtain ⟨b,w⟩ := w; simp [walsh, H, ih]; ring

private theorem walsh_mul (k : ℕ) (c : ℂ) (f : Word k → ℂ) (w : Word k) :
    walsh k (fun v => c * f v) w = c * walsh k f w := by
  induction k with
  | zero => simp [walsh, H]; ring
  | succ k ih => obtain ⟨b,w⟩ := w; simp [walsh, H, ih]; ring

theorem walsh_twice (k : ℕ) (f : Word k → ℂ) : walsh k (walsh k f) = f := by
  induction k with
  | zero => exact H_twice f
  | succ k ih =>
    funext ⟨b,w⟩
    simp only [walsh, H, walsh_mul, walsh_add, ih]
    cases b
    · simp [phase]; linear_combination (2 * f (false,w)) * scale_sq
    · simp [phase]; linear_combination (2 * f (true,w)) * scale_sq

private theorem walsh_repeat (k : ℕ) (f : Bool → ℂ) (w : Word k) :
    walsh k (repeatBit k f) w = scale ^ k * H f (parity k w) := by
  induction k generalizing f with
  | zero => simp [walsh, repeatBit, parity]
  | succ k ih =>
    obtain ⟨b,w⟩ := w
    simp only [walsh, repeatBit, H, ih, parity, pow_succ]
    cases b <;> cases parity k w <;> simp [phase] <;> ring

noncomputable def encode (k : ℕ) (f : Bool → ℂ) := walsh k (repeatBit k (H f))

theorem encode_apply (k : ℕ) (f : Bool → ℂ) (w : Word k) :
    encode k f w = scale ^ k * f (parity k w) := by
  simp [encode, walsh_repeat, H_twice]

def diagonal {α : Type*} (g : α → Bool) (f : α → ℂ) (a : α) := phase (g a) * f a

private theorem repeat_diagonal (k : ℕ) (h : Word k → Bool) (f : Bool → ℂ) :
    diagonal h (repeatBit k f) = repeatBit k (diagonal (h ∘ copies k) f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    funext ⟨b,w⟩
    change diagonal (fun v => h (b,v)) (repeatBit k _) w = repeatBit k _ w
    rw [ih]
    congr 1
    funext c
    by_cases e : b = c <;> simp_all [diagonal, copies]
    exact Or.inl rfl

/-- The shared-wire identity of the counting lemma, on arbitrary amplitudes. -/
theorem slot_identity (k : ℕ) (g : Bool → Bool) (h : Word k → Bool) (f : Bool → ℂ) :
    diagonal h (walsh k (diagonal (g ∘ parity k) (encode k f))) =
      repeatBit k (diagonal (h ∘ copies k) (H (diagonal g f))) := by
  have early : diagonal (g ∘ parity k) (encode k f) = encode k (diagonal g f) := by
    funext w
    simp [diagonal, encode_apply]; ring
  rw [early, encode, walsh_twice, repeat_diagonal]

end DepthReduction.Slots
