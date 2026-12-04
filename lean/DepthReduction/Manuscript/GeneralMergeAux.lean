module

public import DepthReduction.Manuscript.PairData

/-! # Operators that never touch a set of wires (helper for `lem:general-merge`)

`lem:general-merge`(a) says that the preparation `P_res` acts on the fresh
register `R` only and never touches the measured inputs `Y_0, Y_1, Y_2`; the
proof of the identity (counting.tex, proof of `lem:general-merge`) also uses
that `P_res` commutes with the Bell measurement `𝓑` and never touches the label
targets `W_lab`. This file gives these facts a precise form.

* `FreeOn T O`: the operator `O` acts as `I_T ⊗ O'` (it is linear, reads its
  input only on the slice of the `T`-values of the output, and commutes with
  every `X` flip of `T`-wires). Closed under composition (`FreeOn.comp`),
  smaller `T` (`FreeOn.mono`); basis permutations that fix and never read
  `T` (`FreeOn.ofPermute`), Boolean phases that never read `T`
  (`FreeOn.ofPhase`) and native programs whose gates avoid `T`
  (`FreeOn.run`) are free on `T`.
* Commutation: an operator free on `T` commutes with every native program
  supported in `T` (`FreeOn.run_comm`).
* `liftE`: an operator applied slice-wise with a reference `E`; it stays free
  on `T` plus the reference (`FreeOn.liftE`).
* A layer of coherent Bell measurements as a sum over the measured inputs
  (`run_bellLayer`, `bellUpd`), from `Teleport.bellMeasure_branch`.
* For a pair: `P_res` (`PairData.prepOp`) and its layers `U_sw`, `C_{Q_0}`,
  `U_F` are free on the measured inputs, the Bell ports and the label targets
  (`PairData.prepOp_freeOn`, `uSwOp_freeOn`, `cQ0Op_freeOn`, `uFOp_freeOn`);
  `U_tel|0⟩` does not read the label targets (`PairData.resAmp_congr`); the
  combined diagonal reads the label targets only through the label write
  `(-1)^{v_0 · t_lab}` (`PairData.ReadsIn`, `PairData.eval_dComb_flip`).
-/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Slots

section FreeOn

variable {W : Type*} [DecidableEq W]

/-- `mergeOn T d x`: the `T`-wires from `d`, all other wires from `x`. -/
def mergeOn (T : W → Bool) (d x : W → Bool) : W → Bool := fun w => if T w then d w else x w

/-- A flip pattern supported in `T`. -/
def SuppT (T : W → Bool) (m : W → Bool) : Prop := ∀ w, T w = false → m w = false

/-- **`O` never touches the wires `T`**: `O = I_T ⊗ O'`. It is linear, its
output at `y` reads the input only on the slice of the `T`-values of `y`, and
it commutes with every `X` flip of `T`-wires. -/
structure FreeOn (T : W → Bool) (O : Ket W → Ket W) : Prop where
  add : ∀ ψ φ, O (ψ + φ) = O ψ + O φ
  smul : ∀ (c : ℂ) ψ, O (c • ψ) = c • O ψ
  loc : ∀ ψ y, O ψ y = O (fun x => ψ (mergeOn T y x)) y
  shift : ∀ m, SuppT T m → ∀ ψ y, O (fun x => ψ (xorShift m x)) y = O ψ (xorShift m y)

omit [DecidableEq W] in
theorem mergeOn_mergeOn (T : W → Bool) (d d' x : W → Bool) :
    mergeOn T d (mergeOn T d' x) = mergeOn T d x := by
  funext w; simp only [mergeOn]; split <;> rfl

omit [DecidableEq W] in
theorem mergeOn_left (T : W → Bool) (d d' x : W → Bool) :
    mergeOn T (mergeOn T d d') x = mergeOn T d x := by
  funext w; simp only [mergeOn]; split <;> rfl

omit [DecidableEq W] in
theorem mergeOn_self (T : W → Bool) (d : W → Bool) : mergeOn T d d = d := by
  funext w; simp only [mergeOn]; split <;> rfl

omit [DecidableEq W] in
theorem FreeOn.id' (T : W → Bool) : FreeOn T (fun ψ => ψ) where
  add _ _ := rfl
  smul _ _ := rfl
  loc ψ y := by simp [mergeOn_self]
  shift _ _ _ _ := rfl

omit [DecidableEq W] in
theorem FreeOn.comp {T : W → Bool} {O₁ O₂ : Ket W → Ket W} (h₁ : FreeOn T O₁)
    (h₂ : FreeOn T O₂) : FreeOn T (fun ψ => O₁ (O₂ ψ)) where
  add ψ φ := by simp only [h₂.add, h₁.add]
  smul c ψ := by simp only [h₂.smul, h₁.smul]
  loc ψ y := by
    have e : (fun x => O₂ ψ (mergeOn T y x)) =
        fun x => O₂ (fun x' => ψ (mergeOn T y x')) (mergeOn T y x) := by
      funext x
      rw [h₂.loc ψ, h₂.loc (fun x' => ψ (mergeOn T y x'))]
      simp only [mergeOn_mergeOn, mergeOn_left]
    rw [h₁.loc (O₂ ψ), e, ← h₁.loc]
  shift m hm ψ y := by
    have e : O₂ (fun x => ψ (xorShift m x)) = fun x => O₂ ψ (xorShift m x) := by
      funext x; exact h₂.shift m hm ψ x
    rw [e, h₁.shift m hm]

omit [DecidableEq W] in
theorem FreeOn.mono {T T' : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O)
    (hT : ∀ w, T' w = true → T w = true) : FreeOn T' O where
  add := h.add
  smul := h.smul
  loc ψ y := by
    rw [h.loc ψ, h.loc (fun x => ψ (mergeOn T' y x))]
    congr 1
    funext x
    congr 1
    funext w
    cases hw : T' w
    · simp [mergeOn, hw]
    · simp [mergeOn, hw, hT w hw]
  shift m hm := h.shift m fun w hw => hm w (by
    cases h' : T' w
    · rfl
    · rw [hT w h'] at hw; exact absurd hw (by decide))

omit [DecidableEq W] in
/-- A ket that is invariant under the `T`-flips stays invariant. -/
theorem FreeOn.invariant {T : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O) (χ : Ket W)
    (m : W → Bool) (hm : SuppT T m) (hχ : ∀ x, χ (xorShift m x) = χ x) (y : W → Bool) :
    O χ (xorShift m y) = O χ y := by
  rw [← h.shift m hm]
  congr 1
  funext x
  exact hχ x

omit [DecidableEq W] in
/-- Two outputs that agree off `T` see the same value of `O` on a ket that
does not depend on the `T`-wires. -/
theorem FreeOn.offT {T : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O) (χ : Ket W)
    (hχ : ∀ x x', (∀ w, T w = false → x w = x' w) → χ x = χ x') (y y' : W → Bool)
    (hy : ∀ w, T w = false → y w = y' w) : O χ y' = O χ y := by
  have hm : SuppT T (fun w => xor (y w) (y' w)) := by
    intro w hw; simp [hy w hw]
  have e : y' = xorShift (fun w => xor (y w) (y' w)) y := by
    funext w; simp [xorShift]
  rw [e]
  refine h.invariant χ _ hm (fun x => hχ _ _ fun w hw => ?_) y
  simp [xorShift, hm w hw]

omit [DecidableEq W] in
/-- A basis permutation that fixes the `T`-wires and whose other outputs do
not read them is free on `T`. -/
theorem FreeOn.ofPermute {T : W → Bool} (f : (W → Bool) → W → Bool)
    (hfix : ∀ y w, T w = true → f y w = y w)
    (hread : ∀ y y', (∀ w, T w = false → y w = y' w) → ∀ w, T w = false → f y w = f y' w) :
    FreeOn T (permuteKet f) where
  add _ _ := rfl
  smul _ _ := rfl
  loc ψ y := by
    simp only [permuteKet]
    congr 1
    funext w
    simp only [mergeOn]
    split
    · next hw => exact hfix y w hw
    · rfl
  shift m hm ψ y := by
    simp only [permuteKet]
    congr 1
    funext w
    cases hw : T w
    · rw [hread (xorShift m y) y (fun w' hw' => by simp [xorShift, hm w' hw']) w hw]
      simp [xorShift, hm w hw]
    · simp [xorShift, hfix _ w hw]

omit [DecidableEq W] in
/-- A Boolean phase that does not read the `T`-wires is free on `T`. -/
theorem FreeOn.ofPhase {T : W → Bool} (g : (W → Bool) → Bool)
    (hg : ∀ y y', (∀ w, T w = false → y w = y' w) → g y = g y') :
    FreeOn T (Manuscript.phaseOp g) where
  add ψ φ := by funext y; simp only [Manuscript.phaseOp, Pi.add_apply]; ring
  smul c ψ := by funext y; simp only [Manuscript.phaseOp, Pi.smul_apply, smul_eq_mul]; ring
  loc ψ y := by simp only [Manuscript.phaseOp, mergeOn_self]
  shift m hm ψ y := by
    simp only [Manuscript.phaseOp]
    rw [hg (xorShift m y) y (fun w hw => by simp [xorShift, hm w hw])]

/-- A native gate on wires outside `T` is free on `T`. -/
theorem FreeOn.ofGate {T : W → Bool} (g : Gate W) (hg : ∀ w ∈ g.support, T w = false) :
    FreeOn T g.act := by
  cases g with
  | H q =>
    have hq : T q = false := hg q (by simp [Gate.support])
    refine ⟨fun ψ φ => ?_, fun c ψ => ?_, fun ψ y => ?_, fun m hm ψ y => ?_⟩
    · funext x; simp only [Gate.act, Slots.H, Pi.add_apply]; ring
    · funext x; simp only [Gate.act, Slots.H, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [Gate.act]
      congr 1
      funext b
      congr 1
      funext w
      by_cases hw : w = q
      · subst hw; simp [mergeOn, hq]
      · simp only [mergeOn, Function.update_of_ne hw]; split <;> rfl
    · simp only [Gate.act]
      have hmq : m q = false := hm q hq
      have e (b : Bool) : xorShift m (Function.update y q b) =
          Function.update (xorShift m y) q b := by
        funext w
        by_cases hw : w = q
        · subst hw; simp [xorShift, hmq]
        · simp [xorShift, Function.update_of_ne hw]
      simp only [e, xorShift, hmq, Bool.xor_false]
  | S q =>
    refine ⟨fun ψ φ => ?_, fun c ψ => ?_, fun ψ y => ?_, fun m hm ψ y => ?_⟩
    · funext x; simp only [Gate.act, Pi.add_apply]; ring
    · funext x; simp only [Gate.act, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [Gate.act, mergeOn_self]
    · simp only [Gate.act, xorShift, hm q (hg q (by simp [Gate.support])), Bool.xor_false]
  | T q =>
    refine ⟨fun ψ φ => ?_, fun c ψ => ?_, fun ψ y => ?_, fun m hm ψ y => ?_⟩
    · funext x; simp only [Gate.act, Pi.add_apply]; ring
    · funext x; simp only [Gate.act, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [Gate.act, mergeOn_self]
    · simp only [Gate.act, xorShift, hm q (hg q (by simp [Gate.support])), Bool.xor_false]
  | cnot c q hc =>
    have hc' : T c = false := hg c (by simp [Gate.support])
    have hq : T q = false := hg q (by simp [Gate.support])
    refine FreeOn.ofPermute _ (fun y w hw => ?_) (fun y y' hy w _ => ?_)
    · have : w ≠ q := fun e => by subst e; rw [hq] at hw; exact absurd hw (by decide)
      simp [flipTargets, this]
    · simp only [flipTargets, Finset.mem_singleton]
      split
      · next e => subst e; rw [hy w hq, hy c hc']
      · exact hy w (by assumption)
  | fanout c qs hc =>
    have hc' : T c = false := hg c (by simp [Gate.support])
    have hqs : ∀ q ∈ qs, T q = false := fun q hq => hg q (by simp [Gate.support, hq])
    refine FreeOn.ofPermute _ (fun y w hw => ?_) (fun y y' hy w hw => ?_)
    · have : w ∉ qs := fun e => by rw [hqs w e] at hw; exact absurd hw (by decide)
      simp [flipTargets, this]
    · simp only [flipTargets]
      split
      · rw [hy w hw, hy c hc']
      · exact hy w hw

theorem FreeOn.ofSweep {T : W → Bool} (gs : List (Gate W))
    (hg : ∀ g ∈ gs, ∀ w ∈ g.support, T w = false) : FreeOn T (sweep gs) := by
  induction gs with
  | nil => exact FreeOn.id' T
  | cons g gs ih =>
    have h := FreeOn.comp (ih fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
      (FreeOn.ofGate (T := T) g (hg g (by simp)))
    have e : Circuit.sweep (g :: gs) = fun ψ => Circuit.sweep gs (g.act ψ) := rfl
    rw [e]; exact h

/-- A native program whose gates avoid `T` is free on `T`. -/
theorem FreeOn.ofRun {T : W → Bool} (p : Program W)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ w ∈ g.support, T w = false) : FreeOn T (Circuit.run p) := by
  induction p with
  | nil => exact FreeOn.id' T
  | cons l p ih =>
    have h := FreeOn.comp (ih fun l' hl' => hp l' (List.mem_cons_of_mem _ hl'))
      (FreeOn.ofSweep (T := T) l.gates (hp l (by simp)))
    have e : Circuit.run (l :: p) = fun ψ => Circuit.run p (Circuit.sweep l.gates ψ) := rfl
    rw [e]; exact h

/-! ### Commutation with gates supported in `T` -/

theorem update_mergeOn {T : W → Bool} {q : W} (hq : T q = true) (y x : W → Bool) (b : Bool) :
    Function.update (mergeOn T y x) q b = mergeOn T (Function.update y q b) x := by
  funext w
  by_cases hw : w = q
  · subst hw; simp [mergeOn, hq]
  · simp only [mergeOn, Function.update_of_ne hw]

theorem flipTargets_mergeOn {T : W → Bool} {c : W} {qs : Finset W} (hc : T c = true)
    (hqs : ∀ q ∈ qs, T q = true) (y x : W → Bool) :
    flipTargets c qs (mergeOn T y x) = mergeOn T (flipTargets c qs y) x := by
  funext w
  simp only [flipTargets, mergeOn, hc, ite_true]
  by_cases hw : w ∈ qs
  · simp [hw, hqs w hw]
  · simp only [hw, ite_false]

omit [DecidableEq W] in
/-- The value of `O` at `y` on the slice `ψ (mergeOn T d ·)` is the value of
`O ψ` at the point `mergeOn T d y`. -/
theorem FreeOn.at_merge {T : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O) (ψ : Ket W)
    (d y : W → Bool) : O (fun x => ψ (mergeOn T d x)) y = O ψ (mergeOn T d y) := by
  rw [h.loc ψ (mergeOn T d y)]
  simp only [mergeOn_left]
  refine h.offT _ (fun x x' hx => ?_) _ _ (fun w hw => ?_)
  · congr 1; funext w; simp only [mergeOn]; split
    · rfl
    · next hw => exact hx w (by simpa using hw)
  · simp [mergeOn, hw]

/-- An operator free on `T` commutes with every native gate supported in `T`. -/
theorem FreeOn.gate_comm {T : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O) (g : Gate W)
    (hg : ∀ w ∈ g.support, T w = true) (ψ : Ket W) : g.act (O ψ) = O (g.act ψ) := by
  funext y
  rw [h.loc (g.act ψ) y]
  cases g with
  | H q =>
    have hq : T q = true := hg q (by simp [Gate.support])
    simp only [Gate.act, Slots.H]
    have e : (fun x => Slots.scale * (ψ (Function.update (mergeOn T y x) q false) +
        phase (mergeOn T y x q) * ψ (Function.update (mergeOn T y x) q true))) =
        Slots.scale • (fun x => ψ (mergeOn T (Function.update y q false) x)) +
          (Slots.scale * phase (y q)) • (fun x => ψ (mergeOn T (Function.update y q true) x)) := by
      funext x
      simp only [update_mergeOn hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mergeOn, hq,
        ite_true]
      ring
    rw [e, h.add, h.smul, h.smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.at_merge]
    have e2 (b : Bool) : mergeOn T (Function.update y q b) y = Function.update y q b := by
      funext w; simp only [mergeOn]; split
      · rfl
      · next hw =>
        have : w ≠ q := fun e => by subst e; exact hw hq
        simp [Function.update_of_ne this]
    rw [e2, e2]
    ring
  | S q =>
    have hq : T q = true := hg q (by simp [Gate.support])
    simp only [Gate.act]
    have e : (fun x => (if mergeOn T y x q = true then Complex.I else 1) * ψ (mergeOn T y x)) =
        (if y q = true then Complex.I else 1) • fun x => ψ (mergeOn T y x) := by
      funext x; simp [mergeOn, hq]
    rw [e, h.smul, Pi.smul_apply, smul_eq_mul, ← h.loc]
  | T q =>
    have hq : T q = true := hg q (by simp [Gate.support])
    simp only [Gate.act]
    have e : (fun x => (if mergeOn T y x q = true then eighthRoot else 1) * ψ (mergeOn T y x)) =
        (if y q = true then eighthRoot else 1) • fun x => ψ (mergeOn T y x) := by
      funext x; simp [mergeOn, hq]
    rw [e, h.smul, Pi.smul_apply, smul_eq_mul, ← h.loc]
  | cnot c q hc =>
    simp only [Gate.act]
    rw [funext fun x => congrArg ψ (flipTargets_mergeOn (hg c (by simp [Gate.support]))
      (by simpa [Gate.support] using hg q (by simp [Gate.support])) y x), h.at_merge]
    congr 1
    funext w; simp only [mergeOn]; split
    · rfl
    · next hw =>
      simp only [flipTargets, Finset.mem_singleton]
      split
      · next e => subst e; exact absurd (hg w (by simp [Gate.support])) hw
      · rfl
  | fanout c qs hc =>
    simp only [Gate.act]
    rw [funext fun x => congrArg ψ (flipTargets_mergeOn (hg c (by simp [Gate.support]))
      (fun q hq => hg q (by simp [Gate.support, hq])) y x), h.at_merge]
    congr 1
    funext w; simp only [mergeOn]; split
    · rfl
    · next hw =>
      simp only [flipTargets]
      split
      · next e => exact absurd (hg w (by simp [Gate.support, e])) hw
      · rfl

theorem FreeOn.sweep_comm {T : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O) (gs : List (Gate W))
    (hg : ∀ g ∈ gs, ∀ w ∈ g.support, T w = true) (ψ : Ket W) :
    sweep gs (O ψ) = O (sweep gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [sweep_cons, sweep_cons, h.gate_comm g (hg g (by simp)),
      ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))]

/-- An operator free on `T` commutes with every native program supported in
`T`. -/
theorem FreeOn.run_comm {T : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O) (p : Program W)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ w ∈ g.support, T w = true) (ψ : Ket W) :
    Circuit.run p (O ψ) = O (Circuit.run p ψ) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    rw [run_cons, run_cons, h.sweep_comm l.gates (hp l (by simp)),
      ih (fun l' hl' => hp l' (List.mem_cons_of_mem _ hl'))]

/-! ### Spectator sets -/

omit [DecidableEq W] in
/-- `FreeOn` for a set `T` inside a set `S` of spectator wires: a basis
permutation that fixes every wire of `S` and whose other outputs read only
wires outside `S`. -/
theorem FreeOn.ofPermuteS {T S : W → Bool} (hTS : ∀ w, T w = true → S w = true)
    (f : (W → Bool) → W → Bool) (hfix : ∀ y w, S w = true → f y w = y w)
    (hread : ∀ y y', (∀ w, S w = false → y w = y' w) → ∀ w, S w = false → f y w = f y' w) :
    FreeOn T (permuteKet f) := by
  refine FreeOn.ofPermute f (fun y w hw => hfix y w (hTS w hw)) fun y y' hy w hw => ?_
  have hy' : ∀ w, S w = false → y w = y' w := fun w hw' => hy w (by
    cases h : T w
    · rfl
    · rw [hTS w h] at hw'; exact absurd hw' (by decide))
  cases hS : S w
  · exact hread y y' hy' w hS
  · rw [hfix y w hS, hfix y' w hS, hy w hw]

omit [DecidableEq W] in
/-- A Boolean phase that reads no wire of `S ⊇ T` is free on `T`. -/
theorem FreeOn.ofPhaseS {T S : W → Bool} (hTS : ∀ w, T w = true → S w = true)
    (g : (W → Bool) → Bool) (hg : ∀ y y', (∀ w, S w = false → y w = y' w) → g y = g y') :
    FreeOn T (Manuscript.phaseOp g) :=
  FreeOn.ofPhase g fun y y' hy => hg y y' fun w hw => hy w (by
    cases h : T w
    · rfl
    · rw [hTS w h] at hw; exact absurd hw (by decide))

/-- A native program whose gates avoid `S ⊇ T` is free on `T`. -/
theorem FreeOn.ofRunS {T S : W → Bool} (hTS : ∀ w, T w = true → S w = true) (p : Program W)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ w ∈ g.support, S w = false) : FreeOn T (Circuit.run p) :=
  FreeOn.ofRun p fun l hl g hg w hw => by
    cases h : T w
    · rfl
    · have := hp l hl g hg w hw
      rw [hTS w h] at this; exact absurd this (by decide)

end FreeOn

/-! ## Operators applied slice-wise with a reference -/

section Lift

variable {A E : Type*} [DecidableEq A] [DecidableEq E]

/-- `O ⊗ I_E`: the operator `O` on `A`, applied slice by slice of the
reference `E`. -/
def liftE (O : Ket A → Ket A) (Φ : Ket (A ⊕ E)) : Ket (A ⊕ E) :=
  fun y => O (fun x => Φ (Sum.elim x fun e => y (.inr e))) fun w => y (.inl w)

omit [DecidableEq A] [DecidableEq E] in
/-- `O ⊗ I_E` is free on `T` and on the reference. -/
theorem FreeOn.liftE {T : A → Bool} {O : Ket A → Ket A} (h : FreeOn T O) :
    FreeOn (Sum.elim T fun _ => true) (Manuscript.liftE (E := E) O) where
  add ψ φ := by
    funext y; simp only [Manuscript.liftE, Pi.add_apply]; exact congrFun (h.add _ _) _
  smul c ψ := by
    funext y; simp only [Manuscript.liftE, Pi.smul_apply]; exact congrFun (h.smul c _) _
  loc ψ y := by
    simp only [Manuscript.liftE]
    rw [h.loc (fun x => ψ (Sum.elim x fun e => y (.inr e)))]
    congr 1
    funext x
    congr 1
    funext w
    rcases w with a | e
    · simp only [mergeOn, Sum.elim_inl]; by_cases hT : T a = true <;> simp [hT]
    · simp [mergeOn]
  shift m hm ψ y := by
    simp only [Manuscript.liftE]
    have hm' : SuppT T (fun a => m (.inl a)) := fun a ha => hm (.inl a) ha
    have e : (fun x => ψ (xorShift m (Sum.elim x fun e => y (.inr e)))) =
        fun x => ψ (Sum.elim (xorShift (fun a => m (.inl a)) x) fun e => xorShift m y (.inr e)) := by
      funext x
      congr 1
      funext w
      rcases w with a | e <;> simp [xorShift]
    rw [e, h.shift (fun a => m (.inl a)) hm' (fun x => ψ (Sum.elim x fun e => xorShift m y (.inr e)))]
    rfl

end Lift

/-! ## A layer of coherent Bell measurements -/

section BellLayer

variable {W Y : Type*} [DecidableEq W] [DecidableEq Y] [Fintype Y]

/-- One Bell measurement, as a sum over the measured input bit `c`:
`⟨y| 𝓑_{a,b} |Ψ⟩ = Σ_c 2^{-1/2} (-1)^{β c} Ψ(y[a ↦ c, b ↦ c ⊕ α])`
(`β = y a`, `α = y b`). -/
theorem bellMeasure_sum (a b : W) (h : a ≠ b) (Ψ : Ket W) (y : W → Bool) :
    run (Teleport.bellMeasure a b h) Ψ y = ∑ c : Bool, scale * phase (y a && c) *
      Ψ (Function.update (Function.update y a c) b (xor c (y b))) := by
  rw [Teleport.bellMeasure_branch]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_bool]
  cases c <;> cases y a <;> cases y b <;> simp [Teleportation.bra, phase]

variable (u v : Y → W)

/-- The basis word fed into a layer of Bell measurements on the pairs
`(u a, v a)`, `a ∈ l`, when the output is `y` and the measured inputs are `x`:
`u a ↦ x a`, `v a ↦ x a ⊕ y (v a)`. -/
def bellUpd : List Y → (W → Bool) → (Y → Bool) → W → Bool
  | [], y, _ => y
  | a :: l, y, x => Function.update (Function.update (bellUpd l y x) (u a) (x a)) (v a)
      (xor (x a) (y (v a)))

/-- The words supported in `l`. -/
def suppL (l : List Y) : Finset (Y → Bool) :=
  Finset.univ.filter fun x => ∀ b, b ∉ l → x b = false

variable {u v}

omit [Fintype Y] in
theorem bellUpd_update (l : List Y) (a : Y) (ha : a ∉ l) (y : W → Bool) (x : Y → Bool)
    (c : Bool) : bellUpd u v l y (Function.update x a c) = bellUpd u v l y x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at ha
    simp only [bellUpd, ih ha.2, Function.update_of_ne (Ne.symm ha.1)]

omit [Fintype Y] [DecidableEq Y] in
theorem bellUpd_out (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ a b, u a ≠ v b) (l : List Y) (y : W → Bool) (x : Y → Bool)
    (a : Y) (ha : a ∉ l) :
    bellUpd u v l y x (u a) = y (u a) ∧ bellUpd u v l y x (v a) = y (v a) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at ha
    obtain ⟨h1, h2⟩ := ih ha.2
    have hab : a ≠ b := ha.1
    simp only [bellUpd]
    refine ⟨?_, ?_⟩
    · rw [Function.update_of_ne (huv a b), Function.update_of_ne (hu.ne hab), h1]
    · rw [Function.update_of_ne (hv.ne hab), Function.update_of_ne (Ne.symm (huv b a)), h2]

omit [Fintype Y] in
theorem bellUpd_in (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ a b, u a ≠ v b) (l : List Y) (hl : l.Nodup) (y : W → Bool) (x : Y → Bool)
    (a : Y) (ha : a ∈ l) :
    bellUpd u v l y x (u a) = x a ∧ bellUpd u v l y x (v a) = xor (x a) (y (v a)) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [bellUpd]
    by_cases hab : a = b
    · subst hab
      refine ⟨?_, by simp⟩
      rw [Function.update_of_ne (huv a a), Function.update_self]
    · have ha' : a ∈ l := by simpa [hab] using ha
      obtain ⟨h1, h2⟩ := ih (List.nodup_cons.mp hl).2 ha'
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (huv a b), Function.update_of_ne (hu.ne hab), h1]
      · rw [Function.update_of_ne (hv.ne hab), Function.update_of_ne (Ne.symm (huv b a)), h2]

omit [Fintype Y] [DecidableEq Y] in
theorem bellUpd_other (l : List Y) (y : W → Bool) (x : Y → Bool) (w : W)
    (hw : ∀ a, u a ≠ w ∧ v a ≠ w) : bellUpd u v l y x w = y w := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [bellUpd]
    rw [Function.update_of_ne (Ne.symm (hw b).2), Function.update_of_ne (Ne.symm (hw b).1), ih]

omit [DecidableEq W] in
theorem sum_suppL_cons (l : List Y) (a : Y) (ha : a ∉ l) (g : (Y → Bool) → ℂ) :
    ∑ x ∈ suppL l, ∑ c : Bool, g (Function.update x a c) = ∑ x ∈ suppL (a :: l), g x := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => Function.update p.1 a p.2)
    (fun x => (Function.update x a false, x a)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simp only [suppL, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hp
    simp only [suppL, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, not_or]
    intro b hb
    rw [Function.update_of_ne hb.1]
    exact hp b hb.2
  · intro x hx
    simp only [suppL, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
      not_or] at hx
    simp only [suppL, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true]
    intro b hb
    by_cases e : b = a
    · subst e; simp
    · rw [Function.update_of_ne e]; exact hx b ⟨e, hb⟩
  · intro p hp
    simp only [suppL, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hp
    simp only [Function.update_idem, Function.update_self]
    rw [show (false : Bool) = p.1 a from (hp a ha).symm, Function.update_eq_self]
  · intro x _
    simp

/-- **A layer of Bell measurements**, as a sum over the measured inputs:
`⟨y| ∏_{a ∈ l} 𝓑_{u a, v a} |Φ⟩ = Σ_x ∏_a 2^{-1/2} (-1)^{β_a x_a} Φ(y[u ↦ x, v ↦ x ⊕ α])`. -/
theorem run_bellLayer (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ a b, u a ≠ v b) (l : List Y) (hl : l.Nodup) (Φ : Ket W) (y : W → Bool) :
    run (l.flatMap fun a => Teleport.bellMeasure (u a) (v a) (huv a a)) Φ y =
      ∑ x ∈ suppL l, (l.map fun a => scale * phase (y (u a) && x a)).prod *
        Φ (bellUpd u v l y x) := by
  induction l generalizing Φ with
  | nil =>
    simp only [List.flatMap_nil, run_nil, List.map_nil, List.prod_nil, one_mul, bellUpd]
    rw [Finset.sum_eq_single (fun _ => false)]
    · intro x hx hne
      exact absurd (funext fun b => by
        simp only [suppL, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx b (by simp)) hne
    · intro h; exact absurd (by simp [suppL]) h
  | cons a l ih =>
    have ha : a ∉ l := (List.nodup_cons.mp hl).1
    rw [List.flatMap_cons, run_append, ih (List.nodup_cons.mp hl).2]
    rw [← sum_suppL_cons l a ha]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h1, h2⟩ := bellUpd_out hu hv huv l y x a ha
    rw [bellMeasure_sum, h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hxa : x a = false := by
      simp only [suppL, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx a ha
    have hprod : (l.map fun b => scale * phase (y (u b) && Function.update x a c b)) =
        l.map fun b => scale * phase (y (u b) && x b) := by
      refine List.map_congr_left fun b hb => ?_
      have hba : b ≠ a := by rintro rfl; exact ha hb
      rw [Function.update_of_ne hba]
    simp only [List.map_cons, List.prod_cons, hprod, bellUpd, bellUpd_update l a ha,
      Function.update_self]
    ring

end BellLayer

namespace Pair

open Bank Slots SwitchedReadout

namespace PairData

namespace PairWire

variable {P : PairData}

/-- The wires `P_res` never touches: the measured inputs (`data`), the Bell
ports (`port`) and the label targets (`lab`). -/
def isSpect : PairWire P → Bool
  | .data _ => true
  | .port _ => true
  | .lab _ => true
  | _ => false

/-- The wires of the Bell measurement `𝓑`: the measured inputs and the Bell
ports. -/
def isBell : PairWire P → Bool
  | .data _ => true
  | .port _ => true
  | _ => false

theorem isBell_spect (w : PairWire P) (h : w.isBell = true) : w.isSpect = true := by
  cases w <;> first | rfl | exact absurd h (by simp [isBell])

theorem isData_spect (w : PairWire P) (h : w.isData = true) : w.isSpect = true := by
  cases w <;> first | rfl | exact absurd h (by simp [isData, dataY])

/-- The label targets `W_lab`. -/
def isLab : PairWire P → Bool
  | .lab _ => true
  | _ => false

/-- The wires other than the label targets. -/
abbrev notLab (w : PairWire P) : Bool := !w.isLab

theorem isLab_spect (w : PairWire P) (h : w.isLab = true) : w.isSpect = true := by
  cases w <;> first | rfl | exact absurd h (by simp [isLab])

end PairWire

variable (P : PairData)

theorem prepWire1_spect (i : P.T1) (p : Fin (P.k1 i)) : (P.prepWire1 i p).isSpect = false := by
  unfold prepWire1; split <;> rfl

theorem outerSwMap_fix (y : PairWire P → Bool) (w : PairWire P) (hw : w.isSpect = true) :
    P.outerSwMap y w = y w := by
  cases w <;> first | rfl | exact absurd hw (by simp [PairWire.isSpect])

theorem outerSwMap_read (y y' : PairWire P → Bool) (h : ∀ w, w.isSpect = false → y w = y' w)
    (w : PairWire P) (hw : w.isSpect = false) : P.outerSwMap y w = P.outerSwMap y' w := by
  cases w with
  | outer1 i p =>
    obtain ⟨S, j⟩ := p
    simp only [outerSwMap]
    have e : (fun p => y (P.prepWire1 i p)) = fun p => y' (P.prepWire1 i p) :=
      funext fun p => h _ (P.prepWire1_spect i p)
    rw [e]; exact h _ rfl
  | outer2 i p =>
    obtain ⟨S, j⟩ := p
    simp only [outerSwMap]
    have e : (fun p => y (P.prepWire2 i p)) = fun p => y' (P.prepWire2 i p) :=
      funext fun p => h _ rfl
    rw [e]; exact h _ rfl
  | _ => exact h _ hw

theorem innerSwMap_fix (y : PairWire P → Bool) (w : PairWire P) (hw : w.isSpect = true) :
    P.innerSwMap y w = y w := by
  cases w <;> first | rfl | exact absurd hw (by simp [PairWire.isSpect])

theorem innerSwMap_read (y y' : PairWire P → Bool) (h : ∀ w, w.isSpect = false → y w = y' w)
    (w : PairWire P) (hw : w.isSpect = false) : P.innerSwMap y w = P.innerSwMap y' w := by
  cases w with
  | inner i S τ r p =>
    obtain ⟨Sin, j⟩ := p
    simp only [innerSwMap, innerCtrl]
    rw [h (P.tauJ1 _) rfl, h (P.tauJ2 _) rfl]
    exact h _ rfl
  | _ => exact h _ hw

theorem uFMap_fix (y : PairWire P → Bool) (w : PairWire P) (hw : w.isSpect = true) :
    P.uFMap y w = y w := by
  apply shiftMap_outside
  cases w <;> first | rfl | exact absurd hw (by simp [PairWire.isSpect])

theorem uFMap_read (y y' : PairWire P → Bool) (h : ∀ w, w.isSpect = false → y w = y' w)
    (w : PairWire P) (hw : w.isSpect = false) : P.uFMap y w = P.uFMap y' w := by
  simp only [uFMap, shiftMap]
  rw [h w hw]
  congr 2
  apply eval_congr
  intro t ht v hv
  have := P.Φ_reads w t ht v hv
  apply h
  cases v <;> simp_all [PairWire.isInner, PairWire.isSpect]

theorem uBell_spect (j1 j2 : PairWire P) (h : j1 ≠ j2) (h1 : j1.isSpect = false)
    (h2 : j2.isSpect = false) :
    ∀ l ∈ Kernels.uBell j1 j2 h, ∀ g ∈ l.gates, ∀ w ∈ g.support, w.isSpect = false := by
  intro l hl g hg w hw
  simp only [Kernels.uBell, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
    rcases hw with rfl | rfl <;> assumption

theorem uBellInv_spect (j1 j2 : PairWire P) (h : j1 ≠ j2) (h1 : j1.isSpect = false)
    (h2 : j2.isSpect = false) :
    ∀ l ∈ Kernels.uBellInv j1 j2 h, ∀ g ∈ l.gates, ∀ w ∈ g.support, w.isSpect = false := by
  intro l hl g hg w hw
  simp only [Kernels.uBellInv, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
    rcases hw with rfl | rfl <;> assumption

theorem bellConjProg_spect :
    ∀ l ∈ P.bellConjProg, ∀ g ∈ l.gates, ∀ w ∈ g.support, w.isSpect = false := by
  intro l hl
  obtain ⟨x, _, hl⟩ := List.mem_flatMap.mp hl
  exact P.uBell_spect _ _ _ rfl rfl l hl

theorem bellConjInvProg_spect :
    ∀ l ∈ P.bellConjInvProg, ∀ g ∈ l.gates, ∀ w ∈ g.support, w.isSpect = false := by
  intro l hl
  obtain ⟨x, _, hl⟩ := List.mem_flatMap.mp hl
  exact P.uBellInv_spect _ _ _ rfl rfl l hl

theorem boundary_oddCat_spect :
    ∀ l ∈ [TerminalChain.boundary P.oddCat], ∀ g ∈ l.gates, ∀ w ∈ g.support,
      w.isSpect = false := by
  intro l hl g hg w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  obtain ⟨v, hv, rfl⟩ := mem_boundary_gates hg
  simp only [Gate.support, Finset.mem_singleton] at hw
  subst hw
  cases w <;> first | rfl | exact absurd hv (by simp [oddCat])

theorem q0All_reads : ∀ t ∈ P.q0All, ∀ w ∈ t, w.isSpect = false := by
  intro t ht w hw
  obtain ⟨p, hp, ht⟩ := List.mem_flatten.mp ht
  simp only [List.mem_append, List.mem_map] at hp
  rcases hp with (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩ <;>
    obtain ⟨r, rfl⟩ := mem_edgePoly ht hw <;> rfl

/-- `U_sw` never touches the measured inputs, the Bell ports or the label
targets. -/
theorem uSwOp_freeOn (T : PairWire P → Bool) (hT : ∀ w, T w = true → w.isSpect = true) :
    FreeOn T P.uSwOp := by
  have e : P.uSwOp = fun ψ => run P.bellConjInvProg (P.innerSwOp (run P.bellConjProg
      (P.outerSwOp ψ))) := rfl
  rw [e]
  refine FreeOn.comp (FreeOn.ofRunS hT _ P.bellConjInvProg_spect) (FreeOn.comp ?_
    (FreeOn.comp (FreeOn.ofRunS hT _ P.bellConjProg_spect) ?_))
  · exact FreeOn.ofPermuteS hT P.innerSwMap P.innerSwMap_fix P.innerSwMap_read
  · exact FreeOn.ofPermuteS hT P.outerSwMap P.outerSwMap_fix P.outerSwMap_read

/-- `C_{Q_0}` never touches the measured inputs, the Bell ports or the label
targets. -/
theorem cQ0Op_freeOn (T : PairWire P → Bool) (hT : ∀ w, T w = true → w.isSpect = true) :
    FreeOn T P.cQ0Op := by
  have e : P.cQ0Op = fun ψ => phaseOp (eval P.q0All)
      (run [TerminalChain.boundary P.oddCat] ψ) := rfl
  rw [e]
  refine FreeOn.comp (FreeOn.ofPhaseS hT _ fun y y' h => ?_)
    (FreeOn.ofRunS hT _ P.boundary_oddCat_spect)
  exact eval_congr _ fun t ht w hw => h w (P.q0All_reads t ht w hw)

/-- `U_F` never touches the measured inputs, the Bell ports or the label
targets. -/
theorem uFOp_freeOn (T : PairWire P → Bool) (hT : ∀ w, T w = true → w.isSpect = true) :
    FreeOn T P.uFOp :=
  FreeOn.ofPermuteS hT P.uFMap P.uFMap_fix P.uFMap_read

/-- **`lem:general-merge`(a)**: `P_res = U_F C_{Q_0} U_sw` never touches the
measured inputs, the Bell ports or the label targets: it is free on every set
of such wires. -/
theorem prepOp_freeOn (T : PairWire P → Bool) (hT : ∀ w, T w = true → w.isSpect = true) :
    FreeOn T P.prepOp := by
  have e : P.prepOp = fun ψ => P.uFOp (P.cQ0Op (P.uSwOp ψ)) := rfl
  rw [e]
  exact FreeOn.comp (P.uFOp_freeOn T hT)
    (FreeOn.comp (P.cQ0Op_freeOn T hT) (P.uSwOp_freeOn T hT))

section Mem

variable {α β : Type*}

omit P in
theorem mem_prodPoly {ps : List (Poly β)} {t : List β} (ht : t ∈ prodPoly ps) {w : β}
    (hw : w ∈ t) : ∃ p ∈ ps, ∃ s ∈ p, w ∈ s := by
  induction ps generalizing t with
  | nil =>
    simp only [prodPoly, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; simp at hw
  | cons p ps ih =>
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp hw with h | h
    · exact ⟨p, by simp, a, ha, h⟩
    · obtain ⟨q, hq, s, hs, hw⟩ := ih hb h
      exact ⟨q, by simp [hq], s, hs, hw⟩

omit P in
/-- A variable of a substituted polynomial `p ∘ σ` comes from `σ a` for a
variable `a` of `p`. -/
theorem mem_subst {σ : α → Poly β} {p : Poly α} {t : List β} (ht : t ∈ subst σ p) {w : β}
    (hw : w ∈ t) : ∃ u ∈ p, ∃ a ∈ u, ∃ s ∈ σ a, w ∈ s := by
  obtain ⟨u, hu, ht⟩ := mem_sum_map ht
  obtain ⟨q, hq, s, hs, hw⟩ := mem_prodPoly ht hw
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact ⟨u, hu, a, ha, s, hs, hw⟩

end Mem

/-! ## Polynomials that read only some pair wires -/

/-- Every pair wire read by `p` satisfies `s` (the preceding transcript is
free). -/
def ReadsIn (s : PairWire P → Bool) (p : Poly (PairWire P ⊕ P.Prev)) : Prop :=
  ∀ t ∈ p, ∀ v ∈ t, ∀ w, v = Sum.inl w → s w = true

variable {P}

theorem ReadsIn.append {s : PairWire P → Bool} {p q : Poly (PairWire P ⊕ P.Prev)}
    (hp : P.ReadsIn s p) (hq : P.ReadsIn s q) : P.ReadsIn s (p ++ q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h

theorem ReadsIn.mul {s : PairWire P → Bool} {p q : Poly (PairWire P ⊕ P.Prev)}
    (hp : P.ReadsIn s p) (hq : P.ReadsIn s q) : P.ReadsIn s (mul p q) := by
  intro t ht v hv
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp ht
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  rcases List.mem_append.mp hv with h | h
  · exact hp a ha v h
  · exact hq b hb v h

theorem ReadsIn.sum_map {s : PairWire P → Bool} {ι : Type*} (l : List ι)
    (f : ι → Poly (PairWire P ⊕ P.Prev)) (h : ∀ i ∈ l, P.ReadsIn s (f i)) :
    P.ReadsIn s (sum (l.map f)) := by
  intro t ht
  obtain ⟨i, hi, ht⟩ := mem_sum_map ht
  exact h i hi t ht

theorem ReadsIn.nil (s : PairWire P → Bool) : P.ReadsIn s [] := by
  intro t ht; simp at ht

theorem ReadsIn.lit {s : PairWire P → Bool} {w : PairWire P} (hw : s w = true) :
    P.ReadsIn s (lit (.inl w)) := by
  intro t ht v hv w' hv'
  simp only [Bank.lit, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  subst hv
  cases hv'
  exact hw

theorem ReadsIn.rename_inr (s : PairWire P → Bool) (p : Poly P.Prev) :
    P.ReadsIn s (rename Sum.inr p) := by
  intro t ht v hv w hw
  simp only [rename, List.mem_map] at ht
  obtain ⟨t', _, rfl⟩ := ht
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
  cases hw

theorem ReadsIn.rename_inl {s : PairWire P → Bool} {p : Poly (PairWire P)}
    (h : ∀ t ∈ p, ∀ w ∈ t, s w = true) : P.ReadsIn s (rename Sum.inl p) := by
  intro t ht v hv w hw
  simp only [rename, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hv
  injection hw with hw
  subst hw
  exact h t' ht' _ hw'

theorem ReadsIn.eval_eq {s : PairWire P → Bool} {p : Poly (PairWire P ⊕ P.Prev)}
    (hp : P.ReadsIn s p) {x x' : PairWire P → Bool} (h : ∀ w, s w = true → x w = x' w)
    (σ : P.Prev → Bool) : eval p (Sum.elim x σ) = eval p (Sum.elim x' σ) := by
  apply eval_congr
  intro t ht v hv
  rcases v with w | q
  · exact h w (hp t ht _ hv w rfl)
  · rfl

variable (P)

/-! ### The combined diagonal reads the label targets only in the label write -/


theorem v0_notLab (a : P.Y) : P.ReadsIn PairWire.notLab (P.v0 a) :=
  (ReadsIn.lit rfl).append (ReadsIn.rename_inr _ _)

theorem labelVal1_notLab (i : P.T1) (p : Fin (P.k1 i)) : P.ReadsIn PairWire.notLab (P.labelVal1 i p) := by
  unfold labelVal1
  split
  · exact P.v0_notLab _
  · exact ReadsIn.lit rfl

theorem switch_notLab (l : Lit P) (q : Fin l.t) : P.ReadsIn PairWire.notLab (l.slots q).switch := by
  cases l with
  | beta1 a => exact ReadsIn.lit rfl
  | erase a => exact ReadsIn.nil _
  | alpha2 a => exact ReadsIn.lit rfl
  | pair i1 T u =>
    fin_cases q <;> exact ReadsIn.nil _
  | edge i1 T u v p =>
    fin_cases q
    · exact ReadsIn.nil _
    · exact ReadsIn.nil _
    · exact P.labelVal1_notLab _ _

theorem G_notLab (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) :
    ∀ t ∈ P.G i T, ∀ w ∈ t, PairWire.notLab w = true := by
  intro t ht w hw
  obtain ⟨u, -, hs⟩ := mem_sum_map ht
  obtain ⟨q, hq, s', hs', hw'⟩ := mem_prodPoly hs hw
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
  rcases List.mem_append.mp hs' with hs' | hs'
  · simp only [Bank.lit, List.mem_cons, List.not_mem_nil, or_false] at hs'
    subst hs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    rfl
  · have := P.Φ_reads _ s' hs' w hw'
    cases w <;> simp_all [PairWire.isInner, PairWire.isLab]

theorem κ1Sw_notLab : P.ReadsIn PairWire.notLab P.κ1Sw :=
  ReadsIn.sum_map _ _ fun _ _ =>
    (P.labelVal1_notLab _ _).mul (ReadsIn.rename_inl (P.G_notLab _ _))

theorem innerSw_notLab : P.ReadsIn PairWire.notLab P.innerSw := by
  refine ReadsIn.sum_map _ _ fun z _ => (P.switch_notLab _ _).mul (ReadsIn.rename_inl ?_)
  intro t ht w hw
  obtain ⟨r, rfl⟩ := mem_edgePoly ht hw
  rfl

/-- Flipping the label target `t_a` toggles the label write by `v_{0,a}`
(`(-1)^{v_0 · t_lab}`). -/
theorem eval_labWrite_flip (a : {a : P.Y // P.side a = .y0}) (x : PairWire P → Bool)
    (σ : P.Prev → Bool) :
    eval P.labWrite (Sum.elim (xorShift (fun w => decide (w = .lab a)) x) σ) =
      xor (eval P.labWrite (Sum.elim x σ)) (eval (P.v0 a.1) (Sum.elim x σ)) := by
  apply bZ_inj
  have hv (b : P.Y) : eval (P.v0 b) (Sum.elim (xorShift (fun w => decide (w = .lab a)) x) σ) =
      eval (P.v0 b) (Sum.elim x σ) := by
    refine (P.v0_notLab b).eval_eq (fun w hw => ?_) σ
    have : w ≠ .lab a := by
      rintro rfl; simp [PairWire.isLab] at hw
    simp [xorShift, this]
  simp only [labWrite, bZ_xor, bZ_eval_sum, List.map_map, Function.comp_def, eval_mul,
    bZ_and, hv, eval_lit, Sum.elim_inl]
  rw [Finset.sum_map_toList, Finset.sum_map_toList]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single a]
  · simp only [xorShift, decide_true, Bool.xor_true]
    generalize bZ (eval (P.v0 ↑a) (Sum.elim x σ)) = c
    cases x (PairWire.lab a) <;> simp [bZ]
  · intro b _ hb
    have : (PairWire.lab b : PairWire P) ≠ .lab a := fun e => hb (by cases e; rfl)
    simp [xorShift, this]
  · simp

theorem eval_dComb_flip (a : {a : P.Y // P.side a = .y0}) (x : PairWire P → Bool)
    (σ : P.Prev → Bool) :
    eval P.dComb (Sum.elim (xorShift (fun w => decide (w = .lab a)) x) σ) =
      xor (eval P.dComb (Sum.elim x σ)) (eval (P.v0 a.1) (Sum.elim x σ)) := by
  have hx : ∀ w, PairWire.notLab w = true → xorShift (fun w => decide (w = .lab a)) x w = x w := by
    intro w hw
    have : w ≠ .lab a := by
      rintro rfl; simp [PairWire.isLab] at hw
    simp [xorShift, this]
  simp only [dComb, Junction.eval_sum, List.map_cons, List.map_nil]
  rw [P.κ1Sw_notLab.eval_eq hx, P.innerSw_notLab.eval_eq hx, eval_labWrite_flip]
  simp only [Junction.parity, List.foldr_cons, List.foldr_nil, Bool.xor_false]
  cases eval P.κ1Sw (Sum.elim x σ) <;> cases eval P.innerSw (Sum.elim x σ) <;>
    cases eval P.labWrite (Sum.elim x σ) <;> simp

/-! ## The resource never reads the label targets -/

theorem portAmp_congr (a : P.Y) {y y' : PairWire P → Bool}
    (h : ∀ w, w.isLab = false → y w = y' w) : P.portAmp a y = P.portAmp a y' := by
  unfold portAmp
  split <;> rw [h (.port a) rfl, h (.work a) rfl]
  rw [h (.pre _) rfl]

theorem resAmp_congr {y y' : PairWire P → Bool} (h : ∀ w, w.isLab = false → y w = y' w) :
    P.resAmp y = P.resAmp y' := by
  have e1 : ∀ i, (fun w => y (.outer1 i w)) = fun w => y' (.outer1 i w) :=
    fun i => funext fun w => h _ rfl
  have e2 : ∀ i, (fun w => y (.outer2 i w)) = fun w => y' (.outer2 i w) :=
    fun i => funext fun w => h _ rfl
  have e3 : ∀ x, (fun w => y (P.kinWire x w)) = fun w => y' (P.kinWire x w) :=
    fun x => funext fun w => h _ rfl
  simp only [resAmp, fun a => P.portAmp_congr a h, e1, e2, e3]

end PairData

end Pair

end DepthReduction.Manuscript
