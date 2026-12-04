module

public import DepthReduction.CoherentWrite

/-! # Generic operator tools for the manuscript

Amplitude-level identities used throughout the formalization of the
manuscript (arXiv v1). All identities hold on arbitrary,
unnormalised kets `Ket W = (W → Bool) → ℂ`.

* Hadamards on a set of wires (`TerminalChain.boundary`): closed form and
  self-inverse property.
* Sequential composition of clean implementations carrying global phases.
* Basis permutations `U_F` and their commutation with Boolean phases
  (Step 3 of `sec:merge-two`); the shift map `F(y₁,y₂) = (y₁ + Φ(y₂), y₂)`.
* The pop-out rule `ZH = HX` with a control (Step 2 of `sec:merge-two`),
  for one wire and for a whole Hadamard layer.
* The X-shift of a diagonal (Step 1 of `sec:merge-two`).
* Writing Boolean polynomials onto fresh targets (`sec:relay`).

Operator conventions. A ket is an amplitude function, and an operator `O`
acts by `(O ψ) x = ⟨x|O|ψ⟩`. A Boolean phase `(-1)^g` is
`phaseOp g ψ = fun x => (-1)^{g x} ψ x`. The permutation unitary
`U_F |y⟩ = |F y⟩` of a bijection `F` acts by `(U_F ψ) x = ψ (F⁻¹ x)`; for an
involution this is `permuteKet F ψ = fun x => ψ (F x)`.
-/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Bank Slots

variable {W : Type*}

/-! ## Boolean phases and basis kets -/

/-- The diagonal operator with a complex amplitude `c x` on the basis state `x`. -/
def diagOp (c : (W → Bool) → ℂ) (ψ : Ket W) : Ket W := fun x => c x * ψ x

/-- The Boolean phase `(-1)^g`. -/
def phaseOp (g : (W → Bool) → Bool) (ψ : Ket W) : Ket W := fun x => phase (g x) * ψ x

theorem action_eq_phaseOp (p : Poly W) : NativeBank.action p = phaseOp (eval p) := rfl

/-- The computational basis ket `|v⟩`. -/
noncomputable def ket (v : W → Bool) : Ket W := fun y => by
  classical exact if y = v then 1 else 0

/-- `ket` agrees with the existing `NativeBank.basis`. -/
theorem ket_eq_basis (v : W → Bool) : ket v = NativeBank.basis v := rfl

theorem phase_xor (a b : Bool) : phase (xor a b) = phase a * phase b := by
  cases a <;> cases b <;> norm_num [phase]

/-- A product of Boolean phases is `(-1)` to the number of true factors. -/
theorem prod_phase {ι : Type*} (S : Finset ι) (f : ι → Bool) :
    ∏ i ∈ S, phase (f i) = (-1 : ℂ) ^ (S.filter (fun i => f i)).card := by
  classical
  simp only [phase]
  rw [Finset.prod_ite]
  simp

/-! ## (1) Hadamards on a set of wires -/

section Hadamard

variable [DecidableEq W] [Fintype W]

/-- One-wire factor of the Hadamard kernel: `⟨a|H|b⟩` on a wire carrying a
Hadamard, `⟨a|b⟩` otherwise. -/
noncomputable def hFactor (on a b : Bool) : ℂ :=
  if on then scale * phase (a && b) else if b = a then 1 else 0

/-- The matrix entry `⟨x|H_s|y⟩` of Hadamards on the wires `s`. -/
noncomputable def hKernel (s : W → Bool) (x y : W → Bool) : ℂ :=
  ∏ w, hFactor (s w) (x w) (y w)

private theorem kernel_step (s : W → Bool) (q : W) (hq : s q = false) (x y : W → Bool) :
    scale * (hKernel s (Function.update x q false) y +
        phase (x q) * hKernel s (Function.update x q true) y) =
      hKernel (fun w => s w || decide (w = q)) x y := by
  let rest := ∏ w ∈ Finset.univ.erase q, hFactor (s w) (x w) (y w)
  have at_q (c : Bool) : hKernel s (Function.update x q c) y = hFactor false c (y q) * rest := by
    rw [hKernel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    simp only [Function.update_self, hq]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have out : hKernel (fun w => s w || decide (w = q)) x y = hFactor true (x q) (y q) * rest := by
    rw [hKernel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    simp only [decide_true, Bool.or_true]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  rw [at_q, at_q, out]
  cases x q <;> cases y q <;> simp [hFactor, phase]

/-- Hadamards on a duplicate-free list of wires, in any order, act by the
kernel `hKernel`. -/
theorem sweep_hadamards (l : List W) (nd : l.Nodup) (ψ : Ket W) :
    sweep (l.map Gate.H) ψ = fun x => ∑ y, hKernel (fun w => decide (w ∈ l)) x y * ψ y := by
  induction l using List.reverseRecOn with
  | nil =>
    funext x
    have k (y : W → Bool) : hKernel (fun _ => false) x y = if y = x then 1 else 0 := by
      simp only [hKernel, hFactor, Bool.false_eq_true, ite_false]
      by_cases e : y = x
      · subst e; simp
      · simp only [e, ite_false]
        obtain ⟨w, hw⟩ : ∃ w, y w ≠ x w := by
          by_contra! h; exact e (funext h)
        exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])
    simp [k]
  | append_singleton l q ih =>
    have hq : q ∉ l := by
      intro h; have := List.nodup_append.mp nd; exact this.2.2 q h q (by simp) rfl
    have ndl : l.Nodup := (List.nodup_append.mp nd).1
    rw [List.map_append, sweep_append, ih ndl]
    funext x
    simp only [List.map_cons, List.map_nil, sweep_cons, sweep_nil, Gate.act, Slots.H]
    have sets : (fun w => decide (w ∈ l ++ [q])) = fun w => decide (w ∈ l) || decide (w = q) := by
      funext w; simp
    rw [sets]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [← kernel_step (fun w => decide (w ∈ l)) q (by simpa using hq)]
    ring

theorem boundary_sweep (s : W → Bool) (ψ : Ket W) :
    run [TerminalChain.boundary s] ψ = fun x => ∑ y, hKernel s x y * ψ y := by
  rw [run_singleton]
  change sweep ((Finset.univ.filter (fun w => s w)).toList.map Gate.H) ψ = _
  rw [sweep_hadamards _ (Finset.nodup_toList _)]
  have : (fun w => decide (w ∈ (Finset.univ.filter (fun w => s w)).toList)) = s := by
    funext w; simp
  rw [this]

/-- Closed form of one kernel entry. -/
theorem hKernel_eq (s : W → Bool) (x y : W → Bool) :
    hKernel s x y =
      if ∀ w, s w = false → y w = x w then
        scale ^ (Finset.univ.filter (fun w => s w)).card *
          (-1 : ℂ) ^ (Finset.univ.filter (fun w => s w && x w && y w)).card
      else 0 := by
  rw [hKernel]
  simp only [hFactor]
  rw [Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_const, prod_phase, Finset.prod_boole,
    Finset.filter_filter]
  have card : (Finset.univ.filter (fun w => s w = true ∧ (x w && y w) = true)) =
      Finset.univ.filter (fun w => (s w && x w && y w) = true) := by
    ext w; simp [Bool.and_assoc]
  have agree : (∀ i ∈ Finset.univ.filter (fun w => ¬ s w = true), y i = x i) ↔
      ∀ w, s w = false → y w = x w := by simp
  rw [card]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (agree.mp h1) h2
  · exact absurd (agree.mpr h2) h1
  · ring

/-- Hadamards on the wires `s` (the layers `H_{Y_j}` of `def:hd-chain` and
`H_{Y_1}` of `sec:merge-two`), as the native one-layer program
`TerminalChain.boundary s`:
`H_s ψ (x) = (√2/2)^{|s|} Σ_{y agreeing with x off s} (-1)^{Σ_{w ∈ s} x_w y_w} ψ(y)`. -/
theorem boundary_apply (s : W → Bool) (ψ : Ket W) (x : W → Bool) :
    run [TerminalChain.boundary s] ψ x =
      scale ^ (Finset.univ.filter (fun w => s w)).card *
        ∑ y ∈ Finset.univ.filter (fun y : W → Bool => ∀ w, s w = false → y w = x w),
          (-1 : ℂ) ^ (Finset.univ.filter (fun w => s w && x w && y w)).card * ψ y := by
  rw [boundary_sweep, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [hKernel_eq]
  split_ifs <;> ring

private theorem hFactor_twice (on a c : Bool) :
    ∑ b, hFactor on a b * hFactor on b c = if c = a then 1 else 0 := by
  have h := scale_sq
  cases on <;> cases a <;> cases c <;> simp [hFactor, phase] <;> linear_combination 2 * h

theorem hKernel_twice (s : W → Bool) (x z : W → Bool) :
    ∑ y, hKernel s x y * hKernel s y z = if z = x then 1 else 0 := by
  simp only [hKernel, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun w b => hFactor (s w) (x w) b * hFactor (s w) b (z w))]
  simp only [hFactor_twice]
  rw [Fintype.prod_boole]
  simp only [funext_iff]

/-- Applying the same Hadamard layer twice is the identity (`H_s H_s = I`,
used in `sec:merge-two` and `sec:relay`). -/
theorem boundary_twice (s : W → Bool) (ψ : Ket W) :
    run [TerminalChain.boundary s] (run [TerminalChain.boundary s] ψ) = ψ := by
  rw [boundary_sweep, boundary_sweep]
  funext x
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hKernel_twice]
  simp

end Hadamard

/-! ## (2) Sequential composition of clean implementations -/

section Clean

variable {L A B : Type*} [DecidableEq L] [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

omit [DecidableEq L] [DecidableEq A] in
theorem cleanInput_smul (c : ℂ) (ψ : Ket L) : cleanInput (A := A) (c • ψ) = c • cleanInput ψ := by
  funext y
  by_cases h : ∀ i, y (.inr i) = false <;> simp [cleanInput, h]

/-- Native programs act linearly; in particular they commute with scalars. -/
theorem run_smul {V : Type*} [DecidableEq V] (p : Program V) (c : ℂ) (ψ : Ket V) :
    run p (c • ψ) = c • run p ψ := by
  rw [← linearRun_apply, map_smul, linearRun_apply]

/-- Sequential composition of clean implementations (`def:clean`) with
global phases: the workspaces are placed side by side, the global phases
multiply. The second logical map only needs to commute with scalars. -/
theorem clean_onSharedData {p : Program (L ⊕ A)} {q : Program (L ⊕ B)} {U V : Ket L → Ket L}
    (hp : Clean p U) (hq : Clean q V) (hV : ∀ (c : ℂ) ψ, V (c • ψ) = c • V ψ) :
    Clean (onSharedData p q) (V ∘ U) := by
  obtain ⟨c, hc, hU⟩ := hp
  obtain ⟨d, hd, hVq⟩ := hq
  refine ⟨d * c, by rw [norm_mul, hc, hd, one_mul], fun ψ => ?_⟩
  have e := onSharedData_exact p q (fun ψ => c • U ψ) (fun ψ => d • V ψ)
    (fun ψ => by rw [hU, cleanInput_smul]) (fun ψ => by rw [hVq, cleanInput_smul]) ψ
  rw [e, hV, smul_smul, cleanInput_smul]
  rfl

/-- Composition of clean implementations of native logical programs `a` then
`b` (`def:clean`, with global phases). The depth is additive:
`onSharedData_depth`. -/
theorem clean_comp {p : Program (L ⊕ A)} {q : Program (L ⊕ B)} {a b : Program L}
    (hp : Clean p (run a)) (hq : Clean q (run b)) : Clean (onSharedData p q) (run (a ++ b)) := by
  have h := clean_onSharedData hp hq (run_smul b)
  have e : run (a ++ b) = run b ∘ run a := by funext ψ; exact run_append a b ψ
  rw [e]
  exact h

end Clean

/-! ## (3) Basis permutations -/

section Permutation

/-- Pull-back of a ket along `F`: `(permuteKet F ψ) x = ψ (F x)`. For an
involution `F` this is the permutation unitary `U_F |y⟩ = |F y⟩`
(`permuteKet_ket`). -/
def permuteKet (F : (W → Bool) → (W → Bool)) (ψ : Ket W) : Ket W := fun x => ψ (F x)

/-- The permutation unitary `U_e |y⟩ = |e y⟩` of an arbitrary bijection of
basis states. -/
def basisPerm (e : Equiv.Perm (W → Bool)) (ψ : Ket W) : Ket W := fun x => ψ (e.symm x)

theorem basisPerm_ket (e : Equiv.Perm (W → Bool)) (y : W → Bool) :
    basisPerm e (ket y) = ket (e y) := by
  funext x
  have h : e.symm x = y ↔ x = e y := Equiv.symm_apply_eq e
  unfold basisPerm ket
  by_cases hx : x = e y
  · simp [hx]
  · have : ¬ e.symm x = y := fun h' => hx (h.mp h')
    simp [hx, this]

/-- A basis permutation moves past a Boolean phase by substitution:
`U_e (-1)^g = (-1)^{g ∘ e⁻¹} U_e`. -/
theorem basisPerm_phaseOp (e : Equiv.Perm (W → Bool)) (g : (W → Bool) → Bool) (ψ : Ket W) :
    basisPerm e (phaseOp g ψ) = phaseOp (g ∘ e.symm) (basisPerm e ψ) := rfl

theorem permuteKet_eq_basisPerm {F : (W → Bool) → (W → Bool)} (hF : Function.Involutive F) :
    permuteKet F = basisPerm (hF.toPerm F) := rfl

/-- For an involution, `permuteKet F` is the permutation unitary
`U_F |y⟩ = |F y⟩`. -/
theorem permuteKet_ket {F : (W → Bool) → (W → Bool)} (hF : Function.Involutive F)
    (y : W → Bool) : permuteKet F (ket y) = ket (F y) := by
  rw [permuteKet_eq_basisPerm hF, basisPerm_ket]
  rfl

/-- `U_F² = I` for an involution `F`. -/
theorem permuteKet_twice {F : (W → Bool) → (W → Bool)} (hF : Function.Involutive F)
    (ψ : Ket W) : permuteKet F (permuteKet F ψ) = ψ := by
  funext x
  exact congrArg ψ (hF x)

/-- Step 3 of `sec:merge-two`: since `F = F⁻¹`,
`U_F (-1)^g = (-1)^{g ∘ F} U_F` for every Boolean phase `g`. (With the
pull-back definition of `permuteKet` the identity holds for every map `F`; it
is the permutation-unitary statement when `F` is an involution, see
`permuteKet_ket`.) -/
theorem permuteKet_phaseOp (F : (W → Bool) → (W → Bool)) (g : (W → Bool) → Bool) (ψ : Ket W) :
    permuteKet F (phaseOp g ψ) = phaseOp (g ∘ F) (permuteKet F ψ) := rfl

/-- `sec:merge-two`, Step 3, for a polynomial phase bank:
`U_F (-1)^{p} = (-1)^{p ∘ F} U_F`. -/
theorem permuteKet_action (F : (W → Bool) → (W → Bool)) (p : Poly W) (ψ : Ket W) :
    permuteKet F (NativeBank.action p ψ) =
      fun x => phase (eval p (F x)) * permuteKet F ψ x := rfl

/-- `f` reads only wires outside the set `s`. -/
def ReadsOutside (s : W → Bool) (f : (W → Bool) → Bool) : Prop :=
  ∀ x x' : W → Bool, (∀ w, s w = false → x w = x' w) → f x = f x'

/-- A polynomial whose variables all lie outside `s` reads only wires
outside `s`. -/
theorem readsOutside_eval (s : W → Bool) (p : Poly W) (hp : ∀ t ∈ p, ∀ v ∈ t, s v = false) :
    ReadsOutside s (eval p) := by
  intro x x' hx
  induction p with
  | nil => rfl
  | cons t p ih =>
    have ht : t.all x = t.all x' := by
      have e : ∀ v ∈ t, x v = x' v := fun v hv => hx v (hp t (List.mem_cons_self ..) v hv)
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun h v hv => (e v hv) ▸ h v hv, fun h v hv => (e v hv).symm ▸ h v hv⟩
    have hp' : ∀ t ∈ p, ∀ v ∈ t, s v = false := fun t' ht' => hp t' (List.mem_cons_of_mem _ ht')
    change xor (t.all x) (eval p x) = xor (t.all x') (eval p x')
    rw [ht, ih hp']

/-- The shift map `F(y₁, y₂) = (y₁ + Φ(y₂), y₂)` of `sec:merge-two`: every
wire `w` of the shifted set `s` is XORed with `Φ w`, all other wires are
kept. -/
def shiftMap (s : W → Bool) (Φ : W → (W → Bool) → Bool) (x : W → Bool) : W → Bool :=
  fun w => xor (x w) (s w && Φ w x)

theorem shiftMap_outside (s : W → Bool) (Φ : W → (W → Bool) → Bool) (x : W → Bool) (w : W)
    (hw : s w = false) : shiftMap s Φ x w = x w := by
  simp [shiftMap, hw]

/-- `sec:merge-two`, Step 2: when every `Φ w` reads only wires outside the
shifted set, `F(y₁, y₂) = (y₁ + Φ(y₂), y₂)` is an involution, so `U_F² = I`. -/
theorem shiftMap_involutive (s : W → Bool) (Φ : W → (W → Bool) → Bool)
    (hΦ : ∀ w, ReadsOutside s (Φ w)) : Function.Involutive (shiftMap s Φ) := by
  intro x
  funext w
  have h := hΦ w (shiftMap s Φ x) x (shiftMap_outside s Φ x)
  simp only [shiftMap] at h ⊢
  rw [h]
  simp

/-- The literal two-register form `F(y₁, y₂) = (y₁ + Φ(y₂), y₂)` on
`A ⊕ B`, with `y₁ : A → Bool`, `y₂ : B → Bool`. -/
def pairShift {A B : Type*} (Φ : (B → Bool) → A → Bool) (x : A ⊕ B → Bool) : A ⊕ B → Bool :=
  Sum.elim (fun a => xor (x (.inl a)) (Φ (x ∘ Sum.inr) a)) (x ∘ Sum.inr)

theorem pairShift_involutive {A B : Type*} (Φ : (B → Bool) → A → Bool) :
    Function.Involutive (pairShift Φ) := by
  intro x
  funext w
  cases w with
  | inl a =>
    simp [pairShift]
  | inr b => rfl

end Permutation

/-! ## (4) Pop-out rule `ZH = HX` with a control -/

section Popout

variable [DecidableEq W]

/-- "Flip `w` when `g`": the basis map of the controlled-`X` gate `C_g X_w`. -/
def flipWhen (w : W) (g : (W → Bool) → Bool) (x : W → Bool) : W → Bool :=
  Function.update x w (xor (x w) (g x))

theorem flipWhen_involutive (w : W) (g : (W → Bool) → Bool)
    (hg : ∀ x b, g (Function.update x w b) = g x) : Function.Involutive (flipWhen w g) := by
  intro x
  simp only [flipWhen, hg, Function.update_self, Function.update_idem]
  simp

/-- `sec:merge-two`, Step 2 (one wire):
`(C_g Z_w) H_w = H_w (C_g X_w)` when the control `g` does not read `w`. The
left side applies `H` on `w` and then the phase `(-1)^{x_w g(x)}`; the right
side flips `w` when `g` (the permutation `permuteKet (flipWhen w g)`, an
involution by `flipWhen_involutive`) and then applies `H` on `w`. -/
theorem popout (w : W) (g : (W → Bool) → Bool) (hg : ∀ x b, g (Function.update x w b) = g x)
    (ψ : Ket W) :
    phaseOp (fun x => x w && g x) ((Gate.H w).act ψ) =
      (Gate.H w).act (permuteKet (flipWhen w g) ψ) := by
  funext x
  simp only [phaseOp, Gate.act, Slots.H, permuteKet, flipWhen, hg, Function.update_self,
    Function.update_idem]
  cases x w <;> cases g x
  all_goals
    simp only [phase, Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
    ring

variable [Fintype W]

private theorem hFactor_shift (on a b c : Bool) :
    hFactor on a (xor b (on && c)) = (if on then phase (a && c) else 1) * hFactor on a b := by
  cases on <;> cases a <;> cases b <;> cases c <;> simp [hFactor, phase]

private theorem hKernel_agree {s x y : W → Bool} (h : hKernel s x y ≠ 0) :
    ∀ w, s w = false → y w = x w := by
  rw [hKernel_eq] at h
  by_contra h'
  exact h (ite_eq_right h')

private theorem hKernel_shift (s : W → Bool) (Φ : W → (W → Bool) → Bool)
    (hΦ : ∀ w, ReadsOutside s (Φ w)) (x z : W → Bool) :
    hKernel s x (shiftMap s Φ z) =
      (∏ w ∈ Finset.univ.filter (fun w => s w), phase (x w && Φ w x)) * hKernel s x z := by
  by_cases h0 : hKernel s x z = 0
  · rw [h0, mul_zero, hKernel]
    obtain ⟨w, hw, hne⟩ : ∃ w, s w = false ∧ z w ≠ x w := by
      by_contra! h'
      have hs : scale ≠ 0 := by
        intro h; have := scale_sq; rw [h] at this; norm_num at this
      rw [hKernel_eq, ite_eq_left h'] at h0
      exact mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ (by norm_num)) h0
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hFactor, hw, shiftMap, hne])
  · have agree := hKernel_agree h0
    have hz (w : W) : Φ w z = Φ w x := hΦ w z x agree
    rw [hKernel, hKernel]
    simp only [shiftMap, hz, hFactor_shift]
    rw [Finset.prod_mul_distrib, Finset.prod_filter]

/-- `sec:merge-two`, Step 2 (whole layer):
`(∏_{i ∈ s} C_{Φ_i} Z_{y_i}) H_s = H_s U_F` with
`F(y₁, y₂) = (y₁ + Φ(y₂), y₂)`, when every `Φ_i` reads only wires outside
`s`. -/
theorem popout_boundary (s : W → Bool) (Φ : W → (W → Bool) → Bool)
    (hΦ : ∀ w, ReadsOutside s (Φ w)) (ψ : Ket W) :
    diagOp (fun x => ∏ w ∈ Finset.univ.filter (fun w => s w), phase (x w && Φ w x))
        (run [TerminalChain.boundary s] ψ) =
      run [TerminalChain.boundary s] (permuteKet (shiftMap s Φ) ψ) := by
  have hF := shiftMap_involutive s Φ hΦ
  rw [boundary_sweep, boundary_sweep]
  funext x
  simp only [diagOp, permuteKet, Finset.mul_sum]
  rw [← Equiv.sum_comp (hF.toPerm _) (fun y => hKernel s x y * ψ (shiftMap s Φ y))]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Function.Involutive.coe_toPerm, hF z, hKernel_shift s Φ hΦ]
  ring

end Popout

/-! ## (5) X-shift of a diagonal -/

section XShift

/-- The basis map `x ↦ x ⊕ r`. -/
def xorShift (r : W → Bool) (x : W → Bool) : W → Bool := fun w => xor (x w) (r w)

theorem xorShift_involutive (r : W → Bool) : Function.Involutive (xorShift r) := by
  intro x; funext w; simp [xorShift]

/-- The Pauli `X^r` (an `X` on every wire `w` with `r w`). -/
def xOp (r : W → Bool) (ψ : Ket W) : Ket W := permuteKet (xorShift r) ψ

theorem xOp_ket (r y : W → Bool) : xOp r (ket y) = ket (xorShift r y) :=
  permuteKet_ket (xorShift_involutive r) y

/-- `sec:merge-two`, Step 1: `D(w) X^r = X^r D(w + r)`, i.e. `X^r` followed
by the phase `(-1)^{f(x)}` equals the phase `(-1)^{f(x ⊕ r)}` followed by
`X^r`, for an arbitrary set of flipped wires. -/
theorem phaseOp_xOp (r : W → Bool) (f : (W → Bool) → Bool) (ψ : Ket W) :
    phaseOp f (xOp r ψ) = xOp r (phaseOp (fun x => f (xorShift r x)) ψ) := by
  funext x
  simp only [phaseOp, xOp, permuteKet, xorShift_involutive r x]

end XShift

/-! ## (6) Writing Boolean polynomials onto fresh targets -/

section Write

variable [DecidableEq W] [Fintype W]

/-- `H_s (∏_{w ∈ s} C_{v_w} Z_w) H_s = U_F` with `F(t, a) = (t + v(a), a)`:
sandwiched between Hadamards, the phase `(-1)^{v·t}` acts as `X^{v}` on the
targets `s`. -/
theorem hadamard_phase_hadamard (s : W → Bool) (v : W → (W → Bool) → Bool)
    (hv : ∀ w, ReadsOutside s (v w)) (ψ : Ket W) :
    run [TerminalChain.boundary s]
        (diagOp (fun x => ∏ w ∈ Finset.univ.filter (fun w => s w), phase (x w && v w x))
          (run [TerminalChain.boundary s] ψ)) =
      permuteKet (shiftMap s v) ψ := by
  rw [popout_boundary s v hv, boundary_twice]

variable {A B : Type*} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

/-- The state `Σ_a φ(a) |a⟩|v(a)⟩` on `A ⊕ B`. -/
def written (v : (A → Bool) → B → Bool) (φ : Ket A) : Ket (A ⊕ B) := fun x => by
  classical exact if x ∘ Sum.inr = v (x ∘ Sum.inl) then φ (x ∘ Sum.inl) else 0

omit [DecidableEq A] [DecidableEq B] in
theorem written_ket (v : (A → Bool) → B → Bool) (a : A → Bool) :
    written v (ket a) = ket (Sum.elim a (v a)) := by
  funext x
  have e : x = Sum.elim a (v a) ↔ x ∘ Sum.inl = a ∧ x ∘ Sum.inr = v a := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; funext w; cases w with
      | inl i => exact congrFun h1 i
      | inr j => exact congrFun h2 j
  unfold written ket
  by_cases h1 : x ∘ Sum.inl = a <;> by_cases h2 : x ∘ Sum.inr = v a <;> simp_all

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
private theorem cleanInput_shifted (φ : Ket A) (v : (A → Bool) → B → Bool) (x y : A ⊕ B → Bool)
    (hl : y ∘ Sum.inl = x ∘ Sum.inl)
    (hr : ∀ j, y (.inr j) = xor (x (.inr j)) (v (x ∘ Sum.inl) j)) :
    cleanInput (A := B) φ y = written v φ x := by
  have e : (∀ j, y (.inr j) = false) ↔ x ∘ Sum.inr = v (x ∘ Sum.inl) := by
    rw [funext_iff]
    simp only [hr, Function.comp_apply]
    constructor
    · intro h j; have := h j; revert this
      cases x (.inr j) <;> cases v (x ∘ Sum.inl) j <;> simp
    · intro h j; rw [h j]; simp
  unfold cleanInput written
  rw [hl]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.mp h1) h2
  · exact absurd (e.mpr h2) h1
  · rfl

/-- `sec:relay`, "Writing frame labels into fresh registers":
`H (-1)^{v·t} H |0⟩ = |v⟩`. On `A ⊕ B` with fresh targets `B` in `|0⟩`
(`cleanInput φ = |φ⟩|0⟩_B`), Hadamards on the targets, the phase
`(-1)^{Σ_j t_j v_j(a)}`, and Hadamards on the targets again produce
`Σ_a φ(a) |a⟩|v(a)⟩`. Here `v` is an arbitrary Boolean function of `a`. -/
theorem hadamard_write (v : (A → Bool) → B → Bool) (φ : Ket A) :
    run [TerminalChain.boundary (fun w : A ⊕ B => w.isRight)]
        (diagOp (fun x => ∏ j, phase (x (.inr j) && v (x ∘ Sum.inl) j))
          (run [TerminalChain.boundary (fun w : A ⊕ B => w.isRight)] (cleanInput φ))) =
      written v φ := by
  let Φ : A ⊕ B → (A ⊕ B → Bool) → Bool := fun w x => Sum.elim (fun _ => false)
    (fun j => v (x ∘ Sum.inl) j) w
  have hΦ : ∀ w, ReadsOutside (fun w : A ⊕ B => w.isRight) (Φ w) := by
    intro w x x' hx
    have hl : x ∘ Sum.inl = x' ∘ Sum.inl := funext fun a => hx (.inl a) rfl
    cases w with
    | inl a => rfl
    | inr j => simp only [Φ, Sum.elim_inr, hl]
  have prod (x : A ⊕ B → Bool) :
      ∏ j, phase (x (.inr j) && v (x ∘ Sum.inl) j) =
        ∏ w ∈ Finset.univ.filter (fun w : A ⊕ B => w.isRight), phase (x w && Φ w x) := by
    rw [Finset.prod_filter, Fintype.prod_sum_type]
    simp [Φ]
  have hd : (fun x : A ⊕ B → Bool => ∏ j, phase (x (.inr j) && v (x ∘ Sum.inl) j)) =
      fun x => ∏ w ∈ Finset.univ.filter (fun w : A ⊕ B => w.isRight), phase (x w && Φ w x) :=
    funext prod
  rw [hd, hadamard_phase_hadamard _ Φ hΦ]
  funext x
  apply cleanInput_shifted
  · funext a; simp [shiftMap]
  · intro j; simp [shiftMap, Φ]

/-- `sec:relay`, the native clean circuit (`CoherentWrite.compile`) for
`H (-1)^{v·t} H |0⟩ = |v⟩` with polynomial labels `v_j = ps j`: on input
`|φ⟩|0⟩_B` (and clean workspace) it outputs `Σ_a φ(a) |a⟩|v(a)⟩` with
clean workspace and no global phase. -/
theorem write_fresh (ps : B → Poly A) (φ : Ket A) :
    run (CoherentWrite.compile ps) (cleanInput (cleanInput φ)) =
      cleanInput (written (CoherentWrite.values ps) φ) := by
  rw [CoherentWrite.write_exact]
  apply congrArg cleanInput
  funext x
  have mem (j : B) : j ∈ CoherentWrite.controls (B := B) := by
    simp [CoherentWrite.controls]
  apply cleanInput_shifted
  · rfl
  · intro j; simp [CoherentWrite.move, mem]

end Write

end DepthReduction.Manuscript
