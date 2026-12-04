module

public import DepthReduction.Manuscript.Basic
public import DepthReduction.Spectator
public import DepthReduction.Efficient.OverlappingPrograms

/-! # Generic operators, polynomial substitution, slicing, parallel families

Generic tools for the merge pass of the manuscript
(arXiv v1, `sec:catalyst`, `sec:shared-port`,
`sec:stage2`, `sec:full-merge`, `lem:general-merge`)

* **Pauli frames** (`sec:pauli-frame`). A frame `f = (f_X, f_Z)` denotes the
  Pauli `X^{f_X} Z^{f_Z}` (first `Z^{f_Z}`, then `X^{f_X}`, as in
  `Teleport`). Products of frames (`Frame.act_mul`), the exchange `X ↔ Z`
  through a Hadamard layer `H_s` (`Frame.boundary_frame`, the frame hand-off
  between consecutive pairs of `sec:full-merge`), the X-shift of a diagonal
  (`Frame.act_diag`, Step 1 of `sec:merge-two`), embedding into a larger
  register (`Frame.act_lift`, `Frame.act_relabel`) and the frame of an ordered
  word of record-controlled Paulis (`word_frame`).
* **Substitution into Boolean polynomials** (`subst`): the composite
  `q ∘ F` of `sec:merge-two` Step 3 and of `lem:general-merge`, with its
  evaluation (`eval_subst`), degree (`degree_subst`, `degree_subst_split`)
  and monomial count (`length_subst`).
* **Slicing and commutation**: phases commute with slicing at fixed record
  values (`slice_phaseOp`), a family of proportional slices is a tensor
  product (`eq_tensor_of_slices`), gates on disjoint wires commute
  (`run_comm_of_disjoint`, `action_comm_run`), and Hadamards on unread cut
  wires can be hoisted past a whole chain (`execute_untouched`, the rule that
  wires touched only by `H_read` get their `H` in `C_out`).
* **Parallel families** (`parFamily`): a finite family of programs on
  disjoint registers run in one schedule (the per-register catalyst
  preparations of `sec:catalyst`), with depth `max_i depth(p_i)`.
-/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Bank Slots

/-! ## (1) Pauli frames -/

section Dot

variable {W : Type*} [Fintype W]

/-- The parity `Σ_w a_w b_w` of the common support of two bit vectors. -/
def dot (a b : W → Bool) : Bool :=
  Nat.bodd (Finset.univ.filter fun w => (a w && b w) = true).card

theorem phase_bodd (n : ℕ) : phase (Nat.bodd n) = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [Nat.bodd_succ, pow_succ, ← ih]
    cases Nat.bodd n <;> simp [phase]

theorem phase_injective {a b : Bool} (h : phase a = phase b) : a = b := by
  cases a <;> cases b <;> first | rfl | norm_num [phase] at h

theorem norm_phase (b : Bool) : ‖phase b‖ = 1 := by
  cases b <;> simp [phase]

theorem phase_not (b : Bool) : phase (!b) = -phase b := by
  cases b <;> simp [phase]

/-- `(-1)^{a·b} = ∏_w (-1)^{a_w b_w}`. -/
theorem phase_dot (a b : W → Bool) : phase (dot a b) = ∏ w, phase (a w && b w) := by
  rw [dot, phase_bodd, prod_phase]

theorem dot_comm (a b : W → Bool) : dot a b = dot b a := by
  apply phase_injective
  simp only [phase_dot, Bool.and_comm]

theorem dot_xor_right (a b c : W → Bool) :
    dot a (fun w => xor (b w) (c w)) = xor (dot a b) (dot a c) := by
  apply phase_injective
  rw [phase_xor, phase_dot, phase_dot, phase_dot, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← phase_xor]; congr 1; cases a w <;> cases b w <;> cases c w <;> rfl

theorem dot_xor_left (a b c : W → Bool) :
    dot (fun w => xor (a w) (b w)) c = xor (dot a c) (dot b c) := by
  rw [dot_comm, dot_xor_right, dot_comm c, dot_comm c]

@[simp] theorem dot_zero_left (b : W → Bool) : dot (fun _ => false) b = false := by
  simp [dot]

@[simp] theorem dot_zero_right (a : W → Bool) : dot a (fun _ => false) = false := by
  simp [dot]

end Dot

/-- A Pauli frame `f = (f_X, f_Z)` (`sec:pauli-frame`), denoting the Pauli
`X^{f_X} Z^{f_Z}`. -/
@[ext] structure Frame (W : Type*) where
  x : W → Bool
  z : W → Bool

namespace Frame

variable {W V : Type*}

/-- The trivial frame. -/
def zero : Frame W := ⟨fun _ => false, fun _ => false⟩

/-- Multiplication of Paulis adds labels: `(f · g)` has labels `f ⊕ g`. -/
def mul (f g : Frame W) : Frame W :=
  ⟨fun w => xor (f.x w) (g.x w), fun w => xor (f.z w) (g.z w)⟩

/-- Conjugation by Hadamards on the wires `s` exchanges the `X` and `Z`
labels there. -/
def swapOn (s : W → Bool) (f : Frame W) : Frame W :=
  ⟨fun w => if s w then f.z w else f.x w, fun w => if s w then f.x w else f.z w⟩

/-- A frame on `A`, extended by the identity on `E`. -/
def lift {E : Type*} (f : Frame W) : Frame (W ⊕ E) :=
  ⟨Sum.elim f.x fun _ => false, Sum.elim f.z fun _ => false⟩

/-- Transport of a frame along a renaming of the wires. -/
def relabel (e : W ≃ V) (f : Frame W) : Frame V := ⟨f.x ∘ e.symm, f.z ∘ e.symm⟩

variable [Fintype W]

/-- The Pauli `X^{f_X} Z^{f_Z}` on a ket: `Z^{f_Z}` first, then `X^{f_X}`. -/
def act (f : Frame W) (ψ : Ket W) : Ket W := xOp f.x (phaseOp (fun y => dot f.z y) ψ)

theorem act_apply (f : Frame W) (ψ : Ket W) (y : W → Bool) :
    f.act ψ y = phase (dot f.z (xorShift f.x y)) * ψ (xorShift f.x y) := rfl

@[simp] theorem act_zero (ψ : Ket W) : (zero : Frame W).act ψ = ψ := by
  funext y
  have : xorShift (fun _ => false) y = y := by funext w; simp [xorShift]
  simp [act_apply, zero, this, phase]

/-- `X^{f_X}Z^{f_Z} X^{g_X}Z^{g_Z} = (-1)^{f_Z·g_X} X^{f_X⊕g_X} Z^{f_Z⊕g_Z}`. -/
theorem act_mul' (f g : Frame W) (ψ : Ket W) :
    f.act (g.act ψ) = phase (dot f.z g.x) • (f.mul g).act ψ := by
  funext y
  have hy : xorShift g.x (xorShift f.x y) = xorShift (f.mul g).x y := by
    funext w; simp [xorShift, mul]
  simp only [act_apply, Pi.smul_apply, smul_eq_mul, hy]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  simp only [phase_dot, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [xorShift, mul]
  cases f.x w <;> cases f.z w <;> cases g.x w <;> cases g.z w <;> cases y w <;> simp [phase]

theorem act_mul (f g : Frame W) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ ψ, f.act (g.act ψ) = s • (f.mul g).act ψ :=
  ⟨_, norm_phase _, act_mul' f g⟩

/-- `X^r` followed by a diagonal: `P_f D(c) = D(c ∘ (· ⊕ f_X)) P_f`
(`sec:merge-two`, Step 1, `PairingBranch.slide`). -/
theorem act_diag (f : Frame W) (c : (W → Bool) → ℂ) (ψ : Ket W) :
    f.act (diagOp c ψ) = diagOp (fun y => c (xorShift f.x y)) (f.act ψ) := by
  funext y
  simp only [act_apply, diagOp]
  ring

theorem act_phaseOp (f : Frame W) (g : (W → Bool) → Bool) (ψ : Ket W) :
    f.act (phaseOp g ψ) = phaseOp (fun y => g (xorShift f.x y)) (f.act ψ) := by
  funext y
  simp only [act_apply, phaseOp]
  ring

theorem act_add (f : Frame W) (ψ φ : Ket W) : f.act (ψ + φ) = f.act ψ + f.act φ := by
  funext y; simp only [act_apply, Pi.add_apply]; ring

theorem act_smul (f : Frame W) (c : ℂ) (ψ : Ket W) : f.act (c • ψ) = c • f.act ψ := by
  funext y; simp only [act_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- On a basis ket: `X^{f_X}Z^{f_Z}|v⟩ = (-1)^{f_Z·v} |v ⊕ f_X⟩`. -/
theorem act_ket (f : Frame W) (v : W → Bool) :
    f.act (ket v) = phase (dot f.z v) • ket (xorShift f.x v) := by
  funext y
  simp only [act_apply, Pi.smul_apply, smul_eq_mul, ket]
  by_cases h : xorShift f.x y = v
  · have hy : y = xorShift f.x v := by rw [← h, xorShift_involutive]
    subst hy; simp [xorShift_involutive f.x v]
  · have hy : y ≠ xorShift f.x v := fun hy => h (by rw [hy, xorShift_involutive])
    simp [h, hy]

/-- Applying a frame twice: `P_f P_f = (-1)^{f_Z·f_X}`. -/
theorem act_act (f : Frame W) (ψ : Ket W) : f.act (f.act ψ) = phase (dot f.z f.x) • ψ := by
  rw [act_mul']
  have : f.mul f = zero := by ext w <;> simp [mul, zero]
  rw [this, act_zero]

section Boundary

variable [DecidableEq W]

/-- `sec:full-merge` frame hand-off: Hadamards on the wires `s` turn the
frame `X^{f_X} Z^{f_Z}` into `X^{f'_X} Z^{f'_Z}` with `X` and `Z` exchanged on
`s`, up to the sign `(-1)^{Σ_{w∈s} f_X(w) f_Z(w)}`
(`H X^a Z^b = (-1)^{ab} X^b Z^a H`). -/
theorem boundary_frame' (s : W → Bool) (f : Frame W) (ψ : Ket W) :
    run [TerminalChain.boundary s] (f.act ψ) =
      phase (dot (fun w => s w && f.x w) f.z) •
        (f.swapOn s).act (run [TerminalChain.boundary s] ψ) := by
  rw [boundary_sweep, boundary_sweep]
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, act_apply]
  have reindex := Fintype.sum_equiv (xorShift_involutive f.x).toPerm
    (fun y => hKernel s x (xorShift f.x y) * (phase (dot f.z y) * ψ y))
    (fun y => hKernel s x y * (phase (dot f.z (xorShift f.x y)) * ψ (xorShift f.x y)))
    (fun y => by simp [xorShift_involutive f.x y])
  rw [← reindex, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have key : hKernel s x (xorShift f.x y) * phase (dot f.z y) =
      phase (dot (fun w => s w && f.x w) f.z) *
        (phase (dot (f.swapOn s).z (xorShift (f.swapOn s).x x)) *
          hKernel s (xorShift (f.swapOn s).x x) y) := by
    simp only [hKernel, phase_dot, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [xorShift, swapOn]
    cases s w <;> cases x w <;> cases y w <;> cases f.x w <;> cases f.z w <;>
      simp [hFactor, phase]
  linear_combination ψ y * key

theorem boundary_frame (s : W → Bool) (f : Frame W) :
    ∃ σ : ℂ, ‖σ‖ = 1 ∧ ∀ ψ, run [TerminalChain.boundary s] (f.act ψ) =
      σ • (f.swapOn s).act (run [TerminalChain.boundary s] ψ) :=
  ⟨_, norm_phase _, boundary_frame' s f⟩

end Boundary

/-- A frame on the first summand acts on a product state through its first
factor. -/
theorem act_lift {E : Type*} [Fintype E] (f : Frame W) (ψ : Ket W) (φ : Ket E) :
    (f.lift : Frame (W ⊕ E)).act (tensor ψ φ) = tensor (f.act ψ) φ := by
  funext y
  have h1 : xorShift (lift (E := E) f).x y ∘ Sum.inl = xorShift f.x (y ∘ Sum.inl) := by
    funext w; simp [xorShift, lift]
  have h2 : xorShift (lift (E := E) f).x y ∘ Sum.inr = y ∘ Sum.inr := by
    funext w; simp [xorShift, lift]
  have h3 : phase (dot (lift (E := E) f).z (xorShift (lift (E := E) f).x y)) =
      phase (dot f.z (xorShift f.x (y ∘ Sum.inl))) := by
    rw [phase_dot, phase_dot, Fintype.prod_sum_type]
    simp [lift, xorShift, phase]
  simp only [act_apply, tensor, h1, h2, h3]
  ring

/-- Frames commute with renaming the wires. -/
theorem act_relabel [Fintype V] (e : W ≃ V) (f : Frame W) (ψ : Ket W) :
    (f.relabel e).act (Circuit.relabel e ψ) = Circuit.relabel e (f.act ψ) := by
  funext y
  have h1 : xorShift (f.relabel e).x y ∘ e = xorShift f.x (y ∘ e) := by
    funext w; simp [xorShift, relabel]
  have h2 : phase (dot (f.relabel e).z (xorShift (f.relabel e).x y)) =
      phase (dot f.z (xorShift f.x (y ∘ e))) := by
    rw [phase_dot, phase_dot]
    refine (Fintype.prod_equiv e _ _ fun w => ?_).symm
    simp [xorShift, relabel]
  simp only [act_apply, Circuit.relabel, h1, h2]

end Frame

/-! ### Frames of record-controlled Pauli words -/

section Word

open ExtractionClifford

variable {A R : Type*} [DecidableEq A] [DecidableEq R] [Fintype A]

/-- The one-wire frame of a single axis: `X^{r_port}` or `Z^{r_port}` on its
data wire. -/
def axisFrame (u : Axis A R) (r : R → Bool) : Frame A :=
  if u.x then ⟨fun w => decide (w = u.data) && r u.port, fun _ => false⟩
  else ⟨fun _ => false, fun w => decide (w = u.data) && r u.port⟩

/-- The frame of an ordered word of axes: the `X` (resp. `Z`) label of a
wire is the parity of the record bits of the `X` (resp. `Z`) axes on it. -/
def axesFrame : List (Axis A R) → (R → Bool) → Frame A
  | [], _ => Frame.zero
  | u :: us, r => (axesFrame us r).mul (axisFrame u r)

omit [DecidableEq R] in
theorem axis_action (u : Axis A R) (r : R → Bool) (ψ : Ket A) :
    u.action r ψ = (axisFrame u r).act ψ := by
  funext y
  cases h : u.x
  · have hy : xorShift (fun _ => false) y = y := by funext w; simp [xorShift]
    have hd : phase (dot (fun w => decide (w = u.data) && r u.port) y) =
        phase (y u.data && r u.port) := by
      rw [phase_dot, Finset.prod_eq_single u.data]
      · simp [Bool.and_comm]
      · intro b _ hb; simp [hb, phase]
      · simp
    simp [Axis.action, axisFrame, h, Frame.act_apply, hy, hd]
  · have hy : shifted u.data (r u.port) y =
        xorShift (fun w => decide (w = u.data) && r u.port) y := by
      funext w
      by_cases hw : w = u.data
      · subst hw; simp [ExtractionClifford.shifted, xorShift]
      · simp [ExtractionClifford.shifted, xorShift, hw]
    simp [Axis.action, axisFrame, h, Frame.act_apply, hy, phase]

omit [DecidableEq R] in
/-- An ordered word of record-controlled Paulis acts as the Pauli of its
frame, up to a sign depending only on the records. -/
theorem word_frame (axes : List (Axis A R)) (r : R → Bool) :
    ∃ σ : ℂ, ‖σ‖ = 1 ∧ ∀ ψ, word axes r ψ = σ • (axesFrame axes r).act ψ := by
  induction axes with
  | nil => exact ⟨1, by simp, fun ψ => by simp [word, axesFrame]⟩
  | cons u us ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    refine ⟨σ * phase (dot (axesFrame us r).z (axisFrame u r).x), by
      rw [norm_mul, hσ, norm_phase, one_mul], fun ψ => ?_⟩
    change word us r (u.action r ψ) = _
    rw [h, axis_action, Frame.act_mul', smul_smul]
    rfl

end Word

/-! ## (2) Substitution into Boolean polynomials -/

section Subst

variable {α β : Type*}

/-- The product of a list of polynomials (`[[]]`, the constant `1`, for the
empty list). -/
def prodPoly : List (Poly β) → Poly β
  | [] => [[]]
  | p :: ps => mul p (prodPoly ps)

/-- Substitution `p ∘ σ`: every variable `a` of `p` is replaced by the
polynomial `σ a` (`sec:merge-two` Step 3, `q ∘ F`). -/
def subst (σ : α → Poly β) (p : Poly α) : Poly β := sum (p.map fun t => prodPoly (t.map σ))

theorem eval_prodPoly (ps : List (Poly β)) (x : β → Bool) :
    eval (prodPoly ps) x = ps.all fun p => eval p x := by
  induction ps with
  | nil => simp [prodPoly, eval]
  | cons p ps ih => simp [prodPoly, eval_mul, ih]

theorem eval_cons (t : List α) (p : Poly α) (x : α → Bool) :
    eval (t :: p) x = xor (t.all x) (eval p x) := rfl

theorem eval_subst (σ : α → Poly β) (p : Poly α) (x : β → Bool) :
    eval (subst σ p) x = eval p (fun a => eval (σ a) x) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change eval (prodPoly (t.map σ) ++ subst σ p) x = _
    rw [eval_add, ih, eval_prodPoly, eval_cons, List.all_map]
    rfl

theorem length_mul (p q : Poly β) : (mul p q).length = p.length * q.length := by
  induction p with
  | nil => simp [mul]
  | cons t p ih =>
    change (q.map (t ++ ·) ++ mul p q).length = _
    simp [ih, Nat.succ_mul, Nat.add_comm]

theorem length_prodPoly (ps : List (Poly β)) :
    (prodPoly ps).length = (ps.map List.length).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [prodPoly, length_mul, ih]

theorem length_subst (σ : α → Poly β) (p : Poly α) :
    (subst σ p).length = (p.map fun t => (t.map fun a => (σ a).length).prod).sum := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change (prodPoly (t.map σ) ++ subst σ p).length = _
    rw [List.length_append, ih, length_prodPoly, List.map_map]
    rfl

/-- Degree of a product of substituted variables, with a per-variable
degree budget. -/
theorem degree_prodPoly_map (σ : α → Poly β) (b : α → ℕ) (t : List α)
    (h : ∀ a ∈ t, degreeLE (σ a) (b a)) : degreeLE (prodPoly (t.map σ)) (t.map b).sum := by
  induction t with
  | nil => intro u hu; simp [prodPoly] at hu; simp [hu]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, prodPoly]
    exact degree_mul (h a (by simp)) (ih fun c hc => h c (by simp [hc]))

theorem degree_subst {σ : α → Poly β} {p : Poly α} {d e : ℕ} (hp : degreeLE p d)
    (hσ : ∀ a, degreeLE (σ a) e) : degreeLE (subst σ p) (d * e) := by
  apply degree_sum
  intro q hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  have := degree_prodPoly_map σ (fun _ => e) t (fun a _ => hσ a)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at this
  exact degree_mono this (Nat.mul_le_mul_right e (hp t ht))

theorem sum_map_ite (T : α → Bool) (e : ℕ) (t : List α) :
    (t.map fun a => if T a then e else 1).sum =
      (t.filter (! T ·)).length + (t.filter T).length * e := by
  induction t with
  | nil => simp
  | cons a t ih =>
    by_cases h : T a
    · simp only [List.map_cons, List.sum_cons, h, ite_true, ih, List.filter_cons, Bool.not_true,
        Bool.false_eq_true, ite_false, List.length_cons]
      ring
    · simp only [List.map_cons, List.sum_cons, h, Bool.false_eq_true, ite_false, ih,
        List.filter_cons, Bool.not_false, ite_true, List.length_cons]
      ring

/-- Split degree bound: variables in `T` are replaced by polynomials of
degree `≤ e`, all others by polynomials of degree `≤ 1`; a monomial with at
most `d₀` variables outside `T` and `d₁` inside becomes degree
`≤ d₀ + d₁ e`. -/
theorem degree_subst_split {σ : α → Poly β} {p : Poly α} (T : α → Bool) {d₀ d₁ e : ℕ}
    (hp : ∀ t ∈ p, (t.filter (! T ·)).length ≤ d₀ ∧ (t.filter T).length ≤ d₁)
    (hσ : ∀ a, T a → degreeLE (σ a) e) (hσ' : ∀ a, ¬ T a → degreeLE (σ a) 1) :
    degreeLE (subst σ p) (d₀ + d₁ * e) := by
  apply degree_sum
  intro q hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  have hb := degree_prodPoly_map σ (fun a => if T a then e else 1) t
    (fun a _ => by by_cases h : T a <;> simp [h, hσ, hσ'])
  rw [sum_map_ite] at hb
  exact degree_mono hb (Nat.add_le_add (hp t ht).1 (Nat.mul_le_mul_right e (hp t ht).2))

/-- Renaming of variables (`subst (lit ∘ f)`, degree preserving). -/
def rename (f : α → β) (p : Poly α) : Poly β := p.map (List.map f)

theorem eval_rename (f : α → β) (p : Poly α) (x : β → Bool) :
    eval (rename f p) x = eval p (x ∘ f) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change xor ((t.map f).all x) (eval (rename f p) x) = _
    rw [ih, List.all_map]; rfl

theorem degree_rename {f : α → β} {p : Poly α} {d : ℕ} (hp : degreeLE p d) :
    degreeLE (rename f p) d := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  simpa using hp u hu

theorem length_rename (f : α → β) (p : Poly α) : (rename f p).length = p.length := by
  simp [rename]

/-- The quadratic form `Σ_{(a,b) ∈ es} y_a y_b`. -/
def quadPoly (es : List (α × α)) : Poly α := es.map fun e => [e.1, e.2]

/-- The parity `Σ_{w ∈ ws} y_w`. -/
def parityPoly (ws : List α) : Poly α := ws.map fun w => [w]

theorem degree_quadPoly (es : List (α × α)) : degreeLE (quadPoly es) 2 := by
  intro t ht
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht
  simp

theorem degree_parityPoly (ws : List α) : degreeLE (parityPoly ws) 1 := by
  intro t ht
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ht
  simp

theorem eval_quadPoly (es : List (α × α)) (x : α → Bool) :
    eval (quadPoly es) x = Junction.parity (es.map fun e => x e.1 && x e.2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change xor ([e.1, e.2].all x) (eval (quadPoly es) x) = _
    rw [ih]; simp [Junction.parity]

theorem eval_parityPoly (ws : List α) (x : α → Bool) :
    eval (parityPoly ws) x = Junction.parity (ws.map x) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change xor ([w].all x) (eval (parityPoly ws) x) = _
    rw [ih]; simp [Junction.parity]

/-- Two assignments agreeing on every variable of `p` give the same value. -/
theorem eval_congr (p : Poly α) {x y : α → Bool} (h : ∀ t ∈ p, ∀ w ∈ t, x w = y w) :
    eval p x = eval p y := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [eval_cons, eval_cons, ih fun u hu => h u (by simp [hu])]
    congr 1
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun hx w hw => (h t (by simp) w hw) ▸ hx w hw,
      fun hy w hw => (h t (by simp) w hw).symm ▸ hy w hw⟩

end Subst

/-! ## (3) Slicing and commutation -/

section Slicing

variable {A R : Type*}

/-- A phase commutes with slicing at fixed record values `r`. -/
theorem slice_phaseOp (g : (A ⊕ R → Bool) → Bool) (ψ : Ket (A ⊕ R)) (r : R → Bool) :
    ExtractionClifford.slice (phaseOp g ψ) r =
      phaseOp (fun y => g (Sum.elim y r)) (ExtractionClifford.slice ψ r) := rfl

theorem slice_diagOp (c : (A ⊕ R → Bool) → ℂ) (ψ : Ket (A ⊕ R)) (r : R → Bool) :
    ExtractionClifford.slice (diagOp c ψ) r =
      diagOp (fun y => c (Sum.elim y r)) (ExtractionClifford.slice ψ r) := rfl

theorem slice_add (ψ φ : Ket (A ⊕ R)) (r : R → Bool) :
    ExtractionClifford.slice (ψ + φ) r =
      ExtractionClifford.slice ψ r + ExtractionClifford.slice φ r := rfl

theorem slice_smul (c : ℂ) (ψ : Ket (A ⊕ R)) (r : R → Bool) :
    ExtractionClifford.slice (c • ψ) r = c • ExtractionClifford.slice ψ r := rfl

/-- The two slicing operations of the library agree. -/
theorem slice_eq_spectator {I J : Type} (ψ : Ket (I ⊕ J)) (r : J → Bool) :
    ExtractionClifford.slice ψ r = Spectator.slice ψ r := rfl

/-- If every record slice is proportional to the same ket `φ`, the state is
the product of `φ` with the slice amplitudes. -/
theorem eq_tensor_of_slices (Φ : Ket (A ⊕ R)) (φ : Ket A) (c : Ket R)
    (h : ∀ r, ExtractionClifford.slice Φ r = c r • φ) : Φ = tensor φ c := by
  funext x
  have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  have := congrFun (h (x ∘ Sum.inr)) (x ∘ Sum.inl)
  simp only [ExtractionClifford.slice, hx, Pi.smul_apply, smul_eq_mul] at this
  rw [this, tensor, mul_comm]

theorem slice_tensor (φ : Ket A) (c : Ket R) (r : R → Bool) :
    ExtractionClifford.slice (tensor φ c) r = c r • φ := by
  funext y
  simp [ExtractionClifford.slice, tensor, Function.comp_def, mul_comm]

end Slicing

section Commute

variable {W : Type*} [DecidableEq W]

/-- A program commutes with a list of gates on disjoint wires. -/
theorem run_sweep_comm (p : Program W) (gs : List (Gate W))
    (h : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ g' ∈ gs, Disjoint g.support g'.support) (ψ : Ket W) :
    run p (sweep gs ψ) = sweep gs (run p ψ) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    rw [run_cons, run_cons, ExtractionOrdering.sweep_commute _ _ (h l (by simp)),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

/-- Programs on disjoint wires commute. -/
theorem run_comm_of_disjoint (p q : Program W)
    (h : ∀ l ∈ p, ∀ l' ∈ q, ∀ g ∈ l.gates, ∀ g' ∈ l'.gates, Disjoint g.support g'.support)
    (ψ : Ket W) : run (p ++ q) ψ = run (q ++ p) ψ := by
  rw [run_append, run_append]
  induction q generalizing ψ with
  | nil => rfl
  | cons l' q ih =>
    rw [run_cons, run_cons,
      ← ih (fun l hl m hm g hg g' hg' => h l hl m (List.mem_cons_of_mem _ hm) g hg g' hg'),
      run_sweep_comm p l'.gates (fun l hl g hg g' hg' => h l hl l' (by simp) g hg g' hg')]

/-- A gate commutes with a phase that does not read its wires. -/
theorem gate_act_phaseOp (g : Gate W) (f : (W → Bool) → Bool)
    (hf : ∀ x y : W → Bool, (∀ w, w ∉ g.support → x w = y w) → f x = f y) (ψ : Ket W) :
    g.act (phaseOp f ψ) = phaseOp f (g.act ψ) := by
  funext x
  cases g with
  | H q =>
    have hb : ∀ b, f (Function.update x q b) = f x := fun b => hf _ _ fun w hw => by
      have : w ≠ q := by simpa [Gate.support] using hw
      simp [Function.update_of_ne this]
    simp only [Gate.act, phaseOp, hb, Slots.H]; ring
  | S q => simp only [Gate.act, phaseOp]; ring
  | T q => simp only [Gate.act, phaseOp]; ring
  | cnot c q hc =>
    have hb : f (flipTargets c {q} x) = f x := hf _ _ fun w hw => by
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [flipTargets, hw.2]
    simp only [Gate.act, phaseOp, hb]
  | fanout c qs hc =>
    have hb : f (flipTargets c qs x) = f x := hf _ _ fun w hw => by
      simp only [Gate.support, Finset.mem_insert, not_or] at hw
      simp [flipTargets, hw.2]
    simp only [Gate.act, phaseOp, hb]

theorem sweep_phaseOp_comm (gs : List (Gate W)) (f : (W → Bool) → Bool)
    (hf : ∀ g ∈ gs, ∀ x y : W → Bool, (∀ w, w ∉ g.support → x w = y w) → f x = f y)
    (ψ : Ket W) : sweep gs (phaseOp f ψ) = phaseOp f (sweep gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [sweep_cons, sweep_cons, gate_act_phaseOp g f (hf g (by simp)),
      ih (fun g' hg' => hf g' (List.mem_cons_of_mem _ hg'))]

theorem run_phaseOp_comm (q : Program W) (f : (W → Bool) → Bool)
    (hf : ∀ l ∈ q, ∀ g ∈ l.gates, ∀ x y : W → Bool, (∀ w, w ∉ g.support → x w = y w) → f x = f y)
    (ψ : Ket W) : run q (phaseOp f ψ) = phaseOp f (run q ψ) := by
  induction q generalizing ψ with
  | nil => rfl
  | cons l q ih =>
    rw [run_cons, run_cons, sweep_phaseOp_comm l.gates f (hf l (by simp)),
      ih (fun l' hl' => hf l' (List.mem_cons_of_mem _ hl'))]

/-- A sign bank commutes with gates on wires it does not read. -/
theorem action_comm_run (p : Poly W) (q : Program W)
    (h : ∀ l ∈ q, ∀ g ∈ l.gates, ∀ t ∈ p, ∀ w ∈ t, w ∉ g.support) (ψ : Ket W) :
    run q (NativeBank.action p ψ) = NativeBank.action p (run q ψ) := by
  rw [action_eq_phaseOp]
  exact run_phaseOp_comm q (eval p) (fun l hl g hg x y hxy =>
    eval_congr p fun t ht w hw => hxy w (h l hl g hg t ht w hw)) ψ

theorem mem_boundary_gates [Fintype W] {s : W → Bool} {g : Gate W}
    (hg : g ∈ (TerminalChain.boundary s).gates) : ∃ w, s w = true ∧ g = Gate.H w := by
  simp only [TerminalChain.boundary, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and] at hg
  obtain ⟨w, hw, rfl⟩ := hg
  exact ⟨w, hw, rfl⟩

/-- Hadamards on cut wires that no later step reads or touches can be
hoisted past the whole chain (they are applied in `C_out`). -/
theorem execute_untouched [Fintype W] (ss : List (TerminalChain.Step W)) (s : W → Bool)
    (h : ∀ st ∈ ss, (∀ t ∈ st.bank, ∀ w ∈ t, s w = false) ∧
      ∀ g ∈ st.boundary.gates, ∀ w ∈ g.support, s w = false)
    (ψ : Ket W) :
    TerminalChain.execute ss (run [TerminalChain.boundary s] ψ) =
      run [TerminalChain.boundary s] (TerminalChain.execute ss ψ) := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih =>
    have hst := h st (by simp)
    have step : TerminalChain.action st (run [TerminalChain.boundary s] ψ) =
        run [TerminalChain.boundary s] (TerminalChain.action st ψ) := by
      unfold TerminalChain.action
      rw [← action_comm_run st.bank [TerminalChain.boundary s] ?_ ψ, ← run_append,
        run_comm_of_disjoint, run_append]
      · intro l hl l' hl' g hg g' hg'
        simp only [List.mem_singleton] at hl hl'
        subst hl hl'
        obtain ⟨w, hw, rfl⟩ := mem_boundary_gates hg
        rw [Finset.disjoint_left]
        intro v hv hv'
        simp only [Gate.support, Finset.mem_singleton] at hv
        subst hv
        rw [hst.2 g' hg' v hv'] at hw
        exact Bool.false_ne_true hw
      · intro l hl g hg t ht w hw hwg
        simp only [List.mem_singleton] at hl
        subst hl
        obtain ⟨v, hv, rfl⟩ := mem_boundary_gates hg
        simp only [Gate.support, Finset.mem_singleton] at hwg
        subst hwg
        rw [hst.1 t ht w hw] at hv
        exact Bool.false_ne_true hv
    change TerminalChain.execute ss (TerminalChain.action st _) =
      run _ (TerminalChain.execute ss (TerminalChain.action st ψ))
    rw [step, ih (fun st' hst' => h st' (List.mem_cons_of_mem _ hst'))]

end Commute

/-! ## (4) Parallel families of programs -/

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, DecidableEq (A i)]

/-- A gate renamed along an embedding acts on the factor it touches
(copy of the private `Circuit.gate_factor` of `Parallel.lean`). -/
theorem gate_factor' {A B : Type*} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (g : Gate A)
    (ψ : Ket A) (rest : Ket B)
    (stable : ∀ (x y : B → Bool), (∀ q, q ∉ Set.range e → x q = y q) → rest x = rest y)
    (x : B → Bool) :
    (g.rename e).act (fun y => ψ (y ∘ e) * rest y) x = g.act ψ (x ∘ e) * rest x := by
  have changed_word (c : A) (qs : Finset A) :
      flipTargets (e c) (qs.map e) x ∘ e = flipTargets c qs (x ∘ e) := by
    funext j
    simp [flipTargets, Function.comp_apply]
  have outside (c : A) (qs : Finset A) :
      rest (flipTargets (e c) (qs.map e) x) = rest x := by
    apply stable; intro q h
    have hn : q ∉ qs.map e := by
      intro hm
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hm
      exact h ⟨u,rfl⟩
    simp [flipTargets, hn]
  cases g with
  | S q | T q => simp [Gate.rename, Gate.act, mul_assoc]
  | fanout c qs h => simp [Gate.rename, Gate.act, changed_word, outside]
  | cnot c t h =>
    simpa [Gate.rename, Gate.act] using congrArg₂ (· * ·)
      (congrArg ψ (changed_word c {t})) (outside c {t})
  | H q =>
    have frozen (b : Bool) : rest (Function.update x (e q) b) = rest x := by
      apply stable; intro j hj
      exact Function.update_of_ne (by rintro rfl; exact hj ⟨q,rfl⟩) ..
    have inside (b : Bool) : Function.update x (e q) b ∘ e = Function.update (x ∘ e) q b := by
      funext j; by_cases h : j = q
      · subst j; simp
      · simp [Function.update_of_ne, h, e.injective.ne h]
    simp [Gate.rename, Gate.act, Slots.H, inside, frozen]; ring

/-- The product ket `⊗_i ψ_i` on the disjoint union of the registers. -/
def prodKet (ψ : ∀ i, Ket (A i)) : Ket (Σ i, A i) := fun x => ∏ i, ψ i (fun a => x ⟨i, a⟩)

/-- Clock `t` of every program of the family, side by side (idle once a
program has finished). -/
noncomputable def famLayer (p : ∀ i, Program (A i)) (t : ℕ) : Layer (Σ i, A i) :=
  ⟨(Finset.univ : Finset ι).toList.flatMap fun i =>
      (((p i).getD t idle).rename (Function.Embedding.sigmaMk i)).gates,
    List.pairwise_flatMap.mpr ⟨fun i _ => (((p i).getD t idle).rename _).disjoint, by
      refine (Finset.nodup_toList _).imp fun {i j} hij => ?_
      intro g hg g' hg'
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg'
      simp only [Gate.support_rename, Finset.disjoint_left, Finset.mem_map]
      rintro _ ⟨a, _, rfl⟩ ⟨b, _, e⟩
      exact hij (congrArg Sigma.fst e).symm⟩⟩

/-- A finite family of programs on disjoint registers, run in parallel. -/
noncomputable def parFamily (p : ∀ i, Program (A i)) : Program (Σ i, A i) :=
  (List.range ((Finset.univ : Finset ι).sup fun i => depth (p i))).map (famLayer p)

theorem parFamily_depth (p : ∀ i, Program (A i)) :
    depth (parFamily p) = (Finset.univ : Finset ι).sup fun i => depth (p i) := by
  simp [parFamily, depth]

/-- One gate of register `i` acts on the `i`-th factor of a product ket. -/
theorem gate_prodKet (i : ι) (g : Gate (A i)) (χ : ∀ i, Ket (A i)) :
    (g.rename (Function.Embedding.sigmaMk i)).act (prodKet χ) =
      prodKet (Function.update χ i (g.act (χ i))) := by
  funext x
  let rest : Ket (Σ i, A i) := fun y => ∏ j ∈ Finset.univ.erase i, χ j (fun a => y ⟨j, a⟩)
  have split (φ : Ket (A i)) (y : (Σ i, A i) → Bool) :
      prodKet (Function.update χ i φ) y = φ (y ∘ Function.Embedding.sigmaMk i) * rest y := by
    rw [prodKet, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hχ : prodKet χ = fun y => χ i (y ∘ Function.Embedding.sigmaMk i) * rest y := by
    funext y; rw [← split, Function.update_eq_self]
  rw [hχ, split]
  apply gate_factor'
  intro u v same
  refine Finset.prod_congr rfl fun j hj => congrArg (χ j) (funext fun a => same _ ?_)
  rintro ⟨b, hb⟩
  have := congrArg Sigma.fst hb
  exact Finset.ne_of_mem_erase hj this.symm

theorem sweep_prodKet (i : ι) (gs : List (Gate (A i))) (χ : ∀ i, Ket (A i)) :
    sweep (gs.map (Gate.rename (Function.Embedding.sigmaMk i))) (prodKet χ) =
      prodKet (Function.update χ i (sweep gs (χ i))) := by
  induction gs generalizing χ with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, sweep_cons, gate_prodKet, ih, Function.update_idem,
      Function.update_self, sweep_cons]

theorem sweep_flatMap_prodKet (l : List ι) (nd : l.Nodup) (gs : ∀ i, List (Gate (A i)))
    (χ : ∀ i, Ket (A i)) :
    sweep (l.flatMap fun i => (gs i).map (Gate.rename (Function.Embedding.sigmaMk i)))
        (prodKet χ) =
      prodKet (fun i => if i ∈ l then sweep (gs i) (χ i) else χ i) := by
  induction l generalizing χ with
  | nil => simp
  | cons i l ih =>
    have hi : i ∉ l := (List.nodup_cons.mp nd).1
    rw [List.flatMap_cons, sweep_append, sweep_prodKet, ih (List.nodup_cons.mp nd).2]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]

theorem famLayer_prodKet (p : ∀ i, Program (A i)) (t : ℕ) (χ : ∀ i, Ket (A i)) :
    sweep (famLayer p t).gates (prodKet χ) =
      prodKet (fun i => sweep ((p i).getD t idle).gates (χ i)) := by
  have := sweep_flatMap_prodKet (Finset.univ : Finset ι).toList (Finset.nodup_toList _)
    (fun i => ((p i).getD t idle).gates) χ
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true] at this
  exact this

theorem run_getD_toList {V : Type*} [DecidableEq V] (p : Program V) (t : ℕ) (φ : Ket V) :
    run (p[t]?).toList φ = sweep (p.getD t idle).gates φ := by
  rw [List.getD_eq_getElem?_getD]
  cases p[t]? with
  | none => rfl
  | some l => rfl

theorem run_range_famLayer (p : ∀ i, Program (A i)) (D : ℕ) (χ : ∀ i, Ket (A i)) :
    run ((List.range D).map (famLayer p)) (prodKet χ) =
      prodKet (fun i => run ((p i).take D) (χ i)) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [List.range_succ, List.map_append, run_append, ih, List.map_singleton, run_singleton,
      famLayer_prodKet]
    congr 1
    funext i
    rw [List.take_add_one, run_append, run_getD_toList]

/-- Running the family on a product ket runs every program on its factor. -/
theorem parFamily_run (p : ∀ i, Program (A i)) (χ : ∀ i, Ket (A i)) :
    run (parFamily p) (prodKet χ) = prodKet (fun i => run (p i) (χ i)) := by
  rw [parFamily, run_range_famLayer]
  congr 1
  funext i
  rw [List.take_of_length_le]
  exact Finset.le_sup (f := fun i => depth (p i)) (Finset.mem_univ i)

omit [DecidableEq ι] [∀ i, DecidableEq (A i)] in
theorem prodKet_smul (c : ι → ℂ) (χ : ∀ i, Ket (A i)) :
    prodKet (fun i => c i • χ i) = (∏ i, c i) • prodKet χ := by
  funext x
  simp [prodKet, Finset.prod_mul_distrib]

/-- Clean parallel composition: if every program maps its input to its
output up to a global phase, the family does so with the product phase. -/
theorem parFamily_clean (p : ∀ i, Program (A i)) (φ χ : ∀ i, Ket (A i))
    (h : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ run (p i) (φ i) = c • χ i) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ run (parFamily p) (prodKet φ) = c • prodKet χ := by
  choose c hc hrun using h
  refine ⟨∏ i, c i, by simp [norm_prod, hc], ?_⟩
  rw [parFamily_run, ← prodKet_smul]
  simp only [hrun]

end Family

end DepthReduction.Manuscript
