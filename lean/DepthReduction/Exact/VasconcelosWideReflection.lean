module

public import DepthReduction.Manuscript.Vasconcelos
public import DepthReduction.Exact.ZeroReflection
public import DepthReduction.Exact.ContinuousIsometry

/-! # A wide exact reflection on selected zero wires -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideReflection

open Circuit Manuscript

noncomputable section

variable {W : Type} [DecidableEq W]

/-- Negate the amplitudes whose selected coordinates are all zero. -/
def reflectZeros (s : Finset W) (ψ : Ket W) : Ket W := fun x =>
  if ∀ i ∈ s, x i = false then -ψ x else ψ x

private def flipWord (s : Finset W) (x : W → Bool) : W → Bool :=
  fun i => if i ∈ s then !x i else x i

/-- An ordinary NOT written as a zero-control wide gate. -/
def flipGate (i : W) : CGate W := .mcx ∅ i (by simp)

/-- Simultaneous NOT on the selected wires. -/
def flipClock (s : Finset W) : CLayer W :=
  ⟨s.toList.map flipGate, by
    apply List.pairwise_map.mpr
    have h : s.toList.Pairwise (· ≠ ·) := Finset.nodup_toList s
    exact h.imp (by intro i j hij; simpa [flipGate, CGate.support] using hij)⟩

/-- A layer containing one gate. -/
def clock (g : CGate W) : CLayer W := ⟨[g], by simp⟩

private theorem flipGate_action (i : W) (ψ : Ket W) (x : W → Bool) :
    (flipGate i).act ψ x = ψ (Function.update x i (!x i)) := by
  simp [flipGate, CGate.act]

private theorem flipWord_insert (i : W) (s : Finset W) (fresh : i ∉ s) (x : W → Bool) :
    Function.update (flipWord s x) i (!(flipWord s x i)) = flipWord (insert i s) x := by
  funext j
  by_cases same : j = i
  · subst j
    simp [flipWord, fresh]
  · simp [flipWord, same, Function.update_of_ne]

private theorem flipWord_involutive (s : Finset W) : Function.Involutive (flipWord s) := by
  intro x
  funext i
  by_cases hi : i ∈ s <;> simp [flipWord, hi]

private theorem flips_action (is : List W) (h : is.Nodup) (ψ : Ket W) (x : W → Bool) :
    csweep (is.map flipGate) ψ x = ψ (flipWord is.toFinset x) := by
  induction is generalizing ψ with
  | nil =>
    change ψ x = ψ (flipWord ∅ x)
    congr 1
  | cons i is ih =>
    change csweep (is.map flipGate) ((flipGate i).act ψ) x = _
    have fresh : i ∉ is.toFinset := by simpa using (List.nodup_cons.mp h).1
    rw [ih h.of_cons, flipGate_action, List.toFinset_cons, flipWord_insert _ _ fresh]

private theorem flipClock_action (s : Finset W) (ψ : Ket W) :
    csweep (flipClock s).gates ψ = ψ ∘ flipWord s := by
  funext x
  simpa [flipClock] using flips_action s.toList (Finset.nodup_toList s) ψ x

private theorem update_controls (cs : Finset W) (t : W) (fresh : t ∉ cs)
    (x : W → Bool) (b : Bool) :
    (∀ i ∈ cs, Function.update x t b i = true) ↔ ∀ i ∈ cs, x i = true := by
  have same (i : W) (hi : i ∈ cs) : Function.update x t b i = x i :=
    Function.update_of_ne (show i ≠ t by intro eq; subst i; exact fresh hi) _ _
  constructor <;> intro h i hi <;> simpa only [same i hi] using h i hi

private theorem target_H_mcx (cs : Finset W) (t : W) (fresh : t ∉ cs) (ψ : Ket W) :
    (Gate.H t).act ((CGate.mcx cs t fresh).act ((Gate.H t).act ψ)) =
      (CGate.cnz cs t fresh).act ψ := by
  classical
  funext x
  let c := decide (∀ i ∈ cs, x i = true)
  let f (b : Bool) := ψ (Function.update x t b)
  have action (b : Bool) :
      (CGate.mcx cs t fresh).act ((Gate.H t).act ψ) (Function.update x t b) =
        Slots.H f (xor b c) := by
    change (Gate.H t).act ψ
      (Function.update (Function.update x t b) t
        (xor (Function.update x t b t) (decide (∀ i ∈ cs, Function.update x t b i = true)))) = _
    simp only [Function.update_self, update_controls cs t fresh, c, Function.update_idem]
    change Slots.H (fun a => ψ (Function.update (Function.update x t (xor b c)) t a))
      (Function.update x t (xor b c) t) = _
    simp only [Function.update_self, Function.update_idem, f, c]
  have x_eq : f (x t) = ψ x := by
    simp [f, Function.update_eq_self]
  change Slots.H (fun b => (CGate.mcx cs t fresh).act ((Gate.H t).act ψ)
    (Function.update x t b)) (x t) = Slots.phase (x t && c) * ψ x
  rw [funext action, ← x_eq]
  have square : Slots.scale^2 = (1 : ℂ)/2 := by rw [pow_two, Slots.scale_sq]
  cases c <;> cases x t <;> simp [Slots.H, Slots.phase] <;> ring_nf <;> rw [square] <;> ring

/-- Five parallel clocks using one multi-control site. The target is
an existing wire of the selected block. -/
def workReflection (s : Finset W) (target : W) : CProgram W :=
  [flipClock s, clock (.native (.H target)),
    clock (.mcx (s.erase target) target (Finset.notMem_erase _ _)),
    clock (.native (.H target)), flipClock s]

theorem workReflection_depth (s : Finset W) (target : W) :
    cdepth (workReflection s target) = 5 := rfl

theorem workReflection_gate_count (s : Finset W) (target : W) :
    ((workReflection s target).map (fun l => l.gates.length)).sum = 2*s.card+3 := by
  simp [workReflection, clock, flipClock]
  omega

/-- The reflection uses no fanout and its largest control support fits
exactly in the selected block. -/
theorem workReflection_allowed (s : Finset W) {target : W} (ht : target ∈ s)
    (fan cap : ℝ) (control : (s.card : ℝ) ≤ cap) :
    ∀ l ∈ workReflection s target, ∀ g ∈ l.gates, WideAllowed fan cap g := by
  have cap_one : (1 : ℝ) ≤ cap :=
    (show (1 : ℝ) ≤ (s.card : ℝ) by
      exact_mod_cast (Finset.card_pos.mpr ⟨target, ht⟩)).trans control
  have flip_allowed (g : CGate W) (hg : g ∈ (flipClock s).gates) : WideAllowed fan cap g := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    simpa [flipGate, WideAllowed] using cap_one
  intro l hl g hg
  simp only [workReflection, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact flip_allowed g hg
  · obtain rfl := List.mem_singleton.mp hg
    trivial
  · obtain rfl := List.mem_singleton.mp hg
    have count : (s.erase target).card+1 = s.card := Finset.card_erase_add_one ht
    simpa [WideAllowed, count] using control
  · obtain rfl := List.mem_singleton.mp hg
    trivial
  · exact flip_allowed g hg

/-- Exact ambient action on arbitrary kets. Values and entanglement on
all other wires are preserved. -/
theorem workReflection_action (s : Finset W) {target : W} (ht : target ∈ s) (ψ : Ket W) :
    crun (workReflection s target) ψ = reflectZeros s ψ := by
  classical
  change csweep (flipClock s).gates
    ((Gate.H target).act ((CGate.mcx (s.erase target) target (Finset.notMem_erase _ _)).act
      ((Gate.H target).act (csweep (flipClock s).gates ψ)))) = _
  rw [target_H_mcx, flipClock_action, flipClock_action]
  funext x
  let y := flipWord s x
  change Slots.phase (y target && decide (∀ i ∈ s.erase target, y i = true)) *
    ψ (flipWord s y) = reflectZeros s ψ x
  rw [flipWord_involutive s x]
  have all : (y target = true ∧ ∀ i ∈ s.erase target, y i = true) ↔
      ∀ i ∈ s, x i = false := by
    constructor
    · rintro ⟨hq, hcs⟩ i hi
      by_cases h : i = target
      · subst i
        simpa [y, flipWord, ht] using hq
      · simpa [y, flipWord, hi] using hcs i (Finset.mem_erase.mpr ⟨h, hi⟩)
    · intro h
      exact ⟨by simp [y, flipWord, ht, h target ht],
        fun i hi => by
          have hs := Finset.mem_of_mem_erase hi
          simp [y, flipWord, hs, h i hs]⟩
  have flag : (y target && decide (∀ i ∈ s.erase target, y i = true)) =
      decide (∀ i ∈ s, x i = false) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using all
  rw [flag]
  by_cases h : ∀ i ∈ s, x i = false <;> simp [reflectZeros, Slots.phase, h]

/-- Reflect all work wires in place using one selected work wire as
the Hadamard-conjugated target. -/
theorem zeroReflection_wide {L A : Type} [Fintype A] [DecidableEq L] [DecidableEq A]
    (target : A) (fan cap : ℝ) (control : (Fintype.card A : ℝ) ≤ cap) :
    ∃ p : CProgram (L ⊕ A), cdepth p = 5 ∧
      (p.map (fun l => l.gates.length)).sum = 2*Fintype.card A+3 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) ∧
      ∀ ψ, crun p ψ = zeroReflection ψ := by
  let s := (Finset.univ : Finset A).map (Function.Embedding.inr : A ↪ L ⊕ A)
  have ht : Sum.inr target ∈ s := by simp [s]
  have count : s.card = Fintype.card A := by simp [s]
  refine ⟨workReflection s (.inr target), workReflection_depth _ _, ?_,
    workReflection_allowed s ht fan cap (by simpa [count] using control), ?_⟩
  · rw [workReflection_gate_count, count]
  · intro ψ
    rw [workReflection_action _ ht]
    funext x
    simp [reflectZeros, zeroReflection, s]

/-- A single clean bit gives a reflection even when the selected block
is empty. The bit is returned exactly for every input ket. -/
theorem reflectZeros_with_clean_bit (s : Finset W) (fan cap : ℝ)
    (control : ((s.card+1 : ℕ) : ℝ) ≤ cap) :
    ∃ p : CProgram (W ⊕ Unit), cdepth p = 5 ∧
      (p.map (fun l => l.gates.length)).sum = 2*s.card+5 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) ∧
      ∀ ψ, crun p (cleanInput ψ) = cleanInput (reflectZeros s ψ) := by
  let ss := insert (Sum.inr ()) (s.map (Function.Embedding.inl : W ↪ W ⊕ Unit))
  have target : Sum.inr () ∈ ss := by simp [ss]
  have count : ss.card = s.card+1 := by simp [ss, Finset.card_insert_of_notMem]
  refine ⟨workReflection ss (.inr ()), workReflection_depth _ _, ?_,
    workReflection_allowed ss target fan cap (by simpa [count] using control), ?_⟩
  · rw [workReflection_gate_count, count]
    omega
  · intro ψ
    rw [workReflection_action _ target]
    funext x
    change (if ∀ i ∈ ss, x i = false then -cleanInput ψ x else cleanInput ψ x) =
      cleanInput (reflectZeros s ψ) x
    have hh : (∀ i ∈ ss, x i = false) ↔
        x (.inr ()) = false ∧ ∀ i ∈ s, x (.inl i) = false := by simp [ss]
    simp only [hh]
    by_cases hextra : x (.inr ()) = false <;>
      simp [cleanInput, reflectZeros, hextra, Function.comp_def]

private def mcxWord (cs : Finset W) (t : W) (x : W → Bool) : W → Bool :=
  Function.update x t (xor (x t) (decide (∀ i ∈ cs, x i = true)))

private theorem mcxWord_involutive (cs : Finset W) (t : W) (fresh : t ∉ cs) :
    Function.Involutive (mcxWord cs t) := by
  intro x
  unfold mcxWord
  simp only [Function.update_self, update_controls cs t fresh, Function.update_idem]
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Function.update_eq_self]

/-- Every allowed gate has a one-clock inverse with the same wires.
Only the quarter-turn and its explicit negative angle are exchanged. -/
def inverseGate (g : CGate W) : CGate W :=
  match g with
  | .native (.S q) => .phase q (-(Real.pi / 2))
  | .phase q θ => if θ = Real.pi then .phase q Real.pi else .native (.S q)
  | g => g

theorem inverseGate_support (g : CGate W) : (inverseGate g).support = g.support := by
  cases g with
  | native g => cases g <;> rfl
  | phase q θ => by_cases h : θ = Real.pi <;> simp [inverseGate, h, CGate.support, Gate.support]
  | «local» | mcx | cnz => rfl

theorem inverseGate_allowed {g : CGate W} {fan cap : ℝ} (ok : WideAllowed fan cap g) :
    WideAllowed fan cap (inverseGate g) := by
  cases g with
  | native g => cases g <;> first | exact ok | exact Or.inr rfl
  | phase q θ =>
    by_cases h : θ = Real.pi <;> simp [inverseGate, h, WideAllowed]
  | «local» | mcx | cnz => exact ok

private theorem exp_pi_phase : Complex.exp (Complex.I*(Real.pi : ℂ)) = -1 := by
  rw [mul_comm]
  exact Complex.exp_pi_mul_I

private theorem exp_neg_half_phase : Complex.exp (-(Complex.I*((Real.pi : ℂ)/2))) = -Complex.I := by
  rw [show -(Complex.I*((Real.pi : ℂ)/2)) = -(Real.pi : ℂ)/2*Complex.I by ring]
  exact Complex.exp_neg_pi_div_two_mul_I

theorem inverseGate_cancel {g : CGate W} {fan cap : ℝ} (ok : WideAllowed fan cap g)
    (ψ : Ket W) : (inverseGate g).act (g.act ψ) = ψ := by
  cases g with
  | native a =>
    cases a with
    | H q =>
      funext x
      simpa [inverseGate, CGate.act, Gate.act, Function.update_self, Function.update_idem,
        Function.update_eq_self] using
        congrFun (Slots.H_twice (fun b => ψ (Function.update x q b))) (x q)
    | S q =>
      funext x; cases h : x q <;>
        simp [inverseGate, CGate.act, Gate.act, h, exp_neg_half_phase, ← mul_assoc]
    | T q => exact False.elim ok
    | cnot c t fresh =>
      funext x
      exact congrArg ψ (flipTargets_twice c {t} (by simpa using fresh) x)
    | fanout c ts fresh => exact fanout_self_inverse c ts fresh ψ
  | phase q θ =>
    rcases (show θ = Real.pi ∨ θ = -(Real.pi/2) from ok) with rfl | rfl
    · funext x; cases h : x q <;>
        simp [inverseGate, CGate.act, h, exp_pi_phase]
    · have hπ : -(Real.pi/2) ≠ Real.pi := by linarith [Real.pi_pos]
      funext x; cases h : x q <;>
        simp [inverseGate, CGate.act, Gate.act, hπ, h, exp_neg_half_phase, ← mul_assoc]
  | «local» => exact False.elim ok
  | mcx cs t fresh =>
    funext x
    exact congrArg ψ (mcxWord_involutive cs t fresh x)
  | cnz cs t fresh =>
    funext x
    change Slots.phase (x t && decide (∀ i ∈ cs, x i = true)) *
      (Slots.phase (x t && decide (∀ i ∈ cs, x i = true)) * ψ x) = ψ x
    cases x t <;> cases decide (∀ i ∈ cs, x i = true) <;> simp [Slots.phase]

/-- Invert the gates in their reversed sweep order within one layer. -/
def inverseClock (l : CLayer W) : CLayer W :=
  ⟨l.gates.reverse.map inverseGate, by
    apply List.pairwise_map.mpr
    apply List.pairwise_reverse.mpr
    exact l.disjoint.imp fun h => by simpa only [inverseGate_support] using h.symm⟩

/-- Reverse the clocks and invert each clock without increasing depth
or gate count. -/
def inverse (p : CProgram W) : CProgram W := p.reverse.map inverseClock

theorem inverse_depth (p : CProgram W) : cdepth (inverse p) = cdepth p := by
  simp [inverse, cdepth]

theorem inverse_gate_count (p : CProgram W) :
    ((inverse p).map (fun l => l.gates.length)).sum = (p.map (fun l => l.gates.length)).sum := by
  simp [inverse, inverseClock, List.map_map, Function.comp_def]

theorem inverse_allowed (p : CProgram W) {fan cap : ℝ}
    (ok : ∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) :
    ∀ l ∈ inverse p, ∀ g ∈ l.gates, WideAllowed fan cap g := by
  intro l hl g hg
  change l ∈ p.reverse.map inverseClock at hl
  obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hl
  change g ∈ source.gates.reverse.map inverseGate at hg
  obtain ⟨gate, hgate, rfl⟩ := List.mem_map.mp hg
  exact inverseGate_allowed (ok source (List.mem_reverse.mp hsource) gate (List.mem_reverse.mp hgate))

private theorem inverse_sweep_cancel (gs : List (CGate W)) {fan cap : ℝ}
    (ok : ∀ g ∈ gs, WideAllowed fan cap g) (ψ : Ket W) :
    csweep (gs.reverse.map inverseGate) (csweep gs ψ) = ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, csweep, List.foldl_append]
    change (inverseGate g).act (csweep (gs.reverse.map inverseGate) (csweep gs (g.act ψ))) = ψ
    rw [ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)), inverseGate_cancel (ok g List.mem_cons_self)]

theorem inverse_cancel (p : CProgram W) {fan cap : ℝ}
    (ok : ∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) (ψ : Ket W) :
    crun (inverse p) (crun p ψ) = ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    simp only [inverse, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, crun_append]
    change csweep (inverseClock l).gates
      (crun (inverse p) (crun p (csweep l.gates ψ))) = ψ
    rw [ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))]
    exact inverse_sweep_cancel l.gates (ok l List.mem_cons_self) ψ

section Ambient

open ObliviousAA (RegisterKet)

variable [Fintype W]

private theorem wide_gate_mass {g : CGate W} {fan cap : ℝ} (ok : WideAllowed fan cap g)
    (ψ : Ket W) : mass (g.act ψ) = mass ψ := by
  cases g with
  | native g => exact mass_sweep [g] ψ
  | phase q θ =>
    unfold mass
    apply Finset.sum_congr rfl
    intro x _
    cases h : x q <;> simp [CGate.act, h, ← Complex.sq_norm, Complex.norm_exp_I_mul_ofReal]
  | «local» => exact False.elim ok
  | mcx cs t fresh =>
    let e : (W → Bool) ≃ (W → Bool) :=
      ⟨mcxWord cs t, mcxWord cs t, mcxWord_involutive cs t fresh,
        mcxWord_involutive cs t fresh⟩
    exact e.sum_comp (fun x => Complex.normSq (ψ x))
  | cnz cs t fresh =>
    unfold mass
    apply Finset.sum_congr rfl
    intro x _
    have norm_phase (b : Bool) : Complex.normSq (Slots.phase b) = 1 := by
      cases b <;> simp [Slots.phase]
    simp only [CGate.act, Complex.normSq_mul, norm_phase, one_mul]

private theorem wide_sweep_mass (gs : List (CGate W)) {fan cap : ℝ}
    (ok : ∀ g ∈ gs, WideAllowed fan cap g) (ψ : Ket W) :
    mass (csweep gs ψ) = mass ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change mass (csweep gs (g.act ψ)) = mass ψ
    rw [ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)), wide_gate_mass (ok g List.mem_cons_self)]

/-- The wide alphabet preserves Euclidean mass on all input
amplitudes, including arbitrary dirty work. -/
theorem wide_run_mass (p : CProgram W) {fan cap : ℝ}
    (ok : ∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) (ψ : Ket W) :
    mass (crun p ψ) = mass ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change mass (crun p (csweep l.gates ψ)) = mass ψ
    rw [ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)), wide_sweep_mass _ (ok l List.mem_cons_self)]

/-- The wide circuit's linear action is an isometry on the whole
finite register. -/
def wideIsometry (p : CProgram W) {fan cap : ℝ}
    (ok : ∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) :
    RegisterKet W →ₗᵢ[ℂ] RegisterKet W where
  toLinearMap :=
    let e := WithLp.linearEquiv 2 ℂ (Ket W)
    e.symm.toLinearMap.comp ((crunLinear p).comp e.toLinearMap)
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, Complex.sq_norm]
    change mass (crunLinear p ψ.ofLp) = mass ψ.ofLp
    rw [crunLinear_apply, wide_run_mass p ok]

/-- The finite-dimensional ambient unitary of a wide program. -/
def wideUnitary (p : CProgram W) {fan cap : ℝ}
    (ok : ∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) :
    RegisterKet W ≃ₗᵢ[ℂ] RegisterKet W :=
  LinearIsometryEquiv.ofSurjective (wideIsometry p ok)
    (LinearMap.injective_iff_surjective.mp (wideIsometry p ok).injective)

theorem wideUnitary_apply (p : CProgram W) {fan cap : ℝ}
    (ok : ∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) (ψ : RegisterKet W) :
    (wideUnitary p ok ψ).ofLp = crun p ψ.ofLp := crunLinear_apply _ _

/-- The exact physical inverse implements the inverse unitary on all
ambient inputs. -/
theorem wideUnitary_inverse_apply (p : CProgram W) {fan cap : ℝ}
    (ok : ∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) (ψ : RegisterKet W) :
    ((wideUnitary p ok).symm ψ).ofLp = crun (inverse p) ψ.ofLp := by
  let v := (wideUnitary p ok).symm ψ
  have forward : crun p v.ofLp = ψ.ofLp := by
    rw [← wideUnitary_apply p ok]
    exact congrArg WithLp.ofLp ((wideUnitary p ok).apply_symm_apply ψ)
  calc
    v.ofLp = crun (inverse p) (crun p v.ofLp) := (inverse_cancel p ok _).symm
    _ = crun (inverse p) ψ.ofLp := by rw [forward]

end Ambient

end

end DepthReduction.Exact.VasconcelosWideReflection
