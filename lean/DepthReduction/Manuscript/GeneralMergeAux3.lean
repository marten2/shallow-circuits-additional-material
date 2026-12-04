module

public import DepthReduction.Manuscript.GeneralMergeAux2

/-! # Generic bookkeeping for the branch amplitude of `lem:general-merge`

Helper for `Manuscript.GeneralMerge` (counting.tex, `lem:general-merge`): once the branch of a pair is fixed, the
catalysts are independent registers acted on by operators that touch one
register at a time, with classical controls read on other wires. This file
provides the generic tools to compute such amplitudes.

* `sum_hKernel_fam`: a Hadamard kernel supported on the image of an injective
  family of wires reduces the sum over all words to a sum over the family.
* **Families of registers** (`famKet`): a ket `g(x) · ∏_i χ_i(x)(x|_i)` with
  `g` and the controls of `χ_i` reading only wires outside the family. Hadamard
  layers on the family (`fam_boundary`), diagonals splitting over the
  registers (`fam_diag`), controlled wire permutations inside the registers
  (`fam_permute`) act register by register; programs and permutations away
  from the family act on `g` only (`fam_run_off`, `fam_permute_off`).
* `LocOn`: an operator that never changes the wires `T` reads its input only
  on the slice of the output's `T`-values (`LocOn.congr`, G1).
* `boundary_inl`: a Hadamard layer on `A ⊕ E` off the reference, sliced at the
  reference.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Slots

/-! ## Sums over the words of a family of wires -/

section SumFam

variable {W F : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]

/-- The word `x` with the wires `e f` overwritten by `v f`. -/
noncomputable def mergeE (e : F → W) (x : W → Bool) (v : F → Bool) : W → Bool := by
  classical
  exact fun w => if h : ∃ f, e f = w then v h.choose else x w

omit [Fintype W] [DecidableEq F] in
theorem mergeE_e {e : F → W} (he : Function.Injective e) (x : W → Bool) (v : F → Bool) (f : F) :
    mergeE e x v (e f) = v f := by
  unfold mergeE
  split
  · next h' => rw [he h'.choose_spec]
  · next h' => exact absurd ⟨f, rfl⟩ h'

omit [Fintype W] [DecidableEq F] in
theorem mergeE_out (e : F → W) (x : W → Bool) (v : F → Bool) (w : W) (hw : ∀ f, e f ≠ w) :
    mergeE e x v w = x w := by
  unfold mergeE
  split
  · next h' => exact absurd h'.choose_spec (hw _)
  · rfl

theorem mergeE_injective {e : F → W} (he : Function.Injective e) (x : W → Bool) :
    Function.Injective (mergeE e x) := by
  intro v v' h
  funext f
  have := congrFun h (e f)
  rwa [mergeE_e he, mergeE_e he] at this

/-- The Hadamard kernel at a merged word: only the family contributes. -/
theorem hKernel_mergeE {e : F → W} (he : Function.Injective e) (s : W → Bool)
    (hs : ∀ w, s w = true → ∃ f, e f = w) (x : W → Bool) (v : F → Bool) :
    hKernel s x (mergeE e x v) = ∏ f, hFactor (s (e f)) (x (e f)) (v f) := by
  rw [hKernel, ← Finset.prod_mul_prod_compl (Finset.univ.image e)]
  have h2 : ∏ w ∈ (Finset.univ.image e)ᶜ, hFactor (s w) (x w) (mergeE e x v w) = 1 := by
    refine Finset.prod_eq_one fun w hw => ?_
    have hw' : ∀ f, e f ≠ w := fun f hf => by
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hw
      exact hw f hf
    have hsw : s w = false := by
      cases h : s w
      · rfl
      · obtain ⟨f, hf⟩ := hs w h; exact absurd hf (hw' f)
    rw [mergeE_out e x v w hw', hsw]
    simp [hFactor]
  rw [h2, mul_one, Finset.prod_image (fun a _ b _ h => he h)]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [mergeE_e he]

/-- **A Hadamard kernel supported on a family.** If the Hadamard wires `s` lie
in the image of the injective family `e`, the sum over all words reduces to
the words that agree with `x` off the family. -/
theorem sum_hKernel_fam {e : F → W} (he : Function.Injective e) (s : W → Bool)
    (hs : ∀ w, s w = true → ∃ f, e f = w) (x : W → Bool) (Φ : (W → Bool) → ℂ) :
    ∑ y, hKernel s x y * Φ y =
      ∑ v : F → Bool, (∏ f, hFactor (s (e f)) (x (e f)) (v f)) * Φ (mergeE e x v) := by
  simp only [← hKernel_mergeE he s hs x]
  rw [← Finset.sum_image (f := fun y => hKernel s x y * Φ y)
    (fun v _ v' _ h => mergeE_injective he x h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
  have hne : ∃ w, (∀ f, e f ≠ w) ∧ y w ≠ x w := by
    by_contra hc
    push Not at hc
    apply hy
    refine Finset.mem_image.2 ⟨fun f => y (e f), Finset.mem_univ _, funext fun w => ?_⟩
    by_cases hw : ∃ f, e f = w
    · obtain ⟨f, rfl⟩ := hw
      rw [mergeE_e he]
    · push Not at hw
      rw [mergeE_out e x _ w hw, hc w hw]
  obtain ⟨w, hw, hyw⟩ := hne
  have hsw : s w = false := by
    cases h : s w
    · rfl
    · obtain ⟨f, hf⟩ := hs w h; exact absurd hf (hw f)
  rw [hKernel, Finset.prod_eq_zero (Finset.mem_univ w), zero_mul]
  simp [hFactor, hsw, hyw]

end SumFam

/-! ## The reference `E` of a Hadamard layer off the reference -/

section Inl

variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

theorem mergeE_inl (x : A → Bool) (e : E → Bool) (v : A → Bool) :
    mergeE (Sum.inl : A → A ⊕ E) (Sum.elim x e) v = Sum.elim v e := by
  funext w
  rcases w with a | b
  · exact mergeE_e Sum.inl_injective _ _ a
  · exact mergeE_out _ _ _ _ fun f => by simp

/-- A Hadamard layer on `A ⊕ E` that does not touch the reference acts slice by
slice of the reference. -/
theorem boundary_inl (s : A → Bool) (Φ : Ket (A ⊕ E)) (x : A → Bool) (e : E → Bool) :
    run [TerminalChain.boundary (Sum.elim s fun _ => false)] Φ (Sum.elim x e) =
      run [TerminalChain.boundary s] (fun x' => Φ (Sum.elim x' e)) x := by
  rw [boundary_sweep, boundary_sweep]
  simp only
  rw [sum_hKernel_fam (e := (Sum.inl : A → A ⊕ E)) Sum.inl_injective]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [mergeE_inl]
    rfl
  · intro w hw
    rcases w with a | b
    · exact ⟨a, rfl⟩
    · exact absurd hw (by simp)

end Inl

/-! ## Diagonals commute with programs on other wires -/

section DiagComm

variable {W : Type*} [DecidableEq W]

theorem gate_diagOp_comm (g : Gate W) (c : (W → Bool) → ℂ)
    (hc : ∀ x x' : W → Bool, (∀ w, w ∉ g.support → x w = x' w) → c x = c x')
    (ψ : Ket W) : g.act (diagOp c ψ) = diagOp c (g.act ψ) := by
  have flip (a : W) (qs : Finset W) (hqs : qs ⊆ g.support) (x : W → Bool) :
      c (flipTargets a qs x) = c x := by
    apply hc
    intro w hw
    have : w ∉ qs := fun h => hw (hqs h)
    simp [flipTargets, this]
  cases g with
  | H q =>
    funext x
    have hq : ∀ b, c (Function.update x q b) = c x := fun b => by
      apply hc
      intro w hw
      have : w ≠ q := fun h => hw (by simp [Gate.support, h])
      simp [Function.update_of_ne this]
    simp only [Gate.act, diagOp, hq, Slots.H]
    ring
  | S q => funext x; simp only [Gate.act, diagOp]; ring
  | T q => funext x; simp only [Gate.act, diagOp]; ring
  | cnot a t h =>
    funext x
    simp only [Gate.act, diagOp]
    rw [flip a {t} (by simp [Gate.support]) x]
  | fanout a qs h =>
    funext x
    simp only [Gate.act, diagOp]
    rw [flip a qs (by simp [Gate.support]) x]

/-- A diagonal commutes with a program on wires it does not read. -/
theorem run_diagOp_comm (p : Program W) (c : (W → Bool) → ℂ)
    (hc : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ x x' : W → Bool, (∀ w, w ∉ g.support → x w = x' w) →
      c x = c x')
    (ψ : Ket W) : run p (diagOp c ψ) = diagOp c (run p ψ) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    have hs : ∀ (gs : List (Gate W)), (∀ g ∈ gs, ∀ x x' : W → Bool,
        (∀ w, w ∉ g.support → x w = x' w) → c x = c x') →
        ∀ ψ, sweep gs (diagOp c ψ) = diagOp c (sweep gs ψ) := by
      intro gs hgs
      induction gs with
      | nil => intro ψ; rfl
      | cons g gs ihg =>
        intro ψ
        rw [sweep_cons, sweep_cons, gate_diagOp_comm g c (hgs g (by simp)),
          ihg fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')]
    rw [run_cons, run_cons, hs l.gates (hc l (by simp)),
      ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))]

/-- A diagonal commutes with a Hadamard layer on wires it does not read. -/
theorem boundary_diagOp_comm [Fintype W] (s : W → Bool) (c : (W → Bool) → ℂ)
    (hc : ∀ x x' : W → Bool, (∀ w, s w = false → x w = x' w) → c x = c x') (ψ : Ket W) :
    run [TerminalChain.boundary s] (diagOp c ψ) = diagOp c (run [TerminalChain.boundary s] ψ) := by
  refine run_diagOp_comm _ c (fun l hl g hg x x' hxx' => hc x x' fun w hw => hxx' w ?_) ψ
  simp only [List.mem_singleton] at hl
  subst hl
  obtain ⟨v, hv, rfl⟩ := mem_boundary_gates hg
  simp only [Gate.support, Finset.mem_singleton]
  rintro rfl
  rw [hv] at hw
  exact absurd hw (by decide)

end DiagComm

/-! ## Operators that never change a set of wires -/

section Loc

variable {W : Type*}

/-- `O` reads its input only on the slice of the `T`-values of its output
(it never changes the `T`-wires, possibly reading them as controls). -/
def LocOn (T : W → Bool) (O : Ket W → Ket W) : Prop :=
  ∀ ψ y, O ψ y = O (fun x => ψ (mergeOn T y x)) y

theorem LocOn.ofFreeOn [DecidableEq W] {T : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O) :
    LocOn T O := h.loc

theorem LocOn.id (T : W → Bool) : LocOn T (fun ψ => ψ) := by
  intro ψ y; simp [mergeOn_self]

theorem LocOn.diag (T : W → Bool) (c : (W → Bool) → ℂ) : LocOn T (diagOp c) := by
  intro ψ y; simp [diagOp, mergeOn_self]

theorem LocOn.phase (T : W → Bool) (g : (W → Bool) → Bool) : LocOn T (phaseOp g) := by
  intro ψ y; simp [phaseOp, mergeOn_self]

theorem LocOn.comp {T : W → Bool} {O₁ O₂ : Ket W → Ket W} (h₁ : LocOn T O₁) (h₂ : LocOn T O₂) :
    LocOn T (fun ψ => O₁ (O₂ ψ)) := by
  intro ψ y
  have e : (fun x => O₂ ψ (mergeOn T y x)) =
      fun x => O₂ (fun x' => ψ (mergeOn T y x')) (mergeOn T y x) := by
    funext x
    rw [h₂ ψ, h₂ (fun x' => ψ (mergeOn T y x'))]
    simp only [mergeOn_mergeOn, mergeOn_left]
  simp only
  rw [h₁ (O₂ ψ), e, ← h₁]

theorem LocOn.permute {T : W → Bool} (F : (W → Bool) → W → Bool)
    (hF : ∀ y w, T w = true → F y w = y w) : LocOn T (permuteKet F) := by
  intro ψ y
  simp only [permuteKet]
  congr 1
  funext w
  simp only [mergeOn]
  split
  · next hw => exact hF y w hw
  · rfl

/-- **Fixed reads.** Two inputs that agree on the slice of the `T`-values of
`y` give the same output at `y`. -/
theorem LocOn.congr {T : W → Bool} {O : Ket W → Ket W} (h : LocOn T O) {ψ ψ' : Ket W}
    (y : W → Bool) (hψ : ∀ x, (∀ w, T w = true → x w = y w) → ψ x = ψ' x) : O ψ y = O ψ' y := by
  rw [h ψ, h ψ']
  congr 1
  funext x
  apply hψ
  intro w hw
  simp [mergeOn, hw]

end Loc

/-! ## Families of registers -/

section Family

variable {W : Type*} [Fintype W] [DecidableEq W] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] (emb : (Σ i, R i) → W)

/-- The word of the register `i` of the family. -/
def famRes (x : W → Bool) (i : ι) : R i → Bool := fun a => x (emb ⟨i, a⟩)

/-- `f` reads only wires outside the family. -/
def OffFam {α : Type*} (f : (W → Bool) → α) : Prop :=
  ∀ x x', (∀ w, (∀ a, emb a ≠ w) → x w = x' w) → f x = f x'

/-- A product over the registers of a family, with a factor `g` on the other
wires; the register states `χ_i` may depend on classical controls outside the
family. -/
def famKet (g : (W → Bool) → ℂ) (χ : ∀ i, (W → Bool) → Ket (R i)) : Ket W :=
  fun x => g x * ∏ i, χ i x (famRes emb x i)

variable {emb}

theorem famKet_apply (g : (W → Bool) → ℂ) (χ : ∀ i, (W → Bool) → Ket (R i)) (x : W → Bool) :
    famKet emb g χ x = g x * ∏ i, χ i x (famRes emb x i) := rfl

theorem famRes_mergeE (he : Function.Injective emb) (x : W → Bool) (v : (Σ i, R i) → Bool)
    (i : ι) : famRes emb (mergeE emb x v) i = fun a => v ⟨i, a⟩ := by
  funext a
  exact mergeE_e he x v _

theorem offFam_mergeE {α : Type*} {f : (W → Bool) → α} (hf : OffFam emb f) (x : W → Bool)
    (v : (Σ i, R i) → Bool) : f (mergeE emb x v) = f x :=
  hf _ _ fun w hw => mergeE_out emb x v w hw

/-- Sums over the words of a family of registers factor over the registers. -/
theorem sum_sigma_prod (G : ∀ i, (R i → Bool) → ℂ) :
    ∑ v : (Σ i, R i) → Bool, ∏ i, G i (fun a => v ⟨i, a⟩) = ∏ i, ∑ u : R i → Bool, G i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => Bool) _ _ fun v => rfl

/-- **Hadamards on a family** act register by register. -/
theorem fam_boundary (he : Function.Injective emb) (s : W → Bool)
    (hs : ∀ w, s w = true → ∃ a, emb a = w) (g : (W → Bool) → ℂ) (χ : ∀ i, (W → Bool) → Ket (R i))
    (hg : OffFam emb g) (hχ : ∀ i, OffFam emb (χ i)) :
    run [TerminalChain.boundary s] (famKet emb g χ) =
      famKet emb g (fun i x => run [TerminalChain.boundary (fun a => s (emb ⟨i, a⟩))] (χ i x)) := by
  funext x
  rw [boundary_sweep]
  simp only
  rw [sum_hKernel_fam he s hs]
  simp only [famKet_apply, offFam_mergeE hg, famRes_mergeE he, fun i => offFam_mergeE (hχ i),
    boundary_sweep]
  have e : ∀ v : (Σ i, R i) → Bool,
      (∏ f, hFactor (s (emb f)) (x (emb f)) (v f)) * (g x * ∏ i, χ i x fun a => v ⟨i, a⟩) =
        g x * ∏ i, ((∏ a, hFactor (s (emb ⟨i, a⟩)) (x (emb ⟨i, a⟩)) (v ⟨i, a⟩)) *
          χ i x fun a => v ⟨i, a⟩) := by
    intro v
    rw [Fintype.prod_sigma, Finset.prod_mul_distrib]
    ring
  simp only [e, ← Finset.mul_sum]
  congr 1
  rw [sum_sigma_prod (fun i u => (∏ a, hFactor (s (emb ⟨i, a⟩)) (x (emb ⟨i, a⟩)) (u a)) *
    χ i x u)]
  rfl

/-- **Diagonals** splitting over the registers act register by register. -/
theorem fam_diag (c : (W → Bool) → ℂ) (c0 : (W → Bool) → ℂ)
    (cs : ∀ i, (W → Bool) → (R i → Bool) → ℂ)
    (hc : ∀ x, c x = c0 x * ∏ i, cs i x (famRes emb x i))
    (g : (W → Bool) → ℂ) (χ : ∀ i, (W → Bool) → Ket (R i)) :
    diagOp c (famKet emb g χ) =
      famKet emb (fun x => c0 x * g x) (fun i x => diagOp (cs i x) (χ i x)) := by
  funext x
  simp only [diagOp, famKet_apply, hc, Finset.prod_mul_distrib]
  ring

/-- **Controlled permutations inside the registers** act register by register. -/
theorem fam_permute (F : (W → Bool) → W → Bool) (π : ∀ i, (W → Bool) → Equiv.Perm (R i))
    (hout : ∀ x w, (∀ a, emb a ≠ w) → F x w = x w)
    (hin : ∀ x i a, F x (emb ⟨i, a⟩) = x (emb ⟨i, π i x a⟩))
    (g : (W → Bool) → ℂ) (χ : ∀ i, (W → Bool) → Ket (R i))
    (hg : OffFam emb g) (hχ : ∀ i, OffFam emb (χ i)) :
    permuteKet F (famKet emb g χ) =
      famKet emb g (fun i x => Circuit.relabel (π i x) (χ i x)) := by
  funext x
  have hFx : ∀ w, (∀ a, emb a ≠ w) → F x w = x w := hout x
  simp only [permuteKet, famKet_apply, hg (F x) x hFx, fun i => hχ i (F x) x hFx]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Circuit.relabel]
  congr 1
  funext a
  simp only [famRes, Function.comp_apply, hin]

/-- A permutation that never changes the family acts on the other factor. -/
theorem fam_permute_off (F : (W → Bool) → W → Bool)
    (hfix : ∀ x a, F x (emb a) = x (emb a))
    (g : (W → Bool) → ℂ) (χ : ∀ i, Ket (R i)) :
    permuteKet F (famKet emb g fun i _ => χ i) = famKet emb (permuteKet F g) fun i _ => χ i := by
  funext x
  simp only [permuteKet, famKet_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  funext a
  exact hfix x _

/-- A program away from the family acts on the other factor. -/
theorem fam_run_off (p : Program W)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ w ∈ g.support, ∀ a, emb a ≠ w)
    (g : (W → Bool) → ℂ) (χ : ∀ i, Ket (R i)) :
    run p (famKet emb g fun i _ => χ i) = famKet emb (run p g) fun i _ => χ i := by
  classical
  let K : (W → Bool) → ℂ := fun x => ∏ i, χ i (famRes emb x i)
  have e1 : (famKet emb g fun i _ => χ i) = diagOp K g := by
    funext x; simp only [famKet_apply, diagOp, K]; ring
  have e2 : (famKet emb (run p g) fun i _ => χ i) = diagOp K (run p g) := by
    funext x; simp only [famKet_apply, diagOp, K]; ring
  rw [e1, e2, run_diagOp_comm]
  intro l hl gt hgt x x' hxx'
  simp only [K]
  congr 1
  funext i
  congr 1
  funext a
  exact hxx' _ fun hm => hp l hl gt hgt _ hm _ rfl

theorem offFam_famRes_const {α : Type*} (c : α) : OffFam emb (fun _ : W → Bool => c) :=
  fun _ _ _ => rfl

end Family

end DepthReduction.Manuscript
