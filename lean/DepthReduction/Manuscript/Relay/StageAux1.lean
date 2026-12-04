module

public import DepthReduction.Manuscript.Relay.Stage

/-! # Kernels for the stage steps of the relayed seed pass

Generic amplitude identities used by the proofs of `stage_step` and
`final_step` (`lem:relayed`, `construction.tex`, `sec:compose`, `sec:relay`):

* `bell_family`: a parallel family of coherent Bell measurements
  (`Teleport.bellMeasure`, CNOT then `H`, `sec:plan`) on disjoint wire pairs,
  in closed form: the branch at `y` sums over the values `z` of the first
  wires before the measurement, with the Bell bras `⟨Φ_{αβ}|` of
  `lem:shared-port`;
* `choi_contract`: contracting those bras with a Choi state of a program `C`
  applies `C` to the `X^μ Z^ν`-shifted input (`lem:gate-teleport`, from
  `teleport_register_exact` and `teleport_action`);
* `sum_update_fun`: re-indexing a sum over Boolean functions.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank

set_option linter.unusedSectionVars false

/-! ## Gluing configurations -/

theorem glue_off {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (y : B → Bool)
    (a : A → Bool) {b : B} (hb : b ∉ Set.range e) : glue e y a b = y b := by
  classical
  have : (Seed.Native.Spatial.complete e).symm b = .inr ⟨b, hb⟩ := by
    rw [Equiv.symm_apply_eq]; simp [Seed.Native.Spatial.complete]
  simp [glue, this]

/-! ## Sums over Boolean functions -/

theorem sum_update_fun {P : Type} [Fintype P] [DecidableEq P] (h : (P → Bool) → ℂ) (p : P)
    (b : Bool) :
    ∑ z : P → Bool, h (Function.update z p b) =
      ∑ z : P → Bool, (if z p = b then 2 else 0) * h z := by
  have hinv : Function.Involutive (fun z : P → Bool => Function.update z p (!z p)) := by
    intro z; funext q
    dsimp only
    by_cases hq : q = p
    · subst hq; rw [Function.update_self, Function.update_self, Bool.not_not]
    · rw [Function.update_of_ne hq, Function.update_of_ne hq]
  have hB := Fintype.sum_equiv (hinv.toPerm _)
    (fun z => if (hinv.toPerm _ z) p = b then 0 else h (Function.update (hinv.toPerm _ z) p b))
    (fun z => if z p = b then 0 else h (Function.update z p b)) (fun _ => rfl)
  have split : ∀ z : P → Bool, h (Function.update z p b) =
      (if z p = b then h z else 0) + (if z p = b then 0 else h (Function.update z p b)) := by
    intro z
    split_ifs with hz
    · rw [← hz, Function.update_eq_self]; ring
    · ring
  rw [Finset.sum_congr rfl (fun z _ => split z), Finset.sum_add_distrib, ← hB,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Function.Involutive.coe_toPerm, Function.update_self, Function.update_idem]
  by_cases hz : z p = b
  · subst hz
    have : (!z p) ≠ z p := by cases z p <;> decide
    simp only [ite_true, this, ite_false, Function.update_eq_self]
    ring
  · have : (!z p) = b := by revert hz; cases z p <;> cases b <;> simp
    simp only [hz, this, ite_true, ite_false]
    ring

/-! ## A parallel family of Bell measurements -/

section BellFamily

variable {W P : Type} [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P]

/-- One coherent Bell measurement on `(e false, e true)`: the branch at `y`
sums over the value `b` of the first wire before the measurement; the second
wire then held `b ⊕ α` (`α = y (e true)` the parity record). -/
theorem bell_step (e : Bool ↪ W) (Φ : Ket W) (y : W → Bool) :
    run (Seed.Native.Spatial.placed e bellProg) Φ y = ∑ b : Bool,
      Slots.scale * Slots.phase (y (e false) && b) *
        Φ (Function.update (Function.update y (e false) b) (e true) (xor b (y (e true)))) := by
  rw [placed_bell]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  simp only [Teleportation.bra]
  cases b <;> cases hy : y (e true) <;> simp

variable (place : (Σ _ : P, Bool) ↪ W)

/-- The configuration before the Bell measurements of the pairs in `L`: the
first wire of pair `p` held `z p`, the second `z p ⊕ α_p`. -/
def bellSet (L : List P) (z : P → Bool) (y : W → Bool) : W → Bool :=
  glue place y (fun σ => if σ.1 ∈ L then
    (if σ.2 then xor (z σ.1) (y (place ⟨σ.1, true⟩)) else z σ.1) else y (place σ))

/-- The Bell bras of the pairs in `L` (weight `1/2` for the other pairs, which
the sum over `z` counts twice). -/
def bellW (L : List P) (y : W → Bool) (z : P → Bool) : ℂ :=
  ∏ p, if p ∈ L then Slots.scale * Slots.phase (y (place ⟨p, false⟩) && z p) else 1 / 2

theorem bellSet_place (L : List P) (z : P → Bool) (y : W → Bool) (σ : Σ _ : P, Bool) :
    bellSet place L z y (place σ) = if σ.1 ∈ L then
      (if σ.2 then xor (z σ.1) (y (place ⟨σ.1, true⟩)) else z σ.1) else y (place σ) := by
  rw [bellSet, glue_apply]

theorem bellSet_off (L : List P) (z : P → Bool) (y : W → Bool) {w : W}
    (hw : w ∉ Set.range place) : bellSet place L z y w = y w := by
  rw [bellSet, glue_off _ _ _ hw]

/-- The step update of one pair. -/
def bellUpd (p : P) (y : W → Bool) (b : Bool) : W → Bool :=
  Function.update (Function.update y (place ⟨p, false⟩) b) (place ⟨p, true⟩)
    (xor b (y (place ⟨p, true⟩)))

theorem bellUpd_other (p : P) (y : W → Bool) (b : Bool) {w : W}
    (hw : ∀ c, w ≠ place ⟨p, c⟩) : bellUpd place p y b w = y w := by
  rw [bellUpd, Function.update_of_ne (hw true), Function.update_of_ne (hw false)]

theorem bellUpd_place (p : P) (y : W → Bool) (b c : Bool) :
    bellUpd place p y b (place ⟨p, c⟩) = if c then xor b (y (place ⟨p, true⟩)) else b := by
  have hne : place ⟨p, false⟩ ≠ place ⟨p, true⟩ := fun h => by
    simpa using place.injective h
  cases c
  · rw [bellUpd, Function.update_of_ne hne, Function.update_self]; rfl
  · rw [bellUpd, Function.update_self]; rfl

theorem bellW_upd (L : List P) (p : P) (hp : p ∉ L) (y : W → Bool) (b : Bool) (z : P → Bool) :
    bellW place L (bellUpd place p y b) z = bellW place L y z := by
  unfold bellW
  refine Finset.prod_congr rfl fun p' _ => ?_
  split_ifs with h
  · have hne : p' ≠ p := fun e => hp (e ▸ h)
    rw [bellUpd_other]
    intro c e
    exact hne (congrArg Sigma.fst (place.injective e))
  · rfl

theorem bellW_update (L : List P) (p : P) (hp : p ∉ L) (y : W → Bool) (b : Bool)
    (z : P → Bool) : bellW place L y (Function.update z p b) = bellW place L y z := by
  unfold bellW
  refine Finset.prod_congr rfl fun p' _ => ?_
  split_ifs with h
  · have hne : p' ≠ p := fun e => hp (e ▸ h)
    rw [Function.update_of_ne hne]
  · rfl

theorem bellW_append (L : List P) (p : P) (hp : p ∉ L) (y : W → Bool) (z : P → Bool) :
    bellW place (L ++ [p]) y z =
      2 * (Slots.scale * Slots.phase (y (place ⟨p, false⟩) && z p)) * bellW place L y z := by
  unfold bellW
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase (s := Finset.univ) _ (Finset.mem_univ p)]
  have hrest : ∏ x ∈ Finset.univ.erase p, (if x ∈ L ++ [p] then
      Slots.scale * Slots.phase (y (place ⟨x, false⟩) && z x) else 1 / 2) =
      ∏ x ∈ Finset.univ.erase p, (if x ∈ L then
      Slots.scale * Slots.phase (y (place ⟨x, false⟩) && z x) else 1 / 2) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hxp : x ≠ p := Finset.ne_of_mem_erase hx
    simp [hxp]
  rw [hrest]
  simp only [List.mem_append, List.mem_singleton, or_true, ite_true, hp, ite_false]
  ring

theorem bellSet_upd (L : List P) (p : P) (hp : p ∉ L) (z : P → Bool) (y : W → Bool)
    (b : Bool) :
    bellSet place L z (bellUpd place p y b) = bellSet place (L ++ [p]) (Function.update z p b) y := by
  funext w
  by_cases hw : w ∈ Set.range place
  · obtain ⟨⟨p', c⟩, rfl⟩ := hw
    rw [bellSet_place, bellSet_place]
    by_cases hp' : p' = p
    · subst hp'
      simp only [hp, ite_false, List.mem_append, List.mem_singleton, or_true, ite_true,
        Function.update_self]
      rw [bellUpd_place]
    · have hother : ∀ c', place ⟨p', c'⟩ ≠ place ⟨p, c'⟩ ∧ ∀ c'', place ⟨p', c'⟩ ≠ place ⟨p, c''⟩ := by
        intro c'
        refine ⟨fun e => hp' (congrArg Sigma.fst (place.injective e)),
          fun c'' e => hp' (congrArg Sigma.fst (place.injective e))⟩
      simp only [List.mem_append, List.mem_singleton, hp', or_false, Function.update_of_ne hp']
      split_ifs <;>
        first
        | rfl
        | (rw [bellUpd_other place p y b (fun c'' => (hother true).2 c'')])
        | (rw [bellUpd_other place p y b (fun c'' => (hother c).2 c'')])
  · rw [bellSet_off _ _ _ _ hw, bellSet_off _ _ _ _ hw]
    exact bellUpd_other place p y b (fun c e => hw ⟨_, e.symm⟩)

theorem bellSet_nil (z : P → Bool) (y : W → Bool) : bellSet place [] z y = y := by
  unfold bellSet
  simp only [List.not_mem_nil, ite_false]
  exact glue_comp place y

/-- `bell_family` along a list of pairs. -/
theorem bell_foldl (L : List P) (nd : L.Nodup) (Φ : Ket W) (y : W → Bool) :
    L.foldl (fun φ p => run (Seed.Native.Spatial.placed (member (fun _ : P => Bool) place p)
        bellProg) φ) Φ y =
      ∑ z : P → Bool, bellW place L y z * Φ (bellSet place L z y) := by
  induction L using List.reverseRecOn generalizing y with
  | nil =>
    simp only [List.foldl_nil, bellSet_nil, bellW, List.not_mem_nil, ite_false,
      Finset.prod_const, Finset.card_univ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    norm_num
  | append_singleton L p ih =>
    have hp : p ∉ L := by
      intro h; have := List.nodup_append.mp nd; exact this.2.2 p h p (by simp) rfl
    have ndl : L.Nodup := (List.nodup_append.mp nd).1
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, bell_step]
    have he : ∀ c, (member (fun _ : P => Bool) place p) c = place ⟨p, c⟩ := fun _ => rfl
    simp only [he]
    have step : ∀ b : Bool, (L.foldl (fun φ p => run (Seed.Native.Spatial.placed
        (member (fun _ : P => Bool) place p) bellProg) φ) Φ)
        (Function.update (Function.update y (place ⟨p, false⟩) b) (place ⟨p, true⟩)
          (xor b (y (place ⟨p, true⟩)))) =
        ∑ z : P → Bool, bellW place L y z * Φ (bellSet place (L ++ [p]) (Function.update z p b) y) := by
      intro b
      rw [ih ndl]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := bellW_upd place L p hp y b z
      have h2 := bellSet_upd place L p hp z y b
      unfold bellUpd at this h2
      rw [this, h2]
    simp only [step, Finset.mul_sum]
    have step2 : ∀ b : Bool, ∑ z : P → Bool, Slots.scale * Slots.phase (y (place ⟨p, false⟩) && b) *
        (bellW place L y z * Φ (bellSet place (L ++ [p]) (Function.update z p b) y)) =
        ∑ z : P → Bool, (if z p = b then 2 else 0) * (Slots.scale *
          Slots.phase (y (place ⟨p, false⟩) && b) *
            (bellW place L y z * Φ (bellSet place (L ++ [p]) z y))) := by
      intro b
      rw [← sum_update_fun (fun z => Slots.scale * Slots.phase (y (place ⟨p, false⟩) && b) *
        (bellW place L y z * Φ (bellSet place (L ++ [p]) z y))) p b]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [bellW_update place L p hp]
    simp only [step2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_bool, bellW_append place L p hp]
    cases hz : z p <;> simp <;> ring



/-- The whole Bell family of `bellStage`-type programs, in closed form. -/
theorem bell_family (Φ : Ket W) (y : W → Bool) :
    run (FamilyPreparation.program (fun _ : P => Bool) place Finset.univ.toList
      (Finset.nodup_toList _) (fun _ => bellProg)) Φ y =
      ∑ z : P → Bool, (∏ p, Slots.scale * Slots.phase (y (place ⟨p, false⟩) && z p)) *
        Φ (bellSet place Finset.univ.toList z y) := by
  rw [family_seq, bell_foldl place _ (Finset.nodup_toList _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  unfold bellW
  refine Finset.prod_congr rfl fun p _ => ?_
  simp

end BellFamily

/-! ## A family of phase-permutation programs -/

section PermFamily

variable {W P A : Type} [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A]
  (place : (Σ _ : P, A) ↪ W) (prog : Program A) (c : (A → Bool) → ℂ) (π : (A → Bool) → A → Bool)
  (hprog : ∀ (Ψ : Ket A) (a : A → Bool), run prog Ψ a = c a * Ψ (π a))

/-- The configuration read by the members in `L`. -/
def permSet (L : List P) (y : W → Bool) : W → Bool :=
  glue place y (fun σ => if σ.1 ∈ L then π (fun a => y (place ⟨σ.1, a⟩)) σ.2 else y (place σ))

include hprog in
theorem perm_member (p : P) (Ψ : Ket W) (y : W → Bool) :
    run (Seed.Native.Spatial.placed (member (fun _ : P => A) place p) prog) Ψ y =
      c (fun a => y (place ⟨p, a⟩)) *
        Ψ (glue (member (fun _ : P => A) place p) y (π (fun a => y (place ⟨p, a⟩)))) := by
  rw [placed_apply, hprog]
  rfl

include hprog in
theorem perm_foldl (L : List P) (nd : L.Nodup) (Ψ : Ket W) (y : W → Bool) :
    L.foldl (fun φ p => run (Seed.Native.Spatial.placed (member (fun _ : P => A) place p) prog) φ)
      Ψ y = (∏ p ∈ L.toFinset, c (fun a => y (place ⟨p, a⟩))) * Ψ (permSet place π L y) := by
  induction L using List.reverseRecOn generalizing y with
  | nil =>
    simp only [List.foldl_nil, List.toFinset_nil, Finset.prod_empty, one_mul, permSet,
      List.not_mem_nil, ite_false]
    rw [show (fun σ : Σ _ : P, A => y (place σ)) = y ∘ place from rfl, glue_comp]
  | append_singleton L p ih =>
    have hp : p ∉ L := by
      intro h; have := List.nodup_append.mp nd; exact this.2.2 p h p (by simp) rfl
    have ndl : L.Nodup := (List.nodup_append.mp nd).1
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, perm_member place prog c π hprog,
      ih ndl]
    set y' := glue (member (fun _ : P => A) place p) y (π (fun a => y (place ⟨p, a⟩)))
    have hy' : ∀ p' a, p' ≠ p → y' (place ⟨p', a⟩) = y (place ⟨p', a⟩) := by
      intro p' a hne
      show glue _ _ _ _ = _
      rw [glue_off]
      rintro ⟨b, hb⟩
      exact hne (congrArg Sigma.fst (place.injective hb)).symm
    have hyp : ∀ a, y' (place ⟨p, a⟩) = π (fun a => y (place ⟨p, a⟩)) a := by
      intro a
      exact glue_apply (member (fun _ : P => A) place p) y _ a
    have hprod : ∏ p' ∈ L.toFinset, c (fun a => y' (place ⟨p', a⟩)) =
        ∏ p' ∈ L.toFinset, c (fun a => y (place ⟨p', a⟩)) := by
      refine Finset.prod_congr rfl fun p' hp' => ?_
      have hne : p' ≠ p := fun e => hp (e ▸ List.mem_toFinset.mp hp')
      simp only [hy' p' _ hne]
    have hset : permSet place π L y' = permSet place π (L ++ [p]) y := by
      funext w
      by_cases hw : w ∈ Set.range place
      · obtain ⟨⟨p', a⟩, rfl⟩ := hw
        simp only [permSet, glue_apply, List.mem_append, List.mem_singleton]
        by_cases hpp : p' = p
        · subst hpp
          simp only [hp, ite_false, or_true, ite_true]
          exact hyp a
        · simp only [hpp, or_false]
          split_ifs
          · congr 1
            funext a'
            exact hy' p' a' hpp
          · exact hy' p' a hpp
      · simp only [permSet]
        rw [glue_off _ _ _ hw, glue_off _ _ _ hw]
        show glue _ _ _ _ = _
        rw [glue_off]
        rintro ⟨b, hb⟩
        exact hw ⟨_, hb⟩
    rw [hprod, hset, List.toFinset_append, Finset.prod_union (by simpa using hp)]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.prod_singleton]
    ring

include hprog in
theorem perm_family (Ψ : Ket W) (y : W → Bool) :
    run (FamilyPreparation.program (fun _ : P => A) place Finset.univ.toList
      (Finset.nodup_toList _) (fun _ => prog)) Ψ y =
      (∏ p, c (fun a => y (place ⟨p, a⟩))) * Ψ (permSet place π Finset.univ.toList y) := by
  rw [family_seq, perm_foldl place prog c π hprog _ (Finset.nodup_toList _)]
  simp

end PermFamily

/-! ## Hadamards on the image of an embedding -/

section Boundary

variable {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]

/-- Hadamards on the wires `τ a` (`s` their indicator): the sum over the
pre-Hadamard values `a` of those wires. -/
theorem hKernel_sum (τ : A ↪ W) (s : W → Bool) (hs : ∀ w, s w = true ↔ w ∈ Set.range τ)
    (x : W → Bool) (G : (W → Bool) → ℂ) :
    ∑ y, hKernel s x y * G y =
      ∑ a : A → Bool, (∏ i, Slots.scale * Slots.phase (x (τ i) && a i)) * G (glue τ x a) := by
  classical
  have hk : ∀ a : A → Bool, hKernel s x (glue τ x a) = ∏ i, Slots.scale * Slots.phase (x (τ i) && a i) := by
    intro a
    unfold hKernel
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map τ))]
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : s (τ i) = true := (hs _).mpr ⟨i, rfl⟩
      simp only [hFactor, this, ite_true, glue_apply]
    · intro w _ hw
      have hw' : w ∉ Set.range τ := by
        rintro ⟨i, rfl⟩; exact hw (Finset.mem_map_of_mem _ (Finset.mem_univ i))
      have : s w = false := by
        cases h : s w
        · rfl
        · exact absurd ((hs w).mp h) hw'
      simp [hFactor, this, glue_off _ _ _ hw']
  have hz : ∀ y : W → Bool, (∀ a : A → Bool, y ≠ glue τ x a) → hKernel s x y = 0 := by
    intro y hy
    have : ∃ w, s w = false ∧ y w ≠ x w := by
      by_contra! H
      apply hy (y ∘ τ)
      funext w
      by_cases hw : w ∈ Set.range τ
      · obtain ⟨i, rfl⟩ := hw; rw [glue_apply]; rfl
      · rw [glue_off _ _ _ hw]
        apply H
        cases h : s w
        · rfl
        · exact absurd ((hs w).mp h) hw
    obtain ⟨w, hw, hne⟩ := this
    unfold hKernel
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hFactor, hw, hne])
  have inj : Function.Injective (glue τ x) := by
    intro a a' h
    funext i
    have := congrFun h (τ i)
    rwa [glue_apply, glue_apply] at this
  symm
  calc ∑ a : A → Bool, (∏ i, Slots.scale * Slots.phase (x (τ i) && a i)) * G (glue τ x a)
      = ∑ a : A → Bool, hKernel s x (glue τ x a) * G (glue τ x a) := by simp only [hk]
    _ = ∑ y ∈ Finset.univ.image (glue τ x), hKernel s x y * G y :=
        (Finset.sum_image (f := fun y => hKernel s x y * G y) (s := Finset.univ)
          (fun a _ a' _ h => inj h)).symm
    _ = ∑ y, hKernel s x y * G y := Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => by
        rw [hz y (fun a h => hy (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h.symm⟩)), zero_mul])

end Boundary

/-! ## Contracting Bell bras with a Choi state -/

section Choi

open Seed.Native

variable {n : ℕ}

/-- `lem:gate-teleport` in amplitude form: contracting the Bell bras with the
Choi state of `p` applies `p` to the shifted input. -/
theorem choi_contract (p : Program (Fin n)) (ψ : Ket (Fin n)) (μ ν o : Fin n → Bool) :
    ∑ x : Word n, ψ x * character x ν * run p (NativeBank.basis (fun i => xor (x i) (μ i))) o =
      run p (bellInput μ ν ψ) o := by
  have h1 := teleport_register_exact p ψ (Sum.elim (Sum.elim ν μ) o)
  have h2 := teleport_action p ψ (Sum.elim (Sum.elim ν μ) o)
  simp only [Sum.elim_inl, Sum.elim_comp_inr] at h1 h2
  rw [h1] at h2
  have hs : Slots.scale ^ (2 * n) ≠ 0 := pow_ne_zero _ (by
    simp [Slots.scale])
  exact mul_left_cancel₀ hs h2

end Choi

end DepthReduction.Manuscript.Relay

end
