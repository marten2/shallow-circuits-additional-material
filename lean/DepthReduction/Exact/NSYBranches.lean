module

public import DepthReduction.Exact.NSYReplacement

/-! # Budgeted physical schedules for phase-corrected NSY sources -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.NSYBranches

open Circuit GuardedNative ObliviousAA NSYReplacement NSYTransport
open scoped InnerProductSpace

noncomputable section

def branchBudget (m : ℕ) : ℝ := 1/(96*((2 : ℝ)^m)^2)

theorem branchBudget_params (m : ℕ) :
    0 < branchBudget m ∧ branchBudget m < 1 ∧
      (branchBudget m)⁻¹ ≤ (((2^m : ℕ) : ℝ)+2)^7 := by
  let n : ℝ := (2 : ℝ)^m
  have hn : (1 : ℝ) ≤ n := one_le_pow₀ (by norm_num)
  have hc : (96 : ℝ) ≤ (n+2)^5 := by
    calc
      _ ≤ (3 : ℝ)^5 := by norm_num
      _ ≤ (n+2)^5 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  refine ⟨by unfold branchBudget; positivity, ?_, ?_⟩
  · change 1/(96*n^2) < 1
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  · change (1/(96*n^2))⁻¹ ≤ (((2^m : ℕ) : ℝ)+2)^7
    have cast : ((2^m : ℕ) : ℝ) = n := by norm_num [n]
    rw [cast,one_div,inv_inv, show (7 : ℕ) = 2+5 by rfl,pow_add]
    calc
      _ ≤ (n+2)^2*96 := by
        rw [mul_comm 96]
        gcongr
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

private theorem constant_le_power (x k : ℕ) (hx : 2 ≤ x) : k ≤ x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have one : 1 ≤ x^k := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul_left (x^k) hx
    omega

/-- Count actual occurrences after normalization, including the inverse
replica, from clock disjointness and the returned width bound. -/
theorem source_occurrences {V : Type} [Fintype V] [DecidableEq V]
    (p : CProgram V) (ok : NativePhase p) :
    (p.map fun l => l.gates.length).sum ≤ cdepth p * Fintype.card V := by
  have bound : (p.map fun l => l.gates.length).sum ≤
      (p.map fun _ => Fintype.card V).sum :=
    List.sum_le_sum (fun l hl => NSYClock.site_count l (ok l hl))
  have eq : (p.map fun _ => Fintype.card V).sum = p.length * Fintype.card V := by
    clear bound ok
    induction p with
    | nil => simp
    | cons l q ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  exact bound.trans_eq eq

/-- An explicit polynomial width envelope for the absolute NSY source. -/
theorem absolute_width_envelope (A B C E x : ℕ) (hx : 1 ≤ x) :
    let n := A*x^B
    2*(n+n*(C*(n+4)^E)) ≤ (2*A*(1+C*(A+4)^E))*x^(B*(E+1)) := by
  dsimp only
  have one : 1 ≤ x^B := Nat.one_le_pow _ _ (by omega)
  have h : A*x^B+4 ≤ (A+4)*x^B := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (by omega) _
  calc
    _ ≤ 2*(A*x^B + A*x^B*(C*(((A+4)*x^B)^E))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h E))) _)
    _ = 2*A*x^B + (2*A*C*(A+4)^E)*(x^B*(x^B)^E) := by
      rw [Nat.mul_pow]
      ring
    _ ≤ 2*A*((x^B)*(x^B)^E) + (2*A*C*(A+4)^E)*(x^B*(x^B)^E) := by
      have t := Nat.mul_le_mul_left (x^B) (Nat.one_le_pow E (x^B) one)
      rw [Nat.mul_one] at t
      exact Nat.add_le_add_right (Nat.mul_le_mul_left (2*A) t) _
    _ = _ := by
      rw [Nat.pow_mul,Nat.pow_succ]
      ring

/-- Convert the count envelope into the exponent-only form needed by
bounded synthesis. The constants are independent of the target unitary. -/
theorem occurrence_budget_exponent (x D Q K n : ℕ) (hx : 2 ≤ x)
    (bound : n ≤ D*Q*x^K) :
    n+1 ≤ x^(K+(D*Q+1)) := by
  have one : 1 ≤ x^K := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_add]
  calc
    _ ≤ D*Q*x^K+1 := Nat.add_le_add_right bound _
    _ ≤ x^K*(D*Q+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (x^K)]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (constant_le_power x _ hx)

/-- The inner exact NSY control, on its one-wire Unit register. -/
def innerControlled {m : ℕ} (U : LocalUnitary m) :
    Ket (Fin m ⊕ Unit) →ₗ[ℂ] Ket (Fin m ⊕ Unit) where
  toFun := controlled U
  map_add' ψ χ := by
    funext x
    by_cases h : x (.inr ()) = true
    · simp only [controlled,h,ite_true,Pi.add_apply]
      exact congrFun (congrArg (fun y : RegisterKet (Fin m) => y.ofLp)
        (U.map_add (WithLp.toLp 2 (fun y => ψ (Sum.elim y fun _ => true)))
          (WithLp.toLp 2 (fun y => χ (Sum.elim y fun _ => true))))) _
    · simp [controlled,h]
  map_smul' z ψ := by
    funext x
    by_cases h : x (.inr ()) = true
    · simp only [controlled,h,ite_true,Pi.smul_apply,RingHom.id_apply]
      exact congrFun (congrArg (fun y : RegisterKet (Fin m) => y.ofLp)
        (U.map_smul z (WithLp.toLp 2 (fun y => ψ (Sum.elim y fun _ => true))))) _
    · simp [controlled,h]

/-- Embed the normalized source workspace before selecting the source.
The active branch is the exact NSY target and the inactive ideal slice
is phase one. -/
theorem ideal_selected_source {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : CProgram ((Fin m ⊕ Unit) ⊕ R)) (U : LocalUnitary m)
    (act : ∀ ψ, crun p (cleanInput ψ) = cleanInput (controlled U ψ)) :
    let L := Fin m ⊕ Unit
    let V := L ⊕ R
    let J := (Manuscript.wireIsometry (NSYIdealClock.selectorLast L R)).toContinuousLinearMap.comp
      (cleanEmbedding (L ⊕ Bit) R).toContinuousLinearMap
    selectorOp (ContinuousLinearMap.id ℂ (RegisterKet V)) (registerOp (crunLinear p)) ∘SL J =
      J ∘SL selectorOp (ContinuousLinearMap.id ℂ (RegisterKet L)) (registerOp (innerControlled U)) := by
  dsimp only
  rw [NSYIdealClock.selector_clean_initialization,selectorOp_comp,selectorOp_comp,
    ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id]
  congr 1
  ext ψ x
  have inp : (cleanEmbedding (Fin m ⊕ Unit) R ψ).ofLp = cleanInput ψ.ofLp := by
    funext y
    exact cleanEmbedding_apply _ y
  change crunLinear p (cleanEmbedding (Fin m ⊕ Unit) R ψ).ofLp x =
    cleanEmbedding (Fin m ⊕ Unit) R (registerOp (innerControlled U) ψ) x
  rw [inp,crunLinear_apply,act,cleanEmbedding_apply]
  rfl

set_option maxHeartbeats 800000 in
/-- Compile a phase-corrected NSY source at the branch audit budget,
including the exact source's private work in the clean interface. The
same construction is available separately in each target embedding. -/
theorem budgeted_nsy_branch_uniform (vas : Manuscript.VasconcelosBounded) (nsy : NSYControlled) :
    ∃ B Q K C : ℕ, ∀ (m : ℕ) (U : LocalUnitary m),
      let n := 2^m
      let k := 2*(7+B+1)+2
      let siteWidth := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*
        (vas.depthConstant+1)*k^2)^8 *
          (n+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*k)
      let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
      let D' := max (5*Manuscript.depthBound+22)
        (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
      ∃ (R M : Paper.Composition.Register)
        (r : Program (((Fin m ⊕ Unit) ⊕ Bit) ⊕ (R.Wire ⊕ M.Wire))),
        depth r ≤ D*(D'+2) ∧
        Fintype.card R.Wire ≤ Q*(n+2)^K ∧
        Fintype.card M.Wire ≤ D*(Q*(n+2)^K)*(Q*(n+2)^K*C+2+(1+siteWidth)) ∧
        let embed := (cleanEmbedding ((Fin m ⊕ Unit) ⊕ Bit) (R.Wire ⊕ M.Wire)).toContinuousLinearMap
        let target := selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (innerControlled U))
        ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp embed - embed.comp target‖ ≤ branchBudget m ∧
        (∀ ψ, SelectorInactive ψ → Manuscript.nativeIsometry r (embed ψ) = embed ψ) := by
  obtain ⟨C₀,E₀,normalize⟩ := NSYClock.normalize_nsy_absolute nsy
  let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
  let Q := 2*nsy.widthConstant*(1+C₀*(nsy.widthConstant+4)^E₀)
  let K := nsy.widthExponent*(E₀+1)
  let B := K+(D*Q+1)
  obtain ⟨C,uniform⟩ := compile_normalized_schedule_with_inactive_uniform vas
  refine ⟨B,Q,K,C,fun m U => ?_⟩
  dsimp only
  obtain ⟨R,p,ok,d,act,w⟩ := normalize m U
  let n : ℕ := 2^m
  let sites := (p.map fun l => l.gates.length).sum
  let L := Fin m ⊕ Unit
  let V := L ⊕ R.Wire
  have card : Fintype.card V ≤ Q*(n+2)^K :=
    w.trans (absolute_width_envelope nsy.widthConstant nsy.widthExponent C₀ E₀ _ ((by decide : 1 ≤ 2).trans (Nat.le_add_left 2 n)))
  have occurrence : sites ≤ D*Q*(n+2)^K :=
    (source_occurrences p ok).trans ((Nat.mul_le_mul d card).trans_eq (Nat.mul_assoc _ _ _).symm)
  have countNat := occurrence_budget_exponent (n+2) D Q K sites (Nat.le_add_left 2 n) occurrence
  have count : (sites : ℝ)+1 ≤ ((n : ℝ)+2)^B := by
    exact_mod_cast countNat
  obtain ⟨pos,small,inv⟩ := branchBudget_params m
  let compile := @uniform n sites 7 B (branchBudget m) pos small inv count
  obtain ⟨M,q,qd,qw,err,fix⟩ := compile p ok
  let τ := Manuscript.synthesisTolerance sites (branchBudget m)
  have sitesBound : (sites : ℝ)*(2*τ) ≤ branchBudget m := by
    have e := (Manuscript.synthesisTolerance_bounds sites pos small).2.2
    change (sites : ℝ)*τ ≤ branchBudget m/2 at e
    linarith
  let target := selectorOp (ContinuousLinearMap.id ℂ (RegisterKet L)) (registerOp (innerControlled U))
  let e := NSYIdealClock.selectorLast L R.Wire
  let J := (Manuscript.wireIsometry e).toContinuousLinearMap.comp (cleanEmbedding (L ⊕ Bit) R.Wire).toContinuousLinearMap
  let K' := (cleanEmbedding (V ⊕ Bit) M.Wire).toContinuousLinearMap
  have ideal := ideal_selected_source p U act
  change (selectorOp (ContinuousLinearMap.id ℂ (RegisterKet V)) (registerOp (crunLinear p))).comp J =
    J.comp target at ideal
  have h : ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp (K'.comp J) -
      (K'.comp J).comp target‖ ≤ branchBudget m := by
    apply ContinuousLinearMap.opNorm_le_bound _ pos.le
    intro ψ
    have close := err (J ψ)
    have target_eq := congrArg (fun (T : RegisterKet (L ⊕ Bit) →L[ℂ] RegisterKet (V ⊕ Bit)) => T ψ) ideal
    change (selectorOp (ContinuousLinearMap.id ℂ (RegisterKet V)) (registerOp (crunLinear p))) (J ψ) =
      J (target ψ) at target_eq
    rw [target_eq] at close
    have normJ : ‖J ψ‖ = ‖ψ‖ :=
      ((Manuscript.wireIsometry e).norm_map _).trans ((cleanEmbedding (L ⊕ Bit) R.Wire).norm_map _)
    rw [normJ] at close
    have native : WorkspacePhasePair.asUnitary q (cleanEmbedding (V ⊕ Bit) M.Wire (J ψ)) =
        Manuscript.nativeIsometry q (cleanEmbedding (V ⊕ Bit) M.Wire (J ψ)) := by
      ext x
      rw [WorkspacePhasePair.asUnitary_apply, Manuscript.nativeIsometry_apply]
    rw [native] at close
    exact close.trans (mul_le_mul_of_nonneg_right sitesBound (norm_nonneg _))
  have inactive (ψ : RegisterKet (L ⊕ Bit)) (hh : SelectorInactive ψ) :
      SelectorInactive (J ψ) := by
    intro x hx
    have inact : J ψ = selectorOp (cleanEmbedding L R.Wire).toContinuousLinearMap
        (cleanEmbedding L R.Wire).toContinuousLinearMap ψ :=
      congrArg (fun (t : RegisterKet (L ⊕ Bit) →L[ℂ] RegisterKet (V ⊕ Bit)) => t ψ)
        NSYIdealClock.selector_clean_initialization
    rw [inact]
    have zero : (WithLp.toLp 2 (Spectator.slice ψ.ofLp (x ∘ Sum.inr)) : RegisterKet L) = 0 := by
      ext y
      exact hh (Sum.elim y (x ∘ Sum.inr)) hx
    change ((if x (.inr 0) then (cleanEmbedding L R.Wire).toContinuousLinearMap
      else (cleanEmbedding L R.Wire).toContinuousLinearMap)
      (WithLp.toLp 2 (Spectator.slice ψ.ofLp (x ∘ Sum.inr)))) (x ∘ Sum.inl) = 0
    simp only [zero,map_zero]
    rfl
  have fixed (ψ : RegisterKet (L ⊕ Bit)) (hs : SelectorInactive ψ) :=
    fix (J ψ) (inactive ψ hs)
  obtain ⟨r,dr,hr,hfix⟩ := flatten_clock_workspace_with_fixed e q target (branchBudget m)
    SelectorInactive fixed h
  refine ⟨R,M,r,?_,?_,?_,hr,hfix⟩
  · rw [dr]
    exact qd.trans (Nat.mul_le_mul_right _ d)
  · exact (Fintype.card_le_of_injective Sum.inr Sum.inr_injective).trans card
  · exact qw.trans (Nat.mul_le_mul (Nat.mul_le_mul d card) (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right C card) 2) _))

theorem budgeted_nsy_branch_with_inactive (vas : Manuscript.VasconcelosBounded) (nsy : NSYControlled) :
    ∃ B Q K : ℕ, ∀ (m : ℕ) (U : LocalUnitary m),
      let n := 2^m
      let k := 2*(7+B+1)+2
      let siteWidth := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*
        (vas.depthConstant+1)*k^2)^8 *
          (n+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*k)
      let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
      let D' := max (5*Manuscript.depthBound+22)
        (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
      ∃ (C : ℕ) (R M : Paper.Composition.Register)
        (r : Program (((Fin m ⊕ Unit) ⊕ Bit) ⊕ (R.Wire ⊕ M.Wire))),
        depth r ≤ D*(D'+2) ∧
        Fintype.card R.Wire ≤ Q*(n+2)^K ∧
        Fintype.card M.Wire ≤ D*(Q*(n+2)^K)*(Q*(n+2)^K*C+2+(1+siteWidth)) ∧
        let embed := (cleanEmbedding ((Fin m ⊕ Unit) ⊕ Bit) (R.Wire ⊕ M.Wire)).toContinuousLinearMap
        let target := selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (innerControlled U))
        ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp embed - embed.comp target‖ ≤ branchBudget m ∧
        (∀ ψ, SelectorInactive ψ → Manuscript.nativeIsometry r (embed ψ) = embed ψ) := by
  obtain ⟨B,Q,K,C,h⟩ := budgeted_nsy_branch_uniform vas nsy
  refine ⟨B,Q,K,fun m U => ?_⟩
  obtain ⟨R,M,r,d,w,z,e,i⟩ := h m U
  exact ⟨C,R,M,r,d,w,z,e,i⟩



set_option maxHeartbeats 800000 in
/-- Compile a phase-corrected NSY source at the branch audit budget,
including the exact source's private work in the clean interface. The
same construction is available separately in each target embedding. -/
theorem budgeted_nsy_branch (vas : Manuscript.VasconcelosBounded) (nsy : NSYControlled) :
    ∃ B Q K : ℕ, ∀ (m : ℕ) (U : LocalUnitary m),
      let n := 2^m
      let k := 2*(7+B+1)+2
      let siteWidth := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*
        (vas.depthConstant+1)*k^2)^8 *
          (n+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*k)
      let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
      let D' := max (5*Manuscript.depthBound+22)
        (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
      ∃ (C : ℕ) (R M : Paper.Composition.Register)
        (r : Program (((Fin m ⊕ Unit) ⊕ Bit) ⊕ (R.Wire ⊕ M.Wire))),
        depth r ≤ D*(D'+2) ∧
        Fintype.card R.Wire ≤ Q*(n+2)^K ∧
        Fintype.card M.Wire ≤ D*(Q*(n+2)^K)*(Q*(n+2)^K*C+2+(1+siteWidth)) ∧
        let embed := (cleanEmbedding ((Fin m ⊕ Unit) ⊕ Bit) (R.Wire ⊕ M.Wire)).toContinuousLinearMap
        let target := selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (innerControlled U))
        ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp embed - embed.comp target‖ ≤ branchBudget m := by
  obtain ⟨B,Q,K,compile⟩ := budgeted_nsy_branch_with_inactive vas nsy
  refine ⟨B,Q,K,fun m U => ?_⟩
  obtain ⟨C,R,M,r,d,w,z,h,_⟩ := compile m U
  exact ⟨C,R,M,r,d,w,z,h⟩


/-- Embed the active selector word without a global phase. -/
def activeKet {L : Type} : Ket L →ₗ[ℂ] Ket (L ⊕ Bit) where
  toFun ψ x := if x (.inr 0) then ψ (x ∘ Sum.inl) else 0
  map_add' ψ χ := by funext x; cases h : x (.inr 0) <;> simp [h]
  map_smul' z ψ := by funext x; cases h : x (.inr 0) <;> simp [h]

def cleanKetLinear {L R : Type} [Fintype R] : Ket L →ₗ[ℂ] Ket (L ⊕ R) where
  toFun := cleanInput
  map_add' ψ χ := by
    funext w
    by_cases h : ∀ a : R, w (.inr a) = false <;> simp [cleanInput,h]
  map_smul' z ψ := by
    funext w
    by_cases h : ∀ a : R, w (.inr a) = false <;> simp [cleanInput,h]

/-- The active zero block of a selected circuit, on its data alone. -/
def activeBlock {L R : Type} [DecidableEq L] [DecidableEq R] [Fintype R]
    (p : Program ((L ⊕ Bit) ⊕ R)) : Ket L →ₗ[ℂ] Ket L := by
  let take : Ket ((L ⊕ Bit) ⊕ R) →ₗ[ℂ] Ket L :=
    { toFun := fun ψ x => ψ (Sum.elim (Sum.elim x (fun _ => true)) (fun _ => false))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact take.comp ((linearRun p).comp (LinearMap.comp (cleanKetLinear (L := L ⊕ Bit) (R := R)) activeKet))

/-- Exact inactivity of a physical unitary on the initialized
subspace rules out cross-slice amplitudes in its zero block. -/
theorem zero_block_of_inactive {L R : Type} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R]
    (p : Program ((L ⊕ Bit) ⊕ R))
    (fix : ∀ ψ, SelectorInactive ψ → Manuscript.nativeIsometry p
      (cleanEmbedding (L ⊕ Bit) R ψ) = cleanEmbedding (L ⊕ Bit) R ψ) :
    ∀ ψ, FreshBlocks.block (run p) ψ =
      ControlledPauliBlock.controlledMap (activeBlock p) ψ := by
  intro ψ
  let ψ₀ : Ket (L ⊕ Bit) := fun x => if x (.inr 0) then 0 else ψ x
  let ψ₁ := activeKet (Spectator.slice ψ (fun _ => true))
  have split : ψ = ψ₀ + ψ₁ := by
    funext x
    have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext j
      cases j <;> rfl
    by_cases h : x (.inr 0) = true
    · have b : x ∘ Sum.inr = (fun _ : Bit => true) := by
        funext j
        have eq : j = 0 := Subsingleton.elim _ _
        subst j
        exact h
      change ψ x = ψ₀ x + (if x (.inr 0) then ψ (Sum.elim (x ∘ Sum.inl) (fun _ => true)) else 0)
      rw [← b,cfg]
      simp [ψ₀,h]
    · change ψ x = ψ₀ x + (if x (.inr 0) then _ else 0)
      simp [ψ₀,h]
  have packed (χ : Ket (L ⊕ Bit)) :
      (cleanEmbedding (L ⊕ Bit) R (WithLp.toLp 2 χ)).ofLp = cleanInput χ := by
    funext x
    exact cleanEmbedding_apply _ x
  have fix₀ : run p (cleanInput ψ₀) = cleanInput ψ₀ := by
    have h := fix (WithLp.toLp 2 ψ₀) (fun x hx => by simp [ψ₀,hx])
    funext x
    have hx := congrArg (fun y : RegisterKet ((L ⊕ Bit) ⊕ R) => y x) h
    rw [Manuscript.nativeIsometry_apply,packed] at hx
    exact hx
  have cross (x : L ⊕ Bit → Bool) (hx : x (.inr 0) = false) :
      run p (cleanInput ψ₁) (Sum.elim x (fun _ => false)) = 0 := by
    let j := Sum.elim x (fun _ : R => false)
    let b := EuclideanSpace.single j (1 : ℂ)
    have sel : SelectorInactive (WithLp.toLp 2 (NativeBank.basis x)) := by
      intro y hy
      have ne : y ≠ x := fun e => by rw [e,hx] at hy; contradiction
      exact ite_eq_right ne
    have col : cleanEmbedding (L ⊕ Bit) R (WithLp.toLp 2 (NativeBank.basis x)) = b := by
      ext y
      rw [cleanEmbedding_apply]
      have word : y = j ↔ y ∘ Sum.inl = x ∧ ∀ a : R, y (.inr a) = false := by
        constructor
        · rintro rfl
          exact ⟨rfl,fun _ => rfl⟩
        · rintro ⟨u,v⟩
          funext i
          cases i with
          | inl i => exact congrFun u i
          | inr i => exact v i
      classical
      have single : b y = (if y = j then 1 else 0) := by
        simp [b,EuclideanSpace.single]
      rw [single]
      simp only [cleanInput,NativeBank.basis,word]
      by_cases h : ∀ a : R, y (.inr a) = false <;> by_cases k : y ∘ Sum.inl = x <;> simp [h,k]
    have fb := fix _ sel
    rw [col] at fb
    let v := cleanEmbedding (L ⊕ Bit) R (WithLp.toLp 2 ψ₁)
    have orth := (Manuscript.nativeIsometry p).inner_map_map b v
    rw [fb] at orth
    simp only [b,EuclideanSpace.inner_single_left,map_one,one_mul] at orth
    rw [Manuscript.nativeIsometry_apply] at orth
    change run p v.ofLp j = v j at orth
    rw [show v.ofLp = _ from packed ψ₁] at orth
    change _ = (if ∀ a : R, false = false then
      (if x (.inr 0) then _ else 0) else 0) at orth
    simpa [hx] using orth
  have input : cleanInput (A := R) ψ = cleanInput ψ₀ + cleanInput ψ₁ := by
    rw [split]
    funext y
    by_cases h : ∀ j : R, y (.inr j) = false <;> simp [cleanInput,h]
  funext x
  change run p (cleanInput ψ) (Sum.elim x (fun _ : R => false)) = _
  rw [input,← linearRun_apply,map_add,linearRun_apply,linearRun_apply,fix₀]
  by_cases hx : x (.inr 0) = true
  · have c : x ∘ Sum.inr = (fun _ : Bit => true) := by
      funext j
      have h : j = 0 := Subsingleton.elim _ _
      subst j
      exact hx
    have shape : Sum.elim (x ∘ Sum.inl) (fun _ : Bit => true) = x := by
      rw [← c]
      funext j
      cases j <;> rfl
    change cleanInput ψ₀ (Sum.elim x (fun _ : R => false)) +
      run p (cleanInput ψ₁) (Sum.elim x (fun _ : R => false)) =
        (if x (.inr 0) then activeBlock p (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) else ψ x)
    have z : cleanInput ψ₀ (Sum.elim x (fun _ : R => false)) = 0 := by
      simp [cleanInput,ψ₀,hx]
    rw [z,zero_add,ite_eq_left hx,c]
    change run p (cleanInput ψ₁) (Sum.elim x (fun _ : R => false)) =
      linearRun p (cleanInput ψ₁) (Sum.elim (Sum.elim (x ∘ Sum.inl) (fun _ : Bit => true)) (fun _ : R => false))
    rw [shape,linearRun_apply]
  · have hfalse := Bool.eq_false_iff.mpr hx
    change cleanInput ψ₀ (Sum.elim x (fun _ : R => false)) +
      run p (cleanInput ψ₁) (Sum.elim x (fun _ : R => false)) =
        (if x (.inr 0) then _ else ψ x)
    rw [cross x hfalse]
    simp [cleanInput,ψ₀,hx]


/-- Two physical complementary arms on the common HTH data,
transcript and majority layout yield the required exact dispatcher.
Work from the two arms is kept disjoint before projection. -/
theorem native_hth_flag_dispatch {L W A B : Type} [Fintype L] [Fintype W]
    [Fintype A] [Fintype B] [DecidableEq L] [DecidableEq W] [DecidableEq A] [DecidableEq B]
    (p : Program ((((L ⊕ Bit) ⊕ W) ⊕ Unit) ⊕ A))
    (q : Program ((((L ⊕ Bit) ⊕ W) ⊕ Unit) ⊕ B))
    (P Q : Ket L →ₗ[ℂ] Ket L)
    (hp : ∀ ψ, FreshBlocks.block (run p) ψ =
      HTHProjection.flagDispatch (fun b => if b then HTHProjection.approximationDispatch P
        else LinearMap.id) ψ)
    (hq : ∀ ψ, FreshBlocks.block (run q) ψ =
      HTHProjection.flagDispatch (fun b => if b then LinearMap.id
        else HTHProjection.approximationDispatch Q) ψ) :
    ∃ r : Program ((((L ⊕ Bit) ⊕ W) ⊕ Unit) ⊕ (A ⊕ B)), depth r = depth p + depth q ∧
      ∀ ψ, FreshBlocks.block (run r) ψ =
        HTHProjection.flagDispatch (fun b => HTHProjection.approximationDispatch (if b then P else Q)) ψ := by
  obtain ⟨r,d,h⟩ := OrdinarySelect.native_projected_pair p q
  refine ⟨r,d,?_⟩
  intro ψ
  rw [h,hp,hq]
  funext x
  let w := x ∘ Sum.inl ∘ Sum.inr
  let f := x ∘ Sum.inr
  let v := x ∘ Sum.inl ∘ Sum.inl
  let A₀ := fun b : Bool => if b then HTHProjection.approximationDispatch P else LinearMap.id
  let A₁ := fun b : Bool => if b then LinearMap.id else HTHProjection.approximationDispatch Q
  let φ : Ket (L ⊕ Bit) := fun y => ψ (Sum.elim (Sum.elim y w) f)
  have sl : (fun y => HTHProjection.flagDispatch A₀ ψ (Sum.elim (Sum.elim y w) f)) =
      A₀ (f ()) φ := by
    funext y
    rfl
  change A₁ (f ()) (fun y => HTHProjection.flagDispatch A₀ ψ (Sum.elim (Sum.elim y w) f)) v =
    HTHProjection.approximationDispatch (if f () then P else Q) φ v
  rw [sl]
  cases f () <;> rfl


end
end DepthReduction.Exact.SmallRegister.NSYBranches
