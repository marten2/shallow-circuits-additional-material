module

public import DepthReduction.Exact.CleanMixedClock

/-! # Bounded-depth phase pairs on the full synthesis workspace -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.WorkspacePhasePair

open Circuit GuardedNative CleanMixedClock ObliviousAA
open scoped InnerProductSpace

noncomputable section
set_option synthInstance.maxSize 1024

/-- Flip only the reference wire and retain the synthesis workspace. -/
def flipWord {W : Type} (x : Bit ⊕ W → Bool) : Bit ⊕ W → Bool :=
  Sum.elim (fun i => !(x (.inl i))) (x ∘ Sum.inr)

def flipMap {W : Type} : Ket (Bit ⊕ W) →ₗ[ℂ] Ket (Bit ⊕ W) where
  toFun ψ := ψ ∘ flipWord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def flipGate {W : Type} [DecidableEq W] : Program ((Bit ⊕ W) ⊕ Bit) :=
  [⟨[.cnot (.inr 0) (.inl (.inl 0)) (by simp)],by simp⟩]

private theorem flipGate_action {W : Type} [DecidableEq W] (ψ : Ket ((Bit ⊕ W) ⊕ Bit)) :
    run flipGate ψ = ControlledPauliBlock.controlledMap flipMap ψ := by
  funext x
  change ψ (flipTargets (.inr 0) {(.inl (.inl 0))} x) = _
  by_cases h : x (.inr 0)
  · change _ = if x (.inr 0) then ψ (Sum.elim (flipWord (x ∘ Sum.inl)) (x ∘ Sum.inr)) else ψ x
    rw [ite_eq_left h]
    apply congrArg ψ
    funext j
    rcases j with (i|w)|i
    · have h₀ : i = 0 := Subsingleton.elim _ _
      subst i
      simp [flipTargets,flipWord,h]
    · simp [flipTargets,flipWord]
    · simp [flipTargets]
  · change _ = if x (.inr 0) then ψ (Sum.elim (flipWord (x ∘ Sum.inl)) (x ∘ Sum.inr)) else ψ x
    rw [ite_eq_right h]
    apply congrArg ψ
    funext j
    simp [flipTargets,h]

def pairMap {W : Type} [DecidableEq W] (v : Program (Bit ⊕ W)) :
    Ket (Bit ⊕ W) →ₗ[ℂ] Ket (Bit ⊕ W) :=
  (linearRun (Inverse.program v)).comp (flipMap.comp ((linearRun v).comp flipMap))

/-- The basis change is applied to the full reference and synthesis
workspace. Both controlled flips touch the reference wire alone. -/
theorem native_pair {W : Type} [DecidableEq W] (v : Program (Bit ⊕ W)) :
    ∃ r : Program ((Bit ⊕ W) ⊕ Bit), depth r ≤ 5*depth v+2 ∧
      ∀ ψ, run r ψ = ControlledPauliBlock.controlledMap (pairMap v) ψ := by
  obtain ⟨q,d,h⟩ := ControlledPauliBlock.native_controlled_conjugation v flipGate flipMap flipGate_action
  refine ⟨flipGate++q,?_,?_⟩
  · have one : depth (flipGate (W := W)) = 1 := rfl
    rw [show depth (flipGate++q) = depth flipGate + depth q from List.length_append]
    omega
  · intro ψ
    rw [run_append,flipGate_action,h,controlled_map_comp]
    rfl

/-- The retained data, retained selector, full reference workspace,
and one conjunction flag. -/
abbrev Wires (R : Type) := (Bit ⊕ Bit) ⊕ (R ⊕ Bit)

def flag {R : Type} : Wires R := .inr (.inr 0)
def data {R : Type} : Wires R := .inl (.inl 0)
def selector {R : Type} : Wires R := .inl (.inr 0)

def guardMove {R : Type} [DecidableEq R] (x : Wires R → Bool) : Wires R → Bool :=
  Function.update x flag (xor (x flag) (x data && x selector))

theorem native_guarded_pair {W : Type} [DecidableEq W] (v : Program (Bit ⊕ W)) :
    ∃ q : Program (Wires (Bit ⊕ W)), depth q ≤ 5*depth v+22 ∧
      ∀ ψ : Ket ((Bit ⊕ Bit) ⊕ (Bit ⊕ W)),
        run q (fun x => if x flag then 0 else
          ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))) =
        fun x => if x flag then 0 else
          if x data && x selector then
            (pairMap v)
              (fun y => ψ (Sum.elim (x ∘ Sum.inl) y)) (x ∘ Sum.inr ∘ Sum.inl)
          else ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) := by
  obtain ⟨p,d,h⟩ := native_pair v
  have ab : (data : Wires (Bit ⊕ W)) ≠ selector := by simp [data,selector]
  have at' : (data : Wires (Bit ⊕ W)) ≠ flag := by simp [data,flag]
  have bt : (selector : Wires (Bit ⊕ W)) ≠ flag := by simp [selector,flag]
  let guard := toffoliLayers data selector flag ab at' bt
  have guard_action (ψ : Ket (Wires (Bit ⊕ W))) : run guard ψ = ψ ∘ guardMove := by
    funext x
    exact toffoliLayers_act _ _ _ _ _ _ ψ x
  let mid := parallel ([] : Program (Bit ⊕ Bit)) p
  refine ⟨guard++mid++guard,?_,?_⟩
  · have g : depth guard = 10 := toffoliLayers_depth _ _ _ _ _ _
    have m : depth mid = depth p := by
      simpa [mid,depth] using parallel_depth ([] : Program (Bit ⊕ Bit)) p
    have len : depth (guard++mid++guard) = depth guard+depth mid+depth guard := by
      simp [depth,Nat.add_assoc]
    omega
  · intro ψ
    let ψ₀ : Ket (Wires (Bit ⊕ W)) := fun x => if x flag then 0 else
      ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))
    let op := pairMap v
    rw [run_append,run_append,guard_action,guard_action]
    funext x
    let z := guardMove x
    let a := x ∘ Sum.inl
    let b := z ∘ Sum.inr
    have cfg : Sum.elim a b = z := by
      funext j
      rcases j with j|j
      · change x (.inl j) = guardMove x (.inl j)
        simp [guardMove,flag]
      · rfl
    have step := congrFun (Spectator.parallel_right_slice p (ψ₀ ∘ guardMove) a) b
    change run mid (ψ₀ ∘ guardMove) (Sum.elim a b) =
      run p (Spectator.rightSlice (ψ₀ ∘ guardMove) a) b at step
    change run mid (ψ₀ ∘ guardMove) z = _
    rw [← cfg,step,h]
    let c := b ∘ Sum.inr
    let t := b ∘ Sum.inl
    have tg : t = x ∘ Sum.inr ∘ Sum.inl := by
      funext i
      change guardMove x (.inr (.inl i)) = x (.inr (.inl i))
      simp [guardMove,flag]
    have cs : c 0 = xor (x flag) (x data && x selector) := by
      change guardMove x flag = _
      exact Function.update_self _ _ _
    let χ := Spectator.rightSlice (ψ₀ ∘ guardMove) a
    have sl : Spectator.slice χ c =
        if x flag then 0 else fun y => ψ (Sum.elim a y) := by
      funext y
      let w : Wires (Bit ⊕ W) → Bool := Sum.elim a (Sum.elim y c)
      have wf : guardMove w flag = x flag := by
        change xor (c 0) (x data && x selector) = x flag
        rw [cs]
        cases x flag <;> cases (x data && x selector) <;> rfl
      have wa : guardMove w ∘ Sum.inl = a := by
        funext j
        change Function.update w flag (xor (w flag) (w data && w selector)) (.inl j) = a j
        rw [Function.update_of_ne (by simp [flag])]
        rfl
      have wy : guardMove w ∘ Sum.inr ∘ Sum.inl = y := by
        funext i
        change Function.update w flag (xor (w flag) (w data && w selector)) (.inr (.inl i)) = y i
        rw [Function.update_of_ne (by simp [flag])]
        rfl
      change (if guardMove w flag then 0 else
          ψ (Sum.elim (guardMove w ∘ Sum.inl) (guardMove w ∘ Sum.inr ∘ Sum.inl))) = _
      rw [wf,wa,wy]
      cases x flag <;> rfl
    have recover : Sum.elim t c = b := by funext j; cases j <;> rfl
    have off : χ b = Spectator.slice χ c t := by
      change χ b = χ (Sum.elim t c)
      rw [recover]
    change (if c 0 then op (Spectator.slice χ c) t else χ b) = _
    rw [off,sl,tg,cs]
    cases xf : x flag <;> cases k : (x data && x selector) <;>
      simp [xf,k,op,Function.comp_def,a]

/-- The native circuit as an ambient unitary. -/
def asUnitary {W : Type} [DecidableEq W] [Fintype W] (p : Program W) :
    RegisterKet W ≃ₗᵢ[ℂ] RegisterKet W :=
  continuousUnitary (ofNative p) (nativePhase_ofNative p)

theorem asUnitary_apply {W : Type} [DecidableEq W] [Fintype W]
    (p : Program W) (ψ : RegisterKet W) :
    (asUnitary p ψ).ofLp = run p ψ.ofLp := by
  rw [asUnitary,continuousUnitary_apply]
  exact crun_ofNative p ψ.ofLp

theorem asUnitary_inverse {W : Type} [DecidableEq W] [Fintype W]
    (p : Program W) (ψ : RegisterKet W) :
    ((asUnitary p).symm ψ).ofLp = run (Inverse.program p) ψ.ofLp := by
  have act := asUnitary_apply p ((asUnitary p).symm ψ)
  rw [LinearIsometryEquiv.apply_symm_apply] at act
  rw [act,Inverse.cancel]

private theorem x_ref_action (ψ : Ket Bit) :
    run refFlipProgram ψ = ControlledKernelError.flipRef ψ := by
  rw [refFlipProgram,NativePauli.exact_action]
  funext x
  have shift : PauliRigidity.shift (fun _ : Bit => true) x = fun i => !(x i) := by
    funext j
    cases h : x j <;> simp [PauliRigidity.shift,h]
  simp [PauliRigidity.pauli,PauliRigidity.weight,shift,Slots.phase,ControlledKernelError.flipRef]

private def xWorkspace (W : Type) [DecidableEq W] : Program (Bit ⊕ W) :=
  parallel refFlipProgram ([] : Program W)

private theorem xWorkspace_action {W : Type} [Fintype W] [DecidableEq W] (ψ : Ket (Bit ⊕ W)) :
    run (xWorkspace W) ψ = flipMap ψ := by
  funext x
  have h := congrFun (Spectator.parallel_slice refFlipProgram ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
  have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext j
    cases j <;> rfl
  rw [Spectator.slice,cfg,x_ref_action] at h
  exact h

theorem workspace_pair_error {W : Type} [Fintype W] [DecidableEq W]
    (v : Program (Bit ⊕ W)) (U : LocalUnitary 1) (ε : ℝ)
    (close : Manuscript.CleanApprox v U.toLinearIsometry.toContinuousLinearMap ε)
    (ψ : RegisterKet Bit) :
    ‖WithLp.toLp 2 (pairMap v (cleanInput ψ.ofLp)) -
      cleanEmbedding Bit W (idealPhasePairOperator U ψ)‖ ≤ 2*ε*‖ψ‖ := by
  let V := asUnitary v
  let X := asUnitary refFlipProgram
  let Y := asUnitary (xWorkspace W)
  let J := cleanEmbedding Bit W
  obtain ⟨z,_,he⟩ := close.pointwise
  have preserve (φ : RegisterKet Bit) : Y (J φ) = J (X φ) := by
    have e (x : RegisterKet Bit) : (J x).ofLp = cleanInput x.ofLp :=
      funext (cleanEmbedding_apply x)
    apply WithLp.ofLp_injective
    rw [asUnitary_apply,e,xWorkspace,logical_action,e,asUnitary_apply]
  have estimate (φ : RegisterKet Bit) : ‖V (J φ)-z • J (U φ)‖ ≤ ε*‖φ‖ := by
    have e (x : RegisterKet (Bit ⊕ W)) : V x = Manuscript.nativeIsometry v x := by
      apply WithLp.ofLp_injective
      rw [asUnitary_apply]
      exact (funext (Manuscript.nativeIsometry_apply v x)).symm
    rw [e]
    exact he φ
  have bound := clean_subspace_phase_pair_error J U X V Y z ε preserve estimate ψ
  have eq : V.symm (Y (V (Y (J ψ)))) =
      WithLp.toLp 2 (pairMap v (cleanInput ψ.ofLp)) := by
    apply WithLp.ofLp_injective
    rw [asUnitary_inverse,asUnitary_apply,asUnitary_apply,asUnitary_apply,
      show (J ψ).ofLp = cleanInput ψ.ofLp from funext (cleanEmbedding_apply ψ),
      xWorkspace_action,xWorkspace_action]
    simp only [WithLp.ofLp_toLp,pairMap,LinearMap.comp_apply,linearRun_apply]
  have ideal : U.symm (X (U (X ψ))) = idealPhasePairOperator U ψ := by
    unfold idealPhasePairOperator
    have Xu : X.toLinearIsometry.toContinuousLinearMap =
        (Manuscript.nativeIsometry refFlipProgram).toContinuousLinearMap := by
      ext φ : 1
      apply WithLp.ofLp_injective
      change (X φ).ofLp = _
      rw [asUnitary_apply]
      exact (funext (Manuscript.nativeIsometry_apply refFlipProgram φ)).symm
    rw [← Xu]
    change _ = (ContinuousLinearMap.adjoint (U : RegisterKet Bit →L[ℂ] RegisterKet Bit))
      (X (U (X ψ)))
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    rfl
  rw [eq,ideal] at bound
  exact bound

/-- A bounded synthesis certificate supplies the entire physical guarded
phase pair at uniform depth. Its error compares the full active output
to the ideal pair with clean synthesis work. -/
theorem compile_bounded_guarded_pair (vas : Manuscript.VasconcelosBounded)
    (U : LocalUnitary 1) (N sites a b : ℕ) (ε : ℝ) (hp : 0 < ε) (hs : ε < 1)
    (inv : ε⁻¹ ≤ ((N : ℝ)+2)^a) (count : (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b) :
    let K := 2*(a+b+1)+2
    ∃ (R : Paper.Composition.Register) (v : Program (Bit ⊕ R.Wire))
      (q : Program (Wires (Bit ⊕ R.Wire))),
      depth q ≤ 5*Manuscript.depthBound+22 ∧
      Fintype.card R.Wire ≤
        Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K) ∧
      (∀ ψ : Ket ((Bit ⊕ Bit) ⊕ (Bit ⊕ R.Wire)),
        run q (fun x => if x flag then 0 else
          ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))) =
        fun x => if x flag then 0 else
          if x data && x selector then
            pairMap v (fun y => ψ (Sum.elim (x ∘ Sum.inl) y)) (x ∘ Sum.inr ∘ Sum.inl)
          else ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))) ∧
      ∀ ψ : RegisterKet Bit,
        ‖WithLp.toLp 2 (pairMap v (cleanInput ψ.ofLp)) -
          cleanEmbedding Bit R.Wire (idealPhasePairOperator U ψ)‖ ≤
          2*Manuscript.synthesisTolerance sites ε*‖ψ‖ := by
  obtain ⟨R,v,ap,d,w⟩ := compile_bounded_site vas U N sites a b ε hp hs inv count
  obtain ⟨q,dq,act⟩ := native_guarded_pair v
  exact ⟨R,v,q,by omega,w,act,workspace_pair_error v U _ ap⟩

/-- Constant-depth absolute phase accuracy in the full reference
register. The comparison includes leakage into the synthesis work. -/
theorem bounded_angle_error {W : Type} [Fintype W] [DecidableEq W]
    (v : Program (Bit ⊕ W)) (θ ε : ℝ)
    (close : Manuscript.CleanApprox v (phaseBasis θ).toLinearIsometry.toContinuousLinearMap ε) :
    let ψ := LocalSynthesis.ket false
    ‖WithLp.toLp 2 (pairMap v (cleanInput ψ.ofLp)) -
      Complex.exp ((θ : ℂ)*Complex.I) • cleanEmbedding Bit W ψ‖ ≤ 2*ε := by
  intro ψ
  have e := workspace_pair_error v (phaseBasis θ) ε close ψ
  change ‖WithLp.toLp 2 (pairMap v (cleanInput ψ.ofLp)) -
    cleanEmbedding Bit W (idealPhasePairOperator (phaseBasis θ) (LocalSynthesis.ket false))‖ ≤
    2*ε*‖LocalSynthesis.ket false‖ at e
  rw [idealPhasePair_zero,map_smul,LocalSynthesis.ket_norm,mul_one] at e
  exact e
/-- Reclassify the conjunction wire as clean local work. -/
def siteLayout (R : Type) : Wires R ≃ ((Bit ⊕ R) ⊕ Bit) ⊕ Bit where
  toFun := Sum.elim (Sum.elim (fun d => .inl (.inl (.inl d))) (fun c => .inl (.inr c)))
    (Sum.elim (fun r => .inl (.inl (.inr r))) Sum.inr)
  invFun := Sum.elim (Sum.elim (Sum.elim (fun d => .inl (.inl d)) (fun r => .inr (.inl r)))
    (fun c => .inl (.inr c))) (fun f => .inr (.inr f))
  left_inv := by rintro ((d|c)|(r|f)) <;> rfl
  right_inv := by rintro (((d|r)|c)|f) <;> rfl

def guardedReference {R : Type} (P : Ket R →ₗ[ℂ] Ket R) : Ket (Bit ⊕ R) →ₗ[ℂ] Ket (Bit ⊕ R) where
  toFun ψ := fun x => if x (.inl 0) then
    P (Spectator.rightSlice ψ (x ∘ Sum.inl)) (x ∘ Sum.inr) else ψ x
  map_add' ψ φ := by
    funext x
    by_cases h : x (.inl 0)
    · change (if x (.inl 0) then P (Spectator.rightSlice (ψ+φ) (x ∘ Sum.inl)) (x ∘ Sum.inr)
          else (ψ+φ) x) = _
      simp only [h,ite_true,Pi.add_apply]
      exact congrFun (P.map_add (Spectator.rightSlice ψ (x ∘ Sum.inl))
        (Spectator.rightSlice φ (x ∘ Sum.inl))) _
    · simp [h]
  map_smul' z ψ := by
    funext x
    by_cases h : x (.inl 0)
    · change (if x (.inl 0) then P (Spectator.rightSlice (z • ψ) (x ∘ Sum.inl)) (x ∘ Sum.inr)
          else (z • ψ) x) = _
      simp only [h,ite_true,Pi.smul_apply,RingHom.id_apply]
      exact congrFun (P.map_smul z (Spectator.rightSlice ψ (x ∘ Sum.inl))) _
    · simp [h]
/-- Reclassify the clean flag of a supplied guarded kernel while
retaining that same physical program for its approximation certificate. -/
theorem guarded_pair_site_action {W : Type} [DecidableEq W] (v : Program (Bit ⊕ W))
    (q : Program (Wires (Bit ⊕ W)))
    (h : ∀ ψ : Ket ((Bit ⊕ Bit) ⊕ (Bit ⊕ W)),
        run q (fun x => if x flag then 0 else
          ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))) =
        fun x => if x flag then 0 else
          if x data && x selector then
            pairMap v (fun y => ψ (Sum.elim (x ∘ Sum.inl) y)) (x ∘ Sum.inr ∘ Sum.inl)
          else ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))) :
    ∀ ψ, run (q.map (Layer.rename (siteLayout (Bit ⊕ W)).toEmbedding)) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (guardedReference (pairMap v)) ψ) := by
  let e := siteLayout (Bit ⊕ W)
  intro ψ
  let a := (Equiv.sumAssoc Bit (Bit ⊕ W) Bit).trans <|
    (Equiv.sumCongr (Equiv.refl Bit) (Equiv.sumComm (Bit ⊕ W) Bit)).trans (Equiv.sumAssoc Bit Bit (Bit ⊕ W)).symm
  let φ := relabel a ψ
  have inp : relabel e.symm (cleanInput ψ) =
      fun x => if x flag then 0 else φ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) := by
    funext x
    have fl : (∀ i : Bit, x (.inr (.inr i)) = false) ↔ x flag = false := by
      constructor
      · intro t
        exact t 0
      · intro t i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact t
    simp only [relabel,cleanInput,φ]
    have flags : (∀ i : Bit, (x ∘ e.symm) (.inr i) = false) ↔ x flag = false := fl
    simp only [flags]
    have h' : (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) ∘ a =
        (x ∘ e.symm) ∘ Sum.inl := by
      funext j
      rcases j with (j|j)|j <;> rfl
    rw [h']
    cases x flag <;> rfl
  have pack : relabel e (relabel e.symm (cleanInput ψ)) = cleanInput ψ := by
    funext x
    apply congrArg (cleanInput ψ)
    funext j
    exact congrArg x (e.apply_symm_apply j)
  rw [← pack,rename_run,inp,h]
  funext x
  let w := x ∘ e
  have fl : (∀ i : Bit, x (.inr i) = false) ↔ w flag = false := by
    constructor
    · intro t
      exact t 0
    · intro t i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact t
  simp only [cleanInput,fl,relabel]
  have cf (y : Bit ⊕ W → Bool) :
      Sum.elim (w ∘ Sum.inl) y ∘ a =
        Sum.elim (Sum.elim (fun i => x (.inl (.inl (.inl i)))) y)
          (fun i => x (.inl (.inr i))) := by
    funext j
    rcases j with (j|j)|j <;> rfl
  have cx : Sum.elim (Sum.elim (fun i => x (.inl (.inl (.inl i))))
      (fun i => x (.inl (.inl (.inr i))))) (fun i => x (.inl (.inr i))) = x ∘ Sum.inl := by
    funext j
    rcases j with (j|j)|j <;> rfl
  have wf : (x ∘ e) flag = x (.inr 0) := rfl
  have wd : (x ∘ e) data = x (.inl (.inl (.inl 0))) := rfl
  have wc : (x ∘ e) selector = x (.inl (.inr 0)) := rfl
  have wr : (x ∘ e) ∘ Sum.inr ∘ Sum.inl = fun i => x (.inl (.inl (.inr i))) := rfl
  rw [wf,wd,wc,wr]
  have ff : w flag = x (.inr 0) := rfl
  rw [ff]
  cases hz : x (.inr 0)
  · simp only [Bool.false_eq_true,ite_false,ite_true]
    change (if x (.inl (.inl (.inl 0))) && x (.inl (.inr 0)) then
      pairMap v (fun y => ψ (Sum.elim (w ∘ Sum.inl) y ∘ a))
        (fun i => x (.inl (.inl (.inr i)))) else
      ψ (Sum.elim (w ∘ Sum.inl) (fun i => x (.inl (.inl (.inr i)))) ∘ a)) = _
    simp only [cf,cx,ControlledPauliBlock.controlledMap,LinearMap.coe_mk,AddHom.coe_mk,guardedReference]
    cases hd : x (.inl (.inl (.inl 0))) <;> cases hc : x (.inl (.inr 0)) <;>
      simp [hd,hc,Function.comp_def,Spectator.slice,Spectator.rightSlice] <;>
      first | rfl | (apply congrArg ψ; funext j; cases j <;> rfl)
  · simp


/-- The guarded phase kernel meets the clean-flag placement interface.
Its reference can start in an arbitrary state or be entangled. -/
theorem native_guarded_pair_clean {W : Type} [DecidableEq W] (v : Program (Bit ⊕ W)) :
    ∃ r : Program (((Bit ⊕ (Bit ⊕ W)) ⊕ Bit) ⊕ Bit), depth r ≤ 5*depth v+22 ∧
      ∀ ψ, run r (cleanInput ψ) =
        cleanInput (ControlledPauliBlock.controlledMap (guardedReference (pairMap v)) ψ) := by
  obtain ⟨q,d,h⟩ := native_guarded_pair v
  exact ⟨q.map (Layer.rename (siteLayout (Bit ⊕ W)).toEmbedding),
    by simpa [depth] using d, guarded_pair_site_action v q h⟩


/-- Place a bounded-depth guarded phase site alongside an exact H
clock. The selector and flags are clean, and the private reference
and synthesis work remain part of the output. -/
theorem compile_bounded_mixed_h_angle (vas : Manuscript.VasconcelosBounded)
    (n : ℕ) (θ : ℝ) (N sites a b : ℕ) (ε : ℝ) (hp : 0 < ε) (hs : ε < 1)
    (inv : ε⁻¹ ≤ ((N : ℝ)+2)^a) (count : (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b) :
    let K := 2*(a+b+1)+2
    ∃ (R : Paper.Composition.Register) (v : Program (Bit ⊕ R.Wire))
      (q : Program (((Fin n ⊕ (Bit ⊕ (Bit ⊕ R.Wire))) ⊕ Bit) ⊕ ((Bit ⊕ Bit) ⊕ (Empty ⊕ Bit)))),
      depth q ≤ max 36 (5*Manuscript.depthBound+22)+2 ∧
      Fintype.card R.Wire ≤
        Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K) ∧
      (∀ ψ, run q (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap
        (MixedSelectorClock.pairMap (linearRun [NativePauli.gates .H (fun _ => true)])
          (guardedReference (pairMap v))) ψ)) ∧
      let ψ := LocalSynthesis.ket false
      ‖WithLp.toLp 2 (pairMap v (cleanInput ψ.ofLp)) -
        Complex.exp ((θ : ℂ)*Complex.I) • cleanEmbedding Bit R.Wire ψ‖ ≤
        2*Manuscript.synthesisTolerance sites ε := by
  obtain ⟨R,v,ap,d,w⟩ := compile_bounded_site vas (phaseBasis θ) N sites a b ε hp hs inv count
  obtain ⟨phase,dphase,ephase⟩ := native_guarded_pair_clean v
  obtain ⟨h,dh,eh⟩ := native_controlled_h_clock n
  let h' := parallel h ([] : Program Empty)
  have he (ψ : Ket (Fin n ⊕ Bit)) : run h' (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (linearRun [NativePauli.gates .H (fun _ => true)]) ψ) := by
    rw [logical_action,eh]
  obtain ⟨r,dr,act⟩ := native_mixed_clock_clean h' phase _ _ he ephase
  have hd : depth h' = depth h := by simpa [h',depth] using parallel_depth h ([] : Program Empty)
  refine ⟨R,v,r,?_,w,act,bounded_angle_error v θ _ ap⟩
  rw [dr,hd]
  exact Nat.add_le_add_right (max_le_max dh (by omega)) 2

/-- Telescoping clean-input error through a native schedule. Earlier
sites may leak when run on the actual input. The triangle inequality
compares each subsequent site only on the ideal clean trajectory. -/
theorem native_schedule_clean_error {I L W : Type} [Fintype L] [Fintype W]
    [DecidableEq L] [DecidableEq W]
    (p : I → Program (L ⊕ W))
    (U : I → RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L) (ε : I → ℝ)
    (close : ∀ i ψ, ‖asUnitary (p i) (cleanEmbedding L W ψ) -
      cleanEmbedding L W (U i ψ)‖ ≤ ε i * ‖ψ‖)
    (is : List I) (ψ : RegisterKet L) :
    ‖asUnitary (is.flatMap p) (cleanEmbedding L W ψ) -
      cleanEmbedding L W (is.foldl (fun x i => U i x) ψ)‖ ≤
      (is.map ε).sum * ‖ψ‖ := by
  induction is generalizing ψ with
  | nil =>
    have e : asUnitary ([] : Program (L ⊕ W)) (cleanEmbedding L W ψ) =
        cleanEmbedding L W ψ := by
      apply WithLp.ofLp_injective
      rw [asUnitary_apply,run_nil]
    simp only [List.flatMap_nil,List.foldl_nil,List.map_nil,List.sum_nil,e,sub_self,norm_zero,zero_mul,le_rfl]
  | cons i is ih =>
    let J := cleanEmbedding L W
    let tail := asUnitary (is.flatMap p)
    have run : asUnitary ((i::is).flatMap p) (J ψ) = tail (asUnitary (p i) (J ψ)) := by
      apply WithLp.ofLp_injective
      simp only [List.flatMap_cons,asUnitary_apply,run_append,tail]
    rw [run,List.foldl_cons]
    let a := tail (asUnitary (p i) (J ψ))
    let b := tail (J (U i ψ))
    let c := J (is.foldl (fun x i => U i x) (U i ψ))
    have ab : ‖a-b‖ ≤ ε i*‖ψ‖ := by
      change ‖tail _ - tail _‖ ≤ _
      rw [← map_sub,LinearIsometryEquiv.norm_map]
      exact close i ψ
    have bc : ‖b-c‖ ≤ (is.map ε).sum*‖ψ‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using ih (U i ψ)
    change ‖a-c‖ ≤ _
    have tri : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
      rw [show a-c = (a-b)+(b-c) by abel]
      exact norm_add_le _ _
    exact tri.trans ((add_le_add ab bc).trans_eq (by simp [add_mul]))

end
end DepthReduction.Exact.SmallRegister.WorkspacePhasePair
