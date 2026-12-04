module

public import DepthReduction.Exact.MixedSelectorClock
public import DepthReduction.Exact.ContinuousParallel
public import DepthReduction.Exact.LocalSynthesis

/-! # Mixed clock placement on the clean guard-flag subspace -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.CleanMixedClock

open Circuit GuardedNative MixedSelectorClock
open scoped BigOperators

noncomputable section

private def cleanLinear {L W : Type} [Fintype W] : Ket L →ₗ[ℂ] Ket (L ⊕ W) where
  toFun := cleanInput
  map_add' x y := by
    funext j
    by_cases h : ∀ a : W, j (.inr a) = false <;> simp [cleanInput,h]
  map_smul' c x := by
    funext j
    by_cases h : ∀ a : W, j (.inr a) = false <;> simp [cleanInput,h]

/-- Independently place circuits that only certify their clean flag inputs.
The retained site maps may leak into their retained reference registers. -/
theorem parallel_clean_pair {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
    (p : Program (A ⊕ X)) (q : Program (B ⊕ Y))
    (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (P ψ))
    (hq : ∀ ψ, run q (cleanInput ψ) = cleanInput (Q ψ)) :
    ∃ r : Program ((A ⊕ B) ⊕ (X ⊕ Y)), depth r = max (depth p) (depth q) ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (pairMap P Q ψ) := by
  let e := parallelLayout A B X Y
  let r := (parallel p q).map (Layer.rename e.toEmbedding)
  refine ⟨r,?_,?_⟩
  · simpa [r,depth] using parallel_depth p q
  intro ψ
  let left := (linearRun r).comp (cleanLinear (L := A ⊕ B) (W := X ⊕ Y))
  let right := (cleanLinear (L := A ⊕ B) (W := X ⊕ Y)).comp (pairMap P Q)
  suffices h : left ψ = right ψ by
    simpa only [left,right,LinearMap.comp_apply,linearRun_apply,cleanLinear,LinearMap.coe_mk,AddHom.coe_mk] using h
  have prod (a : Ket A) (b : Ket B) : left (tensor a b) = right (tensor a b) := by
    simp only [left,right,LinearMap.comp_apply,linearRun_apply]
    change run r (cleanInput (tensor a b)) = cleanInput (pairMap P Q (tensor a b))
    rw [pairMap_tensor,← parallelLayout_clean_tensor a b,show r =
        (parallel p q).map (Layer.rename e.toEmbedding) from rfl,rename_run,
      parallel_run,hp,hq,parallelLayout_clean_tensor]
  classical
  have expand : ψ = ∑ t : B → Bool, tensor (Spectator.slice ψ t) (NativeBank.basis t) := by
    funext x
    have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext j
      cases j <;> rfl
    simp [Finset.sum_apply,tensor,NativeBank.basis,Spectator.slice,mul_ite,cfg]
  rw [expand,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun t _ => prod _ _)

/-- The reference-extended statement follows for any independent finite
register. Its amplitudes need not factor from the two sites. -/
theorem clean_reference_slice {L X S : Type} [Fintype X] [Fintype S]
    [DecidableEq L] [DecidableEq X] [DecidableEq S]
    (p : Program (L ⊕ X)) (U : Ket L → Ket L)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (U ψ))
    (ψ : Ket ((L ⊕ X) ⊕ S)) (s : S → Bool) (φ : Ket L)
    (h : Spectator.slice ψ s = cleanInput φ) :
    Spectator.slice (run (parallel p ([] : Program S)) ψ) s =
      cleanInput (U φ) := by
  rw [Spectator.parallel_slice,h,hp]

/-- A common physical layout for both local guard flags and both
selector copies. This theorem only uses local actions on clean flags. -/
theorem native_mixed_middle_clean {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
    (p : Program ((A ⊕ Bit) ⊕ X)) (q : Program ((B ⊕ Bit) ⊕ Y))
    (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap P ψ))
    (hq : ∀ ψ, run q (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap Q ψ)) :
    ∃ r : Program ((((A ⊕ B) ⊕ Bit) ⊕ (Bit ⊕ Bit)) ⊕ (X ⊕ Y)),
      depth r = max (depth p) (depth q) ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (copiedClock (copiedPair P Q) ψ) := by
  let I := (A ⊕ Bit) ⊕ (B ⊕ Bit)
  let W := ((A ⊕ B) ⊕ Bit) ⊕ (Bit ⊕ Bit)
  let F := X ⊕ Y
  let e := layout A B
  obtain ⟨s,d,act⟩ := parallel_clean_pair p q _ _ hp hq
  let es := (Equiv.sumAssoc I F Bit).trans
    ((Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm F Bit)).trans (Equiv.sumAssoc I Bit F).symm)
  let E := es.trans (Equiv.sumCongr e (Equiv.refl F))
  let raw := parallel s ([] : Program Bit)
  refine ⟨raw.map (Layer.rename E.toEmbedding),?_,?_⟩
  · have pd := parallel_depth s ([] : Program Bit)
    rw [show depth (raw.map (Layer.rename E.toEmbedding)) = depth raw from List.length_map _]
    exact (by simpa only [raw,depth,List.length_nil,Nat.max_zero] using pd :
      depth raw = depth s).trans d
  · intro ψ
    let lifted : Ket ((I ⊕ F) ⊕ Bit) := relabel E.symm (cleanInput ψ)
    have pack : relabel E lifted = cleanInput ψ := by
      funext v
      apply congrArg (cleanInput ψ)
      funext j
      exact congrArg v (E.apply_symm_apply j)
    rw [← pack,rename_run]
    funext x
    let d := x ∘ Sum.inl
    let work := x ∘ Sum.inr
    let v := d ∘ e
    let u := v ∘ Sum.inl
    let c := v ∘ Sum.inr
    have points : x ∘ E = Sum.elim (Sum.elim u work) c := by
      funext j
      rcases j with ((j|j)|j) <;> rfl
    have input : Spectator.slice lifted c = cleanInput (Spectator.slice (relabel e.symm ψ) c) := by
      funext y
      have coords : (Sum.elim y c ∘ E.symm) ∘ Sum.inl =
          (Sum.elim (y ∘ Sum.inl) c) ∘ e.symm := by
        funext j
        rcases j with (((j|j)|j)|(j|j)) <;> rfl
      have flags : (Sum.elim y c ∘ E.symm) ∘ Sum.inr = y ∘ Sum.inr := by
        funext j
        rfl
      change (if ∀ f : F, ((Sum.elim y c ∘ E.symm) ∘ Sum.inr) f = false then
        ψ ((Sum.elim y c ∘ E.symm) ∘ Sum.inl) else 0) = _
      rw [coords,flags]
      rfl
    change run raw lifted (x ∘ E) = cleanInput _ x
    rw [points]
    have slice := congrFun (Spectator.parallel_slice s lifted c) (Sum.elim u work)
    rw [Spectator.slice] at slice
    rw [show run raw _ _ = _ from slice,input,act]
    have uc : u = Sum.elim
        (Sum.elim (fun j : A => d (.inl (.inl (.inl j)))) (fun j : Bit => d (.inr (.inl j))))
        (Sum.elim (fun j : B => d (.inl (.inl (.inr j)))) (fun j : Bit => d (.inr (.inr j)))) := by
      funext j
      rcases j with ((j|j)|(j|j)) <;> rfl
    have cc : c = d ∘ Sum.inl ∘ Sum.inr := rfl
    have middle := routed_pairMap P Q ψ d
    rw [← uc,← cc] at middle
    simp only [cleanInput,Sum.elim_inr,Sum.elim_comp_inl]
    rw [middle]
    rfl

/-- Two sites with independent clean guard flags share one selector.
Both flags and both selector copies return to zero. -/
theorem native_mixed_clock_clean {A B X Y : Type}
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
    (p : Program ((A ⊕ Bit) ⊕ X)) (q : Program ((B ⊕ Bit) ⊕ Y))
    (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap P ψ))
    (hq : ∀ ψ, run q (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap Q ψ)) :
    ∃ r : Program (((A ⊕ B) ⊕ Bit) ⊕ ((Bit ⊕ Bit) ⊕ (X ⊕ Y))),
      depth r = max (depth p) (depth q)+2 ∧
      ∀ ψ, run r (cleanInput ψ) =
        cleanInput (ControlledPauliBlock.controlledMap (pairMap P Q) ψ) := by
  obtain ⟨mid,d,act⟩ := native_mixed_middle_clean p q P Q hp hq
  let L := A ⊕ B
  let c := parallel (selectorCopy (L := L) (B := Bit ⊕ Bit)) ([] : Program (X ⊕ Y))
  let e := Equiv.sumAssoc (L ⊕ Bit) (Bit ⊕ Bit) (X ⊕ Y)
  refine ⟨(c++mid++c).map (Layer.rename e.toEmbedding),?_,?_⟩
  · have dc : depth c = 1 := rfl
    simp only [depth,List.length_map,List.length_append] at *
    omega
  · intro ψ
    rw [← nested_input (A := Bit ⊕ Bit) (B := X ⊕ Y),rename_run,
      run_append,run_append]
    change relabel e (run c (run mid (run c (cleanInput (cleanInput ψ))))) = _
    have cAct (φ : Ket ((L ⊕ Bit) ⊕ (Bit ⊕ Bit))) :
        run c (cleanInput φ) = cleanInput (φ ∘ selectorMove) := by
      rw [logical_action,selectorCopy_action]
    rw [cAct,act,cAct,copiedClock_sandwich,nested_input]
    congr 1
    funext x
    have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
    by_cases h : x (.inr 0)
    · simp [copiedPair,ControlledPauliBlock.controlledMap,h]
    · have h' : x (.inr 0) = false := Bool.eq_false_iff.mpr h
      simp [h',copiedPair_zero,ControlledPauliBlock.controlledMap,Spectator.slice,cfg]

/-- View the guarded phase primitive as a controlled map with its
reference retained as local data and its conjunction kept as clean work. -/
def guardLayout : GuardedWires ≃ ((Bit ⊕ Bit) ⊕ Bit) ⊕ Bit where
  toFun := Sum.elim (Sum.elim (fun d => .inl (.inl (.inl d))) (fun c => .inl (.inr c)))
    (Sum.elim (fun r => .inl (.inl (.inr r))) Sum.inr)
  invFun := Sum.elim (Sum.elim (Sum.elim (fun d => .inl (.inl d)) (fun r => .inr (.inl r)))
    (fun c => .inl (.inr c))) (fun f => .inr (.inr f))
  left_inv := by rintro ((d|c)|(r|f)) <;> rfl
  right_inv := by rintro (((d|r)|c)|f) <;> rfl

def dataGuard (P : Ket Bit →ₗ[ℂ] Ket Bit) : Ket (Bit ⊕ Bit) →ₗ[ℂ] Ket (Bit ⊕ Bit) where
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

def phasePairMap (v : Program Bit) : Ket Bit →ₗ[ℂ] Ket Bit :=
  (linearRun (Inverse.program v)).comp (ControlledKernelError.flipRef.comp
    ((linearRun v).comp ControlledKernelError.flipRef))

/-- The guarded phase kernel meets the clean-flag placement interface.
Its reference can start in an arbitrary state or be entangled. -/
theorem native_guarded_phase_clean (v : Program Bit) :
    ∃ r : Program (((Bit ⊕ Bit) ⊕ Bit) ⊕ Bit), depth r ≤ 5*depth v+22 ∧
      ∀ ψ, run r (cleanInput ψ) =
        cleanInput (ControlledPauliBlock.controlledMap (dataGuard (phasePairMap v)) ψ) := by
  obtain ⟨q,d,h⟩ := native_guarded_phase_pair v
  let e := guardLayout
  refine ⟨q.map (Layer.rename e.toEmbedding),by simpa [depth] using d,?_⟩
  intro ψ
  let a := (Equiv.sumAssoc Bit Bit Bit).trans <|
    (Equiv.sumCongr (Equiv.refl Bit) (Equiv.sumComm Bit Bit)).trans (Equiv.sumAssoc Bit Bit Bit).symm
  let φ := relabel a ψ
  have inp : relabel e.symm (cleanInput ψ) =
      fun x => if x flagWire then 0 else φ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) := by
    funext x
    have fl : (∀ i : Bit, x (.inr (.inr i)) = false) ↔ x flagWire = false := by
      constructor
      · intro t
        exact t 0
      · intro t i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact t
    simp only [relabel,cleanInput,φ]
    have flags : (∀ i : Bit, (x ∘ e.symm) (.inr i) = false) ↔ x flagWire = false := fl
    simp only [flags]
    have h' : (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) ∘ a =
        (x ∘ e.symm) ∘ Sum.inl := by
      funext j
      rcases j with (j|j)|j <;> rfl
    rw [h']
    cases x flagWire <;> rfl
  have pack : relabel e (relabel e.symm (cleanInput ψ)) = cleanInput ψ := by
    funext x
    apply congrArg (cleanInput ψ)
    funext j
    exact congrArg x (e.apply_symm_apply j)
  rw [← pack,rename_run,inp,h]
  funext x
  let w := x ∘ e
  have fl : (∀ i : Bit, x (.inr i) = false) ↔ w flagWire = false := by
    constructor
    · intro t
      exact t 0
    · intro t i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact t
  simp only [cleanInput,fl,relabel]
  have cf (y : Bit → Bool) :
      Sum.elim (w ∘ Sum.inl) y ∘ a =
        Sum.elim (Sum.elim (fun i => x (.inl (.inl (.inl i)))) y)
          (fun i => x (.inl (.inr i))) := by
    funext j
    rcases j with (j|j)|j <;> rfl
  have cx : Sum.elim (Sum.elim (fun i => x (.inl (.inl (.inl i))))
      (fun i => x (.inl (.inl (.inr i))))) (fun i => x (.inl (.inr i))) = x ∘ Sum.inl := by
    funext j
    rcases j with (j|j)|j <;> rfl
  have wf : (x ∘ e) flagWire = x (.inr 0) := rfl
  have wd : (x ∘ e) dataWire = x (.inl (.inl (.inl 0))) := rfl
  have wc : (x ∘ e) selectorWire = x (.inl (.inr 0)) := rfl
  have wr : (x ∘ e) ∘ Sum.inr ∘ Sum.inl = fun i => x (.inl (.inl (.inr i))) := rfl
  rw [wf,wd,wc,wr]
  have ff : w flagWire = x (.inr 0) := rfl
  rw [ff]
  cases hz : x (.inr 0)
  · simp only [Bool.false_eq_true,ite_false,ite_true]
    change (if x (.inl (.inl (.inl 0))) && x (.inl (.inr 0)) then
      phasePairMap v (fun y => ψ (Sum.elim (w ∘ Sum.inl) y ∘ a))
        (fun i => x (.inl (.inl (.inr i)))) else
      ψ (Sum.elim (w ∘ Sum.inl) (fun i => x (.inl (.inl (.inr i)))) ∘ a)) = _
    simp only [cf,cx,ControlledPauliBlock.controlledMap,LinearMap.coe_mk,AddHom.coe_mk,dataGuard]
    cases hd : x (.inl (.inl (.inl 0))) <;> cases hc : x (.inl (.inr 0)) <;>
      simp [hd,hc,Function.comp_def,Spectator.slice,Spectator.rightSlice] <;>
      first | rfl | (apply congrArg ψ; funext j; cases j <;> rfl)
  · simp

/-- A concrete mixed clock containing both the H replacement and a
guarded phase pair. The pair's private reference is retained and the
conjunction flag and selector copies are returned. -/
theorem native_h_with_guarded_phase (n : ℕ) (v : Program Bit) :
    ∃ r : Program (((Fin n ⊕ (Bit ⊕ Bit)) ⊕ Bit) ⊕ ((Bit ⊕ Bit) ⊕ (Empty ⊕ Bit))),
      depth r ≤ max 36 (5*depth v+22)+2 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap
        (pairMap (linearRun [NativePauli.gates .H (fun _ => true)]) (dataGuard (phasePairMap v))) ψ) := by
  obtain ⟨p,dp,hp⟩ := native_controlled_h_clock n
  obtain ⟨q,dq,hq⟩ := native_guarded_phase_clean v
  let h := parallel p ([] : Program Empty)
  have he (ψ : Ket (Fin n ⊕ Bit)) : run h (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (linearRun [NativePauli.gates .H (fun _ => true)]) ψ) := by
    rw [logical_action,hp]
  obtain ⟨r,d,act⟩ := native_mixed_clock_clean h q _ _ he hq
  have hd : depth h = depth p := by simpa [h,depth] using parallel_depth p ([] : Program Empty)
  refine ⟨r,?_,act⟩
  rw [d,hd]
  exact Nat.add_le_add_right (max_le_max dp dq) 2

open ControlledKernelError
open ObliviousAA (RegisterKet)

def refFlipProgram : Program Bit :=
  NativePauli.program (fun _ => true) (fun _ => false)

private theorem refFlipProgram_action (ψ : Ket Bit) : run refFlipProgram ψ = flipRef ψ := by
  rw [refFlipProgram,NativePauli.exact_action]
  funext x
  have shift : PauliRigidity.shift (fun _ : Bit => true) x = fun i => !(x i) := by
    funext j
    cases h : x j <;> simp [PauliRigidity.shift,h]
  simp [PauliRigidity.pauli,PauliRigidity.weight,shift,Slots.phase,flipRef]

/-- Continuous operator representing the verified native phase pair. -/
def phasePairOperator (v : Program Bit) : RegisterKet Bit →L[ℂ] RegisterKet Bit :=
  let V := (Manuscript.nativeIsometry v).toContinuousLinearMap
  let X := (Manuscript.nativeIsometry refFlipProgram).toContinuousLinearMap
  (ContinuousLinearMap.adjoint V).comp (X.comp (V.comp X))

theorem phasePairOperator_apply (v : Program Bit) (ψ : RegisterKet Bit) :
    (phasePairOperator v ψ).ofLp = phasePairMap v ψ.ofLp := by
  have act (p : Program Bit) (φ : RegisterKet Bit) :
      ((Manuscript.nativeIsometry p).toContinuousLinearMap φ).ofLp = run p φ.ofLp :=
    funext (Manuscript.nativeIsometry_apply p φ)
  simp only [phasePairOperator,← native_inverse_is_adjoint,ContinuousLinearMap.comp_apply,act,
    refFlipProgram_action,phasePairMap,LinearMap.comp_apply,linearRun_apply]

/-- Ideal comparison operator for a phase-pair basis change. -/
def idealPhasePairOperator (U : LocalUnitary 1) : RegisterKet Bit →L[ℂ] RegisterKet Bit :=
  let V := U.toLinearIsometry.toContinuousLinearMap
  let X := (Manuscript.nativeIsometry refFlipProgram).toContinuousLinearMap
  (ContinuousLinearMap.adjoint V).comp (X.comp (V.comp X))

/-- The projective one-qubit synthesis certificate gives a concrete
native phase pair with twice its certified error. The companion
guarded circuit has exact inactive identity at every precision. -/
theorem native_phase_pair_approx (sk : SolovayKitaevOne) (U : LocalUnitary 1)
    (ε : ℝ) (hp : 0 < ε) (hs : ε < 1) :
    ∃ (v : Program Bit) (r : Program (((Bit ⊕ Bit) ⊕ Bit) ⊕ Bit)),
      FanoutExpansion.OrdinaryProgram v ∧
      (v.map fun l => l.gates.length).sum ≤ sk.scale*(Manuscript.synthesisPrecision ε+1)^sk.exponent ∧
      depth r ≤ 5*depth v+22 ∧
      (∀ ψ, run r (cleanInput ψ) =
        cleanInput (ControlledPauliBlock.controlledMap (dataGuard (phasePairMap v)) ψ)) ∧
      ‖phasePairOperator v-idealPhasePairOperator U‖ ≤ 2*ε := by
  obtain ⟨v,z,hz,ordinary,size,approx⟩ := sk.approximate U ε hp hs
  obtain ⟨r,d,h⟩ := native_guarded_phase_clean v
  refine ⟨v,r,ordinary,size,d,h,?_⟩
  let V := (Manuscript.nativeIsometry v).toContinuousLinearMap
  let W := U.toLinearIsometry.toContinuousLinearMap
  let X := (Manuscript.nativeIsometry refFlipProgram).toContinuousLinearMap
  have hd : ‖X‖ ≤ 1 := (Manuscript.nativeIsometry refFlipProgram).norm_toContinuousLinearMap_le
  have hV : ‖V‖ ≤ 1 := (Manuscript.nativeIsometry v).norm_toContinuousLinearMap_le
  have hW : ‖W‖ ≤ 1 := U.toLinearIsometry.norm_toContinuousLinearMap_le
  have e := conjugation_error V W X z ε hz hV hW hd approx
  let F := (ContinuousLinearMap.adjoint V).comp (X.comp V) -
    (ContinuousLinearMap.adjoint W).comp (X.comp W)
  have eq : phasePairOperator v-idealPhasePairOperator U = F.comp X := by
    ext x : 1
    simp [phasePairOperator,idealPhasePairOperator,F,V,W,X,ContinuousLinearMap.comp_apply]
  rw [eq]
  exact ((ContinuousLinearMap.opNorm_comp_le F X).trans
    (mul_le_of_le_one_right (norm_nonneg _) hd)).trans e

open scoped InnerProductSpace

/-- The diagonal basis change has exactly the desired phase on the
one-state and fixes the zero-state. -/
def phaseBasis (θ : ℝ) : LocalUnitary 1 :=
  continuousUnitary (LocalSynthesis.pclock θ) (LocalSynthesis.pclock_supported θ)

private theorem phaseBasis_ket (θ : ℝ) (b : Bool) :
    phaseBasis θ (LocalSynthesis.ket b) =
      (if b then Complex.exp ((θ : ℂ)*Complex.I) else 1) • LocalSynthesis.ket b := by
  ext x
  have hx : x = LocalSynthesis.label (x 0) := (LocalSynthesis.labelEquiv.symm_apply_apply x).symm
  have eq (c : Bool) : phaseBasis θ (LocalSynthesis.ket b) (LocalSynthesis.label c) =
      ((if b then Complex.exp ((θ : ℂ)*Complex.I) else 1) • LocalSynthesis.ket b)
        (LocalSynthesis.label c) := by
    change (crun (LocalSynthesis.pclock θ) (LocalSynthesis.ket b).ofLp) (LocalSynthesis.label c) = _
    rw [LocalSynthesis.pclock_action]
    change (if c then Complex.exp ((θ : ℂ)*Complex.I) else 1) *
        LocalSynthesis.ket b (LocalSynthesis.label c) = _
    simp only [PiLp.smul_apply,smul_eq_mul,LocalSynthesis.ket_eval]
    cases b <;> cases c <;> simp
  exact congrArg (fun y => phaseBasis θ (LocalSynthesis.ket b) y) hx |>.trans
    ((eq (x 0)).trans (congrArg (fun y =>
      ((if b then Complex.exp ((θ : ℂ)*Complex.I) else 1) • LocalSynthesis.ket b) y) hx.symm))

private theorem refFlip_ket (b : Bool) :
    Manuscript.nativeIsometry refFlipProgram (LocalSynthesis.ket b) =
      LocalSynthesis.ket (!b) := by
  ext x
  have hx : x = LocalSynthesis.label (x 0) := (LocalSynthesis.labelEquiv.symm_apply_apply x).symm
  rw [Manuscript.nativeIsometry_apply,refFlipProgram_action]
  change LocalSynthesis.ket b (fun j => !(x j)) = LocalSynthesis.ket (!b) x
  have flip : (fun j => !(x j)) = LocalSynthesis.label (!(x 0)) := by
    funext j
    exact congrArg Bool.not (congrFun hx j)
  rw [flip,LocalSynthesis.ket_eval]
  have e := LocalSynthesis.ket_eval (!b) (x 0)
  rw [← hx] at e
  rw [e]
  cases b <;> cases x 0 <;> rfl

theorem idealPhasePair_zero (θ : ℝ) :
    idealPhasePairOperator (phaseBasis θ) (LocalSynthesis.ket false) =
      Complex.exp ((θ : ℂ)*Complex.I) • LocalSynthesis.ket false := by
  let V := (phaseBasis θ).toLinearIsometry.toContinuousLinearMap
  let X := (Manuscript.nativeIsometry refFlipProgram).toContinuousLinearMap
  have adj : ContinuousLinearMap.adjoint V (LocalSynthesis.ket false) = LocalSynthesis.ket false := by
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪phaseBasis θ x, LocalSynthesis.ket false⟫_ℂ = _
    have fix : phaseBasis θ (LocalSynthesis.ket false) = LocalSynthesis.ket false := by
      simpa using phaseBasis_ket θ false
    calc
      _ = ⟪phaseBasis θ x, phaseBasis θ (LocalSynthesis.ket false)⟫_ℂ := by rw [fix]
      _ = _ := (phaseBasis θ).inner_map_map _ _
  have f₀ : X (LocalSynthesis.ket false) = LocalSynthesis.ket true := refFlip_ket false
  have f₁ : X (LocalSynthesis.ket true) = LocalSynthesis.ket false := refFlip_ket true
  have v₁ : V (LocalSynthesis.ket true) =
      Complex.exp ((θ : ℂ)*Complex.I) • LocalSynthesis.ket true := phaseBasis_ket θ true
  change ContinuousLinearMap.adjoint V (X (V (X (LocalSynthesis.ket false)))) = _
  rw [f₀,v₁,map_smul,f₁,map_smul,adj]

/-- The projected native phase-pair amplitude approximates the
absolute ideal phase to twice the projective basis-change tolerance. -/
theorem phasePair_zero_amplitude (v : Program Bit) (θ ε : ℝ)
    (h : ‖phasePairOperator v-idealPhasePairOperator (phaseBasis θ)‖ ≤ 2*ε) :
    ‖⟪LocalSynthesis.ket false,phasePairOperator v (LocalSynthesis.ket false)⟫_ℂ -
      Complex.exp ((θ : ℂ)*Complex.I)‖ ≤ 2*ε := by
  let x := LocalSynthesis.ket false
  let D := phasePairOperator v-idealPhasePairOperator (phaseBasis θ)
  have nx : ‖x‖ = 1 := LocalSynthesis.ket_norm false
  have eval : ⟪x,idealPhasePairOperator (phaseBasis θ) x⟫_ℂ =
      Complex.exp ((θ : ℂ)*Complex.I) := by
    change ⟪x,idealPhasePairOperator (phaseBasis θ) (LocalSynthesis.ket false)⟫_ℂ = _
    rw [idealPhasePair_zero,inner_smul_right]
    change _ * ⟪x,x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K,nx]
    simp
  change ‖⟪x,phasePairOperator v x⟫_ℂ - _‖ ≤ _
  rw [← eval,← inner_sub_right]
  change ‖⟪x,D x⟫_ℂ‖ ≤ _
  have b := norm_inner_le_norm (𝕜 := ℂ) x (D x)
  rw [nx,one_mul] at b
  exact b.trans ((D.le_opNorm x).trans (by rw [nx,mul_one]; exact h))

/-- Instantiate the supplied one-qubit synthesis certificate for a
specific controlled phase. The active zero-reference amplitude has
absolute error at most twice the requested tolerance. -/
theorem native_guarded_angle (sk : SolovayKitaevOne) (θ ε : ℝ)
    (hp : 0 < ε) (hs : ε < 1) :
    ∃ (v : Program Bit) (r : Program (((Bit ⊕ Bit) ⊕ Bit) ⊕ Bit)),
      FanoutExpansion.OrdinaryProgram v ∧
      (v.map fun l => l.gates.length).sum ≤ sk.scale*(Manuscript.synthesisPrecision ε+1)^sk.exponent ∧
      depth r ≤ 5*depth v+22 ∧
      (∀ ψ, run r (cleanInput ψ) =
        cleanInput (ControlledPauliBlock.controlledMap (dataGuard (phasePairMap v)) ψ)) ∧
      ‖⟪LocalSynthesis.ket false,phasePairOperator v (LocalSynthesis.ket false)⟫_ℂ -
        Complex.exp ((θ : ℂ)*Complex.I)‖ ≤ 2*ε := by
  obtain ⟨v,r,ordinary,size,d,act,error⟩ := native_phase_pair_approx sk (phaseBasis θ) ε hp hs
  exact ⟨v,r,ordinary,size,d,act,phasePair_zero_amplitude v θ ε error⟩

/-- A projective basis change may be accurate only on an embedded
clean subspace. The paired phase action still has twice the error
budget, since X preserves that subspace and its inverse comparison
uses the same clean input bound. -/
theorem clean_subspace_phase_pair_error {H K : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (J : H →ₗᵢ[ℂ] K) (U X : H ≃ₗᵢ[ℂ] H) (V Y : K ≃ₗᵢ[ℂ] K)
    (z : ℂ) (ε : ℝ)
    (preserve : ∀ ψ, Y (J ψ) = J (X ψ))
    (close : ∀ ψ, ‖V (J ψ) - z • J (U ψ)‖ ≤ ε * ‖ψ‖)
    (ψ : H) :
    ‖V.symm (Y (V (Y (J ψ)))) - J (U.symm (X (U (X ψ))))‖ ≤ 2*ε*‖ψ‖ := by
  let a := X ψ
  let b := X (U a)
  let c := U.symm b
  have na : ‖a‖ = ‖ψ‖ := X.norm_map ψ
  have nc : ‖c‖ = ‖ψ‖ := by simp [c,b,a]
  have first : ‖V.symm (Y (V (J a))) - V.symm (z • J b)‖ ≤ ε * ‖ψ‖ := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    have eq : z • J b = Y (z • J (U a)) := by
      rw [map_smul,preserve]
    rw [eq,← map_sub,LinearIsometryEquiv.norm_map]
    simpa only [na] using close a
  have second : ‖V.symm (z • J b) - J c‖ ≤ ε * ‖ψ‖ := by
    have e := close c
    have Uc : U c = b := U.apply_symm_apply b
    rw [Uc,nc] at e
    have eq : ‖V.symm (z • J b) - J c‖ = ‖V (J c) - z • J b‖ := by
      calc
        _ = ‖V (V.symm (z • J b) - J c)‖ := (V.norm_map _).symm
        _ = _ := by rw [map_sub,V.apply_symm_apply,norm_sub_rev]
    rw [eq]
    exact e
  rw [preserve]
  change ‖V.symm (Y (V (J a))) - J c‖ ≤ _
  calc
    _ ≤ ‖V.symm (Y (V (J a))) - V.symm (z • J b)‖ + ‖V.symm (z • J b) - J c‖ := by
      calc
        _ = ‖(V.symm (Y (V (J a))) - V.symm (z • J b)) +
            (V.symm (z • J b) - J c)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

end
end DepthReduction.Exact.SmallRegister.CleanMixedClock
