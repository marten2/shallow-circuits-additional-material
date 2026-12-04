module

public import DepthReduction.GeneralClifford
public import DepthReduction.Efficient.FastLinearTransport
public import DepthReduction.Efficient.FastCliffordPhase

/-! # A 36-clock preparation of a Clifford state

The two Hadamard-free factors move the state into the other data bank and
then back. Their phases are applied where the output lives. On an initial
zero word, the Pauli's Z component is a single scalar.
-/

@[expose] public section

namespace DepthReduction.Efficient.FastCliffordState
open Circuit LinearNetwork FastLinearTransport

private theorem clock_append {A : Type} [DecidableEq A] (p q : Program A) :
    depth (p ++ q) = depth p + depth q := List.length_append

section Composition
variable {L U V : Type} [DecidableEq L] [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]

omit [DecidableEq L] [DecidableEq U] [DecidableEq V] in
private theorem swap_input (φ : Ket L) :
    relabel (swapWork (A := U) (B := V)) (cleanInput φ) = cleanInput φ := by
  funext x
  change (if ∀ i : U ⊕ V, x (.inr i.swap) = false then φ (x ∘ Sum.inl) else 0) =
    (if ∀ i : V ⊕ U, x (.inr i) = false then φ (x ∘ Sum.inl) else 0)
  have zero : (∀ i : U ⊕ V, x (.inr i.swap) = false) ↔ ∀ i : V ⊕ U, x (.inr i) = false :=
    ⟨fun h i => by simpa using h i.swap,fun h i => h i.swap⟩
  simp only [zero]

private theorem padded (p : Program (L ⊕ U)) (ψ φ : Ket L)
    (hp : run p (cleanInput ψ) = cleanInput φ) :
    run (appendWork (B := V) p) (cleanInput ψ) = cleanInput φ := by
  rw [appendWork,← nested_input (A := U) (B := V) ψ,rename_run,clean_tensor (A := V),
    parallel_run,hp,run_nil,← clean_tensor (A := V),nested_input]

private theorem joined (p : Program (L ⊕ U)) (q : Program (L ⊕ V))
    (ψ φ χ : Ket L) (hp : run p (cleanInput ψ) = cleanInput φ)
    (hq : run q (cleanInput φ) = cleanInput χ) :
    run (onSharedData p q) (cleanInput ψ) = cleanInput χ := by
  rw [onSharedData,run_append,padded _ _ _ hp,← swap_input (U := V) (V := U) φ,rename_run,
    padded _ _ _ hq,swap_input]

end Composition

section Factors

variable {A : Type} [DecidableEq A] [Fintype A]

abbrev FactorWork (p : Program A) :=
  FastLinearTransport.Work (layerMap (p.flatMap Layer.gates)) ⊕ FastCliffordPhase.Work A

noncomputable instance factorEq (p : Program A) : DecidableEq (FactorWork p) := by
  unfold FactorWork
  infer_instance

noncomputable instance factorFinite (p : Program A) : Fintype (FactorWork p) := by
  unfold FactorWork
  infer_instance

private theorem ports_width (F : Map A) : Fintype.card (FastLinearTransport.Ports F) ≤ (Fintype.card A)^2 := by
  change Fintype.card (Σ i : A, Fin ((LinearWriteFast.linearTerms (rows F i)).length)) ≤ _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : A, Fintype.card A := Finset.sum_le_sum fun i _ =>
      (List.length_filterMap_le _ _).trans (rows_length F i)
    _ = _ := by simp [pow_two]

theorem factor_work_width (p : Program A) :
    Fintype.card (FactorWork p) ≤ 3*Fintype.card A + 11*(Fintype.card A)^2 := by
  let f := layerMap (p.flatMap Layer.gates)
  have left := ports_width f.symm
  have right := ports_width f
  have phase : Fintype.card (FastCliffordPhase.Work A) =
      3*Fintype.card A + 9*(Fintype.card A)^2 := by
    simp [FastCliffordPhase.Work,FastCliffordPhase.Edge,FastCliffordPhase.Single]
    ring
  change Fintype.card ((FastLinearTransport.Ports f.symm ⊕ FastLinearTransport.Ports f) ⊕
    FastCliffordPhase.Work A) ≤ _
  rw [Fintype.card_sum,Fintype.card_sum,phase]
  omega

omit [DecidableEq A] in
private theorem right_tensor (ψ : Ket A) :
    rightInput ψ = tensor (NativeBank.basis (fun _ : A => false)) ψ := by
  rw [rightInput,clean_tensor]
  funext x
  change ψ (x ∘ Sum.inr) * NativeBank.basis (fun _ : A => false) (x ∘ Sum.inl) =
    NativeBank.basis (fun _ : A => false) (x ∘ Sum.inl) * ψ (x ∘ Sum.inr)
  exact mul_comm ..

variable {W : Type} [DecidableEq W] [Fintype W]

noncomputable def onRight (p : Program (A ⊕ W)) : Program ((A ⊕ A) ⊕ W) :=
  (parallel ([] : Program A) p).map (Layer.rename (Equiv.sumAssoc A A W).symm.toEmbedding)

private theorem on_right (p : Program (A ⊕ W)) (ψ φ : Ket A)
    (hp : run p (cleanInput ψ) = cleanInput φ) :
    run (onRight p) (cleanInput (rightInput ψ)) = cleanInput (rightInput φ) := by
  let e := (Equiv.sumAssoc A A W).symm
  let zero := NativeBank.basis (fun _ : A => false)
  have arrange (χ : Ket A) :
      relabel e (tensor zero (cleanInput χ)) = cleanInput (rightInput χ) := by
    rw [right_tensor,clean_tensor,clean_tensor]
    funext x
    change zero (fun j => x (.inl (.inl j))) *
        (χ (fun j => x (.inl (.inr j))) * NativeBank.basis (fun _ : W => false) (x ∘ Sum.inr)) =
      (zero (fun j => x (.inl (.inl j))) * χ (fun j => x (.inl (.inr j)))) *
        NativeBank.basis (fun _ : W => false) (x ∘ Sum.inr)
    exact (mul_assoc ..).symm
  rw [onRight,← arrange ψ,rename_run,parallel_run,run_nil,hp,arrange]

omit [Fintype A] [Fintype W] in
private theorem on_right_depth (p : Program (A ⊕ W)) : depth (onRight p) = depth p := by
  change (List.map _ _).length = _
  rw [List.length_map]
  change depth (parallel ([] : Program A) p) = depth p
  rw [parallel_depth]
  exact zero_max _

noncomputable def factor (p : Program A) : Program ((A ⊕ A) ⊕ FactorWork p) :=
  let gs := p.flatMap Layer.gates
  onSharedData (transport (layerMap gs))
    (onRight (FastCliffordPhase.compile (ExteriorClifford.words gs)))

theorem factor_depth (p : Program A) : depth (factor p) = 15 := by
  rw [factor,onSharedData_depth,transport_depth,on_right_depth,FastCliffordPhase.compile_depth]

theorem normalized (p : Program A)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, ExteriorClifford.allowed g) (ψ : Ket A) :
    (fun x => ExteriorClifford.value (ExteriorClifford.words (p.flatMap Layer.gates)) x *
      ψ (backward (layerMap (p.flatMap Layer.gates)) x)) = run p ψ := by
  have h := ExteriorClifford.exact_action p hp ψ
  rw [ExteriorClifford.compile,onSharedData_exact _ _ _ _ (LinearNetwork.exact_action _)
    (PhaseLayer.exact_action _ _)] at h
  funext x
  have eq := congrFun h (Sum.elim x (fun _ : ExteriorClifford.Work p => false))
  simpa [cleanInput,Function.comp_apply,ExteriorClifford.table_factor] using eq

theorem factor_exact (p : Program A)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, ExteriorClifford.allowed g) (ψ : Ket A) :
    run (factor p) (cleanInput (cleanInput ψ)) = cleanInput (rightInput (run p ψ)) := by
  let gs := p.flatMap Layer.gates
  let F := layerMap gs
  let ws := ExteriorClifford.words gs
  have act := joined (transport F) (onRight (FastCliffordPhase.compile ws))
    (cleanInput ψ) (rightInput (ψ ∘ backward F))
    (rightInput (fun x => ExteriorClifford.value ws x * ψ (backward F x)))
    (transport_action F ψ) (on_right _ _ _ (FastCliffordPhase.exact_action ws _))
  change run (onSharedData (transport F) (onRight (FastCliffordPhase.compile ws))) _ = _
  rw [act,normalized p hp ψ]

noncomputable def reverseFactor (p : Program A) : Program ((A ⊕ A) ⊕ FactorWork p) :=
  (factor p).map (Layer.rename (FastLinearTransport.swap A (FactorWork p)).toEmbedding)

theorem reverse_factor_depth (p : Program A) : depth (reverseFactor p) = 15 := by
  simpa [reverseFactor,depth] using factor_depth p

omit [DecidableEq A] [DecidableEq W] in
private theorem swap_right (ψ : Ket A) :
    relabel (FastLinearTransport.swap A W) (cleanInput (rightInput ψ)) =
      cleanInput (cleanInput ψ) := by
  funext x
  simp [FastLinearTransport.swap,rightInput,relabel,cleanInput,Function.comp_def]

theorem reverse_factor_exact (p : Program A)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, ExteriorClifford.allowed g) (ψ : Ket A) :
    run (reverseFactor p) (cleanInput (rightInput ψ)) = cleanInput (cleanInput (run p ψ)) := by
  have s : relabel (FastLinearTransport.swap A (FactorWork p)) (cleanInput (cleanInput ψ)) =
      cleanInput (rightInput ψ) := rfl
  rw [reverseFactor,← s,rename_run,factor_exact p hp,swap_right]

end Factors

section Clifford

open CliffordFactor GeneralClifford PauliRigidity

private theorem serial_ok {gs : List (Gate (Fin n))} (h : ∀ g ∈ gs, ExteriorClifford.allowed g) :
    ∀ l ∈ serial gs, ∀ g ∈ l.gates, ExteriorClifford.allowed g := by
  intro l hl g hg
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
  exact List.mem_singleton.mp hg ▸ h q hq

noncomputable def firstH (F : Factors n) : Program (Fin n ⊕ Fin n) :=
  parallel [hadamardLayer F.first] []

noncomputable def secondH (n : ℕ) : Program (Fin n ⊕ Fin n) :=
  parallel [] [hadamardLayer (fun _ : Fin n => true)]

abbrev FactorsWork (F : Factors n) := FactorWork (serial F.a) ⊕ FactorWork (serial F.b)

noncomputable instance factorsEq (F : Factors n) : DecidableEq (FactorsWork F) := by
  unfold FactorsWork
  infer_instance

noncomputable instance factorsFinite (F : Factors n) : Fintype (FactorsWork F) := by
  unfold FactorsWork
  infer_instance

noncomputable def firstFactor (F : Factors n) :
    Program ((Fin n ⊕ Fin n) ⊕ FactorWork (serial F.a)) :=
  parallel (firstH F) [] ++ factor (serial F.a) ++ parallel (secondH n) []

noncomputable def factors (F : Factors n) : Program (Fin n ⊕ (Fin n ⊕ FactorsWork F)) :=
  (onSharedData (firstFactor F) (reverseFactor (serial F.b))).map
    (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

private theorem first_factor (F : Factors n) (ψ : Ket (Fin n)) :
    run (firstFactor F) (cleanInput (cleanInput ψ)) =
      cleanInput (rightInput (run [hadamardLayer (fun _ : Fin n => true)]
        (run (serial F.a) (run [hadamardLayer F.first] ψ)))) := by
  rw [firstFactor,run_append,run_append,logical_action,firstH,logical_action,
    factor_exact _ (serial_ok F.aOK),logical_action,secondH,right_tensor,parallel_run,run_nil]
  rw [← right_tensor]

theorem factors_exact (F : Factors n) (ψ : Ket (Fin n)) :
    run (factors F) (cleanInput ψ) = cleanInput (sweep F.gates ψ) := by
  let χ := run [hadamardLayer (fun _ : Fin n => true)]
    (run (serial F.a) (run [hadamardLayer F.first] ψ))
  rw [factors,← nested_input (A := Fin n) (B := FactorsWork F) ψ,rename_run,
    joined _ _ (cleanInput ψ) (rightInput χ) (cleanInput (run (serial F.b) χ))
      (first_factor F ψ) (reverse_factor_exact _ (serial_ok F.bOK) χ),nested_input]
  simp only [Factors.gates,sweep_append,run_singleton,run_serial,χ]

theorem factors_depth (F : Factors n) : depth (factors F) = 32 := by
  have l : depth (firstFactor F) = 17 := by
    rw [firstFactor,clock_append,clock_append,parallel_depth,parallel_depth,factor_depth]
    have a : depth (firstH F) = 1 := rfl
    have b : depth (secondH n) = 1 := rfl
    change max (depth (firstH F)) 0 + 15 + max (depth (secondH n)) 0 = 17
    simp [a,b]
  change (List.map _ _).length = _
  rw [List.length_map,← depth,onSharedData_depth,l,reverse_factor_depth]

def flip (x : Bits n) : Program (Fin n) :=
  [NativePauli.gates .H x,NativePauli.gates .S x,NativePauli.gates .S x,NativePauli.gates .H x]

theorem flip_depth (x : Bits n) : depth (flip x) = 4 := rfl

private theorem flip_exact (a : Bits n) (ψ : Ket (Fin n)) :
    run (flip a) ψ = pauli a (fun _ => false) ψ := by
  rw [← NativePauli.exact_action]
  simp [flip,NativePauli.program,NativePauli.gates,run_cons,sweep_nil]

noncomputable abbrev Work (p : Program (Fin n)) (hp : IsClifford p) :=
  Fin n ⊕ FactorsWork (synthesize p hp).factors

noncomputable instance workEq (p : Program (Fin n)) (hp : IsClifford p) :
    DecidableEq (Work p hp) := by
  unfold Work
  infer_instance

noncomputable instance workFinite (p : Program (Fin n)) (hp : IsClifford p) :
    Fintype (Work p hp) := by
  unfold Work
  infer_instance

noncomputable def compile (p : Program (Fin n)) (hp : IsClifford p) :
    Program (Fin n ⊕ Work p hp) :=
  let s := synthesize p hp
  parallel (flip s.x) [] ++ factors s.factors

theorem compile_depth (p : Program (Fin n)) (hp : IsClifford p) :
    depth (compile p hp) = 36 := by
  rw [compile,clock_append,parallel_depth,flip_depth,factors_depth]
  change max 4 0 + 32 = 36
  decide

private theorem pauli_zero (a b : Bits n) :
    pauli a (fun _ => false) (NativeBank.basis (fun _ : Fin n => false)) =
      weight b a • pauli a b (NativeBank.basis (fun _ : Fin n => false)) := by
  classical
  funext x
  have test : shift a x = (fun _ => false) ↔ x = a := by
    simp [shift,funext_iff]
  have square : weight b a * weight b a = (1 : ℂ) := by
    rw [weight,← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    cases b i <;> cases a i <;> norm_num [Slots.phase]
  simp only [pauli,NativeBank.basis,test,Pi.smul_apply,smul_eq_mul]
  by_cases h : x = a
  · simpa [h,weight,Slots.phase] using square.symm
  · simp [h]

private theorem phase_norm (a b : Bits n) : ‖weight b a‖ = 1 := by
  rw [weight,norm_prod]
  apply Finset.prod_eq_one
  intro i _
  cases b i <;> cases a i <;> simp [Slots.phase]

theorem compile_exact (p : Program (Fin n)) (hp : IsClifford p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      run (compile p hp) (cleanInput (NativeBank.basis (fun _ : Fin n => false))) =
        c • cleanInput (run p (NativeBank.basis (fun _ : Fin n => false))) := by
  let s := synthesize p hp
  let ζ := weight s.z s.x
  refine ⟨ζ * s.phase,by rw [norm_mul,phase_norm,s.unit_phase,one_mul],?_⟩
  rw [compile,run_append,logical_action,flip_exact,factors_exact,pauli_zero s.x s.z]
  rw [← run_serial,← linearRun_apply,map_smul,linearRun_apply,run_serial,s.corrected,smul_smul]
  funext x
  by_cases h : ∀ i, x (.inr i) = false
  · simp only [cleanInput,ite_eq_left h,Pi.smul_apply,smul_eq_mul,ζ]
  · simp only [cleanInput,ite_eq_right h,Pi.smul_apply,smul_eq_mul,mul_zero]

variable {Q : Type} [DecidableEq Q] [Fintype Q]

noncomputable abbrev WorkW (p : Program Q) (hp : IsClifford p) :=
  Work (numbered p) (numbered_clifford hp)

noncomputable instance workWEq (p : Program Q) (hp : IsClifford p) :
    DecidableEq (WorkW p hp) := by
  unfold WorkW
  infer_instance

noncomputable instance workWFinite (p : Program Q) (hp : IsClifford p) :
    Fintype (WorkW p hp) := by
  unfold WorkW
  infer_instance

noncomputable def compileW (p : Program Q) (hp : IsClifford p) : Program (Q ⊕ WorkW p hp) :=
  let e := Equiv.sumCongr (Fintype.equivFin Q).symm (Equiv.refl (WorkW p hp))
  (compile (numbered p) (numbered_clifford hp)).map (Layer.rename e.toEmbedding)

theorem compileW_depth (p : Program Q) (hp : IsClifford p) : depth (compileW p hp) = 36 := by
  simpa [compileW,depth] using compile_depth (numbered p) (numbered_clifford hp)

theorem compileW_work_width (p : Program Q) (hp : IsClifford p) :
    Fintype.card (WorkW p hp) ≤ 7*Fintype.card Q + 22*(Fintype.card Q)^2 := by
  let F := (synthesize (numbered p) (numbered_clifford hp)).factors
  have ha := factor_work_width (serial F.a)
  have hb := factor_work_width (serial F.b)
  change Fintype.card (Fin (Fintype.card Q) ⊕
    (FactorWork (serial F.a) ⊕ FactorWork (serial F.b))) ≤ _
  simp only [Fintype.card_sum,Fintype.card_fin] at ha hb ⊢
  omega

/-- Prepare the zero-input Clifford output on its original wire labels. -/
theorem compileW_exact (p : Program Q) (hp : IsClifford p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      run (compileW p hp) (cleanInput (NativeBank.basis (fun _ : Q => false))) =
        c • cleanInput (run p (NativeBank.basis (fun _ : Q => false))) := by
  let e := Fintype.equivFin Q
  let layout := Equiv.sumCongr e.symm (Equiv.refl (WorkW p hp))
  let zero := NativeBank.basis (fun _ : Q => false)
  have back (ψ : Ket Q) :
      relabel layout (cleanInput (relabel e ψ)) = cleanInput ψ := by
    funext x
    simp [layout,relabel,cleanInput,Function.comp_def]
  have basis_eq : relabel e zero = NativeBank.basis (fun _ => false) := by
    classical
    funext x
    have test : x ∘ e = (fun _ : Q => false) ↔ x = fun _ => false := by
      constructor
      · intro h
        funext j
        obtain ⟨i,rfl⟩ := e.surjective j
        exact congrFun h i
      · rintro rfl
        rfl
    simp only [relabel,zero,NativeBank.basis,test]
    split <;> rfl
  have ren : run (numbered p) (relabel e zero) = relabel e (run p zero) := rename_run ..
  obtain ⟨c,cn,act⟩ := compile_exact (numbered p) (numbered_clifford hp)
  refine ⟨c,cn,?_⟩
  change run (List.map (Layer.rename layout.toEmbedding) _) (cleanInput zero) = _
  rw [← back zero,rename_run,basis_eq,act,← basis_eq,ren]
  funext x
  exact congrArg (c * ·) (congrFun (back (run p zero)) x)

end Clifford
end DepthReduction.Efficient.FastCliffordState
