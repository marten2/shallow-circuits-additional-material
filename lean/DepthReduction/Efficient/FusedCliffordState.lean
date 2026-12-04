module

public import DepthReduction.Efficient.FastCliffordState

/-! # Shared parity and linear write clocks for Clifford state preparation -/

@[expose] public section

namespace DepthReduction.Efficient.FusedCliffordState

open Circuit NativeBank ExteriorClifford LinearNetwork ResourceEncoding

noncomputable section

abbrev PhaseWork (A : Type) := FastCliffordPhase.Work A

section Write

variable {A B E : Type} [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [Fintype A] [Fintype B] [Fintype E]

abbrev WriteWork (A E : Type) := E ⊕ PhaseWork A

def writeLayout (A B E : Type) : (A ⊕ PhaseWork A) ⊕ (B ⊕ E) ≃ (A ⊕ B) ⊕ WriteWork A E where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr q) => .inr (.inr q)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr e) => .inr (.inl e)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl e) => .inr (.inr e)
    | .inr (.inr q) => .inl (.inr q)
  left_inv x := by rcases x with (a | q) | (b | e) <;> rfl
  right_inv x := by rcases x with (a | b) | (e | q) <;> rfl

def writeSource (source : E → A) (ws : List (Word A)) : WriteWork A E → Option (A ⊕ B)
  | .inl e => some (.inl (source e))
  | .inr q => (FastCliffordPhase.initialPort ws q).map Sum.inl

def writeMiddle (target : E → B) : Program ((A ⊕ B) ⊕ WriteWork A E) :=
  (parallel (FastCliffordPhase.middle A) (LinearWriteFast.fanin target)).map
    (Layer.rename (writeLayout A B E).toEmbedding)

/-- Copy the shared source once, apply the diagonal phase and the linear
write in parallel, then clear the copies in one layer. -/
def writeWithPhase (source : E → A) (target : E → B) (ws : List (Word A)) :
    Program ((A ⊕ B) ⊕ WriteWork A E) :=
  let load := Scatter.layer (writeSource (B := B) source ws)
  [load] ++ writeMiddle target ++ [load]

theorem write_with_phase_depth (source : E → A) (target : E → B) (ws : List (Word A)) :
    depth (writeWithPhase source target ws) = 5 := by
  unfold writeWithPhase writeMiddle
  simp only [depth, List.length_append, List.length_cons, List.length_nil, List.length_map]
  change 1 + depth (parallel (FastCliffordPhase.middle A) (LinearWriteFast.fanin target)) + 1 = 5
  rw [parallel_depth, LinearWriteFast.fanin_depth]
  rfl

private theorem parallel_phase_write (target : E → B) (ψ : Ket ((A ⊕ PhaseWork A) ⊕ (B ⊕ E)))
    (x : A ⊕ PhaseWork A → Bool) (y : B ⊕ E → Bool) :
    run (parallel (FastCliffordPhase.middle A) (LinearWriteFast.fanin target)) ψ (Sum.elim x y) =
      FastCliffordPhase.portPhase x * ψ (Sum.elim x (LinearWriteFast.faninWord target y)) := by
  classical
  have split : ψ = ∑ z : B ⊕ E → Bool, tensor (Spectator.slice ψ z) (basis z) := by
    funext v
    have recover : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    simp [Finset.sum_apply, tensor, basis, Spectator.slice, mul_ite, recover]
  conv_lhs => rw [← linearRun_apply, split, map_sum]
  simp only [Finset.sum_apply, linearRun_apply, parallel_run, tensor, FastCliffordPhase.middle_action,
    LinearWriteFast.fanin_action, basis, Spectator.slice, mul_ite, mul_one, mul_zero]
  change (∑ z : B ⊕ E → Bool, if LinearWriteFast.faninWord target y = z then
    FastCliffordPhase.portPhase x * ψ (Sum.elim x z) else 0) = _
  rw [Finset.sum_eq_single (LinearWriteFast.faninWord target y)]
  · simp
  · intro z _ different
    simp [Ne.symm different]
  · simp

private def phaseView (x : (A ⊕ B) ⊕ WriteWork A E → Bool) : A ⊕ PhaseWork A → Bool :=
  Sum.elim (fun a => x (.inl (.inl a))) (fun q => x (.inr (.inr q)))

private def afterWrite (target : E → B) (x : (A ⊕ B) ⊕ WriteWork A E → Bool) :
    (A ⊕ B) ⊕ WriteWork A E → Bool :=
  Sum.elim (Sum.elim (fun a => x (.inl (.inl a)))
    (fun b => xor (x (.inl (.inr b))) (LinearWriteFast.parityAt target (fun e => x (.inr (.inl e))) b)))
    (x ∘ Sum.inr)

private theorem write_middle_action (target : E → B) (ψ : Ket ((A ⊕ B) ⊕ WriteWork A E))
    (x : (A ⊕ B) ⊕ WriteWork A E → Bool) :
    run (writeMiddle target) ψ x = FastCliffordPhase.portPhase (phaseView x) * ψ (afterWrite target x) := by
  let e := writeLayout A B E
  let φ := relabel e.symm ψ
  have rel : relabel e φ = ψ := by
    funext v
    simp [φ, relabel, Function.comp_def]
  let y : B ⊕ E → Bool := Sum.elim (fun b => x (.inl (.inr b))) (fun q => x (.inr (.inl q)))
  have xWord : x ∘ e = Sum.elim (phaseView x) y := by
    funext q
    rcases q with (a | b) | (a | b) <;> rfl
  have writeWord : Sum.elim (phaseView x) (LinearWriteFast.faninWord target y) ∘ e.symm = afterWrite target x := by
    funext q
    rcases q with (a | b) | (a | b) <;> rfl
  change run ((parallel _ _).map (Layer.rename e.toEmbedding)) ψ x = _
  rw [← rel, rename_run]
  change run (parallel (FastCliffordPhase.middle A) (LinearWriteFast.fanin target)) φ (x ∘ e) = _
  rw [xWord, parallel_phase_write]
  change _ * ψ (Sum.elim (phaseView x) (LinearWriteFast.faninWord target y) ∘ e.symm) = _
  rw [writeWord, rel]

/-- The shared copy is returned to zero on arbitrary dirty destination
inputs, while the diagonal phase acts only on the source. -/
theorem write_with_phase_exact (source : E → A) (target : E → B) (ws : List (Word A)) (ψ : Ket (A ⊕ B)) :
    run (writeWithPhase source target ws) (cleanInput ψ) =
      cleanInput (fun x => value ws (x ∘ Sum.inl) * ψ (LinearWriteFast.writeWord source target x)) := by
  let src := writeSource (B := B) source ws
  unfold writeWithPhase
  simp only [run_append, run_singleton]
  funext x
  rw [Scatter.layer_act, write_middle_action, Scatter.layer_act]
  let p := Scatter.copyWord src x
  let z := Scatter.copyWord src (afterWrite target p)
  change FastCliffordPhase.portPhase (phaseView p) * cleanInput ψ z = _
  have phaseCopies : phaseView p = Scatter.copyWord (FastCliffordPhase.initialPort ws) (phaseView x) := by
    funext q
    cases q with
    | inl a => rfl
    | inr q =>
      cases hq : FastCliffordPhase.initialPort ws q <;>
        simp [p, src, phaseView, Scatter.copyWord, writeSource, hq, Function.comp_def]
  have ports (q : WriteWork A E) : z (.inr q) = x (.inr q) := by
    cases q with
    | inl q => simp [z, p, src, Scatter.copyWord, afterWrite, writeSource, Function.comp_def]
    | inr q =>
      cases hq : FastCliffordPhase.initialPort ws q <;>
        simp [z, p, src, Scatter.copyWord, afterWrite, writeSource, hq, Function.comp_def]
  by_cases h : ∀ j : WriteWork A E, x (.inr j) = false
  · have clear : ∀ q : PhaseWork A, phaseView x (.inr q) = false := fun q => h (.inr q)
    have data : z ∘ Sum.inl = LinearWriteFast.writeWord source target (x ∘ Sum.inl) := by
      funext q
      cases q with
      | inl a => rfl
      | inr b =>
        simp [z, p, src, afterWrite, Scatter.copyWord, writeSource, LinearWriteFast.writeWord,
          Function.comp_def, h]
    rw [phaseCopies, FastCliffordPhase.loaded_phase _ _ clear]
    simp only [cleanInput, ports, ite_eq_left h, data]
    rfl
  · simp only [cleanInput, ports, ite_eq_right h, mul_zero]

end Write

section Factors

open FastLinearTransport

variable {A : Type} [DecidableEq A] [Fintype A]

def rightWriteWithPhase (F : Map A) (ws : List (Word A)) :
    Program ((A ⊕ A) ⊕ WriteWork A (Ports F)) :=
  (writeWithPhase (fun e : Ports F => (sources F e.1).get e.2) Sigma.fst ws).map
    (Layer.rename (swap A (WriteWork A (Ports F))).toEmbedding)

omit [DecidableEq A] [Fintype A] in
private theorem swap_clean {W : Type} [Fintype W] (ψ : Ket (A ⊕ A)) :
    relabel (swap A W) (cleanInput ψ) = cleanInput (relabel (Equiv.sumComm A A) ψ) := rfl

private theorem right_write_with_phase (F : Map A) (ws : List (Word A)) (ψ : Ket (A ⊕ A)) :
    run (rightWriteWithPhase F ws) (cleanInput ψ) =
      cleanInput (fun x => value ws (x ∘ Sum.inr) * ψ (rightMove (backward F) x)) := by
  let φ := relabel (Equiv.sumComm A A) ψ
  have recover : relabel (swap A (WriteWork A (Ports F))) (cleanInput φ) = cleanInput ψ := by
    rw [swap_clean]
    apply congrArg cleanInput
    funext x
    simp [φ, relabel, Function.comp_def]
  have source (x : A ⊕ A → Bool) :
      LinearWriteFast.writeWord (fun e : Ports F => (sources F e.1).get e.2) Sigma.fst x =
        leftMove (backward F) x := by
    funext q
    rcases q with a | b
    · rfl
    · simp only [LinearWriteFast.writeWord, leftMove, Sum.elim_inr]
      congr 1
      change LinearWriteFast.parityAt Sigma.fst
        (fun e : Ports F => (x ∘ Sum.inl) ((sources F e.1).get e.2)) b = _
      rw [LinearWriteFast.parityAt_rows (sources F) (x ∘ Sum.inl) b]
      have row (t : List A) (ht : t ∈ rows F b) : t.length = 1 := by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
        rfl
      rw [← congrFun (row_values F (x ∘ Sum.inl)) b]
      exact LinearWriteFast.eval_linearTerms _ _ row
  rw [rightWriteWithPhase, ← recover, rename_run, write_with_phase_exact, swap_clean]
  apply congrArg cleanInput
  funext x
  change value ws ((x ∘ (Equiv.sumComm A A)) ∘ Sum.inl) *
    φ (LinearWriteFast.writeWord (fun e : Ports F => (sources F e.1).get e.2) Sigma.fst
      (x ∘ (Equiv.sumComm A A))) = _
  rw [source]
  congr 1
  apply congrArg ψ
  funext j
  cases j <;> rfl

abbrev FactorWork (p : Program A) :=
  let F := layerMap (p.flatMap Layer.gates)
  Ports F.symm ⊕ WriteWork A (Ports F)

instance factorEq (p : Program A) : DecidableEq (FactorWork p) := by
  unfold FactorWork
  infer_instance

instance factorFinite (p : Program A) : Fintype (FactorWork p) := by
  unfold FactorWork
  infer_instance

def factor (p : Program A) : Program ((A ⊕ A) ⊕ FactorWork p) :=
  let gs := p.flatMap Layer.gates
  let F := layerMap gs
  onSharedData (leftWrite F.symm) (rightWriteWithPhase F (words gs))

theorem factor_depth (p : Program A) : depth (factor p) = 10 := by
  unfold factor
  rw [onSharedData_depth, show ∀ F : Map A, depth (leftWrite F) = 5 from
    fun F => LinearWriteFast.rows_depth (sources F)]
  let F := layerMap (p.flatMap Layer.gates)
  have hd : depth (rightWriteWithPhase F (words (p.flatMap Layer.gates))) = 5 := by
    simpa [rightWriteWithPhase, depth] using write_with_phase_depth
      (fun e : Ports F => (sources F e.1).get e.2) Sigma.fst (words (p.flatMap Layer.gates))
  change 5 + depth (rightWriteWithPhase F (words (p.flatMap Layer.gates))) = 10
  rw [hd]

private theorem transport_word (F : Map A) (ψ : Ket A) (x : A ⊕ A → Bool) :
    cleanInput ψ (leftMove (backward F.symm) (rightMove (backward F) x)) =
      rightInput (ψ ∘ backward F) x := by
  have h := transport_action F ψ
  rw [transport, onSharedData_exact _ _ _ _ (left_write F.symm) (right_write F)] at h
  simpa [cleanInput, Function.comp_def] using congrFun h (Sum.elim x (fun _ => false))

set_option maxHeartbeats 800000 in
theorem factor_exact (p : Program A)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, ExteriorClifford.allowed g) (ψ : Ket A) :
    run (factor p) (cleanInput (cleanInput ψ)) = cleanInput (rightInput (run p ψ)) := by
  let gs := p.flatMap Layer.gates
  let F := layerMap gs
  let ws := words gs
  change run (onSharedData (leftWrite F.symm) (rightWriteWithPhase F ws)) _ = _
  rw [onSharedData_exact _ _ _ _ (left_write F.symm) (right_write_with_phase F ws)]
  rw [← FastCliffordState.normalized p hp ψ]
  apply congrArg cleanInput
  funext x
  change value ws (x ∘ Sum.inr) * cleanInput ψ (leftMove (backward F.symm) (rightMove (backward F) x)) = _
  rw [transport_word]
  by_cases h : ∀ a : A, x (.inl a) = false <;>
    simp [rightInput, relabel, cleanInput, Function.comp_def, Equiv.sumComm, gs, F, ws, h]

theorem factor_work_width (p : Program A) :
    Fintype.card (FactorWork p) ≤ 3*Fintype.card A + 11*(Fintype.card A)^2 := by
  have old := FastCliffordState.factor_work_width p
  simpa [FactorWork, FastCliffordState.FactorWork, FastLinearTransport.Work,
    Fintype.card_sum, Nat.add_assoc] using old

/-- The fused factor uses the same wires grouped by the two write passes. -/
def factorWorkLayout (p : Program A) : FactorWork p ≃ FastCliffordState.FactorWork p :=
  (Equiv.sumAssoc _ _ _).symm

end Factors

section Composition

variable {L U V : Type} [DecidableEq L] [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]

omit [DecidableEq L] [DecidableEq U] [DecidableEq V] in
private theorem swap_workspace (ψ : Ket L) :
    relabel (swapWork (A := U) (B := V)) (cleanInput ψ) = cleanInput ψ := by
  funext x
  change (if ∀ i : U ⊕ V, x (.inr i.swap) = false then ψ (x ∘ Sum.inl) else 0) = _
  have h : (∀ i : U ⊕ V, x (.inr i.swap) = false) ↔ ∀ i : V ⊕ U, x (.inr i) = false :=
    ⟨fun h i => by simpa using h i.swap, fun h i => h i.swap⟩
  simp only [cleanInput, h]

private theorem padded_action (p : Program (L ⊕ U)) (ψ φ : Ket L)
    (hp : run p (cleanInput ψ) = cleanInput φ) :
    run (appendWork (B := V) p) (cleanInput ψ) = cleanInput φ := by
  rw [appendWork, ← nested_input (A := U) (B := V) ψ, rename_run, clean_tensor (A := V),
    parallel_run, hp, run_nil, ← clean_tensor (A := V), nested_input]

private theorem joined_action (p : Program (L ⊕ U)) (q : Program (L ⊕ V))
    (ψ φ χ : Ket L) (hp : run p (cleanInput ψ) = cleanInput φ)
    (hq : run q (cleanInput φ) = cleanInput χ) :
    run (onSharedData p q) (cleanInput ψ) = cleanInput χ := by
  rw [onSharedData, run_append, padded_action _ _ _ hp, ← swap_workspace (U := V) (V := U) φ,
    rename_run, padded_action _ _ _ hq, swap_workspace]

end Composition

section Clifford

open CliffordFactor GeneralClifford
open FastLinearTransport (rightInput swap)

private theorem append_depth {A : Type} [DecidableEq A] (p q : Program A) :
    depth (p ++ q) = depth p + depth q := List.length_append

private theorem serial_ok {gs : List (Gate (Fin n))} (h : ∀ g ∈ gs, ExteriorClifford.allowed g) :
    ∀ l ∈ serial gs, ∀ g ∈ l.gates, ExteriorClifford.allowed g := by
  intro l hl g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  exact List.mem_singleton.mp hg ▸ h q hq

private theorem right_tensor (ψ : Ket (Fin n)) :
    rightInput ψ = tensor (NativeBank.basis (fun _ : Fin n => false)) ψ := by
  rw [rightInput, clean_tensor]
  funext x
  change ψ (x ∘ Sum.inr) * NativeBank.basis (fun _ : Fin n => false) (x ∘ Sum.inl) = _
  exact mul_comm ..

def reverseFactor (p : Program (Fin n)) : Program ((Fin n ⊕ Fin n) ⊕ FactorWork p) :=
  (factor p).map (Layer.rename (swap (Fin n) (FactorWork p)).toEmbedding)

theorem reverse_factor_depth (p : Program (Fin n)) : depth (reverseFactor p) = 10 := by
  simpa [reverseFactor, depth] using factor_depth p

private theorem reverse_factor_exact (p : Program (Fin n))
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, ExteriorClifford.allowed g) (ψ : Ket (Fin n)) :
    run (reverseFactor p) (cleanInput (rightInput ψ)) = cleanInput (cleanInput (run p ψ)) := by
  have forward : relabel (swap (Fin n) (FactorWork p)) (cleanInput (cleanInput ψ)) =
      cleanInput (rightInput ψ) := rfl
  rw [reverseFactor, ← forward, rename_run, factor_exact p hp, swap_clean]
  apply congrArg cleanInput
  funext x
  simp [rightInput, relabel, cleanInput, Function.comp_def]

abbrev FactorsWork (F : Factors n) := FactorWork (serial F.a) ⊕ FactorWork (serial F.b)

instance factorsEq (F : Factors n) : DecidableEq (FactorsWork F) := by
  unfold FactorsWork
  infer_instance

instance factorsFinite (F : Factors n) : Fintype (FactorsWork F) := by
  unfold FactorsWork
  infer_instance

def firstFactor (F : Factors n) : Program ((Fin n ⊕ Fin n) ⊕ FactorWork (serial F.a)) :=
  parallel (FastCliffordState.firstH F) [] ++ factor (serial F.a) ++
    parallel (FastCliffordState.secondH n) []

def factors (F : Factors n) : Program (Fin n ⊕ (Fin n ⊕ FactorsWork F)) :=
  (onSharedData (firstFactor F) (reverseFactor (serial F.b))).map
    (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

private theorem first_factor (F : Factors n) (ψ : Ket (Fin n)) :
    run (firstFactor F) (cleanInput (cleanInput ψ)) =
      cleanInput (rightInput (run [hadamardLayer (fun _ : Fin n => true)]
        (run (serial F.a) (run [hadamardLayer F.first] ψ)))) := by
  rw [firstFactor, run_append, run_append, logical_action, FastCliffordState.firstH, logical_action,
    factor_exact _ (serial_ok F.aOK), logical_action, FastCliffordState.secondH, right_tensor,
    parallel_run, run_nil, ← right_tensor]

theorem factors_exact (F : Factors n) (ψ : Ket (Fin n)) :
    run (factors F) (cleanInput ψ) = cleanInput (sweep F.gates ψ) := by
  let χ := run [hadamardLayer (fun _ : Fin n => true)]
    (run (serial F.a) (run [hadamardLayer F.first] ψ))
  rw [factors, ← nested_input (A := Fin n) (B := FactorsWork F) ψ, rename_run,
    joined_action _ _ (cleanInput ψ) (rightInput χ) (cleanInput (run (serial F.b) χ))
      (first_factor F ψ) (reverse_factor_exact _ (serial_ok F.bOK) χ), nested_input]
  simp only [Factors.gates, sweep_append, run_singleton, run_serial, χ]

theorem factors_depth (F : Factors n) : depth (factors F) = 22 := by
  have ha : depth (FastCliffordState.firstH F) = 1 := rfl
  have hb : depth (FastCliffordState.secondH n) = 1 := rfl
  have l : depth (firstFactor F) = 12 := by
    rw [firstFactor, append_depth, append_depth, parallel_depth, parallel_depth, factor_depth, ha, hb]
    rfl
  change (List.map _ _).length = _
  rw [List.length_map, ← depth, onSharedData_depth, l, reverse_factor_depth]

abbrev Work (p : Program (Fin n)) (hp : IsClifford p) :=
  Fin n ⊕ FactorsWork (synthesize p hp).factors

instance workEq (p : Program (Fin n)) (hp : IsClifford p) : DecidableEq (Work p hp) := by
  unfold Work
  infer_instance

instance workFinite (p : Program (Fin n)) (hp : IsClifford p) : Fintype (Work p hp) := by
  unfold Work
  infer_instance

def compile (p : Program (Fin n)) (hp : IsClifford p) : Program (Fin n ⊕ Work p hp) :=
  let s := synthesize p hp
  parallel (FastCliffordState.flip s.x) [] ++ factors s.factors

theorem compile_depth (p : Program (Fin n)) (hp : IsClifford p) : depth (compile p hp) = 26 := by
  rw [compile, append_depth, parallel_depth, FastCliffordState.flip_depth, factors_depth]
  rfl

private theorem clean_smul {Q W : Type} [Fintype W] (c : ℂ) (ψ : Ket Q) :
    cleanInput (A := W) (c • ψ) = c • cleanInput ψ := by
  funext x
  simp [cleanInput, Pi.smul_apply, smul_eq_mul, mul_ite]

set_option maxHeartbeats 800000 in
/-- Prepare a Clifford state in 26 layers with zeroed work and a unit global phase. -/
theorem compile_exact (p : Program (Fin n)) (hp : IsClifford p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      run (compile p hp) (cleanInput (NativeBank.basis (fun _ : Fin n => false))) =
        c • cleanInput (run p (NativeBank.basis (fun _ : Fin n => false))) := by
  let zero := NativeBank.basis (fun _ : Fin n => false)
  obtain ⟨c, cn, old⟩ := FastCliffordState.compile_exact p hp
  rw [FastCliffordState.compile, run_append, logical_action, FastCliffordState.factors_exact] at old
  have core : sweep (synthesize p hp).factors.gates
      (run (FastCliffordState.flip (synthesize p hp).x) zero) = c • run p zero := by
    funext x
    simpa [cleanInput, zero, Pi.smul_apply] using
      congrFun old (Sum.elim x (fun _ : FastCliffordState.Work p hp => false))
  refine ⟨c, cn, ?_⟩
  rw [compile, run_append, logical_action, factors_exact, core, clean_smul]

private theorem relabel_work {A X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (ψ : Ket A) :
    relabel (Equiv.sumCongr (Equiv.refl A) e) (cleanInput ψ) = cleanInput ψ := by
  funext x
  have h : (∀ a, x (.inr (e a)) = false) ↔ ∀ b, x (.inr b) = false :=
    ⟨fun h b => by simpa using h (e.symm b), fun h a => h (e a)⟩
  change (if ∀ a, x (.inr (e a)) = false then ψ (x ∘ Sum.inl) else 0) = _
  simp only [cleanInput, h]

def workLayout (p : Program (Fin n)) (hp : IsClifford p) : Work p hp ≃ FastCliffordState.Work p hp :=
  let F := (synthesize p hp).factors
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (factorWorkLayout (serial F.a)) (factorWorkLayout (serial F.b)))

def compileOriginalWork (p : Program (Fin n)) (hp : IsClifford p) :
    Program (Fin n ⊕ FastCliffordState.Work p hp) :=
  (compile p hp).map (Layer.rename (Equiv.sumCongr (Equiv.refl _) (workLayout p hp)).toEmbedding)

theorem compile_original_work_depth (p : Program (Fin n)) (hp : IsClifford p) :
    depth (compileOriginalWork p hp) = 26 := by
  simpa [compileOriginalWork, depth] using compile_depth p hp

theorem compile_original_work_exact (p : Program (Fin n)) (hp : IsClifford p) (ψ : Ket (Fin n)) :
    run (compileOriginalWork p hp) (cleanInput ψ) = run (FastCliffordState.compile p hp) (cleanInput ψ) := by
  conv_lhs => rw [← relabel_work (workLayout p hp) ψ]
  rw [compileOriginalWork, rename_run, compile, run_append, logical_action, factors_exact, relabel_work,
    FastCliffordState.compile, run_append, logical_action, FastCliffordState.factors_exact]

variable {Q : Type} [DecidableEq Q] [Fintype Q]

abbrev WorkW (p : Program Q) (hp : IsClifford p) :=
  Work (numbered p) (numbered_clifford hp)

instance workWEq (p : Program Q) (hp : IsClifford p) : DecidableEq (WorkW p hp) := by
  unfold WorkW
  infer_instance

instance workWFinite (p : Program Q) (hp : IsClifford p) : Fintype (WorkW p hp) := by
  unfold WorkW
  infer_instance

def compileW (p : Program Q) (hp : IsClifford p) : Program (Q ⊕ WorkW p hp) :=
  let e := Equiv.sumCongr (Fintype.equivFin Q).symm (Equiv.refl (WorkW p hp))
  (compile (numbered p) (numbered_clifford hp)).map (Layer.rename e.toEmbedding)

theorem compileW_depth (p : Program Q) (hp : IsClifford p) : depth (compileW p hp) = 26 := by
  simpa [compileW, depth] using compile_depth (numbered p) (numbered_clifford hp)

theorem compileW_work_width (p : Program Q) (hp : IsClifford p) :
    Fintype.card (WorkW p hp) ≤ 7 * Fintype.card Q + 22 * (Fintype.card Q)^2 := by
  let F := (synthesize (numbered p) (numbered_clifford hp)).factors
  have ha := factor_work_width (serial F.a)
  have hb := factor_work_width (serial F.b)
  change Fintype.card (Fin (Fintype.card Q) ⊕
    (FactorWork (serial F.a) ⊕ FactorWork (serial F.b))) ≤ _
  simp only [Fintype.card_sum, Fintype.card_fin] at ha hb ⊢
  omega

theorem compileW_exact (p : Program Q) (hp : IsClifford p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      run (compileW p hp) (cleanInput (NativeBank.basis (fun _ : Q => false))) =
        c • cleanInput (run p (NativeBank.basis (fun _ : Q => false))) := by
  let e := Fintype.equivFin Q
  let layout := Equiv.sumCongr e.symm (Equiv.refl (WorkW p hp))
  let zero := NativeBank.basis (fun _ : Q => false)
  have back (ψ : Ket Q) : relabel layout (cleanInput (relabel e ψ)) = cleanInput ψ := by
    funext x
    simp [layout, relabel, cleanInput, Function.comp_def]
  have basis_eq : relabel e zero = NativeBank.basis (fun _ => false) := by
    classical
    funext x
    have test : x ∘ e = (fun _ : Q => false) ↔ x = fun _ => false := by
      constructor
      · intro h
        funext j
        obtain ⟨i, rfl⟩ := e.surjective j
        exact congrFun h i
      · rintro rfl
        rfl
    simp only [relabel, zero, NativeBank.basis, test]
    split <;> rfl
  have ren : run (numbered p) (relabel e zero) = relabel e (run p zero) := rename_run ..
  obtain ⟨c, cn, act⟩ := compile_exact (numbered p) (numbered_clifford hp)
  refine ⟨c, cn, ?_⟩
  change run (List.map (Layer.rename layout.toEmbedding) _) (cleanInput zero) = _
  rw [← back zero, rename_run, basis_eq, act, ← basis_eq, ren]
  funext x
  exact congrArg (c * ·) (congrFun (back (run p zero)) x)

/-- The same fused compiler on the original Clifford compiler's workspace. -/
def compileWOriginalWork (p : Program Q) (hp : IsClifford p) : Program (Q ⊕ FastCliffordState.WorkW p hp) :=
  let e := Equiv.sumCongr (Fintype.equivFin Q).symm (Equiv.refl (FastCliffordState.WorkW p hp))
  (compileOriginalWork (numbered p) (numbered_clifford hp)).map (Layer.rename e.toEmbedding)

theorem compileW_original_work_depth (p : Program Q) (hp : IsClifford p) :
    depth (compileWOriginalWork p hp) = 26 := by
  simpa [compileWOriginalWork, depth] using compile_original_work_depth (numbered p) (numbered_clifford hp)

theorem compileW_original_work_exact (p : Program Q) (hp : IsClifford p) (ψ : Ket Q) :
    run (compileWOriginalWork p hp) (cleanInput ψ) = run (FastCliffordState.compileW p hp) (cleanInput ψ) := by
  let e := Fintype.equivFin Q
  let layout := Equiv.sumCongr e.symm (Equiv.refl (FastCliffordState.WorkW p hp))
  have back : relabel layout (cleanInput (relabel e ψ)) = cleanInput ψ := by
    funext x
    simp [layout, relabel, cleanInput, Function.comp_def]
  rw [← back, compileWOriginalWork, FastCliffordState.compileW, rename_run, rename_run, compile_original_work_exact]

end Clifford

end
end DepthReduction.Efficient.FusedCliffordState
