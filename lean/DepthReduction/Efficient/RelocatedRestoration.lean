module

public import DepthReduction.Efficient.NamedHandoff
public import DepthReduction.Efficient.RelayedRestoration
public import DepthReduction.Efficient.FusedChoi

/-! # Start factory cleanup on the relocated relay output -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Circuit Paper Paper.Composition Paper.Restoration NativeBank

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

private theorem relabel_cancel {A B : Type} (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext w
  simp [Function.comp_def]

private theorem relabel_scale {A B : Type} (e : A ≃ B) (z : ℂ) (ψ : Ket A) :
    relabel e (z • ψ) = z • relabel e ψ := rfl

private theorem vacuum_pair (A B : Type) [Fintype A] [Fintype B] :
    Relay.vacuum (A ⊕ B) = tensor (Relay.vacuum A) (Relay.vacuum B) := by
  rw [Relay.vacuum,Relay.vacuum,Relay.vacuum,← tensor_basis]
  congr 1
  funext x
  cases x <;> rfl

private theorem padded_relabel {L A B : Type} [Fintype A] [Fintype B]
    (e : L ⊕ A ≃ L ⊕ B) (fixed : ∀ x, e (.inl x) = .inl x) (ψ : Ket L) :
    relabel e (cleanInput ψ) = cleanInput ψ := by
  have data (w : L ⊕ B → Bool) : (w ∘ e) ∘ Sum.inl = w ∘ Sum.inl := funext fun x => congrArg w (fixed x)
  have zero (w : L ⊕ B → Bool) : (∀ a : A, w (e (.inr a)) = false) ↔ ∀ b : B, w (.inr b) = false := by
    constructor
    · intro h b
      obtain ⟨a, ha⟩ := e.surjective (.inr b)
      cases a with
      | inl l => rw [fixed] at ha; cases ha
      | inr a => exact ha ▸ h a
    · intro h a
      obtain ⟨b, hb⟩ := Relay.fixed_right e fixed a
      rw [hb]
      exact h b
  funext w
  simp only [relabel,cleanInput,data,Function.comp_apply,zero]

private def oldFirst {L R W K : Type} (e : L ⊕ R ≃ W) :
    W ⊕ (W ⊕ K) ≃ L ⊕ (R ⊕ (W ⊕ K)) :=
  ((Equiv.sumAssoc W W K).symm.trans ((Equiv.sumCongr (Equiv.sumComm W W) (Equiv.refl K)).trans
    (Equiv.sumAssoc W W K))).trans ((Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.sumAssoc L R _))

private theorem pack_returned {L R W K : Type} [Fintype R] [Fintype W] [Fintype K]
    (e : L ⊕ R ≃ W) (ψ : Ket L) :
    relabel (oldFirst (K := K) e)
      (tensor (Relay.vacuum W) (tensor (relabel e (tensor ψ (Relay.vacuum R))) (Relay.vacuum K))) =
      cleanInput ψ := by
  rw [clean_tensor,← show Relay.vacuum (R ⊕ (W ⊕ K)) = NativeBank.basis _ from rfl,
    vacuum_pair R (W ⊕ K),vacuum_pair W K]
  have new (w : W) : oldFirst (K := K) e (.inl w) = .inr (.inr (.inl w)) := rfl
  have data (l : L) : oldFirst (K := K) e (.inr (.inl (e (.inl l)))) = .inl l := by simp [oldFirst]
  have resources (r : R) : oldFirst (K := K) e (.inr (.inl (e (.inr r)))) = .inr (.inl r) := by simp [oldFirst]
  have rest (k : K) : oldFirst e (.inr (.inr k)) = .inr (.inr (.inr k)) := rfl
  funext x
  simp only [relabel,tensor,Function.comp_def,new,data,resources,rest]
  ring

/-- Prepare the resources in parallel with both relay states. The data
and resource registers reach the output of the second relay together.
Only the logical data are copied back, during the two independent cleanups. -/
theorem run_with_relocated_cleanup {L R W : Type} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
    (e : L ⊕ R ≃ W) (prep unprep : Program R) (ρ : Ket R) (undo : Circuit.run unprep ρ = Relay.vacuum R)
    (left mid right : Program W) (leftCliff : GeneralClifford.IsClifford left)
    (rightCliff : GeneralClifford.IsClifford right) (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (exactAction : ∀ ψ, β • Circuit.run right (Circuit.run mid (Circuit.run left (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))))) =
      relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q U ∧
      depth q = max (depth prep) 26 + (14 + max (depth mid) 5) + max 5 (depth unprep) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200*(Fintype.card W)^2+47*Fintype.card W := by
  let s := Relay.numberedExteriors left right leftCliff rightCliff
  let a : Register := ⟨R ⊕ s.Scratch,inferInstance,inferInstance⟩
  let E := (Equiv.sumAssoc L R s.Scratch).symm.trans (Equiv.sumCongr e (Equiv.refl s.Scratch))
  let exit := E.trans (Relay.namedHandoffLayout s)
  let _ : DecidableEq (Relay.HandoffRest s) := inferInstanceAs
    (DecidableEq (Relay.ReturnScratch _ s.InWork s.OutWork ⊕ Relay.Retired _))
  let pre := parallel ([] : Program L) (parallel prep (Relay.prepareResourcesFused s))
  let core := (Relay.namedHandoff s mid).map (Layer.rename E.symm.toEmbedding)
  let post := (Relay.selectiveReturn e.symm unprep (Relay.retireHandoff s)).map (Layer.rename exit.symm.toEmbedding)
  obtain ⟨γ,γunit,relayExact⟩ := Relay.named_handoff_exact left right mid leftCliff rightCliff
  have nonzero : β ≠ 0 := by intro h; simp [h] at βunit
  refine ⟨a, pre ++ core ++ post, ⟨γ*β⁻¹,by rw [norm_mul,norm_inv,γunit,βunit,inv_one,one_mul],?_⟩, ?_, ?_⟩
  · intro ψ
    have ready : Circuit.run pre (cleanInput ψ) = tensor ψ (tensor (Circuit.run prep (Relay.vacuum R))
        (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch))) := by
      change Circuit.run (parallel ([] : Program L) (parallel prep (Relay.prepareResourcesFused s))) (cleanInput ψ) = _
      rw [clean_tensor, show (basis fun _ : R ⊕ s.Scratch => false) = Relay.vacuum (R ⊕ s.Scratch) from rfl,
        vacuum_pair, parallel_run, parallel_run, run_nil, Relay.prepare_resources_fused_eq]
    have renamed (ξ : Ket R) (η : Ket s.Scratch) : relabel E (tensor ψ (tensor ξ η)) = tensor (relabel e (tensor ψ ξ)) η := by
      funext x
      exact (mul_assoc ..).symm
    have coreOut : relabel exit (Circuit.run core (Circuit.run pre (cleanInput ψ))) = (γ*β⁻¹) •
        tensor (relabel e (tensor (U ψ) ρ)) (tensor (Relay.vacuum W) (Relay.handoffResidual s)) := by
      have unscale : Circuit.run right (Circuit.run mid (Circuit.run left (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))))) =
          β⁻¹ • relabel e (tensor (U ψ) ρ) := by
        rw [← exactAction ψ, smul_smul, inv_mul_cancel₀ nonzero, one_smul]
      rw [ready, ← relabel_cancel E (tensor ψ (tensor (Circuit.run prep (Relay.vacuum R))
        (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)))), renamed]
      change relabel exit (Circuit.run ((Relay.namedHandoff s mid).map (Layer.rename E.symm.toEmbedding)) _) = _
      rw [rename_run,show exit = E.trans (Relay.namedHandoffLayout s) from rfl]
      change relabel (Relay.namedHandoffLayout s) (relabel E (relabel E.symm _)) = _
      rw [show ∀ v : Ket (W ⊕ s.Scratch), relabel E (relabel E.symm v) = v from relabel_cancel E.symm]
      change relabel (Relay.namedHandoffLayout s) (Circuit.run (Relay.namedHandoff s mid)
        (tensor (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R))))
          (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)))) = _
      rw [relayExact (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))),unscale]
      funext x
      change γ * ((β⁻¹ * relabel e (tensor (U ψ) ρ) (x ∘ Sum.inl)) *
        tensor (Relay.vacuum W) (Relay.handoffResidual s) (x ∘ Sum.inr)) =
        (γ * β⁻¹) * (relabel e (tensor (U ψ) ρ) (x ∘ Sum.inl) *
          tensor (Relay.vacuum W) (Relay.handoffResidual s) (x ∘ Sum.inr))
      ring
    have returnAction : Circuit.run post (Circuit.run core (Circuit.run pre (cleanInput ψ))) = (γ*β⁻¹) •
        relabel exit.symm (tensor (Relay.vacuum W)
          (tensor (relabel e (tensor (U ψ) (Relay.vacuum R))) (Relay.vacuum (Relay.HandoffRest s)))) := by
      conv_lhs => arg 2; rw [← relabel_cancel exit (Circuit.run core (Circuit.run pre (cleanInput ψ))), coreOut]
      change Circuit.run ((Relay.selectiveReturn e.symm unprep (Relay.retireHandoff s)).map (Layer.rename exit.symm.toEmbedding)) _ = _
      have ret := Relay.selective_return_exact e.symm unprep (Relay.retireHandoff s) (U ψ) ρ
        (Relay.handoffResidual s) undo (Relay.retire_handoff_exact s)
      rw [Equiv.symm_symm] at ret
      rw [rename_run, ← linearRun_apply,map_smul,linearRun_apply,ret,relabel_scale]
    rw [run_append, run_append, returnAction]
    have ecomp : ∀ x : L, ((oldFirst (K := Relay.HandoffRest s) e).symm.trans exit.symm) (.inl x) = .inl x := by
      intro x
      apply exit.injective
      change exit (exit.symm ((oldFirst e).symm (.inl x))) = exit (.inl x)
      rw [Equiv.apply_symm_apply]
      show (oldFirst e).symm (.inl x) = Relay.namedHandoffLayout s (E (.inl x))
      change Sum.inr (Sum.inl (e (.inl x))) = Relay.namedHandoffLayout s (.inl (e (.inl x)))
      rw [Relay.named_handoff_layout_old]
    congr 1
    let returned := tensor (Relay.vacuum W)
      (tensor (relabel e (tensor (U ψ) (Relay.vacuum R))) (Relay.vacuum (Relay.HandoffRest s)))
    change relabel exit.symm returned = _
    rw [← relabel_cancel (oldFirst (K := Relay.HandoffRest s) e) returned, pack_returned]
    exact padded_relabel _ ecomp _
  · have hpre : depth pre = max (depth prep) 26 := by
      change depth (parallel ([] : Program L) (parallel prep (Relay.prepareResourcesFused s))) = _
      rw [parallel_depth,parallel_depth,Relay.prepare_resources_fused_depth]
      exact Nat.zero_max _
    have hcore : depth core = 14 + max (depth mid) 5 := by
      simpa only [core,depth,List.length_map] using Relay.named_handoff_depth s mid
    have hpost : depth post = max 5 (depth unprep) := by
      have hrename : depth post = depth (Relay.selectiveReturn e.symm unprep (Relay.retireHandoff s)) :=
        List.length_map _
      rw [hrename,Relay.selective_return_depth,Relay.retire_handoff_depth]
      omega
    calc
      depth (pre ++ core ++ post) = depth pre + depth core + depth post := by
        simp only [depth,List.length_append]
      _ = _ := by rw [hpre,hcore,hpost]
  · change Fintype.card (L ⊕ (R ⊕ s.Scratch)) ≤ _
    let numbered := Equiv.sumCongr (Fintype.equivFin W) (Equiv.refl s.Scratch)
    rw [Fintype.card_congr (E.trans numbered)]
    exact s.total_width

/-- A terminal circuit whose Clifford prefix and suffix can be absorbed
into the two relays. -/
structure RelocatedLayout {W : Type} [Fintype W] [DecidableEq W] (c : BankCompiler W) where
  liveDepth : ℕ
  arrange (turn : SignedPauli W) (ss : List (TerminalChain.Step W)) (small : ss.length ≤ 3)
      (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly) :
    ∃ (plan : List (NativeStep W)) (finish : Program W) (ζ : ℂ)
      (lead live tail : Program (W ⊕ workWith c plan)),
      GeneralClifford.IsClifford finish ∧ ‖ζ‖ = 1 ∧
      GeneralClifford.IsClifford lead ∧ GeneralClifford.IsClifford tail ∧
      compileWith c plan = lead ++ live ++ tail ∧ depth live ≤ liveDepth ∧
      Fintype.card (workWith c plan) ≤ turnWidthFactor c*(ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, ζ • Circuit.run finish (Turn.run (plan.map NativeStep.model) ψ) =
        Turn.run (schedule (terminalCut ss) turn.mask turn.weight true 0 (ss.map TerminalChain.Step.bank)) ψ

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

theorem certified_relocated_banks (label : L → Flags F) (p : Program L) (r : Register)
    (compiler : BankCompiler r.Wire) (layout : RelocatedLayout compiler)
    (ss : List (TerminalChain.Step r.Wire)) (small : ss.length ≤ 3)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords) :
    let w := Fintype.card r.Wire + turnWidthFactor compiler*(ss.map fun st => st.bank.length).sum
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 36 (s.prepDepths.foldr max 0) + (14 + max layout.liveDepth 5) +
        max 5 (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200*w^2+47*w := by
  obtain ⟨turn,_,sector⟩ := folded_turn_sectors label p r ss s cliff hall small
  obtain ⟨plan, finish, ζ, lead, live, tail, finishCliff, ζunit, leadCliff, tailCliff, tape, depthLive,
    widthPlan, exactPlan⟩ := layout.arrange turn ss small arity hall
  let u := s.fold
  let join := (Equiv.sumAssoc L (Flags F) u.resource.Wire).symm.trans u.layout
  let e := (Equiv.sumAssoc L (Flags F ⊕ u.resource.Wire) (workWith compiler plan)).symm.trans
    (Equiv.sumCongr join (Equiv.refl (workWith compiler plan)))
  let setup := prepareWith compiler plan
  let idle := ([] : Program (workWith compiler plan))
  let prep := parallel (parallel (toggleFlags (F := F)) u.prep) idle
  let unprep := parallel (parallel ([] : Program (Flags F)) u.unprep) idle
  let resource := Circuit.run u.prep (Relay.vacuum u.resource.Wire)
  let ρ := tensor (tensor (Relay.vacuum (Flags F)) resource) (Relay.vacuum (workWith compiler plan))
  let data := (parallel (cliffordPart p) ([] : Program (Flags F ⊕ u.resource.Wire))).map
    (Layer.rename join.toEmbedding)
  let after := finish ++ Inverse.program u.before ++ data
  let left := parallel u.before setup ++ lead
  let right := tail ++ parallel after (Inverse.program setup)
  have entrance := (s.fold_cliffords cliff).1.general
  have setupCliff := prepare_with_clifford compiler plan
  have dataCliff : GeneralClifford.IsClifford data := CubicStage.map_clifford _
    (CubicStage.clifford_parallel _ _ (zero_clifford p) (by simp [GeneralClifford.IsClifford]))
  have leftCliff := CubicStage.clifford_append (CubicStage.clifford_parallel _ _ entrance setupCliff) leadCliff
  have rightCliff := CubicStage.clifford_append tailCliff (CubicStage.clifford_parallel _ _
    (CubicStage.clifford_append (CubicStage.clifford_append finishCliff (inverse_clifford u.before entrance)) dataCliff)
    (inverse_clifford setup setupCliff))
  let β := ζ * phaseWith compiler plan
  have βunit : ‖β‖ = 1 := by rw [show β = _ from rfl,norm_mul,ζunit,phase_with_unit,one_mul]
  have pack (ψ : Ket L) (b : Bool) (η : Ket (workWith compiler plan)) :
      relabel e (tensor ψ (tensor (tensor (basis fun _ : Flags F => b) resource) η)) =
      tensor (preparedRegister label p u (tensor ψ (basis fun _ => b))) η := by
    funext w
    let a := ψ (w ∘ Sum.inl ∘ u.layout ∘ Sum.inl ∘ Sum.inl)
    let b' := basis (fun _ : Flags F => b) (w ∘ Sum.inl ∘ u.layout ∘ Sum.inl ∘ Sum.inr)
    let c := resource (w ∘ Sum.inl ∘ u.layout ∘ Sum.inr)
    let d := η (w ∘ Sum.inr)
    change a*((b'*c)*d) = ((a*b')*c)*d
    ring
  have start : Circuit.run prep (Relay.vacuum ((Flags F ⊕ u.resource.Wire) ⊕ workWith compiler plan)) =
      tensor (tensor (basis fun _ : Flags F => true) resource) (Relay.vacuum (workWith compiler plan)) := by
    change Circuit.run (parallel (parallel toggleFlags u.prep) ([] : Program (workWith compiler plan))) (Relay.vacuum ((Flags F ⊕ u.resource.Wire) ⊕ workWith compiler plan)) = _
    rw [vacuum_pair (Flags F ⊕ u.resource.Wire) (workWith compiler plan), vacuum_pair (Flags F) u.resource.Wire,
      parallel_run, parallel_run, run_nil, show Relay.vacuum (Flags F) = basis _ from rfl, toggleFlags_uniform]
    rfl
  have clear : Circuit.run unprep ρ = Relay.vacuum ((Flags F ⊕ u.resource.Wire) ⊕ workWith compiler plan) := by
    change Circuit.run (parallel (parallel ([] : Program (Flags F)) u.unprep) ([] : Program (workWith compiler plan)))
      (tensor (tensor (Relay.vacuum (Flags F)) (Circuit.run u.prep (basis fun _ => false))) (Relay.vacuum (workWith compiler plan))) = _
    rw [parallel_run, parallel_run, run_nil, run_nil, u.restores,
      vacuum_pair (Flags F ⊕ u.resource.Wire) (workWith compiler plan), vacuum_pair (Flags F) u.resource.Wire]
    rfl
  have actData (φ : Ket L) : Circuit.run data (preparedRegister label p u (tensor φ (basis fun _ => false))) =
      preparedRegister label p u (tensor (Circuit.run (cliffordPart p) φ) (basis fun _ => false)) := by
    have split (χ : Ket L) :
        relabel join (tensor χ (tensor (basis fun _ : Flags F => false) resource)) =
          preparedRegister label p u (tensor χ (basis fun _ => false)) := by
      funext w
      exact (mul_assoc ..).symm
    change Circuit.run ((parallel (cliffordPart p) ([] : Program (Flags F ⊕ u.resource.Wire))).map
      (Layer.rename join.toEmbedding)) _ = _
    rw [← split φ, rename_run, parallel_run, run_nil, split]
  have action (ψ : Ket L) : β • Circuit.run right (Circuit.run live
      (Circuit.run left (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum ((Flags F ⊕ u.resource.Wire) ⊕ workWith compiler plan))))))) =
      relabel e (tensor (Circuit.run p ψ) ρ) := by
    have surj : Function.Surjective (linearRun (cliffordPart p)) :=
      LinearMap.injective_iff_surjective.mp ((show Function.LeftInverse
        (linearRun (Inverse.program (cliffordPart p))) (linearRun (cliffordPart p)) from fun ψ => by
          simp only [linearRun_apply,Inverse.cancel]).injective)
    obtain ⟨φ, same⟩ := surj (Circuit.run p ψ)
    rw [linearRun_apply] at same
    let one := preparedRegister label p u (tensor ψ (basis fun _ => true))
    let zero := preparedRegister label p u (tensor φ (basis fun _ => false))
    have folded : ζ • Circuit.run finish (Turn.run (plan.map NativeStep.model) (Circuit.run u.before one)) =
        Circuit.run u.before zero := (exactPlan _).trans (sector ψ φ same)
    have outer (χ : Ket r.Wire) : ζ • Circuit.run after χ = Circuit.run data
        (Circuit.run (Inverse.program u.before) (ζ • Circuit.run finish χ)) := by
      change ζ • Circuit.run (finish ++ Inverse.program u.before ++ data) χ = _
      rw [run_append,run_append]
      have commute {A : Type} [DecidableEq A] (q : Program A) (v : Ket A) :
          ζ • Circuit.run q v = Circuit.run q (ζ • v) := by
        rw [← linearRun_apply q v, ← linearRun_apply q (ζ • v), map_smul]
      rw [commute data, commute (Inverse.program u.before)]
    have phaseAction : ζ • Circuit.run after (Turn.run (plan.map NativeStep.model) (Circuit.run u.before one)) =
        preparedRegister label p u (tensor (Circuit.run p ψ) (basis fun _ => false)) := by
      rw [outer,folded,Inverse.cancel,actData,same]
    have tapeAction (χ : Ket (r.Wire ⊕ (workWith compiler plan))) :
        Circuit.run tail (Circuit.run live (Circuit.run lead χ)) = Circuit.run (compileWith compiler plan) χ := by
      rw [tape,run_append,run_append]
    change β • Circuit.run (tail ++ parallel after (Inverse.program setup)) (Circuit.run live
      (Circuit.run (parallel u.before setup ++ lead) (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum ((Flags F ⊕ u.resource.Wire) ⊕ workWith compiler plan))))))) = _
    rw [start,pack,run_append,run_append,tapeAction,parallel_run]
    let program := parallel after (Inverse.program setup)
    change β • Circuit.run program (Circuit.run (compileWith compiler plan)
      (tensor (Circuit.run u.before one) (Circuit.run setup (Relay.vacuum (workWith compiler plan))))) = _
    have comm (χ : Ket (r.Wire ⊕ (workWith compiler plan))) : phaseWith compiler plan • Circuit.run program χ =
        Circuit.run program (phaseWith compiler plan • χ) := by
      rw [← linearRun_apply, ← map_smul, linearRun_apply]
    have midExact := compile_with_exact compiler plan (Circuit.run u.before one)
    change phaseWith compiler plan • Circuit.run (compileWith compiler plan)
        (tensor (Circuit.run u.before one) (Circuit.run setup (Relay.vacuum (workWith compiler plan)))) =
      tensor (Turn.run (plan.map NativeStep.model) (Circuit.run u.before one))
        (Circuit.run setup (Relay.vacuum (workWith compiler plan))) at midExact
    rw [show β = ζ * phaseWith compiler plan from rfl, ← smul_smul,comm,midExact]
    change ζ • Circuit.run (parallel after (Inverse.program setup)) _ = _
    rw [parallel_run,Inverse.cancel]
    change _ = relabel e (tensor (Circuit.run p ψ)
      (tensor (tensor (basis fun _ : Flags F => false) resource) (Relay.vacuum (workWith compiler plan))))
    rw [pack (Circuit.run p ψ) false (Relay.vacuum (workWith compiler plan))]
    change ζ • tensor (Circuit.run after (Turn.run (plan.map NativeStep.model) (Circuit.run u.before one))) (Relay.vacuum (workWith compiler plan)) =
      tensor (preparedRegister label p u (tensor (Circuit.run p ψ) (basis fun _ => false))) (Relay.vacuum (workWith compiler plan))
    rw [show ∀ χ : Ket r.Wire, ζ • tensor χ (Relay.vacuum (workWith compiler plan)) = tensor (ζ • χ) (Relay.vacuum (workWith compiler plan)) from
      fun χ => funext fun w => (mul_assoc ..).symm,phaseAction]
  obtain ⟨a,q,hq,dep,wid⟩ := run_with_relocated_cleanup e prep unprep ρ clear left live right
    leftCliff rightCliff (Circuit.run p) β βunit action
  refine ⟨a,q,hq,?_,?_⟩
  · rw [dep]
    have hp : depth prep = max 6 (depth u.prep) := by
      change depth (parallel (parallel toggleFlags u.prep) ([] : Program (workWith compiler plan))) = _
      rw [parallel_depth,parallel_depth,show depth (toggleFlags (F := F)) = 6 from rfl,show depth ([] : Program (workWith compiler plan)) = 0 from rfl,Nat.max_zero]
    have hu : depth unprep = depth u.unprep := by
      change depth (parallel (parallel ([] : Program (Flags F)) u.unprep) ([] : Program (workWith compiler plan))) = _
      rw [parallel_depth,parallel_depth,show depth ([] : Program (Flags F)) = 0 from rfl,Nat.zero_max,
        show depth ([] : Program (workWith compiler plan)) = 0 from rfl,Nat.max_zero]
    rw [hp,hu,s.parallel_depth,s.unprep_depth]
    have ht := max_le_max_right 5 depthLive
    omega
  · have liveWidth : Fintype.card (r.Wire ⊕ (workWith compiler plan)) ≤ Fintype.card r.Wire +
        turnWidthFactor compiler*(ss.map fun st => st.bank.length).sum := by
      rw [Fintype.card_sum]
      exact Nat.add_le_add_left widthPlan _
    exact wid.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left liveWidth 2))
      (Nat.mul_le_mul_left _ liveWidth))

theorem certified_relocated_retained (label : L → Flags F) (p : Program L) (c : ActiveChain)
    (hc : c.Bounded) (terminal : c.banks.length ≤ 3) (v : Register)
    (compiler : BankCompiler ((terminalRegister c).sum v).Wire) (layout : RelocatedLayout compiler)
    (s : Chain (flagged label p) (banks ((terminalRegister c).sum v) (c.steps.map (retain v))))
    (cliff : s.cliffords) :
    let size := 12*c.sites + Fintype.card v.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 36 (s.prepDepths.foldr max 0) + (14 + max layout.liveDepth 5) +
        max 5 (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ relayedWidthScaleWith (turnWidthFactor compiler) * (205*size+258*size^2+25*c.sites) := by
  obtain ⟨count,arity,hadamard⟩ := retained_terminal_limits c hc terminal v
  obtain ⟨a,q,clean,dep,width⟩ := certified_relocated_banks label p _ compiler layout _ count arity hadamard s cliff
  rw [retained_sites] at width
  have envelope := retained_relay_width c hc v (turnWidthFactor compiler) 0 (Nat.zero_le _)
  simp only [Nat.mul_zero, Nat.zero_pow (by decide : 0 < 2), Nat.zero_add] at envelope
  exact ⟨a,q,clean,dep,width.trans envelope⟩

end

end DepthReduction.Efficient.Turn
