module

public import DepthReduction.Efficient.FoldedRestoration
public import DepthReduction.Efficient.NamedRelays
public import DepthReduction.Efficient.PauliFrameTurn

/-! # Relay the two Cliffords around the folded turn -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Circuit Paper Paper.Composition Paper.Restoration NativeBank

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

def relayedCoreDepthWith (bankDepth : ℕ) : ℕ := 19 + (5*bankDepth + 10)

def relayedCoreDepth : ℕ := 284

private theorem register_sum_card (a b : Register) : @Fintype.card (a.sum b).Wire (a.sum b).finite =
    @Fintype.card a.Wire a.finite + @Fintype.card b.Wire b.finite := Fintype.card_sum

private theorem rejoin {I J K : Type} (ψ : Ket I) (χ : Ket J) (η : Ket K) :
    relabel (Equiv.sumAssoc I J K) (tensor (tensor ψ χ) η) = tensor ψ (tensor χ η) := by
  funext x
  exact mul_assoc ..

private theorem zero_pair (I J : Type) [Fintype I] [Fintype J] :
    (basis fun _ : I ⊕ J => false) = tensor (basis fun _ : I => false) (basis fun _ : J => false) := by
  rw [← tensor_basis]
  congr 1
  funext i
  cases i <;> rfl

/-- Prepare the workspace through the first relayed Clifford and invert
its preparation through the second. The live middle preserves the supplied
workspace, and the remaining relay records can be erased independently. -/
private theorem relayed_program {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    (left right : Program W) (leftCliff : GeneralClifford.IsClifford left) (rightCliff : GeneralClifford.IsClifford right)
    (prepare : Program J) (prepCliff : GeneralClifford.IsClifford prepare) (mid : Program (W ⊕ J))
    (op : Ket W → Ket W) (β : ℂ) (βunit : ‖β‖ = 1)
    (midAction : ∀ ψ,
      let ρ := Circuit.run prepare (basis fun _ => false)
      β • Circuit.run mid (tensor ψ ρ) = tensor (op ψ) ρ) :
    let n := Fintype.card W + Fintype.card J
    ∃ (work : Register) (extra retire : Program work.Wire) (records : Ket work.Wire)
        (core : Program (W ⊕ work.Wire)) (z : ℂ),
      ‖z‖ = 1 ∧ depth extra = 36 ∧ depth core = 16 + max (depth mid) 5 ∧ depth retire ≤ 5 ∧
      Circuit.run retire records = basis (fun _ => false) ∧
      Fintype.card (W ⊕ work.Wire) ≤ 200*n^2+47*n ∧
      ∀ ψ, z • Circuit.run core (tensor ψ (Circuit.run extra (basis fun _ => false))) =
        tensor (Circuit.run right (op (Circuit.run left ψ))) records := by
  let first := parallel left prepare
  let last := parallel right (Inverse.program prepare)
  have firstCliff : GeneralClifford.IsClifford first := CubicStage.clifford_parallel _ _ leftCliff prepCliff
  have lastCliff : GeneralClifford.IsClifford last := CubicStage.clifford_parallel _ _
    rightCliff (inverse_clifford prepare prepCliff)
  let relays := Relay.numberedExteriors first last firstCliff lastCliff
  let work : Register := ⟨J ⊕ relays.Scratch,inferInstance,inferInstance⟩
  let e := Equiv.sumAssoc W J relays.Scratch
  let extra := parallel ([] : Program J) (Relay.prepareResources relays)
  let retire := parallel ([] : Program J) relays.retireRemainder
  let records := tensor (basis fun _ : J => false) relays.returnedRecords
  let core := (Relay.namedEarlyReturn relays mid).map (Layer.rename e.toEmbedding)
  obtain ⟨γ,γunit,relayAction⟩ := Relay.named_early_return_exact first last mid firstCliff lastCliff
  refine ⟨work,extra,retire,records,core,γ⁻¹*β,by rw [norm_mul,norm_inv,γunit,βunit,inv_one,one_mul],?_,?_,?_,?_,?_,?_⟩
  · change depth (parallel ([] : Program J) (Relay.prepareResources relays)) = _
    rw [parallel_depth,Relay.prepare_resources_depth]
    rfl
  · change depth ((Relay.namedEarlyReturn relays mid).map (Layer.rename e.toEmbedding)) = _
    simpa only [depth,List.length_map] using Relay.named_early_return_depth relays mid
  · change depth (parallel ([] : Program J) relays.retireRemainder) ≤ 5
    rw [parallel_depth, relays.retire_remainder_depth]
    change max 0 3 ≤ 5
    decide
  · change Circuit.run (parallel ([] : Program J) relays.retireRemainder)
      (tensor (basis fun _ : J => false) relays.returnedRecords) = _
    rw [parallel_run, run_nil, relays.retire_remainder_exact, zero_pair]
    rfl
  · let layout := (Equiv.sumCongr (Fintype.equivFin (W ⊕ J)).symm (Equiv.refl relays.Scratch)).trans e
    rw [← Fintype.card_congr layout,← Fintype.card_sum (α := W) (β := J)]
    exact relays.total_width
  · intro ψ
    let ρ := Circuit.run (Relay.prepareResources relays) (Relay.vacuum relays.Scratch)
    have extraExact : Circuit.run extra (basis fun _ => false) = tensor (basis fun _ : J => false) ρ := by
      change Circuit.run (parallel ([] : Program J) (Relay.prepareResources relays))
        (basis fun _ : J ⊕ relays.Scratch => false) = _
      rw [zero_pair,parallel_run,run_nil]
      rfl
    have throughTurn : β • Circuit.run last (Circuit.run mid (Circuit.run first (cleanInput ψ))) =
        cleanInput (Circuit.run right (op (Circuit.run left ψ))) := by
      have commute (χ : Ket (W ⊕ J)) : β • Circuit.run last χ = Circuit.run last (β • χ) := by
        simpa only [linearRun_apply] using ((linearRun last).map_smul β χ).symm
      change β • Circuit.run last (Circuit.run mid (Circuit.run (parallel left prepare) (cleanInput ψ))) = _
      rw [clean_tensor ψ, parallel_run, commute, midAction]
      change Circuit.run (parallel right (Inverse.program prepare))
        (tensor (op (Circuit.run left ψ)) (Circuit.run prepare (basis fun _ => false))) = _
      rw [parallel_run, Inverse.cancel, ← clean_tensor]
    have move (z : ℂ) (χ : Ket ((W ⊕ J) ⊕ relays.Scratch)) : relabel e (z • χ) = z • relabel e χ := by
      funext x
      simp [relabel,Pi.smul_apply]
    have scale (z : ℂ) (χ : Ket (W ⊕ J)) (η : Ket relays.Scratch) :
        z • tensor χ η = tensor (z • χ) η := by
      funext x
      simp [tensor,Pi.smul_apply,smul_eq_mul,mul_assoc]
    have nz : γ ≠ 0 := by intro h; simp [h] at γunit
    have phase : (γ⁻¹ * β) * γ = β := by rw [mul_right_comm,inv_mul_cancel₀ nz,one_mul]
    change (γ⁻¹ * β) • Circuit.run ((Relay.namedEarlyReturn relays mid).map (Layer.rename e.toEmbedding))
      (tensor ψ (Circuit.run extra (basis fun _ => false))) = _
    rw [extraExact,← rejoin ψ _ ρ,← clean_tensor ψ,rename_run,relayAction,move,smul_smul,phase,← move,
      scale,throughTurn,clean_tensor,rejoin]

/-- A bound on the live turn together with a certificate for absorbing its
final Clifford into the exit relay. -/
structure RelayLayout {W : Type} [Fintype W] [DecidableEq W] (c : BankCompiler W) where
  liveDepth : ℕ
  arrange (turn : SignedPauli W) (ss : List (TerminalChain.Step W)) (small : ss.length ≤ 3)
      (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly) :
    ∃ (plan : List (NativeStep W)) (finish : Program W) (phase : ℂ),
      GeneralClifford.IsClifford finish ∧ ‖phase‖ = 1 ∧ depth (compileWith c plan) ≤ liveDepth ∧
      Fintype.card (workWith c plan) ≤ turnWidthFactor c*(ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, phase • Circuit.run finish (Turn.run (plan.map NativeStep.model) ψ) =
        Turn.run (schedule (terminalCut ss) turn.mask turn.weight true 0 (ss.map TerminalChain.Step.bank)) ψ

def RelayLayout.coreDepth {W : Type} [Fintype W] [DecidableEq W] {c : BankCompiler W}
    (layout : RelayLayout c) : ℕ := 19 + max layout.liveDepth 5

def RelayLayout.liveOutputDepth {W : Type} [Fintype W] [DecidableEq W] {c : BankCompiler W}
    (layout : RelayLayout c) : ℕ := 16 + max layout.liveDepth 5

theorem RelayLayout.live_output_le_core {W : Type} [Fintype W] [DecidableEq W] {c : BankCompiler W}
    (layout : RelayLayout c) : layout.liveOutputDepth ≤ layout.coreDepth :=
  Nat.add_le_add_right (by decide : 16 ≤ 19) _

/-- The original schedule, including the native Pauli between sign banks. -/
def nativeRelayLayout {W : Type} [Fintype W] [DecidableEq W] (c : BankCompiler W) : RelayLayout c where
  liveDepth := 5*c.bankDepth+10
  arrange turn ss small arity _ :=
    ⟨nativePlan turn ss, [], 1, by simp [GeneralClifford.IsClifford], norm_one,
      compile_depth_with c turn ss arity small, work_width_with c turn ss arity,
      fun ψ => by rw [run_nil,one_smul,native_plan_model]⟩

/-- Only the five sign banks and four Hadamard boundaries run between the
Clifford relays. -/
def pauliRelayLayout {W : Type} [Fintype W] [DecidableEq W] (c : BankCompiler W) : RelayLayout c where
  liveDepth := 5*c.bankDepth+4
  arrange turn ss small arity hall := by
    obtain ⟨out, plan, exactPlan, dep, wid⟩ := final_pauli_plan c turn ss arity hall small
    refine ⟨plan, out.program, out.scalar, out.program_clifford, out.unit, dep, wid, fun ψ => ?_⟩
    rw [out.program_action, exactPlan]

private theorem native_layout_core {W : Type} [Fintype W] [DecidableEq W] (c : BankCompiler W) :
    (nativeRelayLayout c).coreDepth = relayedCoreDepthWith c.bankDepth := by
  change 19 + max (5*c.bankDepth+10) 5 = 19 + (5*c.bankDepth+10)
  rw [max_eq_left (by omega : 5 ≤ 5*c.bankDepth+10)]

/-- Return the relay output after two transfer layers, then clear its
records concurrently with the inverse factory and final data Clifford. -/
theorem certified_relayed_banks_overlap (label : L → Flags F) (p : Program L) (r : Register)
    (compiler : BankCompiler r.Wire) (layout : RelayLayout compiler)
    (ss : List (TerminalChain.Step r.Wire)) (small : ss.length ≤ 3)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords) :
    let n := Fintype.card L
    let w := Fintype.card r.Wire + turnWidthFactor compiler*(ss.map fun st => st.bank.length).sum
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 36 (s.prepDepths.foldr max 0) + layout.liveOutputDepth +
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 69*n+86*n^2 + (200*w^2+47*w) := by
  obtain ⟨turn,_,sector⟩ := folded_turn_sectors label p r ss s cliff hall small
  let u := s.fold
  obtain ⟨plan, finish, phase, finishCliff, phaseUnit, depthPlan, widthPlan, exactPlan⟩ :=
    layout.arrange turn ss small arity hall
  have entrance := (s.fold_cliffords cliff).1.general
  let right := finish ++ Inverse.program u.before
  have rightCliff : GeneralClifford.IsClifford right :=
    CubicStage.clifford_append finishCliff (inverse_clifford u.before entrance)
  let op (ψ : Ket r.Wire) := phase • Turn.run (plan.map NativeStep.model) ψ
  let β := phase * phaseWith compiler plan
  have βunit : ‖β‖ = 1 := by rw [show β = _ from rfl,norm_mul,phaseUnit,phase_with_unit,one_mul]
  have midExact (ψ : Ket r.Wire) :
      let ρ := Circuit.run (prepareWith compiler plan) (basis fun _ => false)
      β • Circuit.run (compileWith compiler plan) (tensor ψ ρ) = tensor (op ψ) ρ := by
    dsimp only
    rw [show β = _ from rfl,← smul_smul,compile_with_exact]
    funext x
    simp [op,tensor,Pi.smul_apply,smul_eq_mul,mul_assoc]
  obtain ⟨work,extra,retire,records,core,z,zunit,extraDepth,coreDepth,retireDepth,retired,coreWidth,coreAction⟩ :=
    relayed_program u.before right entrance rightCliff (prepareWith compiler plan)
      (prepare_with_clifford compiler plan) (compileWith compiler plan) op β βunit midExact
  have action (ψ φ : Ket L) (same : Circuit.run (cliffordPart p) φ = Circuit.run p ψ) :
      z • Circuit.run core (tensor (preparedRegister label p u (tensor ψ (basis fun _ => true)))
        (Circuit.run extra (basis fun _ => false))) =
      tensor (preparedRegister label p u (tensor φ (basis fun _ => false))) records := by
    let one := preparedRegister label p u (tensor ψ (basis fun _ => true))
    let zero := preparedRegister label p u (tensor φ (basis fun _ => false))
    have folded : Circuit.run finish (op (Circuit.run u.before one)) = Circuit.run u.before zero := by
      change Circuit.run finish (phase • Turn.run (plan.map NativeStep.model) (Circuit.run u.before one)) = _
      rw [← linearRun_apply,map_smul,linearRun_apply,exactPlan]
      exact sector ψ φ same
    change z • Circuit.run core (tensor one (Circuit.run extra (basis fun _ => false))) = tensor zero records
    rw [coreAction,show right = finish ++ Inverse.program u.before from rfl,run_append,folded,Inverse.cancel]
  let boundary := GeneralClifford.compileW (cliffordPart p) (zero_clifford p)
  have boundarySpec := GeneralClifford.finite_depth_reduction (cliffordPart p) (zero_clifford p)
  let outer : Register := ⟨GeneralClifford.WorkW (cliffordPart p) (zero_clifford p),inferInstance,inferInstance⟩
  let flags : Register := ⟨Flags F,inferInstance,inferInstance⟩
  let resources := u.resource.sum work
  let flaggedWork := flags.sum resources
  let aux := outer.sum flaggedWork
  refine ⟨aux,restoreWithCleanup (A := GeneralClifford.WorkW (cliffordPart p) (zero_clifford p))
    (B := work.Wire) label p u extra retire core boundary,
    restore_cleanup_clean label p u extra retire records retired core z zunit action boundary boundarySpec.1,?_,?_⟩
  · rw [restore_cleanup_depth,s.parallel_depth,s.unprep_depth,extraDepth,max_comm _ 36,← max_assoc,
      show max 6 36 = 36 from rfl]
    have middleDepth : depth core ≤ layout.liveOutputDepth := by
      rw [coreDepth,RelayLayout.liveOutputDepth]
      exact Nat.add_le_add_left (max_le_max_right 5 depthPlan) _
    have close : max (depth boundary) (max (s.unprepDepths.foldr max 0) (depth retire)) ≤
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) := by
      apply max_le (boundarySpec.2.1.trans (Nat.le_max_left ..))
      exact max_le (Nat.le_max_right ..) (retireDepth.trans ((by decide : 5 ≤ GeneralClifford.depthBound).trans
        (Nat.le_max_left ..)))
    exact Nat.add_le_add (Nat.add_le_add_left middleDepth _) close
  · let w := Fintype.card r.Wire + turnWidthFactor compiler*(ss.map fun st => st.bank.length).sum
    have liveBound : Fintype.card r.Wire + Fintype.card (workWith compiler plan) ≤ w :=
      Nat.add_le_add_left widthPlan _
    have relayWidth : Fintype.card r.Wire + Fintype.card work.Wire ≤ 200*w^2+47*w := by
      rw [← Fintype.card_sum (α := r.Wire) (β := work.Wire)]
      exact coreWidth.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left liveBound 2))
        (Nat.mul_le_mul_left _ liveBound))
    have resourceWidth : Fintype.card r.Wire = Fintype.card L + Fintype.card F+1+Fintype.card u.resource.Wire := by
      rw [show Fintype.card u.resource.Wire = s.resourceWidths.sum from s.resource_width]
      exact final_width label p s
    have flagWidth : Fintype.card flags.Wire = 1+Fintype.card F := by
      change Fintype.card (Unit ⊕ F) = _
      rw [Fintype.card_sum,Fintype.card_unit]
    have outerWidth : Fintype.card L + @Fintype.card outer.Wire outer.finite ≤
        69*Fintype.card L+86*(Fintype.card L)^2 := by
      rw [← @Fintype.card_sum L outer.Wire _ outer.finite]
      exact boundarySpec.2.2
    change @Fintype.card (L ⊕ aux.Wire) (@instFintypeSum L aux.Wire _ aux.finite) ≤ _
    rw [@Fintype.card_sum L aux.Wire _ aux.finite,register_sum_card outer flaggedWork,
      register_sum_card flags resources,register_sum_card u.resource work,flagWidth]
    change _ ≤ 69*Fintype.card L+86*(Fintype.card L)^2 + (200*w^2+47*w)
    omega

theorem certified_relayed_banks_layout (label : L → Flags F) (p : Program L) (r : Register)
    (compiler : BankCompiler r.Wire) (layout : RelayLayout compiler)
    (ss : List (TerminalChain.Step r.Wire)) (small : ss.length ≤ 3)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords) :
    let n := Fintype.card L
    let w := Fintype.card r.Wire + turnWidthFactor compiler*(ss.map fun st => st.bank.length).sum
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 36 (s.prepDepths.foldr max 0) + layout.coreDepth +
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 69*n+86*n^2 + (200*w^2+47*w) := by
  obtain ⟨a,q,clean,d,w⟩ := certified_relayed_banks_overlap label p r compiler layout ss small arity hall s cliff
  exact ⟨a,q,clean,d.trans (Nat.add_le_add_right (Nat.add_le_add_left layout.live_output_le_core _) _),w⟩

theorem certified_relayed_banks_with (label : L → Flags F) (p : Program L) (r : Register)
    (compiler : BankCompiler r.Wire)
    (ss : List (TerminalChain.Step r.Wire)) (small : ss.length ≤ 3)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords) :
    let n := Fintype.card L
    let w := Fintype.card r.Wire + turnWidthFactor compiler*(ss.map fun st => st.bank.length).sum
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 36 (s.prepDepths.foldr max 0) + relayedCoreDepthWith compiler.bankDepth +
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 69*n+86*n^2 + (200*w^2+47*w) := by
  simpa only [native_layout_core] using
    certified_relayed_banks_layout label p r compiler (nativeRelayLayout compiler) ss small arity hall s cliff

theorem certified_relayed_banks (label : L → Flags F) (p : Program L) (r : Register)
    (ss : List (TerminalChain.Step r.Wire)) (small : ss.length ≤ 3)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords) :
    let n := Fintype.card L
    let w := Fintype.card r.Wire + 102450*(ss.map fun st => st.bank.length).sum
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 36 (s.prepDepths.foldr max 0) + relayedCoreDepth +
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 69*n+86*n^2 + (200*w^2+47*w) := by
  have factor : turnWidthFactor (nativeBankCompiler r.Wire) = 102450 := by
    change 25*(2+2^12) = 102450
    decide
  have core : relayedCoreDepthWith (nativeBankCompiler r.Wire).bankDepth = relayedCoreDepth := rfl
  simpa only [factor,core] using
    certified_relayed_banks_with label p r (nativeBankCompiler r.Wire) ss small arity hall s cliff

/-- The fixed extra factor accounts for transporting the terminal
work registers through the same relays as the live circuit. -/
def relayedWidthScale : ℕ := 8539^2+1

/-- Round the factor for additional bank workspace up in units of the
terminal register's width estimate. -/
def relayedWidthScaleWith (factor : ℕ) : ℕ := (1+(factor+11)/12)^2+1

theorem retained_relay_width (c : ActiveChain) (hc : c.Bounded) (v : Register) (widthFactor n : ℕ)
    (n_le : n ≤ Fintype.card (c.Register ⊕ v.Wire)) :
    let w := Fintype.card (c.Register ⊕ v.Wire) + widthFactor*c.sites
    let size := 12*c.sites + Fintype.card v.Wire
    69*n+86*n^2+(200*w^2+47*w) ≤ relayedWidthScaleWith widthFactor*(205*size+258*size^2+25*c.sites) := by
  let m := Fintype.card (c.Register ⊕ v.Wire)
  let w := m + widthFactor*c.sites
  let size := 12*c.sites + Fintype.card v.Wire
  have bound : m ≤ size := by
    rw [show m = _ from Fintype.card_sum (α := c.Register) (β := v.Wire)]
    exact Nat.add_le_add_right (c.register_width hc) _
  have logicalBound : n ≤ size := n_le.trans bound
  let factor := widthFactor
  let q := (factor+11)/12
  have round : factor ≤ 12*q := by
    have div := Nat.div_add_mod (factor+11) 12
    have rem := Nat.mod_lt (factor+11) (by decide : 0 < 12)
    dsimp [q]
    omega
  have sitesBound : factor*c.sites ≤ q*size := calc
    _ ≤ (12*q)*c.sites := Nat.mul_le_mul_right _ round
    _ = q*(12*c.sites) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have fits : w ≤ (1+q)*size := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add bound sitesBound
  have qSquare : 1+q ≤ (1+q)^2 := by nlinarith
  have linear := fits.trans (Nat.mul_le_mul_right size qSquare)
  have square : w^2 ≤ (1+q)^2*size^2 := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left fits 2
  have logicalSquare := Nat.pow_le_pow_left logicalBound 2
  let base := 205*size+258*size^2+25*c.sites
  have outside : 69*n+86*(n)^2 ≤ base := by
    dsimp only [base]
    omega
  have relays : 200*w^2+47*w ≤ (1+q)^2*base := calc
    _ ≤ 200*((1+q)^2*size^2)+47*((1+q)^2*size) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ square) (Nat.mul_le_mul_left _ linear)
    _ = (1+q)^2*(47*size+200*size^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp only [base]; omega)
  change 69*n+86*(n)^2 + (200*w^2+47*w) ≤ ((1+q)^2+1)*base
  rw [Nat.add_mul,one_mul,Nat.add_comm ((1+q)^2*base)]
  exact Nat.add_le_add outside relays

theorem certified_relayed_retained_overlap (label : L → Flags F) (p : Program L) (c : ActiveChain)
    (hc : c.Bounded) (terminal : c.banks.length ≤ 3) (v : Register)
    (compiler : BankCompiler ((terminalRegister c).sum v).Wire) (layout : RelayLayout compiler)
    (s : Chain (flagged label p) (banks ((terminalRegister c).sum v) (c.steps.map (retain v))))
    (cliff : s.cliffords) :
    let size := 12*c.sites + Fintype.card v.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 36 (s.prepDepths.foldr max 0) + layout.liveOutputDepth +
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ relayedWidthScaleWith (turnWidthFactor compiler) * (205*size+258*size^2+25*c.sites) := by
  obtain ⟨count,arity,hadamard⟩ := retained_terminal_limits c hc terminal v
  obtain ⟨a,q,clean,dep,width⟩ := certified_relayed_banks_overlap label p _ compiler layout _ count arity hadamard s cliff
  rw [retained_sites] at width
  refine ⟨a,q,clean,dep,width.trans ?_⟩
  apply retained_relay_width c hc v _ _
  have eq : Fintype.card (c.Register ⊕ v.Wire) = Fintype.card L + Fintype.card F+1+s.resourceWidths.sum :=
    final_width label p s
  omega

theorem certified_relayed_retained_layout (label : L → Flags F) (p : Program L) (c : ActiveChain)
    (hc : c.Bounded) (terminal : c.banks.length ≤ 3) (v : Register)
    (compiler : BankCompiler ((terminalRegister c).sum v).Wire) (layout : RelayLayout compiler)
    (s : Chain (flagged label p) (banks ((terminalRegister c).sum v) (c.steps.map (retain v))))
    (cliff : s.cliffords) :
    let size := 12*c.sites + Fintype.card v.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 36 (s.prepDepths.foldr max 0) + layout.coreDepth +
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ relayedWidthScaleWith (turnWidthFactor compiler) * (205*size+258*size^2+25*c.sites) := by
  obtain ⟨a,q,clean,d,w⟩ := certified_relayed_retained_overlap label p c hc terminal v compiler layout s cliff
  exact ⟨a,q,clean,d.trans (Nat.add_le_add_right (Nat.add_le_add_left layout.live_output_le_core _) _),w⟩

theorem certified_relayed_retained_with (label : L → Flags F) (p : Program L) (c : ActiveChain)
    (hc : c.Bounded) (terminal : c.banks.length ≤ 3) (v : Register)
    (compiler : BankCompiler ((terminalRegister c).sum v).Wire)
    (s : Chain (flagged label p) (banks ((terminalRegister c).sum v) (c.steps.map (retain v))))
    (cliff : s.cliffords) :
    let size := 12*c.sites + Fintype.card v.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 36 (s.prepDepths.foldr max 0) + relayedCoreDepthWith compiler.bankDepth +
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ relayedWidthScaleWith (turnWidthFactor compiler) * (205*size+258*size^2+25*c.sites) := by
  simpa only [native_layout_core] using
    certified_relayed_retained_layout label p c hc terminal v compiler (nativeRelayLayout compiler) s cliff

theorem certified_relayed_retained (label : L → Flags F) (p : Program L) (c : ActiveChain)
    (hc : c.Bounded) (terminal : c.banks.length ≤ 3) (v : Register)
    (s : Chain (flagged label p) (banks ((terminalRegister c).sum v) (c.steps.map (retain v))))
    (cliff : s.cliffords) :
    let size := 12*c.sites + Fintype.card v.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 36 (s.prepDepths.foldr max 0) + relayedCoreDepth +
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ relayedWidthScale * (205*size+258*size^2+25*c.sites) := by
  let compiler := nativeBankCompiler ((terminalRegister c).sum v).Wire
  have core : relayedCoreDepthWith compiler.bankDepth = relayedCoreDepth := rfl
  have width : relayedWidthScaleWith (turnWidthFactor compiler) = relayedWidthScale := by
    change relayedWidthScaleWith (25*(2+2^12)) = relayedWidthScale
    decide
  simpa only [core,width] using certified_relayed_retained_with label p c hc terminal v compiler s cliff

end

end DepthReduction.Efficient.Turn
