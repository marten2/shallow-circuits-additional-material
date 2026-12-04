module

public import DepthReduction.Efficient.NamedHandoff
public import DepthReduction.Efficient.RelayExitPrefill

/-! # The second relay with one retirement clock deferred -/

@[expose] public section
namespace DepthReduction.Efficient.Relay.ExitPrefill

open Circuit Seed Seed.Native

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

def bellCorrection (p : Program (Fin n)) : Program (RelayRegister n) :=
  parallel (bellProgram id) [] ++ correction p

theorem bell_correction_depth (p : Program (Fin n)) : depth (bellCorrection p) = 6 := rfl

def correctionExchange : RelayRegister n ≃ RelayRegister n :=
  Equiv.sumCongr (Equiv.refl _) swapMask

theorem bell_correction_exact (p : Program (Fin n)) (ψ : Ket (RelayRegister n)) :
    relabel correctionExchange (run (bellCorrection p ++ [parallelLayer idle flipLayer]) ψ) =
      run (liveProgram p) ψ := by
  simp only [bellCorrection, liveProgram, List.append_assoc, run_append]
  exact exact p _

private theorem rename_trans {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e : A ↪ B) (f : B ↪ C) (g : Gate A) : (g.rename e).rename f = g.rename (e.trans f) := by
  cases g <;> simp [Gate.rename, Finset.map_map]

private theorem layer_eq {A : Type} [DecidableEq A] {l r : Circuit.Layer A}
    (h : l.gates = r.gates) : l = r := by
  cases l
  cases r
  cases h
  rfl

private theorem left_only {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) :
    parallel p ([] : Program B) = p.map (parallelLayer · idle) := by
  cases p <;> rfl

private theorem left_only_append {A B : Type} [DecidableEq A] [DecidableEq B] (p q : Program A) :
    parallel (p ++ q) ([] : Program B) = parallel p [] ++ parallel q [] := by
  simp only [left_only, List.map_append]

private theorem relabel_back {A B : Type} (e : A ≃ B) (φ : Ket A) :
    relabel e.symm (relabel e φ) = φ := by
  funext w
  apply congrArg φ
  funext j
  simp [Function.comp_def]

private theorem overlap_map {A B C W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq W]
    (e : W ≃ B ⊕ C) (a : A ≃ B) (p : Program A) :
    ScheduleGlues.overlap e (p.map (Layer.rename a.toEmbedding)) [] =
      ScheduleGlues.overlap (e.trans (Equiv.sumCongr a.symm (Equiv.refl C))) p [] := by
  simp only [ScheduleGlues.overlap, left_only, List.map_map]
  apply List.map_congr_left
  intro l _
  apply layer_eq
  simp only [Function.comp_apply, parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil,
    List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_apply, rename_trans]
  apply congrArg (fun f : A ↪ W => g.rename f)
  ext x
  rfl

private theorem parallel_bell_exchange {K : Type} [DecidableEq K] [Fintype K]
    (p : Program (Fin n)) (φ : Ket (RelayRegister n ⊕ K)) :
    relabel (Equiv.sumCongr correctionExchange (Equiv.refl K))
      (run (parallel (bellCorrection p ++ [parallelLayer idle flipLayer]) []) φ) =
        run (parallel (liveProgram p) []) φ := by
  funext w
  let x := w ∘ Sum.inl
  let k := w ∘ Sum.inr
  have split : Sum.elim x k = w := by funext i; cases i <;> rfl
  rw [← split]
  have exchange : Sum.elim x k ∘ Equiv.sumCongr correctionExchange (Equiv.refl K) =
      Sum.elim (x ∘ correctionExchange) k := by funext i; cases i <;> rfl
  simp only [relabel, exchange]
  change Spectator.slice (run (parallel (bellCorrection p ++ [parallelLayer idle flipLayer]) []) φ)
    k (x ∘ correctionExchange) = Spectator.slice (run (parallel (liveProgram p) []) φ) k x
  rw [Spectator.parallel_slice, Spectator.parallel_slice]
  exact congrFun (bell_correction_exact p (Spectator.slice φ k)) x

variable (s : Exterior n)

abbrev ExitRest := s.OutWork ⊕ (s.InWork ⊕ Retired n)

def exitArrangement : s.Physical ≃ RelayRegister n ⊕ ExitRest s :=
  s.exitLayout.trans (Equiv.sumCongr relayInputLayout (Equiv.refl _))

/-- The output or retirement wire named by the second relay's correction circuit. -/
def coreInto : Core n ↪ s.Physical :=
  (Function.Embedding.inr.trans Function.Embedding.inl).trans (exitArrangement s).symm.toEmbedding

def exchange : s.Physical ≃ s.Physical :=
  (exitArrangement s).trans ((Equiv.sumCongr correctionExchange (Equiv.refl _)).trans (exitArrangement s).symm)

def exitHandoffLayout : s.Physical ≃ Fin n ⊕ (Fin n ⊕ HandoffRest s) :=
  (exchange s).trans s.handoffLayout

def leaveFront : Program s.Physical :=
  ScheduleGlues.overlap (exitArrangement s) (bellCorrection s.last) []

def leaveRear : Layer s.Physical := flipLayer.rename (coreInto s)

def exitHandoff (m : Program (Fin n)) : Program s.Physical :=
  s.enter ++ ScheduleGlues.overlap s.middleLayout (s.middle m) (cleanup s.first) ++ leaveFront s

theorem leave_front_depth : depth (leaveFront s) = 6 := by
  rw [leaveFront, ScheduleGlues.overlap_depth, bell_correction_depth]
  rfl

theorem exit_handoff_depth (m : Program (Fin n)) :
    depth (exitHandoff s m) = 13 + max (depth m) 5 := by
  have dep := ScheduleGlues.overlap_depth s.middleLayout (s.middle m) (cleanup s.first)
  rw [s.middle_depth, cleanup_depth] at dep
  have en := s.enter_depth
  have ex := leave_front_depth s
  simp only [exitHandoff, depth, List.length_append] at *
  omega

theorem leave_front_exact (φ : Ket s.Physical) :
    relabel (exchange s) (run (leaveFront s ++ [leaveRear s]) φ) = run s.leave φ := by
  let _ : DecidableEq s.OutWork := FastCliffordState.workWEq _ (choi_clifford s.last s.last_clifford)
  let _ : DecidableEq s.InWork := FastCliffordState.workWEq _ (choi_clifford s.first s.first_clifford)
  let _ : DecidableEq (ExitRest s) := inferInstanceAs
    (DecidableEq (s.OutWork ⊕ (s.InWork ⊕ Retired n)))
  let _ : Fintype s.OutWork := FastCliffordState.workWFinite _ (choi_clifford s.last s.last_clifford)
  let _ : Fintype s.InWork := FastCliffordState.workWFinite _ (choi_clifford s.first s.first_clifford)
  let _ : Fintype (ExitRest s) := inferInstanceAs (Fintype (s.OutWork ⊕ (s.InWork ⊕ Retired n)))
  let a := exitArrangement s
  have last : s.leave = ScheduleGlues.overlap a (liveProgram s.last) [] :=
    overlap_map s.exitLayout relayInputLayout.symm _
  have both : leaveFront s ++ [leaveRear s] =
      ScheduleGlues.overlap a (bellCorrection s.last ++ [parallelLayer idle flipLayer]) [] := by
    simp only [leaveFront, ScheduleGlues.overlap, left_only_append, List.map_append]
    congr 1
    congr 1
    apply layer_eq
    simp only [leaveRear, coreInto, parallelLayer, Layer.rename, idle, List.map_nil,
      List.nil_append, List.append_nil, List.map_map]
    apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, rename_trans, a]
  rw [both, last, ScheduleGlues.overlap, ScheduleGlues.overlap]
  conv_lhs => arg 2; arg 2; rw [← relabel_back a φ]
  conv_rhs => arg 2; rw [← relabel_back a φ]
  rw [rename_run, rename_run]
  have move (χ : Ket (RelayRegister n ⊕ ExitRest s)) :
      relabel (exchange s) (relabel a.symm χ) = relabel a.symm
        (relabel (Equiv.sumCongr correctionExchange (Equiv.refl _)) χ) := by
    funext x
    apply congrArg χ
    funext j
    simp [Function.comp_def, exchange, a]
  rw [move, parallel_bell_exchange]

theorem exit_handoff_exact (m : Program (Fin n)) (φ : Ket s.Physical) :
    relabel (exitHandoffLayout s) (run (exitHandoff s m ++ [leaveRear s]) φ) =
      relabel s.handoffLayout (run (s.handoff m) φ) := by
  simp only [exitHandoffLayout, exitHandoff, Exterior.handoff, List.append_assoc, run_append]
  change relabel s.handoffLayout (relabel (exchange s) (run [leaveRear s]
      (run (leaveFront s) _))) = _
  rw [← run_append, leave_front_exact]

theorem exit_layout_old (i : Fin n) : exitHandoffLayout s (.inl i) = .inr (.inl i) := rfl

theorem exit_layout_live (i : Fin n) :
    exitHandoffLayout s (coreInto s (.inr (.inl (.inl i)))) = .inl i := rfl

section Named

variable {W : Type} [Fintype W] [DecidableEq W]
variable (t : Exterior (Fintype.card W))

def numbering : (W ⊕ t.Scratch) ≃ t.Physical :=
  Equiv.sumCongr (Fintype.equivFin W) (Equiv.refl _)

def unnumberOutput : Fin (Fintype.card W) ⊕ (Fin (Fintype.card W) ⊕ HandoffRest t) ≃
    W ⊕ (W ⊕ HandoffRest t) :=
  Equiv.sumCongr (Fintype.equivFin W).symm (Equiv.sumCongr (Fintype.equivFin W).symm (Equiv.refl _))

def namedCoreInto : Core (Fintype.card W) ↪ W ⊕ t.Scratch :=
  (coreInto t).trans (numbering t).symm.toEmbedding

def namedExitHandoff (m : Program W) : Program (W ⊕ t.Scratch) :=
  (exitHandoff t (GeneralClifford.numbered m)).map (Layer.rename (numbering t).symm.toEmbedding)

def namedLeaveRear : Layer (W ⊕ t.Scratch) := flipLayer.rename (namedCoreInto t)

def namedExitHandoffLayout : W ⊕ t.Scratch ≃ W ⊕ (W ⊕ HandoffRest t) :=
  (numbering t).trans ((exitHandoffLayout t).trans (unnumberOutput t))

theorem named_exit_handoff_depth (m : Program W) : depth (namedExitHandoff t m) = 13 + max (depth m) 5 := by
  have d : depth (GeneralClifford.numbered m) = depth m := List.length_map ..
  have h := exit_handoff_depth t (GeneralClifford.numbered m)
  rw [d] at h
  simpa only [namedExitHandoff, depth, List.length_map] using h

omit [DecidableEq W] in
theorem named_exit_layout_old (w : W) : namedExitHandoffLayout t (.inl w) = .inr (.inl w) := by
  simp [namedExitHandoffLayout, numbering, unnumberOutput, exit_layout_old]

omit [DecidableEq W] in
theorem named_exit_layout_live (i : Fin (Fintype.card W)) :
    namedExitHandoffLayout t (namedCoreInto t (.inr (.inl (.inl i)))) = .inl ((Fintype.equivFin W).symm i) := by
  simp [namedExitHandoffLayout, namedCoreInto, numbering, unnumberOutput, exit_layout_live]

theorem named_exit_handoff_exact (m : Program W) (φ : Ket (W ⊕ t.Scratch)) :
    relabel (namedExitHandoffLayout t) (run (namedExitHandoff t m ++ [namedLeaveRear t]) φ) =
      relabel (namedHandoffLayout t) (run (namedHandoff t m) φ) := by
  have rear : namedLeaveRear t = (leaveRear t).rename (numbering t).symm.toEmbedding := by
    apply layer_eq
    simp [namedLeaveRear, namedCoreInto, leaveRear, Layer.rename, List.map_map, Function.comp_def, rename_trans]
  let e := numbering t
  have returned (q : Program t.Physical) : relabel e (run (q.map (Layer.rename e.symm.toEmbedding)) φ) =
      run q (relabel e φ) := by
    have inverse (χ : Ket t.Physical) : relabel e (relabel e.symm χ) = χ := by
      simpa only [Equiv.symm_symm] using relabel_back e.symm χ
    rw [← relabel_back e φ, rename_run, inverse, relabel_back e]
  have schedule : namedExitHandoff t m ++ [namedLeaveRear t] =
      (exitHandoff t (GeneralClifford.numbered m) ++ [leaveRear t]).map
        (Layer.rename e.symm.toEmbedding) := by
    simp only [namedExitHandoff, rear, List.map_append, List.map_cons, List.map_nil, e]
  rw [schedule]
  change relabel (unnumberOutput t) (relabel (exitHandoffLayout t)
    (relabel e (run (((exitHandoff t (GeneralClifford.numbered m)) ++ [leaveRear t]).map
      (Layer.rename e.symm.toEmbedding)) φ))) =
    relabel (unnumberOutput t) (relabel t.handoffLayout (relabel e (run ((t.handoff
      (GeneralClifford.numbered m)).map (Layer.rename e.symm.toEmbedding)) φ)))
  rw [returned, returned, exit_handoff_exact]

end Named
end
end DepthReduction.Efficient.Relay.ExitPrefill
