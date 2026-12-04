module

public import DepthReduction.RoundLayout
public import DepthReduction.PaperCompiled
public import DepthReduction.PaperWidth

/-! # Composing rounds on the physical register

The old alphabet may be infinite. The old circuit acts on the finite support
of its banks together with the physical spectators carried from earlier
rounds. The next layout uses the actual names of the rewritten banks.
-/

@[expose] public section
namespace DepthReduction.Paper.Composition
open Circuit TerminalChain Pairing.RoundLayout

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def renameStep (e : I ≃ J) (st : Step I) : Step J :=
  ⟨st.bank.map (List.map e),st.boundary.rename e.toEmbedding⟩

omit [DecidableEq I] [DecidableEq J] in
private theorem rename_phase (e : I ≃ J) (p : Bank.Poly I) (x : J → Bool) :
    Bank.eval (p.map (List.map e)) x = Bank.eval p (x ∘ e) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change xor _ (Bank.eval (p.map (List.map e)) x) = xor _ (Bank.eval p _)
    rw [ih]; simp [List.all_map]

theorem rename_step_action (e : I ≃ J) (st : Step I) (ψ : Ket I) :
    action (renameStep e st) (relabel e ψ) = relabel e (action st ψ) := by
  have diagonal : NativeBank.action (renameStep e st).bank (relabel e ψ) =
      relabel e (NativeBank.action st.bank ψ) := by
    funext x; simp [NativeBank.action,relabel,renameStep,rename_phase]
  rw [action,diagonal]
  exact rename_run e [st.boundary] _

theorem rename_execute (e : I ≃ J) (ss : List (Step I)) (ψ : Ket I) :
    execute (ss.map (renameStep e)) (relabel e ψ) = relabel e (execute ss ψ) := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih =>
    change execute _ (action (renameStep e st) (relabel e ψ)) = _
    rw [rename_step_action,ih]; rfl

structure RoundState where
  chain : ActiveChain
  spectators : Composition.Register

namespace RoundState
noncomputable section

abbrev old (s : RoundState) := (terminalRegister s.chain).sum s.spectators
abbrev steps (s : RoundState) := s.chain.steps.map (retain s.spectators)
abbrev model (s : RoundState) := banks s.old s.steps

noncomputable def fresh (s : RoundState) : Composition.Register :=
  ⟨Fresh s.chain.banks s.chain.cut,inferInstance,Classical.decEq _⟩

noncomputable def advance (s : RoundState) : RoundState :=
  ⟨Paper.step s.chain,
    ⟨OverSpectator s.chain.banks s.chain.cut s.old.Wire,inferInstance,Classical.decEq _⟩⟩

noncomputable def layout (s : RoundState) : s.advance.old.Wire ≃ (s.old.sum s.fresh).Wire :=
  splitOver s.chain.banks s.chain.cut s.old.Wire

/-- The generated bank list and its actual H boundaries placed on the named
register. The placement sends every active literal to the layout's embedding. -/
noncomputable def namedSteps (s : RoundState) : List (Step (s.old.sum s.fresh).Wire) :=
  s.advance.steps.map (renameStep s.layout)

theorem named_execute (s : RoundState) (ψ : Ket s.advance.old.Wire) :
    execute s.namedSteps (relabel s.layout ψ) = relabel s.layout (execute s.advance.steps ψ) :=
  rename_execute _ _ _

theorem named_bank (s : RoundState) (st : Step (Paper.step s.chain).Register) :
    (renameStep s.layout (retain s.advance.spectators st)).bank =
      st.bank.map (List.map fun w => s.layout (.inl w)) := by
  simp [renameStep,retain,List.map_map,Function.comp_def]

/-- The contraction on the actual finite physical alphabet is the one-step
hypothesis. Its result is a single common record for arbitrary old states. -/
structure Physical (s : RoundState) where
  prepare : Program s.fresh.Wire
  enter : Program (s.old.sum s.fresh).Wire
  leave : Program (s.old.sum s.fresh).Wire
  records : Ket s.fresh.Wire
  contract : ∀ ψ, run leave (execute s.namedSteps (run enter
    (tensor ψ (run prepare (NativeBank.basis fun _ => false))))) =
    tensor (execute s.steps ψ) records
  enterClifford : CliffordProgram enter
  leaveClifford : CliffordProgram leave
  unprepare : Program s.fresh.Wire := Inverse.program prepare
  returns : run unprepare (run prepare (NativeBank.basis fun _ => false)) =
    NativeBank.basis fun _ => false := by exact Inverse.cancel _ _

private theorem unlabel {I J : Type} (e : I ≃ J) (ψ : Ket I) : relabel e.symm (relabel e ψ) = ψ := by
  funext y; apply congrArg ψ; funext i; simp [Function.comp_def]

theorem Physical.transported (s : RoundState) (r : Physical s) (ψ : Ket s.old.Wire) :
    run (r.leave.map (Layer.rename s.layout.symm.toEmbedding)) (execute s.advance.steps
      (run (r.enter.map (Layer.rename s.layout.symm.toEmbedding))
        (relabel s.layout.symm (tensor ψ (run r.prepare (NativeBank.basis fun _ => false)))))) =
      relabel s.layout.symm (tensor (execute s.steps ψ) r.records) := by
  rw [rename_run]
  have eq (φ) : execute s.advance.steps (relabel s.layout.symm φ) =
      relabel s.layout.symm (execute s.namedSteps φ) := by
    have h := s.named_execute (relabel s.layout.symm φ)
    have cancel : relabel s.layout (relabel s.layout.symm φ) = φ := unlabel s.layout.symm φ
    rw [cancel] at h
    rw [h,unlabel]
  rw [eq,rename_run,r.contract]

noncomputable def Physical.pass (s : RoundState) (r : Physical s) : Pass s.model s.advance.model where
  resource := s.fresh
  layout := s.layout.symm
  prep := r.prepare
  before := r.enter.map (Layer.rename s.layout.symm.toEmbedding)
  after := r.leave.map (Layer.rename s.layout.symm.toEmbedding)
  transcript := r.records
  correct := r.transported s
  unprep := r.unprepare
  restores := r.returns

theorem Physical.pass_cliffords (s : RoundState) (r : Physical s) : (r.pass s).cliffords :=
  ⟨r.enterClifford.rename _,r.leaveClifford.rename _⟩

theorem chain_after (s : RoundState) (j : ℕ) : (advance^[j] s).chain = Paper.step^[j] s.chain := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact congrArg Paper.step ih

/-- Compose the first n actual pairing rounds. The physical contraction is
required on exactly these rounds. The new resource count is exact, and all
preparations, including the initial chain's, retain the same depth cap. -/
theorem build {x : Active} (s : RoundState) (seed : Chain x s.model) (hs : seed.cliffords)
    (P : ℕ) (hP : seed.prepDepths.foldr max 0 ≤ P) (U : ℕ) (hU : seed.unprepDepths.foldr max 0 ≤ U)
    (n : ℕ) (round : ∀ i : Fin n, Physical (advance^[i.val] s))
    (bounded : ∀ i, depth (round i).prepare ≤ P) (undone : ∀ i, depth (round i).unprepare ≤ U) :
    ∃ chain : Chain x (advance^[n] s).model, chain.cliffords ∧ chain.prepDepths.foldr max 0 ≤ P ∧
      chain.unprepDepths.foldr max 0 ≤ U ∧
      chain.resourceWidths.sum = seed.resourceWidths.sum + ∑ i : Fin n, Fintype.card (advance^[i.val] s).fresh.Wire := by
  induction n with
  | zero => exact ⟨seed,hs,hP,hU,by simp⟩
  | succ n ih =>
    obtain ⟨prev,hc,hd,hu,hw⟩ := ih (fun i => round i.castSucc) (fun i => bounded i.castSucc)
      (fun i => undone i.castSucc)
    let current := advance^[n] s
    let r : Physical current := round (Fin.last n)
    rw [Function.iterate_succ_apply']
    refine ⟨prev.snoc (r.pass current),⟨hc,r.pass_cliffords current⟩,?_,?_,?_⟩
    · change max (depth r.prepare) (prev.prepDepths.foldr max 0) ≤ P
      exact max_le (bounded (Fin.last n)) hd
    · change max (depth r.unprepare) (prev.unprepDepths.foldr max 0) ≤ U
      exact max_le (undone (Fin.last n)) hu
    · change Fintype.card current.fresh.Wire + prev.resourceWidths.sum = _
      rw [hw,Fin.sum_univ_castSucc]
      simp only [Fin.val_last,Fin.val_castSucc,current]
      omega

end
end RoundState
end DepthReduction.Paper.Composition
