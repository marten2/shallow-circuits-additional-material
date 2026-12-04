module

public import DepthReduction.EntranceAmplitude

/-! # Fresh-register kernel of a native paper pass

All dependence on the previous register factors through the entrance Pauli
words. At every scheduled bank, both the active and omitted Fourier ports
refer to the fresh register. -/

@[expose] public section
namespace DepthReduction.Paper.Composition.RoundState
open Circuit TerminalChain HiddenCuts NativeBank Pairing
noncomputable section
variable (s : RoundState)

private theorem rename_chain {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (e : I ↪ J) (f : J ↪ K) (g : Gate I) : (g.rename e).rename f = g.rename (e.trans f) := by
  cases g <;> simp [Gate.rename,Finset.map_map]

def hiddenPorts (j : ℕ) := (Finset.univ.filter (fun w => s.hiddenCut j w)).toList

theorem hiddenRight (j : ℕ) {w : s.advance.spectators.Wire} (h : w ∈ s.hiddenPorts j) :
    ∃ q : s.fresh.Wire, Sum.inr q = s.layout (.inr w) := by
  have yes : s.hiddenCut j w = true := by simpa [hiddenPorts] using h
  rcases w with ⟨w,hw⟩
  rcases w with o|q
  · cases yes
  · exact ⟨q,rfl⟩

def hiddenPortsFresh (j : ℕ) : List s.fresh.Wire :=
  (s.hiddenPorts j).attach.map fun x => (s.hiddenRight j x.property).choose

private theorem hiddenPort_names (j : ℕ) :
    (s.hiddenPortsFresh j).map Sum.inr = (s.hiddenPorts j).map (fun w => s.layout (.inr w)) := by
  simp only [hiddenPortsFresh,List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val (s.hiddenPorts j)]
  simp only [List.map_map]
  apply List.map_congr_left
  intro w _
  exact (s.hiddenRight j w.property).choose_spec

def activePort : s.advance.chain.Register ↪ s.fresh.Wire := RoundLayout.activeFresh _ _

def freshGates (j : ℕ) (st : Step s.advance.chain.Register) : List (Gate s.fresh.Wire) :=
  st.boundary.gates.map (Gate.rename s.activePort) ++ (s.hiddenPortsFresh j).map Gate.H

private def middleStep (j : ℕ) (st : Step s.advance.chain.Register) : Step (s.old.sum s.fresh).Wire :=
  renameStep s.layout ⟨(retain s.advance.spectators st).bank,parallelLayer st.boundary (boundary (s.hiddenCut j))⟩

private theorem middleGates (j : ℕ) (st : Step s.advance.chain.Register) :
    (s.middleStep j st).boundary.gates = (s.freshGates j st).map (Gate.rename Function.Embedding.inr) := by
  have eq₁ (g : Gate s.advance.chain.Register) :
      (g.rename Function.Embedding.inl).rename s.layout.toEmbedding =
        (g.rename s.activePort).rename Function.Embedding.inr := by
    rw [rename_chain,rename_chain]; rfl
  have eq₂ := congrArg (List.map (Gate.H : (s.old.sum s.fresh).Wire → Gate (s.old.sum s.fresh).Wire)) (s.hiddenPort_names j)
  simp only [List.map_map,Function.comp_def] at eq₂
  simp only [middleStep,renameStep,parallelLayer,Layer.rename,List.map_append,List.map_map,freshGates,
    Function.comp_def,eq₁]
  congr 1
  simp only [boundary,List.map_map,Function.comp_def,Gate.rename]
  convert! eq₂.symm using 1

def freshBank (st : Step s.advance.chain.Register) : Bank.Poly s.fresh.Wire :=
  st.bank.map (List.map s.activePort)

private theorem middleBank (j : ℕ) (st : Step s.advance.chain.Register) :
    (s.middleStep j st).bank = (s.freshBank st).map (List.map Sum.inr) := by
  change (st.bank.map (List.map Sum.inl)).map (List.map s.layout) = (st.bank.map (List.map s.activePort)).map (List.map Sum.inr)
  simp only [List.map_map,Function.comp_def]; rfl

private theorem bank_inr {O R : Type} (p : Bank.Poly R) (ψ : Ket O) (η : Ket R) :
    NativeBank.action (p.map (List.map Sum.inr)) (tensor ψ η) = tensor ψ (NativeBank.action p η) := by
  funext x
  have eq : Bank.eval (p.map (List.map Sum.inr)) x = Bank.eval p (x ∘ Sum.inr) := by
    induction p with
    | nil => rfl
    | cons t ts ih =>
      change xor _ (Bank.eval (ts.map (List.map Sum.inr)) x) = xor _ (Bank.eval ts _)
      rw [ih]; simp [List.all_map]
  simp [NativeBank.action,tensor,eq,mul_left_comm]

def freshAction (j : ℕ) (st : Step s.advance.chain.Register) (η : Ket s.fresh.Wire) : Ket s.fresh.Wire :=
  sweep (s.freshGates j st) (NativeBank.action (s.freshBank st) η)

private theorem step_right (j : ℕ) (st : Step s.advance.chain.Register) (ψ : Ket s.old.Wire) (η : Ket s.fresh.Wire) :
    action (s.middleStep j st) (tensor ψ η) = tensor ψ (s.freshAction j st η) := by
  change sweep _ (NativeBank.action _ (tensor ψ η)) = _
  rw [middleBank,bank_inr,middleGates,← RoundEntrance.Placed.pad_serial,parallel_run,run_nil,run_serial]
  rfl

def freshMiddle : ℕ → List (Step s.advance.chain.Register) → Ket s.fresh.Wire → Ket s.fresh.Wire
  | _,[],η => η
  | j,st :: ss,η => freshMiddle (j+1) ss (freshAction s j st η)

private theorem middle_right (j : ℕ) (ss : List (Step s.advance.chain.Register)) (ψ : Ket s.old.Wire) (η : Ket s.fresh.Wire) :
    execute ((scheduled s.advance.spectators s.hiddenCut j ss).map (renameStep s.layout)) (tensor ψ η) =
      tensor ψ (s.freshMiddle j ss η) := by
  induction ss generalizing j η with
  | nil => rfl
  | cons st ss ih =>
    change execute _ (action (s.middleStep j st) (tensor ψ η)) = _
    rw [step_right,ih]
    rfl

theorem scheduled_tensor (ψ : Ket s.old.Wire) (η : Ket s.fresh.Wire) :
    execute s.scheduledSteps (tensor ψ η) = tensor ψ (s.freshMiddle 1 s.advance.chain.steps η) :=
  s.middle_right 1 _ ψ η

def readColumn (t : s.fresh.Wire → Bool) : Ket s.fresh.Wire :=
  run (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut) (s.freshMiddle 1 s.advance.chain.steps (s.freshColumn t))

/-- Native coefficient of the complete preparation, entrance, scheduled bank
chain and terminal readout, leaving an ordered Pauli word on the old data. -/
theorem measuredEntry_amplitude (x y : s.old.Wire → Bool) (r : s.fresh.Wire → Bool) :
    s.measuredEntry x (Sum.elim y r) =
      ∑ t, (s.initialWeight t * s.readColumn t r) * ExtractionClifford.word s.inputAxes t (basis x) y := by
  rw [measuredEntry,s.preparedEntry_sum,← executeLinear_apply,map_sum,← linearRun_apply,map_sum]
  simp only [map_smul,executeLinear_apply,linearRun_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [s.scheduled_tensor,terminalRead]
  have pair := parallel_run ([] : Program s.old.Wire) (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut : Program s.fresh.Wire) (ExtractionClifford.word s.inputAxes t (basis x)) (s.freshMiddle 1 s.advance.chain.steps (s.freshColumn t))
  apply (congrArg (fun k : Ket (s.old.sum s.fresh).Wire => s.initialWeight t * k (Sum.elim y r)) pair).trans
  change s.initialWeight t * (ExtractionClifford.word s.inputAxes t (basis x) y * s.readColumn t r) = _
  ring

end
end DepthReduction.Paper.Composition.RoundState
