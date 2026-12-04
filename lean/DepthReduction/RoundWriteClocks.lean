module

public import DepthReduction.RoundPreparation
public import DepthReduction.CutKernel

/-! # The two exterior clocks for private and terminal writes

The private write bits are read at the cut, and the terminal controls are
read after the last bank. Neither record is initially classical. This
module generates their normalized plus preparation and the final change of
basis on terminal controls on the finite physical layout.
-/

@[expose] public section
namespace DepthReduction.Pairing.RoundWriteClocks
open Circuit NativeBank Slots RoundLayout TerminalChain

def startBit : Wire → Bool
  | .write .. | .terminal .. => true
  | _ => false

def endBit : Wire → Bool
  | .terminal .. => true
  | _ => false

def onFresh {N : Type} {names : Finset Wire} (kind : Wire → Bool) : (↥names ⊕ N) → Bool
  | .inl w => kind w.val
  | .inr _ => false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

noncomputable def targets (kind : Wire → Bool) : Finset (Fresh ps cut) :=
  Finset.univ.filter (fun q : Fresh ps cut => onFresh kind q = true)

theorem mem_targets (kind : Wire → Bool) (q : Fresh ps cut) :
    q ∈ targets ps cut kind ↔ onFresh kind q = true := by simp [targets]

noncomputable def clock (qs : Finset W) [Fintype W] [DecidableEq W] : Program W :=
  [boundary (fun q => decide (q ∈ qs))]

theorem clock_entry [Fintype W] [DecidableEq W] (qs : Finset W) (x y : W → Bool) :
    run (clock qs) (basis x) y = CutKernel.entries qs x y := by
  let st : CutKernel.Tick W := ⟨[],qs⟩
  have h := CutKernel.basis_entry [st] (by simp [CutKernel.Fresh,st]) x y
  have idbank : NativeBank.action ([] : Bank.Poly W) (basis x) = basis x := by
    funext w; simp [NativeBank.action,Bank.eval,phase]
  change run (clock qs) (NativeBank.action [] (basis x)) y = phase (Bank.eval [] _) * CutKernel.entries (∅ ∪ qs) x y at h
  simpa only [idbank,Bank.eval,List.foldr_nil,phase,Bool.false_eq_true,ite_false,one_mul,Finset.empty_union] using h

noncomputable def prepare : Program (Fresh ps cut) := clock (targets ps cut startBit)
noncomputable def readTerminal : Program (Fresh ps cut) := clock (targets ps cut endBit)

theorem depth_clocks : depth (prepare ps cut) = 1 ∧ depth (readTerminal ps cut) = 1 := ⟨rfl,rfl⟩

/-- Uniform amplitudes on the actual initial write and terminal qubits;
every other fresh wire remains in its initial computational basis state. -/
theorem prepare_amplitude (y : Fresh ps cut → Bool) :
    run (prepare ps cut) (basis fun _ => false) y =
      ∏ w, if w ∈ targets ps cut startBit then scale else if y w = false then 1 else 0 := by
  rw [prepare,clock_entry]; simp [CutKernel.entries,phase]

/-- Full final terminal-H kernel including arbitrary spectator entanglement.
The input can already contain correlated records from all preceding banks. -/
theorem read_amplitude (ψ : Ket (Fresh ps cut)) (y : Fresh ps cut → Bool) :
    run (readTerminal ps cut) ψ y = ∑ x, ψ x * CutKernel.entries (targets ps cut endBit) x y := by
  classical
  have e : ψ = ∑ x, ψ x • basis x := by funext t; simp [basis,Finset.sum_apply,mul_ite]
  rw [← linearRun_apply]
  calc
    _ = linearRun (readTerminal ps cut) (∑ x, ψ x • basis x) y := congrArg (fun f => linearRun _ f y) e
    _ = _ := by simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearRun_apply,readTerminal,clock_entry]

theorem terminal_selected (a : Axis ps) :
    terminal ps cut a ∈ (targets ps cut endBit).image (Sum.inr : Fresh ps cut → RoundLayout.Register ps cut) := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨_,?_,rfl⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,rfl⟩

theorem write_at_own_cut (s : SiteId) (i : ℕ) (dest : Option SiteId) :
    nextCut (s.bank/2+1) (.write s i dest) = true ∧ endBit (.write s i dest) = false := by simp [nextCut,endBit]

end DepthReduction.Pairing.RoundWriteClocks
