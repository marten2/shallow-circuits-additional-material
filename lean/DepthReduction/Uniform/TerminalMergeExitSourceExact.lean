module

public import DepthReduction.Uniform.TerminalMergeExitSourceBytes
public import DepthReduction.Uniform.TerminalMergeExitSourceAction
public import DepthReduction.Uniform.CleanRenameRun

/-! # The source-emitted 22-clock collected exit

The wire chart reorders the decoded data and workspace only. The physical
action is the original selected exit on arbitrary ambient kets, including
entanglement with unused wires of the collected register.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode ExitCompile ExitTransfer TransferExecutor Manuscript

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem collectedCorrection_eq {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    ExitTransfer.program (ordinaryCollectedExitAxes p ord k) =
      (ordinaryExitChronology k).flatMap (ordinaryPlacedExitCorrection p ord k) := by
  unfold ordinaryCollectedExitAxes
  generalize ordinaryExitChronology k = order
  induction order with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons,List.flatMap_cons,← ih,← ordinaryPlacedExitAxes_program]
    simp only [ExitTransfer.program,Circuit.serial,List.flatMap_append,List.map_append]

/-- The compiler emits the native exit circuit itself. Its width is cubic
in the numbered collected width, and its action returns every added wire
to zero with phase one on every ambient data ket. -/
theorem ordinaryExitSource_exact_of_fits (C E k : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (valid : k ≤ ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 + 1)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (ordinaryMergeRoundCount.eval root 0) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let j := ordinaryMergeRoundCount.eval root 0
    let w := ordinaryCollectedDenseWidth p ord k
    let chart := ordinaryDenseCollectedChart p ord k
    ∃ (m : ℕ) (bytes : List Bool) (q : Program (Fin (LinearExitCircuit.width w+m))),
      let place := (sourceFrame w m).symm.toEmbedding.trans
        (chart.sumMap (Function.Embedding.refl (SourceWork w m)))
      ExitBytes.complete (ExitBytes.ordinaryWriter C E j k root) bytes ∧
      read bytes = some ⟨_,q⟩ ∧ depth q = 22 ∧ LinearExitCircuit.width w+m ≤ 2*w+(1+w)*w^2 ∧
      ∀ ξ, run (q.map (Layer.rename place)) (cleanInput ξ) =
        cleanInput (run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExit p ord k)) ξ) := by
  intro root j w chart
  obtain ⟨us,pre,trace,decoded,depthQ,width,sign,preAct,axisAct⟩ := ordinaryExitSourceBytes_of_fits C E k p ord valid fits
  let es := edgeList us
  let base := LinearExitCircuit.width w
  let room : w ≤ base := by simp [base,LinearExitCircuit.width]; omega
  let vp : w ≤ base+es.length := room.trans (Nat.le_add_right ..)
  let vl : base ≤ base+es.length := Nat.le_add_right ..
  let f := LinearExitCircuit.coefficients (linear us).symm
  let g := LinearExitCircuit.coefficients (linear us)
  let phase := RuntimeGraphPhase.placedProgram (first es) (second es) room
  let q := pre.map (Layer.rename (Fin.castLEEmb vp)) ++
    (LinearExitCircuit.program f g).map (Layer.rename (Fin.castLEEmb vl)) ++ phase
  let frame := sourceFrame w es.length
  have act (ψ : Ket (Fin w)) :
      run q (relabel frame (cleanInput ψ)) =
        relabel frame (cleanInput (run (pre++ExitTransfer.program us) ψ)) :=
    sourceProgram_clean pre us es sign room ψ
  have transported (ψ : Ket (Fin w)) :
      run (q.map (Layer.rename frame.symm.toEmbedding)) (cleanInput ψ) =
        cleanInput (run (pre ++ ExitTransfer.program us) ψ) := by
    conv_lhs => arg 2; rw [← Kernels.relabel_relabel_symm frame.symm (cleanInput ψ)]
    rw [rename_run,Equiv.symm_symm,act]
    exact Kernels.relabel_relabel_symm frame.symm _
  refine ⟨es.length,_,q,trace,decoded,depthQ,width,?_⟩
  intro ξ
  rw [← Pair.map_rename_rename,clean_renameRun chart _ _ transported,
    List.map_append,run_append,preAct,axisAct,collectedCorrection_eq,← run_append,← ordinaryPlacedExits_hoist]

/-- The same source-only transition function and padding constants work for
every shallow ordinary program in the input family. -/
theorem ordinaryExitSource_exact (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ k, k ≤ j+1 →
        let w := ordinaryCollectedDenseWidth p ord k
        let chart := ordinaryDenseCollectedChart p ord k
        ∃ (m : ℕ) (bytes : List Bool) (q : Program (Fin (LinearExitCircuit.width w+m))),
          let place := (sourceFrame w m).symm.toEmbedding.trans
            (chart.sumMap (Function.Embedding.refl (SourceWork w m)))
          ExitBytes.complete (ExitBytes.ordinaryWriter C E j k root) bytes ∧
          read bytes = some ⟨_,q⟩ ∧ depth q = 22 ∧ LinearExitCircuit.width w+m ≤ 2*w+(1+w)*w^2 ∧
          ∀ ξ, run (q.map (Layer.rename place)) (cleanInput ξ) =
            cleanInput (run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExit p ord k)) ξ) := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j k valid
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  exact ordinaryExitSource_exact_of_fits C E k p ord valid
    (paddedCompilerGraphFits_of_bound j C E root bound)

end
end DepthReduction.Uniform.TerminalMergeReceiver
