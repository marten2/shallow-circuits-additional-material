module

public import DepthReduction.Uniform.TerminalMergeFixedStage
public import DepthReduction.Uniform.TerminalMergeCompactRun
public import DepthReduction.Uniform.TerminalMergeRoundCount
public import DepthReduction.Uniform.TerminalMergeViewDriver

/-! # The source-selected dependency graph of the recursive compiler -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalOrdinaryElimination
open MergeViewDriver VirtualOperand

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Raw operands come first, then compiled suffixes in reverse order.
The root program need not be duplicated in the cache. -/
abbrev MergeVertex (j : ℕ) := Fin (2*j+2)

inductive MergeOperation where
  | seed
  | successor
  | terminal
  | merge

def operation (j : ℕ) (v : MergeVertex j) : MergeOperation :=
  if v.val ≤ j then if v.val = 0 then .seed else .successor
  else if v.val = j+1 then .terminal else .merge

def MergeOperation.emitter : MergeOperation → Transducer
  | .seed => ordinaryBodyOperand
  | .successor => rawCompactMergeSuccessor 12
  | .terminal => rawNativeTerminal exteriorOldCount
  | .merge => pairedMergeStage 12 exteriorOldCount

def compilerGraphView (j : ℕ) (v : MergeVertex j) : View v.val :=
  if raw : v.val ≤ j then
    if first : v.val = 0 then .plain none
    else .plain (some ⟨v.val-1,by omega⟩)
  else if terminal : v.val = j+1 then .plain (some ⟨j,by omega⟩)
  else .paired (some ⟨2*j+1-v.val,by omega⟩) (some ⟨v.val-1,by omega⟩)

def operandTapeAt (root : Input) (i : ℕ) : Input :=
  (compactRoundEmitter ordinaryBodyOperand i).output root

def compilerGraphTape (j : ℕ) (root : Input) (v : MergeVertex j) : Input :=
  if v.val ≤ j then operandTapeAt root v.val
  else fixedViewCompiler (v.val-(j+1)) (operandTapeAt root (2*j+1-v.val))

theorem operandTapeAt_succ (root : Input) (i : ℕ) :
    operandTapeAt root (i+1) = (rawCompactMergeSuccessor 12).output (operandTapeAt root i) := by
  simp only [operandTapeAt,compactRoundEmitter,Transducer.comp_output]

/-- Every graph edge connects the exact tapes used in the fixed compiler
stage, with no supplied operands, records, or gate lists. -/
theorem compilerGraphTape_step (j : ℕ) (root : Input) (v : MergeVertex j) :
    compilerGraphTape j root v =
      (operation j v).emitter.output ((compilerGraphView j v).tape v root (compilerGraphTape j root)) := by
  unfold compilerGraphTape operation compilerGraphView
  by_cases raw : v.val ≤ j
  · simp only [raw,ite_true]
    by_cases first : v.val = 0
    · simp [first,View.tape,Atom.tape,operandTapeAt,compactRoundEmitter,MergeOperation.emitter]
    · simp only [first,dite_false,ite_false,View.tape,Atom.tape,MergeOperation.emitter]
      let u := previous v ⟨v.val-1,by omega⟩
      have uVal : u.val = v.val-1 := rfl
      have uRaw : u.val ≤ j := by omega
      change operandTapeAt root v.val =
        (rawCompactMergeSuccessor 12).output (compilerGraphTape j root u)
      rw [compilerGraphTape,ite_eq_left uRaw,uVal,← operandTapeAt_succ,
        show v.val-1+1=v.val by omega]
  · simp only [raw,dite_false,ite_false]
    by_cases first : v.val = j+1
    · simp only [first,dite_true,ite_true,View.tape,Atom.tape,MergeOperation.emitter,Nat.sub_self,fixedViewCompiler]
      let u := previous v ⟨j,by omega⟩
      have uVal : u.val = j := rfl
      have uRaw : u.val ≤ j := by omega
      change (rawNativeTerminal exteriorOldCount).output (operandTapeAt root (2*j+1-(j+1))) =
        (rawNativeTerminal exteriorOldCount).output (compilerGraphTape j root u)
      rw [compilerGraphTape,ite_eq_left uRaw,uVal,show 2*j+1-(j+1)=j by omega]
    · simp only [first,dite_false,ite_false,View.tape,Atom.tape,MergeOperation.emitter]
      let a := previous v ⟨2*j+1-v.val,by omega⟩
      let b := previous v ⟨v.val-1,by omega⟩
      have aval : a.val = 2*j+1-v.val := rfl
      have bval : b.val = v.val-1 := rfl
      have aRaw : a.val ≤ j := by omega
      have bMerge : ¬b.val ≤ j := by omega
      let round := v.val-(j+1)
      have pred : round = (b.val-(j+1))+1 := by dsimp [round]; omega
      change fixedViewCompiler round (operandTapeAt root a.val) =
        (pairedMergeStage 12 exteriorOldCount).output
          (TerminalMergeVirtualPair.frame (compilerGraphTape j root a) (compilerGraphTape j root b))
      rw [pred,fixedViewCompiler,← operandTapeAt_succ,compilerGraphTape,ite_eq_left aRaw,
        compilerGraphTape,ite_eq_right bMerge,show a.val+1=2*j+1-b.val by omega]

/-- The last graph vertex is the complete ordinary compiler output. -/
def compilerGraphTarget (j : ℕ) : MergeVertex j := ⟨2*j+1,by omega⟩

theorem compilerGraphTape_target (j : ℕ) (root : Input) :
    compilerGraphTape j root (compilerGraphTarget j) = fixedViewCompiler j (ordinaryBodyOperand.output root) := by
  unfold compilerGraphTape
  rw [show (compilerGraphTarget j).val = 2*j+1 from rfl,ite_eq_right (by omega),
    show 2*j+1-(j+1)=j by omega,Nat.sub_self]
  rfl

theorem compilerGraphTape_ordinary {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let root := Input.ofList (encode p).bits
    let j := ordinaryMergeRoundCount.eval root 0
    compilerGraphTape j root (compilerGraphTarget j) = (ordinaryFixedMergeCompiler j).output root := by
  let root := Input.ofList (encode p).bits
  let j := ordinaryMergeRoundCount.eval root 0
  let c := (ordinaryBodyState p).chain
  have terminal : pairCount^[j] c.banks.length ≤ 4 := by
    have cutoff := final_banks c.banks.length
    change pairCount^[ordinaryMergeRoundCount.eval root 0] c.banks.length ≤ 4
    rw [ordinaryMergeRoundCount_eval]
    change pairCount^[max 1 (passes c.banks.length)] c.banks.length ≤ 4
    by_cases skip : passes c.banks.length = 0
    · rw [skip,Function.iterate_zero_apply] at cutoff
      rw [skip,max_eq_left (by decide : 0 ≤ 1),Function.iterate_one]
      unfold pairCount
      omega
    · rw [max_eq_right (by omega : 1 ≤ passes c.banks.length)]
      exact cutoff
  change compilerGraphTape j root (compilerGraphTarget j) = (ordinaryFixedMergeCompiler j).output root
  rw [compilerGraphTape_target,ordinaryFixedMergeCompiler_output,show ordinaryBodyOperand.output root = _ from
    ordinaryEliminatedRaw_output p ord]
  exact fixedViewCompiler_output j c (ordinaryBodyName p) (ordinaryBodyName_injective p)
    (emittedEliminatedCuts p) (emittedEliminatedCuts_valid p ord) (orderedEliminated_isHD p ord)
    (orderedEliminated_noReadOnly p)
    (fun a ha u hu => (ordinaryEliminated_degree p ord a ha u hu).trans (by decide)) terminal

end

end DepthReduction.Uniform.TerminalMergeReceiver
