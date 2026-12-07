module

public import DepthReduction.Uniform.ShorRadixBoundedDigit
public import DepthReduction.Uniform.ShorParityComposition

/-! # Emit the bounded radix digit sweep in physical order -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixBoundedSweep

open Circuit CircuitCode Exact.RadixNode ShorRadixBoundedDigit
open ShorRadixBoundedColumn (selectBounded selectBounded_output work)
open ShorCountScale ShorParityEmit TerminalSeedSerialize

noncomputable section

/-- The scan visits each real digit once. This number of columns is fixed
for a safe-radix construction. -/
def clocks (b r : ℕ) : ℕ → List (List GateCode)
  | 0 => []
  | n+1 => if n < r then clocks b r n ++ (code b r n).clocks else clocks b r n

def sweepCode (b r n : ℕ) : CircuitCode := ⟨width b r,clocks b r n⟩

@[no_expose] def emitPrefix (b r : ℕ) : ℕ → Transducer
  | 0 => literalTape (sweepCode b r 0).bits
  | n+1 => if n < r then
    serialGen (emitPrefix b r n) (emitDigit b (smallQuery r) (smallQuery n))
    else emitPrefix b r n

theorem emitPrefix_output (b r n : ℕ) (t : Input) :
    (emitPrefix b r n).output t = Input.ofList (sweepCode b r n).bits := by
  induction n with
  | zero => exact literalTape_output _ t
  | succ n ih =>
    by_cases h : n < r
    · rw [emitPrefix,ite_eq_left h]
      have right := emitDigit_output b (smallQuery r) (smallQuery n) t
      simp only [smallQuery_eval] at right
      rw [serialGen_output _ _ _ (sweepCode b r n) (code b r n) rfl ih right]
      simp only [sweepCode,clocks,ite_eq_left h]
    · rw [emitPrefix,ite_eq_right h,ih]
      simp only [sweepCode,clocks,ite_eq_right h]

def sweep (b r n : ℕ) : Program (Fin (width b r)) :=
  prefixProgram (Fin (width b r)) (fun i : Fin r => numbered (b := b) i) n

theorem sweepCode_decode (b r n : ℕ) : (sweepCode b r n).decode = some (sweep b r n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((clocks b r n).mapM (decodeClock (width b r))) = _ at ih
    change ((clocks b r (n+1)).mapM (decodeClock (width b r))) = _
    by_cases h : n < r
    · have step := code_decode (b := b) (⟨n,h⟩ : Fin r)
      change (((code b r n).clocks).mapM (decodeClock (width b r))) = _ at step
      rw [clocks,ite_eq_left h,sweep,prefixProgram,dite_eq_left h,List.mapM_append,ih,step]
      rfl
    · rw [clocks,ite_eq_right h,ih]
      simp [sweep,prefixProgram,h]

theorem emitPrefix_read (b r n : ℕ) (t : Input) :
    read ((emitPrefix b r n).output t).toList = some ⟨width b r,sweep b r n⟩ := by
  rw [emitPrefix_output,Input.toList_ofList,read_bits,sweepCode_decode]
  rfl

theorem sweep_eq_compute (b r n : ℕ) :
    sweep b r n =
      (prefixProgram (Core b r ⊕ work b)
        (fun i : Fin r => ShorRadixNodeProgram.digitProgram i (ShorRadixBoundedColumn.program b)) n).map
        (Layer.rename (chart b r).toEmbedding) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < r
    · rw [sweep,prefixProgram,prefixProgram,dite_eq_left h,dite_eq_left h,List.map_append]
      rw [← ih,numbered_eq_digitProgram]
      rfl
    · rw [sweep,prefixProgram,prefixProgram,dite_eq_right h,dite_eq_right h,← ih]
      rfl

theorem sweep_exact (b r n : ℕ) (ψ : Ket (Core b r)) :
    run (sweep b r n) (relabel (chart b r) (cleanInput ψ)) =
      relabel (chart b r) (cleanInput (ψ ∘
        (prefixPerm (fun i : Fin r => ShorRadixNodeProgram.digitStep (b := b) i) n).symm)) := by
  rw [sweep_eq_compute,rename_run,clean_tensor,clean_tensor]
  apply congrArg (relabel (chart b r))
  apply prefix_exact
  intro i φ
  exact ShorRadixNodeProgram.digitProgram_exact i (ShorRadixBoundedColumn.program b)
    (NativeBank.basis (fun _ => false))
    (fun χ => by simpa only [clean_tensor] using ShorRadixBoundedColumn.program_exact b χ) φ

theorem sweep_depth_bounded (cap b r n : ℕ) (fits : b ≤ cap) :
    depth (sweep b r n) ≤ n * (20 * (Nat.clog 2 (ShorCountPrepRadix.inputs cap+1) - 1) + 7) := by
  apply prefix_depth
  intro i
  simpa only [numbered,depth,List.length_map] using
    ShorRadixBoundedColumn.numbered_depth_bounded cap b fits

/-- At the manuscript's fixed digit count, emit the physical forward carry
sweep on the original source. Only the local digit cap is restrictive. -/
@[no_expose] def emitAtLevel (cap F : ℕ) (level : Query) : Transducer :=
  let r := 2*cutoffExponent F
  selectBounded cap (.reindex (radixDigitsQuery F) level) (fun b => emitPrefix b r r)

theorem emitAtLevel_read (cap F : ℕ) (positive : 0 < F) (level : Query) (t : Input)
    (size : 2 ≤ t.length) (levelFit : level.eval t 0 ≤ t.length.log2)
    (fits : radixDigits F t.length (level.eval t 0) ≤ cap) :
    let b := radixDigits F t.length (level.eval t 0)
    let r := 2*cutoffExponent F
    read ((emitAtLevel cap F level).output t).toList = some ⟨width b r,sweep b r r⟩ := by
  have chosen := radixDigitsQuery_eval F positive t size (level.eval t 0) levelFit
  rw [emitAtLevel,selectBounded_output _ _ _ _ _ chosen fits]
  exact emitPrefix_read _ _ _ t

theorem emitAtLevel_workspace (cap F : ℕ) (level : Query) :
    ∃ C, ∀ n, (emitAtLevel cap F level).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitAtLevel cap F level).workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorRadixBoundedSweep
