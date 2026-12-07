module

public import DepthReduction.Uniform.ShorCRTTruthReadoutEmit
public import DepthReduction.Uniform.ShorFrameSerial

/-! # Emit the source-only broadcast from flags to truth-cell controls -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthFanoutEmit

open Circuit CircuitCode ShorUniform
open ShorCRTEqualityFlags (Candidate)
open ShorCRTTruthSelect ShorRawCRTArm ShorFrameSerial ShorWideCorrectionTape TerminalSeedSerialize TerminalSource
open ShorManySum (roundedWidthQuery roundedWidthQuery_eval sourceArms sourceLog roundedWordWidth)

private def N := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div

private def cols (wide : Bool) : Query := .reindex
  (if wide then sourceCorrectionWidth else roundedWidthQuery) (N 0)
private def cells (wide : Bool) : Query := mul sourceAddressRows (cols wide)

private theorem cols_eval (wide : Bool) (src : Source) (i : ℕ) :
    (cols wide).eval src.tape i = digits wide src := by
  cases wide <;> simp [cols,N,Query.eval,sourceCorrectionWidth_eval,roundedWidthQuery_eval,digits]

private theorem cells_eval (wide : Bool) (src : Source) (i : ℕ) :
    (cells wide).eval src.tape i = 2^addressWidth src * digits wide src := by
  change sourceAddressRows.eval src.tape i*(cols wide).eval src.tape i = _
  rw [sourceAddressRows_eval,cols_eval]

private theorem cells_fit (wide : Bool) (src : Source) :
    2^addressWidth src * digits wide src ≤ (src.tape.length+2)^6 := by
  let L := src.tape.length+2
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have s : sourceArms src ≤ src.tape.length := (Exact.ShorModExp.oddBankSize_bound _).trans K
  have log : sourceLog src ≤ src.tape.length+1 :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := sourceArms src+1)).le).trans (by omega)
  have d : digits wide src ≤ 3*L := by
    cases wide <;> dsimp [L,digits,roundedWordWidth] <;> omega
  calc
    _ ≤ 2*L*(3*L) := Nat.mul_le_mul ((addressRows_bound src).trans (by omega)) d
    _ = 6*L^2 := by ring
    _ ≤ _ := by
      have c : 6 ≤ L^4 := by have := Nat.pow_le_pow_left (show 2 ≤ L by omega) 4; omega
      exact (Nat.mul_le_mul_right (L^2) c).trans_eq (by ring)

def origin {n d : ℕ} (j : Cells n d) : Option (Candidate n) := some (finProdFinEquiv.symm j).1

private def field (wide : Bool) : Query := add (div (positionQuery 6) (cols wide)) (N 1)

private theorem field_eval (wide : Bool) (src : Source) (i : Cells (addressWidth src) (digits wide src)) :
    (field wide).eval src.tape i.val = (origin i).elim 0 (fun k => k.val+1) := by
  have p := positionQuery_eval 6 src.tape i.val (i.isLt.trans_le (cells_fit wide src))
  change (positionQuery 6).eval src.tape i.val/(cols wide).eval src.tape i.val+
    (N 1).eval src.tape i.val = _
  rw [p,cols_eval,show (N 1).eval src.tape i.val = 1 from smallQuery_eval 1 _ _]
  rfl

/-- Only the original tape is read. The physical clock fans each short
address flag into the row-major cells that will feed the parity stage. -/
@[no_expose] def emit (wide : Bool) : Transducer := emitScatter sourceAddressRows (cells wide) (field wide)

def localCopy (n d : ℕ) : Program (Fin (2^n+2^n*d)) :=
  [(generatedLayer (origin (n := n) (d := d))).rename finSumFinEquiv.toEmbedding]

theorem emit_output (wide : Bool) (src : Source) :
    (emit wide).output src.tape = Input.ofList (encode (localCopy (addressWidth src) (digits wide src))).bits := by
  exact emitScatter_output _ _ _ _ _ (sourceAddressRows_eval src 0) (cells_eval wide src 0) (field_eval wide src)

theorem emit_read (wide : Bool) (src : Source) :
    read ((emit wide).output src.tape).toList =
      some ⟨_,localCopy (addressWidth src) (digits wide src)⟩ := by
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem localCopy_exact (n d : ℕ) (ψ : Ket (Candidate n ⊕ Cells n d)) :
    run (localCopy n d) (relabel finSumFinEquiv ψ) =
      relabel finSumFinEquiv (run [Scatter.layer origin] ψ) := by
  rw [localCopy,← List.map_singleton,rename_run,generatedLayer_action]

theorem emit_workspace (wide : Bool) : ∃ C, ∀ n, (emit wide).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit wide).workspaceBits_le⟩

end DepthReduction.Uniform.ShorCRTTruthFanoutEmit
