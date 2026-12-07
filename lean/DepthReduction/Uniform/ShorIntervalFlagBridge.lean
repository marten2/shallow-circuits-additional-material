module

public import DepthReduction.Uniform.ShorFrameSerial
public import DepthReduction.Uniform.ShorCorrectionSchedule
public import DepthReduction.Uniform.ShorIntervalFrameAction

/-! # Copy and erase interval flags on the physical correction frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalFlagBridge

open Circuit CircuitCode NativeBank TerminalSeedSerialize TerminalSource
open ShorUniform ShorIntervalSource ShorCorrectionSchedule ShorParityEmit

abbrev Wires (w : ℕ) := Fin (frameWidth w) ⊕ Fin (ShorFlagBroadcast.width (w+1))

def flagOffset (w : ℕ) : ℕ := scatterWidth w + clauseRows w + gatherWires w

def flagSource (w : ℕ) (i : Fin (w+1)) : Fin (frameWidth w) :=
  ⟨flagOffset w+i.val, by
    have bound := i.isLt
    change scatterWidth w+clauseRows w+gatherWires w+i.val <
      scatterWidth w+(clauseRows w+gatherWires w+(w+1))+rowBankWidth w
    omega⟩

theorem flagSource_eq_frameIntervalFlag (w : ℕ) (i : Fin (w+1)) :
    flagSource w i = frameIntervalFlag w i := by
  apply Fin.ext
  rw [frameIntervalFlag_value]
  rfl

/-- The correction broadcast expects a flag in the first cell of each row. -/
def origin (w : ℕ) (j : Fin (ShorFlagBroadcast.width (w+1))) : Option (Fin (frameWidth w)) :=
  if h : j.val < (w+1)*(w+1) ∧ j.val%(w+1) = 0 then
    some (flagSource w ⟨j.val/(w+1),(Nat.div_lt_iff_lt_mul (by omega)).2 h.1⟩)
  else none

def program (w : ℕ) : Program (Fin (frameWidth w+ShorFlagBroadcast.width (w+1))) :=
  [(generatedLayer (origin w)).rename finSumFinEquiv.toEmbedding]

theorem program_depth (w : ℕ) : depth (program w) = 1 := rfl

theorem program_action (w : ℕ) (ψ : Ket (Wires w)) :
    run (program w) (relabel finSumFinEquiv ψ) =
      relabel finSumFinEquiv (ψ ∘ Scatter.copyWord (origin w)) := by
  change run ([generatedLayer (origin w)].map (Layer.rename finSumFinEquiv.toEmbedding))
    (relabel finSumFinEquiv ψ) = _
  rw [rename_run,generatedLayer_action,run_singleton]
  exact congrArg (relabel finSumFinEquiv) (funext (Scatter.layer_act _ _))

private theorem program_basis (w : ℕ) (v : Wires w → Bool) :
    run (program w) (relabel finSumFinEquiv (basis v)) =
      relabel finSumFinEquiv (basis (Scatter.copyWord (origin w) v)) := by
  rw [program_action]
  apply congrArg (relabel finSumFinEquiv)
  funext y
  have inv := Scatter.copy_twice (origin w)
  have hit : Scatter.copyWord (origin w) y = v ↔ y = Scatter.copyWord (origin w) v := by
    constructor
    · intro h; rw [← h,inv]
    · intro h; rw [h,inv]
  simp [basis,hit]

private theorem row_value (w : ℕ) (x : Fin (frameWidth w) → Bool)
    (i : Fin ((w+1)*(w+1))) :
    ((origin w ((layout ((w+1)*(w+1)) (w+1) (w+1)) (.inl i))).map x).getD false =
      flagRowWord (w+1) (x ∘ flagSource w) i := by
  have bound := i.isLt
  by_cases head : i.val%(w+1) = 0
  · simp [origin,flagRowWord,head,bound,ShorCorrectionSchedule.row]
  · simp [origin,flagRowWord,head]

private theorem copyWord_flags (w : ℕ) (x : Fin (frameWidth w) → Bool) (out : Fin (w+1) → Bool) :
    Scatter.copyWord (origin w) (Sum.elim x (flagFrameWord (w+1) (fun _ => false) out)) =
      Sum.elim x (flagFrameWord (w+1) (x ∘ flagSource w) out) := by
  funext j
  rcases j with j | j
  · rfl
  · obtain ⟨j,rfl⟩ := (layout ((w+1)*(w+1)) (w+1) (w+1)).surjective j
    rcases j with j | (j | j)
    · simp [Scatter.copyWord,flagFrameWord_row,row_value,flagRowWord]
    · simp only [Scatter.copyWord,Sum.elim_inr,flagFrameWord_target]
      have absent : origin w ((layout ((w+1)*(w+1)) (w+1) (w+1)) (.inr (.inl j))) = none := by
        have beyond : ¬ ((layout ((w+1)*(w+1)) (w+1) (w+1)) (.inr (.inl j))).val < (w+1)*(w+1) := by
          rw [layout_target]
          omega
        unfold origin
        rw [dite_eq_right (fun h => beyond h.1)]
      simp [absent]
    · simp only [Scatter.copyWord,Sum.elim_inr,flagFrameWord_scratch]
      have absent : origin w ((layout ((w+1)*(w+1)) (w+1) (w+1)) (.inr (.inr j))) = none := by
        simp [origin]
      simp [absent]

/-- Preserve the whole interval frame and the dirty binary target, while
copying the current flags into the previously empty correction row heads. -/
theorem copy_basis (w : ℕ) (x : Fin (frameWidth w) → Bool) (out : Fin (w+1) → Bool) :
    run (program w) (relabel finSumFinEquiv
      (basis (Sum.elim x (flagFrameWord (w+1) (fun _ => false) out)))) =
    relabel finSumFinEquiv (basis (Sum.elim x (flagFrameWord (w+1) (x ∘ flagSource w) out))) := by
  rw [program_basis,copyWord_flags]

/-- Replay the same clock to clear the row heads, even after the correction
has changed the binary target. -/
theorem erase_basis (w : ℕ) (x : Fin (frameWidth w) → Bool) (out : Fin (w+1) → Bool) :
    run (program w) (relabel finSumFinEquiv
      (basis (Sum.elim x (flagFrameWord (w+1) (x ∘ flagSource w) out)))) =
    relabel finSumFinEquiv (basis (Sum.elim x (flagFrameWord (w+1) (fun _ => false) out))) := by
  rw [program_basis,← copyWord_flags,Scatter.copy_twice]

private def plus (a b : Query) : Query := .arithAt .add a b
private def times (a b : Query) : Query := .arithAt .mul a b
private def div (a b : Query) : Query := .arithAt .div a b
private def mod (a b : Query) : Query := .arithAt .mod a b

private def wordWidth : Query := div railWidthQuery (smallQuery 2)
private def side : Query := plus wordWidth (smallQuery 1)
private def cells : Query := times side side

@[no_expose] def correctionWidthQuery : Query := plus (plus cells cells) side

private def offset : Query :=
  plus (plus (plus railWidthQuery literalWidthQuery) (times side wordWidth))
    (times (times wordWidth (smallQuery 2)) side)

private def sourceField : Query :=
  let pos := positionQuery 6
  let live := times (lessQuery pos cells) (eqQuery (mod pos side) (smallQuery 0))
  times live (plus (plus offset (div pos side)) (smallQuery 1))

private theorem wordWidth_eval (src : Source) (i : ℕ) : wordWidth.eval src.tape i = src.paddedWidth := by
  simp only [wordWidth,div,Query.eval,Arith.eval,railWidthQuery_eval,smallQuery_eval]
  change (src.paddedWidth+src.paddedWidth+1)/2 = _
  omega

private theorem side_eval (src : Source) (i : ℕ) : side.eval src.tape i = bankSide src := by
  simp only [side,plus,Query.eval,Arith.eval,wordWidth_eval,smallQuery_eval]

private theorem cells_eval (src : Source) (i : ℕ) : cells.eval src.tape i = (bankSide src)*(bankSide src) := by
  simp only [cells,times,Query.eval,Arith.eval,side_eval]

theorem correctionWidthQuery_eval (src : Source) (i : ℕ) :
    correctionWidthQuery.eval src.tape i = ShorFlagBroadcast.width (bankSide src) := by
  simp only [correctionWidthQuery,plus,Query.eval,Arith.eval,cells_eval,side_eval]

private theorem offset_eval (src : Source) (i : ℕ) : offset.eval src.tape i = flagOffset src.paddedWidth := by
  simp only [offset,plus,times,Query.eval,Arith.eval,railWidthQuery_eval,literalWidthQuery_eval,
    side_eval,wordWidth_eval,smallQuery_eval]
  rfl

theorem correctionWidth_fit (src : Source) :
    ShorFlagBroadcast.width (bankSide src) ≤ (src.tape.length+2)^6 := by
  let L := src.tape.length+2
  let p := bankSide src
  have L2 : 2 ≤ L := by dsimp [L]; omega
  have pb : p ≤ 2*L := by
    have h := src.tape_length
    change src.residueWidth+1+src.tape.length+1 ≤ 2*(src.tape.length+2)
    omega
  have pb' : p ≤ L^2 := pb.trans (by nlinarith)
  have squares := Nat.mul_le_mul pb' pb'
  have th : 3 ≤ L^2 := by nlinarith
  have prod : L^2*L^2 = L^4 := by ring
  have large : L^4*L^2 = L^6 := by ring
  rw [prod] at squares
  change p*p+p*p+p ≤ L^6
  calc
    _ ≤ L^4+L^4+L^2 := Nat.add_le_add (Nat.add_le_add squares squares) pb'
    _ ≤ L^4*3 := by
      have pow : L^2 ≤ L^4 := Nat.pow_le_pow_right (by omega : 0 < L) (by decide)
      omega
    _ ≤ _ := large ▸ Nat.mul_le_mul_left _ th

private theorem sourceField_eval (src : Source) (j : Fin (ShorFlagBroadcast.width (bankSide src))) :
    sourceField.eval src.tape j.val = (origin src.paddedWidth j).elim 0 (fun i => i.val+1) := by
  let p := bankSide src
  have pos := positionQuery_eval 6 src.tape j.val (j.isLt.trans_le (correctionWidth_fit src))
  unfold sourceField
  simp only [times,plus,mod,div,Query.eval,Arith.eval,lessQuery_eval,eqQuery_eval,smallQuery_eval,
    pos,cells_eval,side_eval,offset_eval]
  change Bool.toNat (decide (j.val < p*p))*Bool.toNat (decide (j.val%p=0))*
    (flagOffset src.paddedWidth+j.val/p+1) = _
  by_cases h : j.val < p*p <;> by_cases k : j.val%p = 0 <;> simp [p,origin,flagSource,h,k]

@[no_expose] def emit : Transducer := ShorFrameSerial.emitScatter frameWidthQuery correctionWidthQuery sourceField

theorem emit_output (src : Source) :
    emit.output src.tape = Input.ofList (encode (program src.paddedWidth)).bits :=
  ShorFrameSerial.emitScatter_output _ _ _ _ _ (frameWidthQuery_eval src) (correctionWidthQuery_eval src 0)
    (sourceField_eval src)

theorem emit_read (src : Source) :
    read (emit.output src.tape).toList =
      some ⟨frameWidth src.paddedWidth+ShorFlagBroadcast.width (bankSide src),program src.paddedWidth⟩ := by
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalFlagBridge
