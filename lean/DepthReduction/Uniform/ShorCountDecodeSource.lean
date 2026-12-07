module

public import DepthReduction.Uniform.ShorCountDecodeEmit
public import DepthReduction.Uniform.ShorCountingSeedEmit

/-! # Binary count readout on a prepared flag bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountDecode

open Circuit CircuitCode CoherentWrite Exact.WeightFlagDecoder

private def flagCount : Query := .counter ⟨0,1,.set 0 (.arith .add .length (.const 1))⟩

private theorem flagCount_eval (t : Input) (i : ℕ) : flagCount.eval t i = t.length+1 := by
  let cap := (t.length+2)^2
  have h : t.length+1 < cap := by dsimp [cap]; nlinarith
  change ((t.length%cap)+(1%cap))%cap = _
  rw [Nat.mod_eq_of_lt (by omega : t.length < cap),Nat.mod_eq_of_lt (by omega : 1 < cap),Nat.mod_eq_of_lt h]

private def sourceShape : Transducer :=
  (ShorWideCorrectionTape.emitUnary (TerminalSeedSerialize.smallQuery 0)).append
    ((ShorWideCorrectionTape.emitUnary flagCount).append
      (ShorWideCorrectionTape.emitUnary ShorCountingSeed.probeWidthQuery))

private theorem sourceShape_output (t : Input) :
    sourceShape.output t = decodeTape (t.length+1) := by
  simp only [sourceShape,Transducer.append_output,ShorWideCorrectionTape.emitUnary_output,
    TerminalSeedSerialize.smallQuery_eval,flagCount_eval,ShorCountingSeed.probeWidthQuery_eval,Input.append_ofList]
  simp [decodeTape,ShorParityEmit.dimensions,List.append_assoc]

/-- Read the number of data positions from the input's length. Only
the resulting counter dimensions are passed to the native decoder. -/
@[no_expose] def emitSourceDecode : Transducer := emitDecode.comp sourceShape

theorem emitSourceDecode_read (t : Input) :
    let r := t.length+1
    let c := Nat.clog 2 r
    CircuitCode.read (emitSourceDecode.output t).toList = some ⟨r+r*c+c,program r c⟩ := by
  rw [emitSourceDecode,Transducer.comp_output,sourceShape_output,emitDecode_read]

theorem emitSourceDecode_workspace :
    ∃ C, ∀ n, emitSourceDecode.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitSourceDecode.workspaceBits_le⟩

def flaggedTarget {u c : ℕ} (a : Fin (u+1)) (ψ : Ket (Fin c)) : Ket (Logical (u+1) c) :=
  fun v => if v ∘ Sum.inl = oneHot a then ψ (v ∘ Sum.inr) else 0

theorem writeDigits_flagged {u c : ℕ} (a : Fin (u+1)) (ψ : Ket (Fin c)) :
    flaggedTarget a ψ ∘ writeDigits =
      flaggedTarget a (ψ ∘ fun y j => xor (y j) (a.val.testBit j.val)) := by
  funext v
  have preserved : writeDigits v ∘ Sum.inl = v ∘ Sum.inl := rfl
  simp only [Function.comp_apply,flaggedTarget,preserved]
  by_cases h : v ∘ Sum.inl = oneHot a
  · rw [ite_eq_left h,ite_eq_left h]
    congr 1
    funext j
    change xor (v (.inr j)) (column (v ∘ Sum.inl) j) = xor (v (.inr j)) (a.val.testBit j.val)
    rw [h,column_oneHot]
  · rw [ite_eq_right h,ite_eq_right h]

theorem program_flagged {u c : ℕ} (a : Fin (u+1)) (ψ : Ket (Fin c)) :
    run (program (u+1) c) (relabel (ShorParityEmit.layout (u+1) (u+1) c) (cleanFlags (flaggedTarget a ψ))) =
      relabel (ShorParityEmit.layout (u+1) (u+1) c)
        (cleanFlags (flaggedTarget a (ψ ∘ fun y j => xor (y j) (a.val.testBit j.val)))) := by
  rw [program_clean,writeDigits_flagged]

/-- A working flag register may be coherently correlated with the
whole logical input. All private decoder wires are initialized to zero. -/
def encoded {L : Type} {u c : ℕ} (count : Bits L → Fin (u+1)) (ψ : Ket (L ⊕ Fin c)) :
    Ket (L ⊕ Fin ((u+1)+(u+1)*c+c)) :=
  fun v => relabel (ShorParityEmit.layout (u+1) (u+1) c)
    (cleanFlags (flaggedTarget (count (v ∘ Sum.inl)) (fun y => ψ (Sum.elim (v ∘ Sum.inl) y))))
    (v ∘ Sum.inr)

def countMove {L : Type} {u c : ℕ} (count : Bits L → Fin (u+1)) (v : Bits (L ⊕ Fin c)) :
    Bits (L ⊕ Fin c) :=
  Sum.elim (v ∘ Sum.inl) (fun j => xor (v (.inr j)) ((count (v ∘ Sum.inl)).val.testBit j.val))

theorem decode_batched {L : Type} [DecidableEq L] [Fintype L] {u c : ℕ}
    (count : Bits L → Fin (u+1)) (ψ : Ket (L ⊕ Fin c)) :
    run (parallel ([] : Program L) (program (u+1) c)) (encoded count ψ) =
      encoded count (ψ ∘ countMove count) := by
  funext v
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have combined : Sum.elim x y = v := by funext k; cases k <;> rfl
  have law := congrFun (Spectator.parallel_right_slice (program (u+1) c) (encoded count ψ) x) y
  change run (parallel ([] : Program L) (program (u+1) c)) (encoded count ψ) (Sum.elim x y) =
    run (program (u+1) c) (Spectator.rightSlice (encoded count ψ) x) y at law
  have slice : Spectator.rightSlice (encoded count ψ) x =
      relabel (ShorParityEmit.layout (u+1) (u+1) c)
        (cleanFlags (flaggedTarget (count x) (fun t => ψ (Sum.elim x t)))) := rfl
  rw [combined,slice,program_flagged] at law
  exact law

end DepthReduction.Uniform.ShorCountDecode
