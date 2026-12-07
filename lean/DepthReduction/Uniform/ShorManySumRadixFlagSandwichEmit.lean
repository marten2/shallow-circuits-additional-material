module

public import DepthReduction.Uniform.ShorManySumRadixFlagTranslateSandwich
public import DepthReduction.Uniform.SerializedCircuitSerial

/-! # Source-emitted load and unload around the numbered translation bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagSandwichEmit

open Circuit CircuitCode ShorUniform
open ShorManySumRadixScatter (rows)
open ShorManySumRadixFlagScatter (siteCount siteCount_eval)
open ShorManySumRadixCountDecode (arity)
open ShorManySumRadixFlagPrefix (onlineWidth seedWidth width place)
open ShorManySumRadixFlagTranslateSandwich (fan sandwich translated sandwich_clean sandwich_depth)
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output)
open ShorParityEmit (serialGen)
open SerializedCircuitSerial (serialGen_read)

set_option backward.isDefEq.respectTransparency false

private def seedSize (s : Bool) : Query := .arithAt .mul (siteCount s) (siteCount s)

private theorem seedSize_eval (s : Bool) (src : Source) (i : ℕ) :
    (seedSize s).eval src.tape i = seedWidth (arity (rows s src)) := by
  simp only [seedSize,Query.eval,Arith.eval,siteCount_eval,ShorCountingSeed.width,ShorCountingSeed.side]

/-- Load the controls and keep the seed and row-specific work blocks idle. -/
@[no_expose] def emitFan (s : Bool) (work : Query) : Transducer :=
  parallelFrame (parallelFrame (ShorManySumRadixFlagScatter.emit s) (idleFrame (seedSize s))) (idleFrame work)

private theorem place_output (p q : Transducer) (t : Input) {a b : ℕ}
    (l : Program (Fin a)) (r : Program (Fin b))
    (hl : p.output t = Input.ofList (encode l).bits) (hr : q.output t = Input.ofList (encode r).bits) :
    (parallelFrame p q).output t = Input.ofList (encode (place l r)).bits := by
  rw [parallelFrame_output _ _ _ _ _ hl hr,place,
    TerminalMiddleBank.encode_parallel_offset _ rfl (fun _ => rfl) (fun _ => rfl)]

theorem emitFan_output (s : Bool) (src : Source) (work : Query) (w : ℕ)
    (room : work.eval src.tape 0 = w) :
    (emitFan s work).output src.tape = Input.ofList (encode (place (fan (arity (rows s src)))
      ([] : Program (Fin w)))).bits := by
  let u := arity (rows s src)
  have idleSeeds : (idleFrame (seedSize s)).output src.tape =
      Input.ofList (encode ([] : Program (Fin (seedWidth u)))).bits := by
    rw [idleFrame_output,seedSize_eval]
    rfl
  have idleWork : (idleFrame work).output src.tape = Input.ofList (encode ([] : Program (Fin w))).bits := by
    rw [idleFrame_output,room]
    rfl
  have row := place_output _ _ _ _ _ (ShorManySumRadixFlagScatter.emit_output s src) idleSeeds
  exact place_output _ _ _ _ _ row idleWork

/-- The gate source for the physical row translations occupies the same
prefix and work layout as the source-derived scatter. -/
@[no_expose] def emit (s : Bool) (work : Query) (bank : Transducer) : Transducer :=
  serialGen (serialGen (emitFan s work) bank) (emitFan s work)

def numbered (u w : ℕ) (p : Program (Fin (width u+w))) : Program (Fin (width u+w)) :=
  place (fan u) ([] : Program (Fin w)) ++ p ++ place (fan u) ([] : Program (Fin w))

theorem emit_read (s : Bool) (src : Source) (work : Query) (w : ℕ) (bank : Transducer)
    (p : Program (Fin (width (arity (rows s src))+w)))
    (room : work.eval src.tape 0 = w)
    (stream : read (bank.output src.tape).toList = some ⟨_,p⟩) :
    read ((emit s work bank).output src.tape).toList = some ⟨_,numbered (arity (rows s src)) w p⟩ := by
  have scatter : read ((emitFan s work).output src.tape).toList =
      some ⟨_,place (fan (arity (rows s src))) ([] : Program (Fin w))⟩ := by
    rw [emitFan_output s src work w room,Input.toList_ofList,read_encode_bits]
  exact serialGen_read _ _ _ _ _ _ (serialGen_read _ _ _ _ _ _ scatter stream) scatter

theorem numbered_eq (u w : ℕ) (p : Program (Fin (width u) ⊕ Fin w)) :
    numbered u w (p.map (Layer.rename finSumFinEquiv.toEmbedding)) =
      (sandwich (⟨Fin w,inferInstance,inferInstance⟩ : Paper.Composition.Register) p).map
        (Layer.rename finSumFinEquiv.toEmbedding) := by
  simp only [numbered,place,sandwich,List.map_append]

/-- The emitted surround preserves the checked translation's phase and
returns all copies and row workspace to their original values. -/
theorem emit_exact (s : Bool) (src : Source) (work : Query) (w : ℕ) (bank : Transducer)
    (p : Program (Fin (width (arity (rows s src))) ⊕ Fin w)) (z : ℂ)
    (room : work.eval src.tape 0 = w)
    (stream : read (bank.output src.tape).toList = some ⟨_,p.map (Layer.rename finSumFinEquiv.toEmbedding)⟩)
    (exact_p : ∀ ψ, run p (cleanInput ψ) = z • cleanInput
      (ψ ∘ (ShorManySumRadixFlagTranslation.shift (arity (rows s src))).symm)) :
    let u := arity (rows s src)
    let q := numbered u w (p.map (Layer.rename finSumFinEquiv.toEmbedding))
    read ((emit s work bank).output src.tape).toList = some ⟨_,q⟩ ∧
    depth q = depth p+2 ∧
    ∀ ψ : Ket (Fin (width u)), run q (relabel finSumFinEquiv (cleanInput ψ)) =
      z • relabel finSumFinEquiv (cleanInput (ψ ∘ translated u)) := by
  refine ⟨emit_read s src work w bank _ room stream,?_,?_⟩
  · rw [numbered_eq]
    simpa only [depth,List.length_map] using
      sandwich_depth (⟨Fin w,inferInstance,inferInstance⟩ : Paper.Composition.Register) p
  · intro ψ
    rw [numbered_eq,rename_run,
      sandwich_clean (⟨Fin w,inferInstance,inferInstance⟩ : Paper.Composition.Register) p z exact_p]
    rfl

theorem emit_workspace (s : Bool) (work : Query) (bank : Transducer) :
    ∃ C, ∀ n, (emit s work bank).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit s work bank).workspaceBits_le⟩

end DepthReduction.Uniform.ShorManySumRadixFlagSandwichEmit
