module

public import DepthReduction.Uniform.ShorIntervalTreeLoadAction
public import DepthReduction.Uniform.ShorIntervalReadoutEmit

/-! # Serializing the tree readout with source-generated literal clocks -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode ShorUniform ShorParityEmit
open Manuscript.Pair (placeProg placeProg_eq placeProg_apply glue glue_e glue_out)

/-- The two native X masks at either end cancel on the full frame,
including entangled spectator wires and arbitrary work. -/
theorem complementFrame_twice (w : ℕ) (ψ : Ket (Fin (frameWidth w))) :
    run (complementFrameProgram w ++ complementFrameProgram w) ψ = ψ := by
  let n := literalWires w
  let p : Program (Fin n) := NativePauli.program (fun _ => true) (fun _ => false)
  let e := complementEmbedding w
  have c (φ : Ket (Fin n)) : run (p ++ p) φ = φ := by
    rw [run_append]
    change run (NativePauli.program (fun _ => true) (fun _ => false))
      (run (NativePauli.program (fun _ => true) (fun _ => false)) φ) = φ
    rw [NativePauli.exact_action,NativePauli.exact_action]
    funext y
    have shift (z : Fin n → Bool) : PauliRigidity.shift (fun _ => true) z = (fun i => !z i) := by
      funext i
      simp [PauliRigidity.shift]
    have twice : PauliRigidity.shift (fun _ : Fin n => true) (PauliRigidity.shift (fun _ => true) y) = y := by
      simp [shift]
    simp only [PauliRigidity.pauli,twice]
    simp [PauliRigidity.weight,Slots.phase]
  change run (p.map (Layer.rename e) ++ p.map (Layer.rename e)) ψ = _
  rw [← List.map_append,← placeProg_eq]
  funext y
  rw [placeProg_apply,c]
  congr 1
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [glue_e]
    rfl
  · exact glue_out e _ y j h

/-- Insert the source-generated phase-one literal clock at both tree passes. -/
def emitTreeReadoutWithLoads (up down : Transducer) : Transducer :=
  emitTreeReadout (serialGen emitTreeLoad up) (serialGen down emitTreeLoad)

def treeReadoutWithLoads (w : ℕ) (p q : Program (Fin (frameWidth w))) : Program (Fin (frameWidth w)) :=
  assembledTreeReadout w ([treeLoadLayer w] ++ p) (q ++ [treeLoadLayer w])

theorem emitTreeReadoutWithLoads_output (src : Source) (up down : Transducer)
    (p q : Program (Fin (frameWidth src.paddedWidth)))
    (hu : up.output src.tape = Input.ofList (encode p).bits)
    (hd : down.output src.tape = Input.ofList (encode q).bits) :
    (emitTreeReadoutWithLoads up down).output src.tape =
      Input.ofList (encode (treeReadoutWithLoads src.paddedWidth p q)).bits := by
  let c := encode [treeLoadLayer src.paddedWidth]
  have hl := emitTreeLoad_output src
  have a := serialGen_output emitTreeLoad up src.tape c (encode p) rfl hl hu
  have b := serialGen_output down emitTreeLoad src.tape (encode q) c rfl hd hl
  have aa : (serialGen emitTreeLoad up).output src.tape =
      Input.ofList (encode ([treeLoadLayer src.paddedWidth] ++ p)).bits := by
    simpa only [c,encode,List.map_append] using a
  have bb : (serialGen down emitTreeLoad).output src.tape =
      Input.ofList (encode (q ++ [treeLoadLayer src.paddedWidth])).bits := by
    simpa only [c,encode,List.map_append] using b
  exact emitTreeReadout_output src _ _ _ _ aa bb

theorem emitTreeReadoutWithLoads_read (src : Source) (up down : Transducer)
    (p q : Program (Fin (frameWidth src.paddedWidth)))
    (hu : up.output src.tape = Input.ofList (encode p).bits)
    (hd : down.output src.tape = Input.ofList (encode q).bits) :
    read ((emitTreeReadoutWithLoads up down).output src.tape).toList =
      some ⟨frameWidth src.paddedWidth,treeReadoutWithLoads src.paddedWidth p q⟩ := by
  rw [emitTreeReadoutWithLoads_output src up down p q hu hd,Input.toList_ofList,read_encode_bits]

theorem treeReadoutWithLoads_depth (w : ℕ) (p q : Program (Fin (frameWidth w))) :
    depth (treeReadoutWithLoads w p q) = depth p+depth q+27 := by
  rw [treeReadoutWithLoads,assembledTreeReadout_depth]
  simp only [depth,List.length_append,List.length_singleton]
  omega

/-- Composing the emitted load around the numbered up/down passes leaves
only those two streams and their semantic identification to instantiate. -/
theorem emitIntervalWithTreePasses_read (src : Source) (up down : Transducer)
    (p q : Program (Fin (frameWidth src.paddedWidth)))
    (hu : up.output src.tape = Input.ofList (encode p).bits)
    (hd : down.output src.tape = Input.ofList (encode q).bits) :
    read ((emitIntervalFrame (emitTreeReadoutWithLoads up down)).output src.tape).toList =
      some ⟨frameWidth src.paddedWidth, placedScatterProgram src ++
        treeReadoutWithLoads src.paddedWidth p q ++ placedGatherProgram src ++
        treeReadoutWithLoads src.paddedWidth p q ++ placedScatterProgram src⟩ :=
  emitIntervalFrame_read src _ _ (emitTreeReadoutWithLoads_output src up down p q hu hd)

theorem emitTreeReadoutWithLoads_workspace (up down : Transducer) : ∃ C, ∀ n,
    (emitTreeReadoutWithLoads up down).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitTreeReadoutWithLoads up down).workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalSource
