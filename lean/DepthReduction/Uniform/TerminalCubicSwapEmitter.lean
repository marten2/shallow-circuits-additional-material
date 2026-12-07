module

public import DepthReduction.Uniform.TerminalCubicWriteEmitter
public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalAction
public import DepthReduction.Uniform.TerminalMergePrepWriteAmbientEmit

/-! # Emit two numbered link clocks around a cubic controlled write -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode TerminalInput TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut
  TerminalCompose TerminalSerializedChain SerializedScan TerminalOrigins TerminalSerializedBank
  Manuscript Manuscript.Pair Efficient Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Concatenate a source-derived link row, its cubic writer, and the same
link row. The total width comes from the source-allocated writer. -/
@[no_expose] def cubicSwapSandwich (bank link : Transducer) (logical : Query) : Transducer :=
  let writer := cubicWriteSandwich bank logical
  let width := queryThrough logicalWidthQuery writer
  let clocks := (suffixSerializer (unary 0 1)).comp writer
  (unaryStream width).append (countedClockAppend (countedClockAppend link clocks) link)

def cubicSwapProgram {n : ℕ} (p : Poly (Fin n)) (link : Layer (Fin n)) :
    Program (Fin (n+(bankSlots p).length)) :=
  let row := link.rename (logicalEmbedding n (bankSlots p).length)
  [row] ++ cubicWriteProgram p ++ [row]

theorem cubicSwapSandwich_output (bank link : Transducer) (logical : Query) (t : Input)
    {n : ℕ} (p : Poly (Fin n)) (l : Layer (Fin n)) (logicalWidth : logical.eval t 0 = n)
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3)
    (bankBytes : bank.output t = Input.ofList (putBank (p.map (List.map Fin.val))))
    (linkBytes : link.output t = Input.ofList (putList (putList putGate) [l.gates.map GateCode.encode])) :
    (cubicSwapSandwich bank link logical).output t =
      Input.ofList (encode (cubicSwapProgram p l)).bits := by
  let writer := cubicWriteSandwich bank logical
  let width := queryThrough logicalWidthQuery writer
  let clocks := (suffixSerializer (unary 0 1)).comp writer
  let rows := (encode (cubicWriteProgram p)).clocks
  let links := [l.gates.map GateCode.encode]
  have writerBytes : writer.output t = Input.ofList (putNat (n+(bankSlots p).length) ++
      putList (putList putGate) rows) :=
    cubicWriteSandwich_output bank logical t p logicalWidth cubic bankBytes
  have wide : width.eval t 0 = n+(bankSlots p).length := by
    change logicalWidthQuery.eval (writer.output t) 0 = _
    rw [writerBytes]
    exact readFirstUnary _ _
  have rowBytes : clocks.output t = Input.ofList (putList (putList putGate) rows) := by
    rw [show clocks = (suffixSerializer (unary 0 1)).comp writer from rfl,Transducer.comp_output,writerBytes]
    exact stripUnary_output _ _
  have composition := countedClockAppend_output _ link t _ _
    (countedClockAppend_output link clocks t _ _ linkBytes rowBytes) linkBytes
  rw [cubicSwapSandwich,Transducer.append_output,unaryStream_output,show
    (queryThrough logicalWidthQuery writer).eval t 0 = _ from wide,composition,Input.append_ofList]
  have lift := encode_clock_prefix (logicalEmbedding n (bankSlots p).length) (fun _ => rfl) [l]
  have clockEq : (encode (cubicSwapProgram p l)).clocks = links ++ rows ++ links := by
    change (encode (([l].map (Layer.rename (logicalEmbedding n (bankSlots p).length))) ++
      cubicWriteProgram p ++ ([l].map (Layer.rename (logicalEmbedding n (bankSlots p).length))))).clocks = _
    rw [show ∀ {w} (a b : Program (Fin w)), (encode (a ++ b)).clocks = (encode a).clocks ++
      (encode b).clocks from fun a b => List.map_append]
    rw [show ∀ {w} (a b : Program (Fin w)), (encode (a ++ b)).clocks = (encode a).clocks ++
      (encode b).clocks from fun a b => List.map_append,lift]
    rfl
  change Input.ofList (putNat (n+(bankSlots p).length) ++ putList (putList putGate) (links ++ rows ++ links)) =
    Input.ofList (putNat (n+(bankSlots p).length) ++ putList (putList putGate) (encode (cubicSwapProgram p l)).clocks)
  rw [clockEq]

theorem cubicSwapSandwich_read (bank link : Transducer) (logical : Query) (t : Input)
    {n : ℕ} (p : Poly (Fin n)) (l : Layer (Fin n)) (logicalWidth : logical.eval t 0 = n)
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3)
    (bankBytes : bank.output t = Input.ofList (putBank (p.map (List.map Fin.val))))
    (linkBytes : link.output t = Input.ofList (putList (putList putGate) [l.gates.map GateCode.encode])) :
    read ((cubicSwapSandwich bank link logical).output t).toList =
      some ⟨n+(bankSlots p).length,cubicSwapProgram p l⟩ := by
  rw [cubicSwapSandwich_output bank link logical t p l logicalWidth cubic bankBytes linkBytes,
    Input.toList_ofList,read_encode_bits]

theorem cubicSwapProgram_depth {n : ℕ} (p : Poly (Fin n)) (l : Layer (Fin n))
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3) : depth (cubicSwapProgram p l) ≤ 15 := by
  simpa only [cubicSwapProgram,depth,List.length_append,List.length_cons,List.length_nil] using
    (show 1 + depth (cubicWriteProgram p) + 1 ≤ 15 from by
      have h := cubicWriteProgram_depth p cubic
      omega)

/-- The placed source link row and the numbered cubic bank implement a
parity-controlled bank of swaps on an arbitrary ambient ket. Only the
compiler work suffix needs to start at zero. -/
theorem cubicSwapProgram_action {C D : Type} [DecidableEq C] [DecidableEq D]
    [Fintype C] [Fintype D] {n : ℕ} (p : Poly (Fin n)) (l : Layer (Fin n))
    (controls : D → List C) (e : ControlledSwap.Raw C D ↪ Fin n)
    (perm : p.Perm (rename e (CoherentWrite.polynomial (ControlledSwap.rows controls) CoherentWrite.controls)))
    (link : ∀ ψ, run [l] ψ = run (placeProg e [ControlledSwap.links]) ψ)
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3) (ψ : Ket (Fin n)) :
    run (cubicSwapProgram p l) (relabel (bankLayout p) (cleanInput ψ)) =
      relabel (bankLayout p) (cleanInput (fun x => ψ (glue e (ControlledSwap.moved controls (x ∘ e)) x))) := by
  let lay := bankLayout p
  let targets := (p.map (List.map Fin.val)).map fun r => r[2]?.getD 0
  have within : ∀ i ∈ targets, i < n := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    obtain ⟨term,member,rfl⟩ := List.mem_map.mp hr
    have length : 2 < term.length := by rw [cubic _ member]; decide
    rw [List.getElem?_eq_getElem (by simp only [List.length_map]; exact length),
      Option.getD_some,List.getElem_map]
    exact (term[2]).isLt
  have edge (v : Ket (Fin n)) :
      run [l.rename (logicalEmbedding n (bankSlots p).length)] (relabel lay (cleanInput v)) =
        relabel lay (cleanInput (run [l] v)) := by
    have placed : [l.rename (logicalEmbedding n (bankSlots p).length)] =
        (parallel [l] ([] : Program (NativeBank.Work p))).map (Layer.rename lay.toEmbedding) := by
      rw [parallel_nil_eq,map_rename_rename]
      rfl
    rw [placed,rename_run,logical_action]
  unfold cubicSwapProgram
  rw [run_append,run_append,edge]
  change run [l.rename (logicalEmbedding n (bankSlots p).length)]
    (run (cubicWriteProgram p) (relabel lay (cleanInput (run [l] ψ)))) = _
  rw [show run (cubicWriteProgram p) (relabel lay (cleanInput (run [l] ψ))) =
      relabel lay (cleanInput (run [sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))]
        (NativeBank.action p (run [sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))]
          (run [l] ψ))))) from prepWriteSandwich_action p targets within (run [l] ψ),edge]
  exact congrArg (fun u => relabel lay (cleanInput u))
    (controlledSwap_cubic_sandwich controls e p perm [l] link ψ)

theorem cubicSwapSandwich_workspace (bank link : Transducer) (logical : Query) :
    ∃ C, ∀ n, (cubicSwapSandwich bank link logical).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(cubicSwapSandwich bank link logical).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
