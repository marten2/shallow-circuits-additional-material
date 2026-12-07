module

public import DepthReduction.Uniform.ShorRadixBoundedSweep

/-! # Emit an exact clean bounded radix node

The safe radix chooses a fixed digit count. For each admitted digit width,
the forward digit loop, root copy, and inverse are fixed by the same native
column construction used by the streamed digit schedule. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixBoundedNode

open Circuit CircuitCode Exact.RadixNode ShorCountScale
open ShorRadixBoundedColumn (selectBounded selectBounded_output work)
open ShorRadixNodeProgram (digitWidth outputWidth carryWidth digitChart)

noncomputable section

abbrev Logical (b r : ℕ) := Digits b r ⊕ Output b r
abbrev Private (b r : ℕ) := Scratch b r ⊕ work b
abbrev Physical (b r : ℕ) := Logical b r ⊕ Private b r

abbrev width (b r : ℕ) : ℕ :=
  (digitWidth b r+outputWidth b r)+((carryWidth b r+outputWidth b r)+Fintype.card (work b))

/-- Keep the output directly alongside the logical digit bank. The carry
wires precede the per-column workspace in the private bank. -/
def chart (b r : ℕ) : Physical b r ≃ Fin (width b r) :=
  let logical := (Equiv.sumCongr (digitChart b r) finProdFinEquiv).trans finSumFinEquiv
  let scratch := (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let privateChart := (Equiv.sumCongr scratch (Fintype.equivFin (work b))).trans finSumFinEquiv
  (Equiv.sumCongr logical privateChart).trans finSumFinEquiv

def numbered (b r : ℕ) : Program (Fin (width b r)) :=
  (ShorRadixNodeProgram.program r (ShorRadixBoundedColumn.program b)).map
    (Layer.rename (chart b r).toEmbedding)

theorem numbered_exact (b r : ℕ) (ψ : Ket (Logical b r)) :
    run (numbered b r) (relabel (chart b r) (cleanInput ψ)) =
      relabel (chart b r) (cleanInput (ψ ∘ radixMove)) := by
  rw [numbered,rename_run]
  simpa only [clean_tensor] using congrArg (relabel (chart b r)) (ShorRadixBoundedColumn.node_exact b r ψ)

theorem numbered_depth_bounded (cap b r : ℕ) (fits : b ≤ cap) :
    depth (numbered b r) ≤ 5*(r*(20*(Nat.clog 2 (ShorCountPrepRadix.inputs cap+1)-1)+7))+1 := by
  change ((ShorRadixNodeProgram.program r (ShorRadixBoundedColumn.program b)).map
    (Layer.rename (chart b r).toEmbedding)).length ≤ _
  rw [List.length_map]
  change depth (ShorRadixNodeProgram.program r (ShorRadixBoundedColumn.program b)) ≤ _
  refine (ShorRadixNodeProgram.program_depth r (ShorRadixBoundedColumn.program b)).trans ?_
  apply Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  simpa only [ShorRadixBoundedColumn.numbered,depth,List.length_map] using
    ShorRadixBoundedColumn.numbered_depth_bounded cap b fits

/-- The selected template is finite code of the machine. The input supplies
only the dimensions determining the safe-radix level. -/
@[no_expose] def emitAtLevel (cap F : ℕ) (level : Query) : Transducer :=
  let r := 2*cutoffExponent F
  selectBounded cap (.reindex (radixDigitsQuery F) level)
    (fun b => literalTape (encode (numbered b r)).bits)

theorem emitAtLevel_output (cap F : ℕ) (positive : 0 < F) (level : Query) (t : Input)
    (size : 2 ≤ t.length) (levelFit : level.eval t 0 ≤ t.length.log2)
    (fits : radixDigits F t.length (level.eval t 0) ≤ cap) :
    let b := radixDigits F t.length (level.eval t 0)
    let r := 2*cutoffExponent F
    (emitAtLevel cap F level).output t = Input.ofList (encode (numbered b r)).bits := by
  have chosen := radixDigitsQuery_eval F positive t size (level.eval t 0) levelFit
  rw [emitAtLevel,selectBounded_output _ _ _ _ _ chosen fits,literalTape_output]

theorem emitAtLevel_read (cap F : ℕ) (positive : 0 < F) (level : Query) (t : Input)
    (size : 2 ≤ t.length) (levelFit : level.eval t 0 ≤ t.length.log2)
    (fits : radixDigits F t.length (level.eval t 0) ≤ cap) :
    let b := radixDigits F t.length (level.eval t 0)
    let r := 2*cutoffExponent F
    read ((emitAtLevel cap F level).output t).toList = some ⟨width b r,numbered b r⟩ := by
  rw [emitAtLevel_output cap F positive level t size levelFit fits,Input.toList_ofList,read_encode_bits]

theorem emitAtLevel_workspace (cap F : ℕ) (level : Query) :
    ∃ C, ∀ n, (emitAtLevel cap F level).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitAtLevel cap F level).workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorRadixBoundedNode
