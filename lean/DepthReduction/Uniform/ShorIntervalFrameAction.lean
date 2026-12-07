module

public import DepthReduction.Uniform.ShorIntervalFrameDecode
public import DepthReduction.Manuscript.PairProgramsAux

/-! # Clean placement of the interval computation on its serialized register chart -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank CircuitCode ShorUniform Exact.PlacedReversibleRows
open Exact.VasconcelosWideCircuit (relabel_basis)
open Manuscript.Pair (parallel_nil_eq nil_parallel_eq map_rename_rename rename_congr)

abbrev FrameAbstract (w : ℕ) := Fin (railWires w) ⊕ (ReadoutLogical w ⊕ ReadoutScratch w)

private def partition (w : ℕ) :
    Fin (railWires w) ⊕ (Fin (flagWidth w) ⊕ GatherSpectator w) ≃
      (((Fin (railWires w) ⊕ Fin (literalWires w)) ⊕ Fin (flagWidth w)) ⊕
        (Fin (clauseRows w) × RowScratch w)) where
  toFun
    | .inl r => .inl (.inl (.inl r))
    | .inr (.inl f) => .inl (.inr f)
    | .inr (.inr (.inl i)) => .inl (.inl (.inr i))
    | .inr (.inr (.inr a)) => .inr a
  invFun
    | .inl (.inl (.inl r)) => .inl r
    | .inl (.inl (.inr i)) => .inr (.inr (.inl i))
    | .inl (.inr f) => .inr (.inl f)
    | .inr a => .inr (.inr (.inr a))
  left_inv := by rintro (r|(f|(i|a))) <;> rfl
  right_inv := by rintro (((r|i)|f)|a) <;> rfl

private def numberFrame (w : ℕ) :
    (((Fin (railWires w) ⊕ Fin (literalWires w)) ⊕ Fin (flagWidth w)) ⊕
      (Fin (clauseRows w) × RowScratch w)) ≃ Fin (frameWidth w) :=
  (Equiv.sumCongr ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
    finProdFinEquiv).trans finSumFinEquiv

/-- The algebraic clean-input chart fixes the same addresses as the serialized frame. -/
@[no_expose] def frameChart (w : ℕ) : FrameAbstract w ≃ Fin (frameWidth w) :=
  (Equiv.sumCongr (Equiv.refl _) (readoutGatherLayout w).symm).trans
    ((partition w).trans (numberFrame w))

/-- The actual frame split: all exterior wires, followed by row-major tree work. -/
def frameTreeChart (w : ℕ) : FrameAbstract w ≃
    Fin (scatterWidth w+flagWidth w) ⊕ Fin (rowBankWidth w) :=
  (frameChart w).trans finSumFinEquiv.symm

theorem frameTreeChart_numbered (w : ℕ) : (frameTreeChart w).trans finSumFinEquiv = frameChart w := by
  ext j
  simp [frameTreeChart]

theorem frameTreeChart_work (w : ℕ) (j : Fin (clauseRows w) × RowScratch w) :
    frameTreeChart w (.inr (.inr (.inl j))) = .inr (finProdFinEquiv j) := by
  apply finSumFinEquiv.injective
  change finSumFinEquiv (finSumFinEquiv.symm (frameChart w (.inr (.inr (.inl j))))) = _
  rw [Equiv.apply_symm_apply,frameChart]
  change numberFrame w (partition w (.inr ((readoutGatherLayout w).symm (.inr (.inl j))))) = _
  rw [readoutGatherLayout_work]
  rfl

theorem frameChart_rail (w : ℕ) (r : Fin (railWires w)) :
    (frameChart w (.inl r)).val = r.val := by rw [frameChart]; rfl

theorem frameChart_literal (w : ℕ) (i : Fin (literalWires w)) :
    (frameChart w (.inr (.inl (.inl (.inl i))))).val = railWires w+i.val := by
  rw [frameChart]
  change ((numberFrame w) (partition w (.inr ((readoutGatherLayout w).symm (.inl (.inl (.inl i))))))).val = _
  rw [readoutGatherLayout_literal]
  rfl

def frameIntervalFlag (w : ℕ) (i : Fin (w+1)) : Fin (frameWidth w) :=
  frameChart w (.inr (.inl (.inr i)))

theorem frameIntervalFlag_value (w : ℕ) (i : Fin (w+1)) :
    (frameIntervalFlag w i).val = scatterWidth w+clauseRows w+gatherWires w+i.val := by
  rw [frameIntervalFlag,frameChart]
  have hit := readoutGatherLayout_target w i
  have k := congrArg (readoutGatherLayout w).symm hit
  rw [Equiv.symm_apply_apply] at k
  change (numberFrame w (partition w (.inr ((readoutGatherLayout w).symm (.inl (.inr i)))))).val = _
  rw [← k]
  change scatterWidth w+(clauseRows w+gatherWires w+i.val) = _
  omega

def frameReadoutEmbedding (w : ℕ) : (ReadoutLogical w ⊕ ReadoutScratch w) ↪ Fin (frameWidth w) :=
  Function.Embedding.inr.trans (frameChart w).toEmbedding

theorem frameReadoutEmbedding_work (w : ℕ) (j : Fin (clauseRows w) × RowScratch w) :
    (frameReadoutEmbedding w (.inr (.inl j))).val =
      scatterWidth w+flagWidth w+(finProdFinEquiv j).val := by
  change (frameChart w (.inr (.inr (.inl j)))).val = _
  rw [← frameTreeChart_numbered w]
  change (finSumFinEquiv (frameTreeChart w (.inr (.inr (.inl j))))).val = _
  rw [frameTreeChart_work]
  rfl

@[no_expose] noncomputable def placedFullReadout (w : ℕ) : Program (Fin (frameWidth w)) :=
  (fullReadoutProgram w).map (Layer.rename (frameReadoutEmbedding w))

private theorem liftReadout (w : ℕ) (p : Program (ReadoutLogical w ⊕ ReadoutScratch w)) :
    (parallel ([] : Program (Fin (railWires w))) p).map (Layer.rename (frameChart w).toEmbedding) =
      p.map (Layer.rename (frameReadoutEmbedding w)) := by
  rw [nil_parallel_eq,map_rename_rename]
  rfl

private theorem gatherAddress (w : ℕ) (f : Fin (flagWidth w)) :
    frameChart w (.inr (readoutGatherLayout w (.inl f))) = frameGatherEmbedding w f := by
  apply Fin.ext
  change ((numberFrame w) (partition w (.inr ((readoutGatherLayout w).symm
    (readoutGatherLayout w (.inl f)))))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem frameReadoutEmbedding_clause (w : ℕ) (r : Fin (clauseRows w)) :
    (frameReadoutEmbedding w (.inl (.inl (.inr r)))).val = scatterWidth w+r.val := by
  rw [← readoutGatherLayout_clause w r]
  change ((frameChart w) (.inr (readoutGatherLayout w (.inl (ShorParityEmit.layout
    (clauseRows w) (gatherRows w) (w+1) (.inl r)))))).val = _
  rw [gatherAddress]
  rfl

theorem placedGather_eq (src : Source) :
    placedGatherProgram src = (readoutGather src.paddedWidth).map
      (Layer.rename (frameReadoutEmbedding src.paddedWidth)) := by
  let w := src.paddedWidth
  rw [placedGatherProgram_def,readoutGather_def]
  rw [parallel_nil_eq,map_rename_rename,map_rename_rename]
  apply rename_congr
  intro f
  exact (gatherAddress w f).symm

theorem placedGather_exact (src : Source)
    (φ : Ket (Fin (railWires src.paddedWidth))) (ψ : Ket (ReadoutLogical src.paddedWidth)) :
    let w := src.paddedWidth
    run (placedGatherProgram src)
      (relabel (frameChart w) (tensor φ (cleanInput (A := ReadoutScratch w) ψ))) =
      relabel (frameChart w) (tensor φ (cleanInput (ψ ∘ readoutGatherMove w))) := by
  dsimp only
  rw [placedGather_eq,← liftReadout,rename_run,parallel_run,run_nil,readoutGather_exact]

/-- The readout and actual emitted gather, with the rail bank held unchanged. -/
theorem placedReadoutGather_exact (src : Source)
    (φ : Ket (Fin (railWires src.paddedWidth))) (ψ : Ket (ReadoutLogical src.paddedWidth)) :
    let w := src.paddedWidth
    run (placedFullReadout w ++ placedGatherProgram src ++ placedFullReadout w)
      (relabel (frameChart w) (tensor φ (cleanInput (A := ReadoutScratch w) ψ))) =
      relabel (frameChart w) (tensor φ (cleanInput (ψ ∘ intervalReadoutMove w))) := by
  dsimp only
  let w := src.paddedWidth
  rw [placedGather_eq]
  change run ((fullReadoutProgram w).map (Layer.rename (frameReadoutEmbedding w)) ++
    (readoutGather w).map (Layer.rename (frameReadoutEmbedding w)) ++
    (fullReadoutProgram w).map (Layer.rename (frameReadoutEmbedding w))) _ = _
  rw [← List.map_append,← List.map_append]
  rw [← intervalReadout_def]
  rw [← liftReadout,rename_run,parallel_run,run_nil,intervalReadout_exact]

theorem placedFullReadout_depth (w : ℕ) : depth (placedFullReadout w) ≤ 20*ShorCountingReadout.height w+27 := by
  simpa only [placedFullReadout,depth,List.length_map] using fullReadoutProgram_depth w

@[no_expose] noncomputable def nativeIntervalFrame (src : Source) : Program (Fin (frameWidth src.paddedWidth)) :=
  placedScatterProgram src ++ placedFullReadout src.paddedWidth ++ placedGatherProgram src ++
    placedFullReadout src.paddedWidth ++ placedScatterProgram src

theorem nativeIntervalFrame_def (src : Source) : nativeIntervalFrame src =
    placedScatterProgram src ++
      (placedFullReadout src.paddedWidth ++ placedGatherProgram src ++ placedFullReadout src.paddedWidth) ++
      placedScatterProgram src := by rw [nativeIntervalFrame]; simp only [List.append_assoc]

theorem nativeIntervalFrame_depth (src : Source) :
    depth (nativeIntervalFrame src) ≤ 40*ShorCountingReadout.height src.paddedWidth+61 := by
  have d := placedFullReadout_depth src.paddedWidth
  have g := intervalFlagsProgram_depth src.paddedWidth
  simp only [nativeIntervalFrame,depth,List.length_append,placedGatherProgram_def,placedScatterProgram,
    List.length_map,List.length_singleton]
  unfold depth at d g
  omega

theorem emitNativeIntervalFrame_read (src : Source) (readout : Transducer)
    (emit : readout.output src.tape = Input.ofList (encode (placedFullReadout src.paddedWidth)).bits) :
    read ((emitIntervalFrame readout).output src.tape).toList =
      some ⟨frameWidth src.paddedWidth,nativeIntervalFrame src⟩ := emitIntervalFrame_read src readout _ emit

end DepthReduction.Uniform.ShorIntervalSource
