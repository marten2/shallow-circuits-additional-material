module

public import DepthReduction.Uniform.ShorRailEmit

/-! # Exact Shor interval flags without supplied rails -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank CircuitCode ShorUniform Exact.ShorModExp Exact.DyadicCatalysis
open Exact.VasconcelosWideCircuit (relabel_basis)
open Manuscript.Pair (parallel_nil_eq map_rename_rename rename_congr)
open ShorParityEmit (serialGen serialGen_output)

def coldRails {w : ℕ} (x : Fin w → Bool) : Fin (railWires w) → Bool :=
  Sum.elim x (fun _ => false) ∘ (railCellsChart w).symm

/-- Only the positive input wires and the output flags may be occupied.
The negative and true rails are internal work of the entire stage. -/
noncomputable def coldIntervalKet (src : Source) (x : Fin src.paddedWidth → Bool)
    (b : Fin (src.paddedWidth+1) → Bool) : Ket (Fin (frameWidth src.paddedWidth)) :=
  relabel (frameChart src.paddedWidth) (tensor (basis (coldRails x))
    (cleanInput (basis (frameLogicalWord (fun _ => false) (fun _ => false) b))))

def coldIntervalWord (src : Source) (x : Fin src.paddedWidth → Bool)
    (b : Fin (src.paddedWidth+1) → Bool) : Fin (frameWidth src.paddedWidth) → Bool :=
  (Sum.elim (coldRails x) (Sum.elim (frameLogicalWord (fun _ => false) (fun _ => false) b)
    (fun _ => false))) ∘ (frameChart src.paddedWidth).symm

theorem coldIntervalKet_basis (src : Source) (x : Fin src.paddedWidth → Bool)
    (b : Fin (src.paddedWidth+1) → Bool) : coldIntervalKet src x b = basis (coldIntervalWord src x b) := by
  rw [coldIntervalKet,Exact.PlacedReversibleRows.clean_basis,← tensor_basis,relabel_basis]
  rfl

theorem coldIntervalWord_flag (src : Source) (x : Fin src.paddedWidth → Bool)
    (b : Fin (src.paddedWidth+1) → Bool) (i : Fin (src.paddedWidth+1)) :
    coldIntervalWord src x b (frameIntervalFlag src.paddedWidth i) = b i := by
  simp [coldIntervalWord,frameIntervalFlag,frameLogicalWord]

private def railPlacement (w : ℕ) :
    RailCells w ⊕ (ReadoutLogical w ⊕ ReadoutScratch w) ≃ Fin (frameWidth w) :=
  (Equiv.sumCongr (railCellsChart w) (Equiv.refl _)).trans (frameChart w)

private theorem railFrameProgram_placed (prepare : Bool) (w : ℕ) :
    railFrameProgram prepare w =
      (parallel (railPhase prepare w) ([] : Program (ReadoutLogical w ⊕ ReadoutScratch w))).map
        (Layer.rename (railPlacement w).toEmbedding) := by
  rw [railFrameProgram,parallel_nil_eq,parallel_nil_eq,map_rename_rename,map_rename_rename]
  apply rename_congr
  intro i
  apply Fin.ext
  change (railFrameChart w (.inl i)).val = (frameChart w (.inl (railCellsChart w i))).val
  rw [frameChart_rail]
  rfl

private theorem rail_relabel (w : ℕ) (u : RailCells w → Bool)
    (ψ : Ket (ReadoutLogical w ⊕ ReadoutScratch w)) :
    relabel (railPlacement w) (tensor (basis u) ψ) =
      relabel (frameChart w) (tensor (basis (u ∘ (railCellsChart w).symm)) ψ) := by
  classical
  funext y
  have eq :
      (y ∘ railPlacement w) ∘ Sum.inl = u ↔
      (y ∘ frameChart w) ∘ Sum.inl = u ∘ (railCellsChart w).symm := by
    constructor
    · intro h
      funext j
      have atBit := congrFun h ((railCellsChart w).symm j)
      change y (frameChart w (.inl (railCellsChart w ((railCellsChart w).symm j)))) =
        u ((railCellsChart w).symm j) at atBit
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using atBit
    · intro h
      funext i
      change y (frameChart w (.inl (railCellsChart w i))) = u i
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun h (railCellsChart w i)
  simp only [relabel,tensor,basis,eq]
  have tail : (y ∘ railPlacement w) ∘ Sum.inr = (y ∘ frameChart w) ∘ Sum.inr := by
    funext j
    rfl
  rw [tail]
  by_cases hit : (y ∘ frameChart w) ∘ Sum.inl = u ∘ (railCellsChart w).symm <;> simp [hit]

theorem railPrep_cold (src : Source) (x : Fin src.paddedWidth → Bool) (b : Fin (src.paddedWidth+1) → Bool) :
    run (railFrameProgram true src.paddedWidth) (coldIntervalKet src x b) =
      initializedFrameKet src x (fun _ => false) (fun _ => false) b := by
  rw [coldIntervalKet,coldRails,← rail_relabel,railFrameProgram_placed,rename_run,parallel_run,run_nil]
  change relabel _ (tensor (run (railPrep _) _) _) = _
  rw [railPrep_basis,rail_relabel,railLoaded_chart]
  rfl

theorem railClear_hot (src : Source) (x : Fin src.paddedWidth → Bool) (b : Fin (src.paddedWidth+1) → Bool) :
    run (railFrameProgram false src.paddedWidth)
      (initializedFrameKet src x (fun _ => false) (fun _ => false) b) = coldIntervalKet src x b := by
  rw [initializedFrameKet,← railLoaded_chart,← rail_relabel,railFrameProgram_placed,rename_run,parallel_run,run_nil]
  change relabel _ (tensor (run (railClear _) _) _) = _
  rw [railClear_basis,rail_relabel]
  rfl

/-- Prepare rails from the data, execute the numbered interval frame, and
erase the rail work. Replay of the same block XORs the flags away. -/
noncomputable def coldIntervalProgram (src : Source) : Program (Fin (frameWidth src.paddedWidth)) :=
  railFrameProgram true src.paddedWidth ++ nativeTreeIntervalFrame src ++ railFrameProgram false src.paddedWidth

theorem coldIntervalProgram_basis (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool)
    (subtotal : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat)
    (target : Fin (src.paddedWidth+1) → Bool) :
    run (coldIntervalProgram src) (coldIntervalKet src (padIntervalData s) target) =
      coldIntervalKet src (padIntervalData s)
        (fun i => xor (target i) (ShorCorrectionSchedule.paddedFlags src (oddBankSize src.crtBound) _ s i)) := by
  rw [coldIntervalProgram,run_append,run_append,railPrep_cold,nativeTreeIntervalFrame_xor src a valid s subtotal,
    railClear_hot]

theorem coldIntervalProgram_depth (src : Source) :
    depth (coldIntervalProgram src) = 40*ShorCountingReadout.height src.paddedWidth+75 := by
  have each := nativeTreeIntervalFrame_depth src
  have on := railFrameProgram_depth true src.paddedWidth
  have off := railFrameProgram_depth false src.paddedWidth
  simp only [coldIntervalProgram,depth,List.length_append]
  unfold depth at each on off
  omega

@[no_expose] def emitColdInterval : Transducer :=
  serialGen (serialGen (emitRailFrame true) emitSourceTreeInterval) (emitRailFrame false)

noncomputable def coldIntervalCode (src : Source) : CircuitCode :=
  let w := src.paddedWidth
  ⟨frameWidth w,(encode (railFrameProgram true w)).clocks ++ (sourceTreeIntervalCode src).clocks ++
    (encode (railFrameProgram false w)).clocks⟩

set_option maxHeartbeats 400000 in
theorem emitColdInterval_output (src : Source) :
    emitColdInterval.output src.tape = Input.ofList (coldIntervalCode src).bits := by
  let p := encode (railFrameProgram true src.paddedWidth)
  let q := sourceTreeIntervalCode src
  let r := encode (railFrameProgram false src.paddedWidth)
  let l := serialGen (emitRailFrame true) emitSourceTreeInterval
  have first := serialGen_output (emitRailFrame true) emitSourceTreeInterval src.tape p q rfl
    (emitRailFrame_output true src) (emitSourceTreeInterval_output src)
  exact serialGen_output l (emitRailFrame false) src.tape ⟨p.width,p.clocks++q.clocks⟩ r rfl
    first (emitRailFrame_output false src)

theorem coldIntervalCode_decode (src : Source) :
    (coldIntervalCode src).decode = some (coldIntervalProgram src) := by
  have h := sourceTreeIntervalCode_decode src
  change (sourceTreeIntervalCode src).clocks.mapM (decodeClock (frameWidth src.paddedWidth)) = _ at h
  have p := decode_encode (railFrameProgram true src.paddedWidth)
  have q := decode_encode (railFrameProgram false src.paddedWidth)
  change (encode (railFrameProgram true src.paddedWidth)).clocks.mapM (decodeClock (frameWidth src.paddedWidth)) = _ at p
  change (encode (railFrameProgram false src.paddedWidth)).clocks.mapM (decodeClock (frameWidth src.paddedWidth)) = _ at q
  change (((encode (railFrameProgram true src.paddedWidth)).clocks ++ (sourceTreeIntervalCode src).clocks ++
    (encode (railFrameProgram false src.paddedWidth)).clocks).mapM (decodeClock (frameWidth src.paddedWidth))) = _
  rw [List.mapM_append,List.mapM_append,p,q,h]
  rfl

theorem emitColdInterval_read (src : Source) :
    read (emitColdInterval.output src.tape).toList =
      some ⟨frameWidth src.paddedWidth,coldIntervalProgram src⟩ := by
  rw [emitColdInterval_output,Input.toList_ofList,read_bits,coldIntervalCode_decode]
  rfl

theorem emitColdInterval_workspace :
    ∃ C, ∀ n, emitColdInterval.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitColdInterval.workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalSource
