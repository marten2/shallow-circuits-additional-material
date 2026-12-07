module

public import DepthReduction.Uniform.TerminalMergeCopyClockEmit
public import DepthReduction.Uniform.TerminalMergeRetireOrdinary

/-! # The aligned copy-encoder row emitter on the raw ordinary source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge CircuitCode Paper.Composition TerminalInput TerminalMergeRecords TerminalNameFlatten
  TerminalMergeSchedule TerminalMergeBanks TerminalSeedSerialize TerminalOrdinaryElimination SerializedSeedNames

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- All three copy encoder rows. The incoming frame supplies its old width.
The copy counts and physical slots are generated directly from the source. -/
@[no_expose] def ordinaryCopyClock (clock : Fin 3) (oldWidth : Query) : Transducer :=
  emittedCopyClock clock ordinaryMergedBanks ordinaryRetireBanks oldWidth

theorem ordinaryCopyClock_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (v : Register) (oldWidth : Query)
    (oldExact : oldWidth.eval (Input.ofList (encode p).bits) 0 =
      (activeNames (Elim.elimChain (orderedRelayChain p))).length + Fintype.card v.Wire) :
    let c := Elim.elimChain (orderedRelayChain p)
    let s : RoundState := ⟨c,v⟩
    let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
    ∃ (bs : List (Poly (Merge.Sym c))) (h : List.Forall₂ List.Perm bs (symBanks c))
      (families : Fin (encoderOwnerValues (factorEvents old bs)).length → Copied c),
      Function.Injective families ∧
      ∀ clock : Fin 3, (ordinaryCopyClock clock oldWidth).output (Input.ofList (encode p).bits) =
        Input.ofList (putList putGate (emittedCopyClockRow clock s h (factorExpandedBanks h) families)) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let s : RoundState := ⟨c,v⟩
  let t := Input.ofList (encode p).bits
  let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
  have inj : Function.Injective old :=
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective).comp Subtype.val_injective
  obtain ⟨bs,h,source⟩ := ordinaryMergedBanks_output p ordinary
  let rows := factorExpandedBanks h
  let names := encodedBanks (factorChildChain rows) (factorPositionCode old)
  let owners := encoderOwnerValues (factorEvents old bs)
  have exactBanks : ordinaryRetireBanks.output t = nestedNameTape names := by
    rw [ordinaryRetireBanks,Transducer.comp_output,source]
    exact factorPhysicalBanks_output old inj h
  have line (clock : Fin 3) :=
    emittedCopyClock_output clock s h rows (factorExpandedBanks_perm h) old inj ordinaryMergedBanks ordinaryRetireBanks
      oldWidth t source exactBanks oldExact
  obtain ⟨family,code,_⟩ := line 0
  have nd : owners.Nodup := (List.nodup_range).filter _
  refine ⟨bs,h,family,?_,?_⟩
  · intro j k eq
    apply Fin.ext
    have same := (code j).trans ((congrArg (fun w : Copied c => factorPairName old w.val+1) eq).trans (code k).symm)
    exact (List.nodup_iff_injective_get.mp nd) same |> congrArg Fin.val
  · intro clock
    obtain ⟨f,code',out⟩ := line clock
    have same : f = family := by
      funext j
      apply Subtype.ext
      apply factorPairName_injective old inj
      exact Nat.add_right_cancel ((code' j).symm.trans (code j))
    rw [same] at out
    exact out

theorem ordinaryCopyClock_workspace (clock : Fin 3) (oldWidth : Query) :
    ∃ C, ∀ n, (ordinaryCopyClock clock oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(ordinaryCopyClock clock oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
