module

public import DepthReduction.Uniform.TerminalMergeChildJoin
public import DepthReduction.Uniform.TerminalMergeSuccessorRecords

/-! # Compose the source-emitted exteriors with a transcript-retaining child -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks
  SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

theorem withTranscript_zero {n r : ℕ} (ψ : Ket (Fin n)) :
    withTranscript ψ (NativeBank.basis fun _ : Fin r => false) =
      cleanPrefix (Nat.le_add_right n r) ψ := by
  unfold withTranscript cleanPrefix
  rw [← Pair.cleanInput_eq_tensor,writePrefixLayout_numbered_clean (Equiv.refl (Fin r))]
  rfl

private theorem prefix_run_withTranscript {n m r : ℕ} (fit : n ≤ m) (p : Program (Fin n))
    (ψ : Ket (Fin n)) (η : Ket (Fin r)) :
    run (p.map (Layer.rename (Fin.castLEEmb (fit.trans (Nat.le_add_right m r)))))
      (withTranscript (cleanPrefix fit ψ) η) =
        withTranscript (cleanPrefix fit (run p ψ)) η := by
  rw [← show (p.map (Layer.rename (Fin.castLEEmb fit))).map
      (Layer.rename (Fin.castLEEmb (Nat.le_add_right m r))) =
        p.map (Layer.rename (Fin.castLEEmb (fit.trans (Nat.le_add_right m r)))) from by
    rw [Pair.map_rename_rename]
    congr 1]
  rw [run_withTranscript,prefixCircuit_logical]

/-- The child transcript need only be independent of the arbitrary old
input. Both private regions start and finish zero, and the prescribed parent
records and child's transcript appear in their respective output positions. -/
theorem rawMergeWithPlacedChildRecords_read (bound : ℕ) (oldWidth : Query) (child : Transducer)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (mid : let t := mergeTape cuts (encodedBanks s.chain name)
      let old := fun a : s.chain.Register => name a.val
      let oldInj := inj.comp Subtype.val_injective
      ∀ {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) →
        ∃ (M r : ℕ) (fit : CanonicalMergeOldWidth s ≤ M) (body : Program (Fin (M+r)))
          (records : Ket (Fin r)),
          let e := extractionAmbient s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj
          read (child.output t).toList = some ⟨M+r,body⟩ ∧
          ∀ ξ : Ket (Wl s.chain s.spectators.Wire),
            run body (withTranscript (cleanPrefix fit (relabel e ξ)) (NativeBank.basis fun _ => false)) =
              withTranscript (cleanPrefix fit
                (relabel e (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ξ))) records) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (N r T : ℕ) (fit : CanonicalMergeOldWidth s ≤ N) (wide : N+r ≤ T)
      (p : Program (Fin T)) (records : Ket (Fin r)),
        let rows := factorExpandedBanks h
        let order := factorExpandedBanks_perm h
        let entry := alignedPrepAmbient s h rows order old oldInj
        let leave := extractionAmbient s h rows order old oldInj
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
        read ((rawMergeWithPlacedChild bound oldWidth child).output t).toList = some ⟨T,p⟩ ∧
        ∀ ψ : Ket s.old.Wire,
          run p (cleanPrefix (fit.trans ((Nat.le_add_right N r).trans wide))
            (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
              cleanPrefix wide (withTranscript (cleanPrefix fit (relabel leave
                (tensor (execute s.steps ψ) ((mergeGadget s).physical (merge_branches s hd hro)).records))) records) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  obtain ⟨bs,h,F,preFit,front,back,bank,frontRead,backRead,frontAct,backAct⟩ :=
    rawNativeMergeAroundChild_read bound oldWidth s name inj cuts table hd hro degree oldExact
  obtain ⟨N,r,fits,body,records,bodyRead,bodyAct⟩ := mid h bank
  let T := max F (N+r)
  let upFront : F ≤ T := le_max_left ..
  let upBody : N+r ≤ T := le_max_right ..
  let transFit : N ≤ N+r := Nat.le_add_right N r
  let f := front.map (Layer.rename (Fin.castLEEmb upFront))
  let m := body.map (Layer.rename (Fin.castLEEmb upBody))
  let b := back.map (Layer.rename (Fin.castLEEmb ((fits.trans transFit).trans upBody)))
  let first := maximumSerialCircuitEmitter (rawNativeMergePrefix bound oldWidth) child
  let w := declaredCircuitWidth first
  let bEm := prefixCircuitEmitter (rawNativeMergeSuffix bound oldWidth) w
  have head := maximumSerialCircuitEmitter_read (rawNativeMergePrefix bound oldWidth) child t front body frontRead bodyRead
  have bRead := prefixCircuitEmitter_read (rawNativeMergeSuffix bound oldWidth) w t back
    ((fits.trans transFit).trans upBody) backRead (declaredCircuitWidth_eval first t (f++m) head 0)
  have decoded := serialGen_read first bEm t T (f ++ m) b head bRead
  refine ⟨bs,h,N,r,T,fits,upBody,(f ++ m) ++ b,records,bank,?_,fun ψ => ?_⟩
  · rw [rawMergeWithPlacedChild_eq]
    exact decoded
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let entry := alignedPrepAmbient s h rows order old oldInj
  let exit := extractionAmbient s h rows order old oldInj
  let g := mergeGadget s
  let start := relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false))
  let ξ := run (ι := Wl s.chain s.spectators.Wire) g.enter
    (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))
  let finish := relabel exit (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records)
  let ξ' := relabel exit (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ξ)
  change run ((f ++ m) ++ b) (cleanPrefix ((fits.trans transFit).trans upBody) start) =
    cleanPrefix upBody (withTranscript (cleanPrefix fits finish) records)
  have begin := cleanPrefix_lift preFit upFront front start (relabel exit ξ) (frontAct ψ)
  rw [run_append,run_append,show run f (cleanPrefix ((fits.trans transFit).trans upBody) start) =
    cleanPrefix ((fits.trans transFit).trans upBody) (relabel exit ξ) from begin,
    ← cleanPrefix_trans (fits.trans transFit) upBody,← cleanPrefix_trans fits transFit,← withTranscript_zero]
  let middleIn := withTranscript (cleanPrefix fits (relabel exit ξ)) (NativeBank.basis fun _ : Fin r => false)
  let middleOut := withTranscript (cleanPrefix fits ξ') records
  have actionMid : run m (cleanPrefix upBody middleIn) = cleanPrefix upBody middleOut := by
    change run (body.map (Layer.rename (Fin.castLEEmb upBody))) (cleanPrefix upBody middleIn) = _
    rw [prefixCircuit_logical]
    exact congrArg (cleanPrefix upBody) (bodyAct ξ)
  rw [show run m (cleanPrefix upBody middleIn) = cleanPrefix upBody middleOut from actionMid]
  let shorter := back.map (Layer.rename (Fin.castLEEmb (fits.trans transFit)))
  have after :=
    prefix_run_withTranscript fits back ξ' records
  have twice : shorter.map (Layer.rename (Fin.castLEEmb upBody)) = b := by
    rw [Pair.map_rename_rename]
    congr 1
  rw [← twice,prefixCircuit_logical,show run shorter middleOut = _ from after,backAct ψ]

end

end DepthReduction.Uniform.TerminalMergeReceiver
