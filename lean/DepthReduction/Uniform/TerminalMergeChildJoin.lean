module

public import DepthReduction.Uniform.TerminalMergeAroundChild
public import DepthReduction.Uniform.TerminalMergeSuccessorAction

/-! # Compose a placed clean child with the source-emitted exteriors -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks
  SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

/-- The placed child and parent preparation reuse the same numeric prefix.
Clock lists and width headers are computed from the actual decoders. -/
def rawMergeWithPlacedChild (bound : ℕ) (oldWidth : Query) (child : Transducer) : Transducer :=
  let first := maximumSerialCircuitEmitter (rawNativeMergePrefix bound oldWidth) child
  serialGen first (prefixCircuitEmitter (rawNativeMergeSuffix bound oldWidth) (declaredCircuitWidth first))

theorem rawMergeWithPlacedChild_eq (bound : ℕ) (oldWidth : Query) (child : Transducer) :
    rawMergeWithPlacedChild bound oldWidth child =
      let first := maximumSerialCircuitEmitter (rawNativeMergePrefix bound oldWidth) child
      serialGen first (prefixCircuitEmitter (rawNativeMergeSuffix bound oldWidth) (declaredCircuitWidth first)) :=
  rfl

/-- A source-emitted middle block on the parent extraction chart can replace
the entire original bank executor. Parent and child private suffixes are
zero at both boundaries. Only the parent's prescribed records are kept. -/
theorem rawMergeWithPlacedChild_read (bound : ℕ) (oldWidth : Query) (child : Transducer)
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
        ∃ (M : ℕ) (fit : CanonicalMergeOldWidth s ≤ M) (p : Program (Fin M)),
          let e := extractionAmbient s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj
          read (child.output t).toList = some ⟨M,p⟩ ∧
          ∀ ξ : Ket (Wl s.chain s.spectators.Wire),
            run p (cleanPrefix fit (relabel e ξ)) = cleanPrefix fit
              (relabel e (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ξ))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (N : ℕ) (fit : CanonicalMergeOldWidth s ≤ N) (p : Program (Fin N)),
        let rows := factorExpandedBanks h
        let order := factorExpandedBanks_perm h
        let entry := alignedPrepAmbient s h rows order old oldInj
        let leave := extractionAmbient s h rows order old oldInj
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
        read ((rawMergeWithPlacedChild bound oldWidth child).output t).toList = some ⟨N,p⟩ ∧
        ∀ ψ : Ket s.old.Wire,
          run p (cleanPrefix fit (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
            cleanPrefix fit (relabel leave
              (tensor (execute s.steps ψ) ((mergeGadget s).physical (merge_branches s hd hro)).records)) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  obtain ⟨bs,h,F,preFit,front,back,bank,frontRead,backRead,frontAct,backAct⟩ :=
    rawNativeMergeAroundChild_read bound oldWidth s name inj cuts table hd hro degree oldExact
  obtain ⟨M,midFit,body,bodyRead,bodyAct⟩ := mid h bank
  let N := max F M
  let upFront : F ≤ N := le_max_left ..
  let upBody : M ≤ N := le_max_right ..
  let fits : CanonicalMergeOldWidth s ≤ N := preFit.trans upFront
  let f := front.map (Layer.rename (Fin.castLEEmb upFront))
  let m := body.map (Layer.rename (Fin.castLEEmb upBody))
  let b := back.map (Layer.rename (Fin.castLEEmb fits))
  let frontEmitter := rawNativeMergePrefix bound oldWidth
  let backEmitter := rawNativeMergeSuffix bound oldWidth
  let first := maximumSerialCircuitEmitter frontEmitter child
  have head := maximumSerialCircuitEmitter_read frontEmitter child t front body frontRead bodyRead
  have tail := prefixCircuitEmitter_read backEmitter (declaredCircuitWidth first) t back fits backRead
    (declaredCircuitWidth_eval first t (f ++ m) head 0)
  refine ⟨bs,h,N,fits,(f ++ m) ++ b,bank,serialGen_read _ _ t N _ _ head tail,fun ψ => ?_⟩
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
  change run ((f ++ m) ++ b) (cleanPrefix fits start) = cleanPrefix fits finish
  rw [run_append,run_append,cleanPrefix_lift preFit upFront front start (relabel exit ξ) (frontAct ψ),
    cleanPrefix_lift midFit upBody body (relabel exit ξ) ξ' (bodyAct ξ),prefixCircuit_logical]
  exact congrArg (cleanPrefix fits) (backAct ψ)

end

end DepthReduction.Uniform.TerminalMergeReceiver
