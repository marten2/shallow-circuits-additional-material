module

public import DepthReduction.Uniform.TerminalMergeExtractionSelected

/-! # The raw extraction rows in the physical first-merge contract -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition ExtractionClifford TerminalChain
  TerminalInput TerminalMergeRecords TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule
  TerminalNameFlatten TerminalMergeBanks TerminalNamedCut HadamardFusion

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

local instance (s : RoundState) : DecidableEq (mergeEmitter.fresh s).Wire :=
  (mergeEmitter.fresh s).decidable
local instance (s : RoundState) : DecidableEq (s.old.sum (mergeEmitter.fresh s)).Wire :=
  (s.old.sum (mergeEmitter.fresh s)).decidable

private theorem zeroWord {A R : Type} [DecidableEq A] (axes : List (Axis A R)) (r : R → Bool) :
    word axes r (0 : Ket A) = 0 := by
  simpa only [zero_smul] using word_scale axes r 0 (0 : Ket A)

/-- On the measured merge input, choosing the emitted heads gives the same
joint output vector, including the same transcript amplitudes. -/
theorem selectedReceiverGadget_leave_exact (s : RoundState) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (ψ : Ket s.old.Wire) :
    let g := mergeGadget s
    let before := execute (mergeEmitter.namedSteps s) (run g.enter
      (tensor ψ (run g.prepare (NativeBank.basis fun _ => false))))
    run (selectedReceiverGadget s h).leave before = run g.leave before := by
  let g := mergeGadget s
  let sel := selectedReceiverGadget s h
  let f := resourceRelabel h
  let prepare := run g.prepare (NativeBank.basis fun _ => false)
  let beforeMap := (executeLinear (mergeEmitter.namedSteps s)).comp
    ((linearRun g.enter).comp (tensorLinear (A := s.old.Wire) prepare))
  let left := (linearRun sel.leave).comp beforeMap
  let right := (linearRun g.leave).comp beforeMap
  have evaluate (p : Program (Wl s.chain s.spectators.Wire)) (φ : Ket s.old.Wire) :
      ((linearRun p).comp beforeMap) φ = run p (execute (mergeEmitter.namedSteps s)
        (run g.enter (tensor φ prepare))) := by
    rw [LinearMap.comp_apply,linearRun_apply]
    change run p (executeLinear (mergeEmitter.namedSteps s) (linearRun g.enter (tensor φ prepare))) = _
    rw [executeLinear_apply,linearRun_apply]
  change run sel.leave _ = run g.leave _
  rw [← evaluate sel.leave ψ,← evaluate g.leave ψ]
  change left ψ = right ψ
  have column (x : s.old.Wire → Bool) : left (NativeBank.basis x) = right (NativeBank.basis x) := by
    refine (evaluate sel.leave (NativeBank.basis x)).trans
      (Eq.trans ?_ (evaluate g.leave (NativeBank.basis x)).symm)
    change run (g.pre ++ interactions sel.axes.reverse) _ = run (g.pre ++ interactions g.axes.reverse) _
    rw [run_append,run_append]
    change run (interactions sel.axes.reverse) (g.measured x) = run (interactions g.axes.reverse) (g.measured x)
    funext z
    let r := z ∘ Sum.inr
    let y := z ∘ Sum.inl
    have split : Sum.elim y r = z := by funext w; cases w <;> rfl
    have slices : word sel.axes.reverse r (slice (g.measured x) r) =
        word g.axes.reverse r (slice (g.measured x) r) := by
      by_cases fixed : r ∘ f = r
      · have back : r ∘ f.symm = r := by
          funext a
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (congrFun fixed (f.symm a)).symm
        change word ((g.axes.map (selectPort f.symm)).reverse) r _ = _
        rw [← List.map_reverse,selectedWord,back]
      · have empty : slice (g.measured x) r = 0 := by
          funext v
          by_contra hn
          exact fixed (measured_receiver_invariant s hd hro h x (Sum.elim v r) hn)
        rw [empty,zeroWord,zeroWord]
    rw [← forward,← forward] at slices
    simpa only [slice,split] using congrFun slices y
  have span : ψ = ∑ x, ψ x • NativeBank.basis x := by
    funext v; simp [Finset.sum_apply, NativeBank.basis, mul_ite]
  rw [span, map_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_smul,map_smul,column]

/-- The gate bytes emitted from the raw tape decode to the physical extraction
program. Composing with the numbered exit Hadamards and swaps gives the
manuscript output and its original joint record state on every logical ket. -/
theorem rawSelectedExtraction_contract (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    let old := fun a : s.chain.Register => name a.val
    let oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let e := extractionAmbient s h rows order old oldInj
    let pre := sortedBoundary (physicalOutputHadamardCut s h rows order old oldInj) ::
      ((List.finRange _).flatMap (exteriorSiteProgram true s h rows old oldInj))
    let g := mergeGadget s
    ∃ clocks p,
      (rawExtractionClockList banks oldWidth retiredWidth (selectedExtractionHeadQuery bound banks oldWidth retiredWidth)).output
        (mergeTape cuts (encodedBanks s.chain name)) = Input.ofList (putList (putList putGate) clocks) ∧
      (CircuitCode.mk _ clocks).decode = some p ∧
      ∀ ψ, run (pre ++ p) (relabel e (execute (mergeEmitter.namedSteps s) (run g.enter
        (tensor ψ (run g.prepare (NativeBank.basis fun _ => false)))))) =
        relabel e (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records) := by
  let old := fun a : s.chain.Register => name a.val
  let oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let e : Wl s.chain s.spectators.Wire ≃ _ := extractionAmbient s h rows order old oldInj
  obtain ⟨p,decode,act⟩ := selectedExtractionClocks_action s hd h e
  refine ⟨_,p,rawSelectedExtractionClockList_output bound banks oldWidth retiredWidth s name inj cuts table hd hro
    degree h rows order bankExact oldExact retExact,decode,fun ψ => ?_⟩
  let g := mergeGadget s
  let before := execute (mergeEmitter.namedSteps s) (run g.enter
    (tensor ψ (run g.prepare (NativeBank.basis fun _ => false))))
  rw [run_append,exteriorPreOnExtractionChart_action s hd h rows order old oldInj before,act]
  apply congrArg (relabel e)
  rw [← run_append]
  change run (selectedReceiverGadget s h).leave before = _
  rw [selectedReceiverGadget_leave_exact s hd hro h ψ]
  exact (g.physical (merge_branches s hd hro)).contract ψ

end

end DepthReduction.Uniform.TerminalMergeReceiver
