module

public import DepthReduction.Uniform.TerminalMergeRuntimeFramedTerminalAddress
public import DepthReduction.Uniform.TerminalMergeTerminalRecodeRaw

/-! # Exact source bytes for the collected framed terminal -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeFramedTerminal

open Circuit Circuit.TerminalChain CircuitCode Manuscript Paper.Composition MergeViewDriver
open ExitCompile TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def routedWriter (C E j : ℕ) (root : Input) (live old : ℕ) : ExitBytes.Writer :=
  TerminalRecode.writer (localWriter C E j root) (framedPortHandler C E j root live old) old live

/-- Only the original source and the shared canonical round index are
inputs. The common and local widths are computed before emitting bytes. -/
def writer (C E j : ℕ) (root : Input) : ExitBytes.Writer :=
  let branch := routedWriter C E j root
  ⟨_,.start,ExitStart.tick (RuntimeAddress.handler C E j root)
    (prefixWidthHandler C E j root) (.width j) ()
    (fun w m => (branch w m).step) (fun w m => (branch w m).start)⟩

theorem writer_complete (C E j : ℕ) (root : Input) (live old : ℕ)
    (hw : CallRuns (RuntimeAddress.handler C E j root).step
      ((RuntimeAddress.handler C E j root).start (.width j)) live)
    (hm : CallRuns (prefixWidthHandler C E j root).step ((prefixWidthHandler C E j root).start ()) old)
    (bytes : List Bool) (out : ExitBytes.complete (routedWriter C E j root live old) bytes) :
    ExitBytes.complete (writer C E j root) bytes := by
  obtain ⟨last,tr,done⟩ := out
  let branch := routedWriter C E j root
  refine ⟨.write live old last,ExitStart.writes_exact
    (RuntimeAddress.handler C E j root) (prefixWidthHandler C E j root) (.width j) ()
    (fun w m => (branch w m).step) (fun w m => (branch w m).start) hw hm tr,?_⟩
  change Option.map _ ((branch live old).step last) = none
  rw [done,Option.map_none]

/-- The actual framed terminal stream includes the final elimination
boundary and uses a fresh suffix. The typed placement gives exact clean
action on arbitrary common-layout inputs. -/
theorem ordinary_exact_of_fits {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E parent : ℕ)
    (cutoff : parent+1 = ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (parent+1) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let j := parent+1
    let i : Fin j := ⟨parent,by omega⟩
    let W := ordinaryCollectedDenseWidth p ord j
    let ambient := OrdinaryEntryAmbient p ord j
    let dense := ordinaryDenseCollectedChart p ord j
    ∃ (A : ℕ) (q : Program (Fin (W+A))) (bytes : List Bool),
      let toAmbient : Fin (W+A) ↪ ambient ⊕ Fin A :=
        finSumFinEquiv.symm.toEmbedding.trans (dense.sumMap (Function.Embedding.refl (Fin A)))
      ExitBytes.complete (writer C E j root) bytes ∧
      read bytes = some ⟨W+A,q⟩ ∧ depth q ≤ 211 ∧
      A < paddedLocalByteCapacity emitter C E root.length ∧
      ∀ ξ : Ket ambient,
        run (q.map (Layer.rename toAmbient)) (cleanInput ξ) =
          cleanInput (ordinaryParentNamedAction p ord j i ξ) := by
  intro root j i W ambient dense
  let ops := ordinaryPreparationSet p ord j
  let a := ops i
  let N := CanonicalMergeOldWidth a.state
  obtain ⟨M,fit,P,input,trace,parsed,dep,room,act⟩ := localWriter_exact p ord C E parent cutoff fits
  let A := M-N
  obtain ⟨width,ports⟩ := RuntimeAddress.ordinaryHandler_exact_of_fits C E j p ord fits j (Nat.le_succ _)
  obtain ⟨e,localRead,oldChart⟩ := ports i
  let extent := (writePrefixLayout N M fit).symm.toEmbedding
  let locate := extent.trans ((e.sumMap (Function.Embedding.refl (Fin A))).trans finSumFinEquiv.toEmbedding)
  let f := fun x : ℕ => if hx : x < M then (locate ⟨x,hx⟩).val else 0
  have numerical (x : Fin M) : f x.val = (locate x).val := by simp [f,x.isLt]
  let service := framedPortHandler C E j root W N
  have query (x : ℕ) (hx : x < M) : CallRuns service.step (service.start x) (f x) := by
    have read := framedPort_exact C E parent root e localRead M fit ⟨x,hx⟩
    simpa only [f,dite_eq_left hx] using read
  obtain ⟨output,relocated,readBack⟩ := TerminalRecode.writer_complete_read_raw
    (localWriter C E j root) service N W f locate numerical trace parsed query
  have old := prefixWidth_exact C E parent p ord fits
  have out := writer_complete C E j root W N width old output relocated
  let q := P.map (Layer.rename locate)
  have ws : A < paddedLocalByteCapacity emitter C E root.length := by
    have len : M ≤ input.length := readWidth_le_length input P parsed
    exact (Nat.sub_le _ _).trans_lt (len.trans_lt room)
  have d : depth q ≤ 211 := by
    change (P.map (Layer.rename locate)).length ≤ _
    simpa only [List.length_map,bankDepthBound,depth] using dep
  refine ⟨A,q,output,out,readBack,d,ws,?_⟩
  intro ξ
  let toAmbient : Fin (W+A) ↪ ambient ⊕ Fin A :=
    finSumFinEquiv.symm.toEmbedding.trans (dense.sumMap (Function.Embedding.refl (Fin A)))
  let late := collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord j i)
  have placement : locate.trans toAmbient = extent.trans (late.sumMap (Function.Embedding.refl (Fin A))) := by
    ext x
    change (dense.sumMap (Function.Embedding.refl (Fin A))) (finSumFinEquiv.symm
      (finSumFinEquiv ((e.sumMap (Function.Embedding.refl (Fin A))) (extent x)))) =
        (late.sumMap (Function.Embedding.refl (Fin A))) (extent x)
    rw [Equiv.symm_apply_apply]
    cases h : extent x with
    | inl y =>
      change Sum.inl (dense (e y)) = Sum.inl (late y)
      exact congrArg Sum.inl (congrArg (fun z : Fin N ↪ ambient => z y) oldChart)
    | inr y => rfl
  change run ((P.map (Layer.rename locate)).map (Layer.rename toAmbient)) (cleanInput ξ) = _
  rw [Manuscript.Pair.map_rename_rename,placement]
  exact act ξ

end
end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeFramedTerminal
