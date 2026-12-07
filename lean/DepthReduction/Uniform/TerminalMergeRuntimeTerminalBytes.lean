module

public import DepthReduction.Uniform.TerminalMergeRuntimeTerminalRead
public import DepthReduction.Uniform.TerminalMergeRuntimeTerminalAddress
public import DepthReduction.Uniform.TerminalMergeTerminalRecode

/-! # The routed terminal native stream from the original ordinary bytes -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeTerminalBytes

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Paper.Composition
  TerminalCompose TerminalInput TerminalRetainedChain TerminalMergeRecords TerminalMergeSchedule
  TerminalNamedCut TransferExecutor MergeViewDriver
open ExitCompile

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The selected predecessor's native program before physical relocation. -/
def localWriter (C E j : ℕ) (root : Input) : ExitBytes.Writer :=
  ⟨_,RuntimeTerminalRead.initial C E root.length j,
    RuntimeTerminalRead.byteTick (RuntimeTerminalRead.writerTick C E j root)⟩

def routedWriter (C E j : ℕ) (root : Input) (live old : ℕ) : ExitBytes.Writer :=
  TerminalRecode.writer (localWriter C E j root) (RuntimeTerminalAddress.handler C E j root) old live

/-- The compiler reads both dimensions before starting the relocated
stream. No circuit description or additional tape enters the writer. -/
def writer (C E j : ℕ) (root : Input) : ExitBytes.Writer :=
  let branch := routedWriter C E j root
  ⟨_,.start,ExitStart.tick (RuntimeAddress.handler C E j root)
    (RuntimeTerminalAddress.activeWidthHandler C E j root) (.width j) ()
    (fun w m => (branch w m).step) (fun w m => (branch w m).start)⟩

theorem writer_complete (C E j : ℕ) (root : Input) (live old : ℕ)
    (hw : CallRuns (RuntimeAddress.handler C E j root).step
      ((RuntimeAddress.handler C E j root).start (.width j)) live)
    (hm : CallRuns (RuntimeTerminalAddress.activeWidthHandler C E j root).step
      ((RuntimeTerminalAddress.activeWidthHandler C E j root).start ()) old)
    (bytes : List Bool) (out : ExitBytes.complete (routedWriter C E j root live old) bytes) :
    ExitBytes.complete (writer C E j root) bytes := by
  obtain ⟨last,tr,done⟩ := out
  let branch := routedWriter C E j root
  refine ⟨.write live old last,ExitStart.writes_exact
    (RuntimeAddress.handler C E j root) (RuntimeTerminalAddress.activeWidthHandler C E j root) (.width j) ()
    (fun w m => (branch w m).step) (fun w m => (branch w m).start) hw hm tr,?_⟩
  change Option.map _ ((branch live old).step last) = none
  rw [done,Option.map_none]

/-- The live iterator's last native output decodes to the actual numbered
compact terminal program transported into the common collected prefix.
The only added suffix is the bounded private terminal workspace. -/
theorem ordinary_exact_of_fits {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E parent : ℕ)
    (cutoff : parent+1 = ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (parent+1) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let j := parent+1
    let c := (ordinaryRoundOriginOperand p ord j).state.chain
    let M := (activeNames c).length
    let W := ordinaryCollectedDenseWidth p ord j
    ∃ (A : ℕ) (src : Program (Fin (M+A))) (bytes : List Bool),
      ExitBytes.complete (writer C E j root) bytes ∧
      read bytes = some ⟨W+A,src.map (Layer.rename (RuntimeTerminalAddress.placement p ord parent A))⟩ ∧
      depth src ≤ 4*bankDepthBound ∧ W+A < W + RuntimeTerminalRead.byteCapacity C E root.length ∧
      ∀ ψ : Ket c.Register,
        run src (cleanPrefix (Nat.le_add_right M A) (relabel (activeDepthLayout c) ψ)) =
          cleanPrefix (Nat.le_add_right M A) (relabel (activeDepthLayout c) (execute c.steps ψ)) := by
  intro root j c M W
  have terminal : c.banks.length ≤ 4 := by
    change (ordinaryRoundOriginOperand p ord (parent+1)).state.chain.banks.length ≤ 4
    rw [cutoff]
    exact ordinaryTerminalCutoff_bounded p ord
  obtain ⟨A,src,path,room,_,dep,act⟩ :=
    RuntimeTerminalRead.exact_at p ord C E j (Nat.succ_pos _) terminal fits
  let placement := RuntimeTerminalAddress.placement p ord parent A
  let port := fun x : ℕ => if hx : x < M+A then (placement ⟨x,hx⟩).val else 0
  have coord (x : Fin (M+A)) : port x.val = (placement x).val := by simp [port,x.isLt]
  let service := RuntimeTerminalAddress.handler C E j root
  have hs (x : ℕ) (hx : x < M+A) : CallRuns service.step (service.start x) (port x) := by
    have place := RuntimeTerminalAddress.handler_port_exact C E parent p ord fits A ⟨x,hx⟩
    simpa only [port,dite_eq_left hx] using place
  have localOut : ExitBytes.complete (localWriter C E j root) (encode src).bits :=
    RuntimeTerminalRead.byteTick_complete path
  have recode := TerminalRecode.writer_complete (localWriter C E j root) service M W port src localOut hs
  rw [Nat.add_sub_cancel_left] at recode
  have readBack := TerminalRecode.code_read port placement coord src
  have ww := RuntimeAddress.width_runs C E j root fits j (Nat.le_succ _)
  rw [RuntimeAddress.ordinaryDenseWidth_eq p ord] at ww
  have wm := RuntimeTerminalAddress.activeWidth_exact C E j p ord fits
  have resized : W+A < W+RuntimeTerminalRead.byteCapacity C E root.length := by
    have bound := RuntimeTerminalRead.width_lt_of_bytes src room
    change M+A < RuntimeTerminalRead.byteCapacity C E root.length at bound
    omega
  exact ⟨A,src,_,writer_complete C E j root W M ww wm _ recode,readBack,dep,resized,act⟩

end
end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeTerminalBytes
