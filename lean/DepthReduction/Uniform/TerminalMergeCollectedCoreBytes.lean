module

public import DepthReduction.Uniform.TerminalMergeCollectedStreamJoin
public import DepthReduction.Uniform.TerminalMergeRuntimeOverlayExact
public import DepthReduction.Uniform.TerminalMergeExitSourceAction
public import DepthReduction.Uniform.TerminalMergePrefixJoin

/-! # Collected entry, terminal and exit on one numerical prefix

The terminal and compact exit can reuse a zeroed suffix. This module
emits the three-stage circuit from their live source controllers.
The outer pass preparation and read-only elimination belong to the
separate transcript identity of the complete compiler.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode ExitCompile TransferExecutor CollectedStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- Clean prefix states depend only on the numbering of the data wires. -/
theorem relabel_prefix_clean {w v : ℕ} {S : Type} [Fintype S] (e : Fin w ⊕ S ≃ Fin v)
    (room : w ≤ v) (onData : ∀ i, (e (.inl i)).val = i.val) (ψ : Ket (Fin w)) :
    relabel e (cleanInput ψ) = cleanPrefix room ψ := by
  funext y
  let f := writePrefixLayout w v room
  have work : (∀ s : S, y (e (.inr s)) = false) ↔ ∀ r : Fin (v-w), y (f (.inr r)) = false := by
    rw [writePrefixClean_iff]
    constructor
    · intro zero k hk
      obtain ⟨i,rfl⟩ := e.surjective k
      rcases i with i|i
      · exact (i.isLt.not_ge (onData i ▸ hk)).elim
      · exact zero i
    · intro zero s
      apply zero
      by_contra outside
      let i : Fin w := ⟨(e (.inr s)).val,by omega⟩
      have eq : e (.inl i) = e (.inr s) := Fin.ext (onData i)
      exact Sum.inl_ne_inr (e.injective eq)
  have wf : (∀ s : S, (y ∘ e) (.inr s) = false) ↔
      (∀ r : Fin (v-w), (y ∘ f) (.inr r) = false) := work
  have dataWord : ((y ∘ e) ∘ Sum.inl) = ((y ∘ f) ∘ Sum.inl) := by
    funext i
    exact congrArg y (Fin.ext (onData i))
  have hf : cleanPrefix room ψ = relabel f (cleanInput ψ) := rfl
  rw [hf]
  simp only [relabel,cleanInput]
  by_cases zero : ∀ s : S, (y ∘ e) (.inr s) = false
  · rw [ite_eq_left zero,ite_eq_left (wf.mp zero),dataWord]
  · rw [ite_eq_right zero,ite_eq_right (mt wf.mpr zero)]

def overlayWriter (C E k : ℕ) (root : Input) : ExitBytes.Writer :=
  ⟨_,.ready .start,ordinaryOverlayTick C E k root⟩

def collectedCoreWriter (C E k : ℕ) (root : Input) (mid : ExitBytes.Writer) : ExitBytes.Writer :=
  let j := ordinaryMergeRoundCount.eval root 0
  serialWriter (serialWriter (overlayWriter C E k root) mid) (ExitBytes.ordinaryWriter C E j k root)

/-- A terminal emitter on the collected layout can be joined directly to
the six- and 22-clock source streams. The output is a single native code.
The clean suffix of each block is reused, and all header widths come
from the actual streams. -/
theorem ordinaryCollectedCoreBytes_of_fits (C E k : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (valid : k ≤ ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 + 1)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (ordinaryMergeRoundCount.eval root 0) (paddingSize C E root.length) root)
    {v : ℕ} (room : ordinaryCollectedDenseWidth p ord k ≤ v)
    (emitMid : ExitBytes.Writer) (midBytes : List Bool) (mid : Program (Fin v))
    (nativeMid : ExitBytes.complete emitMid midBytes) (decodeMid : read midBytes = some ⟨v,mid⟩)
    (M : Ket (Fin (ordinaryCollectedDenseWidth p ord k)) → Ket (Fin (ordinaryCollectedDenseWidth p ord k)))
    (midClean : ∀ ψ, run mid (cleanPrefix room ψ) = cleanPrefix room (M ψ)) :
    let root := Input.ofList (encode p).bits
    let w := ordinaryCollectedDenseWidth p ord k
    let chart := ordinaryDenseCollectedChart p ord k
    let ops := ordinaryPreparationSet p ord k
    ∃ (r : ℕ) (s : w ≤ r) (bytes : List Bool) (q : Program (Fin r))
      (entry pre : Program (Fin w)) (axes : List (ExitTransfer.Axis (Fin w))),
      ExitBytes.complete (collectedCoreWriter C E k root emitMid) bytes ∧
      read bytes = some ⟨r,q⟩ ∧ depth q = 6+depth mid+22 ∧
      r ≤ max v (2*w+(1+w)*w^2) ∧
      (∀ ψ, run q (cleanPrefix s ψ) = cleanPrefix s (run (pre++ExitTransfer.program axes) (M (run entry ψ)))) ∧
      (∀ ξ, run (entry.map (Layer.rename chart)) ξ =
        run (collectedEntryProduct ops n (ordinaryCollectedRoundOrigins p ord k) (batchResourceTransfer ops n)) ξ) ∧
      (∀ ξ, run ((pre++ExitTransfer.program axes).map (Layer.rename chart)) ξ =
        run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExit p ord k)) ξ) := by
  intro root w chart ops
  obtain ⟨entryBytes,last,entry,trace,halt,parsed,ed,ea⟩ := ordinaryRuntimeOverlay_exact_of_fits p ord C E k valid fits
  obtain ⟨axes,pre,coded,exitDecoded,xd,exitWidth,sign,preAct,axisAct⟩ :=
    ordinaryExitSourceBytes_of_fits C E k p ord valid fits
  let a := overlayWriter C E k root
  let b := ExitBytes.ordinaryWriter C E (ordinaryMergeRoundCount.eval root 0) k root
  let es := edgeList axes
  let base := LinearExitCircuit.width w
  let u := base+es.length
  have baseRoom : w ≤ base := by simp [base,LinearExitCircuit.width]; omega
  let exitRoom : w ≤ u := baseRoom.trans (Nat.le_add_right ..)
  let f := LinearExitCircuit.coefficients (linear axes).symm
  let g := LinearExitCircuit.coefficients (linear axes)
  let phase := RuntimeGraphPhase.placedProgram (first es) (second es) baseRoom
  let exit := pre.map (Layer.rename (Fin.castLEEmb exitRoom)) ++
    (LinearExitCircuit.program f g).map (Layer.rename (Fin.castLEEmb (Nat.le_add_right base es.length))) ++ phase
  let xb := (NativeJoin.code u (encode pre) (LinearExitEmit.code f g) (encode phase)).bits
  have exitTrace : ExitBytes.complete b xb := coded
  have exitRead : read xb = some ⟨u,exit⟩ := exitDecoded
  have exitClean (ψ : Ket (Fin w)) : run exit (cleanPrefix exitRoom ψ) =
      cleanPrefix exitRoom (run (pre++ExitTransfer.program axes) ψ) := by
    have act := sourceProgram_clean pre axes es sign baseRoom ψ
    change run exit (relabel (sourceFrame w es.length) (cleanInput ψ)) =
      relabel (sourceFrame w es.length) (cleanInput (run (pre++ExitTransfer.program axes) ψ)) at act
    rw [relabel_prefix_clean (sourceFrame w es.length) exitRoom (sourceFrame_data (m := es.length)),
      relabel_prefix_clean (sourceFrame w es.length) exitRoom (sourceFrame_data (m := es.length))] at act
    exact act
  have entryTrace : ExitBytes.complete a entryBytes := ⟨.ready last,ByteJoin.Writes.ofRuns trace,halt⟩
  let s := max w v
  let entryFit : w ≤ s := le_max_left ..
  let midFit : v ≤ s := le_max_right ..
  let combined := entry.map (Layer.rename (Fin.castLEEmb entryFit)) ++
    mid.map (Layer.rename (Fin.castLEEmb midFit))
  obtain ⟨cs,ct,cd⟩ := serial_read a emitMid entry mid entryBytes midBytes entryTrace nativeMid parsed decodeMid
  let r := max s u
  let leftFit : s ≤ r := le_max_left ..
  let rightFit : u ≤ r := le_max_right ..
  let joint := combined.map (Layer.rename (Fin.castLEEmb leftFit)) ++
    exit.map (Layer.rename (Fin.castLEEmb rightFit))
  obtain ⟨allBytes,allTrace,allDecoded⟩ := serial_read (serialWriter a emitMid) b combined exit cs xb ct exitTrace cd exitRead
  refine ⟨r,entryFit.trans leftFit,allBytes,joint,entry,pre,axes,allTrace,allDecoded,?_,?_,?_,ea,?_⟩
  · have d₁ : entry.length = 6 := ed
    have d₂ : exit.length = 22 := xd
    simp only [joint,combined,depth,List.length_append,List.length_map,d₁,d₂]
  · have lim : s = v := max_eq_right room
    exact max_le (by rw [lim]; exact le_max_left ..) (exitWidth.trans (le_max_right ..))
  · intro ψ
    have first : run combined (cleanPrefix entryFit ψ) =
        cleanPrefix entryFit (M (run entry ψ)) := by
      simp only [combined,run_append,prefixCircuit_logical]
      exact cleanPrefix_lift room midFit mid _ _ (midClean (run entry ψ))
    simp only [joint,run_append,cleanPrefix_lift entryFit leftFit combined _ _ first]
    simpa only [run_append] using cleanPrefix_lift exitRoom rightFit exit _ _ (exitClean (M (run entry ψ)))
  · intro ξ
    rw [List.map_append,run_append,preAct,axisAct,← run_append]
    have correction (order : List (Fin k)) :
        ExitTransfer.program (order.flatMap (ordinaryPlacedExitAxes p ord k)) =
          order.flatMap (ordinaryPlacedExitCorrection p ord k) := by
      induction order with
      | nil => rfl
      | cons i order ih =>
        rw [List.flatMap_cons,List.flatMap_cons,← ih,← ordinaryPlacedExitAxes_program]
        simp only [ExitTransfer.program,Circuit.serial,List.flatMap_append,List.map_append]
    rw [ordinaryCollectedExitAxes,correction,← ordinaryPlacedExits_hoist]

end

end DepthReduction.Uniform.TerminalMergeReceiver
