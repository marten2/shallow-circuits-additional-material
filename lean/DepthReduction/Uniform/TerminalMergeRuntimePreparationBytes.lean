module

public import DepthReduction.Uniform.TerminalMergeRuntimePreparationRoute
public import DepthReduction.Uniform.TerminalMergeExitSourceBytes

/-! # Emit all preparation clocks from a single ordinary circuit tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationOverlay

open Circuit CircuitCode TransferExecutor MergeViewDriver Manuscript.Pair
  TerminalSerializedChain TerminalMergeSchedule TerminalNamedCut

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def clockBound : ℕ := 62 + catDepth 12

def ordinaryReader (C E j k : ℕ) (root : Input) :=
  reader (RuntimePreparationRead.handler C E j root) (RuntimeAddress.handler C E j root)
    (RuntimeAddress.scalarHandler C E j root) (logicalWidthQuery.eval root 0) k

def ordinaryTick (C E j k : ℕ) (root : Input) :=
  tick (step clockBound k) resume (ordinaryReader C E j k root)

def ordinaryWriter (C E j k : ℕ) (root : Input) : ExitBytes.Writer :=
  ⟨_,.ready .start,ordinaryTick C E j k root⟩

def ordinaryTickAt (C E j k d : ℕ) (root : Input) :=
  tick (step d k) resume (ordinaryReader C E j k root)

def ordinaryWriterAt (C E j k d : ℕ) (root : Input) : ExitBytes.Writer :=
  ⟨_,.ready .start,ordinaryTickAt C E j k d root⟩

/-- This predicate ties the proof-side description to the actual selected
operand's local emitted bytes. The emitter does not consume any `CircuitCode`. -/
def RawPreparations {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (src : Fin k → CircuitCode) : Prop :=
  ∀ i, (ordinaryRoundPreparation i.val).output (Input.ofList (encode p).bits) =
      Input.ofList (src i).bits ∧
    read (src i).bits = some ⟨(ordinaryPreparationSet p ord k i).decoded.width,
      (ordinaryPreparationSet p ord k i).decoded.program⟩

theorem rawPreparations_exists {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    ∃ src : Fin k → CircuitCode, RawPreparations p ord src := by
  have one (i : Fin k) :
      ∃ (c : CircuitCode), (ordinaryRoundPreparation i.val).output (Input.ofList (encode p).bits) =
        Input.ofList c.bits ∧ read c.bits = some ⟨(ordinaryPreparationSet p ord k i).decoded.width,
          (ordinaryPreparationSet p ord k i).decoded.program⟩ := by
    let a := ordinaryPreparationSet p ord k i
    have parsed : read ((ordinaryRoundPreparation i.val).output
        (Input.ofList (encode p).bits)).toList = some ⟨a.decoded.width,a.decoded.program⟩ := by
      rw [ordinaryRoundPreparation_output p ord i]
      exact a.decoded.readable
    obtain ⟨rows,exactBytes,_⟩ := decodedWidthSource _ _ _ parsed
    refine ⟨⟨a.decoded.width,rows⟩,exactBytes,?_⟩
    rwa [exactBytes,Input.toList_ofList] at parsed
  exact ⟨fun i => (one i).choose,fun i => (one i).choose_spec⟩

def ordinaryCode {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (src : Fin k → CircuitCode) : CircuitCode :=
  code (ordinaryCollectedDenseWidth p ord k) clockBound k
    (mappedRow src (fun i x => n + RuntimeAddress.widths (Input.ofList (encode p).bits) .declared i.val + x))

theorem rawPreparation_trace {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E j : ℕ)
    (control : k ≤ j+1)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) (src : Fin k → CircuitCode) (raw : RawPreparations p ord src)
    (i : Fin k) :
    let root := Input.ofList (encode p).bits
    Padded.Writes (RuntimePreparationRead.writerTick C E j root (Fin.castLE control i))
      (RuntimePreparationRead.initial C E root.length j) (src i).bits ∧
    (src i).bits.length < RuntimePreparationRead.byteCapacity C E root.length := by
  intro root
  let q := Fin.castLE control i
  have equals : RuntimePreparationRead.emitter.output (operandTapeAt root q.val) =
      Input.ofList (src i).bits := by
    change (RuntimePreparationRead.emitter.output
      (compactRoundEmitter ordinaryBodyOperand i.val |>.output (Input.ofList (encode p).bits))) = _
    rw [ordinaryCompactRoundEmitter_output p ord]
    change (rawMergePrepareOnly 12 exteriorOldCount).output (ordinaryPreparationSet p ord k i).tape = _
    rw [← ordinaryRoundPreparation_output p ord i]
    exact (raw i).1
  have t := paddedLocalOutput_stream RuntimePreparationRead.emitter C E j root q fits
  change Padded.Writes _ _ (RuntimePreparationRead.emitter.output (operandTapeAt root q.val)).toList at t
  rw [equals,Input.toList_ofList] at t
  have cap := RuntimePreparationRead.output_lt C E j root q fits
  rw [equals] at cap
  exact ⟨t,cap⟩

/-- The selected source reader, the actual staging-width scanner and
the variable-round writer are composed. The preparatory round count is
runtime data shared by the entry and exit writers. -/
theorem ordinaryReader_exact {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E j d : ℕ)
    (control : k ≤ j+1)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits))
    (src : Fin k → CircuitCode) (raw : RawPreparations p ord src) :
    let root := Input.ofList (encode p).bits
    (ordinaryReader C E j k root).Realizes (boundedAnswer
      (ordinaryCollectedDenseWidth p ord k) d k
      (mappedRow src (fun i x => n + RuntimeAddress.widths root .declared i.val + x))) := by
  let root := Input.ofList (encode p).bits
  let localRead := RuntimePreparationRead.handler C E j root
  have traces (i : Fin k) := rawPreparation_trace p ord C E j control fits src raw i
  have w := RuntimeAddress.width_runs C E j root fits k control
  change CallRuns (RuntimeAddress.handler C E j root).step
    ((RuntimeAddress.handler C E j root).start (.width k)) (RuntimeAddress.denseWidth root k) at w
  rw [RuntimeAddress.ordinaryDenseWidth_eq p ord k] at w
  have h := reader_realizes (d := d) (live := n) localRead
    (RuntimeAddress.handler C E j root) (RuntimeAddress.scalarHandler C E j root)
    src (fun i => RuntimeAddress.widths root .declared i.val) w
    (fun i => RuntimeAddress.scalarWidth_runs C E j root fits .declared i.val (i.isLt.le.trans control))
    (fun i => RuntimePreparationRead.handler_clocks_exact C E j root (Fin.castLE control i) (src i)
      (traces i).1 (traces i).2)
    (fun i c => RuntimePreparationRead.handler_count_exact C E j root (Fin.castLE control i) (src i) c
      (traces i).1 (traces i).2)
    (fun i c g => RuntimePreparationRead.handler_fieldCount_exact C E j root (Fin.castLE control i) (src i) c g
      (traces i).1 (traces i).2)
    (fun i c g f => RuntimePreparationRead.handler_field_exact C E j root (Fin.castLE control i) (src i) c g f
      (traces i).1 (traces i).2)
  change (ordinaryReader C E j k root).Realizes _
  unfold ordinaryReader
  rw [show logicalWidthQuery.eval root 0 = n from RuntimeAddress.ordinaryLiveWidth_eq p]
  exact h

/-- After a first pass measures the clock count, run the same controller
with the computed count. -/
theorem ordinaryWriterAt_complete {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E j d : ℕ)
    (control : k ≤ j+1)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits))
    (src : Fin k → CircuitCode) (raw : RawPreparations p ord src) :
    let root := Input.ofList (encode p).bits
    ExitBytes.complete (ordinaryWriterAt C E j k d root)
      (code (ordinaryCollectedDenseWidth p ord k) d k
        (mappedRow src (fun i x => n+RuntimeAddress.widths root .declared i.val+x))).bits := by
  intro root
  have hExact := ordinaryReader_exact p ord C E j d control fits src raw
  obtain ⟨last,done,run⟩ := (control_exact_bounded (ordinaryCollectedDenseWidth p ord k) d k
    (mappedRow src (fun i x => n+RuntimeAddress.widths root .declared i.val+x))).lower hExact
  exact ⟨.ready last,ExitCompile.ByteJoin.Writes.ofRuns run,by simp [ordinaryWriterAt,ordinaryTickAt,tick,done]⟩

theorem ordinaryWriter_complete {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E j : ℕ)
    (control : k ≤ j+1)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits))
    (src : Fin k → CircuitCode) (raw : RawPreparations p ord src) :
    ExitBytes.complete (ordinaryWriter C E j k (Input.ofList (encode p).bits)) (ordinaryCode p ord src).bits :=
  ordinaryWriterAt_complete p ord C E j clockBound control fits src raw

end

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationOverlay
