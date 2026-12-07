module

public import DepthReduction.Uniform.TerminalMergeCollectedPhysicalRead
public import DepthReduction.Uniform.TerminalMergeOriginCursor

/-! # Runtime scalar service for collected wire coordinates -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeAddress

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Paper.Composition TerminalInput TerminalNamedCut
  TerminalNameRank TerminalMergeRecords TerminalSerializedChain TerminalSeedSerialize TransferExecutor MergeViewDriver

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

inductive ScalarRequest where
  | width (field : PreparationWidthField) (count : ℕ)
  | copies (count : ℕ)
  | origin (parent rank : ℕ)

abbrev copyCode (C E : ℕ) := paddedObserverCode copyWidthField C E
abbrev copySize (C E N : ℕ) := paddedViewBound C E N
abbrev copyCapacity (C E N : ℕ) := paddedTableCapacity (copyCode C E) (copySize C E N)
abbrev CopyScan (C E N j : ℕ) := WidthScan (paddedTableSlots (copyCode C E)) (copyCapacity C E N) j

abbrev originEmitter := successorOriginTape 12 exteriorOldCount
abbrev OriginCursor (C E N j : ℕ) :=
  Option (Padded.Phase (OriginWalk.slots C E) (OriginWalk.capacity C E N) (2*j+2)) × UnaryCursor

def copyPadding (C E : ℕ) (root : Input) : Fin (copyCapacity C E root.length) :=
  ⟨paddingSize C E root.length, ((show paddingSize C E root.length ≤ 3*paddingSize C E root.length+1 by omega).trans
    (le_max_right ..)).trans_lt (paddedTableSize_lt _ _)⟩

def copyScanNext (C E j : ℕ) (root : Input) (count : ℕ) :
    CopyScan C E root.length j → Option (CopyScan C E root.length j) :=
  WidthScan.next (fun i => paddedObserverPlan copyWidthField C E j i.val (copySize C E root.length) (by omega))
    (paddedTableEnough (copyCode C E) (copySize C E root.length)) root (copyPadding C E root) count

def liftCall {S T : Type} (embed : S → T) : Call S → Call T
  | .continue s => .continue (embed s)
  | .return v => .return v
  | .stuck => .stuck

private theorem liftCallRuns {S T : Type} {step : S → Call S} {step' : T → Call T}
    (embed : S → T) (agree : ∀ s, step' (embed s) = liftCall embed (step s))
    {state : S} {value : ℕ} (runs : CallRuns step state value) :
    CallRuns step' (embed state) value := by
  induction runs with
  | ret h => exact .ret (by rw [agree,h]; rfl)
  | more h _ tail => exact .more (by rw [agree,h]; rfl) tail

/-- Exactly one subroutine remains live during a scalar request. -/
inductive ScalarState (C E N j : ℕ) where
  | invalid
  | width (state : WidthHandlerState C E j (paddedViewBound C E N))
  | copies (count : Fin (j+2)) (state : CopyScan C E N j)
  | origin (parent : Fin (j+1)) (cursor : OriginCursor C E N j)

def scalarHandler (C E j : ℕ) (root : Input) : Handler ScalarRequest (ScalarState C E root.length j) where
  start
    | .width field count => .width ((widthHandler C E j root).start (field,count))
    | .copies count =>
      if fit : count ≤ j+1 then
        .copies ⟨count,by omega⟩
          (WidthScan.start (paddedTableEnough (copyCode C E) (copySize C E root.length)) count)
      else .invalid
    | .origin parent rank =>
      if fit : parent < j+1 then
        .origin ⟨parent,fit⟩ (some (Padded.initial (compilerGraphTarget j)),.scanning (rank+1) 0)
      else .invalid
  step
    | .invalid => .stuck
    | .width state => liftCall ScalarState.width ((widthHandler C E j root).step state)
    | .copies _ (.done total) => .return total.val
    | .copies count (.active i acc state) =>
      match copyScanNext C E j root count.val (.active i acc state) with
      | none => .stuck
      | some next => .continue (.copies count next)
    | .origin parent state =>
      liftCall (ScalarState.origin parent) (findFieldStep (paddedLocalOutputTick originEmitter C E j root parent) state)

theorem scalarWidth_runs (C E j : ℕ) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root)
    (field : PreparationWidthField) (count : ℕ) (valid : count ≤ j+1) :
    CallRuns (scalarHandler C E j root).step ((scalarHandler C E j root).start (.width field count))
      (∑ i ∈ Finset.range count, field.query.eval (operandTapeAt root i) 0) := by
  have real := widthHandler_realizes C E j root fits
  have value : widthAnswer j root (field,count) = some (∑ i ∈ Finset.range count,
      field.query.eval (operandTapeAt root i) 0) := by simp [widthAnswer,valid]
  exact liftCallRuns ScalarState.width (fun _ => rfl) (real _ _ value)

private theorem copyCallRuns (C E j : ℕ) (root : Input) (count : Fin (j+2))
    {start stop : CopyScan C E root.length j}
    (trace : WidthScan.Runs (copyScanNext C E j root count.val) start stop)
    {v : Fin ((j+2)*copyCapacity C E root.length)} (result : stop = .done v) :
    CallRuns (scalarHandler C E j root).step (.copies count start) v.val := by
  induction trace with
  | refl a => subst a; exact .ret rfl
  | @more a b c step _ tail =>
    cases a with
    | done => contradiction
    | active =>
      exact .more (by simp only [scalarHandler,step]) (tail result)

theorem scalarCopies_runs (C E j : ℕ) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root)
    (count : ℕ) (valid : count ≤ j+1) :
    CallRuns (scalarHandler C E j root).step ((scalarHandler C E j root).start (.copies count))
      (∑ i ∈ Finset.range count, copyWidthField.eval (operandTapeAt root i) 0) := by
  let k : Fin (j+2) := ⟨count,by omega⟩
  let plans := fun i : Fin (j+1) => paddedObserverPlan copyWidthField C E j i.val (copySize C E root.length) (by omega)
  let enough := paddedTableEnough (copyCode C E) (copySize C E root.length)
  obtain ⟨v,value,run⟩ := widthScan_exact plans enough root (copyPadding C E root) count valid
    (fun i => copyWidthField.eval (operandTapeAt root i) 0)
    (fun i => paddedOperandObserver_exact copyWidthField C E j i.val (by omega) root fits)
  rw [← value]
  change CallRuns (scalarHandler C E j root).step
    (if g : count ≤ j+1 then .copies ⟨count,by omega⟩ (WidthScan.start enough count) else .invalid) v.val
  rw [dite_eq_left valid]
  exact copyCallRuns C E j root k run rfl

theorem scalarOrigin_runs (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length) (Input.ofList (encode p).bits))
    (parent : Fin (j+1)) (rank : OriginWalk.Rank p ord (parent.val+1)) :
    let root := Input.ofList (encode p).bits
    CallRuns (scalarHandler C E j root).step ((scalarHandler C E j root).start (.origin parent.val rank.val))
      (OriginWalk.record p ord parent.val rank) := by
  intro root
  have stream := paddedLocalOutput_stream originEmitter C E j root parent fits
  rw [ordinaryRoundOriginRecords_output p ord parent.val] at stream
  let idx := OriginWalk.tableIndex p ord parent.val rank
  have scan := findOriginField_exact _ idx (by simpa only [nameTape,Input.toList_ofList] using stream)
  change CallRuns (scalarHandler C E j root).step
    (if fit : parent.val < j+1 then .origin ⟨parent.val,fit⟩
      (some (Padded.initial (compilerGraphTarget j)),.scanning (rank.val+1) 0) else .invalid) _
  rw [dite_eq_left parent.isLt]
  exact liftCallRuns (ScalarState.origin parent) (fun _ => rfl) scan

inductive Request where
  | width (family : ℕ)
  | port (family round localPort : ℕ)

def Request.family : Request → ℕ
  | .width k | .port k .. => k

/-- Every suspended state stores scalar coordinates and offsets. Copy
and resource identifiers refer to the parent which allocated the site. -/
inductive Control where
  | declared (request : Request)
  | widthFresh (family permanent : ℕ)
  | widthSeed (family staged : ℕ)
  | widthCopies (family base : ℕ)
  | oldBefore (family round localPort permanent : ℕ)
  | oldAfter (family round localPort permanent before : ℕ)
  | seedFresh (family permanent rank : ℕ)
  | parent (family round rank permanent : ℕ)
  | resource (round rank permanent : ℕ)
  | copyFresh (family round rank permanent : ℕ)
  | copySeed (round rank staged : ℕ)
  | copyPrefix (round rank base : ℕ)
  | done (value : ℕ)

inductive Instruction where
  | ask (r : ScalarRequest)
  | return (value : ℕ)

def command : Control → Instruction
  | .declared r => .ask (.width .declared r.family)
  | .widthFresh k _ => .ask (.width .fresh k)
  | .widthSeed .. => .ask (.width .exteriorOld 1)
  | .widthCopies k _ => .ask (.copies k)
  | .oldBefore _ i .. => .ask (.width .exteriorOld i)
  | .oldAfter _ i .. => .ask (.width .exteriorOld (i+1))
  | .seedFresh k .. => .ask (.width .fresh k)
  | .parent _ i r _ => .ask (.origin i r)
  | .resource i .. => .ask (.width .fresh i)
  | .copyFresh k .. => .ask (.width .fresh k)
  | .copySeed .. => .ask (.width .exteriorOld 1)
  | .copyPrefix i .. => .ask (.copies i)
  | .done v => .return v

def advance (live : ℕ) : Control → ℕ → Control
  | .declared (.width k), d => .widthFresh k (live+d)
  | .declared (.port k i x), d => .oldBefore k i x (live+d)
  | .widthFresh k permanent, f => .widthSeed k (permanent+f)
  | .widthSeed k staged, s => .widthCopies k (staged+s)
  | .widthCopies _ base, copies => .done (base+copies)
  | .oldBefore k i x permanent, a => .oldAfter k i x permanent a
  | .oldAfter k i x permanent a, b =>
    let old := b-a
    if x < old then
      match i with
      | 0 => .seedFresh k permanent x
      | parent+1 => .parent k parent x permanent
    else .resource i (x-old) permanent
  | .seedFresh _ permanent rank, f => .done (permanent+f+rank)
  | .parent k i _ permanent, tagged =>
    let fields := tagged.unpair
    if fields.1 = 1 then .resource i fields.2 permanent
    else .copyFresh k i fields.2 permanent
  | .resource _ rank permanent, f => .done (permanent+f+rank)
  | .copyFresh _ i rank permanent, f => .copySeed i rank (permanent+f)
  | .copySeed i rank staged, s => .copyPrefix i rank (staged+s)
  | .copyPrefix _ rank base, offset => .done (base+offset+rank)
  | .done v, _ => .done v

inductive State (C E N j : ℕ) where
  | control (state : Control)
  | waiting (resume : Control) (reader : ScalarState C E N j)

/-- A source reader streams one scalar back to its saved continuation.
The ambient width and wire translation share the same fixed machine. -/
def handler (C E j : ℕ) (root : Input) : Handler Request (State C E root.length j) where
  start r := .control (.declared r)
  step
    | .control s =>
      match command s with
      | .return v => .return v
      | .ask r => .continue (.waiting s ((scalarHandler C E j root).start r))
    | .waiting s reader =>
      match (scalarHandler C E j root).step reader with
      | .continue next => .continue (.waiting s next)
      | .return v => .continue (.control (advance (logicalWidthQuery.eval root 0) s v))
      | .stuck => .stuck

private theorem askRuns (C E j : ℕ) (root : Input) {s : Control} {req : ScalarRequest} {value out : ℕ}
    (cmd : command s = .ask req)
    (read : CallRuns (scalarHandler C E j root).step ((scalarHandler C E j root).start req) value)
    (tail : CallRuns (handler C E j root).step (.control (advance (logicalWidthQuery.eval root 0) s value)) out) :
    CallRuns (handler C E j root).step (.control s) out := by
  refine .more (r := .waiting s ((scalarHandler C E j root).start req)) (by simp only [handler,cmd]) ?_
  have lift {reader : ScalarState C E root.length j} (run : CallRuns (scalarHandler C E j root).step reader value) :
      CallRuns (handler C E j root).step (.waiting s reader) out := by
    induction run with
    | ret h => exact .more (by simp only [handler,h]) tail
    | more h _ ih => exact .more (by simp only [handler,h]) (ih read tail)
  exact lift read

abbrev prefixValue (root : Input) (q : Query) (count : ℕ) :=
  ∑ r ∈ Finset.range count, q.eval (operandTapeAt root r) 0

abbrev widths (root : Input) (f : PreparationWidthField) (count : ℕ) := prefixValue root f.query count

abbrev permanentStart (root : Input) (k : ℕ) := logicalWidthQuery.eval root 0 + widths root .declared k
abbrev stagedWidth (root : Input) (k : ℕ) := permanentStart root k + widths root .fresh k
abbrev denseWidth (root : Input) (k : ℕ) :=
  stagedWidth root k + widths root .exteriorOld 1 + prefixValue root copyWidthField k

private theorem freshAddress_runs (C E j : ℕ) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root)
    (i rank permanent : ℕ) (valid : i ≤ j+1) :
    CallRuns (handler C E j root).step (.control (.resource i rank permanent))
      (permanent+widths root .fresh i+rank) := by
  exact askRuns C E j root rfl (scalarWidth_runs C E j root fits .fresh i valid) (.ret rfl)

private theorem copyAddress_runs (C E j : ℕ) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root)
    (k i rank permanent : ℕ) (kValid : k ≤ j+1) (iValid : i ≤ j+1) :
    CallRuns (handler C E j root).step (.control (.copyFresh k i rank permanent))
      (permanent+widths root .fresh k+widths root .exteriorOld 1+prefixValue root copyWidthField i+rank) := by
  apply askRuns C E j root rfl (scalarWidth_runs C E j root fits .fresh k kValid)
  apply askRuns C E j root rfl (scalarWidth_runs C E j root fits .exteriorOld 1 (by omega))
  exact askRuns C E j root rfl (scalarCopies_runs C E j root fits i iValid) (.ret rfl)

theorem width_runs (C E j : ℕ) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) (k : ℕ) (valid : k ≤ j+1) :
    CallRuns (handler C E j root).step ((handler C E j root).start (.width k)) (denseWidth root k) := by
  apply askRuns C E j root rfl (scalarWidth_runs C E j root fits .declared k valid)
  apply askRuns C E j root rfl (scalarWidth_runs C E j root fits .fresh k valid)
  apply askRuns C E j root rfl (scalarWidth_runs C E j root fits .exteriorOld 1 (by omega))
  exact askRuns C E j root rfl (scalarCopies_runs C E j root fits k valid) (.ret rfl)

abbrev localOldWidth (root : Input) (i : ℕ) := exteriorOldCount.eval (operandTapeAt root i) 0

theorem localOldWidth_difference (root : Input) (i : ℕ) :
    widths root .exteriorOld (i+1)-widths root .exteriorOld i = localOldWidth root i := by
  rw [widths,prefixValue,Finset.sum_range_succ]
  exact Nat.add_sub_cancel_left ..

theorem localOldWidth_active {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : ℕ) :
    localOldWidth (Input.ofList (encode p).bits) i = (activeNames (ordinaryRoundOriginOperand p ord i).state.chain).length := by
  let a := ordinaryRoundOriginOperand p ord i
  change exteriorOldCount.eval (operandTapeAt (Input.ofList (encode p).bits) i) 0 = _
  rw [show operandTapeAt (Input.ofList (encode p).bits) i = a.tape from ordinaryCompactRoundEmitter_output p ord i]
  exact exteriorOldCount_eval a.state.chain a.name a.injectiveName a.cuts

def parentValue (root : Input) (k i record : ℕ) : ℕ :=
  let fields := record.unpair
  if fields.1 = 1 then permanentStart root k + widths root .fresh i + fields.2
  else stagedWidth root k + widths root .exteriorOld 1 + prefixValue root copyWidthField i + fields.2

def portValue {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k i x : ℕ) : ℕ :=
  let root := Input.ofList (encode p).bits
  let old := localOldWidth root i
  if x < old then match i with
    | 0 => stagedWidth root k+x
    | parent+1 => parentValue root k parent ((ordinaryRoundOriginRecords p ord parent)[x]?.getD 0)
  else permanentStart root k + widths root .fresh i + (x-old)

theorem parentRecord_eq {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : ℕ) (r : OriginWalk.Rank p ord (i+1)) :
    ((ordinaryRoundOriginRecords p ord i)[r.val]?.getD 0) = OriginWalk.record p ord i r := by
  have fits : r.val < (ordinaryRoundOriginRecords p ord i).length :=
    (OriginWalk.tableIndex p ord i r).isLt
  rw [List.getElem?_eq_getElem fits]
  rfl

theorem port_runs (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length) (Input.ofList (encode p).bits))
    (k : ℕ) (valid : k ≤ j+1) (i : Fin k) (x : ℕ) :
    let root := Input.ofList (encode p).bits
    CallRuns (handler C E j root).step ((handler C E j root).start (.port k i.val x)) (portValue p ord k i.val x) := by
  intro root
  have iValid : i.val+1 ≤ j+1 := i.isLt.trans_le valid
  apply askRuns C E j root rfl (scalarWidth_runs C E j root fits .declared k valid)
  apply askRuns C E j root rfl (scalarWidth_runs C E j root fits .exteriorOld i.val (by omega))
  apply askRuns C E j root rfl (scalarWidth_runs C E j root fits .exteriorOld (i.val+1) iValid)
  simp only [advance,localOldWidth_difference]
  by_cases old : x < localOldWidth root i.val
  · simp only [portValue,show (Input.ofList (encode p).bits : Input) = root from rfl,ite_eq_left old]
    rcases i with ⟨i,hi⟩
    cases i with
    | zero =>
      exact askRuns C E j root rfl (scalarWidth_runs C E j root fits .fresh k valid) (.ret rfl)
    | succ i =>
      let r : OriginWalk.Rank p ord (i+1) := ⟨x,by
        have exactWidth := localOldWidth_active p ord (i+1)
        change x < localOldWidth root (i+1) at old
        exact exactWidth ▸ old⟩
      let pidx : Fin (j+1) := ⟨i,by omega⟩
      have read := scalarOrigin_runs C E j p ord fits pidx r
      apply askRuns C E j root rfl read
      change CallRuns (handler C E j root).step
        (.control (if (OriginWalk.record p ord i r).unpair.1 = 1
          then .resource i (OriginWalk.record p ord i r).unpair.2 (permanentStart root k)
          else .copyFresh k i (OriginWalk.record p ord i r).unpair.2 (permanentStart root k)))
        (parentValue root k i ((ordinaryRoundOriginRecords p ord i)[r.val]?.getD 0))
      rw [parentRecord_eq p ord i r]
      by_cases tag : (OriginWalk.record p ord i r).unpair.1 = 1
      · rw [ite_eq_left tag,parentValue,ite_eq_left tag]
        exact freshAddress_runs C E j root fits i _ _ (by omega)
      · rw [ite_eq_right tag,parentValue,ite_eq_right tag]
        exact copyAddress_runs C E j root fits k i _ _ valid (by omega)
  · simp only [portValue,show (Input.ofList (encode p).bits : Input) = root from rfl,ite_eq_right old]
    exact freshAddress_runs C E j root fits i.val _ _ (by omega)

theorem ordinaryWidthPrefix_eq {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (f : PreparationWidthField) (count : ℕ) :
    widths (Input.ofList (encode p).bits) f count =
      ∑ i, f.width (ordinaryPreparationSet p ord count i) :=
  (numberedOriginWidths_eval f.query count _ 0).symm.trans (ordinaryNumberedOriginWidths_eval p ord f count 0)

theorem ordinaryLiveWidth_eq {n : ℕ} (p : Program (Fin n)) :
    logicalWidthQuery.eval (Input.ofList (encode p).bits) 0 = n := readFirstUnary _ _

theorem ordinaryStagedWidth_eq {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    stagedWidth (Input.ofList (encode p).bits) k =
      routedPreparationWidth (ordinaryPreparationSet p ord k) n := by
  rw [stagedWidth,permanentStart,ordinaryLiveWidth_eq,ordinaryWidthPrefix_eq p ord .declared,
    ordinaryWidthPrefix_eq p ord .fresh]
  rfl

theorem ordinarySeedWidth_eq {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    widths (Input.ofList (encode p).bits) .exteriorOld 1 = ordinaryActiveSeedWidth p := by
  rw [widths,prefixValue,Finset.sum_range_one]
  change localOldWidth (Input.ofList (encode p).bits) 0 = _
  rw [localOldWidth_active p ord]
  change (activeNames (compactMergeRun (ordinaryCompactSeed p ord) 0).state.chain).length = _
  rw [compactMergeRun_zero]
  rfl

theorem ordinaryDenseWidth_eq {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    denseWidth (Input.ofList (encode p).bits) k = ordinaryCollectedDenseWidth p ord k := by
  rw [denseWidth,ordinaryStagedWidth_eq p ord,ordinarySeedWidth_eq p ord,prefixValue,← Fin.sum_univ_eq_sum_range]
  exact Nat.add_assoc ..

private theorem ordinaryPermanentValue_eq {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) (cursor : ℕ) :
    let root := Input.ofList (encode p).bits
    permanentStart root k + widths root .fresh i.val = (ordinaryPermanentOffset k i.val).eval root cursor := by
  intro root
  rw [ordinaryPermanentOffset_eval p ord i,permanentStart,ordinaryLiveWidth_eq,
    ordinaryWidthPrefix_eq p ord .declared,ordinaryWidthPrefix_eq p ord .fresh]
  rfl

private theorem ordinaryCopyValue_eq {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k i cursor : ℕ) :
    let root := Input.ofList (encode p).bits
    stagedWidth root k + widths root .exteriorOld 1 + prefixValue root copyWidthField i =
      (ordinaryCopyOffset k i).eval root cursor := by
  intro root
  rw [ordinaryCopyOffset_eval p ord,ordinaryStagedWidth_eq p ord,ordinarySeedWidth_eq p ord,
    prefixValue,← Fin.sum_univ_eq_sum_range]

/-- The proof compares the scalar result to the already checked
fixed-index chart. The runtime program itself only calls the padded
width and parent readers. -/
theorem portValue_eq_route {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k)
    {emitter : Transducer} {src : Program (Fin (CanonicalMergeOldWidth (ordinaryPreparationSet p ord k i).state))}
    (parsed : read (emitter.output (Input.ofList (encode p).bits)).toList =
      some ⟨CanonicalMergeOldWidth (ordinaryPreparationSet p ord k i).state,src⟩)
    (x : Fin (CanonicalMergeOldWidth (ordinaryPreparationSet p ord k i).state)) :
    portValue p ord k i.val x.val =
      (ordinaryDenseRoutePort emitter k i.val (smallQuery x.val)).eval (Input.ofList (encode p).bits) 0 := by
  let root := Input.ofList (encode p).bits
  have localWidth := declaredCircuitWidth_eval emitter root src parsed 0
  rw [ordinaryDenseRoutePort_eval,smallQuery_eval,localWidth,ordinaryNumberedRoundQuery_eval,ite_eq_left x.isLt]
  by_cases old : x.val < localOldWidth root i.val
  · rw [portValue.eq_def,ite_eq_left old,ite_eq_left old]
    rcases i with ⟨i,hi⟩
    cases i with
    | zero =>
      rw [ordinaryDenseOldPort_seed_eval p ord,smallQuery_eval,ordinaryStagedWidth_eq p ord]
    | succ i =>
      let r : OriginWalk.Rank p ord (i+1) := ⟨x.val,by
        have exactWidth := localOldWidth_active p ord (i+1)
        change x.val < localOldWidth root (i+1) at old
        exact exactWidth ▸ old⟩
      let z := OriginWalk.tableIndex p ord i r
      have atRank : (smallQuery x.val).eval root 0 = z.val := smallQuery_eval ..
      have field : (ordinaryRoundOriginRecords p ord i)[z.val] = OriginWalk.record p ord i r := rfl
      rw [ordinaryDenseOldPort_succ_eval p ord k i (smallQuery x.val) 0 z atRank,field]
      change parentValue root k i ((ordinaryRoundOriginRecords p ord i)[r.val]?.getD 0) = _
      rw [parentRecord_eq p ord i r,parentValue]
      by_cases tag : (OriginWalk.record p ord i r).unpair.1 = 1
      · rw [ite_eq_left tag,ite_eq_left tag,ordinaryPermanentValue_eq p ord (⟨i,by omega⟩ : Fin k)]
      · rw [ite_eq_right tag,ite_eq_right tag,ordinaryCopyValue_eq p ord]
  · rw [portValue.eq_def,ite_eq_right old,ite_eq_right old,ordinaryPermanentValue_eq p ord i]

theorem ordinaryHandler_exact_of_fits (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length) (Input.ofList (encode p).bits))
    (k : ℕ) (valid : k ≤ j+1) :
    let root := Input.ofList (encode p).bits
    let ops := ordinaryPreparationSet p ord k
    CallRuns (handler C E j root).step ((handler C E j root).start (.width k))
        (ordinaryCollectedDenseWidth p ord k) ∧
    ∀ i : Fin k, ∃ e : Fin (CanonicalMergeOldWidth (ops i).state) ↪ Fin (ordinaryCollectedDenseWidth p ord k),
      (∀ x, CallRuns (handler C E j root).step ((handler C E j root).start (.port k i.val x.val)) (e x).val) ∧
      e.trans (ordinaryDenseCollectedChart p ord k) =
        collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord k i) := by
  intro root ops
  constructor
  · rw [← ordinaryDenseWidth_eq p ord]
    exact width_runs C E j root fits k valid
  · intro i
    obtain ⟨src,parsed,_,_⟩ := ordinaryLocalEntryEmitter_read p ord i
    obtain ⟨e,chart,queries⟩ := ordinaryDenseEntryEmbedding p ord i (ordinaryLocalEntryEmitter i.val) parsed
    refine ⟨e,?_,Function.Embedding.ext chart⟩
    intro x
    have reads := port_runs C E j p ord fits k valid i x.val
    rw [portValue_eq_route p ord i parsed x,queries,smallQuery_eval,dite_eq_left x.isLt] at reads
    exact reads

/-- A fixed address routine for every legal physical port of every
available round of a shallow source. The output addresses are exactly
those of the checked collected ambient placement. -/
theorem ordinaryHandler_exact (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ k, k ≤ j+1 →
        let ops := ordinaryPreparationSet p ord k
        CallRuns (handler C E j root).step ((handler C E j root).start (.width k))
            (ordinaryCollectedDenseWidth p ord k) ∧
        ∀ i : Fin k, ∃ e : Fin (CanonicalMergeOldWidth (ops i).state) ↪ Fin (ordinaryCollectedDenseWidth p ord k),
          (∀ x, CallRuns (handler C E j root).step ((handler C E j root).start (.port k i.val x.val)) (e x).val) ∧
          e.trans (ordinaryDenseCollectedChart p ord k) =
            collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord k i) := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j k valid ops
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have fits := paddedCompilerGraphFits_of_bound j C E root bound
  exact ordinaryHandler_exact_of_fits C E j p ord fits k valid

end

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeAddress
