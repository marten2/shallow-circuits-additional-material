module

public import DepthReduction.Uniform.TerminalMergeLocalExit
public import DepthReduction.Uniform.TerminalMergeRuntimeExitRead
public import DepthReduction.Uniform.TerminalMergeRuntimeExitControl
public import DepthReduction.Uniform.TerminalMergeOverlayReplies
public import DepthReduction.Uniform.TerminalMergeCollectedOverlap

/-! # Emit and decode the routed reverse-order exit from the ordinary source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair
open MergeViewDriver TransferExecutor Paper.Composition ShorCountTree TerminalSeedSerialize
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] Merge.decRes

namespace RuntimeExit

/-- The gate/count/port dispatcher is shared with entry. Its abstract clock
is shifted past the entry-only transfer prefix. Exit's clock count is
answered by a direct replay of the selected local exit. -/
def dispatch : Request → RuntimeEntryOverlay.Request ⊕ RuntimeExitRead.Request
  | .width => .inl .width
  | .clocks r => .inr (.clocks r)
  | .gates r c => .inl (.gateCount (c+3) r)
  | .opcode r c g => .inl (.opcode (c+3) r g)
  | .first r c g => .inl (.first (c+3) r g)
  | .second r c g => .inl (.second (c+3) r g)

def disabledTransfer : Handler RuntimeEntryOverlay.Request Unit where
  start _ := ()
  step _ := .stuck

abbrev gateHandler {A L : Type} (address : Handler RuntimeAddress.Request A)
    (localRead : Handler RuntimeExitRead.Request L) (k : ℕ) :=
  RuntimeEntryOverlay.sourceHandler address disabledTransfer localRead
    RuntimeExitRead.Request.count RuntimeExitRead.Request.field k

def handler {A L : Type} (address : Handler RuntimeAddress.Request A)
    (localRead : Handler RuntimeExitRead.Request L) (k : ℕ) :
    Handler Request (RuntimeEntryOverlay.ReadState A Unit L ⊕ L) where
  start r :=
    match dispatch r with
    | .inl q => .inl ((gateHandler address localRead k).start q)
    | .inr q => .inr (localRead.start q)
  step
    | .inl s => RuntimeAddress.liftCall Sum.inl ((gateHandler address localRead k).step s)
    | .inr s => RuntimeAddress.liftCall Sum.inr (localRead.step s)

private theorem dispatchGate {A L : Type} (address : Handler RuntimeAddress.Request A)
    (localRead : Handler RuntimeExitRead.Request L) (k : ℕ)
    {s : RuntimeEntryOverlay.ReadState A Unit L} {v : ℕ}
    (exact_ : CallRuns (gateHandler address localRead k).step s v) :
    CallRuns (handler address localRead k).step (.inl s) v := by
  induction exact_ with
  | ret h => exact .ret (by simp only [handler, h, RuntimeAddress.liftCall])
  | more h _ tail => exact .more (by simp only [handler, h, RuntimeAddress.liftCall]) tail

private theorem dispatchClock {A L : Type} (address : Handler RuntimeAddress.Request A)
    (localRead : Handler RuntimeExitRead.Request L) (k : ℕ) {s : L} {v : ℕ}
    (exact_ : CallRuns localRead.step s v) :
    CallRuns (handler address localRead k).step (.inr s) v := by
  induction exact_ with
  | ret h => exact .ret (by simp only [handler, h, RuntimeAddress.liftCall])
  | more h _ tail => exact .more (by simp only [handler, h, RuntimeAddress.liftCall]) tail

def sourceRows {k W : ℕ} {N : Fin k → ℕ} (src : (i : Fin k) → Program (Fin (N i)))
    (e : (i : Fin k) → Fin (N i) ↪ Fin W) (r : ℕ) : List (List GateCode) :=
  if h : r < k then (encode ((src ⟨r,h⟩).map (Layer.rename (e ⟨r,h⟩)))).clocks else []

private theorem typedLegal {n : ℕ} {g : Gate (Fin n)} (legal : RuntimeEntryOverlay.Legal (GateCode.encode g)) :
    CompactEntryGate g := by
  cases g with
  | H q => exact Or.inl ⟨q,rfl⟩
  | cnot a b h => exact Or.inr ⟨a,b,h,rfl⟩
  | S q | T q | fanout q _ _ =>
    rcases legal with ⟨_,bad⟩ | ⟨_,_,bad⟩ <;> cases bad

private theorem sourceRows_legal {k W : ℕ} {N : Fin k → ℕ}
    (src : (i : Fin k) → Program (Fin (N i))) (e : (i : Fin k) → Fin (N i) ↪ Fin W)
    (alphabet : ∀ i, ∀ row ∈ (encode (src i)).clocks, ∀ g ∈ row, RuntimeEntryOverlay.Legal g)
    (r : ℕ) (hr : r < k) {row : List GateCode} (inRows : row ∈ sourceRows src e r)
    {g : GateCode} (inRow : g ∈ row) : RuntimeEntryOverlay.Legal g := by
  rw [sourceRows, dite_eq_left hr] at inRows
  let i : Fin k := ⟨r, hr⟩
  apply compactEntry_renamed_clocks_legal (src i) _ (e i) inRows inRow
  intro l hl x hx
  exact typedLegal (alphabet i _ (List.mem_map_of_mem hl) _ (List.mem_map_of_mem hx))

private theorem sourceHandler_realizes {A L : Type} {k W : ℕ}
    (address : Handler RuntimeAddress.Request A) (localRead : Handler RuntimeExitRead.Request L)
    (N : Fin k → ℕ) (src : (i : Fin k) → Program (Fin (N i)))
    (e : (i : Fin k) → Fin (N i) ↪ Fin W)
    (alphabet : ∀ i, ∀ row ∈ (encode (src i)).clocks, ∀ g ∈ row, RuntimeEntryOverlay.Legal g)
    (width : CallRuns address.step (address.start (.width k)) W)
    (port : ∀ (i : Fin k) (x : Fin (N i)),
      CallRuns address.step (address.start (.port k i.val x.val)) (e i x).val)
    (clocks : ∀ (i : Fin k), CallRuns localRead.step (localRead.start (.clocks i.val)) (encode (src i)).clocks.length)
    (count : ∀ (i : Fin k) (c : ℕ) {row : List GateCode},
      (encode (src i)).clocks[c]? = some row →
      CallRuns localRead.step (localRead.start (.count i.val c)) row.length)
    (field : ∀ (i : Fin k) (c g j : ℕ) {row : List GateCode} {gate : GateCode} {v : ℕ},
      (encode (src i)).clocks[c]? = some row → row[g]? = some gate →
      (nativeGateFields gate)[j]? = some v →
      CallRuns localRead.step (localRead.start (.field i.val c g j)) v) :
    (handler address localRead k).Realizes (boundedAnswer W k (sourceRows src e)) := by
  let localCount := RuntimeExitRead.Request.count
  let localField := RuntimeExitRead.Request.field
  have scalar {req v} (h : CallRuns localRead.step (localRead.start req) v) :=
    dispatchGate address localRead k
      (RuntimeEntryOverlay.sourceHandler_scalar address disabledTransfer localRead localCount localField k h)
  have wire (r : ℕ) {req x v} (h : CallRuns localRead.step (localRead.start req) x)
      (w : CallRuns address.step (address.start (.port k r x)) v) :=
    dispatchGate address localRead k
      (RuntimeEntryOverlay.sourceHandler_wire address disabledTransfer localRead localCount localField k r h w)
  have atClock {r c : ℕ} (hr : r < k) :
      ∃ (i : Fin k) (l : Option (Layer (Fin (N i)))), i.val = r ∧ l = (src i)[c]? ∧
        (encode (src i)).clocks[c]? = l.map (fun x => x.gates.map GateCode.encode) ∧
        (sourceRows src e r)[c]? = l.map (fun x => x.gates.map (fun a => GateCode.encode (a.rename (e i)))) := by
    refine ⟨⟨r,hr⟩,_,rfl,rfl,?_,?_⟩
    · simp [encode]
    · simp [sourceRows,hr,encode,Layer.rename,List.map_map,Function.comp_def]
  intro req v reply
  have valid : req.round.all (· < k) = true := by
    by_contra invalid
    simp [boundedAnswer, invalid] at reply
  rw [boundedAnswer, ite_eq_left valid] at reply
  cases req with
  | width =>
    have eq : W = v := Option.some.inj reply
    exact eq ▸ dispatchGate address localRead k
      (RuntimeEntryOverlay.sourceHandler_address address disabledTransfer localRead localCount localField k width)
  | clocks r =>
    have hr : r < k := of_decide_eq_true valid
    simp only [answer, sourceRows, dite_eq_left hr, encode, List.length_map] at reply
    have eq := Option.some.inj reply
    exact dispatchClock address localRead k (by simpa only [encode, List.length_map, eq] using clocks ⟨r,hr⟩)
  | gates r c =>
    have hr : r < k := of_decide_eq_true valid
    obtain ⟨i,l,atRank,_,known,routed⟩ := atClock (c:=c) hr
    subst r
    simp only [answer, routed] at reply
    cases l with
    | none => cases reply
    | some l =>
      have eq : l.gates.length = v := by simpa using reply
      have cnt := count i c known
      have notTransfer : ¬ c+3 < 3 := by omega
      simp only [handler, dispatch, gateHandler, RuntimeEntryOverlay.sourceHandler,
        notTransfer, ite_false, Nat.add_sub_cancel]
      exact scalar (by simpa only [localCount,List.length_map, eq] using cnt)
  | opcode r c g | first r c g | second r c g =>
    have hr : r < k := of_decide_eq_true valid
    obtain ⟨i,l,atRank,_,known,routed⟩ := atClock (c:=c) hr
    subst r
    simp only [answer, routed] at reply
    cases l with
    | none => cases reply
    | some l =>
      simp only [Option.map_some, Option.bind, List.getElem?_map] at reply
      cases lookup : l.gates[g]? with
      | none => simp [lookup] at reply
      | some a =>
        rw [lookup] at reply
        have rawGate : (l.gates.map GateCode.encode)[g]? = some (GateCode.encode a) := by
          simp [lookup]
        have good := typedLegal (alphabet i _ (List.mem_of_getElem? known) _ (List.mem_of_getElem? rawGate))
        have runField (f x : ℕ) (atField : (nativeGateFields (GateCode.encode a))[f]? = some x) :=
          field i c g f known rawGate atField
        have notTransfer : ¬ c+3 < 3 := by omega
        simp only [handler, dispatch, gateHandler, RuntimeEntryOverlay.sourceHandler,
          notTransfer, ite_false, Nat.add_sub_cancel]
        rcases good with ⟨q,rfl⟩ | ⟨q,t,neq,rfl⟩
        all_goals
          first
          | change none = some v at reply
            cases reply
          | change some 0 = some v at reply
            exact Option.some.inj reply ▸ scalar (runField 0 0 rfl)
          | change some 3 = some v at reply
            exact Option.some.inj reply ▸ scalar (runField 0 3 rfl)
          | change some (e i q).val = some v at reply
            exact Option.some.inj reply ▸ wire i.val (runField 1 q.val rfl) (port i q)
          | change some (e i t).val = some v at reply
            exact Option.some.inj reply ▸ wire i.val (runField 2 t.val rfl) (port i t)

/-- The selected source streams are tied to the preparation's actual ordered
factor bank. This also fixes the exit's receiver when its input is arbitrary. -/
theorem PreparationOperand.exit_encoded {b : ℕ} {w : Query} (a : PreparationOperand b w) :
    let old := fun v : a.state.chain.Register => a.name v.val
    ∃ (bs : List (Poly (Merge.Sym a.state.chain))) (h : List.Forall₂ List.Perm bs (symBanks a.state.chain))
        (p : Program (Fin (CanonicalMergeOldWidth a.state))),
      (rawMergedBanks b).output a.tape = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      (rawPhysicalExteriorCode true b w).output a.tape = Input.ofList (encode p).bits ∧
      CliffordProgram p ∧ (∀ row ∈ (encode p).clocks, ∀ g ∈ row, RuntimeEntryOverlay.Legal g) ∧
      ∀ ξ : Ket (Wl a.state.chain a.state.spectators.Wire),
        run p (relabel (a.extractionBase a.extracted.fresh) ξ) =
          relabel (a.extractionBase a.extracted.fresh) (run (ι := Wl a.state.chain a.state.spectators.Wire) (selectedReceiverGadget a.state h).leave ξ) := by
  intro old
  let oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  obtain ⟨bs,h,trace⟩ := a.extracted.source_numbering
  dsimp only at trace
  obtain ⟨bs',h',p,symbolic,bytes,clifford,alphabet,act⟩ :=
    rawPhysicalExit_encoding b w a.state a.name a.injectiveName a.cuts a.cutTable
      a.hadamard a.noReadOnly a.degree a.widthExact
  have encodedInj : Function.Injective (List.map (List.map (List.map (factorSymbolicName old)))) :=
    List.map_injective_iff.mpr (List.map_injective_iff.mpr (List.map_injective_iff.mpr
      (factorSymbolicName_injective old oldInj)))
  have tapeInj : Function.Injective nestedNameTape := by
    intro x y heq
    have pieces := congrArg Input.toList heq
    simp only [nestedNameTape,Input.toList_ofList] at pieces
    let get := getList (getList getNat)
    have getTerm : ∀ a rest, getList getNat (putTerm a ++ rest) = some (a,rest) :=
      getList_putList putNat getNat getNat_putNat
    have getBank : ∀ a rest, get (putBank a ++ rest) = some (a,rest) :=
      getList_putList putTerm _ getTerm
    have eq := congrArg (fun z => getList get (z ++ [])) pieces
    rw [getList_putList putBank get getBank,getList_putList putBank get getBank,Option.some.injEq,Prod.mk.injEq] at eq
    exact eq.1
  have same := encodedInj (tapeInj (trace.1.symm.trans symbolic))
  subst bs'
  refine ⟨bs,h,p,trace.1,bytes,clifford,alphabet,fun ξ => ?_⟩
  rw [trace.2]
  exact act ξ


end RuntimeExit

/-- One runtime controller scans the original source for every request.
It retains a round, clock, and gate ordinal, and writes the global code. -/
def ordinaryExitTick (C E k : ℕ) (root : Input) :=
  let j := ordinaryMergeRoundCount.eval root 0
  tick (RuntimeExit.step k) RuntimeExit.resume
    (RuntimeExit.handler (RuntimeAddress.handler C E j root) (RuntimeExitRead.handler C E j root) k)

private theorem ordinaryExitRound_of_fits {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E j : ℕ) (valid : k ≤ j+1)
    (i : Fin k)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) :
    let root := Input.ofList (encode p).bits
    let a := ordinaryPreparationSet p ord k i
    let round : Fin (j+1) := ⟨i.val,i.isLt.trans_le valid⟩
    ∃ (bs : List (Poly (Merge.Sym a.state.chain))) (h : List.Forall₂ List.Perm bs (symBanks a.state.chain))
        (src : Program (Fin (CanonicalMergeOldWidth a.state))),
      let old := fun v : a.state.chain.Register => a.name v.val
      (rawMergedBanks 12).output a.tape = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      RuntimeExitRead.emitter.output a.tape = Input.ofList (encode src).bits ∧
      Padded.Writes (RuntimeExitRead.writerTick C E j root round) (RuntimeExitRead.initial C E root.length j)
        (encode src).bits ∧
      (encode src).bits.length < RuntimeExitRead.byteCapacity C E root.length ∧
      CliffordProgram src ∧ (∀ row ∈ (encode src).clocks, ∀ g ∈ row, RuntimeEntryOverlay.Legal g) ∧
      ∀ ξ : Ket (Wl a.state.chain a.state.spectators.Wire),
        run src (relabel (a.extractionBase a.extracted.fresh) ξ) =
          relabel (a.extractionBase a.extracted.fresh) (run (ι := Wl a.state.chain a.state.spectators.Wire) (selectedReceiverGadget a.state h).leave ξ) := by
  intro root a round
  obtain ⟨bs,h,src,symbolic,bytes,clifford,legal,action⟩ := RuntimeExit.PreparationOperand.exit_encoded a
  have operand : operandTapeAt root round.val = a.tape := ordinaryCompactRoundEmitter_output p ord i.val
  have stream := paddedLocalOutput_stream RuntimeExitRead.emitter C E j root round fits
  have room := RuntimeExitRead.output_lt C E j root round fits
  change RuntimeExitRead.emitter.output a.tape = _ at bytes
  rw [operand, bytes, Input.toList_ofList] at stream
  rw [operand, bytes] at room
  exact ⟨bs,h,src,symbolic,bytes,stream,room,clifford,legal,action⟩


local instance runtimeExitWireDecEq (s : RoundState) : DecidableEq (s.old.sum (mergeEmitter.fresh s)).Wire :=
  (s.old.sum (mergeEmitter.fresh s)).decidable

/-- A selected exit, using the same staged-to-permanent chart as entry. -/
def ordinaryCollectedSelectedExit {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k)
    {bs : List (Poly (Merge.Sym (ordinaryPreparationSet p ord k i).state.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks (ordinaryPreparationSet p ord k i).state.chain)) :
    Program (OrdinaryEntryAmbient p ord k) :=
  let ops := ordinaryPreparationSet p ord k
  ((selectedReceiverGadget (ops i).state h).leave :
    Program (Wl (ops i).state.chain (ops i).state.spectators.Wire)).map
      (Layer.rename (collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i)))

/-- The runtime stream decodes to the exact source-selected exit product.
This serial schedule retains the sum of the local depths. -/
theorem ordinaryRuntimeExit_exact_of_fits {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E k : ℕ)
    (valid : k ≤ ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 + 1)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (ordinaryMergeRoundCount.eval root 0) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let W := ordinaryCollectedDenseWidth p ord k
    let ops := ordinaryPreparationSet p ord k
    let runTick := ordinaryExitTick C E k root
    ∃ (bs : (i : Fin k) → List (Poly (Merge.Sym (ops i).state.chain)))
      (h : ∀ i, List.Forall₂ List.Perm (bs i) (symBanks (ops i).state.chain))
      (src : (i : Fin k) → Program (Fin (CanonicalMergeOldWidth (ops i).state)))
      (bytes : List Bool) (last : RuntimeExit.Control) (q : Program (Fin W)),
      (∀ i, let old := fun v : (ops i).state.chain.Register => (ops i).name v.val
        (rawMergedBanks 12).output (ops i).tape =
          nestedNameTape ((bs i).map (List.map (List.map (factorSymbolicName old)))) ∧
        RuntimeExitRead.emitter.output (ops i).tape = Input.ofList (encode (src i)).bits) ∧
      Runs runTick (.ready .start) bytes (.ready last) ∧ runTick (.ready last) = none ∧
      read bytes = some ⟨W,q⟩ ∧ depth q = ((List.finRange k).reverse.map (fun i => depth (src i))).sum ∧
      CliffordProgram q ∧
      ∀ ξ, run (q.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
        run ((List.finRange k).reverse.flatMap (fun i => ordinaryCollectedSelectedExit p ord i (h i))) ξ := by
  intro root W ops runTick
  let j := ordinaryMergeRoundCount.eval root 0
  let N := fun i : Fin k => CanonicalMergeOldWidth (ops i).state
  let select := fun i : Fin k => (⟨i.val,i.isLt.trans_le valid⟩ : Fin (j+1))
  have readRound (i : Fin k) := ordinaryExitRound_of_fits p ord C E j valid i fits
  choose bs h src symbolic sourceBytes trace size clifford legal action using readRound
  obtain ⟨width,existsAddr⟩ := RuntimeAddress.ordinaryHandler_exact_of_fits C E j p ord fits k valid
  choose e ports chart using existsAddr
  let rows := RuntimeExit.sourceRows src e
  have clocks (i : Fin k) := RuntimeExitRead.handler_clocks_exact C E j root (select i)
    (encode (src i)) (trace i) (size i)
  have readCount (i : Fin k) (c : ℕ) {row : List GateCode}
      (known : (encode (src i)).clocks[c]? = some row) :
      CallRuns (RuntimeExitRead.handler C E j root).step
        ((RuntimeExitRead.handler C E j root).start (.count i.val c)) row.length := by
    obtain ⟨hc,rfl⟩ := List.getElem?_eq_some_iff.mp known
    exact RuntimeExitRead.handler_count_exact C E j root (select i) (encode (src i))
      ⟨c,hc⟩ (trace i) (size i)
  have readField (i : Fin k) (c g f : ℕ) {row : List GateCode} {gate : GateCode} {v : ℕ}
      (rc : (encode (src i)).clocks[c]? = some row) (rg : row[g]? = some gate)
      (rf : (nativeGateFields gate)[f]? = some v) :
      CallRuns (RuntimeExitRead.handler C E j root).step
        ((RuntimeExitRead.handler C E j root).start (.field i.val c g f)) v := by
    have allowed := legal i row (List.mem_of_getElem? rc) gate (List.mem_of_getElem? rg)
    obtain ⟨hc,rfl⟩ := List.getElem?_eq_some_iff.mp rc
    obtain ⟨hg,rfl⟩ := List.getElem?_eq_some_iff.mp rg
    obtain ⟨hf,rfl⟩ := List.getElem?_eq_some_iff.mp rf
    have small : f < 3 := by
      rcases allowed with ⟨q,h⟩ | ⟨q,r,h⟩
      · rw [h] at hf
        change f < 2 at hf
        omega
      · rw [h] at hf
        exact hf
    exact RuntimeExitRead.handler_field_exact C E j root (select i) (encode (src i))
      ⟨c,hc⟩ ⟨g,hg⟩ ⟨f,hf⟩ small (trace i) (size i)
  have realized := RuntimeExit.sourceHandler_realizes (RuntimeAddress.handler C E j root)
    (RuntimeExitRead.handler C E j root) N src e legal width ports clocks readCount readField
  have legalRows : ∀ r < k, ∀ row ∈ rows r, ∀ g ∈ row, RuntimeEntryOverlay.Legal g :=
    fun r hr _ hrow _ hg => RuntimeExit.sourceRows_legal src e legal r hr hrow hg
  obtain ⟨last,done,writes⟩ := SourceRuns.lower realized (RuntimeExit.control_exact W k rows legalRows)
  let placed := fun i => (src i).map (Layer.rename (e i))
  let order := (List.finRange k).reverse
  let q := order.flatMap placed
  have codeEq : CircuitCode.mk W (RuntimeExit.blocks rows k) = encode q := by
    apply congrArg (CircuitCode.mk W)
    rw [RuntimeExit.blocks_eq_reverse_range, ← List.map_coe_finRange_eq_range, ← List.map_reverse,
      List.flatMap_map]
    change order.flatMap (fun i : Fin k => rows i.val) = (order.flatMap placed).map _
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    simp only [rows,RuntimeExit.sourceRows,dite_eq_left i.isLt,placed,encode]
  refine ⟨bs,h,src,_,last,q,fun i => ⟨symbolic i, sourceBytes i⟩,writes,?_,?_,?_,?_,?_⟩
  · simp only [runTick,ordinaryExitTick,TransferExecutor.tick,done]
  · rw [codeEq, read_encode_bits]
  · simp only [q, depth, List.length_flatMap, placed, List.length_map, order]
  · intro l hl g hg
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hl
    exact (CliffordProgram.rename (clifford i) (e i)) l mem g hg
  · let ambient := ordinaryDenseCollectedChart p ord k
    let ref := fun i => ordinaryCollectedSelectedExit p ord i (h i)
    have each (i : Fin k) (ξ : Ket (OrdinaryEntryAmbient p ord k)) :
        run ((placed i).map (Layer.rename ambient)) ξ = run (ref i) ξ := by
      let a := ops i
      let localChart : Wl a.state.chain a.state.spectators.Wire ≃ Fin (N i) :=
        a.extractionBase a.extracted.fresh
      let old := ordinaryCollectedRoundOrigins p ord k i
      let frame := collectedRoundFrame ops n i old
      let leave : Program (Wl a.state.chain a.state.spectators.Wire) := (selectedReceiverGadget a.state (h i)).leave
      have act (η : Ket (Fin (N i))) : run (src i) η = run (leave.map (Layer.rename localChart.toEmbedding)) η := by
        rw [← Kernels.relabel_relabel_symm localChart η, rename_run]
        exact action i _
      rw [show placed i = (src i).map (Layer.rename (e i)) from rfl, map_rename_rename, chart i,
        renameRun_congr _ _ _ act ξ, map_rename_rename]
      apply congrArg (fun pr => run pr ξ)
      change leave.map (Layer.rename (localChart.toEmbedding.trans (collectedRoundPlacement ops n i old))) =
        leave.map (Layer.rename frame)
      apply rename_congr
      intro v
      change frame (localChart.symm (localChart v)) = frame v
      rw [Equiv.symm_apply_apply]
    have fold (indices : List (Fin k)) (ξ : Ket (OrdinaryEntryAmbient p ord k)) :
        run ((indices.flatMap placed).map (Layer.rename ambient)) ξ = run (indices.flatMap ref) ξ := by
      induction indices generalizing ξ with
      | nil => rfl
      | cons i rest ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.map_append, run_append, run_append, ih, each]
    exact fold order

end

end DepthReduction.Uniform.TerminalMergeReceiver
