module

public import DepthReduction.Uniform.TerminalMergeRuntimeExitPreRead
public import DepthReduction.Uniform.TerminalMergeRuntimeExitPreControl
public import DepthReduction.Uniform.TerminalMergeExitCompactAssembly

/-! # The four-clock pre overlay from the original ordinary bytes -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.OverlappingPrograms Manuscript Merge Manuscript.Pair
open Paper.Composition TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
open MergeViewDriver TransferExecutor
open ShorIntervalTreeClock (gates)
open ShorCountTree (nativeGateFields)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

namespace RuntimeExitPreOverlay

open RuntimeEntryOverlay (Request Control resume Legal answer gateOpcode gateFirst gateSecond)

/-- The gate/port service of the entry overlay is reused after its
transfer-only prefix. The pre-overlay clock itself is still zero-based. -/
def shift : Request → Request
  | .width => .width
  | .gateCount c r => .gateCount (c+3) r
  | .opcode c r g => .opcode (c+3) r g
  | .first c r g => .first (c+3) r g
  | .second c r g => .second (c+3) r g

def handler {A L : Type} (address : Handler RuntimeAddress.Request A)
    (localRead : Handler RuntimeExitRead.Request L) (k : ℕ) :
    Handler Request (RuntimeEntryOverlay.ReadState A Unit L) where
  start r := (RuntimeExit.gateHandler address localRead k).start (shift r)
  step := (RuntimeExit.gateHandler address localRead k).step

def sourceRows {k W : ℕ} {N : Fin k → ℕ} (src : (i : Fin k) → Program (Fin (N i)))
    (e : (i : Fin k) → Fin (N i) ↪ Fin W) (c r : ℕ) : List GateCode :=
  if h : r < k then ((encode ((src ⟨r,h⟩).map (Layer.rename (e ⟨r,h⟩)))).clocks[c]?).getD [] else []

theorem sourceRows_legal {k W : ℕ} {N : Fin k → ℕ}
    (src : (i : Fin k) → Program (Fin (N i))) (e : (i : Fin k) → Fin (N i) ↪ Fin W)
    (alphabet : ∀ i l, l ∈ src i → ∀ g ∈ l.gates, CompactEntryGate g)
    (c r : ℕ) (hr : r < k) {g : GateCode} (member : g ∈ sourceRows src e c r) : Legal g := by
  rw [sourceRows,dite_eq_left hr] at member
  let i : Fin k := ⟨r,hr⟩
  cases row : (encode ((src i).map (Layer.rename (e i)))).clocks[c]? with
  | none =>
    change g ∈ ((encode ((src i).map (Layer.rename (e i)))).clocks[c]?).getD [] at member
    rw [row] at member
    cases member
  | some xs =>
    change g ∈ ((encode ((src i).map (Layer.rename (e i)))).clocks[c]?).getD [] at member
    rw [row] at member
    exact compactEntry_renamed_clocks_legal (src i) (alphabet i) (e i) (List.mem_of_getElem? row) member

/-- The only live nested reader is either the local scalar replay or the
address resolver. A wire reply switches to the latter. -/
theorem handler_realizes {A L : Type} {k W : ℕ}
    (address : Handler RuntimeAddress.Request A) (localRead : Handler RuntimeExitRead.Request L)
    (N : Fin k → ℕ) (src : (i : Fin k) → Program (Fin (N i)))
    (e : (i : Fin k) → Fin (N i) ↪ Fin W)
    (four : ∀ i, depth (src i) = 4)
    (alphabet : ∀ i l, l ∈ src i → ∀ g ∈ l.gates, CompactEntryGate g)
    (width : CallRuns address.step (address.start (.width k)) W)
    (port : ∀ i (x : Fin (N i)), CallRuns address.step (address.start (.port k i.val x.val)) (e i x).val)
    (count : ∀ (i : Fin k) (c : ℕ) {row : List GateCode},
      (encode (src i)).clocks[c]? = some row → CallRuns localRead.step (localRead.start (.count i.val c)) row.length)
    (field : ∀ (i : Fin k) (c g j : ℕ) {row : List GateCode} {gate : GateCode} {v : ℕ},
      (encode (src i)).clocks[c]? = some row → row[g]? = some gate →
      (nativeGateFields gate)[j]? = some v → CallRuns localRead.step (localRead.start (.field i.val c g j)) v) :
    (handler address localRead k).Realizes (boundedAnswer W k (sourceRows src e)) := by
  let t := RuntimeExit.disabledTransfer
  let localCount := RuntimeExitRead.Request.count
  let localField := RuntimeExitRead.Request.field
  have scalar {req v} (h : CallRuns localRead.step (localRead.start req) v) :=
    RuntimeEntryOverlay.sourceHandler_scalar address t localRead localCount localField k h
  have wire (r : ℕ) {req x v} (h : CallRuns localRead.step (localRead.start req) x)
      (w : CallRuns address.step (address.start (.port k r x)) v) :=
    RuntimeEntryOverlay.sourceHandler_wire address t localRead localCount localField k r h w
  have layer (i : Fin k) (c : ℕ) (hc : c < 4) :
      ∃ l ∈ src i, (src i)[c]? = some l := by
    have bound : c < (src i).length := by
      change c < depth (src i)
      rwa [four i]
    exact ⟨(src i)[c],List.getElem_mem _,List.getElem?_eq_getElem bound⟩
  have rowsAt (i : Fin k) (c : ℕ) (l : Layer (Fin (N i))) (seen : (src i)[c]? = some l) :
      (encode (src i)).clocks[c]? = some (l.gates.map GateCode.encode) ∧
      sourceRows src e c i.val = l.gates.map (fun g => GateCode.encode (g.rename (e i))) := by
    exact ⟨by simp [encode,seen],by simp [sourceRows,i.isLt,encode,seen,Layer.rename,List.map_map,Function.comp_def]⟩
  intro req v reply
  have valid : inRange k req := by by_contra invalid; simp [boundedAnswer,invalid] at reply
  rw [boundedAnswer,ite_eq_left valid] at reply
  cases req with
  | width =>
    have eq : W = v := Option.some.inj reply
    exact eq ▸ RuntimeEntryOverlay.sourceHandler_address address t localRead localCount localField k width
  | gateCount c r =>
    obtain ⟨hc,hr⟩ := valid
    let i : Fin k := ⟨r,hr⟩
    obtain ⟨l,_,seen⟩ := layer i c hc
    obtain ⟨raw,placed⟩ := rowsAt i c l seen
    change some (sourceRows src e c i.val).length = some v at reply
    rw [placed,List.length_map] at reply
    have cnt := count i c raw
    have eq := Option.some.inj reply
    simp only [handler,shift,RuntimeExit.gateHandler,RuntimeEntryOverlay.sourceHandler,
      ite_eq_right (by omega : ¬c+3 < 3),Nat.add_sub_cancel]
    exact scalar (by simpa only [localCount,List.length_map,eq] using cnt)
  | opcode c r g | first c r g | second c r g =>
    obtain ⟨hc,hr⟩ := valid
    let i : Fin k := ⟨r,hr⟩
    obtain ⟨l,mem,seen⟩ := layer i c hc
    obtain ⟨raw,placed⟩ := rowsAt i c l seen
    have placed' : sourceRows src e c r = _ := placed
    simp only [answer,placed',List.getElem?_map] at reply
    cases lookup : l.gates[g]? with
    | none => rw [lookup] at reply; cases reply
    | some a =>
      rw [lookup] at reply
      have rawGate : (l.gates.map GateCode.encode)[g]? = some (GateCode.encode a) := by simp [lookup]
      have atField (f x : ℕ) (h : (nativeGateFields (GateCode.encode a))[f]? = some x) :=
        field i c g f raw rawGate h
      simp only [handler,shift,RuntimeExit.gateHandler,RuntimeEntryOverlay.sourceHandler,
        ite_eq_right (by omega : ¬c+3 < 3),Nat.add_sub_cancel]
      rcases alphabet i l mem a (List.mem_of_getElem? lookup) with ⟨q,rfl⟩ | ⟨q,tgt,neq,rfl⟩
      all_goals
        first
        | change none = some v at reply
          cases reply
        | change some 0 = some v at reply
          exact Option.some.inj reply ▸ scalar (atField 0 0 rfl)
        | change some 3 = some v at reply
          exact Option.some.inj reply ▸ scalar (atField 0 3 rfl)
        | change some (e i q).val = some v at reply
          exact Option.some.inj reply ▸ wire r (atField 1 q.val rfl) (port i q)
        | change some (e i tgt).val = some v at reply
          exact Option.some.inj reply ▸ wire r (atField 2 tgt.val rfl) (port i tgt)

end RuntimeExitPreOverlay

private theorem zipTouches {W : Type} [DecidableEq W] (p q : Program W) (h : Separate p q)
    {w : W} (hw : Relay.Touches (zip p q h) w) : Relay.Touches p w ∨ Relay.Touches q w := by
  induction p generalizing q with
  | nil => exact Or.inr hw
  | cons l p ih =>
    cases q with
    | nil => exact Or.inl hw
    | cons r q =>
      obtain ⟨a,ha,g,hg,hw⟩ := hw
      rcases List.mem_cons.mp ha with rfl | ha
      · rcases List.mem_append.mp hg with hg | hg
        · exact Or.inl ⟨l,List.mem_cons_self,g,hg,hw⟩
        · exact Or.inr ⟨r,List.mem_cons_self,g,hg,hw⟩
      · rcases ih q (separate_tail h) ⟨a,ha,g,hg,hw⟩ with ⟨a,h₁,g,h₂,h₃⟩ | ⟨a,h₁,g,h₂,h₃⟩
        · exact Or.inl ⟨a,List.mem_cons_of_mem _ h₁,g,h₂,h₃⟩
        · exact Or.inr ⟨a,List.mem_cons_of_mem _ h₁,g,h₂,h₃⟩

/-- The gate record order of the four-clock overlay is precisely the
concatenation of each round's corresponding row. -/
private theorem disjointOverlay {I W : Type} [DecidableEq W] (program : I → Program W)
    (is : List I) (nd : is.Nodup) (four : ∀ i, depth (program i) = 4)
    (disjoint : ∀ i j, i ≠ j → ∀ w, Relay.Touches (program i) w → ¬ Relay.Touches (program j) w) :
    ∃ Q : Program W, depth Q = 4 ∧
      (∀ w, Relay.Touches Q w → ∃ i ∈ is, Relay.Touches (program i) w) ∧
      (∀ c, gates Q c = is.flatMap (fun i => gates (program i) c)) ∧
      ∀ ψ, run Q ψ = run (is.flatMap program) ψ := by
  induction is with
  | nil =>
    refine ⟨[idle,idle,idle,idle],rfl,?_,?_,?_⟩
    · rintro w ⟨l,hl,g,hg,_⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false,or_self] at hl
      subst l
      cases hg
    · intro c
      rcases c with _|_|_|_|c <;> rfl
    · intro ψ
      simp [run,idle]
  | cons i is ih =>
    obtain ⟨q,d,touch,row,act⟩ := ih (List.nodup_cons.mp nd).2
    have sep : Separate (program i) q := by
      intro l hl m hm g hg f hf
      apply Finset.disjoint_left.mpr
      intro w hw hv
      obtain ⟨j,hj,shared⟩ := touch w ⟨m,hm,f,hf,hv⟩
      have ne : i ≠ j := fun eq => (List.nodup_cons.mp nd).1 (eq.symm ▸ hj)
      exact disjoint i j ne w ⟨l,hl,g,hg,hw⟩ shared
    refine ⟨zip (program i) q sep,?_,?_,?_,?_⟩
    · rw [zip_depth,four,d,max_self]
    · intro w touches
      rcases zipTouches _ _ sep touches with one | many
      · exact ⟨i,List.mem_cons_self,one⟩
      · obtain ⟨j,hj,h⟩ := touch w many
        exact ⟨j,List.mem_cons_of_mem _ hj,h⟩
    · intro c
      rw [zip_clockGates,row,List.flatMap_cons]
    · intro ψ
      rw [zip_run,act,List.flatMap_cons,run_append]

private theorem run_reverse_disjoint {I W : Type} [DecidableEq W] (program : I → Program W)
    (is : List I) (nd : is.Nodup)
    (disjoint : ∀ i j, i ≠ j → ∀ w, Relay.Touches (program i) w → ¬ Relay.Touches (program j) w)
    (ψ : Ket W) : run (is.reverse.flatMap program) ψ = run (is.flatMap program) ψ := by
  induction is generalizing ψ with
  | nil => rfl
  | cons i is ih =>
    have sep (w : W) (h : Relay.Touches (program i) w) : ¬ Relay.Touches (is.flatMap program) w := by
      rintro ⟨l,hl,g,hg,hw⟩
      obtain ⟨j,mem,hl⟩ := List.mem_flatMap.mp hl
      exact disjoint i j (fun eq => (List.nodup_cons.mp nd).1 (eq.symm ▸ mem)) w h ⟨l,hl,g,hg,hw⟩
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_cons,run_append,run_append,
      ih (List.nodup_cons.mp nd).2]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,run_nil,run_append] using
      Relay.run_comm (program i) (is.flatMap program) sep ψ

/-- This witness uses the same source occurrence and extraction layout as
`compactPre_supported`, including its native row alphabet. -/
theorem PreparationOperand.compactPre_ordinaryRows {b : ℕ} {w : Query} (a : PreparationOperand b w) :
    ∃ p : Program (Fin (CanonicalMergeOldWidth a.state)),
      (rawCompactPhysicalPreCode b w).output a.tape = Input.ofList (encode p).bits ∧ depth p = 4 ∧
        (∀ l ∈ p, ∀ g ∈ l.gates, CompactEntryGate g) := by
  let c := a.state.chain
  let old := fun v : c.Register => a.name v.val
  have inj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  obtain ⟨bs,h,trace⟩ := a.extracted.source_numbering
  dsimp only at trace
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let p := physicalCompactPre a.state a.hadamard h rows old inj order
  have bytes := rawCompactPhysicalPreCode_output b w a.state a.name a.injectiveName a.cuts a.cutTable
    a.hadamard a.noReadOnly a.degree a.widthExact h trace.1
  exact ⟨p,bytes,physicalCompactPre_depth ..,fun _ hl _ hg =>
    physicalCompactPre_alphabet a.state a.hadamard h rows old inj order hl hg⟩

/-- A fixed controller recomputes compact local bytes and dense origin
addresses from the same raw source tape. -/
def ordinaryExitPreTick (C E k : ℕ) (root : Input) :=
  let j := ordinaryMergeRoundCount.eval root 0
  tick (RuntimeExitPreOverlay.step k) RuntimeEntryOverlay.resume
    (RuntimeExitPreOverlay.handler (RuntimeAddress.handler C E j root) (RuntimeExitPreRead.handler C E j root) k)

/-- The record scan of each selected pre uses the actual operand tape. -/
private theorem ordinaryExitPreRound_of_fits {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E j : ℕ) (valid : k ≤ j+1)
    (i : Fin k)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) :
    let root := Input.ofList (encode p).bits
    let a := ordinaryPreparationSet p ord k i
    let round : Fin (j+1) := ⟨i.val,i.isLt.trans_le valid⟩
    ∃ src : Program (Fin (CanonicalMergeOldWidth a.state)),
      Padded.Writes (RuntimeExitPreRead.writerTick C E j root round)
          (RuntimeExitPreRead.initial C E root.length j) (encode src).bits ∧
        (encode src).bits.length < RuntimeExitPreRead.byteCapacity C E root.length ∧
        depth src = 4 ∧
        (∀ l ∈ src, ∀ g ∈ l.gates, CompactEntryGate g) ∧
        let dest := collectedRoundPlacement (ordinaryPreparationSet p ord k) n i
          (ordinaryCollectedRoundOrigins p ord k i)
        (∀ v, Relay.Touches (src.map (Layer.rename dest)) v →
          Relay.Touches (ordinaryPlacedExitPre p ord k i) v) ∧
        ∀ ξ, run (src.map (Layer.rename dest)) ξ = run (ordinaryPlacedExitPre p ord k i) ξ := by
  intro root a round
  obtain ⟨src,bytes,dep,alphabet⟩ := a.compactPre_ordinaryRows
  obtain ⟨q,readBack,_,support,action⟩ := ordinaryExitPre_compact p ord i
  change read ((rawCompactPhysicalPreCode 12 exteriorOldCount).output a.tape).toList = _ at readBack
  rw [bytes,Input.toList_ofList,read_encode_bits] at readBack
  have same := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj readBack)).2
  subst q
  have tape : operandTapeAt root round.val = a.tape := ordinaryCompactRoundEmitter_output p ord i.val
  have stream := paddedLocalOutput_stream RuntimeExitPreRead.emitter C E j root round fits
  have room := RuntimeExitPreRead.output_lt C E j root round fits
  change RuntimeExitPreRead.emitter.output a.tape = _ at bytes
  rw [tape,bytes,Input.toList_ofList] at stream
  rw [tape,bytes] at room
  exact ⟨src,stream,room,dep,alphabet,support,action⟩

/-- The scan uses only the original ordinary bytes and the number of
selected rounds. The emitted four clocks occupy the collected dense
register and implement the reverse-chronological pre block. -/
theorem ordinaryRuntimeExitPre_exact_of_fits {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E k : ℕ)
    (valid : k ≤ ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 + 1)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (ordinaryMergeRoundCount.eval root 0) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let W := ordinaryCollectedDenseWidth p ord k
    let runTick := ordinaryExitPreTick C E k root
    ∃ (last : RuntimeEntryOverlay.Control) (q : Program (Fin W)),
      Runs runTick (.ready .start) (encode q).bits (.ready last) ∧ runTick (.ready last) = none ∧
        read (encode q).bits = some ⟨W,q⟩ ∧ depth q = 4 ∧
        ∀ ξ, run (q.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
          run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExitPre p ord k)) ξ := by
  intro root W runTick
  let j := ordinaryMergeRoundCount.eval root 0
  let ops := ordinaryPreparationSet p ord k
  let N := fun i : Fin k => CanonicalMergeOldWidth (ops i).state
  let select := fun i : Fin k => (⟨i.val,i.isLt.trans_le valid⟩ : Fin (j+1))
  have readRound (i : Fin k) := ordinaryExitPreRound_of_fits p ord C E j valid i fits
  choose src trace size four alphabet support action using readRound
  obtain ⟨width,existsAddr⟩ := RuntimeAddress.ordinaryHandler_exact_of_fits C E j p ord fits k valid
  choose e ports chart using existsAddr
  let entry := fun i : Fin k => (src i).map (Layer.rename (e i))
  let rows := RuntimeExitPreOverlay.sourceRows src e
  let dense := ordinaryDenseCollectedChart p ord k
  have mapped (i : Fin k) : (entry i).map (Layer.rename dense) =
      (src i).map (Layer.rename (collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord k i))) := by
    change ((src i).map (Layer.rename (e i))).map (Layer.rename dense) = _
    rw [map_rename_rename,chart i]
  have used (i : Fin k) (v : Fin W) (touch : Relay.Touches (entry i) v) :
      Relay.Touches (ordinaryPlacedExitPre p ord k i) (dense v) := by
    apply support i
    rw [← mapped i]
    obtain ⟨l,hl,g,hg,hv⟩ := touch
    refine ⟨l.rename dense,List.mem_map_of_mem hl,g.rename dense,List.mem_map_of_mem hg,?_⟩
    rw [Gate.support_rename]
    exact Finset.mem_map.mpr ⟨v,hv,rfl⟩
  have disjoint (i j : Fin k) (ne : i ≠ j) (v : Fin W) (hi : Relay.Touches (entry i) v) :
      ¬ Relay.Touches (entry j) v := by
    intro hj
    exact ordinaryPlacedExitPre_disjoint p ord k i j ne _ (used i v hi) (used j v hj)
  have readCount (i : Fin k) (c : ℕ) {row : List GateCode}
      (known : (encode (src i)).clocks[c]? = some row) :
      CallRuns (RuntimeExitPreRead.handler C E j root).step
        ((RuntimeExitPreRead.handler C E j root).start (.count i.val c)) row.length := by
    obtain ⟨hc,rfl⟩ := List.getElem?_eq_some_iff.mp known
    exact RuntimeExitPreRead.handler_count_exact C E j root (select i) (encode (src i))
      ⟨c,hc⟩ (trace i) (size i)
  have readField (i : Fin k) (c g f : ℕ) {row : List GateCode} {gate : GateCode} {v : ℕ}
      (rc : (encode (src i)).clocks[c]? = some row) (rg : row[g]? = some gate)
      (rf : (nativeGateFields gate)[f]? = some v) :
      CallRuns (RuntimeExitPreRead.handler C E j root).step
        ((RuntimeExitPreRead.handler C E j root).start (.field i.val c g f)) v := by
    have allowed (row : List GateCode) (inProgram : row ∈ (encode (src i)).clocks)
        (gate : GateCode) (inRow : gate ∈ row) : RuntimeEntryOverlay.Legal gate := by
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inProgram
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp inRow
      exact (alphabet i l hl g hg).legal
    have legal := allowed row (List.mem_of_getElem? rc) gate (List.mem_of_getElem? rg)
    obtain ⟨hc,rfl⟩ := List.getElem?_eq_some_iff.mp rc
    obtain ⟨hg,rfl⟩ := List.getElem?_eq_some_iff.mp rg
    obtain ⟨hf,rfl⟩ := List.getElem?_eq_some_iff.mp rf
    have small : f < 3 := by
      rcases legal with ⟨q,h⟩ | ⟨q,r,h⟩
      · rw [h] at hf
        change f < 2 at hf
        omega
      · rw [h] at hf
        exact hf
    exact RuntimeExitPreRead.handler_field_exact C E j root (select i) (encode (src i))
      ⟨c,hc⟩ ⟨g,hg⟩ ⟨f,hf⟩ small (trace i) (size i)
  have service := RuntimeExitPreOverlay.handler_realizes (RuntimeAddress.handler C E j root)
    (RuntimeExitPreRead.handler C E j root) N src e four alphabet width ports readCount readField
  obtain ⟨last,done,writes⟩ := SourceRuns.lower service
    (RuntimeExitPreOverlay.control_exact_bounded W k rows
      (fun c _ r hr g used => RuntimeExitPreOverlay.sourceRows_legal src e alphabet c r hr used))
  have placedDepth (i : Fin k) : depth (entry i) = 4 := (Relay.depth_rename _ _).trans (four i)
  obtain ⟨q,qDepth,_,atClock,qAction⟩ := disjointOverlay entry (List.finRange k)
    (List.nodup_finRange k) placedDepth disjoint
  let written := RuntimeExitPreOverlay.code W k rows
  have writtenClocks : written.clocks = (encode q).clocks := by
    have nQ : (encode q).clocks.length = 4 := by
      simpa only [encode,List.length_map,depth] using qDepth
    have nR : written.clocks.length = 4 := by simp [written,RuntimeExitPreOverlay.code]
    apply List.ext_getElem?
    intro i
    by_cases fit : i < 4
    · have hq : i < (encode q).clocks.length := nQ.symm ▸ fit
      have hw : i < written.clocks.length := nR.symm ▸ fit
      have selected : written.clocks[i]?.getD [] = ((encode q).clocks[i]?).getD [] := by
        rw [encode_clockGates,atClock,List.map_flatMap]
        have inList : i < (List.range 4).length := by simpa only [List.length_range] using fit
        simp only [written,RuntimeExitPreOverlay.code,List.getElem?_map,List.getElem?_eq_getElem inList,
          List.getElem_range,Option.map_some,Option.getD_some,RuntimeEntryOverlay.row]
        rw [← List.map_coe_finRange_eq_range,List.flatMap_map]
        apply List.flatMap_congr
        intro r _
        change RuntimeExitPreOverlay.sourceRows src e i r.val = (gates (entry r) i).map GateCode.encode
        rw [RuntimeExitPreOverlay.sourceRows,dite_eq_left r.isLt,encode_clockGates]
      rw [List.getElem?_eq_getElem hw,List.getElem?_eq_getElem hq] at selected ⊢
      exact congrArg some selected
    · rw [List.getElem?_eq_none (nR.symm ▸ Nat.le_of_not_gt fit),
        List.getElem?_eq_none (nQ.symm ▸ Nat.le_of_not_gt fit)]
  have eq : written = encode q := congrArg (CircuitCode.mk W) writtenClocks
  refine ⟨last,q,eq ▸ writes,?_,read_encode_bits _,qDepth,?_⟩
  · simp only [runTick,ordinaryExitPreTick,TransferExecutor.tick,done]
  · intro ξ
    have fold (indices : List (Fin k)) (φ : Ket (OrdinaryEntryAmbient p ord k)) :
        run ((indices.flatMap entry).map (Layer.rename dense)) φ =
          run (indices.flatMap (ordinaryPlacedExitPre p ord k)) φ := by
      induction indices generalizing φ with
      | nil => rfl
      | cons i rest ih =>
        rw [List.flatMap_cons,List.flatMap_cons,List.map_append,run_append,run_append,ih,mapped,action]
    have order (η : Ket (Fin W)) : run ((List.finRange k).flatMap entry) η =
        run ((ordinaryExitChronology k).flatMap entry) η :=
      (run_reverse_disjoint entry (List.finRange k) (List.nodup_finRange k) disjoint η).symm
    rw [renameRun_congr dense q _ qAction,renameRun_congr dense _ _ order,fold]

/-- One pair of padding constants is valid for the shallow ordinary
source family and for every valid runtime prefix of its merge rounds. -/
theorem ordinaryRuntimeExitPre_exact (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      ∀ k, k ≤ ordinaryMergeRoundCount.eval root 0+1 →
        let W := ordinaryCollectedDenseWidth p ord k
        let runTick := ordinaryExitPreTick C E k root
        ∃ (last : RuntimeEntryOverlay.Control) (q : Program (Fin W)),
          Runs runTick (.ready .start) (encode q).bits (.ready last) ∧ runTick (.ready last) = none ∧
            read (encode q).bits = some ⟨W,q⟩ ∧ depth q = 4 ∧
            ∀ ξ, run (q.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
              run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExitPre p ord k)) ξ := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root k valid
  let j := ordinaryMergeRoundCount.eval root 0
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  exact ordinaryRuntimeExitPre_exact_of_fits p ord C E k valid
    (paddedCompilerGraphFits_of_bound j C E root bound)

end
end DepthReduction.Uniform.TerminalMergeReceiver
