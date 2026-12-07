module

public import DepthReduction.Uniform.TerminalMergeExitSourceIncidence
public import DepthReduction.Uniform.TerminalMergeExitStart
public import DepthReduction.Uniform.TerminalMergeExitNativeJoin
public import DepthReduction.Uniform.TerminalMergeExitGraphSource
public import DepthReduction.Uniform.TerminalMergeExitReplayEmit
public import DepthReduction.Uniform.TerminalMergeRuntimeExitPreOverlay
public import DepthReduction.Uniform.LinearExitReplay

/-! # The constant-depth exit stream from ordinary input

The three parts use the same numbered data prefix. Width and occurrence
count are read before any output. A second scan counts the phase edges so
the common wire header can be emitted first. The linear transducer
recomputes bits of the two incidence matrices from the source axis reads.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode ExitCompile ExitTransfer TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace ExitBytes

/-- A fixed transition function with an initial state. The stream is
evidence of executing the transitions, never part of the state. -/
structure Writer where
  State : Type
  start : State
  step : State → Option (Option Bool × State)

def complete (w : Writer) (bytes : List Bool) : Prop :=
  ∃ last : w.State, ByteJoin.Writes w.step w.start bytes last ∧ w.step last = none

def linearLength (w : ℕ) := w+1+2*(w*w)

def linearDegree : ℕ :=
  max (VirtualOperand.Local.transducerDegree LinearExitEmit.emitTape)
    LinearExitEmit.emitTape.lengthQuery.outputDegree

def linearCapacity (w : ℕ) := (linearLength w+2)^(linearDegree+1)

theorem linearCapacity_room (w : ℕ) :
    (linearLength w+2)^linearDegree < linearCapacity w := by
  rw [linearCapacity,pow_succ]
  have h : 0 < (linearLength w+2)^linearDegree := Nat.pow_pos (by simp [linearLength])
  have large : 1 < linearLength w+2 := by simp [linearLength]
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left large h

theorem linearCapacity_input (w : ℕ) : linearLength w < linearCapacity w := by
  have large : linearLength w+2 ≤ linearCapacity w := by
    unfold linearCapacity
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < linearLength w+2)
      (by omega : 1 ≤ linearDegree+1)
  omega

def linearWriter {Q : Type} (service : Handler AxisRequest Q) (w count : ℕ) : Writer :=
  let enough : 2 ≤ linearCapacity w := by have := linearCapacity_input w; simp [linearLength] at this; omega
  let table := tick (LinearTable.step w) LinearTable.resume (LinearTable.handler service count w)
  let reader := ReplayEmit.handler enough LinearExitEmit.emitTape table (.ready .start)
    ⟨linearLength w,linearCapacity_input w⟩
  ⟨_, .ready .start, tick ReplayEmit.step ReplayEmit.resume reader⟩

def phaseWriter {Q : Type} (service : Handler AxisRequest Q) (w count : ℕ) : Writer :=
  let reader := graphHandler service count w
  ⟨_,.ready .start,tick (RuntimeGraphPhase.stepAt (LinearExitCircuit.width w)) RuntimeGraphPhase.resume reader⟩

def preWriter (C E k : ℕ) (root : Input) : Writer :=
  ⟨_,.ready .start,ordinaryExitPreTick C E k root⟩

def preDepth := 4
def linearDepth := 13
def phaseDepth := 5
def totalDepth := preDepth + linearDepth + phaseDepth

def headerLen (w d : ℕ) := (ByteJoin.header w d).length

def joinedWriter (pre lin phase : Writer) (w m : ℕ) : Writer :=
  let base := LinearExitCircuit.width w
  let width := base+m
  ⟨_,.width width,NativeJoin.step pre.step lin.step phase.step pre.start lin.start phase.start
    (headerLen w preDepth) (headerLen base linearDepth) (headerLen width phaseDepth) totalDepth⟩

def countedWriter {Q : Type} (pre : Writer) (readAxis : Handler AxisRequest Q) (w count : ℕ) : Writer :=
  let graph := graphHandler readAxis count w
  let branch := fun (_ : ℕ) (m : ℕ) => joinedWriter pre (linearWriter readAxis w count) (phaseWriter readAxis w count) w m
  ⟨_,.start, ExitStart.tick graph graph RuntimeGraphPhase.Request.width RuntimeGraphPhase.Request.edgeCount
    (fun x m => (branch x m).step) (fun x m => (branch x m).start)⟩

def ordinaryWriter (C E j k : ℕ) (root : Input) : Writer :=
  let service := sourceAxisHandler (GlobalExitAxis.ordinaryHandler C E j k root)
  let branch := countedWriter (preWriter C E k root) service
  ⟨_, .start,ExitStart.ordinaryTick C E j k root
    (fun w c => (branch w c).step) (fun w c => (branch w c).start)⟩

theorem completedJoin (pre lin phase : Writer) (w m : ℕ) (p l g : CircuitCode)
    (hpw : p.width = w) (hlw : l.width = LinearExitCircuit.width w)
    (hgw : g.width = LinearExitCircuit.width w+m)
    (dp : p.clocks.length = preDepth) (dl : l.clocks.length = linearDepth) (dg : g.clocks.length = phaseDepth)
    (hp : complete pre p.bits) (hl : complete lin l.bits) (hg : complete phase g.bits) :
    complete (joinedWriter pre lin phase w m) (NativeJoin.code (LinearExitCircuit.width w+m) p l g).bits := by
  obtain ⟨_,pa,ha⟩ := hp
  obtain ⟨_,pb,hb⟩ := hl
  obtain ⟨_,pc,hc⟩ := hg
  have h := NativeJoin.writes pre.step lin.step phase.step (LinearExitCircuit.width w+m) p l g pa ha pb hb pc hc
  have d : (NativeJoin.code (LinearExitCircuit.width w+m) p l g).clocks.length = totalDepth := by
    simp only [NativeJoin.code,List.length_append,dp,dl,dg,totalDepth,Nat.add_assoc]
  simpa only [joinedWriter,complete,headerLen,hpw,hlw,hgw,dp,dl,dg,d] using h

theorem completedCounted {Q : Type} (pre : Writer) (service : Handler AxisRequest Q)
    (us : List (Axis (Fin w))) (exactRead : service.Realizes (axisAnswer us))
    (bytes : List Bool)
    (written : complete (joinedWriter pre (linearWriter service w us.length)
      (phaseWriter service w us.length) w (edgeList us).length) bytes) :
    complete (countedWriter pre service w us.length) bytes := by
  let reader := graphHandler service us.length w
  have replies := graphHandler_realizes service us exactRead
  have hw := replies .width w rfl
  have he := replies .edgeCount (edgeList us).length rfl
  obtain ⟨last,h,done⟩ := written
  let branch := fun (_ : ℕ) m => joinedWriter pre (linearWriter service w us.length)
    (phaseWriter service w us.length) w m
  refine ⟨.write w (edgeList us).length last,?_,?_⟩
  · exact ExitStart.writes_exact reader reader .width .edgeCount
      (fun x m => (branch x m).step) (fun x m => (branch x m).start) hw he h
  · simp only [countedWriter,ExitStart.tick,done,Option.map_none]

theorem linearWriter_complete {w : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin w))) (exactRead : service.Realizes (axisAnswer us))
    (level : Fin w → ℕ) (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port) :
    complete (linearWriter service w us.length)
      (LinearExitEmit.code (LinearExitCircuit.coefficients (linear us).symm)
        (LinearExitCircuit.coefficients (linear us))).bits := by
  have enough : 2 ≤ linearCapacity w := by have := linearCapacity_input w; simp [linearLength] at this; omega
  have len : (putNat w ++ LinearTable.bits us true ++ LinearTable.bits us false).length = linearLength w := by
    simp [putNat,LinearTable.bits_length,linearLength]
    omega
  have fit : ((putNat w ++ LinearTable.bits us true ++ LinearTable.bits us false).length+2)^
      (max (VirtualOperand.Local.transducerDegree LinearExitEmit.emitTape)
        LinearExitEmit.emitTape.lengthQuery.outputDegree) < linearCapacity w := by
    rw [len]
    exact linearCapacity_room w
  obtain ⟨last,h,done⟩ := LinearTable.native_emits service us exactRead level unique ranked enough
    ⟨linearLength w,linearCapacity_input w⟩ len.symm fit
  exact ⟨.ready last,ByteJoin.Writes.ofRuns h,done⟩

theorem phaseWriter_complete {w : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin w))) (exactRead : service.Realizes (axisAnswer us)) :
    let es := edgeList us
    let base := LinearExitCircuit.width w
    let fits : w ≤ base := by simp [base,LinearExitCircuit.width]; omega
    let p := RuntimeGraphPhase.placedProgram (first es) (second es) fits
    complete (phaseWriter service w us.length) (encode p).bits := by
  intro es base fits phase
  obtain ⟨last,h,done,_⟩ := graph_emitsAt service us exactRead fits
  exact ⟨.ready last,ByteJoin.Writes.ofRuns h,done⟩

end ExitBytes

/-- The actual input tape emits the decoded four-clock pre-program,
thirteen-clock binary pullback and five-clock phase correction on their
common dense layout. The rank certificate and axis list only prove the
answer of each source query. -/
theorem ordinaryExitSourceBytes_of_fits (C E k : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (valid : k ≤ ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 + 1)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (ordinaryMergeRoundCount.eval root 0) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let j := ordinaryMergeRoundCount.eval root 0
    let w := ordinaryCollectedDenseWidth p ord k
    let chart := ordinaryDenseCollectedChart p ord k
    let base := LinearExitCircuit.width w
    let room : w ≤ base := by simp [base,LinearExitCircuit.width]; omega
    ∃ (us : List (Axis (Fin w))) (pre : Program (Fin w)),
      let es := edgeList us
      let v := base+es.length
      let wp : w ≤ v := room.trans (Nat.le_add_right ..)
      let wl : base ≤ v := Nat.le_add_right ..
      let f := LinearExitCircuit.coefficients (linear us).symm
      let g := LinearExitCircuit.coefficients (linear us)
      let last := RuntimeGraphPhase.placedProgram (first es) (second es) room
      let bytes := (NativeJoin.code v (encode pre) (LinearExitEmit.code f g) (encode last)).bits
      let q := pre.map (Layer.rename (Fin.castLEEmb wp)) ++
        (LinearExitCircuit.program f g).map (Layer.rename (Fin.castLEEmb wl)) ++ last
      ExitBytes.complete (ExitBytes.ordinaryWriter C E j k root) bytes ∧
      read bytes = some ⟨v,q⟩ ∧ depth q = 22 ∧ v ≤ 2*w+(1+w)*w^2 ∧
      (∀ y, PreparationGraph.bit es y = (ExitTransfer.transfer us y).2) ∧
      (∀ ξ, run (pre.map (Layer.rename chart)) ξ =
        run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExitPre p ord k)) ξ) ∧
      (∀ ξ, run ((ExitTransfer.program us).map (Layer.rename chart)) ξ =
        run (ExitTransfer.program (ordinaryCollectedExitAxes p ord k)) ξ) := by
  intro root j w chart base room
  let h := GlobalExitAxis.ordinaryHandler C E j k root
  let service := sourceAxisHandler h
  obtain ⟨us,unique,ranked,onChart,reads,count⟩ := ordinaryExitSourceIncidence_of_fits C E j p ord fits k valid
  obtain ⟨last,pre,hpre,preDone,_,dp,preAct⟩ := ordinaryRuntimeExitPre_exact_of_fits p ord C E k valid fits
  let level := fun a => ordinaryExitAllocation p ord k (chart a)
  have decrease : ∀ a ∈ us, a.x = true → level a.data < level a.port := fun a ha _ => ranked a ha
  let es := edgeList us
  let branch := ExitBytes.countedWriter (ExitBytes.preWriter C E k root) service
  let lp := LinearExitCircuit.coefficients (linear us).symm
  let lm := LinearExitCircuit.coefficients (linear us)
  let lin := LinearExitEmit.code lp lm
  let phase := RuntimeGraphPhase.placedProgram (first es) (second es) room
  let graph := encode phase
  let preCode := encode pre
  let v := base+es.length
  have clockPre : preCode.clocks.length = ExitBytes.preDepth := by simpa [preCode,encode,depth,ExitBytes.preDepth] using dp
  have clockLin : lin.clocks.length = ExitBytes.linearDepth := LinearExitEmit.code_depth lp lm
  have clockGraph : graph.clocks.length = ExitBytes.phaseDepth := by
    simp only [graph,encode,phase,RuntimeGraphPhase.placedProgram,ExitBytes.phaseDepth,List.length_map]
    exact GraphPhaseEmit.program_depth _ _
  have preBytes : ExitBytes.complete (ExitBytes.preWriter C E k root) preCode.bits :=
    ⟨.ready last,ByteJoin.Writes.ofRuns hpre,preDone⟩
  have linearBytes := ExitBytes.linearWriter_complete service us reads level unique decrease
  have graphBytes := ExitBytes.phaseWriter_complete service us reads
  have joined := ExitBytes.completedJoin _ _ _ w es.length preCode lin graph rfl
    (LinearExitEmit.code_width lp lm) rfl clockPre clockLin clockGraph preBytes linearBytes graphBytes
  let bytes := (NativeJoin.code v preCode lin graph).bits
  obtain ⟨final,write,done⟩ := ExitBytes.completedCounted _ service us reads bytes joined
  have hw := (RuntimeAddress.ordinaryHandler_exact_of_fits C E j p ord fits k valid).1
  have all := ExitStart.writes_exact (RuntimeAddress.handler C E j root) h
    (.width k) .count (fun w c => (branch w c).step) (fun w c => (branch w c).start) hw count write
  have allBytes : ExitBytes.complete (ExitBytes.ordinaryWriter C E j k root) bytes := by
    refine ⟨.write w us.length final,all,?_⟩
    change Option.map _ ((branch w us.length).step final) = none
    change (branch w us.length).step final = none at done
    rw [done,Option.map_none]
  refine ⟨us,pre,allBytes,?_,?_,?_,edgeList_bit us level unique decrease,preAct,onChart⟩
  · have dec := NativeJoin.read_joined preCode lin graph rfl (LinearExitEmit.code_width lp lm) rfl
      (room.trans (Nat.le_add_right ..)) (Nat.le_add_right ..) pre _ phase
      (decode_encode pre) (LinearExitEmit.code_decode_clocks lp lm) (decode_encode phase)
    exact dec
  · simp only [depth,List.length_append,List.length_map,RuntimeGraphPhase.placedProgram]
    have d1 : pre.length = 4 := dp
    have d2 : (LinearExitCircuit.program lp lm).length = 13 := LinearExitCircuit.program_depth lp lm
    have d3 : (GraphPhaseEmit.program (first es) (second es)).length = 5 := GraphPhaseEmit.program_depth _ _
    change pre.length + (LinearExitCircuit.program lp lm).length +
      (GraphPhaseEmit.program (first es) (second es)).length = 22
    omega
  · have nu := List.Nodup.length_le_card unique
    rw [List.length_map,Fintype.card_fin] at nu
    have card := (edgeList_width us).trans (Nat.mul_le_mul_right _ nu)
    have bound (a b : ℕ) (h : b ≤ a*a^2) :
        LinearExitCircuit.width a+b ≤ 2*a+(1+a)*a^2 := by
      simp only [LinearExitCircuit.width,Nat.add_mul,Nat.one_mul,pow_two] at h ⊢
      omega
    exact bound w es.length card

end

end DepthReduction.Uniform.TerminalMergeReceiver
