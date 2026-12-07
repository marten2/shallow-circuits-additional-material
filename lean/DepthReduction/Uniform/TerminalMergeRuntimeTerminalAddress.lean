module

public import DepthReduction.Uniform.TerminalMergeRuntimeAddress
public import DepthReduction.Uniform.TerminalMergeCollectedOverlap

/-! # Route terminal ports through the final prepared round -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeTerminalAddress

open Bank Circuit CircuitCode Manuscript Merge Manuscript.Pair TransferExecutor TerminalInput
open TerminalSerializedChain TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section Calls

open RuntimeAddress

private theorem parentCall (C E j : ℕ) (root : Input) {s : Control} {req : ScalarRequest} {value out : ℕ}
    (cmd : command s = .ask req)
    (read : CallRuns (scalarHandler C E j root).step ((scalarHandler C E j root).start req) value)
    (tail : CallRuns (RuntimeAddress.handler C E j root).step (.control (advance (logicalWidthQuery.eval root 0) s value)) out) :
    CallRuns (RuntimeAddress.handler C E j root).step (.control s) out := by
  refine .more (r := .waiting s ((scalarHandler C E j root).start req))
    (by simp only [RuntimeAddress.handler,cmd]) ?_
  have lift {reader : ScalarState C E root.length j} (run : CallRuns (scalarHandler C E j root).step reader value) :
      CallRuns (RuntimeAddress.handler C E j root).step (.waiting s reader) out := by
    induction run with
    | ret h => exact .more (by simp only [RuntimeAddress.handler,h]) tail
    | more h _ ih => exact .more (by simp only [RuntimeAddress.handler,h]) (ih read tail)
  exact lift read

/-- The terminal has an old prefix but no next preparation. Its old-port
request can read round `j` at family size `j`, using the actual parent record. -/
theorem old_port_runs (C E parent : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (parent+1) (paddingSize C E root.length) root)
    (x : OriginWalk.Rank p ord (parent+1)) :
    let root := Input.ofList (encode p).bits
    let j := parent+1
    let reader := RuntimeAddress.handler C E j root
    CallRuns reader.step (reader.start (.port j j x.val)) (portValue p ord j j x.val) := by
  intro root j reader
  have within : x.val < localOldWidth root j := by
    rw [show root = Input.ofList (encode p).bits from rfl, localOldWidth_active p ord]
    exact x.isLt
  have valid : j ≤ j+1 := Nat.le_succ _
  apply parentCall C E j root rfl (scalarWidth_runs C E j root fits .declared j valid)
  apply parentCall C E j root rfl (scalarWidth_runs C E j root fits .exteriorOld j valid)
  apply parentCall C E j root rfl (scalarWidth_runs C E j root fits .exteriorOld (j+1) le_rfl)
  simp only [advance,localOldWidth_difference,ite_eq_left within]
  have read := scalarOrigin_runs C E j p ord fits ⟨parent,by dsimp [j]; omega⟩ x
  apply parentCall C E j root rfl read
  have result : portValue p ord j j x.val = parentValue root j parent (OriginWalk.record p ord parent x) := by
    rw [portValue.eq_def,ite_eq_left within]
    change parentValue root j parent ((ordinaryRoundOriginRecords p ord parent)[x.val]?.getD 0) = _
    rw [parentRecord_eq]
  rw [result]
  change CallRuns reader.step (.control (if (OriginWalk.record p ord parent x).unpair.1 = 1 then
    .resource parent (OriginWalk.record p ord parent x).unpair.2 (permanentStart root j)
    else .copyFresh j parent (OriginWalk.record p ord parent x).unpair.2 (permanentStart root j)))
      (parentValue root j parent (OriginWalk.record p ord parent x))
  by_cases tag : (OriginWalk.record p ord parent x).unpair.1 = 1
  · rw [ite_eq_left tag,parentValue,ite_eq_left tag]
    exact parentCall C E j root rfl (scalarWidth_runs C E j root fits .fresh parent (by omega)) (.ret rfl)
  · rw [ite_eq_right tag,parentValue,ite_eq_right tag]
    apply parentCall C E j root rfl (scalarWidth_runs C E j root fits .fresh j valid)
    apply parentCall C E j root rfl (scalarWidth_runs C E j root fits .exteriorOld 1 (by omega))
    exact parentCall C E j root rfl (scalarCopies_runs C E j root fits parent (by omega)) (.ret rfl)

end Calls


section Chart

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (parent : ℕ)

local notation "j" => parent+1
local notation "a" => ordinaryRoundOriginOperand p ord parent
local notation "b" => ordinaryRoundOriginOperand p ord (parent+1)
local notation "ops" => ordinaryPreparationSet p ord (parent+1)
local notation "W" => ordinaryCollectedDenseWidth p ord (parent+1)
abbrev terminalWidth := (activeNames (b).state.chain).length

local notation "M" => terminalWidth p ord parent

private abbrev parentIndex : Fin (parent+1) := ⟨parent,Nat.lt_succ_self _⟩

private theorem parentAllocated (w : (b).state.old.Wire) :
    ∃ v : (a).resource ⊕ ordinaryOriginCopies p parent,
      ordinarySuccessorOriginEmbedding p ord parent w = Sum.inr v := by
  rcases ordinarySuccessorOrigin_live p ord parent w with ⟨r,hr,_⟩ | ⟨r,hr⟩
  · exact ⟨.inl r,hr⟩
  · exact ⟨.inr r,hr⟩

private def parentData : (b).state.old.Wire ↪ (a).resource ⊕ ordinaryOriginCopies p parent := by
  refine ⟨fun w => Classical.choose (parentAllocated p ord parent w),?_⟩
  intro u v same
  apply (ordinarySuccessorOriginEmbedding p ord parent).injective
  exact (Classical.choose_spec (parentAllocated p ord parent u)).trans
    ((congrArg Sum.inr same).trans (Classical.choose_spec (parentAllocated p ord parent v)).symm)

private theorem parentData_chart (w : (b).state.old.Wire) :
    ordinarySuccessorOriginEmbedding p ord parent w = .inr (parentData p ord parent w) :=
  Classical.choose_spec (parentAllocated p ord parent w)

private def parentPlaced : (a).resource ⊕ ordinaryOriginCopies p parent → OrdinaryEntryAmbient p ord (parent+1)
  | .inl r => .inl (batchTransferLayout ops n (.inl (.inr ⟨parentIndex parent,r⟩)))
  | .inr c => .inr (.inr ⟨parentIndex parent,c⟩)

private theorem parentPlaced_injective : Function.Injective (parentPlaced p ord parent) := by
  rintro (r|c) (r'|c') h
  · have eq := (batchTransferLayout ops n).injective (Sum.inl.inj h)
    have resources := Sum.inr.inj (Sum.inl.inj eq)
    exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp resources).2)
  · cases h
  · cases h
  · have copies := Sum.inr.inj (Sum.inr.inj h)
    exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp copies).2)

/-- The actual final terminal register in the common typed chart. -/
@[no_expose] def oldPlaced : (b).state.chain.Register ↪ OrdinaryEntryAmbient p ord (parent+1) :=
  Function.Embedding.inl.trans
    ((parentData p ord parent).trans ⟨parentPlaced p ord parent,parentPlaced_injective p ord parent⟩)

private def parentDense : (a).resource ⊕ ordinaryOriginCopies p parent → Fin W
  | .inl r => ordinaryDenseResourcePort p ord (parent+1) (parentIndex parent) ((a).extracted.fresh r)
  | .inr c => ordinaryDenseCopyPort p ord (parent+1) (parentIndex parent) c

private theorem parentDense_chart (v : (a).resource ⊕ ordinaryOriginCopies p parent) :
    ordinaryDenseCollectedChart p ord (parent+1) (parentDense p ord parent v) = parentPlaced p ord parent v := by
  cases v with
  | inl r => exact ordinaryDenseCollectedChart_resource p ord (parent+1) (parentIndex parent) r
  | inr c => exact ordinaryDenseCollectedChart_copy p ord (parent+1) (parentIndex parent) c

private theorem parentDense_injective : Function.Injective (parentDense p ord parent) := by
  intro u v same
  apply parentPlaced_injective p ord parent
  rw [← parentDense_chart p ord parent u,← parentDense_chart p ord parent v,same]

theorem oldPlaced_resource (w : (b).state.chain.Register) (r : (a).resource)
    (origin : ordinarySuccessorOriginEmbedding p ord parent (.inl w) = .inr (.inl r)) :
    oldPlaced p ord parent w =
      .inl (batchTransferLayout ops n (.inl (.inr ⟨⟨parent,Nat.lt_succ_self _⟩,r⟩))) := by
  have same := Sum.inr.inj ((parentData_chart p ord parent (.inl w)).symm.trans origin)
  change parentPlaced p ord parent (parentData p ord parent (.inl w)) = _
  rw [same]
  rfl

theorem oldPlaced_copy (w : (b).state.chain.Register) (r : ordinaryOriginCopies p parent)
    (origin : ordinarySuccessorOriginEmbedding p ord parent (.inl w) = .inr (.inr r)) :
    oldPlaced p ord parent w = .inr (.inr ⟨⟨parent,Nat.lt_succ_self _⟩,r⟩) := by
  have same := Sum.inr.inj ((parentData_chart p ord parent (.inl w)).symm.trans origin)
  change parentPlaced p ord parent (parentData p ord parent (.inl w)) = _
  rw [same]
  rfl

/-- Relocate the source terminal's numbered active prefix. -/
@[no_expose] def oldDense : Fin M ↪ Fin W :=
  (activeDepthLayout (b).state.chain).symm.toEmbedding.trans
    (Function.Embedding.inl.trans
      ((parentData p ord parent).trans ⟨parentDense p ord parent,parentDense_injective p ord parent⟩))

theorem oldDense_chart (x : Fin M) :
    ordinaryDenseCollectedChart p ord (parent+1) (oldDense p ord parent x) =
      oldPlaced p ord parent ((activeDepthLayout (b).state.chain).symm x) :=
  parentDense_chart p ord parent _

/-- Terminal private wires occupy a new consecutive suffix. -/
def placement (priv : ℕ) : Fin (M+priv) ↪ Fin (W+priv) :=
  finSumFinEquiv.symm.toEmbedding.trans
    (((oldDense p ord parent).sumMap (Function.Embedding.refl (Fin priv))).trans finSumFinEquiv.toEmbedding)

theorem placement_old (priv : ℕ) (x : Fin M) :
    placement p ord parent priv (Fin.castAdd priv x) = Fin.castAdd priv (oldDense p ord parent x) := by
  change finSumFinEquiv (Sum.map (oldDense p ord parent) id (finSumFinEquiv.symm (Fin.castAdd priv x))) = _
  rw [show Fin.castAdd priv x = finSumFinEquiv (.inl x) from rfl, Equiv.symm_apply_apply]
  rfl

theorem placement_private (priv : ℕ) (x : Fin priv) :
    placement p ord parent priv (Fin.natAdd M x) = Fin.natAdd W x := by
  change finSumFinEquiv (Sum.map (oldDense p ord parent) id (finSumFinEquiv.symm (Fin.natAdd M x))) = _
  rw [show Fin.natAdd M x = finSumFinEquiv (.inr x) from rfl, Equiv.symm_apply_apply]
  rfl


private theorem activeChart_cast {c d : ActiveChain} (e : c = d) (x : Fin (activeNames c).length) :
    (activeDepthLayout d).symm (Fin.cast (congrArg (fun c : ActiveChain => (activeNames c).length) e) x) =
      (Equiv.cast (congrArg ActiveChain.Register e)) ((activeDepthLayout c).symm x) := by
  cases e
  rfl

private theorem terminalRecord (x : Fin M) :
    OriginWalk.record p ord parent x = ordinarySuccessorOriginRecord p ord parent
      (ordinarySuccessorOriginEmbedding p ord parent (.inl ((activeDepthLayout (b).state.chain).symm x))) := by
  let c := ordinaryOriginChildChain p ord parent
  let eq := (ordinaryRoundOriginStep p ord parent).sameChain
  let rank := Fin.cast (congrArg (fun c : ActiveChain => (activeNames c).length) eq) x
  have observed : OriginWalk.record p ord parent x = ordinarySuccessorOriginRecord p ord parent
      (ordinarySuccessorOriginEmbedding p ord parent (ordinaryOriginChildWire p ord parent ((activeDepthLayout c).symm rank))) :=
    OriginWalk.record_eq p ord parent x
  rw [observed,show ordinaryOriginChildWire p ord parent ((activeDepthLayout c).symm rank) =
      .inl ((activeDepthLayout (b).state.chain).symm x) from by
    unfold ordinaryOriginChildWire
    rw [show (activeDepthLayout c).symm rank = _ from activeChart_cast eq x]
    exact congrArg Sum.inl ((Equiv.cast (congrArg ActiveChain.Register eq)).symm_apply_apply _)]

/-- The selected numeric parent record gives the same port as the dense
typed origin map, with the terminal included only as a read request. -/
theorem old_port_value (x : Fin M) :
    RuntimeAddress.portValue p ord (parent+1) (parent+1) x.val = (oldDense p ord parent x).val := by
  let root := Input.ofList (encode p).bits
  let w : (b).state.old.Wire := .inl ((activeDepthLayout (b).state.chain).symm x)
  let origin := ordinarySuccessorOriginEmbedding p ord parent w
  have within : x.val < RuntimeAddress.localOldWidth root (parent+1) := by
    rw [show root = Input.ofList (encode p).bits from rfl,RuntimeAddress.localOldWidth_active p ord]
    exact x.isLt
  have value : RuntimeAddress.portValue p ord (parent+1) (parent+1) x.val =
      RuntimeAddress.parentValue root (parent+1) parent
        (ordinarySuccessorOriginRecord p ord parent origin) := by
    rw [RuntimeAddress.portValue.eq_def,ite_eq_left within]
    change RuntimeAddress.parentValue root (parent+1) parent ((ordinaryRoundOriginRecords p ord parent)[x.val]?.getD 0) = _
    rw [RuntimeAddress.parentRecord_eq p ord parent x,terminalRecord]
  rw [value]
  change _ = (parentDense p ord parent (parentData p ord parent w)).val
  have chart : origin = .inr (parentData p ord parent w) := parentData_chart p ord parent w
  have live := ordinarySuccessorOrigin_live p ord parent w
  rcases live with ⟨r,resource,_⟩ | ⟨q,copy⟩
  · have same := Sum.inr.inj (chart.symm.trans resource)
    rw [same,show origin = .inr (.inl r) from resource,ordinarySuccessorOriginRecord,RuntimeAddress.parentValue,Nat.unpair_pair]
    have rank := congrArg (fun f => (f r).val) (ordinaryOriginResourceRank p ord parent).symm
    calc
      _ = RuntimeAddress.permanentStart root (parent+1) + RuntimeAddress.widths root .fresh parent +
          ((a).extracted.fresh r).val := congrArg
        (fun v => RuntimeAddress.permanentStart root (parent+1) + RuntimeAddress.widths root .fresh parent + v) rank
      _ = _ := by
        change _ = (ordinaryDenseResourcePort p ord (parent+1) (parentIndex parent) ((a).extracted.fresh r)).val
        rw [ordinaryDenseResourcePort_val]
        simp only [RuntimeAddress.permanentStart,root,RuntimeAddress.ordinaryLiveWidth_eq,
          RuntimeAddress.ordinaryWidthPrefix_eq p ord .declared,RuntimeAddress.ordinaryWidthPrefix_eq p ord .fresh]
        rfl
  · have same := Sum.inr.inj (chart.symm.trans copy)
    rw [same,show origin = .inr (.inr q) from copy,ordinarySuccessorOriginRecord,RuntimeAddress.parentValue,Nat.unpair_pair]
    simp only [show (2 : ℕ) ≠ 1 by decide,ite_false]
    change _ = (ordinaryDenseCopyPort p ord (parent+1) (parentIndex parent) q).val
    rw [ordinaryDenseCopyPort_val,show root = Input.ofList (encode p).bits from rfl,
      RuntimeAddress.ordinaryStagedWidth_eq p ord,RuntimeAddress.ordinarySeedWidth_eq p ord,
      RuntimeAddress.prefixValue,← Fin.sum_univ_eq_sum_range]

end Chart


section Runtime

open RuntimeAddress

inductive Observe where
  | before (port : ℕ)
  | after (port previous : ℕ)
  | extentBefore
  | extentAfter (previous : ℕ)

def Observe.request (j : ℕ) : Observe → ScalarRequest
  | .before _ | .extentBefore => .width .exteriorOld j
  | .after .. | .extentAfter _ => .width .exteriorOld (j+1)

inductive State (C E N j : ℕ) where
  | ready (query : Observe)
  | scalar (query : Observe) (reader : RuntimeAddress.ScalarState C E N j)
  | route (offset : ℕ) (reader : RuntimeAddress.State C E N j)
  | done (value : ℕ)

def afterRead (C E j : ℕ) (root : Input) (q : Observe) (v : ℕ) : State C E root.length j :=
  match q with
  | .before x => .ready (.after x v)
  | .extentBefore => .ready (.extentAfter v)
  | .extentAfter prev => .done (v-prev)
  | .after x prev =>
    let old := v-prev
    if x < old then .route 0 ((RuntimeAddress.handler C E j root).start (.port j j x))
    else .route (x-old) ((RuntimeAddress.handler C E j root).start (.width j))

/-- The wrapper reads the final old extent, then routes a single port.
Private ports use the same common-width request with a nonnegative offset. -/
def handler (C E j : ℕ) (root : Input) : Handler ℕ (State C E root.length j) where
  start x := .ready (.before x)
  step
    | .ready q => .continue (.scalar q ((scalarHandler C E j root).start (q.request j)))
    | .scalar q reader =>
      match (scalarHandler C E j root).step reader with
      | .return v => .continue (afterRead C E j root q v)
      | .continue next => .continue (.scalar q next)
      | .stuck => .stuck
    | .route offset reader =>
      match (RuntimeAddress.handler C E j root).step reader with
      | .return v => .return (v+offset)
      | .continue next => .continue (.route offset next)
      | .stuck => .stuck
    | .done v => .return v

/-- The selected terminal data extent is read without a local gate request. -/
def activeWidthHandler (C E j : ℕ) (root : Input) : Handler Unit (State C E root.length j) :=
  ⟨fun _ => .ready .extentBefore, (handler C E j root).step⟩

private theorem readScalar (C E j : ℕ) (root : Input) (q : Observe) {value out : ℕ}
    (read : CallRuns (scalarHandler C E j root).step ((scalarHandler C E j root).start (q.request j)) value)
    (tail : CallRuns (handler C E j root).step (afterRead C E j root q value) out) :
    CallRuns (handler C E j root).step (.ready q) out := by
  refine .more rfl ?_
  generalize (scalarHandler C E j root).start (q.request j) = initial at read ⊢
  induction read with
  | ret h => exact .more (by simp only [handler,h]) tail
  | more h _ ih => exact .more (by simp only [handler,h]) (ih tail)

private theorem readAddress (C E j : ℕ) (root : Input) (offset : ℕ)
    {r : RuntimeAddress.State C E root.length j} {value : ℕ}
    (exact_ : CallRuns (RuntimeAddress.handler C E j root).step r value) :
    CallRuns (handler C E j root).step (.route offset r) (value+offset) := by
  induction exact_ with
  | ret h => exact .ret (by simp only [handler,h])
  | more h _ tail => exact .more (by simp only [handler,h]) tail

theorem activeWidth_exact (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    CallRuns (activeWidthHandler C E j root).step ((activeWidthHandler C E j root).start ())
      (activeNames (ordinaryRoundOriginOperand p ord j).state.chain).length := by
  intro root
  change CallRuns (handler C E j root).step (.ready .extentBefore) _
  apply readScalar C E j root .extentBefore (scalarWidth_runs C E j root fits .exteriorOld j (Nat.le_succ _))
  apply readScalar C E j root (.extentAfter (widths root .exteriorOld j))
    (scalarWidth_runs C E j root fits .exteriorOld (j+1) le_rfl)
  rw [afterRead,localOldWidth_difference,localOldWidth_active p ord]
  exact .ret rfl

theorem handler_port_exact (C E parent : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (parent+1) (paddingSize C E root.length) root)
    (priv : ℕ) (x : Fin ((activeNames (ordinaryRoundOriginOperand p ord (parent+1)).state.chain).length+priv)) :
    let root := Input.ofList (encode p).bits
    let j := parent+1
    CallRuns (handler C E j root).step ((handler C E j root).start x.val)
      (placement p ord parent priv x).val := by
  intro root j
  let M := (activeNames (ordinaryRoundOriginOperand p ord (parent+1)).state.chain).length
  let W := ordinaryCollectedDenseWidth p ord (parent+1)
  have old : localOldWidth root j = M := localOldWidth_active p ord (parent+1)
  change CallRuns (handler C E j root).step (.ready (.before x.val)) _
  apply readScalar C E j root (.before x.val) (scalarWidth_runs C E j root fits .exteriorOld j (Nat.le_succ _))
  apply readScalar C E j root (.after x.val (widths root .exteriorOld j))
    (scalarWidth_runs C E j root fits .exteriorOld (j+1) le_rfl)
  simp only [afterRead,localOldWidth_difference,old]
  by_cases inside : x.val < M
  · rw [ite_eq_left inside]
    let r : Fin M := ⟨x.val,inside⟩
    have same : x = Fin.castAdd priv r := Fin.ext rfl
    have act := old_port_runs C E parent p ord fits r
    dsimp only at act
    rw [old_port_value p ord parent r] at act
    have out : (placement p ord parent priv x).val = (oldDense p ord parent r).val := by
      rw [same,placement_old]
      rfl
    rw [out]
    simpa only [Nat.add_zero] using readAddress C E j root 0 act
  · rw [ite_eq_right inside]
    let r : Fin priv := ⟨x.val-M,by have := x.isLt; omega⟩
    have same : x = Fin.natAdd M r := Fin.ext (by dsimp [r]; omega)
    have act := width_runs C E j root fits j (Nat.le_succ _)
    change CallRuns (RuntimeAddress.handler C E j root).step _ (denseWidth (Input.ofList (encode p).bits) (parent+1)) at act
    rw [ordinaryDenseWidth_eq p ord] at act
    have out : (placement p ord parent priv x).val = W+(x.val-M) := by
      conv_lhs => rw [same,placement_private]
      rfl
    rw [out]
    exact readAddress C E j root (x.val-M) act

end Runtime

end

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeTerminalAddress
