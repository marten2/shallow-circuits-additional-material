module

public import DepthReduction.Uniform.TerminalMergeCompilerStream

/-! # One return marker for the actual compiler graph

Ascending the live continuation stack goes to the next vertex, except
when returning from a merge's left operand. That exceptional return
reflects the operand ordinal across the two halves of the graph. Every
path crosses from operands to compiled suffixes at most once.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open MergeViewDriver
open VirtualOperand (Registers)

set_option backward.isDefEq.respectTransparency false

/-- The caller of a real dependency is adjacent or is the unique merge
vertex paired with this strictly nonterminal operand. -/
def CallerEdge (j : ℕ) (child parent : MergeVertex j) : Prop :=
  parent.val = child.val+1 ∨ (child.val < j ∧ parent.val = 2*j+1-child.val)

private def Atom.edges {k : ℕ} (a : MergeViewDriver.Atom k) (p : Fin k → Prop) : Prop :=
  match a with
  | none => True
  | some i => p i

private def View.edges {k : ℕ} (a : MergeViewDriver.View k) (p : Fin k → Prop) : Prop :=
  match a with
  | .plain x => Atom.edges x p
  | .paired x y => Atom.edges x p ∧ Atom.edges y p

private theorem fetchAtom_edge {stages cap : ℕ} (v : Fin stages) (a : MergeViewDriver.Atom v.val)
    (root : Input) (i pos : Fin cap) (source : Fin v.val) (p : Fin v.val → Prop)
    (valid : Atom.edges a p) (h : a.fetch v root i = .query source pos) : p source := by
  cases a with
  | none => simp [MergeViewDriver.Atom.fetch] at h
  | some child =>
    have same := (Fetch.query.inj h).1
    exact same ▸ valid

private theorem fetchView_edge {stages cap : ℕ} (v : Fin stages) (view : MergeViewDriver.View v.val)
    (root : Input) (cache : Cache stages cap) (i pos : Fin cap) (source : Fin v.val) (p : Fin v.val → Prop)
    (valid : View.edges view p) (h : view.fetch v root cache i = .query source pos) : p source := by
  cases view with
  | plain a => exact fetchAtom_edge v a root i pos source p valid h
  | paired a b =>
    simp only [MergeViewDriver.View.fetch] at h
    split at h
    · contradiction
    · split at h
      · exact fetchAtom_edge v a root _ pos source p valid.1 h
      · exact fetchAtom_edge v b root _ pos source p valid.2 h

private theorem compilerView_edges (j : ℕ) (v : MergeVertex j) :
    View.edges (compilerGraphView j v) (fun u => CallerEdge j (previous v u) v) := by
  unfold compilerGraphView
  split
  · split
    · trivial
    · exact Or.inl (by change v.val = v.val-1+1; omega)
  · split
    · exact Or.inl (by change v.val = j+1; assumption)
    · constructor
      · right
        change 2*j+1-v.val < j ∧ v.val = 2*j+1-(2*j+1-v.val)
        have := v.isLt
        omega
      · exact Or.inl (by change v.val = v.val-1+1; omega)

theorem compilerGraphFetchEdge (j : ℕ) (v : MergeVertex j) (root : Input) {cap : ℕ}
    (cache : Cache (2*j+2) cap) (i pos : Fin cap) (source : Fin v.val)
    (h : (compilerGraphView j v).fetch v root cache i = .query source pos) :
    CallerEdge j (previous v source) v :=
  fetchView_edge v (compilerGraphView j v) root cache i pos source _ (compilerView_edges j v) h

/-- All suspended callers in this stack came from the actual compiler's
edges. This property is preserved regardless of register contents. -/
def GraphCallers (j : ℕ) {slots cap : ℕ} {v : MergeVertex j} :
    Callers slots cap (2*j+2) v → Prop
  | .empty _ => True
  | .push (v := child) (p := parent) _ _ rest => CallerEdge j child parent ∧ GraphCallers j rest

def GraphState (j : ℕ) {slots cap : ℕ} (s : State slots cap (2*j+2)) : Prop :=
  GraphCallers j s.stack

theorem graphState_step_of_view (j : ℕ) {slots cap : ℕ} (plan : Plan slots cap (2*j+2))
    (view : plan.input = compilerGraphView j) (enough : 2 ≤ cap) (root : Input) (cache : Cache (2*j+2) cap)
    {s t : State slots cap (2*j+2)}
    (valid : GraphState j s)
    (transition : step plan enough root cache s = some t) :
    GraphState j t := by
  rcases s with ⟨v,task,stack⟩
  cases task with
  | request r =>
    by_cases outside : VirtualOperand.outOfBounds (cache v) r = true
    · simp only [step,outside,ite_true] at transition
      cases transition
      exact valid
    · simp only [step,outside] at transition
      cases transition
      exact valid
  | «local» regs =>
    generalize event : (plan.machine v).step regs = e
    cases e with
    | internal next => simp [step,event] at transition; cases transition; exact valid
    | done value => simp [step,event] at transition; cases transition; exact valid
    | read index resume =>
      generalize fetch : (plan.input v).fetch v root cache index = result
      cases result with
      | literal b => simp [step,event,fetch] at transition; cases transition; exact valid
      | query u pos =>
        simp [step,event,fetch] at transition
        cases transition
        rw [view] at fetch
        exact ⟨compilerGraphFetchEdge j v root cache index pos u fetch,valid⟩
  | answered value =>
    cases stack with
    | empty => simp [step] at transition
    | push _ _ rest => simp [step] at transition; cases transition; exact valid.2

theorem graphState_runs_of_view (j : ℕ) {slots cap : ℕ} (plan : Plan slots cap (2*j+2))
    (view : plan.input = compilerGraphView j) (enough : 2 ≤ cap) (root : Input) (cache : Cache (2*j+2) cap)
    {s t : State slots cap (2*j+2)}
    (valid : GraphState j s)
    (trace : Runs (step plan enough root cache) s t) :
    GraphState j t := by
  induction trace with
  | refl => exact valid
  | more transition _ ih => exact ih (graphState_step_of_view j plan view enough root cache valid transition)

theorem graphState_step (j size : ℕ) (root : Input) (cache : Cache (2*j+2) (compilerGraphCapacity size))
    {s t : State compilerGraphSlots (compilerGraphCapacity size) (2*j+2)} (valid : GraphState j s)
    (transition : step (compilerGraphPlan j size) (compilerGraphCapacity_enough size) root cache s = some t) :
    GraphState j t :=
  graphState_step_of_view j (compilerGraphPlan j size) rfl (compilerGraphCapacity_enough size) root cache valid transition

theorem graphState_runs (j size : ℕ) (root : Input) (cache : Cache (2*j+2) (compilerGraphCapacity size))
    {s t : State compilerGraphSlots (compilerGraphCapacity size) (2*j+2)} (valid : GraphState j s)
    (trace : Runs (step (compilerGraphPlan j size) (compilerGraphCapacity_enough size) root cache) s t) :
    GraphState j t :=
  graphState_runs_of_view j (compilerGraphPlan j size) rfl (compilerGraphCapacity_enough size) root cache valid trace

/-- Record only the child ordinal of the single reflected return.
The definition is total even on stacks outside the graph invariant. -/
def _root_.DepthReduction.Uniform.MergeViewDriver.Callers.returnMarker {stages slots cap : ℕ} {v : Fin stages} :
    Callers slots cap stages v → Option ℕ
  | .empty _ => none
  | .push (v := child) (p := parent) _ _ rest =>
    if parent.val = child.val+1 then rest.returnMarker else some child.val

private theorem returnMarker_ge {stages slots cap : ℕ} {v : Fin stages} (s : Callers slots cap stages v)
    {k : ℕ} (h : s.returnMarker = some k) : v.val ≤ k := by
  induction s with
  | empty => simp [Callers.returnMarker] at h
  | @push child parent order _ tail ih =>
    by_cases next : parent.val = child.val+1
    · have low := ih (by simpa [Callers.returnMarker,next] using h)
      omega
    · have eq : child.val = k := by simpa [Callers.returnMarker,next] using h
      exact eq.le

private theorem returnMarker_lt {stages slots cap : ℕ} {v : Fin stages} (s : Callers slots cap stages v)
    {k : ℕ} (h : s.returnMarker = some k) : k < stages := by
  induction s with
  | empty => simp [Callers.returnMarker] at h
  | @push child parent order _ tail ih =>
    by_cases next : parent.val = child.val+1
    · exact ih (by simpa [Callers.returnMarker,next] using h)
    · have same : child.val = k := by simpa [Callers.returnMarker,next] using h
      exact same ▸ child.isLt

private theorem returnMarker_above (j : ℕ) {slots cap : ℕ} {v : MergeVertex j}
    (s : Callers slots cap (2*j+2) v) (valid : GraphCallers j s) (above : j ≤ v.val) : s.returnMarker = none := by
  induction s with
  | empty => rfl
  | @push child parent order _ tail ih =>
    obtain ⟨edge,rest⟩ := valid
    have next : parent.val = child.val+1 := edge.elim id (fun e => False.elim (Nat.not_lt_of_ge above e.1))
    rw [Callers.returnMarker,ite_eq_left next]
    exact ih rest (by omega)

/-- Pop a coded caller in constant many bounded-word operations. The
optional return marker is consumed when its child vertex is reached. -/
def popReturn (j current : ℕ) (marker : Option ℕ) : ℕ × Option ℕ :=
  if marker = some current then (2*j+1-current,none) else (current+1,marker)

theorem popReturn_exact (j : ℕ) {slots cap : ℕ} {child parent : MergeVertex j}
    (earlier : child.val < parent.val) (regs : Registers slots cap) (tail : Callers slots cap (2*j+2) parent)
    (valid : GraphCallers j (.push earlier regs tail)) :
    popReturn j child.val (Callers.returnMarker (.push earlier regs tail)) = (parent.val,tail.returnMarker) := by
  obtain ⟨edge,rest⟩ := valid
  rcases edge with next|⟨raw,reflect⟩
  · have off : tail.returnMarker ≠ some child.val := by
      intro hit
      have := returnMarker_ge tail hit
      omega
    simp [popReturn,Callers.returnMarker,next,off]
  · have notNext : parent.val ≠ child.val+1 := by omega
    have empty := returnMarker_above j tail rest (by omega)
    simp only [Callers.returnMarker,ite_eq_right notNext,popReturn,ite_true]
    rw [reflect,empty]

/-- One write of a coded marker on descending a dependency. On an
adjacent edge the older return marker is unchanged. -/
def pushReturn (child parent : ℕ) (marker : Option ℕ) : Option ℕ :=
  if parent = child+1 then marker else some child

theorem pushReturn_exact {stages slots cap : ℕ} {child parent : Fin stages}
    (earlier : child.val < parent.val) (regs : Registers slots cap) (tail : Callers slots cap stages parent) :
    pushReturn child.val parent.val tail.returnMarker = Callers.returnMarker (.push earlier regs tail) := rfl

/-- Decode the ordinal at a given occupied caller position, by advancing
a bounded counter and at most one reflected return. -/
def returnOrdinal (j : ℕ) (current : ℕ) (marker : Option ℕ) : ℕ → ℕ
  | 0 => (popReturn j current marker).1
  | i+1 =>
    let next := popReturn j current marker
    returnOrdinal j next.1 next.2 i

theorem _root_.DepthReduction.Uniform.MergeViewDriver.Callers.list_length {stages slots cap : ℕ} {v : Fin stages} (s : Callers slots cap stages v) :
    s.list.length = s.depth := by
  induction s with
  | empty => rfl
  | push _ _ _ ih => simp [Callers.list,Callers.depth,ih]

theorem returnOrdinal_exact (j : ℕ) {slots cap : ℕ} {v : MergeVertex j}
    (s : Callers slots cap (2*j+2) v) (valid : GraphCallers j s) (i : ℕ) (live : i < s.list.length) :
    returnOrdinal j v.val s.returnMarker i = (s.list[i]).1.val := by
  induction s generalizing i with
  | empty => simp [Callers.list] at live
  | @push child parent earlier regs tail ih =>
    have pop := popReturn_exact j earlier regs tail valid
    cases i with
    | zero => simp [returnOrdinal,Callers.list,pop]
    | succ i =>
      simp only [returnOrdinal,pop,Callers.list,List.getElem_cons_succ]
      exact ih valid.2 i (by simpa [Callers.list] using live)

/-- The compiler packet replaces the array of caller IDs by one bounded
return marker. The length cache uses exactly the original representation. -/
structure CompactCallerPacket (slots cap stages : ℕ) where
  vertex : BitVec (Nat.clog 2 stages)
  stackDepth : BitVec (Nat.clog 2 (stages+1))
  jump : BitVec (Nat.clog 2 (stages+1))
  savedRegs : Fin stages → Fin slots → BitVec (Nat.clog 2 cap)
  activeRegs : Fin slots → BitVec (Nat.clog 2 cap)
  lengths : Fin stages → BitVec (Nat.clog 2 cap)
  taskTag : BitVec 2
  payload : BitVec (Nat.clog 2 cap)
  outputOffset : BitVec (Nat.clog 2 cap)

def CompactCallerPacket.bits (slots cap stages : ℕ) : ℕ :=
  Nat.clog 2 stages+2*Nat.clog 2 (stages+1)+2+
    ((slots+1)*(stages+1)+1)*Nat.clog 2 cap

def markerWord {slots cap stages : ℕ} {v : Fin stages} (stack : Callers slots cap stages v) : Fin (stages+1) :=
  ⟨stack.returnMarker.elim 0 Nat.succ,by
    cases h : stack.returnMarker with
    | none => simp
    | some k => exact Nat.succ_lt_succ (returnMarker_lt stack h)⟩

def readReturnMarker (word : ℕ) : Option ℕ :=
  match word with
  | 0 => none
  | k+1 => some k

@[simp] theorem markerWord_read {slots cap stages : ℕ} {v : Fin stages} (stack : Callers slots cap stages v) :
    readReturnMarker (markerWord stack).val = stack.returnMarker := by
  cases h : stack.returnMarker <;> simp [markerWord,h,readReturnMarker]

/-- The existing state has the same register, control and length fields;
only the redundant stack of vertex addresses is omitted. -/
def encodeCompactCallers {slots cap stages : ℕ} (enough : 2 ≤ cap) (cache : Cache stages cap)
    (s : MergeViewDriver.State slots cap stages) (cursor : Fin cap) : CompactCallerPacket slots cap stages :=
  let original := s.encode enough cache cursor
  ⟨original.vertex,original.stackDepth,encodeWord (markerWord s.stack),original.savedRegs,
    original.activeRegs,original.lengths,original.taskTag,original.payload,original.outputOffset⟩

/-- Recover any saved return address from the compact caller header.
Padding keeps the original specified value on unused slots. -/
def CompactCallerPacket.callerAt {slots cap : ℕ} (j : ℕ) (packet : CompactCallerPacket slots cap (2*j+2))
    (i : Fin (2*j+2)) : BitVec (Nat.clog 2 (2*j+2)) :=
  if i.val < packet.stackDepth.toNat then
    BitVec.ofNat _ (returnOrdinal j packet.vertex.toNat (readReturnMarker packet.jump.toNat) i.val)
  else packet.vertex

theorem encodeCompactCallers_callerAt {slots cap : ℕ} (j : ℕ) (enough : 2 ≤ cap)
    (cache : Cache (2*j+2) cap) (s : MergeViewDriver.State slots cap (2*j+2)) (cursor : Fin cap)
    (valid : GraphState j s) (i : Fin (2*j+2)) :
    (encodeCompactCallers enough cache s cursor).callerAt j i = (s.encode enough cache cursor).callers i := by
  simp only [CompactCallerPacket.callerAt,encodeCompactCallers,MergeViewDriver.State.encode,encodeWord_toNat,
    markerWord_read]
  by_cases live : i.val < s.stack.depth
  · have row : i.val < s.stack.list.length := by simpa only [Callers.list_length] using live
    rw [ite_eq_left live,List.getElem?_eq_getElem row,Option.getD_some,returnOrdinal_exact j s.stack valid i.val row]
    rfl
  · have no : s.stack.list.length ≤ i.val := by simpa only [Callers.list_length] using Nat.le_of_not_gt live
    rw [ite_eq_right live,List.getElem?_eq_none no]
    rfl

/-- Expand the caller ordinals for comparison with the previous packet.
This expansion is a specification. Actual push/pop use `pushReturn`
and `popReturn` and do not materialize the array. -/
def CompactCallerPacket.expand {slots cap : ℕ} (j : ℕ) (p : CompactCallerPacket slots cap (2*j+2)) :
    MergeViewDriver.Packet slots cap (2*j+2) :=
  ⟨p.vertex,p.stackDepth,p.callerAt j,p.savedRegs,p.activeRegs,p.lengths,p.taskTag,p.payload,p.outputOffset⟩

theorem encodeCompactCallers_expand {slots cap : ℕ} (j : ℕ) (enough : 2 ≤ cap)
    (cache : Cache (2*j+2) cap) (s : MergeViewDriver.State slots cap (2*j+2)) (cursor : Fin cap)
    (valid : GraphState j s) : (encodeCompactCallers enough cache s cursor).expand j = s.encode enough cache cursor := by
  have same := funext (encodeCompactCallers_callerAt j enough cache s cursor valid)
  unfold CompactCallerPacket.expand
  rw [same]
  rfl

/-- The exact allocation change is localized to caller IDs. -/
theorem compactCallerPacket_bits_eq (slots cap stages : ℕ) :
    CompactCallerPacket.bits slots cap stages + stages * Nat.clog 2 stages =
      MergeViewDriver.Packet.bits slots cap stages + Nat.clog 2 (stages+1) := by
  simp only [CompactCallerPacket.bits,MergeViewDriver.Packet.bits,Nat.add_mul,Nat.one_mul]
  omega

theorem compactCallerPacket_bits_le (slots cap stages : ℕ) (nontrivial : 2 ≤ stages) :
    CompactCallerPacket.bits slots cap stages ≤ MergeViewDriver.Packet.bits slots cap stages := by
  have square : stages+1 ≤ stages^2 := by nlinarith
  have twoLogs : Nat.clog 2 (stages+1) ≤ 2*Nat.clog 2 stages := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,Nat.pow_mul]
    exact square.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have exactBits := compactCallerPacket_bits_eq slots cap stages
  have le := twoLogs.trans (Nat.mul_le_mul_right (Nat.clog 2 stages) nontrivial)
  omega

/-- The coordinator's current query target is the last caller on the
stack, or the active vertex when it has no callers. -/
def _root_.DepthReduction.Uniform.MergeViewDriver.Callers.topVertex {stages slots cap : ℕ} {v : Fin stages} :
    Callers slots cap stages v → Fin stages
  | .empty v => v
  | .push _ _ rest => rest.topVertex

theorem callerTop_step {slots cap stages : ℕ} (p : Plan slots cap stages) (enough : 2 ≤ cap)
    (root : Input) (cache : Cache stages cap) {s t : MergeViewDriver.State slots cap stages}
    (transition : step p enough root cache s = some t) : t.stack.topVertex = s.stack.topVertex := by
  rcases s with ⟨v,task,stack⟩
  cases task with
  | request r =>
    by_cases outside : VirtualOperand.outOfBounds (cache v) r = true
    · simp only [step,outside,ite_true] at transition
      cases transition
      rfl
    · simp only [step,outside] at transition
      cases transition
      rfl
  | «local» regs =>
    generalize event : (p.machine v).step regs = e
    cases e with
    | internal next => simp [step,event] at transition; cases transition; rfl
    | done value => simp [step,event] at transition; cases transition; rfl
    | read index resume =>
      generalize fetch : (p.input v).fetch v root cache index = result
      cases result with
      | literal b => simp [step,event,fetch] at transition; cases transition; rfl
      | query u pos => simp [step,event,fetch] at transition; cases transition; rfl
  | answered value =>
    cases stack with
    | empty => simp [step] at transition
    | push _ _ rest => simp [step] at transition; cases transition; rfl

theorem callerTop_runs {slots cap stages : ℕ} (p : Plan slots cap stages) (enough : 2 ≤ cap)
    (root : Input) (cache : Cache stages cap) {s t : MergeViewDriver.State slots cap stages}
    (trace : Runs (step p enough root cache) s t) : t.stack.topVertex = s.stack.topVertex := by
  induction trace with
  | refl => rfl
  | more transition _ ih => exact ih.trans (callerTop_step p enough root cache transition)

/-- The only gap in the consecutive return ordinals has even excess
length. Its size records the reflected child. -/
theorem callerTop_distance (j : ℕ) {slots cap : ℕ} {v : MergeVertex j}
    (s : Callers slots cap (2*j+2) v) (valid : GraphCallers j s) :
    s.topVertex.val = v.val+s.depth+s.returnMarker.elim 0 (fun k => 2*(j-k)) := by
  induction s with
  | empty => simp [Callers.topVertex,Callers.depth,Callers.returnMarker]
  | @push child parent order _ tail ih =>
    obtain ⟨edge,rest⟩ := valid
    have fromTail := ih rest
    rcases edge with next|⟨raw,reflect⟩
    · simp only [Callers.topVertex,Callers.depth,Callers.returnMarker,ite_eq_left next]
      omega
    · have off : parent.val ≠ child.val+1 := by omega
      have empty := returnMarker_above j tail rest (by omega)
      rw [empty,Option.elim_none] at fromTail
      simp only [Callers.topVertex,Callers.depth,Callers.returnMarker,ite_eq_right off,Option.elim_some]
      omega

private theorem returnMarker_below (j : ℕ) {slots cap : ℕ} {v : MergeVertex j}
    (s : Callers slots cap (2*j+2) v) (valid : GraphCallers j s) {k : ℕ}
    (marker : s.returnMarker = some k) : k < j := by
  induction s with
  | empty => simp [Callers.returnMarker] at marker
  | @push child parent order _ tail ih =>
    obtain ⟨edge,rest⟩ := valid
    rcases edge with next|⟨raw,reflect⟩
    · exact ih rest (by simpa only [Callers.returnMarker,ite_eq_left next] using marker)
    · have off : parent.val ≠ child.val+1 := by omega
      have same : child.val = k := by simpa only [Callers.returnMarker,ite_eq_right off,Option.some.injEq] using marker
      exact same ▸ raw

/-- The writer's target is fixed. With that vertex and the existing depth
counter, even the one-marker field can be omitted from its packet. -/
def returnMarkerFromTop (j current depth top : ℕ) : Option ℕ :=
  if top = current+depth then none else some (j-(top-(current+depth))/2)

theorem returnMarkerFromTop_exact (j : ℕ) {slots cap : ℕ} {v : MergeVertex j}
    (s : Callers slots cap (2*j+2) v) (valid : GraphCallers j s) :
    returnMarkerFromTop j v.val s.depth s.topVertex.val = s.returnMarker := by
  have distance := callerTop_distance j s valid
  cases marker : s.returnMarker with
  | none =>
    have exactDistance : s.topVertex.val = v.val+s.depth := by
      simpa only [marker,Option.elim_none,Nat.add_zero] using distance
    simp only [returnMarkerFromTop,ite_eq_left exactDistance]
  | some k =>
    have low := returnMarker_below j s valid marker
    rw [marker,Option.elim_some] at distance
    have notEqual : s.topVertex.val ≠ v.val+s.depth := by omega
    have half : (s.topVertex.val-(v.val+s.depth))/2 = j-k := by omega
    simp [returnMarkerFromTop,notEqual,half,show j-(j-k)=k by omega]

/-- For a fixed-target live writer query, recover any caller without a
caller marker. The stack stores only the register payload at this slot. -/
theorem fixedTargetCaller_exact (j : ℕ) {slots cap : ℕ} {v target : MergeVertex j}
    (s : Callers slots cap (2*j+2) v) (valid : GraphCallers j s) (top : s.topVertex = target)
    (i : ℕ) (live : i < s.list.length) :
    returnOrdinal j v.val (returnMarkerFromTop j v.val s.depth target.val) i = (s.list[i]).1.val := by
  rw [← top,returnMarkerFromTop_exact j s valid]
  exact returnOrdinal_exact j s valid i live

/-- Even a consecutive return path admits an independent register
packet at every frame in the abstract state type. -/
def adjacentCallers {stages slots cap : ℕ} (v : Fin stages) :
    (depth : ℕ) → v.val+depth < stages → (Fin depth → Registers slots cap) → Callers slots cap stages v
  | 0, _, _ => .empty v
  | k+1, fit, regs => .push (show v.val < v.val+1 from Nat.lt_succ_self _)
      (regs 0) (adjacentCallers ⟨v.val+1,by omega⟩ k (by change v.val+1+k < stages; omega) (fun i => regs i.succ))

theorem adjacentCallers_registers {stages slots cap : ℕ} (v : Fin stages) (depth : ℕ)
    (fit : v.val+depth < stages) (regs : Fin depth → Registers slots cap) :
    (adjacentCallers v depth fit regs).list.map Prod.snd = List.ofFn regs := by
  induction depth generalizing v with
  | zero => simp [adjacentCallers,Callers.list]
  | succ k ih =>
    simp only [adjacentCallers,Callers.list,List.map_cons,List.ofFn_succ]
    rw [ih]

theorem adjacentCallers_valid (j : ℕ) {slots cap : ℕ} (v : MergeVertex j) (depth : ℕ)
    (fit : v.val+depth < 2*j+2) (regs : Fin depth → Registers slots cap) :
    GraphCallers j (adjacentCallers v depth fit regs) := by
  induction depth generalizing v with
  | zero => trivial
  | succ k ih => exact ⟨Or.inl rfl,ih _ _ _⟩

/-- Erasing caller IDs alone cannot shrink the unrestricted register
payload: already the valid consecutive-edge stack has `cap^(slots*d)`
different payloads. Reachability or liveness restrictions would be
needed to compress that data. This does not lower-bound other evaluators. -/
theorem graphCaller_register_capacity (j : ℕ) {slots cap bits : ℕ} (v : MergeVertex j) (depth : ℕ)
    (fit : v.val+depth < 2*j+2)
    (encode : {s : Callers slots cap (2*j+2) v // GraphCallers j s} → BitVec bits)
    (inj : Function.Injective encode) : cap^(slots*depth) ≤ 2^bits := by
  let valid := fun regs : Fin depth → Registers slots cap =>
    (⟨adjacentCallers v depth fit regs, adjacentCallers_valid j v depth fit regs⟩ : {s // GraphCallers j s})
  have distinct : Function.Injective valid := by
    intro a b eq
    have after := congrArg (fun s : {s : Callers slots cap (2*j+2) v // GraphCallers j s} =>
      s.val.list.map Prod.snd) eq
    change (adjacentCallers v depth fit a).list.map Prod.snd = (adjacentCallers v depth fit b).list.map Prod.snd at after
    rw [adjacentCallers_registers,adjacentCallers_registers] at after
    exact List.ofFn_injective after
  have encoded : Function.Injective (BitVec.toFin ∘ encode ∘ valid) := BitVec.toFin_injective.comp (inj.comp distinct)
  have cards := Fintype.card_le_of_injective _ encoded
  change Fintype.card (Fin depth → Fin slots → Fin cap) ≤ Fintype.card (Fin (2^bits)) at cards
  simpa only [Fintype.card_fun,Fintype.card_fin,← Nat.pow_mul] using cards

end DepthReduction.Uniform.TerminalMergeReceiver
