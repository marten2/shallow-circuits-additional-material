module

public import DepthReduction.Uniform.TerminalMergeCollectedTransfer
public import DepthReduction.Uniform.TerminalMergeOverlayControl

/-! # On-demand scalar queries for the three source transfer rows -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeTransfer

open CircuitCode TransferExecutor RuntimeEntryOverlay TerminalSerializedChain

inductive Control where
  | countBefore (round : ℕ)
  | countAfter (round before : ℕ)
  | sourceBefore (round gate : ℕ)
  | sourceAfter (round gate before : ℕ)
  | sourceDeclared (round gate old : ℕ)
  | destinationDeclared (round gate : ℕ)
  | destinationFresh (round gate permanent : ℕ)
  | done (value : ℕ)
  | invalid

def query (k : ℕ) : Control → Option WidthRequest
  | .countBefore r => some (.fresh,r)
  | .countAfter r _ => some (.fresh,r+1)
  | .sourceBefore r _ => some (.exteriorOld,r)
  | .sourceAfter r .. => some (.exteriorOld,r+1)
  | .sourceDeclared r .. => some (.declared,r)
  | .destinationDeclared .. => some (.declared,k)
  | .destinationFresh r .. => some (.fresh,r)
  | _ => none

def advance (live : ℕ) : Control → ℕ → Control
  | .countBefore r, v => .countAfter r v
  | .countAfter _ a, v => .done (v-a)
  | .sourceBefore r i, v => .sourceAfter r i v
  | .sourceAfter r i a, v => .sourceDeclared r i (v-a)
  | .sourceDeclared _ i old, v => .done (live+v+old+i)
  | .destinationDeclared r i, v => .destinationFresh r i (live+v)
  | .destinationFresh _ i base, v => .done (base+v+i)
  | s, _ => s

def start : Request → Control
  | .width => .invalid
  | .gateCount _ r => .countBefore r
  | .opcode .. => .done 3
  | .first c r i => if c = 1 then .destinationDeclared r i else .sourceBefore r i
  | .second c r i => if c = 1 then .sourceBefore r i else .destinationDeclared r i

inductive State (Q : Type) where
  | ready (state : Control)
  | waiting (resume : Control) (reader : Q)

/-- Read source prefixes on demand, retaining only the current address or count
calculation and one suspended prefix scan. The ambient-width request belongs
to the enclosing dense chart. -/
def handler {Q : Type} (service : Handler WidthRequest Q) (live k : ℕ) : Handler Request (State Q) where
  start r := .ready (start r)
  step
    | .ready (.done v) => .return v
    | .ready s => match query k s with
      | none => .stuck
      | some r => .continue (.waiting s (service.start r))
    | .waiting s reader => match service.step reader with
      | .stuck => .stuck
      | .return v => .continue (.ready (advance live s v))
      | .continue q => .continue (.waiting s q)

/-- A request assigned to the transfer portion of the overlay. -/
def admitted (k : ℕ) : Request → Prop
  | .width => False
  | .gateCount c r | .opcode c r _ | .first c r _ | .second c r _ => c < 3 ∧ r < k

instance (k : ℕ) (req : Request) : Decidable (admitted k req) := by
  cases req <;> unfold admitted <;> infer_instance

/-- Same denotational requests as the merged row writer, restricted to the
transfer's three rows. -/
def answer (value : PreparationWidthField → ℕ → ℕ) (live k : ℕ) (req : Request) : Option ℕ :=
  if admitted k req then RuntimeEntryOverlay.answer 0 (transferClockBlock value live k) req else none

private theorem after_query {Q : Type} (service : Handler WidthRequest Q) (live k : ℕ)
    {s : Control} {r : WidthRequest} {value out : ℕ}
    (found : query k s = some r)
    (read : CallRuns service.step (service.start r) value)
    (tail : CallRuns (handler service live k).step (.ready (advance live s value)) out) :
    CallRuns (handler service live k).step (.ready s) out := by
  have enter : (handler service live k).step (.ready s) = .continue (.waiting s (service.start r)) := by
    cases s <;> simp only [handler,query] at found ⊢ <;> cases found <;> rfl
  refine .more enter ?_
  generalize service.start r = initial at read ⊢
  induction read with
  | ret h => exact .more (by simp only [handler,h]) tail
  | more h _ ih => exact .more (by simp only [handler,h]) (ih tail)

variable {Q : Type} (service : Handler WidthRequest Q) (value : PreparationWidthField → ℕ → ℕ)
    (live k : ℕ) (exactWidths : service.Realizes (specifiedAnswer value k))

include exactWidths

private theorem measure (f : PreparationWidthField) (r : ℕ) (fit : r ≤ k) :
    CallRuns service.step (service.start (f,r)) (transferPrefix value f r) :=
  exactWidths _ _ (ite_eq_left fit)

private theorem count_runs (r : ℕ) (fit : r < k) :
    CallRuns (handler service live k).step (.ready (.countBefore r)) (value .fresh r) := by
  apply after_query service live k (s := .countBefore r) rfl (measure service value k exactWidths .fresh r fit.le)
  apply after_query service live k (s := .countAfter r (transferPrefix value .fresh r)) rfl
    (measure service value k exactWidths .fresh (r+1) fit)
  change CallRuns (handler service live k).step (.ready (.done (transferPrefix value .fresh (r+1)-transferPrefix value .fresh r))) _
  rw [transferPrefix_step,Nat.add_sub_cancel_left]
  exact .ret rfl

private theorem source_runs (r i : ℕ) (fit : r < k) :
    CallRuns (handler service live k).step (.ready (.sourceBefore r i))
      (live+transferPrefix value .declared r+value .exteriorOld r+i) := by
  apply after_query service live k (s := .sourceBefore r i) rfl
    (measure service value k exactWidths .exteriorOld r fit.le)
  apply after_query service live k (s := .sourceAfter r i (transferPrefix value .exteriorOld r)) rfl
    (measure service value k exactWidths .exteriorOld (r+1) fit)
  change CallRuns (handler service live k).step (.ready (.sourceDeclared r i
    (transferPrefix value .exteriorOld (r+1)-transferPrefix value .exteriorOld r))) _
  rw [transferPrefix_step,Nat.add_sub_cancel_left]
  exact after_query service live k (s := .sourceDeclared r i (value .exteriorOld r)) rfl
    (measure service value k exactWidths .declared r fit.le) (.ret rfl)

private theorem destination_runs (r i : ℕ) (fit : r < k) :
    CallRuns (handler service live k).step (.ready (.destinationDeclared r i))
      (live+transferPrefix value .declared k+transferPrefix value .fresh r+i) := by
  apply after_query service live k (s := .destinationDeclared r i) rfl
    (measure service value k exactWidths .declared k le_rfl)
  exact after_query service live k (s := .destinationFresh r i (live+transferPrefix value .declared k)) rfl
    (measure service value k exactWidths .fresh r fit.le) (.ret rfl)

omit exactWidths

theorem transferClockBlock_legal (c r : ℕ) {g : GateCode}
    (mem : g ∈ transferClockBlock value live k c r) : Legal g := by
  obtain ⟨⟨src,dst⟩,_,rfl⟩ := List.mem_map.mp mem
  by_cases back : c = 1 <;> simp only [back,decide_true,decide_false,ite_true]
  all_goals exact Or.inr ⟨_,_,rfl⟩


private theorem transferClockBlock_length (c r : ℕ) :
    (transferClockBlock value live k c r).length = value .fresh r := by
  simp [transferClockBlock,transferWireRow,transferCodePairs]

private theorem transferClockBlock_get (c r i : ℕ) (fit : i < value .fresh r) :
    (transferClockBlock value live k c r)[i]? =
      let src := live+transferPrefix value .declared r+value .exteriorOld r+i
      let dst := live+transferPrefix value .declared k+transferPrefix value .fresh r+i
      some (if c = 1 then GateCode.cnot dst src else GateCode.cnot src dst) := by
  simp [transferClockBlock,transferWireRow,transferCodePairs,List.getElem?_map,List.getElem?_range fit]

include exactWidths

/-- An actual prefix scanner answers every admissible scalar request on the
three transfer rows. No bank or gate list is supplied as input. -/
theorem handler_realizes : (handler service live k).Realizes (answer value live k) := by
  intro req a eq
  have ok : admitted k req := by by_contra no; simp [answer,no] at eq
  rw [answer,ite_eq_left ok] at eq
  cases req with
  | width => contradiction
  | gateCount c r =>
    change c < 3 ∧ r < k at ok
    change some (transferClockBlock value live k c r).length = some a at eq
    rw [transferClockBlock_length,Option.some.injEq] at eq
    subst a
    exact count_runs service value live k exactWidths r ok.2
  | opcode c r i =>
    change c < 3 ∧ r < k at ok
    by_cases fit : i < value .fresh r
    · rw [RuntimeEntryOverlay.answer,transferClockBlock_get value live k c r i fit] at eq
      by_cases back : c = 1 <;> simp only [back,ite_true,ite_false,Option.bind_some,gateOpcode,Option.some.injEq] at eq
      all_goals subst a; exact .ret rfl
    · have off : (transferClockBlock value live k c r)[i]? = none :=
        List.getElem?_eq_none (by rw [transferClockBlock_length]; omega)
      simp [RuntimeEntryOverlay.answer,off] at eq
  | first c r i =>
    change c < 3 ∧ r < k at ok
    by_cases fit : i < value .fresh r
    · rw [RuntimeEntryOverlay.answer,transferClockBlock_get value live k c r i fit] at eq
      by_cases back : c = 1
      · simp only [back,ite_true,Option.bind_some,gateFirst,Option.some.injEq] at eq
        subst a
        simp only [handler,start,back,ite_true]
        exact destination_runs service value live k exactWidths r i ok.2
      · simp only [back,ite_false,Option.bind_some,gateFirst,Option.some.injEq] at eq
        subst a
        simp only [handler,start,back,ite_false]
        exact source_runs service value live k exactWidths r i ok.2
    · have off : (transferClockBlock value live k c r)[i]? = none :=
        List.getElem?_eq_none (by rw [transferClockBlock_length]; omega)
      simp [RuntimeEntryOverlay.answer,off] at eq
  | second c r i =>
    change c < 3 ∧ r < k at ok
    by_cases fit : i < value .fresh r
    · rw [RuntimeEntryOverlay.answer,transferClockBlock_get value live k c r i fit] at eq
      by_cases back : c = 1
      · simp only [back,ite_true,Option.bind_some,gateSecond,Option.some.injEq] at eq
        subst a
        simp only [handler,start,back,ite_true]
        exact source_runs service value live k exactWidths r i ok.2
      · simp only [back,ite_false,Option.bind_some,gateSecond,Option.some.injEq] at eq
        subst a
        simp only [handler,start,back,ite_false]
        exact destination_runs service value live k exactWidths r i ok.2
    · have off : (transferClockBlock value live k c r)[i]? = none :=
        List.getElem?_eq_none (by rw [transferClockBlock_length]; omega)
      simp [RuntimeEntryOverlay.answer,off] at eq

omit exactWidths

/-- The production transfer scalars use the padded observers on the original
read-only source. The chosen family length is an arithmetic runtime parameter. -/
theorem sourceHandler_realizes (C E j : ℕ) (root : Input) (k : ℕ) (fit : k ≤ j+1)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    let live := logicalWidthQuery.eval root 0
    (handler (widthHandler C E j root) live k).Realizes (answer (ordinaryTransferValue root) live k) := by
  intro live
  apply handler_realizes
  intro r a eq
  have range : r.2 ≤ k := by
    by_contra outside
    simp [specifiedAnswer,outside] at eq
  have correct : widthAnswer j root r = some a := by
    simpa only [specifiedAnswer,widthAnswer,range,range.trans fit,ite_true,transferPrefix,ordinaryTransferValue]
      using eq
  exact widthHandler_realizes C E j root fits r a correct

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeTransfer
