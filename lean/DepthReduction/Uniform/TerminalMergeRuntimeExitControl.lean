module

public import DepthReduction.Uniform.TerminalMergeOverlayControl

/-! # Write the variably deep exits in deepest-to-outer order -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeExit

open CircuitCode TransferExecutor

inductive Request where
  | width
  | clocks (round : ℕ)
  | gates (round clock : ℕ)
  | opcode (round clock gate : ℕ)
  | first (round clock gate : ℕ)
  | second (round clock gate : ℕ)

def Request.round : Request → Option ℕ
  | .width => none
  | .clocks r | .gates r _ | .opcode r _ _ | .first r _ _ | .second r _ _ => some r

inductive Control where
  | start
  | header (width : ℕ)
  | measure (rounds total : ℕ)
  | measureReply (rounds total : ℕ)
  | round (rounds : ℕ)
  | roundReply (round : ℕ)
  | clock (round clock remaining : ℕ)
  | clockReply (round clock remaining : ℕ)
  | rowHeader (round clock remaining gates : ℕ)
  | gate (round clock remaining index left : ℕ)
  | tagReply (round clock remaining index left : ℕ)
  | tag (round clock remaining index left opcode : ℕ)
  | firstReply (round clock remaining index left opcode : ℕ)
  | first (round clock remaining index left opcode port : ℕ)
  | secondReply (round clock remaining index left : ℕ)
  | second (round clock remaining index left port : ℕ)

def resume : Control → ℕ → Control
  | .start, w => .header w
  | .measureReply r n, c => .measure r (n+c)
  | .roundReply r, n => .clock r 0 n
  | .clockReply r c rem, n => .rowHeader r c rem n
  | .tagReply r c rem g left, tag => .tag r c rem g left tag
  | .firstReply r c rem g left tag, port => .first r c rem g left tag port
  | .secondReply r c rem g left, port => .second r c rem g left port
  | s, _ => s

def step (k : ℕ) : Control → Instruction Control Request
  | .start => .ask .width .start
  | .header w => .writeNat w (.measure k 0)
  | .measure 0 n => .writeNat n (.round k)
  | .measure (r+1) n => .ask (.clocks r) (.measureReply r n)
  | .round 0 => .done
  | .round (r+1) => .ask (.clocks r) (.roundReply r)
  | .clock r _ 0 => .continue (.round r)
  | .clock r c (rem+1) => .ask (.gates r c) (.clockReply r c rem)
  | .rowHeader r c rem n => .writeNat n (.gate r c rem 0 n)
  | .gate r c rem _ 0 => .continue (.clock r (c+1) rem)
  | .gate r c rem g (left+1) => .ask (.opcode r c g) (.tagReply r c rem g left)
  | .tag r c rem g left tag => .writeNat tag (.firstReply r c rem g left tag)
  | .firstReply r c rem g left tag => .ask (.first r c g) (.firstReply r c rem g left tag)
  | .first r c rem g left tag port =>
      .writeNat port (if tag = 3 then .secondReply r c rem g left else .gate r c rem (g+1) left)
  | .secondReply r c rem g left => .ask (.second r c g) (.secondReply r c rem g left)
  | .second r c rem g left port => .writeNat port (.gate r c rem (g+1) left)
  | _ => .done

def answer (width : ℕ) (rows : ℕ → List (List GateCode)) : Request → Option ℕ
  | .width => some width
  | .clocks r => some (rows r).length
  | .gates r c => (rows r)[c]?.map List.length
  | .opcode r c g => (rows r)[c]?.bind fun xs => xs[g]?.bind RuntimeEntryOverlay.gateOpcode
  | .first r c g => (rows r)[c]?.bind fun xs => xs[g]?.bind RuntimeEntryOverlay.gateFirst
  | .second r c g => (rows r)[c]?.bind fun xs => xs[g]?.bind RuntimeEntryOverlay.gateSecond

def boundedAnswer (width k : ℕ) (rows : ℕ → List (List GateCode)) (req : Request) : Option ℕ :=
  if req.round.all (· < k) then answer width rows req else none

/-- Concatenate whole blocks without transposing their local clock order. -/
def blocks (rows : ℕ → List α) : ℕ → List α
  | 0 => []
  | r+1 => rows r ++ blocks rows r

theorem blocks_eq_reverse_range (rows : ℕ → List α) (k : ℕ) :
    blocks rows k = (List.range k).reverse.flatMap rows := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blocks, List.range_succ, List.reverse_append, ← ih]

section Serialization

variable (width k : ℕ) (rows : ℕ → List (List GateCode))
local notation "Trace" => SourceRuns (step k) resume (boundedAnswer width k rows)

private theorem gates_exact (r c rem : ℕ) (hr : r < k)
    {row : List GateCode} (hc : (rows r)[c]? = some row)
    (legal : ∀ g ∈ row, RuntimeEntryOverlay.Legal g)
    {tail : List Bool} (next : Trace (.clock r (c+1) rem) tail) (g n : ℕ)
    (hn : row.length-g = n) :
    Trace (.gate r c rem g n) ((row.drop g).flatMap putGate ++ tail) := by
  induction n generalizing g with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega), List.flatMap_nil, List.nil_append]
    exact .continue rfl next
  | succ n ih =>
    have fit : g < row.length := by omega
    have get : row[g]? = some row[g] := List.getElem?_eq_getElem fit
    have drop : row.drop g = row[g] :: row.drop (g+1) := List.cons_getElem_drop_succ.symm
    rw [drop, List.flatMap_cons, List.append_assoc]
    obtain ⟨q,h⟩ | ⟨q,t,h⟩ := legal _ (List.getElem_mem fit)
    · rw [h, putGate, List.append_assoc]
      apply SourceRuns.ask (step := step k) (resume := resume) (next := Control.tagReply r c rem g n) rfl
        (show boundedAnswer width k rows (.opcode r c g) = some 0 by
          simp [boundedAnswer, Request.round, hr, answer, hc, get, h, RuntimeEntryOverlay.gateOpcode])
      apply SourceRuns.writeNat (step := step k) rfl
      apply SourceRuns.ask (step := step k) (resume := resume) rfl
        (show boundedAnswer width k rows (.first r c g) = some q by
          simp [boundedAnswer, Request.round, hr, answer, hc, get, h, RuntimeEntryOverlay.gateFirst])
      apply SourceRuns.writeNat (step := step k) rfl
      exact ih (g+1) (by omega)
    · rw [h, putGate, List.append_assoc, List.append_assoc]
      apply SourceRuns.ask (step := step k) (resume := resume) (next := Control.tagReply r c rem g n) rfl
        (show boundedAnswer width k rows (.opcode r c g) = some 3 by
          simp [boundedAnswer, Request.round, hr, answer, hc, get, h, RuntimeEntryOverlay.gateOpcode])
      apply SourceRuns.writeNat (step := step k) rfl
      apply SourceRuns.ask (step := step k) (resume := resume) rfl
        (show boundedAnswer width k rows (.first r c g) = some q by
          simp [boundedAnswer, Request.round, hr, answer, hc, get, h, RuntimeEntryOverlay.gateFirst])
      apply SourceRuns.writeNat (step := step k) rfl
      apply SourceRuns.ask (step := step k) (resume := resume) rfl
        (show boundedAnswer width k rows (.second r c g) = some t by
          simp [boundedAnswer, Request.round, hr, answer, hc, get, h, RuntimeEntryOverlay.gateSecond])
      apply SourceRuns.writeNat (step := step k) rfl
      exact ih (g+1) (by omega)

private theorem clocks_exact (r : ℕ) (hr : r < k)
    (legal : ∀ row ∈ rows r, ∀ g ∈ row, RuntimeEntryOverlay.Legal g)
    {tail : List Bool} (next : Trace (.round r) tail) (c n : ℕ)
    (hn : (rows r).length-c = n) :
    Trace (.clock r c n) (((rows r).drop c).flatMap (putList putGate) ++ tail) := by
  induction n generalizing c with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega), List.flatMap_nil, List.nil_append]
    exact .continue rfl next
  | succ n ih =>
    have fit : c < (rows r).length := by omega
    let row := (rows r)[c]
    have get : (rows r)[c]? = some row := List.getElem?_eq_getElem fit
    have drop : (rows r).drop c = row :: (rows r).drop (c+1) := List.cons_getElem_drop_succ.symm
    rw [drop, List.flatMap_cons, List.append_assoc, putList, List.append_assoc]
    apply SourceRuns.ask (step := step k) (resume := resume) (next := Control.clockReply r c n) rfl
      (show boundedAnswer width k rows (.gates r c) = some row.length by
        simp [boundedAnswer, Request.round, hr, answer, get])
    apply SourceRuns.writeNat (step := step k) rfl
    simpa only [List.drop_zero] using gates_exact width k rows r c n hr get
      (legal row (List.getElem_mem fit)) (ih (c+1) (by omega)) 0 row.length (Nat.sub_zero _)

private theorem rounds_exact (legal : ∀ r < k, ∀ row ∈ rows r, ∀ g ∈ row, RuntimeEntryOverlay.Legal g)
    (r : ℕ) (hr : r ≤ k) :
    Trace (.round r) ((blocks rows r).flatMap (putList putGate)) := by
  induction r with
  | zero => exact .done rfl
  | succ r ih =>
    have fit : r < k := by omega
    rw [blocks, List.flatMap_append]
    apply SourceRuns.ask (step := step k) (resume := resume) (next := Control.roundReply r) rfl
      (show boundedAnswer width k rows (.clocks r) = some (rows r).length by
        simp [boundedAnswer, Request.round, fit, answer])
    simpa only [resume, List.drop_zero] using clocks_exact width k rows r fit (legal r fit)
      (ih (by omega)) 0 (rows r).length (Nat.sub_zero _)

private theorem measure_exact (r : ℕ) (hr : r ≤ k) (total : ℕ) {tail : List Bool} :
    (Trace (.round k) tail) →
    Trace (.measure r total) (putNat (total + (blocks rows r).length) ++ tail) := by
  intro next
  induction r generalizing total with
  | zero => simpa only [blocks, List.length_nil, Nat.add_zero] using
      (SourceRuns.writeNat (step := step k) (s := Control.measure 0 total) rfl next)
  | succ r ih =>
    have fit : r < k := by omega
    apply SourceRuns.ask (step := step k) (resume := resume) (next := Control.measureReply r total) rfl
      (show boundedAnswer width k rows (.clocks r) = some (rows r).length by
        simp [boundedAnswer, Request.round, fit, answer])
    simpa only [resume, blocks, List.length_append, Nat.add_assoc] using
      ih (by omega) (total+(rows r).length)

theorem control_exact
    (legal : ∀ r < k, ∀ row ∈ rows r, ∀ g ∈ row, RuntimeEntryOverlay.Legal g) :
    Trace .start (CircuitCode.mk width (blocks rows k)).bits := by
  change Trace .start (putNat width ++ putList (putList putGate) (blocks rows k))
  apply SourceRuns.ask (step := step k) (resume := resume) (next := Control.start) rfl
    (show boundedAnswer width k rows .width = some width from rfl)
  apply SourceRuns.writeNat (step := step k) rfl
  simpa only [Nat.zero_add, putList] using measure_exact width k rows k le_rfl 0 (rounds_exact width k rows legal k le_rfl)

end Serialization

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeExit
