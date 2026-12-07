module

public import DepthReduction.Uniform.TerminalMergeExitAxisRead
public import DepthReduction.Uniform.TerminalMergeRuntimeAddress
public import DepthReduction.Uniform.TerminalMergeRuntimeExitControl

/-! # Locate source-derived correction axes in the global exit order -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.GlobalExitAxis

open TransferExecutor

inductive Request where
  | count
  | field (axis : ℕ) (which : ExitAxisField)

inductive Control where
  | count (rounds total : ℕ)
  | locate (rounds axis : ℕ) (which : ExitAxisField)
  | read (round axis : ℕ) (which : ExitAxisField)
  | route (round port : ℕ)
  | done (value : ℕ)

/-- Numeric fields saved by the outer caller. Finite control tags and the
request kind do not enter this list. -/
def Control.words : Control → List ℕ
  | .count r v | .locate r v _ | .read r v _ | .route r v => [r,v]
  | .done v => [v]

theorem Control.words_length_le (c : Control) : c.words.length ≤ 2 := by
  cases c <;> simp [Control.words]

inductive State (A L : Type) where
  | ready (control : Control)
  | local (control : Control) (reader : L)
  | address (reader : A)

def start : Request → ℕ → Control
  | .count, k => .count k 0
  | .field pos f, k => .locate k pos f

def resume : Control → ℕ → Control
  | .count (r+1) total, n => .count r (total+n)
  | .locate (r+1) axis f, n => if axis < n then .read r axis f else .locate r (axis-n) f
  | .read _ _ .opcode, v => .done v
  | .read r _ _, v => .route r v
  | c, _ => c

/-- Count or skip whole blocks, then read one local axis. The local reader
is discarded before the global address reader starts. -/
def handler {A L R : Type} (address : Handler RuntimeAddress.Request A)
    (localRead : Handler R L) (count : ℕ → R) (field : ℕ → ℕ → ExitAxisField → R) (k : ℕ) :
    Handler Request (State A L) where
  start req := .ready (start req k)
  step
    | .ready (.count 0 total) => .return total
    | .ready (.locate 0 _ _) => .stuck
    | .ready (c@(.count (r+1) _)) | .ready (c@(.locate (r+1) _ _)) =>
      .continue (.local c (localRead.start (count r)))
    | .ready (c@(.read r axis f)) => .continue (.local c (localRead.start (field r axis f)))
    | .ready (.route r p) => .continue (.address (address.start (.port k r p)))
    | .ready (.done v) => .return v
    | .local c reader =>
      match localRead.step reader with
      | .return v => .continue (.ready (resume c v))
      | .continue next => .continue (.local c next)
      | .stuck => .stuck
    | .address reader => RuntimeAddress.liftCall State.address (address.step reader)

def answer (rows : ℕ → List ExitAxisCode) (k : ℕ) : Request → Option ℕ
  | .count => some (RuntimeExit.blocks rows k).length
  | .field i f => ((RuntimeExit.blocks rows k)[i]?).map f.value

section Exact

variable {A L R : Type} (address : Handler RuntimeAddress.Request A)
    (localRead : Handler R L) (count : ℕ → R) (field : ℕ → ℕ → ExitAxisField → R) (k : ℕ)

local notation "runner" => handler address localRead count field k

private theorem runLocal (c : Control) {r : L} {v out : ℕ}
    (read : CallRuns localRead.step r v) (tail : CallRuns (runner).step (.ready (resume c v)) out) :
    CallRuns (runner).step (.local c r) out := by
  induction read with
  | ret h => exact .more (by simp only [handler,h]) tail
  | more h _ ih => exact .more (by simp only [handler,h]) (ih tail)

private theorem runAddress {r : A} {v : ℕ} (read : CallRuns address.step r v) :
    CallRuns (runner).step (.address r) v := by
  induction read with
  | ret h => exact .ret (by simp only [handler,h,RuntimeAddress.liftCall])
  | more h _ tail => exact .more (by simp only [handler,h,RuntimeAddress.liftCall]) tail

variable (rows : ℕ → List ExitAxisCode)
    (counts : ∀ r < k, CallRuns localRead.step (localRead.start (count r)) (rows r).length)

include counts in
private theorem countLoop (r : ℕ) (hr : r ≤ k) (total : ℕ) :
    CallRuns (runner).step (.ready (.count r total)) (total + (RuntimeExit.blocks rows r).length) := by
  induction r generalizing total with
  | zero => exact .ret (by simp [RuntimeExit.blocks,handler])
  | succ r ih =>
    have fit : r < k := by omega
    refine .more rfl (runLocal address localRead count field k (.count (r+1) total) (counts r fit) ?_)
    simpa only [resume,RuntimeExit.blocks,List.length_append,Nat.add_assoc] using ih (by omega) (total+(rows r).length)

include counts in
theorem handler_count_exact :
    CallRuns (runner).step ((runner).start .count) (RuntimeExit.blocks rows k).length := by
  simpa only [handler,start,Nat.zero_add] using countLoop address localRead count field k rows counts k (Nat.le_refl _) 0

/-- The selected local field uses the same source reader as the counts.
Only wire fields require a subsequent global port lookup. -/
def LocalFieldRuns (r j : ℕ) (f : ExitAxisField) (value : ℕ) : Prop :=
  match f with
  | .opcode => CallRuns localRead.step (localRead.start (field r j f)) value
  | .control | .target => ∃ localPort,
    CallRuns localRead.step (localRead.start (field r j f)) localPort ∧
      CallRuns address.step (address.start (.port k r localPort)) value

private theorem finishAxis (r j : ℕ) (f : ExitAxisField) (value : ℕ)
    (read : LocalFieldRuns address localRead field k r j f value) :
    CallRuns (runner).step (.ready (.read r j f)) value := by
  cases f with
  | opcode => exact .more rfl (runLocal address localRead count field k (.read r j .opcode) read (.ret rfl))
  | control | target =>
    obtain ⟨_,fieldRead,portRead⟩ := read
    exact .more rfl (runLocal address localRead count field k (.read r j _) fieldRead
      (.more rfl (runAddress address localRead count field k portRead)))

include counts in
private theorem locateLoop (r : ℕ) (hr : r ≤ k) (f : ExitAxisField)
    (fields : ∀ r < k, ∀ j (fit : j < (rows r).length),
      LocalFieldRuns address localRead field k r j f (f.value (rows r)[j]))
    (j : ℕ) (fit : j < (RuntimeExit.blocks rows r).length) :
    CallRuns (runner).step (.ready (.locate r j f)) (f.value (RuntimeExit.blocks rows r)[j]) := by
  induction r generalizing j with
  | zero => simp [RuntimeExit.blocks] at fit
  | succ r ih =>
    have here : r < k := by omega
    refine .more rfl (runLocal address localRead count field k (.locate (r+1) j f) (counts r here) ?_)
    by_cases inside : j < (rows r).length
    · simpa only [resume,ite_eq_left inside,RuntimeExit.blocks,List.getElem_append_left inside] using
        finishAxis address localRead count field k r j f _ (fields r here j inside)
    · have length : (RuntimeExit.blocks rows (r+1)).length =
          (rows r).length + (RuntimeExit.blocks rows r).length := by rw [RuntimeExit.blocks, List.length_append]
      have smaller : j-(rows r).length < (RuntimeExit.blocks rows r).length := by omega
      simpa only [resume,ite_eq_right inside,RuntimeExit.blocks,List.getElem_append_right (Nat.le_of_not_gt inside)] using
        ih (by omega) (j-(rows r).length) smaller

include counts in
theorem handler_field_exact (j : Fin (RuntimeExit.blocks rows k).length) (f : ExitAxisField)
    (fields : ∀ r < k, ∀ a (fit : a < (rows r).length),
      LocalFieldRuns address localRead field k r a f (f.value (rows r)[a])) :
    CallRuns (runner).step ((runner).start (.field j.val f)) (f.value (RuntimeExit.blocks rows k)[j.val]) :=
  locateLoop address localRead count field k rows counts k (Nat.le_refl _) f fields j.val j.isLt

include counts in
theorem handler_realizes
    (fields : ∀ r < k, ∀ a (fit : a < (rows r).length), ∀ f,
      LocalFieldRuns address localRead field k r a f (f.value (rows r)[a])) :
    (runner).Realizes (answer rows k) := by
  intro req v exact_
  cases req with
  | count =>
    have eq := Option.some.inj exact_
    exact eq ▸ handler_count_exact address localRead count field k rows counts
  | field pos f =>
    cases get : (RuntimeExit.blocks rows k)[pos]? with
    | none => simp [answer,get] at exact_
    | some a =>
      obtain ⟨fit,rfl⟩ := List.getElem?_eq_some_iff.mp get
      have eq : f.value (RuntimeExit.blocks rows k)[pos] = v := by
        simpa [answer,get] using exact_
      exact eq ▸ handler_field_exact address localRead count field k rows counts ⟨pos,fit⟩ f
        (fun r hr j fit => fields r hr j fit f)

end Exact

end DepthReduction.Uniform.TerminalMergeReceiver.GlobalExitAxis
