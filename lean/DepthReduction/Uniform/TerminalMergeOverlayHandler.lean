module

public import DepthReduction.Uniform.TerminalMergeRuntimeAddress
public import DepthReduction.Uniform.TerminalMergeRuntimeTransfer

/-! # Dispatch six-clock emission to the live scalar reader -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeEntryOverlay

open TransferExecutor

inductive LocalResult where
  | scalar
  | wire (round : ℕ)

inductive ReadState (A T L : Type) where
  | address (read : A)
  | transfer (read : T)
  | entry (result : LocalResult) (read : L)

/-- Only the current scalar computation is live. A wire answer from the
local scanner discards that scanner before opening the address reader. -/
def sourceHandler {A T L R : Type} (address : Handler RuntimeAddress.Request A)
    (transfer : Handler Request T) (localRead : Handler R L)
    (count : ℕ → ℕ → R) (field : ℕ → ℕ → ℕ → ℕ → R) (k : ℕ) :
    Handler Request (ReadState A T L) where
  start req := match req with
    | .width => .address (address.start (.width k))
    | .gateCount c r => if c < 3 then .transfer (transfer.start req)
        else .entry .scalar (localRead.start (count r (c-3)))
    | .opcode c r g => if c < 3 then .transfer (transfer.start req)
        else .entry .scalar (localRead.start (field r (c-3) g 0))
    | .first c r g => if c < 3 then .transfer (transfer.start req)
        else .entry (.wire r) (localRead.start (field r (c-3) g 1))
    | .second c r g => if c < 3 then .transfer (transfer.start req)
        else .entry (.wire r) (localRead.start (field r (c-3) g 2))
  step
    | .address a =>
      match address.step a with
      | .return v => .return v
      | .continue a' => .continue (.address a')
      | .stuck => .stuck
    | .transfer t =>
      match transfer.step t with
      | .return v => .return v
      | .continue t' => .continue (.transfer t')
      | .stuck => .stuck
    | .entry result l =>
      match localRead.step l with
      | .return v =>
        match result with
        | .scalar => .return v
        | .wire r => .continue (.address (address.start (.port k r v)))
      | .continue l' => .continue (.entry result l')
      | .stuck => .stuck

private theorem forward {Q S : Type} (stepA : Q → Call Q) (stepB : S → Call S)
    (tag : Q → S) (ready : ∀ q v, stepA q = .return v → stepB (tag q) = .return v)
    (advance : ∀ q r, stepA q = .continue r → stepB (tag q) = .continue (tag r))
    {q : Q} {v : ℕ} (runs : CallRuns stepA q v) : CallRuns stepB (tag q) v := by
  induction runs with
  | ret h => exact .ret (ready _ _ h)
  | more h _ tail => exact .more (advance _ _ h) tail

section Handler

variable {A T L R : Type} (address : Handler RuntimeAddress.Request A)
    (transfer : Handler Request T) (localRead : Handler R L)
    (count : ℕ → ℕ → R) (field : ℕ → ℕ → ℕ → ℕ → R) (k : ℕ)

local notation "runner" => sourceHandler address transfer localRead count field k

theorem sourceHandler_address {req : RuntimeAddress.Request} {v : ℕ}
    (exact_ : CallRuns address.step (address.start req) v) :
    CallRuns (runner).step (.address (address.start req)) v :=
  forward address.step (runner).step ReadState.address
    (by intro a v h; simp only [sourceHandler,h])
    (by intro a b h; simp only [sourceHandler,h]) exact_

theorem sourceHandler_transfer {req : Request} {v : ℕ}
    (exact_ : CallRuns transfer.step (transfer.start req) v) :
    CallRuns (runner).step (.transfer (transfer.start req)) v :=
  forward transfer.step (runner).step ReadState.transfer
    (by intro a v h; simp only [sourceHandler,h])
    (by intro a b h; simp only [sourceHandler,h]) exact_

theorem sourceHandler_scalar {req : R} {v : ℕ}
    (exact_ : CallRuns localRead.step (localRead.start req) v) :
    CallRuns (runner).step (.entry .scalar (localRead.start req)) v :=
  forward localRead.step (runner).step (ReadState.entry .scalar)
    (by intro a v h; simp only [sourceHandler,h])
    (by intro a b h; simp only [sourceHandler,h]) exact_

theorem sourceHandler_wire (round : ℕ) {req : R} {localPort globalPort : ℕ}
    (read : CallRuns localRead.step (localRead.start req) localPort)
    (routed : CallRuns address.step (address.start (.port k round localPort)) globalPort) :
    CallRuns (runner).step (.entry (.wire round) (localRead.start req)) globalPort := by
  have rest := sourceHandler_address address transfer localRead count field k routed
  generalize localRead.start req = initial at read ⊢
  induction read with
  | ret h => exact .more (by simp only [sourceHandler,h]) rest
  | more h _ tail => exact .more (by simp only [sourceHandler,h]) (tail routed rest)

end Handler

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeEntryOverlay
