module

public import DepthReduction.Uniform.TerminalMergeCallerIndex
public import DepthReduction.Uniform.TerminalMergePaddedDriver

/-! # The padded measure and write driver uses a fixed caller target -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open MergeViewDriver
open VirtualOperand (Registers)

set_option backward.isDefEq.respectTransparency false

variable {slots cap : ℕ}

def GoodAt (j : ℕ) (target : MergeVertex j) (s : MergeViewDriver.State slots cap (2*j+2)) : Prop :=
  GraphState j s ∧ s.stack.topVertex = target

def phasePending {stages : ℕ} : Padded.Phase slots cap stages → MergeViewDriver.State slots cap stages
  | .measure s => s
  | .write _ w => w.pending

def phaseNext {stages : ℕ} : Padded.Event slots cap stages → Option (Padded.Phase slots cap stages)
  | .next s => some s
  | .finish => none
  | .emit _ tail => tail

def writerNext {stages : ℕ} : WriteEvent slots cap stages → Option (Writer slots cap stages)
  | .continue s => some s
  | .emit _ tail => tail

def PaddedGoodAt (j : ℕ) (target : MergeVertex j) (p : Padded.Phase slots cap (2*j+2)) : Prop :=
  GoodAt j target (phasePending p)

private theorem goodAt_step (j : ℕ) (target : MergeVertex j) (plan : Plan slots cap (2*j+2))
    (view : plan.input = compilerGraphView j) (enough : 2 ≤ cap) (root : Input) (cache : Cache (2*j+2) cap)
    {s t : MergeViewDriver.State slots cap (2*j+2)} (alive : GoodAt j target s)
    (transition : step plan enough root cache s = some t) : GoodAt j target t :=
  ⟨graphState_step_of_view j plan view enough root cache alive.1 transition,
    (callerTop_step plan enough root cache transition).trans alive.2⟩

private theorem writer_initial_good (j : ℕ) (enough : 2 ≤ cap) (target : MergeVertex j) (cache : Cache (2*j+2) cap)
    (w : Writer slots cap (2*j+2)) (h : Writer.initial enough target cache = some w) : GoodAt j target w.pending := by
  unfold Writer.initial at h
  split at h
  · contradiction
  · cases h
    exact ⟨trivial,rfl⟩

private theorem writer_next_good (j : ℕ) (target : MergeVertex j) (plan : Plan slots cap (2*j+2))
    (view : plan.input = compilerGraphView j) (enough : 2 ≤ cap) (root : Input) (cache : Cache (2*j+2) cap)
    {s t : Writer slots cap (2*j+2)} {event : WriteEvent slots cap (2*j+2)} (alive : GoodAt j target s.pending)
    (h : Writer.next plan enough root cache target s = some event) (follow : writerNext event = some t) :
    GoodAt j target t.pending := by
  cases step' : step plan enough root cache s.pending with
  | some next =>
    simp only [Writer.next,step',Option.some.injEq] at h
    subst event
    cases follow
    exact goodAt_step j target plan view enough root cache alive step'
  | none =>
    rcases s with ⟨offset,pending⟩
    simp only [Writer.next,step'] at h
    split at h
    · split at h
      · injection h with h
        subst event
        cases follow
        exact ⟨trivial,rfl⟩
      · injection h with h
        subst event
        contradiction
    · contradiction

theorem paddedInitial_good (j : ℕ) (target : MergeVertex j) :
    PaddedGoodAt (slots := slots) (cap := cap) j target (Padded.initial target) := ⟨trivial,rfl⟩

/-- Partially emitted output and the initial length measurement both use
exactly the same adjacent-or-reflected caller relation and fixed target. -/
theorem paddedTick_good (j : ℕ) (target : MergeVertex j) (plan : Plan slots cap (2*j+2))
    (view : plan.input = compilerGraphView j) (enough : 2 ≤ cap) (root : Input) (padding : Fin cap)
    {s t : Padded.Phase slots cap (2*j+2)} {event : Padded.Event slots cap (2*j+2)} (alive : PaddedGoodAt j target s)
    (h : Padded.tick plan enough root padding target s = some event) (follow : phaseNext event = some t) :
    PaddedGoodAt j target t := by
  cases s with
  | measure pending =>
    cases step' : step plan enough root (fun _ => padding) pending with
    | some next =>
      simp only [Padded.tick,step',Option.some.injEq] at h
      subst event
      cases follow
      exact goodAt_step j target plan view enough root _ alive step'
    | none =>
      simp only [Padded.tick,step'] at h
      split at h
      · rename_i v len
        split at h
        · injection h with h
          subst event
          contradiction
        · rename_i writer started
          injection h with h
          subst event
          cases follow
          exact writer_initial_good j enough target _ writer started
      · contradiction
  | write len pending =>
    cases write' : Writer.next plan enough root (Padded.lengths padding len target) target pending with
    | none => simp [Padded.tick,write'] at h
    | some result =>
      cases result with
      | «continue» next =>
        simp only [Padded.tick,write',Option.some.injEq] at h
        subst event
        cases follow
        exact writer_next_good j target plan view enough root _ alive write' rfl
      | emit bit tail =>
        simp only [Padded.tick,write',Option.some.injEq] at h
        subst event
        cases tail with
        | none => contradiction
        | some next =>
          cases follow
          exact writer_next_good j target plan view enough root _ alive write' rfl

/-- A live path in the actual padded driver. The proof trace is not
stored in the packet and may cross measure-to-write or emit any bit. -/
inductive PaddedReach {stages : ℕ} (tick : Padded.Phase slots cap stages → Option (Padded.Event slots cap stages)) :
    Padded.Phase slots cap stages → Padded.Phase slots cap stages → Prop where
  | same (s) : PaddedReach tick s s
  | more {a b c event} : tick a = some event → phaseNext event = some b → PaddedReach tick b c → PaddedReach tick a c

theorem paddedReach_good (j : ℕ) (target : MergeVertex j) (plan : Plan slots cap (2*j+2))
    (view : plan.input = compilerGraphView j) (enough : 2 ≤ cap) (root : Input) (padding : Fin cap)
    {s : Padded.Phase slots cap (2*j+2)}
    (trace : PaddedReach (Padded.tick plan enough root padding target) (Padded.initial target) s) :
    PaddedGoodAt j target s := by
  have transfer {a b} (run : PaddedReach (Padded.tick plan enough root padding target) a b)
      (alive : PaddedGoodAt j target a) : PaddedGoodAt j target b := by
    induction run with
    | same => exact alive
    | more h next _ ih => exact ih (paddedTick_good j target plan view enough root padding alive h next)
  exact transfer trace (paddedInitial_good j target)

/-- Neither phase needs an array of caller IDs or even a return marker.
The current vertex, retained depth and fixed target determine every live
return ordinal. -/
theorem paddedReach_caller_exact (j : ℕ) (target : MergeVertex j) (plan : Plan slots cap (2*j+2))
    (view : plan.input = compilerGraphView j) (enough : 2 ≤ cap) (root : Input) (padding : Fin cap)
    {s : Padded.Phase slots cap (2*j+2)}
    (trace : PaddedReach (Padded.tick plan enough root padding target) (Padded.initial target) s)
    (i : ℕ) (live : i < (phasePending s).stack.list.length) :
    returnOrdinal j (phasePending s).vertex.val
      (returnMarkerFromTop j (phasePending s).vertex.val (phasePending s).stack.depth target.val) i =
      ((phasePending s).stack.list[i]).1.val := by
  obtain ⟨valid,top⟩ := paddedReach_good j target plan view enough root padding trace
  exact fixedTargetCaller_exact j (phasePending s).stack valid top i live

end DepthReduction.Uniform.TerminalMergeReceiver
