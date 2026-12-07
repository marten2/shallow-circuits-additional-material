module

public import DepthReduction.Uniform.TerminalMergeViewDriver

/-! # Streaming uniform-length internal views
Only the final output length is measured. All earlier lengths are the
same source-computable word. Both access operations are scalar. -/

@[expose] public section

namespace DepthReduction.Uniform.MergeViewDriver.Padded

open VirtualOperand

variable {slots cap stages : ℕ}

def lengths (padding finalLength : Fin cap) (target v : Fin stages) : Fin cap :=
  if v = target then finalLength else padding

inductive Phase (slots cap stages : ℕ) where
  | measure (pending : MergeViewDriver.State slots cap stages)
  | write (finalLength : Fin cap) (s : Writer slots cap stages)

inductive Event (slots cap stages : ℕ) where
  | next (s : Phase slots cap stages)
  | finish
  | emit (bit : Bool) (next : Option (Phase slots cap stages))

def initial (target : Fin stages) : Phase slots cap stages :=
  .measure (.enter target .length (.empty target))

/-- The measured length crosses the phase boundary once. A query for an
internal view returns the padding word without a stage-indexed load. -/
def tick (plan : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input)
    (padding : Fin cap) (target : Fin stages) : Phase slots cap stages → Option (Event slots cap stages)
  | .measure s =>
    match step plan enough root (fun _ => padding) s with
    | some t => some (.next (.measure t))
    | none =>
      match s with
      | ⟨_,.answered len,.empty _⟩ =>
        match Writer.initial enough target (lengths padding len target) with
        | none => some .finish
        | some writer => some (.next (.write len writer))
      | _ => none
  | .write len s =>
    match Writer.next plan enough root (lengths padding len target) target s with
    | none => none
    | some (.continue t) => some (.next (.write len t))
    | some (.emit b t) => some (.emit b (t.map (.write len)))

inductive Writes (next : Phase slots cap stages → Option (Event slots cap stages)) :
    Option (Phase slots cap stages) → List Bool → Prop where
  | done : Writes next none []
  | finish {s} : next s = some .finish → Writes next (some s) []
  | more {s t bs} : next s = some (.next t) → Writes next (some t) bs → Writes next (some s) bs
  | emit {s t b bs} : next s = some (.emit b t) → Writes next t bs → Writes next (some s) (b::bs)

private theorem Writes.nil_of_none {next : Phase slots cap stages → Option (Event slots cap stages)}
    {bs : List Bool} (run : Writes next none bs) : bs = [] := by cases run; rfl

private theorem measure_lift (plan : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input)
    (padding : Fin cap) (target : Fin stages) {a b : MergeViewDriver.State slots cap stages} {bs : List Bool}
    (run : Runs (step plan enough root (fun _ => padding)) a b)
    (tail : Writes (tick plan enough root padding target) (some (.measure b)) bs) :
    Writes (tick plan enough root padding target) (some (.measure a)) bs := by
  induction run with
  | refl => exact tail
  | more h _ ih => exact .more (by simp only [tick,h]) (ih tail)

private theorem write_lift (plan : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input)
    (padding len : Fin cap) (target : Fin stages) {s : Option (Writer slots cap stages)} {bs : List Bool}
    (run : Writer.Writes (Writer.next plan enough root (lengths padding len target) target) s bs) :
    Writes (tick plan enough root padding target) (s.map (.write len)) bs := by
  induction run with
  | done => exact .done
  | next h _ ih => exact .more (by simp only [tick,h]) ih
  | emit h _ ih => exact .emit (by simp only [tick,h]) ih

/-- Exact execution from the original tape, including an empty target.
There is no bootstrap scan and no per-vertex length vector in either phase. -/
theorem stream (plan : Plan slots cap stages) (emit : Fin stages → Transducer)
    (ok : Fin stages → Input → Prop) (implements : ∀ v, (plan.machine v).Realizes (emit v) (ok v))
    (enough : 2 ≤ cap) (root : Input) (out : Fin stages → Input)
    (spec : ∀ v, out v = (emit v).output ((plan.input v).tape v root out))
    (admissible : ∀ v, ok v ((plan.input v).tape v root out))
    (fitsIn : ∀ v, ((plan.input v).tape v root out).length < cap)
    (fitsOut : ∀ v, (out v).length < cap)
    (padding : Fin cap) (target : Fin stages) (internal : ∀ v, v ≠ target → (out v).length = padding.val) :
    Writes (tick plan enough root padding target) (some (initial target)) (out target).toList := by
  obtain ⟨len,measured,run⟩ := request_exact plan emit ok implements enough root (fun _ => padding) out
    spec admissible fitsIn fitsOut target .length (.empty target)
    (fun v lt => (internal v (fun eq => by subst v; exact (Nat.lt_irrefl _ lt))).symm)
    (by intro i h; cases h)
  change len.val = (out target).length at measured
  have exactLengths : Cache.ExactBelow (lengths padding len target) out stages := by
    intro v _
    by_cases h : v = target
    · simpa only [lengths,h,ite_true] using measured
    · simpa only [lengths,h,ite_false] using (internal v h).symm
  have tail := write_lift plan enough root padding len target
    (Writer.exact plan emit ok implements enough root out _ spec admissible fitsIn fitsOut exactLengths target)
  apply measure_lift plan enough root padding target run
  cases started : Writer.initial enough target (lengths padding len target) with
  | none =>
    rw [started] at tail
    rw [Writes.nil_of_none tail]
    exact .finish (by simp only [tick,step,started])
  | some s =>
    rw [started] at tail
    exact .more (by simp only [tick,step,started]) tail

end DepthReduction.Uniform.MergeViewDriver.Padded
