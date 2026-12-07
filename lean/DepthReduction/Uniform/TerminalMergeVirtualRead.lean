module

public import DepthReduction.Uniform.TerminalMergeVirtualQueryExact

/-! # Exact virtual reads of the actual compact successor tapes -/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand.Local

open Routine TerminalMergeReceiver

variable {cap : ℕ}

def transducerDegree (emit : Transducer) : ℕ := max emit.lengthQuery.workDegree emit.bitQuery.workDegree

def transducerRoutine (enough : 2 ≤ cap) (emit : Transducer) : Routine cap (Fin cap × Request cap) (Fin cap) :=
  let bits := (queryRoutine enough emit.bitQuery).mapOutput fun v => boolWord enough (v.val.testBit 0)
  (select enough (queryRoutine enough emit.lengthQuery) bits).mapInput fun x =>
    match x.2 with
    | .length => (true,x.1,zeroWord enough)
    | .bit i => (false,x.1,i)

def transducerMachine (enough : 2 ≤ cap) (emit : Transducer) :
    LocalMachine (transducerRoutine enough emit).layout.slots cap := (transducerRoutine enough emit).toMachine

theorem transducerMachine_realizes (enough : 2 ≤ cap) (emit : Transducer) :
    (transducerMachine enough emit).Realizes emit (fun t => (t.length+2)^(transducerDegree emit) < cap) := by
  intro t n r length room _ inside
  have lenRoom : (t.length+2)^emit.lengthQuery.workDegree < cap :=
    (Nat.pow_le_pow_right (by omega) (le_max_left ..)).trans_lt room
  have bitRoom : (t.length+2)^emit.bitQuery.workDegree < cap :=
    (Nat.pow_le_pow_right (by omega) (le_max_right ..)).trans_lt room
  let bits := (queryRoutine enough emit.bitQuery).mapOutput fun v => boolWord enough (v.val.testBit 0)
  let reader := select enough (queryRoutine enough emit.lengthQuery) bits
  let f := fun x : Fin cap × Request cap => match x.2 with
    | .length => (true,x.1,zeroWord enough)
    | .bit i => (false,x.1,i)
  cases r with
  | length =>
    obtain ⟨v,hv,eq⟩ := queryRoutine_exact enough emit.lengthQuery t n (zeroWord enough) length lenRoom
    have run := select_true_runs enough (queryRoutine enough emit.lengthQuery) bits t hv
    refine ⟨v,toMachine_runs (transducerRoutine enough emit) t (mapInput_runs reader f t run),?_⟩
    exact eq
  | bit i =>
    obtain ⟨v,hv,eq⟩ := queryRoutine_exact enough emit.bitQuery t n i length bitRoom
    have read := mapOutput_runs _ (fun x : Fin cap => boolWord enough (x.val.testBit 0)) t hv
    have run := select_false_runs enough (queryRoutine enough emit.lengthQuery) bits t read
    refine ⟨_,toMachine_runs (transducerRoutine enough emit) t (mapInput_runs reader f t run),?_⟩
    have bound := inside i rfl
    change (v.val.testBit 0).toNat = ((emit.output t).read i.val).toNat
    rw [Input.read,dite_eq_left bound,eq]
    rfl

/-- The actual successor transducer is interpreted by a fixed instruction
routine at every stage. Both length and bit requests have the semantics
of the composed compact-operand emitter. -/
theorem compactVirtualOperand_exact (enough : 2 ≤ cap) (seed : Transducer) (root : Input) (rounds : ℕ)
    (sizes : ∀ j ≤ rounds, ((compactRoundEmitter seed j).output root).length < cap)
    (supported : ∀ j < rounds, (((compactRoundEmitter seed j).output root).length+2)^
      transducerDegree (rawCompactMergeSuccessor 12) < cap) :
    let source := seed.output root
    let emit := rawCompactMergeSuccessor 12
    let machine := transducerMachine enough emit
    ∃ cache : Lengths cap rounds,
      Bootstrap.Finishes (Bootstrap.step machine enough source) (Bootstrap.initial enough) cache ∧
      ∀ j (jFit : j ≤ rounds) (r : Request cap), ∃ value : Fin cap,
        value.val = answerAt ((compactRoundEmitter seed j).output root) r ∧
        Reachable (step machine enough source cache) (State.initial j jFit r)
          ⟨j,.answered value,[],by simpa using jFit⟩ := by
  let emit := rawCompactMergeSuccessor 12
  let source := seed.output root
  let m := transducerMachine enough emit
  let support := fun t : Input => (t.length+2)^(transducerDegree emit) < cap
  have same := compactRoundEmitter_tape seed root
  have small (j : ℕ) (fit : j ≤ rounds) : (tape emit source j).length < cap := by
    change (tape (rawCompactMergeSuccessor 12) (seed.output root) j).length < cap
    rw [← same j]
    exact sizes j fit
  have fits (j : ℕ) (fit : j < rounds) : support (tape emit source j) := by
    change ((tape (rawCompactMergeSuccessor 12) (seed.output root) j).length+2)^transducerDegree emit < cap
    rw [← same j]
    exact supported j fit
  have real := transducerMachine_realizes enough emit
  obtain ⟨cache,boot,valid⟩ := Bootstrap.exact m emit support real enough source small fits
  refine ⟨cache,boot,?_⟩
  intro j fit r
  rw [same j]
  have resultFits : answerAt (tape emit source j) r < cap := by
    cases r with
    | length => exact small j fit
    | bit i => exact (Bool.toNat_le _).trans_lt (by omega)
  exact request_exact m emit support real enough source cache j [] (by simpa using fit) r resultFits
    (fun k h hj => valid k h (by omega)) (fun k h => fits k (h.trans_le fit)) (fun _ _ => valid j fit (by omega))

end DepthReduction.Uniform.VirtualOperand.Local
