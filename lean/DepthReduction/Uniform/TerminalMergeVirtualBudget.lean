module

public import DepthReduction.Uniform.TerminalMergeVirtualRead

/-! # The variable-round operand stack has fixed words per level -/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand.Local

open Routine TerminalMergeReceiver

variable {cap cap' regs : ℕ}

private theorem exprSlots (h : 2 ≤ cap) (h' : 2 ≤ cap') (e : Expr regs) :
    (exprRoutine h e).layout.slots = (exprRoutine h' e).layout.slots := by
  induction e with
  | const _ | reg _ | length | position => rfl
  | bit e ih =>
    simp only [exprRoutine,Routine.bit,seq,withInput,carry,mapInput,mapOutput,Env.layout,
      Layout.prod,Layout.sum,Layout.word,Layout.words,ih]
  | arith op a b ih₁ ih₂ =>
    simp only [exprRoutine,seq,withInput,carry,mapInput,mapOutput,Env.layout,
      Layout.prod,Layout.sum,Layout.word,Layout.words,ih₁,ih₂]

private theorem codeSlots (h : 2 ≤ cap) (h' : 2 ≤ cap') (e : Code regs) :
    (codeRoutine h e).layout.slots = (codeRoutine h' e).layout.slots := by
  induction e with
  | skip => rfl
  | set i e =>
    simp only [codeRoutine,mapOutput,withInput,carry,mapInput,Env.layout,Layout.prod,Layout.word,Layout.words]
    rw [exprSlots h h' e]
  | seq a b ha hb => simp only [codeRoutine,seq,Layout.sum,ha,hb]
  | branch e a b ha hb =>
    simp only [codeRoutine,select,seq,withInput,carry,mapInput,Env.layout,Layout.prod,
      Layout.sum,Layout.word,Layout.words,ha,hb,exprSlots h h' e]
  | «repeat» e body ih =>
    simp only [codeRoutine,seq,loop,withInput,carry,mapInput,Env.layout,Layout.prod,Layout.sum,
      Layout.word,Layout.words,ih,exprSlots h h' e]

private theorem querySlots (h : 2 ≤ cap) (h' : 2 ≤ cap') (q : Query) :
    (queryRoutine h q).layout.slots = (queryRoutine h' q).layout.slots := by
  induction q with
  | counter m => simpa only [queryRoutine,counterRoutine,mapInput,mapOutput] using codeSlots h h' m.program
  | pullback a l b ha hl hb | pullbackAt k a l b ha hl hb | pullbackIndexed k d a l b ha hl hb =>
    simp only [queryRoutine,pullRoutine,seq,withInput,carry,mapInput,handle,queryArgsLayout,
      Layout.prod,Layout.sum,Layout.word,ha,hl,hb]
  | reindex a f ha hf =>
    simp only [queryRoutine,seq,withInput,carry,mapInput,queryArgsLayout,Layout.prod,Layout.sum,Layout.word,ha,hf]
  | arithAt op l r hl hr | addLengths l r hl hr =>
    simp only [queryRoutine,endpoints,seq,withInput,carry,mapInput,mapOutput,queryArgsLayout,
      Layout.prod,Layout.sum,Layout.word,hl,hr]
  | appendBits l r a b hl hr ha hb =>
    simp only [queryRoutine,endpoints,seq,withInput,carry,mapInput,mapOutput,select,Routine.pure,queryArgsLayout,
      Layout.prod,Layout.sum,Layout.word,hl,hr,ha,hb]

/-- The selected word capacity changes field widths only. Each tape
frame has a fixed number of words for the chosen local code. -/
theorem transducerSlots (h : 2 ≤ cap) (h' : 2 ≤ cap') (emit : Transducer) :
    (transducerRoutine h emit).layout.slots = (transducerRoutine h' emit).layout.slots := by
  simp only [transducerRoutine,mapInput,mapOutput,select,Layout.sum,querySlots h h' emit.lengthQuery,
    querySlots h h' emit.bitQuery]

def compactStackSlots : ℕ := (transducerRoutine (show 2 ≤ 2 by decide) (rawCompactMergeSuccessor 12)).layout.slots

def compactStackExponent : ℕ := transducerDegree (rawCompactMergeSuccessor 12)+1

def compactStackCapacity (size : ℕ) : ℕ := (size+2)^compactStackExponent

theorem compactStackCapacity_enough (size : ℕ) : 2 ≤ compactStackCapacity size := by
  unfold compactStackCapacity compactStackExponent
  exact (by omega : 2 ≤ size+2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

/-- Given a common size envelope for the real operands, the interpreter
runs from a zero cache with an affine-in-round-count number of bounded
words. A polynomial size envelope gives logarithmic word width. -/
theorem compactStack_exact (seed : Transducer) (root : Input) (rounds size : ℕ)
    (bound : ∀ j ≤ rounds, ((compactRoundEmitter seed j).output root).length ≤ size) :
    let source := seed.output root
    let emit := rawCompactMergeSuccessor 12
    let enough := compactStackCapacity_enough size
    let machine := transducerMachine enough emit
    ∃ cache : Lengths (compactStackCapacity size) rounds,
      Bootstrap.Finishes (Bootstrap.step machine enough source) (Bootstrap.initial enough) cache ∧
      ∀ j (jFit : j ≤ rounds) (r : Request (compactStackCapacity size)), ∃ value : Fin (compactStackCapacity size),
        value.val = answerAt ((compactRoundEmitter seed j).output root) r ∧
        Reachable (step machine enough source cache) (State.initial j jFit r)
          ⟨j,.answered value,[],by simpa using jFit⟩ := by
  apply compactVirtualOperand_exact
  · intro j fit
    exact ((bound j fit).trans_lt (by omega : size < size+2)).trans_le
      (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  · intro j fit
    have grow := Nat.add_le_add_right (bound j fit.le) 2
    apply (Nat.pow_le_pow_left grow (transducerDegree (rawCompactMergeSuccessor 12))).trans_lt
    unfold compactStackCapacity compactStackExponent
    rw [Nat.pow_succ]
    have pos : 0 < (size+2) ^ transducerDegree (rawCompactMergeSuccessor 12) := Nat.pow_pos (by omega)
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < size+2) pos

theorem compactStack_packetBits (rounds size : ℕ) :
    let enough := compactStackCapacity_enough size
    let slots := (transducerRoutine enough (rawCompactMergeSuccessor 12)).layout.slots
    Packet.bits slots (compactStackCapacity size) rounds ≤
      2 * Nat.clog 2 (rounds+1) + 2 +
        ((compactStackSlots+1)*(rounds+1)+1)*compactStackExponent*Nat.clog 2 (size+2) := by
  dsimp only
  rw [transducerSlots (compactStackCapacity_enough size) (show 2 ≤ 2 by decide)]
  exact Packet.bits_le compactStackSlots (compactStackCapacity size) rounds size compactStackExponent le_rfl

end DepthReduction.Uniform.VirtualOperand.Local
