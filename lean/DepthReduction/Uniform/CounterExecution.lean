module

public import DepthReduction.Uniform.Logspace

/-! # Eager execution of the finite counter register file

The functional semantics makes register substitution convenient in
proofs. This implementation stores the same fixed bank in a vector,
so an executable run does not retain a chain of register updates.
-/

@[expose] public section

namespace DepthReduction.Uniform

def repeatVector {α : Type} (f : α → α) : ℕ → α → α
  | 0, x => x
  | n+1, x => repeatVector f n (f x)

def Code.runVector {r cap : ℕ} (h : 0 < cap) (t : Input) (pos : ℕ) :
    Code r → Vector (Fin cap) r → Vector (Fin cap) r
  | .skip, regs => regs
  | .set i a, regs => regs.set i.val (a.eval h t pos regs.get) i.isLt
  | .seq a b, regs => runVector h t pos b (runVector h t pos a regs)
  | .branch a b c, regs =>
      if (a.eval h t pos regs.get).val = 0 then runVector h t pos c regs
      else runVector h t pos b regs
  | .repeat a b, regs => repeatVector (runVector h t pos b) (a.eval h t pos regs.get).val regs

theorem Code.runVector_get {r cap : ℕ} (h : 0 < cap) (t : Input) (pos : ℕ)
    (c : Code r) (regs : Vector (Fin cap) r) :
    (c.runVector h t pos regs).get = c.run h t pos regs.get := by
  induction c generalizing regs with
  | skip => rfl
  | set i a =>
    funext j
    have e : i.val = j.val ↔ i = j := Fin.ext_iff.symm
    change (regs.set i.val (a.eval h t pos regs.get) i.isLt)[j.val] =
      Function.update regs.get i (a.eval h t pos regs.get) j
    simp only [Vector.getElem_set i.isLt j.isLt,e]
    by_cases hj : i = j
    · subst j
      simp
    · simp [hj,Function.update_of_ne (Ne.symm hj),Vector.get]
  | seq a b ha hb =>
    simp only [Code.runVector,Code.run,hb,ha]
  | branch a b c hb hc =>
    simp only [Code.runVector,Code.run]
    split
    · exact hc regs
    · exact hb regs
  | «repeat» a b hb =>
    simp only [Code.runVector,Code.run]
    have many (n : ℕ) (s : Vector (Fin cap) r) :
        (repeatVector (b.runVector h t pos) n s).get =
          (b.run h t pos)^[n] s.get := by
      induction n generalizing s with
      | zero => rfl
      | succ n ih =>
        rw [repeatVector,Function.iterate_succ_apply,ih,hb]
    exact many _ regs

def CounterMachine.evalVector (m : CounterMachine) (t : Input) (pos : ℕ) : ℕ :=
  ((m.program.runVector (m.capacity_pos t.length) t pos
    (Vector.replicate _ ⟨0,m.capacity_pos t.length⟩)).get 0).val

theorem CounterMachine.evalVector_eq (m : CounterMachine) (t : Input) (pos : ℕ) :
    m.evalVector t pos = m.eval t pos := by
  unfold CounterMachine.evalVector CounterMachine.eval
  rw [Code.runVector_get]
  have init : (Vector.replicate (m.registerCount+1) (⟨0,m.capacity_pos t.length⟩ : Fin (m.capacity t.length))).get =
      (fun _ => ⟨0,m.capacity_pos t.length⟩) := by
    funext j
    simp [Vector.get]
  rw [init]

/-- Recompute bits on virtual tapes at the point of use, using eager
execution for each bounded counter query. -/
def Query.evalVector : Query → Input → ℕ → ℕ
  | .counter m, t, i => m.evalVector t i
  | .pullback outer l b, t, i =>
      evalVector outer ⟨evalVector l t 0, fun j => (evalVector b t j.val).testBit 0⟩ i
  | .pullbackAt k outer l b, t, i =>
      evalVector outer ⟨evalVector l t (i % (t.length + 2) ^ k),
        fun j => (evalVector b t (requestAddress k l.outputDegree t.length i j.val)).testBit 0⟩ 0
  | .pullbackIndexed k d outer l b, t, i =>
      let stride := (t.length+2)^d
      let request := (i % (t.length+2)^(k+d)) / stride
      evalVector outer ⟨evalVector l t request,
        fun j => (evalVector b t (requestAddress k l.outputDegree t.length request j.val)).testBit 0⟩
        (i % stride)
  | .reindex outer index, t, i => evalVector outer t (evalVector index t i)
  | .arithAt op l r, t, i => op.eval (evalVector l t i) (evalVector r t i)
  | .addLengths l r, t, _ => evalVector l t 0 + evalVector r t 0
  | .appendBits l r a b, t, i =>
      let left := evalVector l t 0
      let right := evalVector r t 0
      if i < left+right then
        if i < left then evalVector a t i else evalVector b t (i-left)
      else 0

private theorem indexedInput_eq {n m : ℕ} (same : n = m) (f g : ℕ → Bool)
    (bits : ∀ j, f j = g j) :
    (⟨n,fun j => f j.val⟩ : Input) = ⟨m,fun j => g j.val⟩ := by
  subst m
  congr 1
  exact funext fun j => bits j.val

theorem Query.evalVector_eq (q : Query) (t : Input) (pos : ℕ) :
    q.evalVector t pos = q.eval t pos := by
  induction q generalizing t pos with
  | counter m => exact m.evalVector_eq t pos
  | pullback outer l b ho hl hb =>
    simp only [Query.evalVector,Query.eval,ho]
    rw [indexedInput_eq (hl t 0) _ _ (fun j => congrArg (fun x : ℕ => x.testBit 0) (hb t j))]
  | pullbackAt k outer l b ho hl hb =>
    simp only [Query.evalVector, Query.eval, ho]
    rw [indexedInput_eq (hl t _) _ _ (fun j => congrArg (fun x : ℕ => x.testBit 0) (hb t _))]
  | pullbackIndexed k d outer l b ho hl hb =>
    simp only [Query.evalVector, Query.eval, ho]
    rw [indexedInput_eq (hl t _) _ _ (fun j => congrArg (fun x : ℕ => x.testBit 0) (hb t _))]
  | reindex outer index ho hi => simp only [Query.evalVector, Query.eval, ho, hi]
  | arithAt op l r hl hr => simp only [Query.evalVector, Query.eval, hl, hr]
  | addLengths l r hl hr => simp only [Query.evalVector,Query.eval,hl,hr]
  | appendBits l r a b hl hr ha hb => simp only [Query.evalVector,Query.eval,hl,hr,ha,hb]

def Transducer.computeVector (m : Transducer) (bs : List Bool) : List Bool :=
  let t := Input.ofList bs
  (⟨m.lengthQuery.evalVector t 0, fun j => (m.bitQuery.evalVector t j.val).testBit 0⟩ : Input).toList

theorem Transducer.computeVector_eq (m : Transducer) (bs : List Bool) :
    m.computeVector bs = m.compute bs := by
  unfold computeVector compute output
  apply congrArg Input.toList
  exact indexedInput_eq (m.lengthQuery.evalVector_eq (Input.ofList bs) 0)
    (fun j => (m.bitQuery.evalVector (Input.ofList bs) j).testBit 0)
    (fun j => (m.bitQuery.eval (Input.ofList bs) j).testBit 0)
    (fun j => congrArg (fun x : ℕ => x.testBit 0) (m.bitQuery.evalVector_eq (Input.ofList bs) j))

end DepthReduction.Uniform
