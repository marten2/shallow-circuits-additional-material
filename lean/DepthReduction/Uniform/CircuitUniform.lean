module

public import DepthReduction.Uniform.CircuitEncoding
public import DepthReduction.Uniform.Logspace

/-! # Uniform generation of validated native circuits -/

@[expose] public section

namespace DepthReduction.Uniform

open Circuit

abbrev NumberedProgram := Σ w, Program (Fin w)

/-- One fixed transducer emits a validated description of the indexed
program on unary input length. The family can have width different from
the input length. -/
def LogspaceUniform (width : ℕ → ℕ) (program : (n : ℕ) → Program (Fin (width n))) : Prop :=
  ∃ m : Transducer, ∀ n,
    CircuitCode.read (m.compute (List.replicate n true)) = some ⟨width n, program n⟩

/-- One fixed transducer works on every valid encoded source. The
output must parse, validate and satisfy the stated circuit relation. -/
def LogspaceCompiles (correct : NumberedProgram → NumberedProgram → Prop) : Prop :=
  ∃ m : Transducer, ∀ bs p, CircuitCode.read bs = some p →
    ∃ q, CircuitCode.read (m.compute bs) = some q ∧ correct p q

theorem LogspaceUniform.of_canonical_bits {width : ℕ → ℕ}
    {program : (n : ℕ) → Program (Fin (width n))}
    (m : Transducer) (emit : ∀ n,
      m.compute (List.replicate n true) = (CircuitCode.encode (program n)).bits) :
    LogspaceUniform width program := by
  exact ⟨m, fun n => (congrArg CircuitCode.read (emit n)).trans (CircuitCode.read_encode_bits _)⟩

theorem LogspaceCompiles.comp {first second : NumberedProgram → NumberedProgram → Prop}
    (hf : LogspaceCompiles first) (hs : LogspaceCompiles second) :
    LogspaceCompiles (fun p r => ∃ q, first p q ∧ second q r) := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨s, hs⟩ := hs
  refine ⟨s.comp f, fun bs p h => ?_⟩
  obtain ⟨q, hq, fpq⟩ := hf bs p h
  obtain ⟨r, hr, sqr⟩ := hs (f.compute bs) q hq
  exact ⟨r, (congrArg CircuitCode.read (s.comp_compute f bs)).trans hr, q, fpq, sqr⟩

theorem LogspaceUniform.compile {wi wo : ℕ → ℕ}
    {src : (n : ℕ) → Program (Fin (wi n))} {dst : (n : ℕ) → Program (Fin (wo n))}
    {correct : NumberedProgram → NumberedProgram → Prop}
    (uniform : LogspaceUniform wi src) (compiler : LogspaceCompiles correct)
    (unique : ∀ n q, correct ⟨wi n, src n⟩ q → q = ⟨wo n, dst n⟩) :
    LogspaceUniform wo dst := by
  obtain ⟨m, hm⟩ := uniform
  obtain ⟨c, hc⟩ := compiler
  refine ⟨c.comp m, fun n => ?_⟩
  obtain ⟨q, hq, ok⟩ := hc (m.compute (List.replicate n true)) _ (hm n)
  rw [c.comp_compute, hq, unique n q ok]

/-- One Hadamard on the first wire of a varying register. -/
def firstHadamard (n : ℕ) : Program (Fin (n+1)) :=
  [⟨[.H 0], by simp⟩]

private theorem firstHadamard_bits (n : ℕ) :
    (CircuitCode.encode (firstHadamard n)).bits =
      List.replicate (n+1) true ++ [false, true, false, true, false, false, false] := by
  simp [CircuitCode.encode, CircuitCode.bits, CircuitCode.putList, CircuitCode.putGate,
    CircuitCode.putNat, firstHadamard, GateCode.encode, List.append_assoc]

/-- A fixed counter program writes the width and the single H record.
The two true bits after the width encode a one-clock, one-gate list. -/
def firstHadamardGenerator : Transducer where
  lengthQuery := .counter ⟨0, 3, .set 0 (.arith .add .length (.const 8))⟩
  bitQuery := .counter ⟨0, 3,
    let before (k : ℕ) (yes no : Code 1) :=
      Code.branch (.arith .less .position (.arith .add .length (.const k))) yes no
    let hi : Code 1 := .set 0 (.const 1)
    let lo : Code 1 := .set 0 (.const 0)
    before 1 hi (before 2 lo (before 3 hi (before 4 lo (before 5 hi lo))) )⟩

private theorem firstHadamard_capacity (n : ℕ) : n + 8 < (n + 2)^4 := by
  have h : 2^3 ≤ (n+2)^3 := Nat.pow_le_pow_left (by omega) 3
  rw [Nat.pow_succ]
  calc
    n + 8 < 8 * (n + 2) := by omega
    _ ≤ (n + 2)^3 * (n + 2) := Nat.mul_le_mul_right _ h

private theorem firstHadamard_length (t : Input) :
    (firstHadamardGenerator.output t).length = t.length + 8 := by
  have bound := firstHadamard_capacity t.length
  have h8 : 8 < (t.length+2)^4 := by omega
  have hn : t.length < (t.length+2)^4 := by omega
  simp [Transducer.output, firstHadamardGenerator, Query.eval, CounterMachine.eval,
    CounterMachine.capacity, Code.run, Expr.eval, Arith.eval,
    Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt hn]

private theorem firstHadamard_bit (t : Input) (i : ℕ) (lt : i < t.length + 8) :
    (firstHadamardGenerator.output t).read i =
      (i < t.length+1 || i == t.length+2 || i == t.length+4) := by
  have bound := firstHadamard_capacity t.length
  have posMod : i % (t.length+2)^4 = i := Nat.mod_eq_of_lt (lt.trans bound)
  have lenBound : t.length < (t.length+2)^4 := by omega
  have lenMod : t.length % (t.length+2)^4 = t.length :=
    Nat.mod_eq_of_lt lenBound
  have smallMod (k : ℕ) (hk : k ≤ 8) : k % (t.length+2)^4 = k :=
    Nat.mod_eq_of_lt (by omega)
  have sumMod (k : ℕ) (hk : k ≤ 8) : (t.length+k) % (t.length+2)^4 = t.length+k :=
    Nat.mod_eq_of_lt (by omega)
  have tinyMod (p : Prop) [Decidable p] :
      (if p then 1 else 0) % (t.length+2)^4 = (if p then 1 else 0) := by
    split <;> apply smallMod <;> decide
  rw [Input.read, dite_eq_left (by rwa [firstHadamard_length])]
  simp only [Transducer.output, firstHadamardGenerator, Query.eval, CounterMachine.eval,
    CounterMachine.capacity, Code.run, Expr.eval, Arith.eval, posMod, lenMod,
    smallMod 0 (by decide), smallMod 1 (by decide), smallMod 2 (by decide), smallMod 3 (by decide),
    smallMod 4 (by decide), smallMod 5 (by decide), sumMod 2 (by decide),
    sumMod 3 (by decide), sumMod 4 (by decide), sumMod 5 (by decide), tinyMod]
  split_ifs <;> simp_all [Nat.mod_eq_of_lt (lt.trans bound), Nat.mod_eq_of_lt lenBound]
  split_ifs <;> simp_all <;> omega

theorem firstHadamard_uniform : LogspaceUniform (·+1) firstHadamard := by
  apply LogspaceUniform.of_canonical_bits firstHadamardGenerator
  intro n
  have hLength :
      (firstHadamardGenerator.output (Input.ofList (List.replicate n true))).length = n+8 := by
    simp [firstHadamard_length, Input.ofList]
  have hRead : Input.ofList ((CircuitCode.encode (firstHadamard n)).bits) =
      firstHadamardGenerator.output (Input.ofList (List.replicate n true)) := by
    apply Input.eq_of_read
    · rw [hLength]
      simp [Input.ofList, firstHadamard_bits]
    · intro i
      by_cases ih : i < n+8
      · have hs := firstHadamard_bit (Input.ofList (List.replicate n true)) i
          (by simpa [Input.ofList] using ih)
        rw [hs, Input.read]
        have hi : i < (Input.ofList (CircuitCode.encode (firstHadamard n)).bits).length := by
          simpa [Input.ofList, firstHadamard_bits] using ih
        rw [dite_eq_left hi]
        by_cases hFirst : i < n+1
        · simp [Input.ofList, firstHadamard_bits, hFirst, List.getElem_append_left]
        · have hIndex : i - (n+1) = 0 ∨ i - (n+1) = 1 ∨ i - (n+1) = 2 ∨
              i - (n+1) = 3 ∨ i - (n+1) = 4 ∨ i - (n+1) = 5 ∨ i - (n+1) = 6 := by
            omega
          have drop := List.getElem_append_right (as := List.replicate (n+1) true)
            (bs := [false, true, false, true, false, false, false])
            (i := i) (by simpa using (Nat.le_of_not_gt hFirst))
            (h₂ := by simpa using ih)
          simp only [Input.ofList, firstHadamard_bits, List.get_eq_getElem, List.length_replicate] at drop ⊢
          rw [drop]
          rcases hIndex with hi | hi | hi | hi | hi | hi | hi <;>
            simp [hi, hFirst] <;> omega
      · have noOut : ¬ i < (firstHadamardGenerator.output (Input.ofList (List.replicate n true))).length := by
          rwa [hLength]
        rw [Input.read, Input.read, dite_eq_right noOut]
        simp [Input.ofList, firstHadamard_bits, ih]
  exact (congrArg Input.toList hRead).symm.trans (by simp)

end DepthReduction.Uniform
