module

public import DepthReduction.Uniform.LiteralTape
public import DepthReduction.Uniform.CircuitEncoding
public import DepthReduction.LayeredToffoli

/-! # A canonical native threshold row on two occurrence wires -/

@[expose] public section

namespace DepthReduction.Uniform.ThresholdTwo

open Circuit CircuitCode

private def cnotA : Gate (Fin 3) := .cnot 0 2 (by decide)
private def cnotB : Gate (Fin 3) := .cnot 1 2 (by decide)
private def flip : Program (Fin 3) := Circuit.serial [.H 2, .S 2, .S 2, .H 2]
private def parity : Program (Fin 3) := Circuit.serial [cnotA,cnotB]
private def product : Program (Fin 3) := toffoliLayers 0 1 2 (by decide) (by decide) (by decide)

/-- Every row uses two controls and the third wire as a dirty XOR
target. Passing a zero occurrence handles rows of arity zero or one. -/
@[no_expose] def row (cutoff : ℕ) (negate : Bool) : Program (Fin 3) :=
  (if xor negate (decide (cutoff = 0)) then flip else []) ++
  (if decide (cutoff = 1) then parity else []) ++
  (if decide (cutoff = 1 ∨ cutoff = 2) then product else [])

def value (cutoff : ℕ) (negate x y : Bool) : Bool :=
  xor negate (decide (cutoff ≤ x.toNat+y.toNat))

def move (cutoff : ℕ) (negate : Bool) (x : Fin 3 → Bool) : Fin 3 → Bool :=
  Function.update x 2 (xor (x 2) (value cutoff negate (x 0) (x 1)))

private theorem flip_action (ψ : Ket (Fin 3)) (x : Fin 3 → Bool) :
    run flip ψ x = ψ (Function.update x 2 (!(x 2))) := by
  rw [flip, run_serial]
  simp only [sweep_cons, sweep_nil, Gate.act, Function.update_self, Function.update_idem]
  rcases h : x 2 with _ | _
  · simp [Slots.H, Slots.phase, ← mul_assoc]
    linear_combination (2 * ψ (Function.update x 2 true)) * Slots.scale_sq
  · simp [Slots.H, Slots.phase, ← mul_assoc]
    linear_combination (2 * ψ (Function.update x 2 false)) * Slots.scale_sq

private theorem parity_action (ψ : Ket (Fin 3)) (x : Fin 3 → Bool) :
    run parity ψ x = ψ (Function.update x 2 (xor (x 2) (xor (x 0) (x 1)))) := by
  rw [parity, run_serial]
  simp only [sweep_cons, sweep_nil, cnotA, cnotB, Gate.act]
  congr 1
  funext i
  fin_cases i
  · simp [flipTargets]
  · simp [flipTargets]
  · change flipTargets 0 {2} (flipTargets 1 {2} x) 2 = _
    simp only [flipTargets, Finset.mem_singleton, ite_true]
    have ne : (0 : Fin 3) ≠ 2 := by decide
    rw [ite_eq_right ne]
    change xor (xor (x 2) (x 1)) (x 0) = xor (x 2) (xor (x 0) (x 1))
    rw [Bool.xor_assoc, Bool.xor_comm (x 1) (x 0)]

private def toggle (f : Bool → Bool → Bool) (x : Fin 3 → Bool) : Fin 3 → Bool :=
  Function.update x 2 (xor (x 2) (f (x 0) (x 1)))

private theorem toggle_comp (f g : Bool → Bool → Bool) (x : Fin 3 → Bool) :
    toggle f (toggle g x) = toggle (fun a b => xor (g a b) (f a b)) x := by
  unfold toggle
  simp only [Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), Function.update_self,
    Function.update_idem]
  rw [Bool.xor_assoc]

private theorem block_action (u v w : Bool) (ψ : Ket (Fin 3)) (x : Fin 3 → Bool) :
    run ((if u then flip else []) ++ (if v then parity else []) ++
        (if w then product else [])) ψ x =
      ψ (toggle (fun a b => xor (w && (a && b)) (xor (v && xor a b) u)) x) := by
  have a (p : Ket (Fin 3)) (y : Fin 3 → Bool) :
      run (if u then flip else []) p y = p (toggle (fun _ _ => u) y) := by
    cases u
    · change p y = p (Function.update y 2 (xor (y 2) false))
      simp
    · rw [show (if true then flip else []) = flip from rfl, flip_action]
      simp [toggle]
  have b (p : Ket (Fin 3)) (y : Fin 3 → Bool) :
      run (if v then parity else []) p y = p (toggle (fun x q => v && xor x q) y) := by
    cases v
    · change p y = p (Function.update y 2 (xor (y 2) false))
      simp
    · rw [show (if true then parity else []) = parity from rfl, parity_action]
      simp [toggle]
  have c (p : Ket (Fin 3)) (y : Fin 3 → Bool) :
      run (if w then product else []) p y = p (toggle (fun x q => w && (x && q)) y) := by
    cases w
    · change p y = p (Function.update y 2 (xor (y 2) false))
      simp
    · rw [show (if true then product else []) = product from rfl, product, toffoliLayers_act]
      simp [toggle]
  rw [run_append, run_append, c, b, a, toggle_comp, toggle_comp]

theorem row_action (cutoff : ℕ) (negate : Bool) (ψ : Ket (Fin 3)) :
    run (row cutoff negate) ψ = ψ ∘ move cutoff negate := by
  funext x
  rw [row, block_action (xor negate (decide (cutoff = 0))) (decide (cutoff = 1))
    (decide (cutoff = 1 ∨ cutoff = 2))]
  apply congrArg ψ
  unfold toggle move value
  have h : cutoff = 0 ∨ cutoff = 1 ∨ cutoff = 2 ∨ 3 ≤ cutoff := by omega
  rcases h with rfl | rfl | rfl | large
  · cases negate <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp_all
  · cases negate <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp_all
  · cases negate <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp_all
  · have h0 : cutoff ≠ 0 := by omega
    have h1 : cutoff ≠ 1 := by omega
    have h2 : cutoff ≠ 2 := by omega
    have sumBound (a b : Bool) : a.toNat+b.toNat ≤ 2 := by cases a <;> cases b <;> decide
    have no : ¬ cutoff ≤ (x 0).toNat+(x 1).toNat := by have h := sumBound (x 0) (x 1); omega
    simp [h0,h1,h2,no]

theorem row_depth (cutoff : ℕ) (negate : Bool) : depth (row cutoff negate) ≤ 16 := by
  have a : depth (if xor negate (decide (cutoff = 0)) then flip else []) ≤ 4 := by
    split <;> decide
  have b : depth (if decide (cutoff = 1) then parity else []) ≤ 2 := by
    split <;> decide
  have c : depth (if decide (cutoff = 1 ∨ cutoff = 2) then product else []) ≤ 10 := by
    split
    · exact (toffoliLayers_depth 0 1 2 _ _ _).le
    · decide
  simp only [row, depth, List.length_append] at *
  omega

/-- Two cutoff bits and one polarity bit. The upper cutoff class is
saturated at three because a pair has weight at most two. -/
def rowInput (cutoff : ℕ) (negate : Bool) : Input :=
  Input.ofList [(min cutoff 3).testBit 0, (min cutoff 3).testBit 1, negate]

private def field (i : ℕ) : Query :=
  .counter ⟨0, 2, .set 0 (.bit (.const i))⟩

private theorem field_eval (cutoff : ℕ) (negate : Bool) (i : ℕ) (fit : i < 3) :
    (field i).eval (rowInput cutoff negate) 0 = ((rowInput cutoff negate).read i).toNat := by
  let t := rowInput cutoff negate
  change (t.read (i%(t.length+2)^3)).toNat % (t.length+2)^3 = _
  have cap : (t.length+2)^3 = 125 := rfl
  rw [cap, Nat.mod_eq_of_lt (show i < 125 by omega)]
  cases t.read i <;> rfl

private def polarity (bytes : ℕ → Bool → List Bool) (cutoff : ℕ) : Transducer :=
  chooseTape (field 2) (literalTape (bytes cutoff false)) (literalTape (bytes cutoff true))

/-- Select fixed row templates by the saturated cutoff and polarity.
Only these three descriptor bits are read from the input tape. -/
@[no_expose] def emitTemplate (bytes : ℕ → Bool → List Bool) : Transducer :=
  chooseTape (field 1)
    (chooseTape (field 0) (polarity bytes 0) (polarity bytes 1))
    (chooseTape (field 0) (polarity bytes 2) (polarity bytes 3))

theorem emitTemplate_output (bytes : ℕ → Bool → List Bool) (cutoff : ℕ) (negate : Bool) :
    (emitTemplate bytes).output (rowInput cutoff negate) =
      Input.ofList (bytes (min cutoff 3) negate) := by
  let t := rowInput cutoff negate
  have f0 : (field 0).eval t 0 = ((min cutoff 3).testBit 0).toNat :=
    field_eval cutoff negate 0 (by decide)
  have f1 : (field 1).eval t 0 = ((min cutoff 3).testBit 1).toNat :=
    field_eval cutoff negate 1 (by decide)
  have f2 : (field 2).eval t 0 = negate.toNat := field_eval cutoff negate 2 (by decide)
  change (emitTemplate bytes).output t = _
  simp only [emitTemplate, polarity, chooseTape_output, literalTape_output, f0, f1, f2]
  have four : min cutoff 3 = 0 ∨ min cutoff 3 = 1 ∨ min cutoff 3 = 2 ∨ min cutoff 3 = 3 := by omega
  rcases four with h | h | h | h <;> rw [h] <;> cases negate <;> rfl

/-- Fixed code computes the native gate bytes from the row descriptor. -/
def emit : Transducer := emitTemplate (fun c n => (encode (row c n)).bits)

theorem saturated (cutoff : ℕ) (negate : Bool) :
    row (min cutoff 3) negate = row cutoff negate := by
  by_cases small : cutoff ≤ 3
  · rw [min_eq_left small]
  · rw [min_eq_right (by omega : 3 ≤ cutoff)]
    have n0 : cutoff ≠ 0 := by omega
    have n1 : cutoff ≠ 1 := by omega
    have n2 : cutoff ≠ 2 := by omega
    simp [row,n0,n1,n2]

theorem emit_output (cutoff : ℕ) (negate : Bool) :
    emit.output (rowInput cutoff negate) = Input.ofList (encode (row cutoff negate)).bits := by
  rw [emit, emitTemplate_output, saturated]

theorem emit_read (cutoff : ℕ) (negate : Bool) :
    CircuitCode.read (emit.output (rowInput cutoff negate)).toList = some ⟨3,row cutoff negate⟩ := by
  rw [emit_output, Input.toList_ofList, CircuitCode.read_encode_bits]

theorem emit_workspace :
    ∃ C, ∀ n, emit.workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

end DepthReduction.Uniform.ThresholdTwo
