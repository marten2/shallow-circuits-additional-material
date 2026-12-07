module

public import DepthReduction.Uniform.TerminalMergeRuntimeTerminalBytes
public import DepthReduction.Uniform.TerminalMergeCollectedGeometry

/-! # Physical size and local replay costs of the native terminal writer -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeTerminalBytes

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Paper.Composition MergeViewDriver

set_option backward.isDefEq.respectTransparency false

noncomputable def localByteExponent (emitter : Transducer) (C E : ℕ) : ℕ :=
  paddedTableDegree (paddedLocalOutputCode emitter C E)+1

noncomputable def byteExponent (C E : ℕ) : ℕ := localByteExponent RuntimeTerminalRead.emitter C E

theorem localByteCapacity_polynomial (emitter : Transducer) (C E N : ℕ) :
    paddedLocalByteCapacity emitter C E N ≤
      (6*C+6)^localByteExponent emitter C E * (N+2)^((E+1)*localByteExponent emitter C E) := by
  let x := N+2
  have hx : 0 < x := by dsimp [x]; omega
  have one : 1 ≤ x^(E+1) := Nat.one_le_pow _ _ hx
  have grow : x^E ≤ x^(E+1) := Nat.pow_le_pow_right hx (Nat.le_succ E)
  have bound : paddedViewBound C E N+2 ≤ (6*C+6)*x^(E+1) := by
    have raw : N+2 ≤ (6*C+6)*x^(E+1) :=
      (Nat.le_self_pow (Nat.succ_ne_zero _) x).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    have padded : 3*paddingSize C E N+1+2 ≤ (6*C+6)*x^(E+1) := by
      change 3*(2*(C*x^E)+1)+1+2 ≤ _
      have a := Nat.mul_le_mul_left (6*C) grow
      have b := Nat.mul_le_mul_left 6 one
      rw [Nat.add_mul]
      calc
        _ = 6*C*x^E+6 := by ring
        _ ≤ _ := Nat.add_le_add a b
    unfold paddedViewBound
    omega
  change (paddedViewBound C E N+2)^localByteExponent emitter C E ≤ _
  calc
    _ ≤ ((6*C+6)*x^(E+1))^localByteExponent emitter C E := Nat.pow_le_pow_left bound _
    _ = _ := by rw [mul_pow,← pow_mul]

theorem byteCapacity_polynomial (C E N : ℕ) :
    RuntimeTerminalRead.byteCapacity C E N ≤
      (6*C+6)^byteExponent C E * (N+2)^((E+1)*byteExponent C E) :=
  localByteCapacity_polynomial RuntimeTerminalRead.emitter C E N

/-- At most four 52-clock banks. This bound holds on the actual relocated
program, since renaming preserves the clock list length. -/
theorem relocatedDepth {M W A : ℕ} (p : Program (Fin (M+A)))
    (e : Fin (M+A) ↪ Fin (W+A)) (h : depth p ≤ 4*bankDepthBound) :
    depth (p.map (Layer.rename e)) ≤ 208 := by
  simpa only [depth,List.length_map,bankDepthBound] using h

theorem addedWidth_bound (C E N W A : ℕ) (h : W+A < W+RuntimeTerminalRead.byteCapacity C E N) :
    W+A < W+(6*C+6)^byteExponent C E * (N+2)^((E+1)*byteExponent C E) :=
  h.trans_le (Nat.add_le_add_left (byteCapacity_polynomial C E N) W)

/-- This prices the actual padded local producer packet and its setup. The
variable round factor includes its retained local continuation rows. -/
theorem localWriter_workspace (C E : ℕ) :
    ∃ B, ∀ N j, j ≤ N+1 →
      paddedLocalOutputBits RuntimeTerminalRead.emitter C E N j ≤ B*(j+1)*Nat.clog 2 (N+2) :=
  paddedLocalOutputBits_le RuntimeTerminalRead.emitter C E

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeTerminalBytes
