module

public import DepthReduction.Exact.Threshold
public import DepthReduction.Exact.WeightProbeBounds
public import DepthReduction.Exact.RadixColumn

/-! # Compiler envelopes at the actual radix-column scale

The probe words have `2*b` bits, while the column has `(2^b)^2-1`
unary inputs. The logarithmic-depth ordinary subroutines meet the
quadratic shallow condition at this larger scale. The full native
count-oracle input has its own fixed bound.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixCompilerBounds

open Exact Manuscript.Assembly

/-- The logarithmic compiler scale on a growing radix column is exactly
its two-digit output width. The empty radix is excluded here. -/
theorem radixSize_log (b : ℕ) (growing : 1 ≤ b) :
    (RadixColumn.Size b+2).log2 = 2*b := by
  have p := Nat.two_pow_pos (2*b)
  have two : 2 ≤ 2^(2*b) := by
    change 2^1 ≤ 2^(2*b)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have size : RadixColumn.Size b+2 = 2^(2*b)+1 := by
    change (2^b)^2-1+2 = _
    rw [← pow_mul,Nat.mul_comm b 2]
    omega
  rw [size]
  have positive : 2^(2*b)+1 ≠ 0 := by omega
  have low := (Nat.le_log2 positive).mpr (show 2^(2*b) ≤ 2^(2*b)+1 by omega)
  have high := (Nat.log2_lt positive).mpr (show 2^(2*b)+1 < 2^(2*b+1) by rw [pow_succ]; omega)
  omega

private theorem square_le_binary (n : ℕ) : (n+1)^2 ≤ 4*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have quad : 2^2 ≤ n^2 := Nat.pow_le_pow_left h 2
      have step : (n+2)^2 ≤ 2*(n+1)^2 := by nlinarith
      exact step.trans (by rw [show 2^(n+1) = 2^n*2 from pow_succ _ _]; omega)
    · interval_cases n <;> decide

/-- The square of the small word's ceiling log is at most linear in
the word length. This pays for the ordinary compiler's depth square. -/
theorem wordLogSq (n : ℕ) (growing : 2 ≤ n) :
    (Nat.clog 2 (n+3)+1)^2 ≤ 20*n := by
  let m := Nat.clog 2 (n+3)
  have fit : n+3 ≤ 2^m := Nat.le_pow_clog (by decide) _
  have mpos : 0 < m := by
    by_contra! h
    have zero : m = 0 := by omega
    rw [zero,pow_zero] at fit
    omega
  have lower : 2^(m-1) < n+3 := by
    by_contra! h
    have hm : m ≤ m-1 := Nat.clog_le_of_le_pow h
    omega
  have cap : 2^m ≤ 2*(n+3) := by
    have e : m = m-1+1 := by omega
    calc
      2^m = 2*2^(m-1) := by rw [← pow_succ',← e]
      _ ≤ _ := Nat.mul_le_mul_left 2 lower.le
  change (m+1)^2 ≤ _
  exact (square_le_binary m).trans ((Nat.mul_le_mul_left 4 cap).trans (by omega))

private theorem smallArithmetic_depth_log (n : ℕ) :
    SmallArithmetic.depthBudget n+1 ≤ 104*(Nat.clog 2 (n+3)+1) := by
  let m := Nat.clog 2 (n+3)
  have short : Nat.clog 2 n ≤ m := Nat.clog_mono_right 2 (by omega)
  have long : Nat.clog 2 (3*n+1) ≤ m+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have fit : n+3 ≤ 2^m := Nat.le_pow_clog (by decide) _
    omega
  unfold SmallArithmetic.depthBudget
  change 100*Nat.clog 2 n+4*Nat.clog 2 (3*n+1)+67+1 ≤ 104*(m+1)
  omega

/-- A fixed shallow constant for the native ordinary zero readout. -/
theorem zeroReadout_shallow (b : ℕ) (growing : 1 ≤ b) :
    (SmallArithmetic.depthBudget (2*b)+1)^2 ≤ (20*104^2)*(RadixColumn.Size b+2).log2 := by
  rw [radixSize_log b growing]
  calc
    _ ≤ (104*(Nat.clog 2 (2*b+3)+1))^2 := Nat.pow_le_pow_left (smallArithmetic_depth_log _) 2
    _ = 104^2*(Nat.clog 2 (2*b+3)+1)^2 := mul_pow ..
    _ ≤ 104^2*(20*(2*b)) := Nat.mul_le_mul_left _ (wordLogSq _ (by omega))
    _ = _ := by ring

/-- The actual two-control row's ordinary width bound is polynomial
in its word length, including the two extra wires. -/
theorem rowInputWidth_le (n : ℕ) : ControlledAddition.widthBudget n+2 ≤ 16*(n+3)^3 := by
  let t := n+3
  have tpos : 1 ≤ t := by dsimp [t]; omega
  have low : (n+1)^2 ≤ t^2 := Nat.pow_le_pow_left (by dsimp [t]; omega) _
  have next : 2*(n+3)+1 ≤ 3*t := by dsimp [t]; omega
  have prod := Nat.mul_le_mul low next
  have lin : t ≤ t^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (show 1 ≤ 3 by decide)
  unfold ControlledAddition.widthBudget ControlledAddition.scratchBudget
  change 2*(n+1)+2*(2*(n+1)^2*(2*(n+3)+1))+2 ≤ 16*t^3
  nlinarith

private theorem weightRow_depth_log (n : ℕ) :
    WeightProbe.rowDepth n+1 ≤ 386*(Nat.clog 2 (n+3)+1) := by
  let m := Nat.clog 2 (n+3)
  have fit : n+3 ≤ 2^m := Nat.le_pow_clog (by decide) _
  have width : Nat.clog 2 (ControlledAddition.widthBudget n) ≤ 4+3*m := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,Nat.mul_comm 3 m,pow_mul]
    calc
      _ ≤ ControlledAddition.widthBudget n+2 := by omega
      _ ≤ 16*(n+3)^3 := rowInputWidth_le n
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _)
  unfold WeightProbe.rowDepth ControlledAddition.depthBudget
  change 200*m+8*Nat.clog 2 (ControlledAddition.widthBudget n)+333+20*(2*m+1)+1 ≤ 386*(m+1)
  omega

/-- The larger local ordinary input also satisfies the shallow bound,
including the clean two-control wrapper and its inverse. -/
theorem weightRow_shallow (b : ℕ) (growing : 1 ≤ b) :
    (ControlledAddition.depthBudget (2*b)+20*(2*Nat.clog 2 (2*b+3)+1)+1)^2 ≤
      (20*386^2)*(RadixColumn.Size b+2).log2 := by
  change (WeightProbe.rowDepth (2*b)+1)^2 ≤ _
  rw [radixSize_log b growing]
  calc
    _ ≤ (386*(Nat.clog 2 (2*b+3)+1))^2 := Nat.pow_le_pow_left (weightRow_depth_log _) 2
    _ = 386^2*(Nat.clog 2 (2*b+3)+1)^2 := mul_pow ..
    _ ≤ 386^2*(20*(2*b)) := Nat.mul_le_mul_left _ (wordLogSq _ (by omega))
    _ = _ := by ring

/-- A polynomial width bound at the radix scale after applying the
ordinary compiler to a local source satisfying its shallow condition. -/
theorem ordinary_width_of_shallow (u M D K C E : ℕ)
    (shallow : (D+1)^2 ≤ K*(u+2).log2) (width : M ≤ C*(u+2)^E) :
    ordinaryPolynomial M D*2^(ordinaryExponent*(D+1)^2) ≤
      widthConstant*((C+1)*(K+1))^8*(u+2)^(8*(E+1)+ordinaryExponent*K) := by
  unfold ordinaryPolynomial mainPolynomial
  generalize ordinaryExponent = e
  generalize widthConstant = c
  let N := u+2
  have npos : 0 < N := by dsimp [N]; omega
  have dp : D+1 ≤ (D+1)^2 := Nat.le_self_pow (by decide) _
  have dcap : D+1 ≤ (K+1)*N := (dp.trans shallow).trans
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.log2_le_self N))
  have mcap : M+1 ≤ (C+1)*N^E := by
    have p : 1 ≤ N^E := Nat.one_le_pow _ _ npos
    change M ≤ C*N^E at width
    rw [Nat.add_mul,one_mul]
    omega
  have factor : ((M+1)*(D+1))^8 ≤ ((C+1)*(K+1))^8*N^(8*(E+1)) := by
    calc
      _ ≤ (((C+1)*N^E)*((K+1)*N))^8 := Nat.pow_le_pow_left (Nat.mul_le_mul mcap dcap) _
      _ = _ := by rw [show 8*(E+1) = (E+1)*8 by omega,pow_mul,pow_succ]; ring
  have reassociate (A B C : ℕ) : 2^(A*(B*C)) = (2^C)^(A*B) := by
    rw [← pow_mul]
    exact congrArg (fun x : ℕ => 2^x) (by ac_rfl)
  have exponential : 2^(e*(D+1)^2) ≤ N^(e*K) := by
    calc
      _ ≤ 2^(e*(K*N.log2)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ shallow)
      _ = (2^N.log2)^(e*K) := reassociate e K N.log2
      _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le npos.ne') _
  change c*((M+1)*(D+1))^8*2^(e*(D+1)^2) ≤ _
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ factor) exponential).trans_eq ?_
  rw [← Nat.mul_assoc c (((C+1)*(K+1))^8),
    Nat.mul_assoc (c*((C+1)*(K+1))^8),← pow_add]

/-- Padding a small ordinary input to the column scale preserves the
shallow condition on the physical input width. -/
theorem shallow_of_padding {u M D K : ℕ} (padding : u ≤ M)
    (shallow : (D+1)^2 ≤ K*(u+2).log2) : (D+1)^2 ≤ K*(M+2).log2 := by
  have mono : (u+2).log2 ≤ (M+2).log2 := by
    apply (Nat.le_log2 (by omega : M+2 ≠ 0)).mpr
    exact (Nat.log2_self_le (by omega : u+2 ≠ 0)).trans (by omega)
  exact shallow.trans (Nat.mul_le_mul_left K mono)

/-- The extra idle wires preserve polynomial size for both local
ordinary inputs before they enter the compiler. -/
theorem padded_inputs_le (b : ℕ) (growing : 1 ≤ b) :
    let u := RadixColumn.Size b
    u+(3*(2*b)+1) ≤ 5*(u+2) ∧
      u+(ControlledAddition.widthBudget (2*b)+2) ≤ 129*(u+2)^3 := by
  intro u
  let N := u+2
  have nfit : 2*b ≤ N := by
    rw [show N = RadixColumn.Size b+2 from rfl,← radixSize_log b growing]
    exact Nat.log2_le_self _
  have nCube : N ≤ N^3 := Nat.le_self_pow (by decide) _
  have tfit' : 2*b+3 ≤ 2*N := by
    have big : 2 ≤ 2^(2*b) := by
      change 2^1 ≤ 2^(2*b)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have w : N = 2^(2*b)+1 := by
      change (2^b)^2-1+2 = _
      rw [← pow_mul,Nat.mul_comm b 2]
      omega
    omega
  have exactRow := (rowInputWidth_le (2*b)).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left tfit' 3))
  rw [mul_pow,← Nat.mul_assoc 16 (2^3),show (16 : ℕ)*2^3 = 128 by decide] at exactRow
  change u+(3*(2*b)+1) ≤ 5*N ∧ u+(ControlledAddition.widthBudget (2*b)+2) ≤ 129*N^3
  dsimp only [N] at *
  omega

/-- The last symmetric-oracle stage is compiled in the native model
at a fixed depth independent of the radix. -/
def finalDepth : ℕ := 35*Manuscript.depthBound+117

/-- With polynomial input width, the independent final native
compression still has polynomial width in the same column scale. -/
theorem final_width_polynomial (C E : ℕ) :
    ∃ C' E', ∀ u M, M ≤ C*(u+2)^E →
      mainPolynomial M finalDepth*(2*M+2)^(mainExponent*(finalDepth+1)^2) ≤ C'*(u+2)^E' := by
  obtain ⟨F,_,cap⟩ := SumCosetPrep.compilerWidth_pow finalDepth
  refine ⟨(C+2)^F,E*F,fun u M width => ?_⟩
  let N := (C+2)*(u+2)^E
  have pos : 1 ≤ (u+2)^E := Nat.one_le_pow _ _ (by omega)
  have nfit : 2 ≤ N := by
    have h := Nat.mul_le_mul (show 2 ≤ C+2 by omega) pos
    simpa only [mul_one] using h
  have fits : M ≤ N := width.trans (Nat.mul_le_mul_right _ (by omega))
  exact (cap M N nfit fits).trans_eq (by dsimp [N]; rw [mul_pow,← pow_mul])

/-- The input scale of the actual native count oracle includes its
`2*b`-bit output word. Absorb that word before using the independent
constant-depth native width envelope. -/
theorem final_radix_width_polynomial (C E : ℕ) :
    ∃ C' E', ∀ b M, 1 ≤ b → M ≤ C*(RadixColumn.Size b+2*b+4)^E →
      mainPolynomial M finalDepth*(2*M+2)^(mainExponent*(finalDepth+1)^2) ≤
        C'*(RadixColumn.Size b+2)^E' := by
  obtain ⟨C',E',bound⟩ := final_width_polynomial (C*3^E) E
  refine ⟨C',E',fun b M growing width => bound (RadixColumn.Size b) M (width.trans ?_)⟩
  have bits : 2*b ≤ RadixColumn.Size b+2 := by
    rw [← radixSize_log b growing]
    exact Nat.log2_le_self _
  calc
    C*(RadixColumn.Size b+2*b+4)^E ≤ C*(3*(RadixColumn.Size b+2))^E :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [mul_pow,Nat.mul_assoc]

end DepthReduction.Uniform.ShorRadixCompilerBounds
