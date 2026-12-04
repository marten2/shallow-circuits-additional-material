module

public import DepthReduction.Manuscript.ClassicalSlices

/-! # Width envelopes for the classical NC consequences -/

@[expose] public section

namespace DepthReduction.Manuscript.Classical

open Circuit Assembly
open Exact.ThresholdLayer (writeMove)
open scoped Nat

noncomputable section

private theorem scale_pow (N : ℕ) : N ≤ 2^(N.log2+1) := by
  simpa only [Nat.log2_eq_log_two,Nat.succ_eq_add_one] using
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le

/-- The unrolled width has a single exponential with a quadratic exponent
in the Boolean depth plus the binary logarithm of the padded width. -/
theorem nc_unrolled_width {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (ls : List (BinaryLayer I)) (output : O → I) :
    let N := Fintype.card I+Fintype.card O+2
    let B := ls.length+N.log2+1
    ∃ (a : Paper.Composition.Register) (p : Program ((I ⊕ O) ⊕ a.Wire)),
      Clean p (· ∘ xorWrite (networkOutput ls output)) ∧ depth p ≤ depthBound ∧
      Fintype.card ((I ⊕ O) ⊕ a.Wire) ≤
        widthConstant * 2^((1856+ordinaryExponent*230^2)*B^2) := by
  intro N B
  obtain ⟨a,p,cl,dp,wp⟩ := nc_oracle_unrolled (unroll ls ∘ output)
  have ex : evalTrees (unroll ls ∘ output) = networkOutput ls output := funext (unroll_exact ls output)
  rw [ex] at cl
  refine ⟨a,p,cl,dp,wp.trans ?_⟩
  unfold ordinaryPolynomial mainPolynomial
  generalize ordinaryExponent = F
  generalize widthConstant = C
  let d := ls.length
  let k := N.log2+1
  let n := Fintype.card I
  let m := Fintype.card O
  let M := n+m*(2*2^d)
  let D := 215*d+5+2*(2*Nat.clog 2 (n+m*2^d)+1)
  have kpos : 1 ≤ k := by dsimp [k]; omega
  have Bpos : 1 ≤ B := by dsimp [B]; omega
  have scl : n+m+2 ≤ 2^k := scale_pow N
  have cd : Nat.clog 2 (n+m*2^d) ≤ k+d := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have b : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    calc
      _ ≤ n*2^d + m*2^d := Nat.add_le_add (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left n b) le_rfl
      _ = (n+m)*2^d := by rw [Nat.add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have dd : D+1 ≤ 230*B := by
    dsimp [D,B,d,k] at *
    omega
  have mm : M+1 ≤ 2^(2*B) := by
    have H : 1 ≤ 2^(d+1) := Nat.one_le_pow _ _ (by decide)
    have h : M+1 ≤ (n+m+2)*2^(d+1) := by
      have ep : 2*2^d = 2^(d+1) := (pow_succ' _ _).symm
      dsimp only [M]
      rw [ep]
      calc
        _ = (n+1)+m*2^(d+1) := by omega
        _ ≤ (n+1)*2^(d+1)+m*2^(d+1) :=
          Nat.add_le_add (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n+1) H) le_rfl
        _ ≤ _ := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (by omega)
    have pp := Nat.mul_le_mul_right (2^(d+1)) scl
    rw [← pow_add] at pp
    exact h.trans (pp.trans (Nat.pow_le_pow_right (by decide) (by dsimp [B,d,k] at *; omega)))
  have d2 : D+1 ≤ 2^(230*B) :=
    (Nat.lt_two_pow_self (n := D+1)).le.trans (Nat.pow_le_pow_right (by decide) dd)
  have poly : ((M+1)*(D+1))^8 ≤ 2^(1856*B) := by
    have e : (2*B+230*B)*8 = 1856*B := by omega
    calc
      _ ≤ (2^(2*B)*2^(230*B))^8 := Nat.pow_le_pow_left (Nat.mul_le_mul mm d2) _
      _ = _ := by rw [← pow_add,← pow_mul,e]
  have sq : (D+1)^2 ≤ 230^2*B^2 :=
    (Nat.pow_le_pow_left dd 2).trans_eq (mul_pow 230 B 2)
  have power : F*(D+1)^2 ≤ F*230^2*B^2 :=
    (Nat.mul_le_mul_left F sq).trans_eq (Nat.mul_assoc _ _ _).symm
  have monoE : 1856*B ≤ 1856*B^2 := by
    apply Nat.mul_le_mul_left
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 1 ≤ 2)
  have pa : ((M+1)*(D+1))^8 ≤ 2^(1856*B^2) :=
    poly.trans (Nat.pow_le_pow_right (by decide : 0 < 2) monoE)
  have pb : 2^(F*(D+1)^2) ≤ 2^(F*230^2*B^2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) power
  change C*((M+1)*(D+1))^8 * 2^(F*(D+1)^2) ≤ C*2^((1856+F*230^2)*B^2)
  calc
    _ ≤ C*2^(1856*B^2)*2^(F*230^2*B^2) := Nat.mul_le_mul (Nat.mul_le_mul_left C pa) pb
    _ = _ := by
      rw [mul_assoc, ← pow_add, ← Nat.add_mul]

private theorem slice_width (n N b : ℕ) (nN : n ≤ N) (n₂ : 2 ≤ N) (pos : 1 ≤ b)
    (short : b^2 ≤ N.log2) :
    ordinaryPolynomial (n*(2*2^b)) (215*b+5) * 2^(ordinaryExponent*(215*b+6)^2) ≤
      (widthConstant*663^8)*N^(24+ordinaryExponent*221^2) := by
  unfold ordinaryPolynomial mainPolynomial
  generalize ordinaryExponent = F
  generalize widthConstant = C
  have bb : b ≤ b^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 2)
  have bN : b ≤ N := bb.trans (short.trans (Nat.log2_le_self N))
  have pN : 2^b ≤ N :=
    (Nat.pow_le_pow_right (by decide) (bb.trans short)).trans (Nat.log2_self_le (by omega))
  have m : n*(2*2^b)+1 ≤ 3*N^2 := by
    have main : n*(2*2^b) ≤ N*(2*N) := Nat.mul_le_mul nN (Nat.mul_le_mul_left _ pN)
    have nSquare : 1 ≤ N^2 := Nat.one_le_pow _ _ (by omega)
    rw [pow_two] at *
    nlinarith
  have d : 215*b+6 ≤ 221*N := by omega
  have dep : (215*b+6)^2 ≤ 221^2*N.log2 := by
    have h := Nat.pow_le_pow_left (show 215*b+6 ≤ 221*b by omega) 2
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ short)
  have power : 2^(F*(215*b+6)^2) ≤ N^(F*221^2) := by
    refine (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ dep)).trans ?_
    have e : F*(221^2*N.log2) = N.log2*(F*221^2) := by ring
    rw [e,pow_mul]
    exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have product : (n*(2*2^b)+1)*(215*b+5+1) ≤ 663*N^3 := by
    exact (Nat.mul_le_mul m d).trans_eq (by ring)
  have poly : ((n*(2*2^b)+1)*(215*b+5+1))^8 ≤ 663^8*N^24 := by
    calc
      _ ≤ (663*N^3)^8 := Nat.pow_le_pow_left product _
      _ = _ := by rw [mul_pow,← pow_mul]
  change C*((n*(2*2^b)+1)*(215*b+5+1))^8 *
      2^(F*(215*b+6)^2) ≤ (C*663^8)*N^(24+F*221^2)
  calc
    _ ≤ C*(663^8*N^24)*N^(F*221^2) := Nat.mul_le_mul (Nat.mul_le_mul_left C poly) power
    _ = _ := by rw [← mul_assoc C, mul_assoc (C*663^8), ← pow_add]

private theorem counted_width {n m W r d C E : ℕ} (rD : r ≤ d)
    (w : W ≤ r*(C*(n+m+2)^E)) :
    n+m+W ≤ (1+C)*(n+m+2+d)^(E+1) := by
  let S := n+m+2+d
  have pos : 0 < S := by dsimp [S]; omega
  have nS : n+m ≤ S := by dsimp [S]; omega
  have hs : d ≤ S := Nat.le_add_left _ _
  have hn : n+m ≤ S^(E+1) := nS.trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ E+1 by omega))
  change n+m+W ≤ (1+C)*S^(E+1)
  rw [Nat.add_mul,one_mul]
  apply Nat.add_le_add hn
  apply w.trans
  calc
    _ ≤ S*(C*S^E) := Nat.mul_le_mul (rD.trans hs)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
    _ = _ := by rw [pow_succ]; ac_rfl

/-- The polynomial-width slicing specialization. The depth is
twice the number of square-root-logarithmic slices times the per-slice
bound, followed by the one-clock final readout. -/
theorem nc_sliced_polynomial {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (ls : List (BinaryLayer I)) (output : O → I) :
    let N := Fintype.card I+Fintype.card O+2
    let b := N.log2.sqrt
    let r := ls.length ⌈/⌉ b
    ∃ (a : Paper.Composition.Register) (p : Program ((I ⊕ O) ⊕ a.Wire)),
      Clean p (· ∘ writeMove (networkOutput ls output)) ∧ depth p ≤ 2*r*(depthBound+2)+1 ∧
      Fintype.card ((I ⊕ O) ⊕ a.Wire) ≤
        (1+widthConstant*663^8)*(N+ls.length)^(25+ordinaryExponent*221^2) := by
  intro N b r
  have n₂ : 2 ≤ N := by dsimp [N]; omega
  have nlog : 0 < N.log2 := (Nat.le_log2 (by omega)).2 n₂
  have pos : 0 < b := Nat.sqrt_pos.2 nlog
  have fits : ls.length ≤ r*b := by
    simpa only [r,smul_eq_mul,Nat.mul_comm] using le_smul_ceilDiv (b := ls.length) pos
  obtain ⟨A,p,clean,dep,w⟩ := nc_oracle_sliced ls output b r fits
  refine ⟨A,p,clean,dep,?_⟩
  have bound := slice_width (Fintype.card I) N b (by dsimp [N]; omega) n₂ pos (Nat.sqrt_le' _)
  have h : Fintype.card A.Wire ≤ r*((widthConstant*663^8)*N^(24+ordinaryExponent*221^2)) :=
    w.trans (Nat.mul_le_mul_left _ bound)
  have rm : r ≤ ls.length := (ceilDiv_le_iff_le_mul pos).mpr
    (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right ls.length (show 1 ≤ b from pos))
  have exp : 25+ordinaryExponent*221^2 = (24+ordinaryExponent*221^2)+1 := by omega
  rw [exp,Fintype.card_sum,Fintype.card_sum]
  exact counted_width rm h

end

end DepthReduction.Manuscript.Classical
