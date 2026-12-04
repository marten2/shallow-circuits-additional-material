module

public import DepthReduction.Manuscript.Main
public import DepthReduction.Efficient.Direct144Envelopes

/-! # The common ordinary and bounded-spread compiler interface -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit

/-- A clean compiler with a single depth cap and explicit uniform width
envelopes for its two source presentations. The width counts all wires. -/
structure DepthCompiler where
  hStar : ℕ
  widthFactor : ℕ
  ordinaryExponent : ℕ
  spreadExponent : ℕ
  ordinary : ∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
    Paper.implementsWithin p hStar
      (widthFactor*((n+1)*(p.length+1))^8 * 2^(ordinaryExponent*(p.length+1)^2))
  spread : ∀ (n b : ℕ) (s : Source n), s.Sparse b →
    Paper.implementsWithin s.program hStar
      (widthFactor*((n+1)*(s.tDepth+1))^8 * (b+2)^(spreadExponent*(s.tDepth+1)^2))

namespace DepthCompiler

def ordinaryWidth (C : DepthCompiler) (n d : ℕ) : ℕ :=
  C.widthFactor*((n+1)*(d+1))^8 * 2^(C.ordinaryExponent*(d+1)^2)

def spreadWidth (C : DepthCompiler) (n d b : ℕ) : ℕ :=
  C.widthFactor*((n+1)*(d+1))^8 * (b+2)^(C.spreadExponent*(d+1)^2)

theorem ordinaryWidth_mono (C : DepthCompiler) {n N d D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    C.ordinaryWidth n d ≤ C.ordinaryWidth N D := by
  unfold ordinaryWidth
  gcongr

theorem spreadWidth_mono (C : DepthCompiler) {n N d D b B : ℕ}
    (hn : n ≤ N) (hd : d ≤ D) (hb : b ≤ B) :
    C.spreadWidth n d b ≤ C.spreadWidth N D B := by
  unfold spreadWidth
  gcongr
  omega

/-- The compiler used by the existing manuscript consequences. -/
def manuscript : DepthCompiler where
  hStar := depthBound
  widthFactor := Assembly.widthConstant
  ordinaryExponent := Assembly.ordinaryExponent
  spreadExponent := Assembly.mainExponent
  ordinary := main.1
  spread := main.2

private theorem scale_width (a n d : ℕ) :
    a*((n+1)*(7*d+1))^8 ≤ (a*7^8)*((n+1)*(d+1))^8 := by
  have h : (n+1)*(7*d+1) ≤ 7*((n+1)*(d+1)) := by
    rw [Nat.mul_left_comm 7]
    apply Nat.mul_le_mul_left
    omega
  calc
    _ ≤ a*(7*((n+1)*(d+1)))^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [mul_pow,Nat.mul_assoc]

/-- The optimized compiler. The spread clause accepts the manuscript
source, including inverse T gates via its checked lowering. -/
noncomputable def direct144 : DepthCompiler where
  hStar := 144
  widthFactor := (5000000*Efficient.poly144Scale^4)*7^8
  ordinaryExponent := Efficient.exp144
  spreadExponent := 98*Efficient.spreadExp144
  ordinary n p ho := by
    obtain ⟨R,q,hq,dq,wq⟩ := Efficient.direct_144_envelopes.1 n p ho
    refine ⟨R,q,hq,dq.trans (min_le_right ..),wq.trans ?_⟩
    unfold Efficient.poly144
    rw [← Nat.mul_assoc 5000000]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    have h : 1 ≤ 7^8 := by decide
    exact (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (5000000*Efficient.poly144Scale^4) h)
  spread n b s h := by
    obtain ⟨R,q,hq,dq,wq⟩ := Efficient.direct_144_manuscript s h
    refine ⟨R,q,hq,dq.trans (min_le_right ..),wq.trans ?_⟩
    unfold Efficient.poly144
    rw [← Nat.mul_assoc 5000000]
    exact Nat.mul_le_mul_right _ (scale_width _ _ _)

end DepthCompiler
end DepthReduction.Manuscript
