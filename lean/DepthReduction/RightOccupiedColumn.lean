module

public import DepthReduction.RightFiberColumn

/-! # Actual right-fiber readout on each occupied Choi component -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit NativeBank Slots SlotSupport ProbeProgram SiteCompiler RightReadout
noncomputable section
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)

abbrev siteWord (a : Fin (rs.get i).axes.length → Bool) (q : LiveMask (rs.get i).axes.length → ZMod (2^(rs.get i).axes.length)) :=
  signAssignment (rs.get i).axes.length (a,fun m p => RightReadout.hot (q m) p)

private theorem measured (v : Wire → Bool) (a : Fin (rs.get i).axes.length → Bool) (q : LiveMask (rs.get i).axes.length → ZMod (2^(rs.get i).axes.length)) :
    let xs := siteWord rs i a q
    (∑ y : SignBits rs i, (signMatrix cut ls rs i v y * fixed rs i xs y) *
      ∏ m : LiveMask (rs.get i).axes.length, pairs cut ls rs i v xs y m) =
      measuredColumn cut ls rs i v a q := by
  classical
  intro xs
  let n := (rs.get i).axes.length
  let hotW := LiveMask n → Fin (2^n) → Bool
  let F (b : Fin n → Bool) (y : hotW) := signMatrix cut ls rs i v (signAssignment n (b,y)) *
    ∏ m : LiveMask n, nativeMatrix cut ls rs i (maskId (rs.get i) m) v (q m) (y m)
  let G (word : SignBits rs i) := (signMatrix cut ls rs i v word * fixed rs i xs word) * ∏ m, pairs cut ls rs i v xs word m
  refine ((signAssignment n).sum_comp G).symm.trans ?_
  rw [Fintype.sum_prod_type]
  have each (b : Fin n → Bool) (y : hotW) : G (signAssignment n (b,y)) = if b=a then F b y else 0 := by
    let d (m : LiveMask n) := ∏ p : Idle (maskPositions n m.val), delta (RightReadout.hot (q m) p.val) (y m p.val)
    let p (m : LiveMask n) := pairs cut ls rs i v xs (signAssignment n (b,y)) m
    have col (m : LiveMask n) : nativeMatrix cut ls rs i (maskId (rs.get i) m) v (q m) (y m) = p m * d m := rfl
    change (_ * (basis a b * ∏ m, d m)) * (∏ m, p m) = _
    by_cases h : b=a
    · rw [ite_eq_left h,basis,ite_eq_left h,one_mul]
      simp only [F,col,Finset.prod_mul_distrib]; ring
    · simp [basis,h]
  simp only [each]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

/-- Physical formula on one resource component, retaining the Hadamard
coefficient on every spectator. All actual link, copy, basis, graph and
measurement matrices occur on the left. -/
theorem occupied (uniq : ((ls++rs).map OldSite.id).Nodup) (unique : (rs.map OldSite.id).Nodup)
    (v out : Wire → Bool) (x : Ports cut ls rs i → Bool) (a : Fin (rs.get i).axes.length → Bool)
    (q : LiveMask (rs.get i).axes.length → ZMod (2^(rs.get i).axes.length))
    (input : x ∘ signPort cut ls rs i = siteWord rs i a q) (clean : ∀ p, x (pathPort cut ls rs i unique p) = false) :
    (∑ z, row cut ls rs v out (.inr i) z * probeKernel cut ls rs uniq unique (.inr i) x z) =
      measuredColumn cut ls rs i (Adaptive.record v out) a q * coefficient (fun p : Remainder cut ls rs i unique => x p.val)
        (fun p => out (paperName cut ls rs p.val.val)) := by
  exact (fiber_column cut ls rs i uniq unique v out x clean).trans (by rw [input,measured])

private theorem vacuum {W : Type} [Fintype W] (x y : W → Bool) (clean : ∀ w, x w = false) :
    coefficient x y = scale ^ Fintype.card W := by
  rw [show x = (fun _ => false) from funext clean]
  simp [coefficient,phase]

/-- All spectator Hadamard factors are independent of the chosen Choi
component when these unused physical coordinates start clean. -/
theorem occupied_clean (uniq : ((ls++rs).map OldSite.id).Nodup) (unique : (rs.map OldSite.id).Nodup)
    (v out : Wire → Bool) (x : Ports cut ls rs i → Bool) (a : Fin (rs.get i).axes.length → Bool)
    (q : LiveMask (rs.get i).axes.length → ZMod (2^(rs.get i).axes.length))
    (input : x ∘ signPort cut ls rs i = siteWord rs i a q) (clean : ∀ p, x (pathPort cut ls rs i unique p) = false)
    (unused : ∀ p : Remainder cut ls rs i unique, x p.val = false) :
    (∑ z, row cut ls rs v out (.inr i) z * probeKernel cut ls rs uniq unique (.inr i) x z) =
      measuredColumn cut ls rs i (Adaptive.record v out) a q * scale ^ Fintype.card (Remainder cut ls rs i unique) := by
  refine (occupied cut ls rs i uniq unique v out x a q input clean).trans ?_
  apply congrArg (_ * ·)
  exact vacuum _ _ unused

end
end DepthReduction.Pairing.Preparation.SiteReadout.Right
