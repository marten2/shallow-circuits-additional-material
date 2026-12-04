module

public import DepthReduction.RightFiberSum
public import DepthReduction.RightBasisReadout
public import DepthReduction.RightSignContraction

/-! # The measured native column on every qubit of a right-site fiber -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit NativeBank OwnerKernels ProbeProgram SiteCompiler RightReadout Slots SlotSupport
noncomputable section
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)
    (uniq : ((ls++rs).map OldSite.id).Nodup) (unique : (rs.map OldSite.id).Nodup)

private theorem row_convolve {W : Type} [DecidableEq W] [Fintype W] (f : Bit W → ℂ) (a b : Kernel W) (x : Bit W) :
    (∑ z, f z * convolve a b x z) = ∑ y, (∑ z, f z * b y z) * a x y := by
  simp only [convolve,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro z _; ring

def signMatrix (r : Wire → Bool) (y : SignBits rs i) :=
  ∑ z, signRow cut ls rs i r z * CutKernel.entries (signPre (rs.get i)) y z

private theorem sign_at_record (v out : Wire → Bool) (y : SignBits rs i) :
    signMatrix cut ls rs i out y = signMatrix cut ls rs i (Adaptive.record v out) y := by
  have eq : Adaptive.record v out ∘ signAddr rs i = out ∘ signAddr rs i := by funext u; rcases u with d|⟨m,p⟩ <;> rfl
  simp only [signMatrix,signRow,eq]

def fixed (x y : SignBits rs i) :=
  basis (x ∘ Sum.inl) (y ∘ Sum.inl) *
    ∏ m : LiveMask (rs.get i).axes.length, ∏ p : Idle (maskPositions _ m.val), delta (x (.inr (m,p.val))) (y (.inr (m,p.val)))

private theorem copy_sample (x y : Ports cut ls rs i → Bool) (clean : ∀ p, x (pathPort cut ls rs i unique p) = false)
    (g : Group rs i) :
    run (Load.localProgram cut ls rs ⟨i,g⟩) (basis fun w => x (copyLoc cut ls rs unique i ⟨g,w⟩)) (fun w => y (copyLoc cut ls rs unique i ⟨g,w⟩)) =
      groupAmplitude cut ls rs i g (x ∘ signPort cut ls rs i) (y ∘ signPort cut ls rs i)
          (fun t => pathBits cut ls rs unique i y ⟨g.1,g.2,t⟩) := by
  rcases g with ⟨m,sw⟩
  apply congrArg₂ (run (Load.localProgram cut ls rs ⟨i,m,sw⟩))
  · apply congrArg basis; funext w; rcases w with b|⟨t,p⟩
    · exact congrArg x (copyLoc_sign ..)
    · exact (congrArg x (copyLoc_path cut ls rs unique i m sw t p)).trans (clean _)
  · funext w; rcases w with b|⟨t,p⟩
    · exact congrArg y (copyLoc_sign ..)
    · exact congrArg y (copyLoc_path cut ls rs unique i m sw t p)

def pathWeight (v : Wire → Bool) (x y : SignBits rs i) (p : PathsBits cut ls rs i) :=
  (∏ g : Group rs i, groupAmplitude cut ls rs i g x y (fun t => p ⟨g.1,g.2,t⟩)) *
    ∏ j : Job cut ls rs i, RoutePath.linkWord (p j) * routeRow cut ls rs i j v (p j)

theorem fiber_column (v out : Wire → Bool) (x : Ports cut ls rs i → Bool) (clean : ∀ p, x (pathPort cut ls rs i unique p) = false) :
    let s := rs.get i
    let xs := x ∘ signPort cut ls rs i
    let rest := fun p : Remainder cut ls rs i unique => x p.val
    let read := Adaptive.record v out
    (∑ z, row cut ls rs v out (.inr i) z * probeKernel cut ls rs uniq unique (.inr i) x z) =
      (∑ y : SignBits rs i, (signMatrix cut ls rs i read y * fixed rs i xs y) * ∏ m : LiveMask s.axes.length, pairs cut ls rs i read xs y m) *
        coefficient rest (fun p => out (paperName cut ls rs p.val.val)) := by
  classical
  intro s xs rest read
  let restOut := fun p : Remainder cut ls rs i unique => out (paperName cut ls rs p.val.val)
  let post := fun (y : SignBits rs i) (p : PathsBits cut ls rs i) (r : RestBits cut ls rs i unique) =>
    ((signMatrix cut ls rs i read y * fixed rs i xs y) * pathWeight cut ls rs i read xs y p) *
      (basis rest r * coefficient r restOut)
  refine (row_convolve _ _ _ x).trans ?_
  calc
    _ = ∑ y : Ports cut ls rs i → Bool, post (y ∘ signPort cut ls rs i) (pathBits cut ls rs unique i y) (fun q => y q.val) := by
      apply Finset.sum_congr rfl; intro y _
      have b := basis_row cut ls rs uniq i unique v out y
      have j := joined_column cut ls rs unique i uniq x y clean
      refine (congrArg₂ (· * ·) b j).trans ?_
      unfold post pathWeight otherRow fixed
      rw [keep_sectors]
      simp only [copy_sample cut ls rs i unique x y clean,Finset.prod_mul_distrib]
      change (signMatrix cut ls rs i out _ * _) * _ = _
      erw [sign_at_record cut ls rs i v out (y ∘ signPort cut ls rs i)]
      dsimp only [read,xs,rest,restOut,pathBits,signPort]
      ac_rfl
    _ = ∑ y, ∑ p, ∑ r, post y p r := sum_fiber cut ls rs i unique post
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro y _
      let a := signMatrix cut ls rs i read y * fixed rs i xs y
      have sample (p : PathsBits cut ls rs i) :
          (∑ r : RestBits cut ls rs i unique, post y p r) = (a * pathWeight cut ls rs i read xs y p) * coefficient rest restOut := by
        unfold post; rw [←Finset.mul_sum]; simp [basis,ite_mul,a]
      simp only [sample,←Finset.sum_mul,←Finset.mul_sum]
      rw [show (∑ p, pathWeight cut ls rs i read xs y p) = _ from all_pairs cut ls rs i read xs y]

end
end DepthReduction.Pairing.Preparation.SiteReadout.Right
