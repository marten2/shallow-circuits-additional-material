module

public import DepthReduction.RightKeepSectors

/-! # Sum the disjoint physical paths of an entire right fiber -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit NativeBank ProbeProgram SiteCompiler RightReadout
open Seed.Native.Spatial (complete)
noncomputable section
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)
    (unique : (rs.map OldSite.id).Nodup)

abbrev SignBits := SignPorts (rs.get i).axes.length → Bool
abbrev PathsBits := (j : Job cut ls rs i) → PathWord cut ls rs i j
abbrev RestBits := Remainder cut ls rs i unique → Bool

def packet : (Ports cut ls rs i → Bool) ≃ SignBits rs i × PathsBits cut ls rs i × RestBits cut ls rs i unique where
  toFun z := (z ∘ signPorts cut ls rs (.inr i),pathBits cut ls rs unique i z,fun p => z p.val)
  invFun t := Sum.elim (Sum.elim t.1 (fun p => t.2.1 p.1 p.2)) t.2.2 ∘ (complete (sectors cut ls rs i unique)).symm
  left_inv z := by
    funext p; obtain ⟨y,rfl⟩ := (complete (sectors cut ls rs i unique)).surjective p
    dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply]
    rcases y with (s|p)|r <;> rfl
  right_inv t := by
    let e := complete (sectors cut ls rs i unique)
    rcases t with ⟨a,b,c⟩
    apply Prod.ext
    · funext q
      change Sum.elim _ _ (e.symm (e (.inl (.inl q)))) = _
      rw [Equiv.symm_apply_apply]; rfl
    · apply Prod.ext
      · funext j p
        change Sum.elim _ _ (e.symm (e (.inl (.inr ⟨j,p⟩)))) = _
        rw [Equiv.symm_apply_apply]; rfl
      · funext p
        change Sum.elim _ _ (e.symm (e (.inr p))) = _
        rw [Equiv.symm_apply_apply]; rfl

set_option synthInstance.maxSize 4096 in
theorem sum_fiber (f : SignBits rs i → PathsBits cut ls rs i → RestBits cut ls rs i unique → ℂ) :
    (∑ z, f (z ∘ signPorts cut ls rs (.inr i)) (pathBits cut ls rs unique i z) (fun p => z p.val)) =
      ∑ s, ∑ p, ∑ r, f s p r := by
  classical
  let k := fun t : SignBits rs i × PathsBits cut ls rs i × RestBits cut ls rs i unique => f t.1 t.2.1 t.2.2
  exact ((packet cut ls rs i unique).sum_comp k).trans (by simp only [Fintype.sum_prod_type,k])

def maskEquiv (s : OldSite A) : LiveMask s.axes.length ≃ Links.Masks s where
  toFun := maskId s
  invFun m := (emittedMaskEquiv s.axes.length).symm ⟨m.val,List.mem_toFinset.mp m.property⟩
  left_inv m := (emittedMaskEquiv s.axes.length).symm_apply_apply m
  right_inv m := by
    let t : {v // v ∈ subsets s.axes.length} := ⟨m.val,List.mem_toFinset.mp m.property⟩
    exact Subtype.ext (congrArg (fun z : {v // v ∈ subsets s.axes.length} => z.val) ((emittedMaskEquiv s.axes.length).apply_symm_apply t))

def pairs (v : Wire → Bool) (x y : SignBits rs i) (m : LiveMask (rs.get i).axes.length) :=
  let sub := maskId (rs.get i) m
  ∏ e : Swap sub.val, nativePair cut ls rs i sub e v (fun a b =>
    delta (x (.inr (m,endpoint e false))) a * delta (x (.inr (m,endpoint e true))) b)
    (y (.inr (m,endpoint e false))) (y (.inr (m,endpoint e true)))

theorem all_pairs (v : Wire → Bool) (x y : SignBits rs i) :
    (∑ w : PathsBits cut ls rs i,
      (∏ g : Group rs i, groupAmplitude cut ls rs i g x y (fun t => w ⟨g.1,g.2,t⟩)) *
      ∏ j : Job cut ls rs i, RoutePath.linkWord (w j) * routeRow cut ls rs i j v (w j)) =
      ∏ m : LiveMask (rs.get i).axes.length, pairs cut ls rs i v x y m := by
  let s := rs.get i
  let F (g : Group rs i) (w : GroupWords cut ls rs i g) :=
    groupAmplitude cut ls rs i g x y w * ∏ t : Occurrences cut ls rs i g.1,
      RoutePath.linkWord (w t) * routeRow cut ls rs i ⟨g.1,g.2,t⟩ v (w t)
  calc
    _ = ∑ w : PathsBits cut ls rs i, ∏ g : Group rs i, F g (fun t => w ⟨g.1,g.2,t⟩) := by
      apply Finset.sum_congr rfl; intro w _
      rw [grouped_product cut ls rs i (fun j => RoutePath.linkWord (w j) * routeRow cut ls rs i j v (w j))]
      exact (Finset.prod_mul_distrib ..).symm
    _ = ∏ g : Group rs i, ∑ w, F g w := grouped_paths cut ls rs i F
    _ = _ := by
      rw [Fintype.prod_sigma,←(maskEquiv s).prod_comp (fun m => ∏ sw : Links.Swaps s m, ∑ w, F ⟨m,sw⟩ w)]
      apply Finset.prod_congr rfl; intro m _
      let ms := maskId s m
      rw [show (maskEquiv s) m = ms from rfl]
      rw [←(swapEquiv rs i ms).prod_comp (fun sw => ∑ w, F ⟨ms,sw⟩ w)]
      apply Finset.prod_congr rfl; intro e _
      exact (groupSum cut ls rs i ms e v x y).trans (by rw [show bitsMask rs i ms = m from bitsMask_id rs i m])

end
end DepthReduction.Pairing.Preparation.SiteReadout.Right
