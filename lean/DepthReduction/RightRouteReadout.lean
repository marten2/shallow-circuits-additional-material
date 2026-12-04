module

public import DepthReduction.RightRowPartition

/-! # Contracting the emitted right-site route rows on arbitrary inputs -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit NativeBank ProbeProgram
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)

/-- The actual right-fiber row on every physical entrance assignment. -/
theorem route_basis (j : Job cut ls rs i) (v : Wire → Bool) (w : Links.Port (route cut ls rs i j).program.length → Bool) :
    (∑ z, (basis w (z ∘ Sum.inl) * RoutePath.linkWord z) * routeRow cut ls rs i j v z) =
      RightReadout.routeColumn (route cut ls rs i j) v w :=
  RoutePath.path_column cut ls (rs.get i) j.1.val j.2.1.val j.2.2 v w (onNames (routeAddr cut ls rs i j))
    (onNames_at (routeAddr cut ls rs i j))

/-- All route entrances may be entangled with the measured swap pairs.
The outgoing words and every dummy link are summed simultaneously while
the joint input amplitude retains the sampled entrance bits. -/
theorem routes_with_input {J : Type} [Fintype J] [DecidableEq J] (jobs : J → Job cut ls rs i) (v : Wire → Bool)
    (ψ : ((j : J) → Links.Port (route cut ls rs i (jobs j)).program.length → Bool) → ℂ) :
    (∑ z : (j : J) → Links.Space (route cut ls rs i (jobs j)).program.length → Bool,
      ψ (fun j => z j ∘ Sum.inl) * ∏ j, RoutePath.linkWord (z j) * routeRow cut ls rs i (jobs j) v (z j)) =
    ∑ w, ψ w * ∏ j, RightReadout.routeColumn (route cut ls rs i (jobs j)) v (w j) := by
  classical
  let k (j : J) := (route cut ls rs i (jobs j)).program.length
  let I := (j : J) → Links.Port (k j) → Bool
  let B := (j : J) → Links.Space (k j) → Bool
  let choose (z : B) : I := fun j => z j ∘ Sum.inl
  let f (j : J) (z : Links.Space (k j) → Bool) := RoutePath.linkWord z * routeRow cut ls rs i (jobs j) v z
  have same (w : I) (z : B) : (∏ j, basis (w j) (z j ∘ Sum.inl)) = if choose z = w then (1 : ℂ) else 0 := by
    by_cases e : choose z = w
    · have eq (j : J) : z j ∘ Sum.inl = w j := congrFun e j
      simp [basis,e,eq]
    · obtain ⟨j,ne⟩ : ∃ j, z j ∘ Sum.inl ≠ w j := not_forall.mp (fun h => e (funext h))
      rw [ite_eq_right e]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [basis,ne]
  have expand (w : I) : (∏ j, RightReadout.routeColumn (route cut ls rs i (jobs j)) v (w j)) =
      ∑ z : B, (if choose z = w then 1 else 0) * ∏ j, f j (z j) := by
    simp only [←route_basis cut ls rs i,mul_assoc]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [←same,←Finset.prod_mul_distrib]
  simp only [expand,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  simp [ite_mul,mul_ite,choose,f]

end DepthReduction.Pairing.Preparation.SiteReadout.Right
