module

public import DepthReduction.RightFamilyPlacement

/-! # The link-preparation column on the actual right fiber -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit NativeBank OwnerKernels ProbeProgram
noncomputable section

private theorem cleanInitial (id : Links.Id) (k : ℕ) :
    Links.initial id k (fun _ => false) = basis (fun _ => false) := by
  classical
  have live : Links.live (k := k) (fun _ => false) = fun _ => false := by funext p; simp [Links.live]
  unfold Links.initial
  rw [live,←tensor_basis]
  funext w
  have eq : w ∘ Links.region id k = (fun _ => false) ↔ w = fun _ => false := by
    constructor
    · intro v; funext p; obtain ⟨t,rfl⟩ := (Links.region id k).surjective p
      exact congrFun v t
    · rintro rfl; rfl
  simp [relabel,basis,eq]

private theorem linkVacuum (id : Links.Id) (k : ℕ) (w : Links.Region id k → Bool) :
    run (Links.prepare id k) (basis (fun _ => false)) w =
      basis (fun _ => false) (fun p => w (Links.region id k (.inl p))) * RoutePath.linkWord (w ∘ Links.region id k) := by
  rw [←cleanInitial,Links.prepared_state]
  change Links.factor _ _ _ = _
  rw [RoutePath.links_factor]
  have live : Links.live (k := k) (fun _ => false) = fun _ => false := by funext p; simp [Links.live]
  rw [live]; rfl

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (unique : (rs.map OldSite.id).Nodup)
variable (i : Fin rs.length) (uniq : ((ls++rs).map OldSite.id).Nodup)

def pathBits (x : Ports cut ls rs i → Bool) (j : Job cut ls rs i) (p : Links.Space (route cut ls rs i j).program.length) :=
  x (pathPort cut ls rs i unique ⟨j,p⟩)

/-- Every initial physical path is clean before graph links are made. The
native matrix keeps every entrance zero and implements the graph-state
phase on both halves of every link. -/
theorem link_clean (x y : Ports cut ls rs i → Bool) (clean : ∀ p, x (pathPort cut ls rs i unique p) = false) :
    linkKernel cut ls rs uniq unique (.inr i) x y =
      (∏ j : Job cut ls rs i, basis (fun _ => false) (pathBits cut ls rs unique i y j ∘ Sum.inl) *
        RoutePath.linkWord (pathBits cut ls rs unique i y j)) * idle (pathPort cut ls rs i unique) x y := by
  rw [link_entry]
  apply congrArg (· * _)
  apply Finset.prod_congr rfl; intro j _
  have vac : (fun w => x (linkLoc cut ls rs unique i ⟨j,w⟩)) = fun _ => false := by
    funext w
    obtain ⟨p,rfl⟩ := (Links.region (key cut ls rs i j) _).surjective w
    rw [linkLoc_at,clean]
  rw [vac,linkVacuum]
  have yj : ((fun w => y (linkLoc cut ls rs unique i ⟨j,w⟩)) ∘ Links.region (key cut ls rs i j) _) =
      pathBits cut ls rs unique i y j := by funext p; exact congrArg y (linkLoc_at ..)
  rw [yj]
  apply congrArg (· * _)
  apply congrArg (basis (fun _ => false))
  funext p; exact congrFun yj (.inl p)

theorem idle_eq {B T : Type} [Fintype B] (e : T ↪ B) (x y : B → Bool) :
    idle e x y = basis (fun q : Seed.Native.Spatial.Outside e => x q.val) (fun q => y q.val) := by
  classical
  by_cases all : ∀ q, q ∉ Set.range e → y q = x q
  · have eq : (fun q : Seed.Native.Spatial.Outside e => y q.val) = fun q => x q.val := funext fun q => all q q.property
    rw [basis,ite_eq_left eq]
    apply Finset.prod_eq_one; intro q _
    by_cases h : q ∈ Set.range e <;> simp [h,all]
  · push Not at all
    obtain ⟨q,away,ne⟩ := all
    have neq : (fun q : Seed.Native.Spatial.Outside e => y q.val) ≠ fun q => x q.val := fun eq => ne (congrFun eq ⟨q,away⟩)
    rw [basis,ite_eq_right neq]
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    simp [away,ne]

end
end DepthReduction.Pairing.Preparation.SiteReadout.Right
