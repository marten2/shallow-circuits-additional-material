module

public import DepthReduction.IndexedOwnerKernel
public import DepthReduction.RightRowPartition

/-! # Restrict the physically placed link and copy families to one right sign site -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit OwnerKernels NativeBank ProbeProgram SiteCompiler
noncomputable section
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
variable (unique : (rs.map OldSite.id).Nodup) (i : Fin rs.length)

abbrev Group := (m : Links.Masks (rs.get i)) × Links.Swaps (rs.get i) m

def linkLoc : ((j : Job cut ls rs i) × Links.JobArea cut ls rs ⟨i,j⟩) ↪ Ports cut ls rs i :=
  ((Equiv.sigmaCongrRight fun j => (Links.region (key cut ls rs i j) _).symm).toEmbedding).trans
    (pathPort cut ls rs i unique)

theorem linkLoc_at (j : Job cut ls rs i) (p : Links.Space (route cut ls rs i j).program.length) :
    linkLoc cut ls rs unique i ⟨j,Links.region (key cut ls rs i j) _ p⟩ = pathPort cut ls rs i unique ⟨j,p⟩ := by
  change pathPort cut ls rs i unique ⟨j, (Links.region _ _).symm (Links.region _ _ p)⟩ = _
  rw [Equiv.symm_apply_apply]

private theorem linkLoc_raw (j : Job cut ls rs i) (w : Links.JobArea cut ls rs ⟨i,j⟩) :
    (linkLoc cut ls rs unique i ⟨j,w⟩).val = Links.jobsLocation cut ls rs unique ⟨⟨i,j⟩,w⟩ := by
  obtain ⟨p,rfl⟩ := (Links.region (key cut ls rs i j) _).surjective w
  apply raw_injective cut ls rs
  rw [linkLoc_at,pathPort_name]
  exact (Links.jobLocation_name cut ls rs ⟨i,j⟩ (Links.region _ _ p)).symm

theorem link_range : Set.range (linkLoc cut ls rs unique i) = Set.range (pathPort cut ls rs i unique) := by
  ext q; constructor
  · rintro ⟨⟨j,w⟩,rfl⟩
    obtain ⟨p,rfl⟩ := (Links.region _ _).surjective w
    exact ⟨⟨j,p⟩,(linkLoc_at ..).symm⟩
  · rintro ⟨⟨j,p⟩,rfl⟩
    exact ⟨⟨j,Links.region _ _ p⟩,linkLoc_at ..⟩

private theorem designated (id : Links.Id) (k : ℕ) (p : Links.Space k) : owner (Links.name id k p) = id.site := by
  have h := Links.owner_name id k p
  generalize Links.name id k p = w at h ⊢
  cases w <;> simp [Links.owner] at h
  all_goals exact congrArg Links.Id.site h

def copyLoc : ((g : Group rs i) × Load.Area cut ls rs ⟨i,g⟩) ↪ Ports cut ls rs i where
  toFun p := ⟨Load.disjointPlacement cut ls rs unique ⟨⟨i,p.1⟩,p.2⟩,by
    rw [show paperName cut ls rs (Load.disjointPlacement cut ls rs unique ⟨⟨i,p.1⟩,p.2⟩) =
      Load.portName cut ls (rs.get i) p.1.1 p.1.2 p.2 from Load.placement_name cut ls rs (rs.get i) p.1.1 p.1.2 (rs.get_mem i) p.2]
    rcases p with ⟨⟨m,sw⟩,b|⟨t,p⟩⟩
    · rfl
    · exact designated (Links.header cut ls (rs.get i) m.val sw.val t) _ (.inl p)⟩
  inj' := by
    rintro ⟨g,p⟩ ⟨h,q⟩ eq
    have same := (Load.disjointPlacement cut ls rs unique).injective (a₁ := ⟨⟨i,g⟩,p⟩) (a₂ := ⟨⟨i,h⟩,q⟩) (congrArg Subtype.val eq)
    cases same; rfl

theorem copyLoc_path (m : Links.Masks (rs.get i)) (sw : Links.Swaps (rs.get i) m)
    (t : Load.Pred cut ls (rs.get i) m) (p : Links.Port (Load.paths cut ls (rs.get i) m sw t)) :
    copyLoc cut ls rs unique i ⟨⟨m,sw⟩, .inr ⟨t,p⟩⟩ = pathPort cut ls rs i unique ⟨⟨m,sw,t⟩,.inl p⟩ := by
  apply Subtype.ext; apply raw_injective cut ls rs
  change paperName cut ls rs (Load.placement cut ls rs (rs.get i) m sw (rs.get_mem i) _) = _
  rw [Load.placement_name,pathPort_name]; rfl

def bitsMask (m : Links.Masks (rs.get i)) :=
  (emittedMaskEquiv (rs.get i).axes.length).symm ⟨m.val,List.mem_toFinset.mp m.property⟩

omit [DecidableEq A] in
theorem bitsMask_sub (m : Links.Masks (rs.get i)) : maskPositions _ (bitsMask rs i m).val = m.val :=
  congrArg Subtype.val ((emittedMaskEquiv (rs.get i).axes.length).apply_symm_apply _)

def signEndpoint (m : Links.Masks (rs.get i)) (sw : Links.Swaps (rs.get i) m) (b : Bool) : SignPorts (rs.get i).axes.length :=
  .inr (bitsMask rs i m, ⟨Load.position (rs.get i) m sw b,(Load.position_bounds ..).2 b⟩)

theorem copyLoc_sign (m : Links.Masks (rs.get i)) (sw : Links.Swaps (rs.get i) m) (b : Bool) :
    copyLoc cut ls rs unique i ⟨⟨m,sw⟩,.inl b⟩ = signPorts cut ls rs (.inr i) (signEndpoint rs i m sw b) := by
  apply Subtype.ext; apply raw_injective cut ls rs
  change paperName cut ls rs (Load.placement cut ls rs (rs.get i) m sw (rs.get_mem i) _) = _
  rw [Load.placement_name]
  refine Eq.trans ?_ (signPorts_name cut ls rs (.inr i) (signEndpoint rs i m sw b)).symm
  change Wire.lateBell _ (m.val.map Fin.val) _ = Wire.lateBell _ ((maskPositions _ (bitsMask rs i m).val).map Fin.val) _
  rw [bitsMask_sub]; rfl

variable (uniq : ((ls++rs).map OldSite.id).Nodup)

open scoped Classical in
def idle {B T : Type} [Fintype B] (e : T ↪ B) (x y : B → Bool) : ℂ :=
  ∏ q : B, if q ∈ Set.range e then 1 else if y q = x q then 1 else 0

open scoped Classical in
theorem link_entry (x y : Ports cut ls rs i → Bool) :
    linkKernel cut ls rs uniq unique (.inr i) x y =
      (∏ j : Job cut ls rs i,
        run (Links.prepare (key cut ls rs i j) _) (basis fun w => x (linkLoc cut ls rs unique i ⟨j,w⟩))
          (fun w => y (linkLoc cut ls rs unique i ⟨j,w⟩))) * idle (pathPort cut ls rs i unique) x y := by
  rw [←show idle (linkLoc cut ls rs unique i) x y = idle (pathPort cut ls rs i unique) x y by
    unfold idle; apply Finset.prod_congr rfl; intro q _
    by_cases yes : q ∈ Set.range (pathPort cut ls rs i unique)
    · exact (ite_eq_left ((link_range cut ls rs unique i).symm ▸ yes)).trans (ite_eq_left yes).symm
    · exact (ite_eq_right ((link_range cut ls rs unique i).symm ▸ yes)).trans (ite_eq_right yes).symm]
  exact right_piece (Fiber cut ls rs) (layout cut ls rs uniq) (Job cut ls rs) (Links.JobArea cut ls rs)
    _ _ (linkLoc cut ls rs unique) (linkLoc_raw cut ls rs unique) i x y

theorem copy_entry (x y : Ports cut ls rs i → Bool) :
    copyKernel cut ls rs uniq unique (.inr i) x y =
      (∏ g : Group rs i, run (Load.localProgram cut ls rs ⟨i,g⟩)
        (basis fun w => x (copyLoc cut ls rs unique i ⟨g,w⟩)) (fun w => y (copyLoc cut ls rs unique i ⟨g,w⟩))) *
          idle (copyLoc cut ls rs unique i) x y :=
  right_piece (Fiber cut ls rs) (layout cut ls rs uniq) (Group rs) (Load.Area cut ls rs) _ _ (copyLoc cut ls rs unique)
    (fun _ _ _ => rfl) i x y

end
end DepthReduction.Pairing.Preparation.SiteReadout.Right
