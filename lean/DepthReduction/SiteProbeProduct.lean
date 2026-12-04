module

public import DepthReduction.OwnerKernels
public import DepthReduction.SiteReadoutPartition

/-! # The native link, XX/ZZ loading and matching basis stages by sign site -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout
open Circuit OwnerKernels NativeBank ProbeProgram
noncomputable section
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
variable (uniq : ((ls++rs).map OldSite.id).Nodup) (right : (rs.map OldSite.id).Nodup)

private theorem ownerIndex (q : PaperRaw cut ls rs) (i : Index ls rs)
    (h : owner (paperName cut ls rs q) = (site ls rs i).id) : ((layout cut ls rs uniq).symm q).1 = i := by
  obtain ⟨⟨k,w⟩,rfl⟩ := (layout cut ls rs uniq).surjective q
  rw [Equiv.symm_apply_apply]
  exact site_unique ls rs uniq (w.property.symm.trans h)

private theorem linkOwner {id : Links.Id} {k : ℕ} (q : Links.Space k) : owner (Links.name id k q) = id.site := by
  have h := Links.owner_name id k q
  generalize Links.name id k q = w at h ⊢
  cases w <;> simp [Links.owner] at h
  all_goals rw [←h]; rfl

def linkKernel (i : Index ls rs) : Kernel (Fiber cut ls rs i) :=
  piece (Fiber cut ls rs) (layout cut ls rs uniq) (Links.JobArea cut ls rs)
    (Links.jobsLocation cut ls rs right) (Links.jobList cut ls rs) (Finset.nodup_toList _)
    (fun j => Links.prepare (Links.jobKey cut ls rs j) (Links.jobRoute cut ls rs j).program.length)
    (fun j => Sum.inr j.1) i

private theorem linkScope (j : Links.Jobs cut ls rs) (w : Links.JobArea cut ls rs j) :
    ((layout cut ls rs uniq).symm (Links.jobsLocation cut ls rs right ⟨j,w⟩)).1 = Sum.inr j.1 := by
  apply ownerIndex
  change owner (paperName cut ls rs (Links.jobLocation cut ls rs j w)) = _
  rw [Links.jobLocation_name]
  obtain ⟨port,eq⟩ := w.property
  rw [← eq]
  exact linkOwner port

theorem linkKernel_exact : factors (Fiber cut ls rs) (layout cut ls rs uniq)
    (fun x y => run (Links.blockLinks cut ls rs right) (basis x) y) (linkKernel cut ls rs uniq right) := by
  exact family _ _ _ _ _ _ _ _ (linkScope cut ls rs uniq right)

def copyKernel (i : Index ls rs) : Kernel (Fiber cut ls rs i) :=
  piece (Fiber cut ls rs) (layout cut ls rs uniq) (Load.Area cut ls rs)
    (Load.disjointPlacement cut ls rs right) (Load.groupList rs) (Finset.nodup_toList _) (Load.localProgram cut ls rs)
    (fun j => Sum.inr j.1) i

private theorem copyScope (j : Load.Group rs) (w : Load.Area cut ls rs j) :
    ((layout cut ls rs uniq).symm (Load.disjointPlacement cut ls rs right ⟨j,w⟩)).1 = Sum.inr j.1 := by
  apply ownerIndex
  change owner (paperName cut ls rs (Load.placement cut ls rs (rs.get j.1) j.2.1 j.2.2 (rs.get_mem j.1) w)) = _
  rw [Load.placement_name]
  rcases w with b|⟨p,b⟩
  · rfl
  · exact linkOwner (Sum.inl b)

theorem copyKernel_exact : factors (Fiber cut ls rs) (layout cut ls rs uniq)
    (fun x y => run (Load.allCopies cut ls rs right) (basis x) y) (copyKernel cut ls rs uniq right) := by
  exact family _ _ _ _ _ _ _ _ (copyScope cut ls rs uniq right)

def basisKernel (stationH : Bool) (i : Index ls rs) (x y : Bit (Fiber cut ls rs i)) : ℂ :=
  ∏ q : Fiber cut ls rs i, if q.val ∈ BlockBasis.ports cut ls rs stationH then Slots.scale * Slots.phase (x q && y q)
    else if y q = x q then 1 else 0

theorem basisKernel_exact (stationH : Bool) : factors (Fiber cut ls rs) (layout cut ls rs uniq)
    (fun x y => run (BlockBasis.program cut ls rs stationH) (basis x) y) (basisKernel cut ls rs stationH) := by
  intro x y
  apply (BlockBasis.basis_action cut ls rs stationH x y).trans
  rw [CutKernel.entries,← (layout cut ls rs uniq).prod_comp,Fintype.prod_sigma]
  rfl

def probeKernel (i : Index ls rs) : Kernel (Fiber cut ls rs i) :=
  convolve (convolve (linkKernel cut ls rs uniq right i) (copyKernel cut ls rs uniq right i)) (basisKernel cut ls rs false i)

theorem probeKernel_exact : factors (Fiber cut ls rs) (layout cut ls rs uniq)
    (fun x y => run (Links.blockLinks cut ls rs right ++ Load.allCopies cut ls rs right ++ BlockBasis.program cut ls rs false)
      (basis x) y) (probeKernel cut ls rs uniq right) := by
  let ls₁ := Links.blockLinks cut ls rs right
  let ls₂ := Load.allCopies cut ls rs right
  have first : factors (Fiber cut ls rs) (layout cut ls rs uniq) (fun x y => run (ls₁++ls₂) (basis x) y)
      (fun i => convolve (linkKernel cut ls rs uniq right i) (copyKernel cut ls rs uniq right i)) := by
    intro x y
    apply (program_comp ls₁ ls₂ x y).trans
    exact compose _ _ (linkKernel_exact cut ls rs uniq right) (copyKernel_exact cut ls rs uniq right) x y
  intro x y
  apply (program_comp (ls₁++ls₂) (BlockBasis.program cut ls rs false) x y).trans
  exact compose _ _ first (basisKernel_exact cut ls rs uniq false) x y

theorem left_probeKernel (i : Fin ls.length) :
    probeKernel cut ls rs uniq right (.inl i) = basisKernel cut ls rs false (.inl i) := by
  have links : linkKernel cut ls rs uniq right (.inl i) = fun x y => basis x y := by
    funext x y; exact empty_piece _ _ _ _ _ _ _ _ (linkScope cut ls rs uniq right) _ (by simp) x y
  have copies : copyKernel cut ls rs uniq right (.inl i) = fun x y => basis x y := by
    funext x y; exact empty_piece _ _ _ _ _ _ _ _ (copyScope cut ls rs uniq right) _ (by simp) x y
  rw [probeKernel,links,copies,convolve_id,convolve_id]

end
end DepthReduction.Pairing.Preparation.SiteReadout
