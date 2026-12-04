module

public import DepthReduction.ProbeLinks

/-! # Simultaneous preparation of every routed predicate in a pairing block

The finite index contains exactly a numbered receiving site, an emitted
subset, an actual transposition and one occurrence of a predicate monomial.
Distinct indices are decoded from the physical measurement addresses.
-/

@[expose] public section
namespace DepthReduction.ProbeProgram.Links
open Circuit Pairing Preparation SiteCompiler FamilyPreparation
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

abbrev Masks (s : OldSite A) := ↥((subsets s.axes.length).toFinset)
abbrev Swaps (s : OldSite A) (m : Masks s) :=
  ↥(((transpositions (2^s.axes.length) (m.val.length%2 == 1)).map Prod.fst).toFinset)
abbrev Jobs := (i : Fin rs.length) × (m : Masks (rs.get i)) ×
  Swaps (rs.get i) m × Fin (((right cut ls (rs.get i)).terms m.val).length)

abbrev jobKey (j : Jobs cut ls rs) :=
  header cut ls (rs.get j.1) j.2.1.val j.2.2.1.val j.2.2.2
abbrev jobRoute (j : Jobs cut ls rs) :=
  emitted cut ls (rs.get j.1) j.2.1.val j.2.2.1.val j.2.2.2

theorem jobRoute_mem (j : Jobs cut ls rs) : jobRoute cut ls rs j ∈ routes (right cut ls (rs.get j.1)) := by
  rcases j with ⟨i,m,sw,p⟩
  obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp (List.mem_toFinset.mp sw.property)
  apply List.mem_flatMap.mpr
  refine ⟨m.val,List.mem_toFinset.mp m.property,List.mem_flatMap.mpr ⟨(a,b),hab,?_⟩⟩
  apply List.mem_map.mpr
  change a = sw.val at e
  exact ⟨p,by simp,by simp [jobRoute,emitted,e]⟩

theorem key_injective (unique : (rs.map OldSite.id).Nodup) : Function.Injective (jobKey cut ls rs) := by
  rintro ⟨i,m,sw,p⟩ ⟨j,t,uv,q⟩ eq
  have site := congrArg Id.site eq
  have ij : i = j := by
    let a : Fin (rs.map OldSite.id).length := ⟨i,by simp⟩
    let b : Fin (rs.map OldSite.id).length := ⟨j,by simp⟩
    change (rs.get i).id = (rs.get j).id at site
    have e : (rs.map OldSite.id).get a = (rs.map OldSite.id).get b := by simpa [a,b] using site
    exact Fin.ext (congrArg (fun v : Fin (rs.map OldSite.id).length => v.val) (unique.get_inj_iff.mp e))
  subst j
  have mask := congrArg Id.subset eq
  have mt : m = t := Subtype.ext (List.map_injective_iff.mpr Fin.val_injective mask)
  subst t
  have same : sw = uv := Subtype.ext (congrArg Id.swap eq)
  subst uv
  have pq : p = q := Fin.ext (congrArg Id.predicate eq)
  subst q
  rfl

def owner : Wire → Option Id
  | .station s sub sw pred .. | .probeExit s sub sw pred .. => some ⟨s,sub,sw,pred⟩
  | _ => none

theorem owner_name (id : Id) (k : ℕ) (w : Space k) : owner (name id k w) = some id := by
  have node (h : ℕ) (p : Port k) : owner (inputName id k h p) = some id := by
    unfold inputName; split <;> rfl
  rcases w with p|⟨i,p⟩|⟨i,p⟩
  · exact node ..
  · rfl
  · exact node ..

abbrev JobArea (j : Jobs cut ls rs) : Type := Region (jobKey cut ls rs j) (jobRoute cut ls rs j).program.length

noncomputable def jobLocation (j : Jobs cut ls rs) : JobArea cut ls rs j ↪ PaperRaw cut ls rs :=
  location cut ls rs (rs.get j.1) j.2.1.val j.2.2.1.val j.2.2.2 (rs.get_mem j.1) (jobRoute_mem cut ls rs j)

theorem jobLocation_name (j : Jobs cut ls rs) (w : JobArea cut ls rs j) :
    paperName cut ls rs (jobLocation cut ls rs j w) = w.val := location_name ..

variable (unique : (rs.map OldSite.id).Nodup)

noncomputable def jobsLocation : ((j : Jobs cut ls rs) × JobArea cut ls rs j) ↪ PaperRaw cut ls rs where
  toFun z := jobLocation cut ls rs z.1 z.2
  inj' := by
    rintro ⟨j,w⟩ ⟨i,u⟩ eq
    have e : w.val = u.val := (jobLocation_name cut ls rs j w).symm.trans
      ((congrArg (paperName cut ls rs) eq).trans (jobLocation_name cut ls rs i u))
    have own (j : Jobs cut ls rs) (w : JobArea cut ls rs j) : owner w.val = some (jobKey cut ls rs j) := by
      obtain ⟨q,hq⟩ := w.property
      rw [←hq,owner_name]
    have eqj := key_injective cut ls rs unique (Option.some.inj
      ((own j w).symm.trans ((congrArg owner e).trans (own i u))))
    subst i
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext e))

noncomputable def jobList := (Finset.univ : Finset (Jobs cut ls rs)).toList

noncomputable def blockLinks : Program (PaperRaw cut ls rs) :=
  FamilyPreparation.program (JobArea cut ls rs) (jobsLocation cut ls rs unique)
    (jobList cut ls rs) (Finset.nodup_toList _)
    (fun j => prepare (jobKey cut ls rs j) (jobRoute cut ls rs j).program.length)

theorem blockLinks_depth : depth (blockLinks cut ls rs unique) ≤ 3 := by
  apply program_depth
  intro j _
  exact (costs _ _).1.le

noncomputable def factor (k : ℕ) (ab : Bool → Bool) (v : Space k → Bool) : ℂ :=
  NativeBank.basis (live ab) (v ∘ Sum.inl) *
    (Slots.scale^(2*Count k) * ∏ i : Link k, Slots.phase (v (.inr (.inl i)) && v (.inr (.inr i))))

noncomputable def prepared (id : Id) (k : ℕ) (ab : Bool → Bool) : Ket (Region id k) :=
  relabel (region id k) (factor k ab)

theorem prepared_state (id : Id) (k : ℕ) (ab : Bool → Bool) :
    run (prepare id k) (initial id k ab) = prepared id k ab := by
  rw [prepare,initial,rename_run,parallel_run,run_nil]
  apply congrArg (relabel (region id k))
  funext w
  change _ * run (links k) _ _ = _
  rw [links_exact]
  rfl

/-- All probe links in an actual block are prepared concurrently. The input
and output of every dummy path and every untouched physical qubit are kept. -/
theorem blockLinks_exact (ab : Jobs cut ls rs → Bool → Bool)
    (φ : Ket (FamilyPreparation.Unused (JobArea cut ls rs) (jobsLocation cut ls rs unique)
      (jobList cut ls rs) (Finset.nodup_toList _))) :
    let js := jobList cut ls rs
    let e := FamilyPreparation.layout (JobArea cut ls rs) (jobsLocation cut ls rs unique) js (Finset.nodup_toList _)
    run (blockLinks cut ls rs unique)
      (relabel e (tensor (product (JobArea cut ls rs) (fun j =>
        initial (jobKey cut ls rs j) (jobRoute cut ls rs j).program.length (ab j)) js) φ)) =
      relabel e (tensor (product (JobArea cut ls rs) (fun j =>
        prepared (jobKey cut ls rs j) (jobRoute cut ls rs j).program.length (ab j)) js) φ) := by
  dsimp only
  have h := program_exact (JobArea cut ls rs) (jobsLocation cut ls rs unique)
    (jobList cut ls rs) (Finset.nodup_toList _)
    (fun j => prepare (jobKey cut ls rs j) (jobRoute cut ls rs j).program.length)
    (fun j => initial (jobKey cut ls rs j) (jobRoute cut ls rs j).program.length (ab j)) φ
  exact h.trans (by simp only [prepared_state])

end DepthReduction.ProbeProgram.Links
