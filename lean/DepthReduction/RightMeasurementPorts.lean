module

public import DepthReduction.SiteMeasurementPorts
public import DepthReduction.ProbeFamily

/-! # Physical sign and probe coordinates of a right-site readout -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open SiteCompiler ProbeProgram
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)

abbrev Job := (m : Links.Masks (rs.get i)) × Links.Swaps (rs.get i) m × Fin (((right cut ls (rs.get i)).terms m.val).length)
abbrev key (j : Job cut ls rs i) := Links.jobKey cut ls rs ⟨i,j⟩
abbrev route (j : Job cut ls rs i) := Links.jobRoute cut ls rs ⟨i,j⟩
abbrev Paths := (j : Job cut ls rs i) × Links.Space (route cut ls rs i j).program.length
abbrev Ports := Fiber cut ls rs (.inr i)
abbrev Sectors := SignPorts (rs.get i).axes.length ⊕ Paths cut ls rs i

def pathName (p : Paths cut ls rs i) := Links.name (key cut ls rs i p.1) _ p.2

private theorem designated (k : Links.Id) (n : ℕ) (x : Links.Space n) :
    Pairing.owner (Links.name k n x) = k.site := by
  have own := Links.owner_name k n x
  generalize Links.name k n x = w at own ⊢
  cases w <;> simp [Links.owner] at own
  all_goals exact congrArg Links.Id.site own

theorem path_present (x : Paths cut ls rs i) : ∃ q : Ports cut ls rs i, paperName cut ls rs q.val = pathName cut ls rs i x := by
  let j : Links.Jobs cut ls rs := ⟨i,x.1⟩
  let p := Links.region (key cut ls rs i x.1) _ x.2
  let q := Links.jobLocation cut ls rs j p
  have eq : paperName cut ls rs q = pathName cut ls rs i x := Links.jobLocation_name cut ls rs j p
  exact ⟨⟨q,(congrArg Pairing.owner eq).trans (designated ..)⟩,eq⟩

private theorem pathId (j : Job cut ls rs i) (w : Links.Space (route cut ls rs i j).program.length) :
    Links.owner (pathName cut ls rs i ⟨j,w⟩) = some (key cut ls rs i j) := Links.owner_name ..

theorem pathName_injective (unique : (rs.map OldSite.id).Nodup) : Function.Injective (pathName cut ls rs i) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ e
  have id := Option.some.inj ((pathId cut ls rs i j x).symm.trans ((congrArg Links.owner e).trans (pathId cut ls rs i k y)))
  have same : (Sigma.mk i j : Links.Jobs cut ls rs) = ⟨i,k⟩ := Links.key_injective cut ls rs unique id
  have jk : j = k := (Sigma.mk.inj_iff.mp same).2.eq
  subst k
  exact congrArg (Sigma.mk j) (Links.name_injective _ _ e)

noncomputable def pathPort (unique : (rs.map OldSite.id).Nodup) : Paths cut ls rs i ↪ Ports cut ls rs i where
  toFun x := (path_present cut ls rs i x).choose
  inj' _ _ e := pathName_injective cut ls rs i unique
    ((path_present cut ls rs i _).choose_spec.symm.trans
      ((congrArg (fun q : Ports cut ls rs i => paperName cut ls rs q.val) e).trans (path_present cut ls rs i _).choose_spec))

theorem pathPort_name (unique : (rs.map OldSite.id).Nodup) (x : Paths cut ls rs i) :
    paperName cut ls rs (pathPort cut ls rs i unique x).val = pathName cut ls rs i x :=
  (path_present cut ls rs i _).choose_spec

/-- Every initial rail, outgoing relay and next input or dummy exit is
disjoint from all the other routes and the sign-site readout qubits. -/
noncomputable def sectors (unique : (rs.map OldSite.id).Nodup) : Sectors cut ls rs i ↪ Ports cut ls rs i where
  toFun := Sum.elim (signPorts cut ls rs (.inr i)) (pathPort cut ls rs i unique)
  inj' := by
    have apart (x : SignPorts (rs.get i).axes.length) (y : Paths cut ls rs i) :
        signPorts cut ls rs (.inr i) x ≠ pathPort cut ls rs i unique y := by
      intro eq
      have h := congrArg Links.owner ((signPorts_name cut ls rs (.inr i) x).symm.trans
        ((congrArg (fun q : Ports cut ls rs i => paperName cut ls rs q.val) eq).trans (pathPort_name cut ls rs i unique y)))
      have no : Links.owner (signWire (rs.get i) false x) = none := by rcases x with a|⟨m,p⟩ <;> rfl
      change Links.owner (signWire (rs.get i) false x) = Links.owner (pathName cut ls rs i y) at h
      rw [no,pathId cut ls rs i y.1 y.2] at h; cases h
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl ((signPorts cut ls rs (.inr i)).injective eq)
    · exact (apart x y eq).elim
    · exact (apart y x eq.symm).elim
    · exact congrArg Sum.inr ((pathPort cut ls rs i unique).injective eq)


private theorem swaps_nodup (n : ℕ) (odd : Bool) : ((transpositions n odd).map Prod.fst).Nodup := by
  simpa [transpositions,List.map_map,Function.comp_def] using (List.nodup_range (n := n)).filter (fun j => j < SiteCompiler.A n odd j)

private theorem grouped (xs : List α) (f : α → List ℂ) :
    (xs.flatMap f).prod = (xs.map fun a => (f a).prod).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

/-- The indexed register allocates exactly one independent path factor for
every generated subset, swap and predicate occurrence. -/
theorem route_product (f : ProbeProgram.Route Wire → ℂ) :
    ((routes (right cut ls (rs.get i))).map f).prod =
      ∏ j : Job cut ls rs i, f (route cut ls rs i j) := by
  let s := rs.get i
  let R := right cut ls s
  rw [Fintype.prod_sigma]
  have subset : (subsets s.axes.length).Nodup := (List.nodup_finRange _).sublists.filter _
  let inside (sub : List (Fin s.axes.length)) := ((transpositions (2^s.axes.length) (sub.length%2==1)).map
    (fun p => ((List.finRange (R.terms sub).length).map (fun j => f (R.route sub p.1 j))).prod)).prod
  have lhs : ((routes R).map f).prod = ((subsets s.axes.length).map inside).prod := by
    simp [routes,inside,List.map_flatMap,grouped,List.map_map,Function.comp_def]
  rw [lhs,←List.prod_toFinset _ subset,Finset.prod_subtype]
  apply Finset.prod_congr rfl; intro m _
  let ts := transpositions (2^s.axes.length) (m.val.length%2==1)
  let F (j : ℕ) := ((List.finRange (R.terms m.val).length).map (fun t => f (R.route m.val j t))).prod
  have one : inside m.val = ((ts.map Prod.fst).map F).prod := by simp [inside,F,ts,List.map_map,Function.comp_def]
  change inside m.val = _
  rw [one,←List.prod_toFinset F (swaps_nodup (2^s.axes.length) (m.val.length%2==1)),Finset.prod_subtype,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro sw _
  rw [←List.ofFn_eq_map,List.prod_ofFn]
  all_goals intros; simp
  all_goals rfl

end DepthReduction.Pairing.Preparation.SiteReadout.Right
