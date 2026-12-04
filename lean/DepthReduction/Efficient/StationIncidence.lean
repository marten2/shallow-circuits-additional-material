module

public import DepthReduction.Efficient.PassSize
public import DepthReduction.Efficient.FrameIncidence
public import DepthReduction.PreIncidence

/-! # Pinning both endpoints of a six-qubit switch to its predicate -/

@[expose] public section
namespace DepthReduction.Efficient
open Bank Pairing SiteCompiler

private def key : Wire → SiteId × List ℕ × ℕ
  | .probeExit r sub _ i .. => (r,sub,i)
  | w => (owner w,[],0)

private theorem path_key (r : SiteId) (sub : List ℕ) (j i : ℕ) (t : List Wire) (sw : Switch)
    (h : sw ∈ switchedEdges ((path r sub j i).edges t))
    (e : Wire × Wire) (he : e ∈ sw.difference) (w : Wire) (hw : edgeHit w e) :
    key w = (r,sub,i) ∧ sw.control ∈ t := by
  obtain ⟨⟨c,x,y⟩,he',hc⟩ := List.mem_filterMap.mp h
  obtain ⟨u,hu,eq⟩ := Option.map_eq_some_iff.mp hc
  subst sw
  obtain rfl := List.mem_singleton.mp he
  simp only [Probe.edges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he'
  rcases he' with h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> try contradiction
  all_goals
    constructor
    · rcases (by simpa [edgeHit] using hw : w = _ ∨ w = _) with rfl|rfl <;> rfl
    · exact List.mem_of_getElem? hu

private theorem path_size (r : SiteId) (sub : List ℕ) (j i : ℕ) (t : List Wire) (test : Wire → Bool) :
    (selected (switchedEdges ((path r sub j i).edges t)) test).length ≤ 3 := by
  let xs := switchedEdges ((path r sub j i).edges t)
  have n : xs.length ≤ 3 := by
    unfold xs switchedEdges Probe.edges
    cases t[0]? <;> cases t[1]? <;> cases t[2]? <;> simp
  apply (flatten_bound _ _ 1 ?_).trans
  · simpa using (List.length_filter_le ..).trans n
  · intro sw hs
    obtain ⟨⟨c,x,y⟩,_,hc⟩ := List.mem_filterMap.mp (List.mem_filter.mp hs).1
    obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact le_rfl

variable [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}

def siteSwitches (r : OldSite α) (R : Right Wire r.axes.length) :=
  switchedEdges (probeEdges r R)

omit [DecidableEq α] in
private theorem siteSwitches_eq (r : OldSite α) (R : Right Wire r.axes.length) :
    siteSwitches r R = (subsets r.axes.length).flatMap fun sub =>
      (transpositions (2^r.axes.length) (sub.length%2 == 1)).flatMap fun sw =>
        (List.finRange (R.terms sub).length).flatMap fun (i : Fin (R.terms sub).length) =>
          switchedEdges ((path r.id (sub.map Fin.val) sw.1 i).edges ((R.terms sub).get i)) := by
  simp [siteSwitches,probeEdges,switched_flatMap]

def sixSwitches (cut : α → Bool) (ls rs : List (OldSite α)) :=
  rs.flatMap fun r => siteSwitches r (right cut ls r)

private theorem witness {sw : Switch} (hm : sw ∈ sixSwitches cut ls rs) {e : Wire × Wire}
    (he : e ∈ sw.difference) {w : Wire} (hw : edgeHit w e) :
    ∃ r ∈ rs, ∃ sub : List (Fin r.axes.length), ∃ i : Fin ((right cut ls r).terms sub).length,
      key w = (r.id,sub.map Fin.val,i.val) ∧
        owner sw.control = (decoded r.id (((right cut ls r).terms sub).get i)).1 := by
  obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp hm
  rw [siteSwitches_eq] at hs
  obtain ⟨sub,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨⟨j,k⟩,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨hk,mem⟩ := path_key _ _ _ _ _ _ hs _ he _ hw
  exact ⟨_,hr,_,_,hk,(predicate_origin cut ls r sub i).2.1 _ mem⟩

theorem selector_pin (I : Interface cut ls rs d a) (w : Wire) : ∃ id, SelectorPin w (sixSwitches cut ls rs) id := by
  classical
  by_cases hit : ∃ sw ∈ sixSwitches cut ls rs, ∃ e ∈ sw.difference, edgeHit w e
  · obtain ⟨sw,hs,e,he,hw⟩ := hit
    obtain ⟨r,hr,sub,i,hkey,_⟩ := witness hs he hw
    refine ⟨(decoded r.id (((right cut ls r).terms sub).get i)).1,⟨?_⟩⟩
    intro sw hs e he hw
    obtain ⟨s,h',sub',i',k',ho⟩ := witness hs he hw
    have eq := k'.symm.trans hkey
    obtain rfl := same_id I.rightUnique h' hr (congrArg Prod.fst eq)
    obtain rfl := List.map_injective_iff.mpr Fin.val_injective (congrArg (fun z => z.2.1) eq)
    obtain rfl := Fin.ext (congrArg (fun z => z.2.2) eq)
    exact ho
  · exact ⟨owner w,⟨fun sw hs e he hw => False.elim (hit ⟨sw,hs,e,he,hw⟩)⟩⟩

theorem station_hits (I : Interface cut ls rs d a) (w : Wire) (test : Wire → Bool) :
    (markedEdges w (sixSwitches cut ls rs) test).length ≤ stationConstant d := by
  unfold sixSwitches
  rw [edges_flat]
  apply (sparse_flatMap rs _ (fun r => r.id == (key w).1) (stationConstant d) ?_ ?_).trans
  · simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ (unique_filter rs I.rightUnique (key w).1)
  · intro r hr
    have size := Nat.pow_le_pow_right (by decide : 0 < 2) (I.rightArity r hr)
    rw [siteSwitches_eq,edges_flat]
    apply (flatten_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((subsets_size _).trans size))
    intro sub _
    rw [edges_flat]
    apply (flatten_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((swaps_size ..).trans size))
    rintro ⟨j,k⟩ _
    rw [edges_flat]
    apply (sparse_flatMap _ _ (fun i => i.val == (key w).2.2) 48 ?_ ?_).trans
    · simpa only [Nat.one_mul] using Nat.mul_le_mul_right 48 (index_hits _ (key w).2.2)
    · intro i _; exact (List.length_filter_le ..).trans ((path_size ..).trans (by decide))
    · intro i _ off
      apply List.filter_eq_nil_iff.mpr
      intro e he hw
      obtain ⟨sw,hm,he⟩ := List.mem_flatMap.mp he
      have hk := (path_key _ _ _ _ _ sw (List.mem_filter.mp hm).1 e he w hw).1
      simp [hk] at off
  · intro r _ off
    apply List.filter_eq_nil_iff.mpr
    intro e he hw
    obtain ⟨sw,hm,he⟩ := List.mem_flatMap.mp he
    obtain ⟨hs,_⟩ := List.mem_filter.mp hm
    rw [siteSwitches_eq] at hs
    obtain ⟨sub,_,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨⟨j,k⟩,_,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp hs
    have hk := (path_key _ _ _ _ _ _ hs _ he _ hw).1
    simp [hk] at off

end DepthReduction.Efficient
