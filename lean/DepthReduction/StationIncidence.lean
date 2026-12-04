module

public import DepthReduction.WriteIncidence

/-! # Counting switched matching endpoints before the Hadamards -/

@[expose] public section

namespace DepthReduction.Pairing
open Bank SiteCompiler

/-- The receiver, subset and predicate index suffice to identify the source
of a station selector. Different rails and hops share this projection. -/
private def stationKey : Wire → SiteId × List ℕ × ℕ
  | .station r sub _ i .. => (r,sub,i)
  | w => (owner w,[],0)

def edgeHit (w : Wire) (e : Wire × Wire) := w == e.1 || w == e.2

def markedEdges (w : Wire) (all : List Switch) (test : Wire → Bool) :=
  (selected all test).filter (edgeHit w)

theorem edges_flat (w : Wire) (test : Wire → Bool) (xs : List β) (f : β → List Switch) :
    markedEdges w (xs.flatMap f) test = xs.flatMap fun x => markedEdges w (f x) test := by
  simp only [markedEdges,select_flatMap,List.filter_flatMap]

variable [DecidableEq α]

private theorem route_key (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    (sub : List (Fin r.axes.length)) (j : ℕ) (i : Fin ((right cut ls r).terms sub).length)
    {sw : Switch} (h : sw ∈ routeSwitches ((right cut ls r).route sub j i))
    {w : Wire} {e : Wire × Wire} (he : e ∈ sw.difference) (hw : edgeHit w e) :
    stationKey w = (r.id,sub.map Fin.val,i.val) ∧
      owner sw.control = (decoded r.id (((right cut ls r).terms sub).get i)).1 := by
  obtain ⟨⟨v,hop⟩,hh,rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨u,k⟩,mem,eq⟩ := List.mem_map.mp hh
  cases eq
  constructor
  · obtain ⟨rail,_,h⟩ := List.mem_flatMap.mp he
    obtain ⟨p,_,h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rcases (by simpa [edgeHit] using hw : w = _ ∨ w = _) with rfl|rfl <;> rfl
  · apply (predicate_origin cut ls r sub i).2.1
    exact (List.mem_zipIdx mem).2.2 ▸ List.getElem_mem _

private theorem witnessKey {cut : α → Bool} {ls rs : List (OldSite α)} {w : Wire} {sw : Switch}
    (hs : sw ∈ blockSwitches cut ls rs) {e : Wire × Wire} (he : e ∈ sw.difference) (hw : edgeHit w e) :
    ∃ r ∈ rs, ∃ sub : List (Fin r.axes.length), ∃ i : Fin ((right cut ls r).terms sub).length,
      stationKey w = (r.id,sub.map Fin.val,i.val) ∧
      owner sw.control = (decoded r.id (((right cut ls r).terms sub).get i)).1 := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hs
  obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨j,k⟩,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
  exact ⟨r,hr,sub,i,route_key cut ls r sub j i h he hw⟩

/-- Across the entire block all switch differences containing one physical
endpoint have selector literals belonging to the same old site. -/
theorem station_source {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}
    (I : Interface cut ls rs d a) (w : Wire) :
    ∃ id : SiteId, ∀ sw ∈ blockSwitches cut ls rs, ∀ e ∈ sw.difference, edgeHit w e → owner sw.control = id := by
  classical
  by_cases existsHit : ∃ sw ∈ blockSwitches cut ls rs, ∃ e ∈ sw.difference, edgeHit w e
  · obtain ⟨sw0,m0,e0,h0,hit0⟩ := existsHit
    obtain ⟨r,hr,sub,i,key,_⟩ := witnessKey m0 h0 hit0
    refine ⟨(decoded r.id (((right cut ls r).terms sub).get i)).1,?_⟩
    intro sw hm e he hit
    obtain ⟨v,hv,sub',i',key',ownerEq⟩ := witnessKey hm he hit
    have eq := key'.symm.trans key
    obtain rfl := same_id I.rightUnique hv hr (congrArg Prod.fst eq)
    obtain rfl := List.map_injective_iff.mpr Fin.val_injective (congrArg (fun z => z.2.1) eq)
    obtain rfl := Fin.ext (congrArg (fun z => z.2.2) eq)
    exact ownerEq
  · exact ⟨owner w,fun sw hs e he h => False.elim (existsHit ⟨sw,hs,e,he,h⟩)⟩

def stationConstant (d : ℕ) := 2^d*(2^d*48)

theorem Interface.station_hits {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}
    (I : Interface cut ls rs d a) (w : Wire) (test : Wire → Bool) :
    (markedEdges w (blockSwitches cut ls rs) test).length ≤ stationConstant d := by
  unfold blockSwitches
  rw [edges_flat]
  apply (sparse_flatMap rs _ (fun r => r.id == (stationKey w).1) (stationConstant d) ?_ ?_).trans
  · simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ (unique_filter rs I.rightUnique (stationKey w).1)
  · intro r hr
    have size := Nat.pow_le_pow_right (by decide : 0 < 2) (I.rightArity r hr)
    unfold switches stationConstant
    rw [edges_flat]
    apply (flatten_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((subsets_size _).trans size))
    intro sub _
    rw [edges_flat]
    apply (flatten_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((swaps_size ..).trans size))
    rintro ⟨j,k⟩ _
    rw [edges_flat]
    apply (sparse_flatMap _ _ (fun i => i.val == (stationKey w).2.2) 48 ?_ ?_).trans
    · simpa only [Nat.one_mul] using Nat.mul_le_mul_right 48 (index_hits _ (stationKey w).2.2)
    · intro i _; exact (List.length_filter_le ..).trans (route_edges ..)
    · intro i _ off
      apply List.filter_eq_nil_iff.mpr
      intro e he hit
      obtain ⟨sw,hm,he⟩ := List.mem_flatMap.mp he
      have key := (route_key cut ls r sub j i (List.mem_filter.mp hm).1 he hit).1
      simp [key] at off
  · intro r hr off
    apply List.filter_eq_nil_iff.mpr
    intro e he hit
    obtain ⟨sw,hm,he⟩ := List.mem_flatMap.mp he
    obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp (List.mem_filter.mp hm).1
    obtain ⟨⟨j,k⟩,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
    have key := (route_key cut ls r sub j i h he hit).1
    simp [key] at off

end DepthReduction.Pairing
