module
public import DepthReduction.PairingFourier

/-! # Values of the private copies written by a generated junction -/

@[expose] public section
namespace DepthReduction.Pairing.Fourier
open Bank Junction

private def events (rows : List (Row Wire)) (v : Wire → Bool) :=
  rows.flatMap fun r => r.targets.map fun w => (w,eval r.label v)

private def lookup (xs : List (Wire × Bool)) (w : Wire) :=
  parity (xs.map fun e => (w == e.1) && e.2)

private theorem lookup_cat (xs ys : List (Wire × Bool)) (w : Wire) :
    lookup (xs++ys) w = xor (lookup xs w) (lookup ys w) := by
  induction xs with
  | nil => simp [lookup,parity]
  | cons a xs ih =>
    change xor _ (lookup (xs++ys) w) = xor (xor _ (lookup xs w)) _
    rw [ih,Bool.xor_assoc]

private theorem lookup_targets (ws : List Wire) (v : Bool) (w : Wire) :
    lookup (ws.map (fun a => (a,v))) w = (v && Junction.Fourier.mask id ws w) := by
  induction ws with
  | nil => simp [lookup,parity,Junction.Fourier.mask]
  | cons a xs ih =>
    change xor ((w == a) && v) (lookup _ w) = (v && xor (decide (w = a)) (Junction.Fourier.mask id xs w))
    rw [ih]
    by_cases e : w = a <;> cases v <;> simp [e,beq_eq_false_iff_ne.mpr]

private theorem labels_lookup (rows : List (Row Wire)) (v : Wire → Bool) (w : Wire) :
    Junction.Fourier.labels id rows v w = lookup (events rows v) w := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change xor (eval r.label v && _) (Junction.Fourier.labels id rs v w) = lookup (_ ++ _) w
    rw [lookup_cat,lookup_targets,ih]
    rfl

private theorem lookup_off (xs : List (Wire × Bool)) (w : Wire) (off : w ∉ xs.map Prod.fst) :
    lookup xs w = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ne : w ≠ a.1 := by intro h; exact off (by simp [h])
    change xor ((w == a.1) && a.2) (lookup xs w) = _
    rw [ih (fun h => off (by simp [h]))]; simp [beq_eq_false_iff_ne.mpr ne]

private theorem lookup_hit (xs : List (Wire × Bool)) (w : Wire) (b : Bool)
    (nd : (xs.map Prod.fst).Nodup) (hit : (w,b) ∈ xs) : lookup xs w = b := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have n := List.nodup_cons.mp nd
    change xor ((w == a.1) && a.2) (lookup xs w) = b
    rcases List.mem_cons.mp hit with e|h
    · obtain rfl := e
      rw [lookup_off _ _ n.1]; simp
    · have ne : w ≠ a.1 := by
        intro e; exact n.1 (e ▸ List.mem_map.mpr ⟨(w,b),h,rfl⟩)
      rw [ih n.2 h]; simp [beq_eq_false_iff_ne.mpr ne]

/-- A private wire with a unique physical address carries its owner's row
label after the Fourier transform. -/
theorem value_of_owned (rows : List (Row Wire)) (v : Wire → Bool) (r : Row Wire) (hr : r ∈ rows)
    (w : Target rows) (hw : w.val ∈ r.targets) (distinct : (rows.flatMap Row.targets).Nodup) :
    Junction.Fourier.labels (Function.Embedding.subtype (· ∈ targetNames rows)) rows v w = eval r.label v := by
  change Junction.Fourier.labels id rows v w.val = _
  rw [labels_lookup]
  apply lookup_hit
  · simpa [events,List.map_flatMap,List.map_map,Function.comp_def] using distinct
  · exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨w.val,hw,rfl⟩⟩

private def copies (s : OldSite A) (ds : List (Option SiteId)) :=
  (List.finRange s.axes.length).flatMap fun (i : Fin s.axes.length) => ds.map (Wire.write s.id i ·)

private theorem copies_ok (s : OldSite A) (ds : List (Option SiteId)) (nd : ds.Nodup) :
    (copies s ds).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · exact fun i _ => nd.map (fun _ _ h => (Wire.write.inj h).2.2)
  · apply (List.nodup_finRange _).imp
    intro a b ne
    apply List.disjoint_iff_ne.mpr
    rintro _ ha _ hb eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact ne (Fin.ext (Wire.write.inj eq).2.1)

private theorem copies_owner (s : OldSite A) (ds : List (Option SiteId)) {w : Wire}
    (h : w ∈ copies s ds) : owner w = s.id := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
  rfl

private theorem sites_ok (ss : List (OldSite A)) (ds : OldSite A → List (Option SiteId))
    (sites : (ss.map OldSite.id).Nodup) (hd : ∀ s ∈ ss, (ds s).Nodup) :
    (ss.flatMap fun s => copies s (ds s)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · exact fun s h => copies_ok _ _ (hd s h)
  · apply (List.pairwise_map.mp sites).imp
    intro a b ne
    apply List.disjoint_iff_ne.mpr
    rintro _ ha _ hb rfl
    exact ne ((copies_owner a _ ha).symm.trans (copies_owner b _ hb))

variable {A : Type*} [DecidableEq A]

private theorem destinations_nodup (cut : A → Bool) (s : OldSite A) (rs : List (OldSite A))
    (nd : (rs.map OldSite.id).Nodup) : (destinations cut s rs).Nodup := by
  unfold destinations
  rw [List.nodup_cons]
  constructor
  · simp
  · have sub : ((rs.filter (fun r => r.axes.any fun a => cut a && s.axes.contains a)).map OldSite.id).Nodup := nd.sublist (List.filter_sublist.map OldSite.id)
    simpa only [List.map_map,Function.comp_def] using sub.map (Option.some_injective _)

omit [DecidableEq A] in
private theorem ids_apart (ls rs : List (OldSite A)) (unique : ((ls++rs).map OldSite.id).Nodup)
    {s r : OldSite A} (hs : s ∈ ls) (hr : r ∈ rs) : s.id ≠ r.id := by
  rw [List.map_append,List.nodup_append'] at unique
  exact List.disjoint_iff_ne.mp unique.2.2 _ (List.mem_map.mpr ⟨s,hs,rfl⟩) _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

/-- Every private write address in a physical pairing junction belongs to
exactly one row. The port is unique even when the active monomials repeat. -/
theorem distinct_targets (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (unique : ((ls++rs).map OldSite.id).Nodup) :
    ((makeBlock outer inner ls rs prev).rows.flatMap Row.targets).Nodup := by
  let L (s : OldSite A) := copies s (destinations inner s rs)
  let R (s : OldSite A) := copies s [none]
  have nils : (ls.flatMap fun s => (List.finRange s.axes.length).flatMap (fun _ => ([] : List Wire))) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => List.flatMap_eq_nil_iff.mpr (by simp)
  have eq : ((makeBlock outer inner ls rs prev).rows.flatMap Row.targets) = ls.flatMap L ++ rs.flatMap R := by
    simp only [makeBlock,assembleBlock,List.flatMap_append,List.flatMap_assoc,List.flatMap_map,L,R,copies,
      leftRow,rightRow,nativeRow,List.map_cons,List.map_nil,nils,List.append_nil]
  rw [eq,List.nodup_append']
  have h := unique
  rw [List.map_append,List.nodup_append'] at h
  refine ⟨sites_ok _ _ h.1 (fun s _ => destinations_nodup inner s rs h.2.1),
    sites_ok _ _ h.2.1 (by simp),?_⟩
  apply List.disjoint_iff_ne.mpr
  rintro _ hu _ hv rfl
  obtain ⟨s,hs,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨r,hr,hv⟩ := List.mem_flatMap.mp hv
  exact ids_apart ls rs unique hs hr ((copies_owner s _ hu).symm.trans (copies_owner r _ hv))

theorem supported_value (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (unique : ((ls++rs).map OldSite.id).Nodup) (v out : Wire → Bool) :
    let rows := (makeBlock outer inner ls rs prev).rows
    out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype (· ∈ targetNames rows)) rows v →
      ∀ r ∈ rows, ∀ w ∈ r.targets, out w = eval r.label v := by
  intro rows supported r hr w hw
  let q : Target rows := ⟨w,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,hw⟩)⟩
  exact (congrFun supported q).trans (value_of_owned rows v r hr q hw (distinct_targets _ _ _ _ _ unique))

/-- Every receiving site and the local port obtain the very same corrected
left Bell label. The polynomial may be used by any number of right probes. -/
theorem left_destination (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (unique : ((ls++rs).map OldSite.id).Nodup) (v out : Wire → Bool) (s : OldSite A) (hs : s ∈ ls)
    (i : Fin s.axes.length) (dst : Option SiteId) (hd : dst ∈ destinations inner s rs) :
    let rows := (makeBlock outer inner ls rs prev).rows
    out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype (· ∈ targetNames rows)) rows v →
      out (.write s.id i dst) = xor (v (.source s.id i))
        (Junction.parity ((incoming outer prev s.axes[i]).map (fun f => eval f.expand v))) := by
  intro rows supported
  let row := leftRow s (destinations inner s rs) (blockSwitches inner ls rs) i (incoming outer prev s.axes[i])
  have hr : row ∈ rows := List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩))
  have hw : Wire.write s.id i dst ∈ row.targets := List.mem_map.mpr ⟨dst,hd,rfl⟩
  rw [supported_value outer inner ls rs prev unique v out supported row hr _ hw]
  simp [row,Row.label,leftRow,eval_add,eval_lit,Junction.eval_sum,Function.comp_def]

/-- A right site's private target contains its native Bell X label. -/
theorem right_write (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (unique : ((ls++rs).map OldSite.id).Nodup) (v out : Wire → Bool) (s : OldSite A) (hs : s ∈ rs)
    (i : Fin s.axes.length) :
    let rows := (makeBlock outer inner ls rs prev).rows
    out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype (· ∈ targetNames rows)) rows v →
      out (.write s.id i none) = v (.source s.id i) := by
  intro rows supported
  let row := rightRow s (blockSwitches inner ls rs) i
  have hr : row ∈ rows := List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩))
  have hw : Wire.write s.id i none ∈ row.targets := List.mem_singleton_self _
  rw [supported_value outer inner ls rs prev unique v out supported row hr _ hw]
  simp [row,Row.label,rightRow,lit,sum,eval]

end DepthReduction.Pairing.Fourier
