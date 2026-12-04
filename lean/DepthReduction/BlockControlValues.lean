module

public import DepthReduction.BlockExternal
public import DepthReduction.PrivateLabels

/-! # Values of the external controls on a supported transcript -/

@[expose] public section

namespace DepthReduction.Pairing.Preparation.External
open Junction Bank
variable {A : Type} [DecidableEq A]

private def key (id : SiteId) (j : ℕ) (s : OldSite A) (i : Fin s.axes.length) :=
  (id == s.id) && (j == i.val)

private theorem total_congr (xs : List ι) (f g : ι → Bool) (h : ∀ i ∈ xs, f i = g i) :
    total xs f = total xs g := congrArg parity (List.map_congr_left h)

private theorem total_zero (xs : List ι) : total xs (fun _ => false) = false := by
  induction xs with | nil => rfl | cons h t ih => exact (Bool.false_xor _).trans ih

private theorem masked_unhit (xs : List ι) (get : ι → κ) (x : κ) [BEq κ] [LawfulBEq κ] (f : ι → Bool)
    (off : x ∉ xs.map get) : total xs (fun i => f i && (x == get i)) = false := by
  rw [← total_zero xs]
  apply total_congr; intro i hi
  have ne : x ≠ get i := by rintro rfl; exact off (List.mem_map.mpr ⟨i,hi,rfl⟩)
  simp [beq_eq_false_iff_ne.mpr ne]

private theorem masked_hit (xs : List ι) (get : ι → κ) [BEq κ] [LawfulBEq κ] (f : ι → Bool)
    (nd : (xs.map get).Nodup) (i : ι) (hi : i ∈ xs) :
    total xs (fun z => f z && (get i == get z)) = f i := by
  induction xs with
  | nil => contradiction
  | cons u xs ih =>
    have uniq : get u ∉ xs.map get := (List.nodup_cons.mp nd).1
    rcases List.mem_cons.mp hi with eq|h
    · subst i
      change xor (f u && (get u == get u)) (total xs _) = f u
      rw [masked_unhit _ _ _ _ uniq]
      simp
    · have ne : get i ≠ get u := by rintro e; exact uniq (List.mem_map.mpr ⟨i,h,e⟩)
      change xor (f u && (get i == get u)) (total xs _) = _
      rw [ih (List.nodup_cons.mp nd).2 h,beq_eq_false_iff_ne.mpr ne]
      simp

omit [DecidableEq A] in
private theorem rows_for (ss : List (OldSite A)) (lab : (s : OldSite A) → Fin s.axes.length → Bool)
    (id : SiteId) (j : ℕ) :
    axesTotal ss (fun s i => lab s i && key id j s i) =
      total ss (fun s => total (List.finRange s.axes.length) (fun i => lab s i && (j == i.val)) && (id == s.id)) := by
  apply total_congr; intro s _
  cases hit : id == s.id
  · simp only [key,hit,Bool.false_and,Bool.and_false,total_zero]
  · simp [key,hit]

omit [DecidableEq A] in
private theorem axes_miss (ss : List (OldSite A)) (lab : (s : OldSite A) → Fin s.axes.length → Bool)
    (id : SiteId) (j : ℕ) (off : id ∉ ss.map OldSite.id) :
    axesTotal ss (fun s i => lab s i && key id j s i) = false := by
  rw [rows_for]; exact masked_unhit ss OldSite.id id _ off

omit [DecidableEq A] in
private theorem axes_hit (ss : List (OldSite A)) (lab : (s : OldSite A) → Fin s.axes.length → Bool)
    (s : OldSite A) (i : Fin s.axes.length) (hs : s ∈ ss) (nd : (ss.map OldSite.id).Nodup) :
    axesTotal ss (fun t j => lab t j && key s.id i.val t j) = lab s i := by
  rw [rows_for,masked_hit ss OldSite.id (fun p => total (List.finRange p.axes.length) (fun u => lab p u && (i.val == u.val))) nd s hs]
  apply masked_hit _ Fin.val (lab s) _ i (by simp)
  exact (List.nodup_finRange _).map Fin.val_injective

omit [DecidableEq A] in
private theorem pure_off (ss : List (OldSite A)) : axesTotal ss (fun _ _ => false) = false := by
  simp [axesTotal,total_zero]

omit [DecidableEq A] in
private theorem unpack {ls rs : List (OldSite A)} (unique : ((ls++rs).map OldSite.id).Nodup) :
    (ls.map OldSite.id).Nodup ∧ (rs.map OldSite.id).Nodup ∧
    ∀ s ∈ ls, ∀ r ∈ rs, s.id ≠ r.id := by
  rw [List.map_append,List.nodup_append'] at unique
  refine ⟨unique.1,unique.2.1,?_⟩
  intro s hs r hr e
  exact List.disjoint_iff_ne.mp unique.2.2 s.id (List.mem_map.mpr ⟨s,hs,rfl⟩) r.id (List.mem_map.mpr ⟨r,hr,rfl⟩) e

private theorem left_ctl (outer : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A) (v : Wire → Bool)
    (unique : ((ls++rs).map OldSite.id).Nodup) (s : OldSite A) (hs : s ∈ ls) (i : Fin s.axes.length) (dst : Option SiteId) :
    controls outer ls rs prev v (.write s.id i dst) = leftLabel outer prev s i v := by
  obtain ⟨nd,_,different⟩ := unpack unique
  have off : s.id ∉ rs.map OldSite.id := by
    rintro h; obtain ⟨r,hr,e⟩ := List.mem_map.mp h; exact different _ hs _ hr e.symm
  change xor (xor (axesTotal ls _) (axesTotal rs _)) (axesTotal ls _) = _
  have diff (u : SiteId) (a : ℕ) := beq_eq_false_iff_ne.mpr (show Wire.write s.id i dst ≠ .pauliZ u a by intro h; cases h)
  simp only [writeTest,diff,Bool.and_false,pure_off,Bool.xor_false]
  exact (congrArg₂ xor (axes_hit ls (fun t j => leftLabel outer prev t j v) s i hs nd)
    (axes_miss rs (fun t j => v (.source t.id j)) s.id i off)).trans (Bool.xor_false _)

private theorem right_ctl (outer : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A) (v : Wire → Bool)
    (unique : ((ls++rs).map OldSite.id).Nodup) (s : OldSite A) (hs : s ∈ rs) (i : Fin s.axes.length) (dst : Option SiteId) :
    controls outer ls rs prev v (.write s.id i dst) = v (.source s.id i) := by
  obtain ⟨_,nd,different⟩ := unpack unique
  have off : s.id ∉ ls.map OldSite.id := by
    rintro h; obtain ⟨r,hr,e⟩ := List.mem_map.mp h; exact different _ hr _ hs e
  change xor (xor (axesTotal ls _) (axesTotal rs _)) (axesTotal ls _) = _
  have diff (u : SiteId) (a : ℕ) := beq_eq_false_iff_ne.mpr (show Wire.write s.id i dst ≠ .pauliZ u a by intro h; cases h)
  simp only [writeTest,diff,Bool.and_false,pure_off,Bool.xor_false]
  exact (congrArg₂ xor (axes_miss ls (fun t j => leftLabel outer prev t j v) s.id i off)
    (axes_hit rs (fun t j => v (.source t.id j)) s i hs nd)).trans (Bool.false_xor _)

theorem native_ctl (outer : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A) (v : Wire → Bool)
    (unique : ((ls++rs).map OldSite.id).Nodup) (s : OldSite A) (hs : s ∈ ls) (i : Fin s.axes.length) :
    controls outer ls rs prev v (.pauliZ s.id i) = v (.pauliZ s.id i) := by
  have eq (u t : SiteId) (a b : ℕ) : (Wire.pauliZ u a == Wire.pauliZ t b) = ((u == t) && (a == b)) := by
    apply Bool.eq_iff_iff.mpr
    simp [Bool.and_eq_true]
  simp only [controls,writeTest,Bool.and_false,pure_off,Bool.false_xor,eq]
  exact axes_hit ls _ s i hs (unpack unique).1

/-- The switch reads the post-H register bit at the actual receiver's copy. -/
theorem left_write (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (v out : Wire → Bool) (unique : ((ls++rs).map OldSite.id).Nodup)
    (s : OldSite A) (hs : s ∈ ls) (i : Fin s.axes.length) (dst : Option SiteId)
    (hd : dst ∈ destinations cut s rs) :
    let rows := (makeBlock outer cut ls rs prev).rows
    out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype (· ∈ Fourier.targetNames rows)) rows v →
      controls outer ls rs prev v (.write s.id i dst) = out (.write s.id i dst) := fun h =>
  (left_ctl outer ls rs prev v unique s hs i dst).trans (Fourier.left_destination outer cut ls rs prev unique v out s hs i dst hd h).symm

theorem right_write (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (v out : Wire → Bool) (unique : ((ls++rs).map OldSite.id).Nodup)
    (s : OldSite A) (hs : s ∈ rs) (i : Fin s.axes.length) :
    let rows := (makeBlock outer cut ls rs prev).rows
    out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype (· ∈ Fourier.targetNames rows)) rows v →
      controls outer ls rs prev v (.write s.id i none) = out (.write s.id i none) := fun h =>
  (right_ctl outer ls rs prev v unique s hs i none).trans (Fourier.right_write outer cut ls rs prev unique v out s hs i h).symm

end DepthReduction.Pairing.Preparation.External
