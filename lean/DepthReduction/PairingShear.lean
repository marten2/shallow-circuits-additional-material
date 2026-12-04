module

public import DepthReduction.NativeFlatten
public import DepthReduction.SwitchCount

/-! # Preparing the internal shear of a generated pairing block

Before Fourier slots are encoded, the copies at different destinations share
one early measurement coordinate. A switch controlled by that raw coordinate
adds its physical matching difference to the coordinate's shear row. Writes
and native Bell Z labels enter the external junction instead.
-/

@[expose] public section

namespace DepthReduction.Pairing.Shear
open Flatten Circuit

def tap : Wire → Option Wire
  | .early id sub j _ => some (.early id sub j none)
  | .dataExit id i _ => some (.dataExit id i none)
  | _ => none

def earlyNames (ss : List Switch) := (ss.filterMap fun sw => tap sw.control).toFinset
def lateNames (ss : List Switch) :=
  (ss.flatMap fun sw => sw.difference.flatMap fun ab => [ab.1,ab.2]).toFinset

abbrev Early (ss : List Switch) := ↥(earlyNames ss)
abbrev Late (ss : List Switch) := ↥(lateNames ss)
abbrev Index (ss : List Switch) := Fin ss.length

def edges (ss : List Switch) (i : Index ss) : List (Late ss × Late ss) :=
  (ss.get i).difference.attach.map fun ab =>
    (⟨ab.val.1,List.mem_toFinset.mpr <| List.mem_flatMap.mpr
      ⟨_,ss.get_mem i,List.mem_flatMap.mpr ⟨_,ab.property,by simp⟩⟩⟩,
     ⟨ab.val.2,List.mem_toFinset.mpr <| List.mem_flatMap.mpr
      ⟨_,ss.get_mem i,List.mem_flatMap.mpr ⟨_,ab.property,by simp⟩⟩⟩)

@[simp] theorem edges_length (ss : List Switch) (i : Index ss) :
    (edges ss i).length = (ss.get i).difference.length := by simp [edges]

/-- Instantiate the physical station table, retaining any separately specified
default graph and external quadratic controls. -/
def table {V : Type*} (ss : List Switch)
    (base : Word (Early ss) × Word (Late ss) → Bit) (inc : Index ss → Word V)
    (ext : Index ss → Word (Early ss) × Word (Late ss) → Bit) :
    Flatten.Block (Early ss) (Late ss) V (Index ss) where
  defaultPhase := base
  earlyIncidence i e := if tap (ss.get i).control = some e.val then 1 else 0
  externalIncidence := inc
  lateDifference i := Block.edgeSum (edges ss i)
  externalDifference := ext

noncomputable def rows (ss : List Switch) :=
  (table (V := Empty) ss (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)).shearRows (edges ss)

noncomputable def program (ss : List Switch) := CoherentWrite.compile (rows ss)

theorem native_action {V : Type*} (ss : List Switch)
    (base : Word (Early ss) × Word (Late ss) → Bit) (inc : Index ss → Word V)
    (ext : Index ss → Word (Early ss) × Word (Late ss) → Bit)
    (ψ : Word (Early ss) × Word (Late ss) → ℂ) :
    run (program ss) (cleanInput (ψ ∘ Block.coordinates)) =
      cleanInput (fun x => ψ ((table ss base inc ext).transform (Block.coordinates x))) :=
  (table ss base inc ext).native_transform (edges ss) (fun _ _ => rfl) ψ

private theorem edge_value (ss : List Switch) (i : Index ss) (x : Word Wire) :
    Block.edgeSum (edges ss i) (x ∘ Subtype.val) = Block.edgeSum (ss.get i).difference x := by
  unfold Block.edgeSum edges
  rw [List.map_map]
  let f := fun ab : Wire × Wire => x ab.1 * x ab.2
  change (((ss.get i).difference.attach.map (f ∘ Subtype.val)).sum) = _
  rw [← List.map_map,List.attach_map_subtype_val]

private theorem selected_sum (ss : List Switch) (test : Wire → Bool) (x : Word Wire) :
    (∑ i : Index ss, if test (ss.get i).control then Block.edgeSum (ss.get i).difference x else 0) =
      Block.edgeSum (selected ss test) x := by
  induction ss with
  | nil => simp [Index,selected,Block.edgeSum]
  | cons h t ih =>
    change (∑ i : Fin (t.length + 1), _) = _
    rw [Fin.sum_univ_succ]
    change (if test h.control then Block.edgeSum h.difference x else 0) + (∑ i : Index t, if test (t.get i).control then Block.edgeSum (t.get i).difference x else 0) = _
    rw [ih]
    cases htest : test h.control <;> simp [selected,htest,Block.edgeSum]

/-- Erasing the finite-register tags recovers precisely the matching differences
selected by this early bit, including its uses at other destinations. -/
theorem phi_selected {V : Type*} (ss : List Switch)
    (base : Word (Early ss) × Word (Late ss) → Bit) (inc : Index ss → Word V)
    (ext : Index ss → Word (Early ss) × Word (Late ss) → Bit)
    (e : Early ss) (x : Word Wire) :
    (table ss base inc ext).phi (x ∘ Subtype.val) e =
      Block.edgeSum (selected ss fun w => decide (tap w = some e.val)) x := by
  rw [← selected_sum]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : tap ss[i.val].control = some e.val <;> simp [table,h,edge_value]

/-- Use the switch list consumed by the paper junction generator. -/
abbrev paperSwitches [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :=
  blockSwitches cut ls rs

theorem late_origin [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (l : Late (paperSwitches cut ls rs)) : tap l.val = none ∧ ∃ r ∈ rs, owner l.val = r.id := by
  obtain ⟨sw,hs,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp l.property)
  obtain ⟨ab,he,hw⟩ := List.mem_flatMap.mp hm
  obtain ⟨r,hr,hsw⟩ := List.mem_flatMap.mp hs
  obtain ⟨sub,_,hsub⟩ := List.mem_flatMap.mp hsw
  obtain ⟨ij,_,hij⟩ := List.mem_flatMap.mp hsub
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hij
  obtain ⟨⟨v,hop⟩,hh,rfl⟩ := List.mem_map.mp hi
  obtain ⟨⟨a,k⟩,_,eq⟩ := List.mem_map.mp hh
  cases eq
  obtain ⟨rail,_,pair⟩ := List.mem_flatMap.mp he
  obtain ⟨p,_,eq⟩ := List.mem_flatMap.mp pair
  simp only [List.mem_cons,List.not_mem_nil,or_false] at eq hw
  rcases eq with rfl|rfl <;> rcases hw with hw|hw <;> rw [hw] <;> exact ⟨rfl,r,hr,rfl⟩

theorem late_untapped [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (l : Late (paperSwitches cut ls rs)) : tap l.val = none := (late_origin cut ls rs l).1

/-- The two finite register types address different physical wires in the
actual paper block. The canonical early bit has one name before slot encoding. -/
def physicalNames [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :
    (Late (paperSwitches cut ls rs) ⊕ Early (paperSwitches cut ls rs)) ↪ Wire where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    have sep (l : Late (paperSwitches cut ls rs)) (e : Early (paperSwitches cut ls rs)) : l.val ≠ e.val := by
      obtain ⟨sw,_,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp e.property)
      have idem (w : Wire) : (tap w).bind tap = tap w := by cases w <;> rfl
      have active := idem sw.control
      rw [he] at active
      intro eq
      have contra : none = some l.val := (late_untapped cut ls rs l).symm.trans (eq ▸ active)
      cases contra
    rintro (l|e) (l'|e') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (sep l e' h).elim
    · exact (sep l' e h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)

private theorem row_count (ss : List Switch) (e : Early ss) :
    (rows ss e).length = ∑ i : Index ss,
      if tap (ss.get i).control = some e.val then (ss.get i).difference.length else 0 := by
  unfold rows Block.shearRows
  simp only [Bank.sum,List.length_flatten,List.map_map,Finset.sum_map_toList]
  apply Finset.sum_congr rfl; intro i _
  by_cases hit : tap ss[i.val].control = some e.val <;>
    simp [table,hit,Block.edgeBank]

theorem site_count (ss : List Switch) :
    (CoherentWrite.controls.map fun e => (rows ss e).length).sum ≤
      ∑ i : Index ss, (ss.get i).difference.length := by
  simp only [CoherentWrite.controls,Finset.sum_map_toList,row_count]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro i _
  cases ht : tap (ss.get i).control with
  | none => simp
  | some w =>
    have hw : w ∈ earlyNames ss := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,ss.get_mem i,ht⟩)
    let chosen : Early ss := ⟨w,hw⟩
    have eq (e : Early ss) : some w = some e.val ↔ e = chosen := by
      simp [chosen,Subtype.ext_iff,eq_comm]
    simp [eq]

theorem resources (ss : List Switch) :
    depth (program ss) ≤ 236 ∧
    Fintype.card (NativeBank.Work (CoherentWrite.polynomial (rows ss) CoherentWrite.controls)) ≤
      (∑ i : Index ss, (ss.get i).difference.length)*7 := by
  have h := (table (V := Empty) ss (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)).native_transform_resources (edges ss)
  exact ⟨h.1,h.2.trans (Nat.mul_le_mul_right _ (site_count ss))⟩

theorem edge_count (ss : List Switch) : (∑ i : Index ss,(ss.get i).difference.length) =
      (ss.map fun sw => sw.difference.length).sum := by
  rw [← List.sum_ofFn]
  conv_rhs => arg 1; rw [← List.ofFn_get ss, List.map_ofFn]
  rfl

theorem data_width (ss : List Switch) : Fintype.card (Late ss) + Fintype.card (Early ss) ≤
    ss.length+2*(ss.map fun sw => sw.difference.length).sum := by
  have early : Fintype.card (Early ss) ≤ ss.length := by
    rw [Fintype.card_coe]; unfold earlyNames
    exact (List.toFinset_card_le _).trans (List.length_filterMap_le ..)
  have lens (ds : List (Wire × Wire)) :
      (ds.flatMap fun ab => [ab.1,ab.2]).length = 2*ds.length := by
    induction ds with
    | nil => rfl
    | cons h t ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega
  have late : Fintype.card (Late ss) ≤ 2*(ss.map fun sw => sw.difference.length).sum := by
    rw [Fintype.card_coe]; unfold lateNames
    apply (List.toFinset_card_le _).trans
    rw [List.length_flatMap]
    simp only [lens,List.sum_map_mul_left]
    exact le_rfl
  omega

/-- Total physical width includes the canonical early targets and distinct
late endpoints. Each difference edge supplies two endpoints and needs at
most seven temporary wires. -/
theorem width (ss : List Switch) :
    Fintype.card ((Late ss ⊕ Early ss) ⊕
      NativeBank.Work (CoherentWrite.polynomial (rows ss) CoherentWrite.controls)) ≤
      ss.length + 9 * (ss.map fun sw => sw.difference.length).sum := by
  have h := data_width ss
  have work := (resources ss).2
  rw [edge_count] at work
  rw [Fintype.card_sum,Fintype.card_sum]
  omega

end DepthReduction.Pairing.Shear
