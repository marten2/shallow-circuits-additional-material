module

public import DepthReduction.PairDataRows
public import DepthReduction.ReadWriteMatrix

/-! # Chronological Pauli offsets at generated pairing sites

A shared wire can change basis between two of its occurrences only at their
common boundary. The ordered extraction word therefore contributes precisely
the terminal bits of matching occurrences in the preceding bank.
-/

@[expose] public section
namespace DepthReduction.Paper.Composition.RoundState
open Circuit Circuit.ExtractionClifford Pairing Pairing.RoundLayout OccurrenceGraph
open Pairing.NamedWriteMatrix
noncomputable section
variable (s : RoundState)

private theorem basis_fixed {cut : ℕ → A → Bool} {w : A} {k j : ℕ} (le : k ≤ j)
    (no : ∀ b, k < b → b ≤ j → cut b w = false) :
    RoundEntrance.basisAt cut j w = RoundEntrance.basisAt cut k w := by
  induction j with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · rw [eq]
    · change xor (RoundEntrance.basisAt cut j w) (cut (j+1) w) = _
      rw [no (j+1) lt le_rfl,Bool.xor_false]
      exact ih (by omega) (fun b hb hj => no b hb (by omega))

private theorem no_toggle (loc : CutLocal s.chain.banks s.chain.cut)
    (a b : RoundLayout.Axis s.chain.banks)
    (order : b.1.1.val ≤ a.1.1.val) (far : b.1.1.val+1 ≠ a.1.1.val)
    (r : s.fresh.Wire → Bool) :
    toggles (s.entranceData a) (s.terminalAxis a).x (s.terminalAxis b) r = false := by
  by_cases eq : s.entranceData a = s.entranceData b
  · have wire := (s.entranceData_eq a b).mp eq
    have hb : axisData s.chain.banks a ∈ term s.chain.banks b.1 := wire ▸ List.get_mem _ b.2
    have same := basis_fixed (cut := s.chain.cut) (w := axisData s.chain.banks a) order (by
      intro k lo hi
      apply Bool.eq_false_iff.mpr
      intro on
      have h₁ := loc.occurrence b.1 on hb
      have h₂ := loc.occurrence a.1 on (List.get_mem _ a.2)
      omega)
    simp only [toggles,terminalAxis,eq,decide_true,Bool.true_and,←wire,same,Bool.xor_self,Bool.false_and]
  · simp [toggles,terminalAxis,eq]

private theorem offset_cat (q : s.old.Wire) (x : Bool) (r : s.fresh.Wire → Bool)
    (as bs : List (ExtractionClifford.Axis s.old.Wire s.fresh.Wire)) :
    offset q x (as++bs) r = xor (offset q x as r) (offset q x bs r) := by
  induction as with
  | nil => simp [offset]
  | cons a as ih =>
    change xor _ (offset _ _ (as++bs) _) = xor (xor _ _) _
    rw [ih,Bool.xor_assoc]; rfl

private theorem quiet_rows (loc : CutLocal s.chain.banks s.chain.cut)
    (a : RoundLayout.Axis s.chain.banks) (vs : List (Site s.chain.banks))
    (quiet : ∀ v ∈ vs, v.1.val ≤ a.1.1.val ∧ v.1.val+1 ≠ a.1.1.val)
    (r : s.fresh.Wire → Bool) :
    offset (s.entranceData a) (s.terminalAxis a).x (vs.flatMap s.rowAxes) r = false := by
  have go (xs : List (ExtractionClifford.Axis s.old.Wire s.fresh.Wire))
      (h : ∀ u ∈ xs, toggles (s.entranceData a) (s.terminalAxis a).x u r = false) :
      offset (s.entranceData a) (s.terminalAxis a).x xs r = false := by
    induction xs with
    | nil => rfl
    | cons u xs ih =>
      change xor _ (offset _ _ xs _) = false
      rw [h u (by simp),ih (fun t ht => h t (by simp [ht]))]; rfl
  apply go
  intro u hu
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact s.no_toggle loc a ⟨v,i⟩ (quiet _ hv).1 (quiet _ hv).2 r

private def earlierBanks (j : Fin s.chain.banks.length) := ((List.finRange s.chain.banks.length).take j.val).flatMap s.rowSites

private theorem split_at_index (xs : List A) (i : Fin xs.length) :
    xs = xs.take i.val ++ xs.get i :: xs.drop (i.val+1) := by
  conv_lhs => rw [←List.take_append_drop i.val xs]
  rw [List.drop_eq_getElem_cons i.isLt]; rfl

private theorem row_prefix (v : Site s.chain.banks) :
    (RoundEntrance.sites s.chain.banks).takeWhile (· != v) =
      s.earlierBanks v.1 ++ (s.rowSites v.1).take v.2.val := by
  let js := List.finRange s.chain.banks.length
  have hv : v.2.val < (s.rowSites v.1).length := by simp [rowSites]
  have hj : v.1.val < js.length := by simp [js]
  have banks := split_at_index js ⟨v.1.val,hj⟩
  have rows := split_at_index (s.rowSites v.1) ⟨v.2.val,hv⟩
  have getj : js.get ⟨v.1.val,hj⟩ = v.1 := by simp [js]
  have geti : (s.rowSites v.1).get ⟨v.2.val,hv⟩ = v := by cases v; simp [rowSites]
  rw [getj] at banks
  rw [geti] at rows
  let pre := s.earlierBanks v.1 ++ (s.rowSites v.1).take v.2.val
  have eq : RoundEntrance.sites s.chain.banks = pre ++ v ::
      ((s.rowSites v.1).drop (v.2.val+1) ++ (js.drop (v.1.val+1)).flatMap s.rowSites) := by
    change js.flatMap s.rowSites = _
    conv_lhs => rw [banks,List.flatMap_append,List.flatMap_cons,rows]
    simp [pre,earlierBanks,js,List.append_assoc]
  have absent : v ∉ pre := by
    have nd := RoundEntrance.sites_nodup s.chain.banks
    rw [eq] at nd
    exact fun h => nd.disjoint h (List.mem_cons_self ..)
  have positive (a) (ha : a ∈ pre) : (a != v) = true := bne_iff_ne.mpr (fun e => absent (e ▸ ha))
  rw [eq,List.takeWhile_append_of_pos positive]
  simp [pre]

theorem raw_terminal (a : RoundLayout.Axis s.chain.banks) (r : s.fresh.Wire → Bool) :
    raw s (into s r) (.terminal (siteId s.chain.banks a.1) a.2) = r (s.terminalPort a) := by
  unfold raw
  split
  · rfl
  · exact False.elim (by rename_i h; exact h ((axis s.chain.banks s.chain.cut a (w := .terminal _ _) (by simp [axisNames])).property))

private theorem bank_number (j : Fin s.chain.banks.length) :
    (s.rowSites j).map (oldSite s.chain.banks) = sitesAt s.chain.banks j := by
  apply List.ext_getElem
  · simp [rowSites,sitesAt,number,bankAt]
  · intro i h₁ h₂
    simp [rowSites,oldSite,siteId,term,sitesAt,number,bankAt]

private theorem parity_cat (xs ys : List Bool) :
    Junction.parity (xs++ys) = xor (Junction.parity xs) (Junction.parity ys) := by
  induction xs with
  | nil => simp [Junction.parity]
  | cons b bs ih => change xor b (Junction.parity (bs++ys)) = xor (xor b _) _; rw [ih,Bool.xor_assoc]; rfl

private theorem adjacent_rows (a : RoundLayout.Axis s.chain.banks) (r : s.fresh.Wire → Bool)
    (vs : List (Site s.chain.banks)) (adj : ∀ u ∈ vs, u.1.val+1 = a.1.1.val) :
    let ps := s.chain.banks
    let w := axisData ps a
    offset (s.entranceData a) (s.terminalAxis a).x (vs.flatMap s.rowAxes) r =
      Junction.parity ((predecessors (s.chain.cut a.1.1.val) (vs.map (oldSite ps)) w).map
        fun ⟨t,i⟩ => raw s (into s r) (.terminal t.id i)) := by
  intro ps w
  induction vs with
  | nil => rfl
  | cons u us ih =>
    have nxt := adj u (by simp)
    have one (is : List (Fin (term ps u).length)) :
        offset (s.entranceData a) (s.terminalAxis a).x (is.map (fun i => s.terminalAxis ⟨u,i⟩)) r =
          Junction.parity ((is.filter (fun i => s.chain.cut a.1.1.val w && decide ((term ps u).get i = w))).map
            fun (i : Fin (term ps u).length) => raw s (into s r) (.terminal (siteId ps u) i)) := by
      induction is with
      | nil => rfl
      | cons i is ih' =>
        let b : RoundLayout.Axis ps := ⟨u,i⟩
        change xor (toggles _ _ (s.terminalAxis b) _) (offset _ _ _ r) = _
        rw [ih']
        by_cases eq : axisData ps b = w
        · have same := (s.entranceData_eq a b).mpr eq.symm
          have prev : (s.terminalAxis a).x = xor ((s.terminalAxis b).x) (s.chain.cut a.1.1.val w) := by
            change RoundEntrance.basisAt _ a.1.1.val w = xor (RoundEntrance.basisAt _ u.1.val (axisData ps b)) _
            rw [eq,←nxt]; rfl
          have hi : (term ps u).get i = w := eq
          have toggle : toggles (s.entranceData a) (s.terminalAxis a).x (s.terminalAxis b) r =
              (s.chain.cut a.1.1.val w && raw s (into s r) (.terminal (siteId ps u) i)) := by
            change (decide (s.entranceData a = s.entranceData b) && _ && _) = _
            rw [prev,show raw s (into s r) (.terminal (siteId ps u) i) = _ from s.raw_terminal b r]
            cases (s.terminalAxis b).x <;> cases (s.chain.cut a.1.1.val w) <;> simp [same] <;> rfl
          rw [toggle]
          change (term ps u)[i.val] = w at hi
          cases s.chain.cut a.1.1.val w <;> simp [hi,Junction.parity]
        · have dif : s.entranceData a ≠ s.entranceData b := fun e => eq ((s.entranceData_eq a b).mp e).symm
          have hi : (term ps u).get i ≠ w := eq
          have zero : toggles (s.entranceData a) (s.terminalAxis a).x (s.terminalAxis b) r = false := by
            simp [toggles,terminalAxis,dif]
          rw [zero,Bool.false_xor]
          simp only [List.filter_cons,hi,decide_false,Bool.and_false,Bool.false_eq_true,ite_false]
    simp only [List.flatMap_cons,s.offset_cat,List.map_cons,predecessors,List.map_append,parity_cat]
    rw [show offset _ _ (us.flatMap s.rowAxes) r = _ from ih (fun v hv => adj v (by simp [hv]))]
    congr 1
    simp only [List.map_map,Function.comp_def]
    convert! one (List.finRange _) using 1

private theorem early_lt (j : Fin s.chain.banks.length) :
    ∀ v ∈ s.earlierBanks j, v.1.val < j.val := by
  intro v h
  obtain ⟨k,hk,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  obtain ⟨t,ht,eq⟩ := List.mem_take_iff_getElem.mp hk
  have e : t = k.val := by simpa using congrArg Fin.val eq
  change k.val < j.val
  omega

/-- The offset at bank zero vanishes. At every subsequent bank, it is the
terminal parity over exactly the old occurrences selected by the emitted cut. -/
theorem rowOffset_predecessors (loc : CutLocal s.chain.banks s.chain.cut) (r : s.fresh.Wire → Bool)
    (v : Site s.chain.banks) (i : Fin (term s.chain.banks v).length) :
    let ps := s.chain.banks
    let j := v.1.val
    let prev := if j = 0 then [] else sitesAt ps (j-1)
    s.rowOffset r v i = Junction.parity ((predecessors (s.chain.cut j) prev (axisData ps ⟨v,i⟩)).map
      fun ⟨t,k⟩ => raw s (into s r) (.terminal t.id k)) := by
  intro ps j prev
  let a : RoundLayout.Axis ps := ⟨v,i⟩
  have same : ∀ u ∈ (s.rowSites v.1).take v.2.val, u.1.val ≤ a.1.1.val ∧ u.1.val+1 ≠ a.1.1.val := by
    intro u hu
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hu)
    exact ⟨le_rfl,by dsimp [a]; omega⟩
  unfold rowOffset priorAxes
  rw [s.row_prefix,List.flatMap_append,s.offset_cat,s.quiet_rows loc a _ same,Bool.xor_false]
  by_cases zero : j = 0
  · have no : s.earlierBanks v.1 = [] := by simp [earlierBanks,show v.1.val = 0 from zero]
    simp [no,prev,zero,offset,predecessors,Junction.parity]
  · let k : Fin ps.length := ⟨j-1,by have := v.1.isLt; dsimp [ps,j] at *; omega⟩
    have succ : k.val+1 = j := by dsimp [k]; omega
    have split : s.earlierBanks v.1 = s.earlierBanks k ++ s.rowSites k := by
      unfold earlierBanks
      conv_lhs => rw [show v.1.val = k.val+1 from succ.symm,List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact k.isLt)]
      simp
    have far : ∀ u ∈ s.earlierBanks k, u.1.val ≤ a.1.1.val ∧ u.1.val+1 ≠ a.1.1.val := by
      intro u hu
      have before := s.early_lt k u hu
      change _ ≤ j ∧ _ ≠ j
      omega
    rw [split,List.flatMap_append,s.offset_cat,s.quiet_rows loc a _ far,Bool.false_xor]
    have h := s.adjacent_rows a r (s.rowSites k) (by
      intro u hu; obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu; exact succ)
    simpa only [prev,ite_eq_right zero,bank_number] using h

end
end DepthReduction.Paper.Composition.RoundState
