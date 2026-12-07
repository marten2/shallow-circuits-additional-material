module

public import DepthReduction.Uniform.SerializedFlagRank

/-! # Canonical auxiliary slots for ordinary flag stages

Ascending wire rank gives a bijection onto the occupied slots of each
clock. A clock-specific permutation matches those slots to the
manuscript's chosen enumeration and fixes the padding.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open Circuit CircuitCode Manuscript

variable {w : ℕ}

def stageLayer (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth) : Layer (Fin w) :=
  p[j.val]'(by simpa only [ofOrdinary_tDepth] using j.isLt)

theorem stageLayer_rot (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth) :
    ((ofOrdinary p).stage j).rot = (Seed.ofPhysical (stageLayer p j)).rotation := by
  change ((p.map ordinaryStage)[j.val]'(by
    simpa only [List.length_map,ofOrdinary_tDepth] using j.isLt)).rot = _
  rw [List.getElem_map]
  rfl

theorem stageOccupied (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth) (q : Fin w) :
    ((ofOrdinary p).stage j).rot q ≠ .identity ↔ Gate.T q ∈ (stageLayer p j).gates := by
  rw [stageLayer_rot, ← Seed.ofPhysical_rotates]
  simp only [Seed.ofPhysical]
  split <;> simp

/-- An occupied wire's numeric rank within its source clock. -/
def localFlagRank (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (q : Flag.Rotated (ofOrdinary p) j) : Fin ((ofOrdinary p).tCount j.val) := by
  refine ⟨layerTRank (stageLayer p j) q.val.val, ?_⟩
  rw [ordinary_stage_tCount]
  exact layerTRank_lt _ q.val ((stageOccupied p j q.val).mp q.property)

theorem localFlagRank_injective (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth) :
    Function.Injective (localFlagRank p j) := by
  intro a b eq
  apply Subtype.ext
  rcases lt_trichotomy a.val b.val with ab | same | ba
  · have lt := layerTRank_strict (stageLayer p j) a.val b.val
      ((stageOccupied p j a.val).mp a.property) ab
    have impossible : (localFlagRank p j a).val < (localFlagRank p j b).val := lt
    exact (Nat.ne_of_lt impossible (congrArg Fin.val eq)).elim
  · exact same
  · have lt := layerTRank_strict (stageLayer p j) b.val a.val
      ((stageOccupied p j b.val).mp b.property) ba
    have impossible : (localFlagRank p j b).val < (localFlagRank p j a).val := lt
    exact (Nat.ne_of_lt impossible (congrArg Fin.val eq.symm)).elim

/-- The checked ascending ranks occupy every index below the clock's T count. -/
noncomputable def localFlagNumbering (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth) :
    Flag.Rotated (ofOrdinary p) j ≃ Fin ((ofOrdinary p).tCount j.val) :=
  Equiv.ofBijective (localFlagRank p j) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨localFlagRank_injective p j, by rw [Fintype.card_fin, Flag.card_rotated]⟩)

theorem localFlagNumbering_val (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (q : Flag.Rotated (ofOrdinary p) j) :
    (localFlagNumbering p j q).val = layerTRank (stageLayer p j) q.val.val := rfl

def padIndex (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth) :
    Fin ((ofOrdinary p).tCount j.val + ((ofOrdinary p).tMax - (ofOrdinary p).tCount j.val)) ≃
      Fin (ofOrdinary p).tMax :=
  finCongr (Nat.add_sub_of_le ((ofOrdinary p).tCount_le_tMax j))

/-- Extend a permutation of live slot indices by the identity on the unused tail. -/
def padSlotPerm (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (perm : Equiv.Perm (Fin ((ofOrdinary p).tCount j.val))) :
    Equiv.Perm (Fin (ofOrdinary p).tMax) :=
  (padIndex p j).symm.trans (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr perm (Equiv.refl _)).trans (finSumFinEquiv.trans (padIndex p j))))

theorem padSlotPerm_live (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (perm : Equiv.Perm (Fin ((ofOrdinary p).tCount j.val))) (q : Fin ((ofOrdinary p).tCount j.val)) :
    padSlotPerm p j perm (Fin.castLE ((ofOrdinary p).tCount_le_tMax j) q) =
      Fin.castLE ((ofOrdinary p).tCount_le_tMax j) (perm q) := by
  have left (a : Fin ((ofOrdinary p).tCount j.val)) :
      padIndex p j (finSumFinEquiv (Sum.inl a)) =
        Fin.castLE ((ofOrdinary p).tCount_le_tMax j) a := Fin.ext rfl
  rw [← left, ← left]
  simp [padSlotPerm]

theorem padSlotPerm_unused (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (perm : Equiv.Perm (Fin ((ofOrdinary p).tCount j.val))) (q : Fin (ofOrdinary p).tMax)
    (h : (ofOrdinary p).tCount j.val ≤ q.val) :
    padSlotPerm p j perm q = q := by
  let r : Fin ((ofOrdinary p).tMax - (ofOrdinary p).tCount j.val) :=
    ⟨q.val - (ofOrdinary p).tCount j.val, Nat.sub_lt_sub_right h q.isLt⟩
  have right : padIndex p j (finSumFinEquiv (Sum.inr r)) = q := by
    apply Fin.ext
    change (ofOrdinary p).tCount j.val + (q.val - (ofOrdinary p).tCount j.val) = q.val
    exact Nat.add_sub_of_le h
  rw [← right]
  simp [padSlotPerm]

/-- On live slots this sends the ascending numbering to the manuscript
numbering. Unused auxiliary slots are fixed. -/
noncomputable def slotPermutation (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth) :
    Equiv.Perm (Fin (ofOrdinary p).tMax) :=
  padSlotPerm p j ((localFlagNumbering p j).symm.trans
    ((Fintype.equivFin (Flag.Rotated (ofOrdinary p) j)).trans
      (finCongr (Flag.card_rotated (ofOrdinary p) j))))

theorem slotPermutation_live (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (q : Flag.Rotated (ofOrdinary p) j) :
    slotPermutation p j (Fin.castLE ((ofOrdinary p).tCount_le_tMax j) (localFlagNumbering p j q)) =
      Flag.slot (ofOrdinary p) j q := by
  simp only [slotPermutation, padSlotPerm_live, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Fin.ext rfl

theorem slotPermutation_unused (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (q : Fin (ofOrdinary p).tMax) (h : (ofOrdinary p).tCount j.val ≤ q.val) :
    slotPermutation p j q = q :=
  padSlotPerm_unused p j _ q h

/-- Relabel only the auxiliary wires of this clock's Selinger blocks.
Data, driver, flags and scratch wires are fixed. -/
noncomputable def flagWirePermutation (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth) :
    Equiv.Perm (Flag.FWire (ofOrdinary p)) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (slotPermutation p j) (Equiv.refl _))))

theorem flagWirePermutation_aux (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (q : Flag.Rotated (ofOrdinary p) j) (a : Fin 4) :
    flagWirePermutation p j (Flag.aux (ofOrdinary p)
      (Fin.castLE ((ofOrdinary p).tCount_le_tMax j) (localFlagNumbering p j q)) a) =
      Flag.aux (ofOrdinary p) (Flag.slot (ofOrdinary p) j q) a := by
  simp [flagWirePermutation, Flag.aux, slotPermutation_live]

/-- The seven symbolic ports of a Selinger block using ascending slots. -/
noncomputable def canonicalBlockWire (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (q : Flag.Rotated (ofOrdinary p) j) : Fin 7 → Flag.FWire (ofOrdinary p) :=
  ![Flag.flag (ofOrdinary p) ⟨j,q⟩, Flag.data (ofOrdinary p) q.val,
    Flag.scratch (ofOrdinary p) ⟨j,q⟩,
    Flag.aux (ofOrdinary p) (Fin.castLE ((ofOrdinary p).tCount_le_tMax j) (localFlagNumbering p j q)) 0,
    Flag.aux (ofOrdinary p) (Fin.castLE ((ofOrdinary p).tCount_le_tMax j) (localFlagNumbering p j q)) 1,
    Flag.aux (ofOrdinary p) (Fin.castLE ((ofOrdinary p).tCount_le_tMax j) (localFlagNumbering p j q)) 2,
    Flag.aux (ofOrdinary p) (Fin.castLE ((ofOrdinary p).tCount_le_tMax j) (localFlagNumbering p j q)) 3]

theorem flagWirePermutation_block (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (q : Flag.Rotated (ofOrdinary p) j) (i : Fin 7) :
    flagWirePermutation p j (canonicalBlockWire p j q i) = Flag.blockWire (ofOrdinary p) j q i := by
  fin_cases i <;> first
    | exact flagWirePermutation_aux _ _ _ _
    | rfl

/-- The fixed scanner reads the new live slot directly from every accepted
tape for an ordinary program. -/
theorem localFlagNumbering_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) (j : Fin (ofOrdinary src.2).tDepth)
    (q : Flag.Rotated (ofOrdinary src.2) j) :
    (flagRankQuery false).eval (Input.ofList bs) (j.val*(bs.length+1)+q.val.val) =
      (localFlagNumbering src.2 j q).val := by
  rw [localFlagNumbering_val]
  simpa only [stageLayer, Bool.false_eq_true, ite_false, Nat.zero_add] using
    flagRankQuery_accepted ok ⟨j.val,by simpa only [ofOrdinary_tDepth] using j.isLt⟩ q.val false

/-- The number of T sites in source clocks strictly preceding the index. -/
def flagPrefix (p : Program (Fin w)) (j : ℕ) : ℕ :=
  ((p.take j).map fun l => (FlagEncoding.ts l).length).sum

theorem flagPrefix_mono (p : Program (Fin w)) : Monotone (flagPrefix p) := by
  intro i j h
  simpa only [flagPrefix, ← List.map_take] using
    (List.monotone_sum_take (p.map fun l => (FlagEncoding.ts l).length)) h

theorem flagPrefix_succ (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth) :
    flagPrefix p (j.val+1) = flagPrefix p j.val + (ofOrdinary p).tCount j.val := by
  rw [ordinary_stage_tCount]
  have next : j.val < p.length := by simpa only [ofOrdinary_tDepth] using j.isLt
  rw [flagPrefix, List.take_succ_eq_append_getElem next, List.map_append,List.sum_append]
  rfl

theorem flagPrefix_length (p : Program (Fin w)) :
    flagPrefix p (ofOrdinary p).tDepth = Fintype.card (ofOrdinary p).TSite := by
  rw [(ofOrdinary p).card_TSite, ← List.sum_ofFn]
  have list : List.ofFn (fun j : Fin (ofOrdinary p).tDepth => (ofOrdinary p).tCount j.val) =
      p.map (fun l => (FlagEncoding.ts l).length) := by
    apply List.ext_getElem
    · simp [ofOrdinary_tDepth]
    · intro i h₁ h₂
      have hi : i < (ofOrdinary p).tDepth := by simpa only [List.length_ofFn] using h₁
      simp only [List.getElem_ofFn,List.getElem_map]
      exact ordinary_stage_tCount p ⟨i,hi⟩
  have take : p.take (ofOrdinary p).tDepth = p := by rw [ofOrdinary_tDepth,List.take_length]
  rw [flagPrefix,take,list]

/-- The canonical global rank gives every T site a distinct index, ordered
first by clock and then by the original wire within that clock. -/
def globalFlagRank (p : Program (Fin w)) (g : (ofOrdinary p).TSite) :
    Fin (Fintype.card (ofOrdinary p).TSite) := by
  refine ⟨flagPrefix p g.1.val + (localFlagRank p g.1 g.2).val,?_⟩
  have h := Nat.add_lt_add_left (localFlagRank p g.1 g.2).isLt (flagPrefix p g.1.val)
  rw [← flagPrefix_succ] at h
  rw [← flagPrefix_length]
  exact h.trans_le (flagPrefix_mono p g.1.isLt)

theorem globalFlagRank_lt_of_clock_lt (p : Program (Fin w)) (a b : (ofOrdinary p).TSite)
    (h : a.1 < b.1) : globalFlagRank p a < globalFlagRank p b := by
  have ha := Nat.add_lt_add_left (localFlagRank p a.1 a.2).isLt (flagPrefix p a.1.val)
  rw [← flagPrefix_succ] at ha
  have between := flagPrefix_mono p (show a.1.val+1 ≤ b.1.val from h)
  have hb : flagPrefix p b.1.val ≤ (globalFlagRank p b).val := Nat.le_add_right ..
  exact ha.trans_le (between.trans hb)

theorem globalFlagRank_injective (p : Program (Fin w)) :
    Function.Injective (globalFlagRank p) := by
  intro a b eq
  rcases lt_trichotomy a.1 b.1 with early | same | late
  · exact (ne_of_lt (globalFlagRank_lt_of_clock_lt p a b early) eq).elim
  · rcases a with ⟨i,q⟩
    rcases b with ⟨j,r⟩
    change i = j at same
    subst j
    congr 1
    apply localFlagRank_injective p i
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val eq)
  · exact (ne_of_lt (globalFlagRank_lt_of_clock_lt p b a late) eq.symm).elim

noncomputable def globalFlagNumbering (p : Program (Fin w)) :
    (ofOrdinary p).TSite ≃ Fin (Fintype.card (ofOrdinary p).TSite) :=
  Equiv.ofBijective (globalFlagRank p) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨globalFlagRank_injective p, (Fintype.card_fin _).symm⟩)

/-- The same fixed query computes the global T flag and scratch offsets. -/
theorem globalFlagNumbering_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) (g : (ofOrdinary src.2).TSite) :
    (flagRankQuery true).eval (Input.ofList bs) (g.1.val*(bs.length+1)+g.2.val.val) =
      (globalFlagNumbering src.2 g).val :=
  flagRankQuery_accepted ok ⟨g.1.val,by simpa only [ofOrdinary_tDepth] using g.1.isLt⟩ g.2.val true

theorem flagWidth_blocks (p : Program (Fin w)) :
    (w+1) + (Fintype.card (ofOrdinary p).TSite +
      (Fintype.card (ofOrdinary p).TSite + (ofOrdinary p).tMax*4)) =
      Flag.width (ofOrdinary p) := by
  rw [Flag.width_eq]
  omega

/-- A contiguous chart for data, driver, flags, scratch, and auxiliary slots.
The arithmetic slots use the same numbering as the fixed tape queries. -/
noncomputable def flagWireNumbering (p : Program (Fin w)) :
    Flag.FWire (ofOrdinary p) ≃ Fin (Flag.width (ofOrdinary p)) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl (Fin w))
      ((Equiv.sumEmpty Unit PEmpty).trans finOneEquiv.symm)).trans finSumFinEquiv)
    ((Equiv.sumCongr (globalFlagNumbering p)
      ((Equiv.sumCongr (globalFlagNumbering p) finProdFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans (finSumFinEquiv.trans (finCongr (flagWidth_blocks p)))

theorem flagWireNumbering_data (p : Program (Fin w)) (q : Fin w) :
    (flagWireNumbering p (Flag.data (ofOrdinary p) q)).val = q.val := rfl

theorem flagWireNumbering_driver (p : Program (Fin w)) :
    (flagWireNumbering p (Flag.drv (ofOrdinary p))).val = w := by
  change w + 0 = w
  simp

theorem flagWireNumbering_flag (p : Program (Fin w)) (g : (ofOrdinary p).TSite) :
    (flagWireNumbering p (Flag.flag (ofOrdinary p) g)).val =
      w+1+(globalFlagNumbering p g).val := rfl

theorem flagWireNumbering_scratch (p : Program (Fin w)) (g : (ofOrdinary p).TSite) :
    (flagWireNumbering p (Flag.scratch (ofOrdinary p) g)).val =
      w+1+Fintype.card (ofOrdinary p).TSite+(globalFlagNumbering p g).val := by
  change w+1+(Fintype.card (ofOrdinary p).TSite+(globalFlagNumbering p g).val) = _
  ac_rfl

theorem flagWireNumbering_aux (p : Program (Fin w)) (t : Fin (ofOrdinary p).tMax)
    (i : Fin 4) :
    (flagWireNumbering p (Flag.aux (ofOrdinary p) t i)).val =
      w+1+2*Fintype.card (ofOrdinary p).TSite+4*t.val+i.val := by
  change w+1+(Fintype.card (ofOrdinary p).TSite+(Fintype.card (ofOrdinary p).TSite+
    (i.val+4*t.val))) = _
  omega

/-- From canonical tape indices to the manuscript's physical wire numbers
for the selected clock. -/
noncomputable def flagFinPermutation (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth) :
    Equiv.Perm (Fin (Flag.width (ofOrdinary p))) :=
  (flagWireNumbering p).symm.trans
    ((flagWirePermutation p j).trans (Flag.e (ofOrdinary p)))

theorem flagFinPermutation_block (p : Program (Fin w)) (j : Fin (ofOrdinary p).tDepth)
    (q : Flag.Rotated (ofOrdinary p) j) (i : Fin 7) :
    flagFinPermutation p j (flagWireNumbering p (canonicalBlockWire p j q i)) =
      Flag.e (ofOrdinary p) (Flag.blockWire (ofOrdinary p) j q i) := by
  simp only [flagFinPermutation,Equiv.trans_apply,Equiv.symm_apply_apply,flagWirePermutation_block]

end DepthReduction.Uniform.SerializedScan
