module

public import DepthReduction.Uniform.TerminalMergePrepSwapBell
public import DepthReduction.Uniform.TerminalMergePrepCopyAction

/-! # Exact action of the numbered Bell clocks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData CircuitCode
  TerminalMergeSchedule TerminalMergeRecords TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- The scan contains every typed outer₂ swap exactly once. -/
theorem prepBellRoster_perm (c : ActiveChain) (bound stride : ℕ)
    (arity : ∀ J : Fin (nPairs c), ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound)
    (fit : ∀ J : Fin (nPairs c), (pairData c J).D2.length ≤ stride) :
    (prepBellRoster c bound stride).Perm (Finset.univ : Finset (PrepBellSite c)).toList := by
  apply (List.perm_ext_iff_of_nodup (prepBellRoster_nodup c bound stride) (Finset.nodup_toList _)).mpr
  rintro ⟨J,w⟩
  simp only [Finset.mem_toList,Finset.mem_univ,iff_true,prepBellRoster,List.mem_filterMap,List.mem_finRange,true_and]
  have present : w ∈ ((List.range ((pairData c J).D2.length*((2^bound)^2))).filterMap
      (outerFromSlot (pairData c J) bound)) := (outerSlots_perm _ _ (arity J)).mem_iff.mpr (by simp)
  obtain ⟨a,ha,hit⟩ := List.mem_filterMap.mp present
  let span := prepBellSpan bound stride
  have within : a < span := (List.mem_range.mp ha).trans_le (Nat.mul_le_mul_right _ (fit J))
  have pos : 0 < span := Nat.zero_lt_of_lt within
  let i : PrepBellSlot c bound stride :=
    ⟨span*J.val+a,calc
      _ < span*J.val+span := Nat.add_lt_add_left within _
      _ = span*(J.val+1) := (Nat.mul_succ _ _).symm
      _ ≤ span*nPairs c := Nat.mul_le_mul_left _ J.isLt
      _ = _ := Nat.mul_comm _ _⟩
  have hJ : prepBellSlotPair i = J := by
    apply Fin.ext
    change (span*J.val+a)/span = J.val
    rw [Nat.mul_add_div pos,Nat.div_eq_of_lt within,Nat.add_zero]
  have ha' : i.val % span = a := by
    change (span*J.val+a)%span = a
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt within]
  refine ⟨i,?_⟩
  unfold prepBellSiteAt
  dsimp only
  rw [hJ,ha',hit]
  rfl

/-- The manuscript Bell rotations applied in parallel on all disjoint pair
resources. The Boolean chooses the inverse clock order. -/
def manuscriptPrepBell (c : ActiveChain) (inv : Bool) : Program (Res c) :=
  FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire) (pairPlace c)
    (List.finRange (nPairs c)) (List.nodup_finRange _) fun J =>
      if inv then (pairData c J).uBellInvProg else (pairData c J).uBellProg


private def familyRoster (c : ActiveChain) : List (PrepBellSite c) :=
  (List.finRange (nPairs c)).flatMap fun J : Fin (nPairs c) =>
    ((Finset.univ : Finset (pairData c J).TauIdx).toList).map (fun τ => (⟨J,τ⟩ : PrepBellSite c))

private theorem familyRoster_perm (c : ActiveChain) :
    (familyRoster c).Perm (Finset.univ : Finset (PrepBellSite c)).toList := by
  apply (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr
  · rintro ⟨J,w⟩
    simp only [familyRoster,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,
      Finset.mem_toList,Finset.mem_univ,iff_true]
    exact ⟨J,w,rfl⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨?_,(List.nodup_finRange (nPairs c)).imp ?_⟩
    · intro J _
      apply (Finset.nodup_toList _).map
      intro x y h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · intro J K h
      unfold Function.onFun
      rw [List.disjoint_left]
      intro p hp hq
      obtain ⟨a,_,pa⟩ := List.mem_map.mp hp
      obtain ⟨b,_,pb⟩ := List.mem_map.mp hq
      exact h (congrArg (fun z : PrepBellSite c => z.1) (pa.trans pb.symm))

private theorem manuscriptPrepBell_depth (c : ActiveChain) (inv : Bool) :
    depth (manuscriptPrepBell c inv) ≤ 2 := by
  apply FamilyPreparation.program_depth
  intro J _
  cases inv <;> apply FamilyPreparation.program_depth <;> intros <;> decide

private def localBell (inv : Bool) : Program Bool :=
  if inv then Kernels.uBellInv false true (by decide) else Kernels.uBell false true (by decide)

private theorem pairBellClock (P : PairData) (inv : Bool) (j : ℕ) :
    copyClockGates (if inv then P.uBellInvProg else P.uBellProg) j =
      ((Finset.univ : Finset P.TauIdx).toList).flatMap (fun τ =>
        (copyClockGates (localBell inv) j).map
          (Gate.rename (Pair.member (fun _ : P.TauIdx => Bool) P.bellPlace τ))) := by
  have roster {F G : Fintype P.TauIdx} :
      (@Finset.univ P.TauIdx F).toList = (@Finset.univ P.TauIdx G).toList :=
    congrArg Finset.toList (Finset.ext fun τ => ⟨fun _ => @Finset.mem_univ _ G τ,
      fun _ => @Finset.mem_univ _ F τ⟩)
  cases inv
  · rw [ite_eq_right Bool.false_ne_true,uBellProg,copyClockGates_placedFamily,localBell,
      ite_eq_right Bool.false_ne_true]
    exact congrArg (List.flatMap (fun τ : P.TauIdx =>
      (copyClockGates (Kernels.uBell false true (by decide)) j).map
        (Gate.rename (Pair.member (fun _ : P.TauIdx => Bool) P.bellPlace τ)))) roster
  · rw [ite_eq_left rfl,uBellInvProg,copyClockGates_placedFamily,localBell,ite_eq_left rfl]
    exact congrArg (List.flatMap (fun τ : P.TauIdx =>
      (copyClockGates (Kernels.uBellInv false true (by decide)) j).map
        (Gate.rename (Pair.member (fun _ : P.TauIdx => Bool) P.bellPlace τ)))) roster

private theorem placedLocalBell {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N) (inv : Bool)
    (J : Fin (nPairs c)) (τ : (pairData c J).TauIdx) (j : Fin 2) :
    (((copyClockGates (localBell inv) j.val).map
      (Gate.rename (Pair.member (fun _ : (pairData c J).TauIdx => Bool) (pairData c J).bellPlace τ))).map
      (Gate.rename (Pair.member (fun J : Fin (nPairs c) => (pairData c J).PWire) (pairPlace c) J))).map
      (Gate.rename place) =
        [prepBellGate place (if j.val = 0 then inv else !inv) ⟨J,τ⟩] := by
  fin_cases j <;> cases inv <;> rfl

set_option maxHeartbeats 600000 in
private theorem placedBell_referenceRow {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N) (inv : Bool)
    (j : Fin 2) :
    copyClockGates ((manuscriptPrepBell c inv).map (Layer.rename place)) j.val =
      (familyRoster c).map (prepBellGate place (if j.val = 0 then inv else !inv)) := by
  rw [copyClockGates_rename,manuscriptPrepBell,copyClockGates_placedFamily,List.map_flatMap,familyRoster,List.map_flatMap]
  apply List.flatMap_congr
  intro J _
  rw [pairBellClock,List.map_flatMap,List.map_flatMap,List.map_map]
  induction (Finset.univ : Finset (pairData c J).TauIdx).toList with
  | nil => rfl
  | cons τ tail ih =>
    rw [List.flatMap_cons,placedLocalBell,List.map_cons,ih]
    rfl

/-- The two emitted clocks have the exact manuscript Bell action on every
ambient ket, in either direction and also with an empty pair family. -/
theorem physicalPrepBell_action {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N) (bound stride : ℕ)
    (inv : Bool)
    (arity : ∀ J : Fin (nPairs c), ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound)
    (fit : ∀ J : Fin (nPairs c), (pairData c J).D2.length ≤ stride) (ψ : Ket (Fin N)) :
    run (physicalPrepBell place bound stride inv) ψ =
      run ((manuscriptPrepBell c inv).map (Layer.rename place)) ψ := by
  apply copyClockGates_run
  · rw [List.length_map]
    exact manuscriptPrepBell_depth c inv
  · intro j
    let i : Fin 2 := ⟨j.val,j.isLt⟩
    have row := placedBell_referenceRow place inv i
    change List.Perm _ (copyClockGates ((manuscriptPrepBell c inv).map (Layer.rename place)) i.val)
    rw [row]
    have perm := (prepBellRoster_perm c bound stride arity fit).trans (familyRoster_perm c).symm
    have get (k : Fin 2) :
        (physicalPrepBell place bound stride inv)[k.val].gates =
          (prepBellRoster c bound stride).map (prepBellGate place (if k.val = 0 then inv else !inv)) := by
      fin_cases k <;> rfl
    change List.Perm ((physicalPrepBell place bound stride inv)[i.val].gates) _
    rw [get i]
    exact perm.map _

end

end DepthReduction.Uniform.TerminalMergeReceiver
