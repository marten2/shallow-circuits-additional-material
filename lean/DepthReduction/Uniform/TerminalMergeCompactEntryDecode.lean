module

public import DepthReduction.Uniform.TerminalMergeCompactEntry
public import DepthReduction.Uniform.TerminalMergePhysicalExterior

/-! # Decode the regrouped Bell rows on the actual exterior chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput
open ShorIntervalTreeClock (gates family_gates portEmbedding)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

abbrev BellSlots (c : ActiveChain) := Fin (nPairs c * (activeNames c).length)

def activeBellSite (c : ActiveChain) (i : BellSlots c) : Option (BellSite c) :=
  let q := finProdFinEquiv.symm i
  let a := (activeDepthLayout c).symm q.2
  if live : inPair c q.1.val a.val = true then some ⟨q.1,⟨a,live⟩⟩ else none

private theorem slotOf_activeBellSite (c : ActiveChain) (i : BellSlots c) (a : BellSite c)
    (someSite : activeBellSite c i = some a) :
    finProdFinEquiv (a.1,activeDepthLayout c a.2.val) = i := by
  dsimp only [activeBellSite] at someSite
  split at someSite
  · obtain rfl := Option.some.inj someSite
    simp only [Equiv.apply_symm_apply]
    exact finProdFinEquiv.apply_symm_apply i
  · cases someSite

def activeBellOrder (c : ActiveChain) : List (BellSite c) :=
  (List.finRange _).filterMap (activeBellSite c)

theorem activeBellOrder_nodup (c : ActiveChain) : (activeBellOrder c).Nodup := by
  apply List.Nodup.filterMap _ (List.nodup_finRange _)
  intro i j a hi hj
  exact (slotOf_activeBellSite c i a hi).symm.trans (slotOf_activeBellSite c j a hj)

section Physical

variable (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (hd : IsHD s.chain) (ro : NoReadOnly s.chain)

abbrev PhysicalEntryWidth := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)

def physicalBellPlacement :
    (Σ _ : BellSite s.chain, Bool) ↪ Fin (PhysicalEntryWidth s) :=
  (bellPlacement s.chain s.spectators.Wire hd ro).trans (endpointAmbient s h rows old inj).toEmbedding

def physicalCompactBell : Program (Fin (PhysicalEntryWidth s)) :=
  FamilyPreparation.program (fun _ => Bool) (physicalBellPlacement s h rows old inj hd ro)
    (activeBellOrder s.chain) (activeBellOrder_nodup s.chain) (fun _ => Teleport.bellMeasure false true (by decide))

theorem physicalCompactBell_depth : depth (physicalCompactBell s h rows old inj hd ro) ≤ 2 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => le_rfl)

private theorem activeBellSite_program (i : BellSlots s.chain) :
    exteriorSiteProgram false s h rows old inj i =
      (activeBellSite s.chain i).elim [] (fun a =>
        exteriorBellSiteProgram s h rows old inj a.1 a.2) := by
  unfold activeBellSite
  conv_lhs => rw [← finProdFinEquiv.apply_symm_apply i]
  rw [exteriorSiteProgram_bell]
  dsimp only
  split <;> rfl

theorem physicalCompactBell_run (ψ : Ket (Fin (PhysicalEntryWidth s))) :
    run (physicalCompactBell s h rows old inj hd ro) ψ =
      run ((List.finRange _).flatMap (exteriorSiteProgram false s h rows old inj)) ψ := by
  unfold physicalCompactBell
  rw [Relay.family_seq]
  unfold activeBellOrder
  have plan (l : List (BellSlots s.chain)) (φ : Ket (Fin (PhysicalEntryWidth s))) :
      (l.filterMap (activeBellSite s.chain)).foldl (fun x a => run
        (Seed.Native.Spatial.placed (Relay.member (fun _ => Bool) (physicalBellPlacement s h rows old inj hd ro) a)
          (Teleport.bellMeasure false true (by decide))) x) φ =
        run (l.flatMap (exteriorSiteProgram false s h rows old inj)) φ := by
    induction l generalizing φ with
    | nil => rfl
    | cons i l ih =>
      rw [List.filterMap_cons,List.flatMap_cons,run_append,activeBellSite_program]
      cases ha : activeBellSite s.chain i with
      | none => exact ih φ
      | some a =>
        rw [List.foldl_cons,ih]
        apply congrArg (run (l.flatMap _))
        unfold Seed.Native.Spatial.placed
        rw [Relay.parallel_seq,List.map_nil,run_nil]
        rfl
  exact plan _ _

private theorem gates_encode {w : ℕ} (p : Program (Fin w)) (k : ℕ) :
    (gates p k).map GateCode.encode = (encode p).clocks[k]?.getD [] := by
  simp only [gates,encode,List.getElem?_map]
  cases p[k]? <;> rfl

private theorem physicalCompactBell_clock (k : ℕ) :
    (gates (physicalCompactBell s h rows old inj hd ro) k).map GateCode.encode =
      (List.finRange _).flatMap
        (fun i => (exteriorSiteClocks false s h rows old inj i)[k]?.getD []) := by
  unfold physicalCompactBell activeBellOrder
  rw [family_gates,List.map_flatMap]
  let ls := List.finRange (nPairs s.chain * (activeNames s.chain).length)
  have every (l : List (BellSlots s.chain)) :
      ((l.filterMap (activeBellSite s.chain)).flatMap fun a =>
        ((gates (Teleport.bellMeasure false true (by decide)) k).map
          (Gate.rename (portEmbedding (physicalBellPlacement s h rows old inj hd ro) a))).map GateCode.encode) =
      l.flatMap (fun i => (exteriorSiteClocks false s h rows old inj i)[k]?.getD []) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.filterMap_cons,List.flatMap_cons]
      have row := exteriorSiteProgram_encode false s h rows old inj i
      rw [← row,activeBellSite_program]
      cases ha : activeBellSite s.chain i with
      | none =>
        change _ = (encode ([] : Program (Fin (PhysicalEntryWidth s)))).clocks[k]?.getD [] ++ _
        rw [show (encode ([] : Program (Fin (PhysicalEntryWidth s)))).clocks = [] from rfl,
          List.getElem?_nil,Option.getD_none,List.nil_append]
        exact ih
      | some a =>
        let e := portEmbedding (physicalBellPlacement s h rows old inj hd ro) a
        let meas := Teleport.bellMeasure false true (by decide)
        let site := exteriorBellSiteProgram s h rows old inj a.1 a.2
        have gateEq : meas.map (Layer.rename e) = site := rfl
        have codes : ((gates meas k).map (Gate.rename e)).map GateCode.encode =
            (encode site).clocks[k]?.getD [] := by
          rw [← ShorIntervalTreeClock.rename_gates e meas k,gateEq,gates_encode site k]
        rw [List.flatMap_cons,ih]
        exact congrArg (· ++ _) codes
  exact every ls

/-- Fill the two Bell clocks explicitly, including the empty operand. -/
def physicalCompactEnter : Program (Fin (PhysicalEntryWidth s)) :=
  sortedBoundary (physicalInputRoutingCut s h rows old inj) ::
    [(physicalCompactBell s h rows old inj hd ro)[0]?.getD idle,
     (physicalCompactBell s h rows old inj hd ro)[1]?.getD idle]

theorem physicalCompactEnter_depth : depth (physicalCompactEnter s h rows old inj hd ro) = 3 := rfl

theorem physicalCompactEnter_clocks : (encode (physicalCompactEnter s h rows old inj hd ro)).clocks =
    sortedBoundaryRow (physicalInputRoutingCut s h rows old inj) ::
      ([0,1] : List ℕ).map (fun k => (List.finRange _).flatMap
        (fun i => (exteriorSiteClocks false s h rows old inj i)[k]?.getD [])) := by
  unfold physicalCompactEnter
  simp only [encode,List.map_cons,List.map_nil,sortedBoundaryRow_encode]
  rw [← physicalCompactBell_clock s h rows old inj hd ro 0,← physicalCompactBell_clock s h rows old inj hd ro 1]
  rfl

theorem physicalCompactEnter_run (ψ : Ket (Fin (PhysicalEntryWidth s))) :
    run (physicalCompactEnter s h rows old inj hd ro) ψ =
      run (sortedBoundary (physicalInputRoutingCut s h rows old inj) ::
        ((List.finRange _).flatMap (exteriorSiteProgram false s h rows old inj))) ψ := by
  let bells := physicalCompactBell s h rows old inj hd ro
  have dep : bells.length ≤ 2 := physicalCompactBell_depth ..
  have pad (φ : Ket (Fin (PhysicalEntryWidth s))) :
      run [bells[0]?.getD idle,bells[1]?.getD idle] φ = run bells φ := by
    generalize bells = l at dep ⊢
    rcases l with _ | ⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩
    · simp [run,idle]
    · simp [run,idle]
    · rfl
    · simp at dep
  change run [bells[0]?.getD idle,bells[1]?.getD idle]
      (sweep (sortedBoundary (physicalInputRoutingCut s h rows old inj)).gates ψ) = _
  rw [pad]
  exact physicalCompactBell_run s h rows old inj hd ro _

end Physical

end

end DepthReduction.Uniform.TerminalMergeReceiver
