module

public import DepthReduction.Uniform.TerminalMergePrepCopyRows

/-! # The three emitted copy clocks on one native slot family -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

private theorem slotPositions (k : ℕ) :
    (NativeSlots.positions k).Nodup ∧ ∀ w, w ∈ NativeSlots.positions k := by
  induction k with
  | zero => exact ⟨by decide,fun ⟨⟩ => by decide⟩
  | succ k ih =>
    constructor
    · simp [NativeSlots.positions,List.Nodup.map Sum.inr_injective ih.1]
    · rintro (⟨⟩|w) <;> simp [NativeSlots.positions,ih.2]

private theorem slotHadamards (k : ℕ) :
    copyClockGates (NativeSlots.hadamards k) 0 = (NativeSlots.positions k).map Gate.H := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [NativeSlots.hadamards,copyClockGates_parallel,ih]
    simp only [NativeSlots.positions,List.map_cons,List.map_map]
    rfl

/-- Slot numbering identifies the physical fanout targets as a set, and
the complete final Hadamard row up to gate order. -/
theorem placedCopyClock_perm (clock : Fin 3) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (w : Copied s.chain) :
    let a := Function.Embedding.inr.trans (selectedExtractionAmbient s h rows order old inj).toEmbedding
    let W := fun v : Copied s.chain => NativeSlots.Wire (nCopies s.chain v.val)
    let e := (Pair.member W (encPlace s.chain) w).trans a
    (placedFamilyGateRow clock s h rows w).Perm
      ((copyClockGates (NativeSlots.encode (nCopies s.chain w.val)) clock.val).map (Gate.rename e)) := by
  let k := nCopies s.chain w.val
  let W := fun v : Copied s.chain => NativeSlots.Wire (nCopies s.chain v.val)
  let a := Function.Embedding.inr.trans (selectedExtractionAmbient s h rows order old inj).toEmbedding
  let e := (Pair.member W (encPlace s.chain) w).trans a
  let p := emittedCopyPhysicalSlot s h rows w.val
  let σ : Fin (k+1) ≃ NativeSlots.Wire k :=
    (finSuccEquiv k).trans (Equiv.ofBijective _ (slotIdx_bijective k)).symm
  have pos (j : Fin (k+1)) : p j = e (σ j) := by
    rw [show p j = _ from emittedCopySlot_selected s h rows order old inj w j]
    change a (copySlotResource w.val (finSuccEquiv k j)) = a (slotRes w.val (σ j))
    have index : slotIdx k (σ j) = finSuccEquiv k j :=
      (Equiv.ofBijective _ (slotIdx_bijective k)).apply_symm_apply _
    congr 1
    unfold slotRes
    rw [show slotIdx (nCopies s.chain w.val) (σ j) = _ from index]
    cases finSuccEquiv k j <;> rfl
  have live : σ 0 = NativeSlots.live k := by
    apply slotIdx_injective
    change (Equiv.ofBijective _ (slotIdx_bijective k)) ((Equiv.ofBijective _ (slotIdx_bijective k)).symm _) = _
    rw [Equiv.apply_symm_apply,finSuccEquiv_zero,slotIdx_live]
  have targets : ((List.finRange k).map (fun i => p i.succ)).toFinset =
      (Finset.univ.erase (NativeSlots.live k)).map e := by
    ext x
    simp only [List.mem_toFinset,List.mem_map,List.mem_finRange,true_and,Finset.mem_map,
      Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i.succ,fun eq => Fin.succ_ne_zero i (σ.injective (eq.trans live.symm)),(pos _).symm⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨j,rfl⟩ := σ.surjective v
      refine Fin.cases (motive := fun j => σ j ≠ NativeSlots.live k → ∃ i : Fin k, p i.succ = e (σ j))
        (fun no => (no live).elim) (fun i _ => ⟨i,pos _⟩) j hv
  change (placedFamilyGateRow clock s h rows w).Perm
    ((copyClockGates (NativeSlots.encode k) clock.val).map (Gate.rename e))
  fin_cases clock
  · change [Gate.H (p 0)].Perm [Gate.H (e (NativeSlots.live k))]
    rw [pos,live]
  · change [Gate.fanout (p 0) _ _].Perm [Gate.fanout (e (NativeSlots.live k)) _ _]
    have eq : p 0 = e (NativeSlots.live k) := (pos 0).trans (congrArg e live)
    apply List.Perm.of_eq
    congr 2
  · change ((List.finRange (k+1)).map (fun i => Gate.H (p i))).Perm
      ((copyClockGates (NativeSlots.hadamards k) 0).map (Gate.rename e))
    rw [slotHadamards,List.map_map]
    have perm : ((List.finRange (k+1)).map σ).Perm (NativeSlots.positions k) := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective) (slotPositions k).1).mpr
      intro v
      simp [(slotPositions k).2,σ.surjective v]
    simpa only [List.map_map,Function.comp_def,pos,Gate.rename] using perm.map (fun v => Gate.H (e v))

end

end DepthReduction.Uniform.TerminalMergeReceiver
