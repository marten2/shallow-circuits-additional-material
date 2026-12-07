module

public import DepthReduction.Uniform.TerminalMergeCopyAlignment
public import DepthReduction.Uniform.TerminalMergeCopyPhysicalSlot
public import DepthReduction.Uniform.TerminalMergeExtractionSelectedRows

/-! # Exact phase of preparation with the emitted receiver order -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

private theorem slotResource_relabel {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (w : PairRes c) (a : FamilySlot w) :
    resourceRelabel h (copySlotResource w a) = copySlotResource w (receiverSlotPerm h w a) := by
  have lhs (b : FamilySlot w) :
      resFamilyChart c (copySlotResource w b) = .inl ⟨w,b⟩ := by cases b <;> rfl
  change (resFamilyChart c).symm (((Equiv.sigmaCongrRight (receiverSlotPerm h)).sumCongr
    (Equiv.refl _)) (resFamilyChart c (copySlotResource w a))) = _
  rw [lhs]
  apply (resFamilyChart c).injective
  rw [Equiv.apply_symm_apply,lhs]
  rfl

private theorem copyParity {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (r : Res c → Bool) (w : PairRes c) :
    Junction.parity ((copyWires w).map fun p => Sum.elim (fun _ => false) (r ∘ resourceRelabel h) p) =
      Junction.parity ((copyWires w).map fun p => Sum.elim (fun _ => false) r p) := by
  simp only [← slot_parity]
  let slot := Equiv.ofBijective (slotIdx (nCopies c w)) (slotIdx_bijective (nCopies c w))
  let p := (slot.trans (receiverSlotPerm h w)).trans slot.symm
  have indexed (a : NativeSlots.Wire (nCopies c w)) : slotRes w a = copySlotResource w (slot a) := by
    change slotRes w a = copySlotResource w (slotIdx _ a)
    unfold slotRes
    cases slotIdx _ a <;> rfl
  have f : (fun a => (r ∘ resourceRelabel h) (slotRes w a)) = (fun a => r (slotRes w a)) ∘ p := by
    funext a
    simp only [Function.comp_apply,indexed,slotResource_relabel,p,Equiv.trans_apply,Equiv.apply_symm_apply]
  rw [f,slotParity_permutation]

/-- On the zero input the complete preparation is invariant under the
wire permutation inside each copied record family. This includes the
phase of the prepared state. -/
theorem mergePreparation_receiver_invariant {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) :
    relabel (resourceRelabel h) (run (prepProgram c) (NativeBank.basis fun _ => false)) =
      run (prepProgram c) (NativeBank.basis fun _ => false) := by
  funext r
  let z (x : Res c → Bool) : Wl c Unit → Bool := Sum.elim (fun _ => false) x
  change run (prepProgram c) _ (z (r ∘ resourceRelabel h) ∘ Sum.inr) =
    run (prepProgram c) _ (z r ∘ Sum.inr)
  rw [prep_amp,prep_amp,pend_zero,pend_zero]
  have equal (J : Fin (nPairs c)) : pairAmp J (z (r ∘ resourceRelabel h)) = pairAmp J (z r) := by
    unfold pairAmp
    congr 2
    funext w
    have read (x : Res c → Bool) (v : Pos c) : z x (wl v) = Sum.elim (fun _ => false) x v := by
      cases v <;> rfl
    simp only [read]
    exact copyParity h r ⟨J,w⟩
  have scratch (q : PassScratch c) : z (r ∘ resourceRelabel h) (scrW q) = z r (scrW q) := rfl
  simp only [equal,scratch]

/-- Every emitted copy slot uses the common preparation chart, including
the selected head. The refinement of the inactive retire interval
cannot move an active copy-family member. -/
theorem emittedCopySlot_selected (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (w : Copied s.chain) (j : Fin (nCopies s.chain w.val+1)) :
    emittedCopyPhysicalSlot s h rows w.val j =
      selectedExtractionAmbient s h rows order old inj
        (.inr (copySlotResource w.val (finSuccEquiv _ j))) := by
  let slot := finSuccEquiv _ j
  let a := (receiverSlotPerm h w.val).symm slot
  let r := copySlotResource w.val a
  have shape : resourceRelabel h r = copySlotResource w.val slot := by
    rw [show r = copySlotResource w.val a from rfl,slotResource_relabel]
    exact congrArg (copySlotResource w.val) (Equiv.apply_symm_apply _ _)
  have nonempty : 0 < (receivers s.chain w.val).length := by
    have := w.property
    change 0 < (receivers s.chain w.val).length - 1 at this
    omega
  have pos : (Sum.inr r : Pos s.chain) = slotPosition w.val a := by
    change (Sum.inr (copySlotResource w.val a) : Pos s.chain) = slotPosition w.val a
    cases a <;> rfl
  have active := (retireRoster_mem_of_transport h rows order r).mpr
    (pos.symm ▸ (familySlot_in_merge w.val nonempty a))
  have loc : (resourceRelabel h).symm (copySlotResource w.val slot) = r :=
    (Equiv.symm_apply_eq _).mpr shape.symm
  change retireAmbient s h rows (.inr r) =
    extractionAmbient s h rows order old inj (.inr ((resourceRelabel h).symm (copySlotResource w.val slot)))
  rw [loc,extractionAmbient_active s h rows order old inj r active]

/-- A preparation placed with the emitted head and encoder has the
original prepared vector on the common extraction chart. -/
theorem mergePreparation_onSelectedChart (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (ψ : Ket s.old.Wire) :
    let prep := run (prepProgram s.chain) (NativeBank.basis fun _ => false)
    relabel (selectedExtractionAmbient s h rows order old inj) (tensor ψ prep) =
      relabel (extractionAmbient s h rows order old inj) (tensor ψ prep) := by
  let p := resourceRelabel h
  let prep := run (prepProgram s.chain) (NativeBank.basis fun _ => false)
  let e : Wl s.chain s.spectators.Wire ≃ _ := extractionAmbient s h rows order old inj
  have inverse : relabel p.symm prep = prep := by
    have eq : relabel p prep = prep := mergePreparation_receiver_invariant h
    exact (congrArg (relabel p.symm) eq.symm).trans (Kernels.relabel_relabel_symm p.symm prep)
  funext z
  change ψ (z ∘ e ∘ Sum.inl) * (relabel p.symm prep) (z ∘ e ∘ Sum.inr) =
    ψ (z ∘ e ∘ Sum.inl) * prep (z ∘ e ∘ Sum.inr)
  rw [inverse]

end

end DepthReduction.Uniform.TerminalMergeReceiver
