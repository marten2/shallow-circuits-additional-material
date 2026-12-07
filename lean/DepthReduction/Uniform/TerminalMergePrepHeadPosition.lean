module

public import DepthReduction.Uniform.TerminalMergePrepHeadScan
public import DepthReduction.Uniform.TerminalMergeCopyEndpoint

/-! # Resolve an actual preparation head on the live or unused branch -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalMergeBanks TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut
  TerminalMergeSchedule TerminalSerializedChain ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

noncomputable section

/-- Preparation uses the emitted zero slot of each receiver family.
The rest of the merge uses the physical chart after the old-to-emitted
receiver transport. These charts differ only within receiver families. -/
def alignedPrepAmbient (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ≃
      Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  (Equiv.sumCongr (Equiv.refl _) (resourceRelabel h).symm).trans (prepHeadAmbient s h rows order old inj)

theorem alignedPrepAmbient_head (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (w : PairRes s.chain) :
    alignedPrepAmbient s h rows order old inj (.inr (.inl w)) =
      prepHeadAmbient s h rows order old inj
        (.inr (copySlotResource w ((receiverSlotPerm h w).symm none))) := by
  have act (a : FamilySlot w) :
      resourceRelabel h (copySlotResource w a) = copySlotResource w (receiverSlotPerm h w a) := by
    unfold resourceRelabel
    cases a with
    | none =>
      change (resFamilyChart s.chain).symm (.inl ⟨w,receiverSlotPerm h w none⟩) = _
      cases receiverSlotPerm h w none <;> rfl
    | some j =>
      change (resFamilyChart s.chain).symm (.inl ⟨w,receiverSlotPerm h w (some j)⟩) = _
      cases receiverSlotPerm h w (some j) <;> rfl
  change prepHeadAmbient s h rows order old inj (.inr ((resourceRelabel h).symm (.inl w))) = _
  congr 2
  apply (resourceRelabel h).injective
  rw [Equiv.apply_symm_apply,act,Equiv.apply_symm_apply]
  rfl

theorem prepHeadAmbient_endpoint (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (work : Bool) :
    prepHeadAmbient s h rows order old inj (.inr (endpointRes s.chain J a work)) =
      endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a work)) := by
  let w := endpointRes s.chain J a work
  have off : ¬ (isCutPairHead (resourceRelabel h w) = true ∧ resourceRelabel h w ∉ retireRoster rows) := by
    rw [resourceRelabel_endpointRes h J a work]
    apply not_and_of_not_left
    cases work <;> rintro eq <;> cases eq
  change finSumFinEquiv (.inr (prepHeadNumbering h rows order old inj w)) = _
  rw [prepHeadNumbering_fixed h rows order old inj w off]
  exact cutHeadAmbient_endpoint s h rows order old inj J a work

theorem alignedPrepAmbient_endpoint (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (work : Bool) :
    alignedPrepAmbient s h rows order old inj (.inr (endpointRes s.chain J a work)) =
      endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a work)) := by
  let w := endpointRes s.chain J a work
  have fixed : (resourceRelabel h).symm w = w :=
    (Equiv.symm_apply_eq _).mpr (resourceRelabel_endpointRes h J a work).symm
  change prepHeadAmbient s h rows order old inj (.inr ((resourceRelabel h).symm w)) = _
  rw [fixed,prepHeadAmbient_endpoint]

/-- A simple prep head found in the emitted banks uses the emitted head rank.
Otherwise it uses the next source-ordered block at the start of the unused
cut-head interval. The raw operand supplies every offset. -/
@[no_expose] def rawPrepHeadPositionQuery (bound k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query) : Query :=
  chooseQuery (mergeNameOccursQuery k banks target)
    (mergeFactorDescriptorPositionQuery k banks oldWidth target)
    (.arithAt .add (.reindex (exteriorGraphTailQuery bound banks oldWidth retiredWidth) (smallQuery 0))
      (inactivePrepHeadRankQuery k banks target))

theorem rawPrepHeadPositionQuery_eval (bound k : ℕ) (banks : Transducer) (oldWidth retiredWidth target : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    (hd : IsHD s.chain) (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldWidthExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (w : PairRes s.chain) (simple : isSimplePrepHead (.inl w) = true)
    (code : target.eval (mergeTape cuts (encodedBanks s.chain name)) r =
      factorPositionCode (fun a : s.chain.Register => name a.val) (.inr (.inl w))) :
    (rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth target).eval (mergeTape cuts (encodedBanks s.chain name)) r =
      (alignedPrepAmbient s h rows order (fun a => name a.val) (inj.comp Subtype.val_injective) (.inr (.inl w))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun a => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let actual := encodedBanks (factorChildChain rows) (factorPositionCode old)
  let start := exteriorGraphTailQuery bound banks oldWidth retiredWidth
  have guard : (mergeNameOccursQuery k banks target).eval t r =
      (decide ((Sum.inl w : Res s.chain) ∈ retireRoster rows)).toNat := by
    rw [mergeNameOccursQuery_eval k banks target t actual bankExact r room,code,
      decide_eq_decide.mpr (prepHeadBank_mem rows old oldInj _)]
  rw [rawPrepHeadPositionQuery,chooseQuery_eval _ _ _ _ _ (guard ▸ Bool.toNat_le _),guard]
  by_cases live : (Sum.inl w : Res s.chain) ∈ retireRoster rows
  · rw [decide_eq_true live,Bool.toNat_true,ite_eq_left rfl]
    have atHead : resourceRelabel h ((resourceRelabel h).symm (.inl w)) = .inl w :=
      (resourceRelabel h).apply_symm_apply _
    have live' : resourceRelabel h ((resourceRelabel h).symm (.inl w)) ∈ retireRoster rows := by rw [atHead]; exact live
    rw [mergeFactorDescriptorPositionQuery_retire_eval k s h rows old oldInj banks oldWidth target t r room
      bankExact oldWidthExact _ live' (by rw [atHead]; exact code)]
    change (retireAmbient s h rows (.inr ((resourceRelabel h).symm (.inl w)))).val =
      (prepHeadAmbient s h rows order old oldInj (.inr ((resourceRelabel h).symm (.inl w)))).val
    rw [prepHeadAmbient_active s h rows order old oldInj _ live']
  · rw [decide_eq_false live,Bool.toNat_false,ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    let p : InactivePrepHead rows := ⟨⟨.inl w,isCutPairHead_of_simple simple,live⟩,simple⟩
    have startExact := exteriorGraphTailQuery_eval bound banks oldWidth retiredWidth s.chain name inj cuts table hd hro degree h rows bankExact retExact
    change start.eval t ((smallQuery 0).eval t r) + (inactivePrepHeadRankQuery k banks target).eval t r =
      (finSumFinEquiv (.inr (prepHeadNumbering h rows order old oldInj ((resourceRelabel h).symm p.val.val)))).val
    rw [smallQuery_eval,show start.eval t 0 = oldWidth.eval t 0 + graphTail h rows from startExact,
      oldWidthExact,inactivePrepHeadRankQuery_eval k banks target s.chain name inj cuts table rows bankExact r room]
    change _ = (activeNames s.chain).length + Fintype.card s.spectators.Wire +
      (prepHeadNumbering h rows order old oldInj ((resourceRelabel h).symm p.val.val)).val
    rw [prepHeadNumbering_inactive h rows order old oldInj p,
      show target.eval t r = prepHeadDescriptor old p from code]
    simp only [old, Nat.add_assoc]

theorem rawPrepHeadPositionQuery_workspace (bound k : ℕ) (banks : Transducer) (oldWidth retiredWidth target : Query) :
    ∃ C, ∀ n, (rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth target).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth target).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
