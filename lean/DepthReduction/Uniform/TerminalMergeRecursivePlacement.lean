module

public import DepthReduction.Uniform.TerminalMergeRecursiveRanked
public import DepthReduction.Uniform.ShorProductCoefficientStream

/-! # Physical numbering carried through a recursive merge

The next active block uses the emitted last-occurrence order. Spectators
follow it in their previous physical order. A bounded query inverts the
spectator ranks once the active physical membership mask is emitted.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Bank Manuscript Paper.Composition TerminalInput TerminalSeedSerialize
  ShorCRTBankRank ShorProductCoefficientStream TerminalNamedCut TerminalMergeRecords

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
  (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) {n : ℕ}
  (ambient : (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ≃ Fin n)

/-- Complete next-round layout from the previously placed data,
spectators and fresh allocation. Its width is the ambient physical width. -/
def transportedPhysicalNumbering :
    ((transportedChain bs h).Register ⊕ (Merge.mergeEmitter.advance s).spectators.Wire) ≃ Fin n := by
  have size : (activeNames (transportedChain bs h)).length +
      (spectatorSlots Merge.mergeEmitter s ambient).length = n := by
    rw [transportedActiveNames_length h, spectatorSlots_length]
    have bound : Fintype.card (Merge.mergeChain s.chain).Register ≤ Fintype.card (Fin n) :=
      Fintype.card_le_of_injective _ ((Merge.mergeEmitter.placeOver s).trans ambient.toEmbedding).injective
    have active := Fintype.card_congr (activeDepthLayout (Merge.mergeChain s.chain))
    rw [Fintype.card_fin] at bound active
    change (activeNames (Merge.mergeChain s.chain)).length +
      (n - (activeNames (Merge.mergeChain s.chain)).length) = n
    omega
  exact (retainedLayout (transportedChain bs h) (Merge.mergeEmitter.advance s).spectators
    (spectatorNumbering Merge.mergeEmitter s ambient)).trans (finCongr size)

theorem transportedPhysicalNumbering_active (a : (transportedChain bs h).Register) :
    (transportedPhysicalNumbering s h ambient (.inl a)).val =
      (activeNames (transportedChain bs h)).idxOf a.val := rfl

theorem transportedPhysicalNumbering_spectator (w : (Merge.mergeEmitter.advance s).spectators.Wire) :
    (transportedPhysicalNumbering s h ambient (.inr w)).val =
      (activeNames (transportedChain bs h)).length +
        (spectatorSlots Merge.mergeEmitter s ambient).idxOf (ambient w.val) := rfl

private def unusedMask (E : Emitter) (r : RoundState) {n : ℕ}
    (phys : (r.old.sum (E.fresh r)).Wire ≃ Fin n) : Input := by
  classical
  exact ⟨n, fun i => decide (phys.symm i ∉ Set.range (E.placeOver r))⟩

private theorem unusedMask_hit (E : Emitter) (r : RoundState) {n : ℕ}
    (phys : (r.old.sum (E.fresh r)).Wire ≃ Fin n) (i : Fin n) :
    (unusedMask E r phys).read i.val = decide (i ∈ spectatorSlots E r phys) := by
  classical
  simp [unusedMask, Input.read, i.isLt, spectatorSlots_mem]

private theorem unusedMask_selected (E : Emitter) (r : RoundState) {n : ℕ}
    (phys : (r.old.sum (E.fresh r)).Wire ≃ Fin n) :
    selected (unusedMask E r phys) n = (spectatorSlots E r phys).map Fin.val := by
  classical
  have labels : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [List.finRange]
  rw [selected, ← labels, List.filter_map]
  apply congrArg (List.map Fin.val)
  unfold spectatorSlots
  apply List.filter_congr
  intro i _
  change (unusedMask E r phys).read i.val = _
  rw [unusedMask_hit]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using spectatorSlots_mem E r phys i

private theorem hits_eq_idxOf (mask : Input) {p : ℕ} (bound : p < mask.length)
    (hit : mask.read p = true) :
    hits mask p = (selected mask mask.length).idxOf p := by
  have split : selected mask mask.length = selected mask p ++
      p :: (((List.range (mask.length-(p+1))).map ((p+1)+·)).filter mask.read) := by
    change (List.range mask.length).filter mask.read = _
    conv_lhs => rw [show mask.length = (p+1)+(mask.length-(p+1)) by omega, List.range_add]
    simp only [List.range_succ (n := p), List.filter_append, List.filter_cons, hit,
      ite_true, List.append_assoc, List.singleton_append, selected]
  rw [split, List.idxOf_append_of_notMem (by simp [selected]), List.idxOf_cons_self, Nat.add_zero]
  unfold selected hits
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
    List.toFinset_filter, List.toFinset_range]

/-- Read an unused physical wire by its compact spectator ordinal.
The supplied mask is one exactly on the active placed wires. -/
def spectatorUnrankQuery (width activeMask : Query) : Query :=
  .pullback selectOuter width (.arithAt .sub (smallQuery 1) activeMask)

theorem spectatorUnrankQuery_eval (E : Emitter) (r : RoundState) {n : ℕ}
    (phys : (r.old.sum (E.fresh r)).Wire ≃ Fin n)
    (width activeMask : Query) (input : Input) (hwidth : width.eval input 0 = n)
    (exactMask : ∀ i : Fin n,
      activeMask.eval input i.val = (decide (phys.symm i ∈ Set.range (E.placeOver r))).toNat)
    (k : Fin (spectatorSlots E r phys).length) :
    (spectatorUnrankQuery width activeMask).eval input k.val =
      (phys ((spectatorNumbering E r phys).symm k).val).val := by
  classical
  let mask := unusedMask E r phys
  let pos := phys ((spectatorNumbering E r phys).symm k).val
  let tape : Input := ⟨width.eval input 0, fun i =>
    ((Query.arithAt .sub (smallQuery 1) activeMask).eval input i.val).testBit 0⟩
  have size : mask.length = n := rfl
  have tapeEq : tape = mask := by
    apply Input.eq_of_read hwidth
    intro i
    by_cases bound : i < n
    · have fit : i < tape.length := by simpa [tape, hwidth] using bound
      simp only [Input.read, fit, bound, tape, unusedMask, mask, dite_eq_left, Query.eval, Arith.eval,
        smallQuery_eval, exactMask ⟨i,bound⟩]
      by_cases ha : phys.symm ⟨i,bound⟩ ∈ Set.range (E.placeOver r) <;> simp [ha]
    · have invalid : ¬ i < tape.length := by simpa [tape, hwidth] using bound
      simp [Input.read, invalid, size, bound]
  have mem : pos ∈ spectatorSlots E r phys := by
    change phys ((spectatorNumbering E r phys).symm k).val ∈ spectatorSlots E r phys
    rw [spectatorNumbering_symm_val]
    exact List.get_mem _ k
  have hit : mask.read pos.val = true := by
    rw [unusedMask_hit]
    exact decide_eq_true mem
  have rank : hits mask pos.val = k.val := by
    rw [hits_eq_idxOf mask (show pos.val < mask.length from pos.isLt) hit, size, unusedMask_selected,
      idxOf_map_injective Fin.val Fin.val_injective, ← spectatorNumbering_val]
    exact congrArg Fin.val ((spectatorNumbering E r phys).apply_symm_apply k)
  change selectOuter.eval tape k.val = pos.val
  rw [tapeEq, ← rank]
  exact selectOuter_eval mask pos.val (show pos.val < mask.length from pos.isLt) hit

theorem spectatorUnrankQuery_workspace (width activeMask : Query) :
    ∃ C, ∀ n, (spectatorUnrankQuery width activeMask).workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, (spectatorUnrankQuery width activeMask).workspaceBits_le⟩

/-- The old physical width of a recursive merge can be read from the
preceding named frame, including its already-derived spectator header. -/
def previousFrameWidth (frame : Transducer) : Query :=
  queryThrough widthFromNames frame

theorem previousFrameWidth_eval (s : RoundState) (name : s.chain.Name → ℕ)
    (inj : Function.Injective name) (frame : Transducer) (input : Input)
    (frameExact : frame.output input = namedChainInput (Fintype.card s.spectators.Wire)
      (outgoingNamedCuts s.chain name) (encodedBanks s.chain name)) :
    (previousFrameWidth frame).eval input 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire := by
  change widthFromNames.eval (frame.output input) 0 = _
  rw [frameExact, widthFromNames_eval _ _ _ (outgoingNamedCuts_known s.chain name),
    namedWidth_encoded s.chain name inj]


/-- Exact allocation size as the four structural register counts. -/
theorem mergeFreshWidth_eq (c : ActiveChain) :
    Fintype.card (Merge.Res c) =
      Fintype.card (Merge.PairRes c) + (Fintype.card (Merge.Copy c) +
        (Fintype.card (Merge.RetT c) + Fintype.card (Merge.PassScratch c))) := by
  simp only [Merge.Res, Fintype.card_sum]

end

end DepthReduction.Uniform.TerminalMergeReceiver
