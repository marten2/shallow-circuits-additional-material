module

public import DepthReduction.Uniform.TerminalMergePrepCopyLocal

/-! # Exact action of the numbered copy and retirement clocks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalMergeBanks TerminalNamedCut
  TerminalSerializedChain SerializedScan ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- Gate permutations within disjoint clocks preserve the exact action;
an empty decoded clock can pad a shorter reference circuit. -/
theorem copyClockGates_run {W : Type} [DecidableEq W] (p q : Program W)
    (len : q.length ≤ p.length) (rows : ∀ i : Fin p.length,
      (p[i.val]).gates.Perm (copyClockGates q i.val)) (ψ : Ket W) : run p ψ = run q ψ := by
  induction p generalizing q ψ with
  | nil => cases q <;> first | rfl | simp at len
  | cons l p ih =>
    cases q with
    | nil =>
      have head := copySweep_perm (rows ⟨0,by simp⟩) l.disjoint ψ
      change sweep l.gates ψ = ψ at head
      rw [run_cons,head]
      exact ih [] (Nat.zero_le _) (fun i => rows ⟨i.val+1,by simp⟩) ψ
    | cons m q =>
      have head := copySweep_perm (rows ⟨0,by simp⟩) l.disjoint ψ
      change sweep l.gates ψ = sweep m.gates ψ at head
      rw [run_cons,run_cons,head]
      exact ih q (by simpa using len) (fun i => rows ⟨i.val+1,by simp⟩) _

/-- All three copy rows act as the manuscript family encoder on the
selected chart for arbitrary physical inputs, also when the family is empty. -/
theorem emittedCopyClocks_action (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    {m : ℕ} (family : Fin m ≃ Copied s.chain)
    (ls : Fin 3 → Layer (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))))
    (decoded : ∀ i, (ls i).gates =
      (List.finRange m).flatMap (fun j => placedFamilyGateRow i s h rows (family j)))
    (ψ : Ket _) :
    let a := Function.Embedding.inr.trans (selectedExtractionAmbient s h rows order old inj).toEmbedding
    run (List.ofFn ls) ψ = run ((encProg s.chain).map (Layer.rename a)) ψ := by
  let c := s.chain
  let a := Function.Embedding.inr.trans (selectedExtractionAmbient s h rows order old inj).toEmbedding
  let W := fun v : Copied c => NativeSlots.Wire (nCopies c v.val)
  let p := fun w : Copied c => NativeSlots.encode (nCopies c w.val)
  let roster := (Finset.univ : Finset (Copied c)).toList
  have perm : ((List.finRange m).map family).Perm roster := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map family.injective) (Finset.nodup_toList _)).mpr
    intro w
    simp [family.surjective w]
  apply copyClockGates_run
  · rw [List.length_map,List.length_ofFn]
    exact encProg_depth (c := s.chain)
  · intro j
    let i : Fin 3 := ⟨j.val,by simpa using j.isLt⟩
    change ((List.ofFn ls)[j.val]).gates.Perm (copyClockGates ((encProg c).map (Layer.rename a)) i.val)
    rw [List.getElem_ofFn,decoded i,copyClockGates_rename]
    change List.Perm _ ((copyClockGates (FamilyPreparation.program W (encPlace c) roster _ p) i.val).map (Gate.rename a))
    rw [copyClockGates_placedFamily,List.map_flatMap]
    have same : ((List.finRange m).map family).flatMap (placedFamilyGateRow i s h rows) =
        (List.finRange m).flatMap (fun j => placedFamilyGateRow i s h rows (family j)) := by
      simp [List.flatMap_map]
    rw [← same]
    apply (perm.flatMap (fun w _ => placedCopyClock_perm i s h rows order old inj w)).trans
    apply List.Perm.of_eq
    simp only [List.map_map,Function.comp_def,Pair.gate_rename_rename]
    rfl

/-- The four decoded clocks implement the copy and retire suffix with
exact phase on the common physical chart. -/
theorem emittedCopyRetire_action (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    {m : ℕ} (family : Fin m ≃ Copied s.chain)
    (ls : Fin 3 → Layer (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))))
    (decoded : ∀ i, (ls i).gates =
      (List.finRange m).flatMap (fun j => placedFamilyGateRow i s h rows (family j)))
    (ψ : Ket _) :
    let a := Function.Embedding.inr.trans (selectedExtractionAmbient s h rows order old inj).toEmbedding
    run ((List.ofFn ls) ++ [sortedBoundary (physicalRetireCut s h rows)]) ψ =
      run ((encProg s.chain ++ [retLayer s.chain]).map (Layer.rename a)) ψ := by
  simp only [List.map_append,run_append,List.map_cons,List.map_nil]
  rw [emittedCopyClocks_action s h rows order old inj family ls decoded,
    selectedRetireLayer_action s h rows order old inj]

/-- The four clocks emitted from the raw merge tape decode to the exact native
copy-and-retire suffix, on the same selected physical layout. -/
theorem rawCopyRetireClocks_action (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let old := fun a : s.chain.Register => name a.val
    let a := Function.Embedding.inr.trans (selectedExtractionAmbient s h (factorExpandedBanks h)
      (factorExpandedBanks_perm h) old (inj.comp Subtype.val_injective)).toEmbedding
    ∃ (code : CircuitCode) (prog : Program (Fin N)),
      code.width = N ∧ code.clocks.length = 4 ∧
      (rawCopyRetireClocks bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
        Input.ofList (putList (putList putGate) code.clocks) ∧
      (CircuitCode.mk N code.clocks).decode = some prog ∧
      ∀ ψ, run prog ψ = run ((encProg s.chain ++ [retLayer s.chain]).map (Layer.rename a)) ψ := by
  obtain ⟨family,ls,_,decoded,emitted,parsed⟩ :=
    rawCopyRetireClocks_output bound oldWidth s name inj cuts table hd hro degree h symbolic oldExact
  refine ⟨⟨_,_⟩,_,rfl,?_,emitted,parsed,?_⟩
  · simp
  · exact emittedCopyRetire_action s h (factorExpandedBanks h) (factorExpandedBanks_perm h)
      _ (inj.comp Subtype.val_injective) family ls decoded

end

end DepthReduction.Uniform.TerminalMergeReceiver
