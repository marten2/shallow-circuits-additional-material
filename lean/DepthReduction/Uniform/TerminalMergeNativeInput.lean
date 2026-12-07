module

public import DepthReduction.Uniform.NativeSeedReadOnly
public import DepthReduction.Uniform.TerminalMergeChildElimination
public import DepthReduction.Uniform.TerminalMergeFromZero

/-! # Feed native source clocks into the complete first merge

The seed stream may include growing fanout. Elimination uses the actual
literal occurrences and cuts of that same stream before any physical
pair preparation is emitted.
-/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedFrame

open Bank Circuit CircuitCode Seed Manuscript Merge Paper.Composition TerminalMergeRecords
  TerminalMergeReceiver TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalSeedSerialize
  TerminalOrdinaryElimination TerminalSourceNamedFrame TerminalMergeChildElimination SerializedSeedNames TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] Merge.decRes

/-- The order on literal occurrences is the native seed generator's order. -/
@[reducible] def orderedChain {n : ℕ} (p : Program (Fin n)) : ActiveChain where
  Name := Seed.Wire n
  banks := relayBanks p
  cut := (relayChain (ofOrdinary p)).cut

private theorem orderedChain_wires {n : ℕ} (p : Program (Fin n)) :
    (orderedChain p).wires = (relayChain (ofOrdinary p)).wires := by
  ext a
  exact List.mem_toFinset.trans ((supportPerm (relayBanks_perm p)).mem_iff.trans List.mem_toFinset.symm)

/-- The native seed order preserves each typed bank's support and timing. -/
theorem orderedChain_isHD {n : ℕ} (p : Program (Fin n)) : IsHD (orderedChain p) := by
  let c := relayChain (ofOrdinary p)
  have hd : IsHD c := relayChain_isHD (ofOrdinary p)
  have order := List.forall₂_iff_get.mp (relayBanks_perm p)
  refine ⟨hd.unique,?_,?_⟩
  · intro a b cut
    change 1 ≤ b ∧ b ≤ (relayBanks p).length
    rw [order.1]
    exact hd.inRange a b cut
  · intro j row rowEq term mem a occurs b cut
    have fit : j < (relayBanks p).length := (List.getElem?_eq_some_iff.mp rowEq).1
    have orig := order.1 ▸ fit
    have perm := order.2 j fit orig
    have same := Option.some.inj ((List.getElem?_eq_getElem fit).symm.trans rowEq)
    have inside : term ∈ (relayBanks p)[j]'fit := same.symm ▸ mem
    exact hd.local' j _ (List.getElem?_eq_getElem orig) term (perm.mem_iff.mp inside) a occurs b cut

private theorem orderedChain_degree {n : ℕ} (p : Program (Fin n)) : DegreeLE (orderedChain p) 12 := by
  intro row hrow term hterm
  have numericRow : row.map (List.map wireName) ∈ numericSeedBanks (relayBanks p) :=
    List.mem_map.mpr ⟨row,hrow,rfl⟩
  have numericTerm : term.map wireName ∈ row.map (List.map wireName) := List.mem_map.mpr ⟨term,hterm,rfl⟩
  simpa only [List.length_map] using bankDegree p _ numericRow _ numericTerm

private theorem orderedChain_cutTable {n : ℕ} (p : Program (Fin n)) :
    CutTable (orderedChain p) wireName (sourceCuts true n (numericSeedBanks (relayBanks p))) := by
  intro i w
  let z : (relayChain (ofOrdinary p)).Register := ⟨w.val,orderedChain_wires p ▸ w.property⟩
  exact rawCut_relay_perm (ofOrdinary p) (relayBanks p) (relayBanks_perm p) i z

/-- Read native circuit bytes and emit the first merge's raw operand,
with all read-only occurrences eliminated at their actual source sites. -/
@[no_expose] def eliminatedOperand : Transducer :=
  emitOperand.comp NativeSeedReadOnly.nativeRelayRaw

/-- The native seed supplies all premises of the complete raw merge
without supplying a separate cut, bank, or occurrence tape. -/
theorem eliminatedOperand_exact {n : ℕ} (p : Program (Fin n)) (pos : 0 < n) :
    let c := Elim.elimChain (orderedChain p)
    let name := eliminatedName wireName (c := orderedChain p)
    let cuts := encodedCuts c name
    eliminatedOperand.output (Input.ofList (encode p).bits) = mergeTape cuts (encodedBanks c name) ∧
      CutTable c name cuts ∧ IsHD c ∧ NoReadOnly c ∧ DegreeLE c 12 := by
  rw [eliminatedOperand,Transducer.comp_output,NativeSeedReadOnly.nativeRelayRaw_output p pos]
  exact emitOperand_next (orderedChain p) wireName wireName_injective _
    (orderedChain_cutTable p) (orderedChain_isHD p) (orderedChain_degree p)

/-- A fixed transducer for the first complete merge of a native source.
Its terminal middle still uses one physical tick per retained bank. -/
@[no_expose] def emitFirstMerge : Transducer :=
  (rawFirstNativeMerge 12 exteriorOldCount).comp eliminatedOperand

/-- The decoder and exact physical action apply to native source clocks
including large fanouts, on the read-only-eliminated seed register. -/
theorem emitFirstMerge_read {n : ℕ} (p : Program (Fin n)) (pos : 0 < n) :
    let c := Elim.elimChain (orderedChain p)
    let name := eliminatedName wireName (c := orderedChain p)
    let inj := eliminatedName_injective (c := orderedChain p) wireName wireName_injective
    let old := fun a : c.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let s : RoundState := ⟨c,⟨PEmpty,inferInstance,inferInstance⟩⟩
    ∃ (hd : IsHD c) (hro : NoReadOnly c)
      (bs : List (Poly (Merge.Sym c))) (h : List.Forall₂ List.Perm bs (symBanks c))
      (N : ℕ) (fits : CanonicalMergeOldWidth s ≤ N) (q : Program (Fin N)),
        let rows := factorExpandedBanks h
        let order := factorExpandedBanks_perm h
        let entry := alignedPrepAmbient s h rows order old oldInj
        let leave := extractionAmbient s h rows order old oldInj
        read (emitFirstMerge.output (Input.ofList (encode p).bits)).toList = some ⟨N,q⟩ ∧
        ∀ ψ : Ket s.old.Wire,
          run q (cleanPrefix fits (relabel entry (tensor ψ (NativeBank.basis fun _ : Res c => false)))) =
            cleanPrefix fits (relabel leave
              (tensor (Circuit.TerminalChain.execute s.steps ψ)
                ((mergeGadget s).physical (merge_branches s hd hro)).records)) := by
  let c := Elim.elimChain (orderedChain p)
  let name := eliminatedName wireName (c := orderedChain p)
  let inj := eliminatedName_injective (c := orderedChain p) wireName wireName_injective
  let cuts := encodedCuts c name
  let s : RoundState := ⟨c,⟨PEmpty,inferInstance,inferInstance⟩⟩
  obtain ⟨source,table,hd,hro,degree⟩ := eliminatedOperand_exact p pos
  have width : exteriorOldCount.eval (mergeTape cuts (encodedBanks c name)) 0 =
      (activeNames c).length + Fintype.card s.spectators.Wire := by
    change exteriorOldCount.eval (mergeTape cuts (encodedBanks c name)) 0 = (activeNames c).length + 0
    rw [Nat.add_zero]
    exact exteriorOldCount_eval c name inj cuts
  obtain ⟨bs,h,N,fits,q,_,decoded,action⟩ :=
    rawFirstNativeMerge_read 12 exteriorOldCount s name inj cuts table hd hro degree width
  refine ⟨hd,hro,bs,h,N,fits,q,?_,action⟩
  rw [emitFirstMerge,Transducer.comp_output,source]
  exact decoded

theorem emitFirstMerge_width {t : Input} {N : ℕ} (p : Program (Fin N))
    (decoded : read (emitFirstMerge.output t).toList = some ⟨N,p⟩) :
    N < (t.length+2)^emitFirstMerge.lengthQuery.outputDegree := by
  have width : N ≤ (emitFirstMerge.output t).length := by
    simpa only [Input.toList,List.length_ofFn] using readWidth_le_length _ p decoded
  exact width.trans_lt (emitFirstMerge.output_length_lt t)

theorem emitFirstMerge_workspace :
    ∃ C, ∀ size, emitFirstMerge.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,emitFirstMerge.workspaceBits_le⟩

end

end DepthReduction.Uniform.NativeSeedFrame
