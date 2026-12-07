module

public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalEmit
public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalChart
public import DepthReduction.Uniform.TerminalMergePrepTelExact
public import DepthReduction.Uniform.TerminalMergePrepGraphState

/-! # Emit teleportation preparation and controlled swaps from zero -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData CircuitCode TerminalInput
  TerminalCompose TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks SerializedCircuitSerial ShorParityEmit TerminalOrigins Paper.Composition Efficient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

@[no_expose] def rawTelSwapSchedule (bound : ℕ) (oldWidth : Query) : Transducer :=
  let swaps := rawPrepSwapSchedule bound oldWidth
  serialGen (prefixCircuitEmitter (rawTelPrepSchedule bound oldWidth) (declaredCircuitWidth swaps)) swaps

/-- The shared chart is the original pair placement both before and after the
catalyst work suffix is allocated. -/
theorem canonicalTelAmbient_swapResources (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    Function.Embedding.inr.trans (Function.Embedding.inl.trans (canonicalTelAmbient s h rows order old inj).toEmbedding) =
      canonicalSwapResources s (Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old inj).toEmbedding) := by
  apply Function.Embedding.ext
  intro r
  change canonicalTelAmbient s h rows order old inj (.inl (.inr r)) = _
  rw [canonicalTelAmbient_old]
  rfl

private theorem telPair_zero (P : PairData) :
    @run P.PWire P.pWireDec P.uTelProg (NativeBank.basis fun _ => false) = catalystZeroPad P.resState := by
  simpa only [cleanInput_catalystZeroPad] using P.uTel_exact

private theorem telSwapPair_zero (P : PairData) :
    @run P.PWire P.pWireDec (P.uTelProg ++ P.uSwProg) (NativeBank.basis fun _ => false) =
      catalystZeroPad (P.onRes P.uSwOp P.resState) := by
  have swExact := P.uSw_exact P.resState
  simp only [cleanInput_catalystZeroPad] at swExact
  rw [run_append,telPair_zero,swExact]

/-- The actual emitted pair preparation from zero agrees with the manuscript
through the end of `U_sw`. Both catalyst and compiler workspace return to zero. -/
theorem rawTelSwapSchedule_exact (bound : ℕ) (oldWidth : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    ∃ (N : ℕ) (P : Program (Fin N)) (fits : CanonicalMergeWidth s ≤ N),
      let rows := factorExpandedBanks h
      let E := canonicalTelAmbient s h rows (factorExpandedBanks_perm h) old oldInj
      let L := writePrefixLayout (CanonicalMergeWidth s) N fits
      let init := NativeBank.basis (fun _ : Res s.chain => false)
      read ((rawTelSwapSchedule bound oldWidth).output t).toList = some ⟨N,P⟩ ∧
      depth P ≤ 39 + catDepth (max bound 5) ∧
      ∀ ψ : Ket s.old.Wire,
        run P (relabel L (cleanInput (relabel E (catalystZeroPad (tensor ψ init))))) =
          relabel L (cleanInput (relabel E (catalystZeroPad
            (tensor ψ (run (ι := Res s.chain) (beforeMergeGraph s.chain) init))))) := by
  classical
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let cap := (graphKeyLimitQuery bound).eval t 0
  let tel := rawTelPrepSchedule bound oldWidth
  let sw := rawPrepSwapSchedule bound oldWidth
  obtain ⟨p,telRead,telDepth,covers,telAction⟩ :=
    rawTelPrepSchedule_read_of_banks bound oldWidth s name inj cuts table hd hro bounded oldExact h symbolic
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let m := CanonicalMergeWidth s
  let E := canonicalTelAmbient s h rows order old oldInj
  let original : Res c ↪ Fin (CanonicalMergeOldWidth s) :=
    Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let place := canonicalSwapResources s original
  let cats := canonicalCatalystNativeProgram bound s h rows order old oldInj cap
  let T := p.map (Layer.rename (telPrefixEmbedding s)) ++ cats
  obtain ⟨N,Q,fits,swRead,swDepth,_,swAction⟩ :=
    rawPrepSwapSchedule_exact bound oldWidth s name inj cuts table hd hro bounded h symbolic oldExact
  let L := writePrefixLayout m N fits
  let head := T.map (Layer.rename (Fin.castLEEmb fits))
  refine ⟨N,head ++ Q,fits,?_,?_,?_⟩
  · have width : (declaredCircuitWidth sw).eval t 0 = N := declaredCircuitWidth_eval sw t Q swRead 0
    exact serialGen_read _ _ t N head Q (prefixCircuitEmitter_read tel _ t T fits telRead width) swRead
  · have hT : depth T = 5 + catDepth (max bound 5) := telDepth
    change (head ++ Q).length ≤ _
    simp only [head,List.length_append,List.length_map]
    change depth T + depth Q ≤ _
    omega
  · intro ψ
    let init := NativeBank.basis (fun _ : Res c => false)
    let before := relabel E (catalystZeroPad (tensor ψ init))
    let afterTel := relabel E (catalystZeroPad (tensor ψ (run (ι := Res c) (mergeTelFamily c) init)))
    let afterSwap := relabel E (catalystZeroPad (tensor ψ (run (ι := Res c) (beforeMergeGraph c) init)))
    let rest := paddedPairFamilyRest c E ψ
    have atPlace : Function.Embedding.inr.trans (Function.Embedding.inl.trans E.toEmbedding) = place :=
      canonicalTelAmbient_swapResources s h rows order old oldInj
    have hTel : run T before = afterTel :=
      canonicalTelPrep_zero_exact s h rows order old oldInj bound cap bounded covers p telAction ψ
    have hHead : run head (relabel L (cleanInput before)) = relabel L (cleanInput afterTel) := by
      rw [show run head (relabel L (cleanInput before)) =
        relabel L (cleanInput (run T before)) from prefixCircuit_logical fits T before,hTel]
    have prepared : afterTel = cleanPairAmps c place (fun J => (pairData c J).resState) rest := by
      have chartExact := paddedPairFamily_cleanPairAmps c E ψ (fun J => (pairData c J).uTelProg)
        (fun J => (pairData c J).resState) (fun J => telPair_zero (pairData c J))
      rw [atPlace] at chartExact
      exact chartExact
    have swapped : afterSwap = cleanPairAmps c place
        (fun J => (pairData c J).onRes (pairData c J).uSwOp ((pairData c J).resState)) rest := by
      have chartExact := paddedPairFamily_cleanPairAmps c E ψ
        (fun J => (pairData c J).uTelProg ++ (pairData c J).uSwProg) _
        (fun J => telSwapPair_zero (pairData c J))
      rw [atPlace] at chartExact
      exact chartExact
    have independent : IndependentOfPairs c place rest := by
      rw [← atPlace]
      exact paddedPairFamilyRest_independent c E ψ
    change run (head ++ Q) (relabel L (cleanInput before)) = relabel L (cleanInput afterSwap)
    rw [run_append,hHead,prepared,swapped]
    exact swAction _ _ independent

theorem rawTelSwapSchedule_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawTelSwapSchedule bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawTelSwapSchedule bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
