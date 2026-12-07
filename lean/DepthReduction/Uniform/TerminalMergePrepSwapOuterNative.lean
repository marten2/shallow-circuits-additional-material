module

public import DepthReduction.Uniform.TerminalMergePrepSwapInnerNative
public import DepthReduction.Uniform.TerminalMergePrepSwapOuterWriteBank

/-! # Emit the complete outer controlled swap on the catalyst layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalCompose TerminalOrigins TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks Efficient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

@[no_expose] def rawOuterSwapNative (bound : ℕ) (oldWidth : Query) : Transducer :=
  cubicSwapSandwich (rawOuterSwapWriteBankEmitter bound oldWidth) (rawCatalystSwapLinkClocks false bound oldWidth)
    (rawCanonicalCatalystWidth bound (oldWidth.addLengths (rawExteriorFreshWidth bound)))

theorem manuscriptOuterSwapBank_cubic (c : ActiveChain) (term : List (Res c))
    (present : term ∈ manuscriptOuterSwapBank c) : term.length = 3 := by
  obtain ⟨J,_,row⟩ := List.mem_flatMap.mp present
  obtain ⟨d,_,inRow⟩ := List.mem_flatMap.mp row
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp inRow
  rfl

theorem manuscriptOuterSwapBank_perm_global (c : ActiveChain) :
    (manuscriptOuterSwapBank c).Perm
      (rename (globalSwapResource c false)
        (CoherentWrite.polynomial (ControlledSwap.rows (globalSwapControls c false)) CoherentWrite.controls)) := by
  have same : manuscriptOuterSwapBank c = manuscriptSwapPhaseBank c false := by
    unfold manuscriptOuterSwapBank manuscriptSwapPhaseBank
    apply List.flatMap_congr
    intro J _
    have controls : (CoherentWrite.controls (B := localSwapPair c false J)) =
        (Finset.univ : Finset (pairData c J).OuterPair).toList := by
      apply congrArg Finset.toList
      ext d
      simp [CoherentWrite.controls]
    rw [controls]
    apply List.flatMap_congr
    intro d _
    rcases d with ⟨m,S,u⟩ | ⟨m,S,u⟩ <;> rfl
  rw [same]
  exact manuscriptSwapPhaseBank_perm_global c false

/-- The raw input emits all fifteen or fewer clocks, clean appended
scratch, and the exact parity-controlled outer swap on every prefix ket. -/
theorem rawOuterSwapNative_exact (bound : ℕ) (oldWidth : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let old := fun x : s.chain.Register => name x.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    let original : Res s.chain ↪ Fin (CanonicalMergeOldWidth s) :=
      Function.Embedding.inr.trans (alignedPrepAmbient s h rows (factorExpandedBanks_perm h) old oldInj).toEmbedding
    let e := (globalSwapResource s.chain false).trans (canonicalSwapResources s original)
    ∃ (p : Poly (Fin (CanonicalMergeWidth s)))
      (P : Program (Fin (CanonicalMergeWidth s+(bankSlots p).length))),
      (rawOuterSwapNative bound oldWidth).output t = Input.ofList (encode P).bits ∧
      read ((rawOuterSwapNative bound oldWidth).output t).toList =
        some ⟨CanonicalMergeWidth s+(bankSlots p).length,P⟩ ∧ depth P ≤ 15 ∧
      (bankSlots p).length = 3*(manuscriptOuterSwapBank s.chain).length ∧
      CanonicalMergeWidth s+(bankSlots p).length < (t.length+2)^(rawOuterSwapNative bound oldWidth).lengthQuery.outputDegree ∧
      ∀ ψ : Ket (Fin (CanonicalMergeWidth s)),
        run P (relabel (bankLayout p) (cleanInput ψ)) =
          relabel (bankLayout p) (cleanInput (fun x =>
            ψ (glue e (ControlledSwap.moved (globalSwapControls s.chain false) (x ∘ e)) x))) := by
  classical
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let rows := factorExpandedBanks h
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let original : Res c ↪ Fin (CanonicalMergeOldWidth s) :=
    Function.Embedding.inr.trans (alignedPrepAmbient s h rows (factorExpandedBanks_perm h) old oldInj).toEmbedding
  let lift := logicalEmbedding (CanonicalMergeOldWidth s)
    (catalystTotalWidth c canonicalSeedWidth + catalystTotalWidth c canonicalWorkWidth)
  let place := canonicalSwapResources s original
  let cap := (graphKeyLimitQuery bound).eval t 0
  let oldLink := physicalCatalystSwapLinks original old oldInj bound cap false
  let link := physicalCatalystSwapLinks place old oldInj bound cap false
  let ambient := oldWidth.addLengths (rawExteriorFreshWidth bound)
  let logical := rawCanonicalCatalystWidth bound ambient
  have bankExact : (rawExteriorBanks bound).output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have ambientExact : ambient.eval t 0 = CanonicalMergeOldWidth s := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [oldExact,rawExteriorFreshWidth_eval bound c name inj cuts table hd hro bounded h bankExact]
  have logicalExact := rawCanonicalCatalystWidth_eval bound ambient s name inj cuts table hd hro bounded ambientExact
  obtain ⟨cubic,perm,rawBytes⟩ := rawOuterSwapWriteBankEmitter_output bound oldWidth
    s name inj cuts table hd hro bounded h symbolic oldExact
  let p := Manuscript.rename place cubic
  have cubicLength (term : List (Fin (CanonicalMergeWidth s))) (present : term ∈ p) : term.length = 3 := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp present
    rw [List.length_map]
    exact manuscriptOuterSwapBank_cubic c q (perm.mem_iff.mp hq)
  have bankBytes : (rawOuterSwapWriteBankEmitter bound oldWidth).output t =
      Input.ofList (putBank (p.map (List.map Fin.val))) := by
    have bytes : (rawOuterSwapWriteBankEmitter bound oldWidth).output t =
        Input.ofList (putBank (cubic.map (List.map (Fin.val ∘ original)))) := rawBytes
    rw [bytes]
    congr 2
    change List.map (List.map (Fin.val ∘ original)) cubic =
      List.map (List.map Fin.val) (List.map (List.map place) cubic)
    rw [List.map_map]
    exact List.map_congr_left (fun q _ => by
      rw [Function.comp_apply,List.map_map]
      rfl)
  have sourceLink := (rawCatalystSwapLinkClocks_output false bound oldWidth s name inj cuts table hd hro
    bounded h symbolic oldExact).1
  have linkBytes : (rawCatalystSwapLinkClocks false bound oldWidth).output t =
      Input.ofList (putList (putList putGate) [link.gates.map GateCode.encode]) := by
    have same := encode_clock_prefix lift (fun _ => rfl) [oldLink]
    change (encode [oldLink.rename lift]).clocks = (encode [oldLink]).clocks at same
    have move : oldLink.rename lift = link := physicalCatalystSwapLinks_rename original lift old oldInj bound cap false
    rw [move] at same
    change (rawCatalystSwapLinkClocks false bound oldWidth).output t =
      Input.ofList (putList (putList putGate) (encode [link]).clocks)
    rw [same]
    exact sourceLink
  let e := (globalSwapResource c false).trans place
  let P := cubicSwapProgram p link
  have programBytes : (rawOuterSwapNative bound oldWidth).output t = Input.ofList (encode P).bits :=
    cubicSwapSandwich_output _ _ _ t p link logicalExact cubicLength bankBytes linkBytes
  refine ⟨p,P,programBytes,?_,cubicSwapProgram_depth p link cubicLength,?_,?_,?_⟩
  · rw [programBytes,Input.toList_ofList,read_encode_bits]
  · rw [prepWriteBankSlots_length p cubicLength,show p.length = cubic.length from length_rename _ _,perm.length_eq]
  · have size := (rawOuterSwapNative bound oldWidth).output_length_lt t
    rw [programBytes] at size
    have widthBound : CanonicalMergeWidth s+(bankSlots p).length ≤ (Input.ofList (encode P).bits).length := by
      change _ ≤ (putNat (CanonicalMergeWidth s+(bankSlots p).length) ++ _).length
      simp [putNat]
    exact widthBound.trans_lt size
  · intro ψ
    have polynomial : p.Perm (Manuscript.rename e (CoherentWrite.polynomial
        (ControlledSwap.rows (globalSwapControls c false)) CoherentWrite.controls)) := by
      have typed := (perm.trans (manuscriptOuterSwapBank_perm_global c)).map (List.map place)
      change (cubic.map (List.map place)).Perm _ at typed
      apply typed.trans
      apply List.Perm.of_eq
      simp only [Manuscript.rename,List.map_map]
      exact List.map_congr_left (fun q _ => by
        rw [Function.comp_apply,List.map_map]
        rfl)
    have linkAction (φ : Ket (Fin (CanonicalMergeWidth s))) :
        run [link] φ = run (placeProg e [ControlledSwap.links]) φ := by
      exact physicalCatalystSwapLinks_global_action place old oldInj bound cap bounded false
        (fun a => graphKeyLimitQuery_covers bound c name cuts hd hro bounded 0 (catalystSiteEdge a)) φ
    exact cubicSwapProgram_action p link (globalSwapControls c false) e polynomial linkAction cubicLength ψ

theorem rawOuterSwapNative_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawOuterSwapNative bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawOuterSwapNative bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
