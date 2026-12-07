module

public import DepthReduction.Uniform.TerminalCubicSwapEmitter
public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalLinks
public import DepthReduction.Uniform.TerminalMergePrepSwapLinkClocks
public import DepthReduction.Uniform.TerminalMergeCatalystProgram

/-! # Emit the complete inner controlled swap on the catalyst layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalCompose TerminalOrigins TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks Efficient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Inject original resources into the canonical catalyst prefix. New
catalyst work occupies the suffix and is left idle by these swaps. -/
def canonicalSwapResources (s : RoundState)
    (old : Res s.chain ↪ Fin (CanonicalMergeOldWidth s)) : Res s.chain ↪ Fin (CanonicalMergeWidth s) :=
  old.trans (logicalEmbedding _ _)

@[no_expose] def rawInnerSwapNative (bound : ℕ) (oldWidth : Query) : Transducer :=
  cubicSwapSandwich (rawInnerSwapWriteBankEmitter bound oldWidth) (rawCatalystSwapLinkClocks true bound oldWidth)
    (rawCanonicalCatalystWidth bound (oldWidth.addLengths (rawExteriorFreshWidth bound)))

theorem manuscriptInnerSwapBank_cubic (c : ActiveChain) (term : List (Res c))
    (present : term ∈ manuscriptInnerSwapBank c) : term.length = 3 := by
  obtain ⟨J,_,row⟩ := List.mem_flatMap.mp present
  obtain ⟨d,_,inRow⟩ := List.mem_flatMap.mp row
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp inRow
  rfl

/-- Numeric prefix lift of a physical link row is the same row at the
lifted resource placement. -/
theorem physicalCatalystSwapLinks_rename {c : ActiveChain} {m n : ℕ} (e : Res c ↪ Fin m)
    (f : Fin m ↪ Fin n) (old : c.Register → ℕ) (inj : Function.Injective old)
    (bound cap : ℕ) (inner : Bool) :
    (physicalCatalystSwapLinks e old inj bound cap inner).rename f =
      physicalCatalystSwapLinks (e.trans f) old inj bound cap inner := by
  apply layer_eq_of_gates
  simp only [physicalCatalystSwapLinks,Layer.rename,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p _
  rfl

/-- The raw input emits all fifteen or fewer clocks, clean appended
scratch, and the exact parity-controlled inner swap on every prefix ket. -/
theorem rawInnerSwapNative_exact (bound : ℕ) (oldWidth : Query) (s : RoundState)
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
    let e := (globalSwapResource s.chain true).trans (canonicalSwapResources s original)
    ∃ (p : Poly (Fin (CanonicalMergeWidth s)))
      (P : Program (Fin (CanonicalMergeWidth s+(bankSlots p).length))),
      (rawInnerSwapNative bound oldWidth).output t = Input.ofList (encode P).bits ∧
      read ((rawInnerSwapNative bound oldWidth).output t).toList =
        some ⟨CanonicalMergeWidth s+(bankSlots p).length,P⟩ ∧ depth P ≤ 15 ∧
      (bankSlots p).length = 3*(manuscriptInnerSwapBank s.chain).length ∧
      CanonicalMergeWidth s+(bankSlots p).length < (t.length+2)^(rawInnerSwapNative bound oldWidth).lengthQuery.outputDegree ∧
      ∀ ψ : Ket (Fin (CanonicalMergeWidth s)),
        run P (relabel (bankLayout p) (cleanInput ψ)) =
          relabel (bankLayout p) (cleanInput (fun x =>
            ψ (glue e (ControlledSwap.moved (globalSwapControls s.chain true) (x ∘ e)) x))) := by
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
  let oldLink := physicalCatalystSwapLinks original old oldInj bound cap true
  let link := physicalCatalystSwapLinks place old oldInj bound cap true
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
  obtain ⟨cubic,perm,rawBytes⟩ := rawInnerSwapWriteBankEmitter_output bound oldWidth
    s name inj cuts table hd hro bounded h symbolic oldExact
  let p := Manuscript.rename place cubic
  have cubicLength (term : List (Fin (CanonicalMergeWidth s))) (present : term ∈ p) : term.length = 3 := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp present
    rw [List.length_map]
    exact manuscriptInnerSwapBank_cubic c q (perm.mem_iff.mp hq)
  have bankBytes : (rawInnerSwapWriteBankEmitter bound oldWidth).output t =
      Input.ofList (putBank (p.map (List.map Fin.val))) := by
    have bytes : (rawInnerSwapWriteBankEmitter bound oldWidth).output t =
        Input.ofList (putBank (cubic.map (List.map (Fin.val ∘ original)))) := rawBytes
    rw [bytes]
    congr 2
    change List.map (List.map (Fin.val ∘ original)) cubic =
      List.map (List.map Fin.val) (List.map (List.map place) cubic)
    rw [List.map_map]
    exact List.map_congr_left (fun q _ => by
      rw [Function.comp_apply,List.map_map]
      rfl)
  have sourceLink := (rawCatalystSwapLinkClocks_output true bound oldWidth s name inj cuts table hd hro
    bounded h symbolic oldExact).1
  have linkBytes : (rawCatalystSwapLinkClocks true bound oldWidth).output t =
      Input.ofList (putList (putList putGate) [link.gates.map GateCode.encode]) := by
    have same := encode_clock_prefix lift (fun _ => rfl) [oldLink]
    change (encode [oldLink.rename lift]).clocks = (encode [oldLink]).clocks at same
    have move : oldLink.rename lift = link := physicalCatalystSwapLinks_rename original lift old oldInj bound cap true
    rw [move] at same
    change (rawCatalystSwapLinkClocks true bound oldWidth).output t =
      Input.ofList (putList (putList putGate) (encode [link]).clocks)
    rw [same]
    exact sourceLink
  let e := (globalSwapResource c true).trans place
  let P := cubicSwapProgram p link
  have programBytes : (rawInnerSwapNative bound oldWidth).output t = Input.ofList (encode P).bits :=
    cubicSwapSandwich_output _ _ _ t p link logicalExact cubicLength bankBytes linkBytes
  refine ⟨p,P,programBytes,?_,cubicSwapProgram_depth p link cubicLength,?_,?_,?_⟩
  · rw [programBytes,Input.toList_ofList,read_encode_bits]
  · rw [prepWriteBankSlots_length p cubicLength,show p.length = cubic.length from length_rename _ _,perm.length_eq]
  · have size := (rawInnerSwapNative bound oldWidth).output_length_lt t
    rw [programBytes] at size
    have widthBound : CanonicalMergeWidth s+(bankSlots p).length ≤ (Input.ofList (encode P).bits).length := by
      change _ ≤ (putNat (CanonicalMergeWidth s+(bankSlots p).length) ++ _).length
      simp [putNat]
    exact widthBound.trans_lt size
  · intro ψ
    have polynomial : p.Perm (Manuscript.rename e (CoherentWrite.polynomial
        (ControlledSwap.rows (globalSwapControls c true)) CoherentWrite.controls)) := by
      have typed := (perm.trans (manuscriptInnerSwapBank_perm_global c)).map (List.map place)
      change (cubic.map (List.map place)).Perm _ at typed
      apply typed.trans
      apply List.Perm.of_eq
      simp only [Manuscript.rename,List.map_map]
      exact List.map_congr_left (fun q _ => by
        rw [Function.comp_apply,List.map_map]
        rfl)
    have linkAction (φ : Ket (Fin (CanonicalMergeWidth s))) :
        run [link] φ = run (placeProg e [ControlledSwap.links]) φ := by
      exact physicalCatalystSwapLinks_global_action place old oldInj bound cap bounded true
        (fun a => graphKeyLimitQuery_covers bound c name cuts hd hro bounded 0 (catalystSiteEdge a)) φ
    exact cubicSwapProgram_action p link (globalSwapControls c true) e polynomial linkAction cubicLength ψ

theorem rawInnerSwapNative_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawInnerSwapNative bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawInnerSwapNative bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
