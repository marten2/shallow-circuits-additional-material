module

public import DepthReduction.Uniform.TerminalMergeExteriorCliffords
public import DepthReduction.Uniform.TerminalMergePaddedLocalOutput
public import DepthReduction.Uniform.TerminalMergePreparationFamily
public import DepthReduction.Uniform.TerminalMergeOverlayControl

/-! # Exact arbitrary-ket semantics of the emitted local exit -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair
  Paper.Composition ExtractionClifford TerminalInput TerminalMergeRecords TerminalMergeSchedule
  TerminalMergeBanks TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] Merge.decRes

local instance (s : RoundState) : DecidableEq (mergeEmitter.fresh s).Wire :=
  (mergeEmitter.fresh s).decidable
local instance (s : RoundState) : DecidableEq (s.old.sum (mergeEmitter.fresh s)).Wire :=
  (s.old.sum (mergeEmitter.fresh s)).decidable

/-- The emitted exit acts on every ket as the selected-receiver gadget
on its extraction chart. This retains the actual receiver choice on
arbitrary inputs. Agreement with the original receiver is a separate
identity on the measured merge input. -/
theorem rawPhysicalExit_encoding (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
        (exit : Program (Fin N)),
      let e := extractionAmbient s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj
      (rawMergedBanks bound).output t =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      (rawPhysicalExteriorCode true bound oldWidth).output t = Input.ofList (encode exit).bits ∧
      CliffordProgram exit ∧
      (∀ row ∈ (encode exit).clocks, ∀ g ∈ row, RuntimeEntryOverlay.Legal g) ∧
      ∀ ψ : Ket (Wl s.chain s.spectators.Wire),
        run exit (relabel e ψ) = relabel e (run (selectedReceiverGadget s h).leave ψ) := by
  intro t old oldInj N
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output bound s.chain name inj cuts table hd hro degree
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let banks := rawExteriorBanks bound
  have bankExact : banks.output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have ret := retiredWidthQuery_eval s.chain name inj cuts table
  have fresh := rawExteriorFreshWidth_eval bound s.chain name inj cuts table hd hro degree h bankExact
  let cut := physicalOutputHadamardCut s h rows order old oldInj
  let pre : Program (Fin N) := sortedBoundary cut ::
    ((List.finRange _).flatMap (exteriorSiteProgram true s h rows old oldInj))
  have outH := outputIntervalRow_output bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
    s name inj cuts table hd hro degree h rows bankExact oldExact fresh ret
  rw [outputIntervalCut_eq s h rows order old oldInj] at outH
  have swaps := exteriorStageSerializer_output true banks oldWidth retiredWidthQuery
    s name inj cuts table hd h rows bankExact oldExact ret
  have preEncode : (encode pre).clocks = sortedBoundaryRow cut ::
      ((List.finRange _).flatMap (exteriorSiteClocks true s h rows old oldInj)) := by
    change (sortedBoundary cut).gates.map GateCode.encode ::
      (((List.finRange _).flatMap (exteriorSiteProgram true s h rows old oldInj)).map
        (fun l => l.gates.map GateCode.encode)) = _
    rw [List.map_flatMap,sortedBoundaryRow_encode]
    congr 1
    exact List.flatMap_congr (fun w _ => exteriorSiteProgram_encode true s h rows old oldInj w)
  have preBytes : (rawPreSerializer bound oldWidth).output t =
      Input.ofList (putList (putList putGate) (encode pre).clocks) := by
    rw [rawPreSerializer,prependExteriorRow_output _ _ _ _ _ outH swaps,preEncode]
  let e := extractionAmbient s h rows order old oldInj
  let es := selectedExtractionAmbient s h rows order old oldInj
  let axes := (List.finRange _).flatMap (extractionSiteAxes s.chain s.spectators.Wire)
  obtain ⟨tail,decoded,action⟩ := selectedExtractionClocks_action s hd h e
  change (CircuitCode.mk N (numberedExtractionClocks es axes)).decode = some tail at decoded
  have enc : numberedExtractionClocks es axes = (encode tail).clocks := by
    have same := decoded
    rw [numberedExtractionClocks_encode] at same
    change (encode ((interactions axes).map (Layer.rename es.toEmbedding))).decode = some tail at same
    rw [decode_encode,Option.some.injEq] at same
    rw [← same]
    exact numberedExtractionClocks_encode _ _
  have tailBytes := rawSelectedExtractionClockList_output bound banks oldWidth retiredWidthQuery
    s name inj cuts table hd hro degree h rows order bankExact oldExact ret
  change _ = Input.ofList (putList (putList putGate) (numberedExtractionClocks es axes)) at tailBytes
  rw [enc] at tailBytes
  let exit := pre ++ tail
  have exitBytes : (rawLeaveSerializer bound oldWidth).output t =
      Input.ofList (putList (putList putGate) (encode exit).clocks) := by
    rw [rawLeaveSerializer,countedClockAppend_output _ _ _ _ _ preBytes tailBytes]
    change Input.ofList (putList (putList putGate) ((encode pre).clocks ++ (encode tail).clocks)) =
      Input.ofList (putList (putList putGate) ((pre++tail).map (fun l => l.gates.map GateCode.encode)))
    rw [List.map_append]
    rfl
  have width : (Query.addLengths oldWidth (rawExteriorFreshWidth bound)).eval t 0 = N := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [oldExact,fresh]
  obtain ⟨_,_,input,_,_,entryBytes,_,_,_⟩ :=
    rawPhysicalExterior_output bound oldWidth s name inj cuts table hd hro degree oldExact
  have alphabet := (emittedMergeExterior_cliffords bound oldWidth s name inj cuts table hd hro degree oldExact
    input exit entryBytes exitBytes).2.1
  have codes : ∀ row ∈ (encode exit).clocks, ∀ g ∈ row, RuntimeEntryOverlay.Legal g := by
    have concat : (encode exit).clocks = (encode pre).clocks ++ (encode tail).clocks := by
      simp only [exit, encode, List.map_append]
      rfl
    rw [concat,preEncode,← enc]
    intro row mem g used
    rcases List.mem_append.mp mem with left | right
    · rcases List.mem_cons.mp left with rfl | swaps
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp used
        exact Or.inl ⟨q.val,rfl⟩
      · obtain ⟨site,_,here⟩ := List.mem_flatMap.mp swaps
        let J := (finProdFinEquiv.symm site).1
        let a := (activeDepthLayout s.chain).symm (finProdFinEquiv.symm site).2
        let pick := outAt s.chain J a
        change row ∈ pick.elim [] (exteriorSwapSiteClocks s h rows old oldInj J) at here
        cases hp : pick with
        | none => simp [hp] at here
        | some a =>
          rw [hp, Option.elim_some] at here
          simp only [exteriorSwapSiteClocks,List.mem_cons,List.mem_nil_iff,or_false] at here
          rcases here with rfl | rfl | rfl <;>
            (obtain rfl := List.mem_singleton.mp used; exact Or.inr ⟨_,_,rfl⟩)
    · obtain ⟨axis,_,here⟩ := List.mem_flatMap.mp right
      cases hb : axis.x
      · simp [extractionAxisClocks,hb] at here
        rcases here with rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp used
        · exact Or.inl ⟨_,rfl⟩
        · exact Or.inr ⟨_,_,rfl⟩
        · exact Or.inl ⟨_,rfl⟩
      · simp [extractionAxisClocks,hb] at here
        rw [here] at used
        obtain rfl := List.mem_singleton.mp used
        exact Or.inr ⟨_,_,rfl⟩
  refine ⟨bs,h,exit,symbolic,?_,alphabet,codes,fun ψ => ?_⟩
  · rw [rawPhysicalExteriorCode,Transducer.append_output,unaryStream_output,width,ite_eq_left rfl,exitBytes,
      Input.append_ofList]
    rfl
  · change run (pre++tail) (relabel e ψ) = relabel e (run (selectedReceiverGadget s h).leave ψ)
    rw [run_append,exteriorPreOnExtractionChart_action s hd h rows order old oldInj ψ,action]
    apply congrArg (relabel e)
    rw [← run_append]
    rfl

theorem rawPhysicalExit_allKets (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
        (exit : Program (Fin N)),
      let e := extractionAmbient s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj
      (rawMergedBanks bound).output t =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      read ((rawPhysicalExteriorCode true bound oldWidth).output t).toList = some ⟨N,exit⟩ ∧
      CliffordProgram exit ∧
      ∀ ψ : Ket (Wl s.chain s.spectators.Wire),
        run exit (relabel e ψ) = relabel e (run (selectedReceiverGadget s h).leave ψ) := by
  intro t old oldInj N
  obtain ⟨bs,h,exit,symbolic,bytes,clifford,_,act⟩ :=
    rawPhysicalExit_encoding bound oldWidth s name inj cuts table hd hro degree oldExact
  refine ⟨bs,h,exit,symbolic,?_,clifford,act⟩
  rw [bytes, Input.toList_ofList, read_encode_bits]

/-- The local exit chosen at runtime is emitted from the ordinary
serialized source and decoded on the round's exact selected chart. -/
theorem ordinaryPaddedLocalExit_stream (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ i : Fin (j+1),
        let a := ordinaryPreparationSet p ord (j+1) i
        let s := a.state
        let old := fun w : s.chain.Register => a.name w.val
        let oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
        let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
        let emitter := rawPhysicalExteriorCode true 12 exteriorOldCount
        ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
            (bytes : List Bool) (exit : Program (Fin N)),
          let e := extractionAmbient s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj
          (rawMergedBanks 12).output a.tape =
            nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
          MergeViewDriver.Padded.Writes (paddedLocalOutputTick emitter C E j root i)
            (some (MergeViewDriver.Padded.initial (compilerGraphTarget j))) bytes ∧
          read bytes = some ⟨N,exit⟩ ∧ CliffordProgram exit ∧
          ∀ ψ : Ket (Wl s.chain s.spectators.Wire),
            run exit (relabel e ψ) = relabel e (run (selectedReceiverGadget s h).leave ψ) := by
  obtain ⟨C,E,stream⟩ := ordinaryPaddedLocalOutput_stream K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j i a s old oldInj N emitter
  have tape : operandTapeAt root i.val = a.tape := ordinaryCompactRoundEmitter_output p ord i.val
  obtain ⟨bs,h,exit,symbolic,decoded,alphabet,action⟩ :=
    rawPhysicalExit_allKets 12 exteriorOldCount s a.name a.injectiveName a.cuts a.cutTable
      a.hadamard a.noReadOnly a.degree a.widthExact
  have emitted := stream p ord shallow i emitter
  rw [tape] at emitted
  exact ⟨bs,h,_,exit,symbolic,emitted,decoded,alphabet,action⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
