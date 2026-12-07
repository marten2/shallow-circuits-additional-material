module

public import DepthReduction.Uniform.TerminalMergePrepWriteAmbientSource
public import DepthReduction.Uniform.TerminalMergePrepWriteCleanSlice
public import DepthReduction.Uniform.TerminalMergePrepWriteManuscriptAction
public import DepthReduction.Uniform.TerminalMergePrepPairChart
public import DepthReduction.Uniform.TerminalMergeNativeBody

/-! # The source-emitted writer realizes the actual last pair preparation -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks TerminalCompose Circuit.TerminalChain TerminalOrdinaryElimination SerializedSeedNames

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

private theorem pairUFMove_comp {X Y : Type} (c : ActiveChain)
    (e : PairWriteResources c ↪ X) (f : X ↪ Y) (x : Y → Bool) :
    pairUFMove c (e.trans f) x ∘ f = pairUFMove c e (x ∘ f) := by
  let g := (globalWriteResource c).trans e
  let u := CoherentWrite.move (CoherentWrite.values (globalWriteRows c)) CoherentWrite.controls (x ∘ f ∘ g)
  funext w
  change glue (g.trans f) u x (f w) = glue g u (x ∘ f) w
  by_cases used : w ∈ Set.range g
  · obtain ⟨j,rfl⟩ := used
    exact (glue_e (g.trans f) u x j).trans (glue_e g u (x ∘ f) j).symm
  · have off : f w ∉ Set.range (g.trans f) := by
      rintro ⟨j,h⟩
      exact used ⟨j,f.injective h⟩
    rw [glue_out _ _ _ _ off,glue_out _ _ _ _ used]
    rfl

/-- On the actual pre-write state, the native writer returns exactly the
pair-prepared input of the merge body. No scratch premise is supplied
by the caller. -/
theorem rawWriteOnAmbient_beforePairs (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (bounded : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (emitted : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let old := fun a : s.chain.Register => name a.val
    have oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    ∃ P : Program (Fin N),
      read ((rawWriteOnAmbient bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name))).toList =
        some ⟨N,P⟩ ∧ depth P ≤ 13 ∧
      ∀ ψ : Ket s.old.Wire,
        run P (relabel (alignedPrepAmbient s h rows order old oldInj) (tensor ψ
          (run (ι := Res s.chain) (beforeMergeWrite s.chain) (NativeBank.basis fun _ => false)))) =
          relabel (selectedExtractionAmbient s h rows order old oldInj) (tensor ψ
            (run (ι := Res s.chain) (pairsProg s.chain) (NativeBank.basis fun _ => false))) := by
  let c := s.chain
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let old := fun a : c.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let e := alignedPrepAmbient s h rows order old oldInj
  let embedFresh := Function.Embedding.inr.trans e.toEmbedding
  let fresh := pairWriteResourcesPlace c (pairPlace c)
  let place := writePairAmbientPlace s h rows order old oldInj
  have placement : fresh.trans embedFresh = place := by ext a; rfl
  let pre := run (ι := Res c) (beforeMergeWrite c) (NativeBank.basis fun _ => false)
  obtain ⟨P,decode,depth,action⟩ :=
    rawWriteOnAmbient_exact bound oldWidth s name inj cuts table hd hro bounded oldExact h emitted
  refine ⟨P,decode,depth,fun ψ => ?_⟩
  have support : ∀ (x : Res c → Bool) J w, x ((pairPlace c) ⟨J,.inr w⟩) = true → pre x = 0 := by
    intro x J w dirty
    exact beforeMergeWrite_support c x (.inr (.inr ⟨J,w⟩)) dirty
  have localChange := manuscriptFamilyUF_action c (pairPlace c) pre support
  have manuscript : run (pairsProg c) (NativeBank.basis fun _ => false) =
      fun x => pre (pairUFMove c fresh x) :=
    (beforeMergeWrite_then_write c).symm.trans localChange
  have clean := beforeMergeWrite_clean_suffix s h rows order old oldInj ψ
  change run P (relabel e (tensor ψ pre)) = _
  rw [action _ clean,← pairPreparation_onSelectedChart s h rows order old oldInj ψ,manuscript]
  funext x
  have left : pairUFMove c place x ∘ e ∘ Sum.inl = x ∘ e ∘ Sum.inl := by
    funext a
    apply glue_out
    rintro ⟨j,eq⟩
    change e (.inr (.inl (globalWriteResource c j))) = e (.inl a) at eq
    cases e.injective eq
  have right : pairUFMove c place x ∘ e ∘ Sum.inr =
      pairUFMove c fresh (x ∘ e ∘ Sum.inr) := by
    rw [← placement]
    exact pairUFMove_comp c fresh embedFresh x
  change ψ (pairUFMove c place x ∘ e ∘ Sum.inl) * pre (pairUFMove c place x ∘ e ∘ Sum.inr) = _
  rw [left,right]
  rfl

/-- Join the raw writer to the native body on the same extracted bank
witness. The input state is immediately after the manuscript graph stage. -/
theorem rawNativeMergeAfterWrite_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    have oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (prepCode : CircuitCode) (writer prep input exit : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let ss := physicalMiddleSteps s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      read ((rawWriteOnAmbient bound oldWidth).output t).toList = some ⟨N,writer⟩ ∧
      depth writer ≤ 13 ∧
      (rawCopyRetireClocks bound oldWidth).output t = Input.ofList (putList (putList putGate) prepCode.clocks) ∧
      (CircuitCode.mk N prepCode.clocks).decode = some prep ∧
      (rawEnterSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode input).clocks) ∧
      (rawPhysicalMiddle bound oldWidth).output t = Input.ofList (terminalChainCode ss).bits ∧
      (terminalChainCode ss).decode = some (terminalChainProgram ss) ∧
      (rawLeaveSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode exit).clocks) ∧
      ∀ ψ : Ket s.old.Wire,
        run (nativeBodyBoundary ss (writer ++ prep ++ input) ++ terminalChainProgram ss ++ nativeBodyBoundary ss exit)
          (relabel (chainLayout ss) (cleanInput (relabel (alignedPrepAmbient s h rows order old oldInj)
            (tensor ψ (run (ι := Res s.chain) (beforeMergeWrite s.chain) (NativeBank.basis fun _ => false)))))) =
        relabel (chainLayout ss) (cleanInput (relabel leave
          (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records))) := by
  obtain ⟨bs,h,code,prep,input,exit,bank,copyBytes,decode,entryBytes,midBytes,midDecode,exitBytes,body⟩ :=
    rawNativeMergeAfterPairs_bank_output bound oldWidth s name inj cuts table hd hro degree oldExact
  obtain ⟨writer,decoded,depth,action⟩ :=
    rawWriteOnAmbient_beforePairs bound oldWidth s name inj cuts table hd hro degree oldExact h bank
  refine ⟨bs,h,code,writer,prep,input,exit,decoded,depth,copyBytes,decode,entryBytes,midBytes,midDecode,
    exitBytes,fun ψ => ?_⟩
  rw [run_append,run_append,nativeBodyBoundary_clean,List.append_assoc,run_append,action ψ]
  have result := body ψ
  rwa [run_append,run_append,nativeBodyBoundary_clean] at result

/-- Starting with the original ordinary encoding, obtain the placed writer
and all native body streams. The initialized boundary is the actual state
before the writer, after the first three manuscript preparation stages. -/
theorem ordinaryNativeMergeAfterWrite_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := Input.ofList (encode p).bits
    let s := ordinaryBodyState p
    let name := ordinaryBodyName p
    let inj := ordinaryBodyName_injective p
    let hd : IsHD s.chain := orderedEliminated_isHD p ordinary
    let hro : NoReadOnly s.chain := orderedEliminated_noReadOnly p
    let old := fun a : s.chain.Register => name a.val
    have oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (prepCode : CircuitCode) (writer prep input exit : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let ss := physicalMiddleSteps s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      read (((rawWriteOnAmbient 4 exteriorOldCount).comp ordinaryBodyOperand).output t).toList = some ⟨N,writer⟩ ∧
      depth writer ≤ 13 ∧
      ((rawCopyRetireClocks 4 exteriorOldCount).comp ordinaryBodyOperand).output t = Input.ofList (putList (putList putGate) prepCode.clocks) ∧
      (CircuitCode.mk N prepCode.clocks).decode = some prep ∧
      ((rawEnterSerializer 4 exteriorOldCount).comp ordinaryBodyOperand).output t = Input.ofList (putList (putList putGate) (encode input).clocks) ∧
      ((rawPhysicalMiddle 4 exteriorOldCount).comp ordinaryBodyOperand).output t = Input.ofList (terminalChainCode ss).bits ∧
      (terminalChainCode ss).decode = some (terminalChainProgram ss) ∧
      ((rawLeaveSerializer 4 exteriorOldCount).comp ordinaryBodyOperand).output t = Input.ofList (putList (putList putGate) (encode exit).clocks) ∧
      ∀ ψ : Ket s.old.Wire,
        run (nativeBodyBoundary ss (writer ++ prep ++ input) ++ terminalChainProgram ss ++ nativeBodyBoundary ss exit)
          (relabel (chainLayout ss) (cleanInput (relabel (alignedPrepAmbient s h rows order old oldInj)
            (tensor ψ (run (ι := Res s.chain) (beforeMergeWrite s.chain) (NativeBank.basis fun _ => false)))))) =
        relabel (chainLayout ss) (cleanInput (relabel leave
          (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records))) := by
  let s := ordinaryBodyState p
  let name := ordinaryBodyName p
  let cuts := emittedEliminatedCuts p
  have source : ordinaryBodyOperand.output (Input.ofList (encode p).bits) =
      mergeTape cuts (encodedBanks s.chain name) :=
    ordinaryEliminatedRaw_output p ordinary
  have width : exteriorOldCount.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire := by
    rw [← source,ordinaryBodyOperand_width p ordinary,show Fintype.card s.spectators.Wire = 0 by
      exact Fintype.card_pempty,Nat.add_zero]
  dsimp only
  simp only [Transducer.comp_output,source]
  exact rawNativeMergeAfterWrite_output 4 exteriorOldCount s name (ordinaryBodyName_injective p) cuts
    (emittedEliminatedCuts_valid p ordinary) (orderedEliminated_isHD p ordinary)
    (orderedEliminated_noReadOnly p) (ordinaryEliminated_degree p ordinary) width

end

end DepthReduction.Uniform.TerminalMergeReceiver
