module

public import DepthReduction.Uniform.TerminalMergeChildRecordsJoin
public import DepthReduction.Uniform.TerminalMergeSuccessorChildFrame
public import DepthReduction.Uniform.TerminalMergeTranscriptPack

/-! # Exact physical recursion for a fixed number of merge rounds

The evaluator uses the concrete compact successor transducer at every
round. Its code and workspace coefficient can depend on the round count.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks
  TerminalOrdinaryElimination TerminalRetainedChain TerminalCompose TerminalMergeChildElimination
  SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Only serializer code is composed recursively. No child circuit
description is read from the initial operand. -/
@[no_expose] def rawFixedMergeCompiler : ℕ → Transducer
  | 0 => rawNativeTerminal exteriorOldCount
  | j+1 => rawMergeWithPlacedChild 12 exteriorOldCount
    (rawFramedSuccessorChild 12 exteriorOldCount (rawFixedMergeCompiler j))

theorem rawFixedMergeCompiler_zero :
    rawFixedMergeCompiler 0 = rawNativeTerminal exteriorOldCount := by
  rw [rawFixedMergeCompiler]

theorem rawFixedMergeCompiler_succ (j : ℕ) :
    rawFixedMergeCompiler (j+1) = rawMergeWithPlacedChild 12 exteriorOldCount
      (rawFramedSuccessorChild 12 exteriorOldCount (rawFixedMergeCompiler j)) := by
  rw [rawFixedMergeCompiler]

/-- The active register is a canonical prefix. The remaining initialized
suffix has a fixed output ket independent of all logical amplitudes. -/
def ActiveCompileAction (m : Transducer) (t : Input) (c : ActiveChain) : Prop :=
  let n := (activeNames c).length
  ∃ (r : ℕ) (p : Program (Fin (n+r))) (η : Ket (Fin r)),
    read (m.output t).toList = some ⟨n+r,p⟩ ∧
    ∀ ψ : Ket c.Register,
      run p (withTranscript (relabel (activeDepthLayout c) ψ) (NativeBank.basis fun _ => false)) =
        withTranscript (relabel (activeDepthLayout c) (execute c.steps ψ)) η

theorem rawNativeTerminal_active (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (hd : IsHD c) (bounded : c.Bounded) :
    ActiveCompileAction (rawNativeTerminal exteriorOldCount)
      (mergeTape (encodedCuts c name) (encodedBanks c name)) c := by
  let input := mergeTape (encodedCuts c name) (encodedBanks c name)
  let m := (activeNames c).length
  let v : Register := ⟨PEmpty,inferInstance,inferInstance⟩
  let a : RoundState := ⟨c,v⟩
  let num : v.Wire ≃ Fin (Fintype.card v.Wire) := Fintype.equivFin _
  let e := retainedLayout c v num
  let ss := orderedRetainedSteps c v num
  let d := privateWidth ss
  let P := terminalChainProgram ss
  have width : exteriorOldCount.eval input 0 = (activeNames a.chain).length+Fintype.card a.spectators.Wire := by
    change exteriorOldCount.eval input 0 = m + 0
    rw [Nat.add_zero]
    exact exteriorOldCount_eval c name inj _
  obtain ⟨decoded,_,act⟩ := rawNativeTerminal_read exteriorOldCount a name inj hd bounded width
  refine ⟨d,P,NativeBank.basis fun _ => false,decoded,?_⟩
  intro ψ
  let lifted (φ : Ket c.Register) : Ket a.old.Wire := fun x => φ (x ∘ Sum.inl)
  have shape (φ : Ket c.Register) : relabel e (lifted φ) = relabel (activeDepthLayout c) φ := by
    funext x
    change φ ((x ∘ e) ∘ Sum.inl) = φ (x ∘ activeDepthLayout c)
    rfl
  have noSpectators : execute a.steps (lifted ψ) = lifted (execute c.steps ψ) := by
    funext x
    let xL := x ∘ Sum.inl
    let z : v.Wire → Bool := fun u => nomatch u
    have split : Sum.elim xL z = x := by
      funext q
      cases q with
      | inl v => rfl
      | inr v => exact nomatch v
    have eq := congrFun (retained_slices v c.steps (lifted ψ) z) xL
    rw [split] at eq
    change execute a.steps (lifted ψ) x = _ at eq
    have clear : (fun y => lifted ψ (Sum.elim y z)) = ψ := by funext y; rfl
    rw [clear] at eq
    exact eq
  have h := act (lifted ψ)
  change run P (cleanPrefix (Nat.le_add_right m d) (relabel e (lifted ψ))) =
    cleanPrefix (Nat.le_add_right m d) (relabel e (execute a.steps (lifted ψ))) at h
  rw [shape,noSpectators,shape] at h
  rw [withTranscript_zero,withTranscript_zero]
  exact h

private theorem cleanPrefix_same {n : ℕ} (ψ : Ket (Fin n)) :
    cleanPrefix (le_refl n) ψ = ψ := by
  funext x
  have empty (q : Fin (n-n)) : False := by
    have hq := q.isLt
    omega
  have clear (q : Fin (n-n)) : (x ∘ writePrefixLayout n n (le_refl n)) (.inr q) = false :=
    (empty q).elim
  simp only [cleanPrefix,relabel,Circuit.cleanInput,clear]
  rw [ite_eq_left (fun _ => trivial)]
  rfl

/-- Compose the actual recursive child into this parent's extraction
chart. The result retains the local and child records as independent
factors of the original logical ket. -/
theorem rawFixedMergeCompiler_exact (j : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c 12)
    (terminal : pairCount^[j] c.banks.length ≤ 4)
    (canonical : j = 0 → cuts = encodedCuts c name) :
    ActiveCompileAction (rawFixedMergeCompiler j) (mergeTape cuts (encodedBanks c name)) c := by
  induction j generalizing c cuts with
  | zero =>
    have eq := canonical rfl
    subst cuts
    exact rawNativeTerminal_active c name inj hd ⟨terminal,degree⟩
  | succ j ih =>
    let s : RoundState := ⟨c,⟨PEmpty,inferInstance,inferInstance⟩⟩
    let child := rawFixedMergeCompiler j
    let middle := rawFramedSuccessorChild 12 exteriorOldCount child
    let t := mergeTape cuts (encodedBanks c name)
    have width : exteriorOldCount.eval t 0 = (activeNames c).length + Fintype.card s.spectators.Wire := by
      rw [exteriorOldCount_eval c name inj cuts,show Fintype.card s.spectators.Wire = 0 from Fintype.card_pempty,
        Nat.add_zero]
    have assembled := rawMergeWithPlacedChildRecords_read 12 exteriorOldCount middle s name
      inj cuts table hd hro degree width (by
        dsimp only
        intro bs h symbolic
        let childChain := Elim.elimChain (factorChildChain (factorExpandedBanks h))
        let childRawName := eliminatedName (c := factorChildChain (factorExpandedBanks h))
          (factorPositionCode (fun a : c.Register => name a.val))
        let childName := compactMergeName childChain childRawName
        obtain ⟨output,childTable,childHD,childRO,childDegree,childInj,_⟩ :=
          rawCompactMergeSuccessor_output 12 s name inj cuts h symbolic
        have childEnd : pairCount^[j] childChain.banks.length ≤ 4 := by
          change pairCount^[j] (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4
          rw [(rawSuccessor_counts h).2.2,← Function.iterate_succ_apply]
          exact terminal
        obtain ⟨r,p,records,readP,action⟩ :=
          ih childChain childName childInj (encodedCuts childChain childName) childTable childHD childRO
            (fun a ha u hu => (childDegree a ha u hu).trans (by decide)) childEnd (fun _ => rfl)
        have readP' : read ((successorChildSource 12 child).output t).toList = some ⟨_,p⟩ := by
          rw [successorChildSource_output,show (rawCompactMergeSuccessor 12).output t = _ from output]
          exact readP
        obtain ⟨fit,P,readP,_,actionP⟩ :=
          rawFramedSuccessorChild_exact 12 exteriorOldCount child s name inj cuts table hd hro degree h symbolic
            width (d := 0) p readP' records (by simpa only [Nat.add_zero,cleanPrefix_same] using action)
        exact ⟨_,r,fit,P,records,readP,actionP⟩)
    obtain ⟨bs,h,N,r,T,fit,wide,p,records,_,decoded,action⟩ := assembled
    exact packEmptySpectatorMergeRecords c name inj hd hro h p records _ decoded fit wide action

/-- At positive fixed round counts, ordinary encoded gates supply every
record and cut of the compiler from the initial relay operand onward. -/
@[no_expose] def ordinaryFixedMergeCompiler (j : ℕ) : Transducer :=
  (rawFixedMergeCompiler j).comp ordinaryBodyOperand

theorem ordinaryFixedMergeCompiler_output (j : ℕ) (t : Input) :
    (ordinaryFixedMergeCompiler j).output t = (rawFixedMergeCompiler j).output (ordinaryBodyOperand.output t) :=
  Transducer.comp_output _ _ _

theorem ordinaryFixedMergeCompiler_exact {n : ℕ} (p : Program (Fin n)) (j : ℕ)
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (positive : 0 < j) (terminal : pairCount^[j] (ordinaryBodyState p).chain.banks.length ≤ 4) :
    ActiveCompileAction (ordinaryFixedMergeCompiler j) (Input.ofList (encode p).bits) (ordinaryBodyState p).chain := by
  let c := (ordinaryBodyState p).chain
  have act := rawFixedMergeCompiler_exact j c (ordinaryBodyName p) (ordinaryBodyName_injective p)
    (emittedEliminatedCuts p) (emittedEliminatedCuts_valid p ord) (orderedEliminated_isHD p ord)
    (orderedEliminated_noReadOnly p)
    (fun a ha u hu => (ordinaryEliminated_degree p ord a ha u hu).trans (by decide)) terminal
    (fun z => (Nat.ne_of_gt positive z).elim)
  unfold ActiveCompileAction
  simp only [ordinaryFixedMergeCompiler,Transducer.comp_output,ordinaryBodyOperand,ordinaryEliminatedRaw_output p ord]
  exact act

theorem ordinaryFixedMergeCompiler_workspace (j : ℕ) :
    ∃ C, ∀ n, (ordinaryFixedMergeCompiler j).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(ordinaryFixedMergeCompiler j).workspaceBits_le⟩

theorem rawFixedMergeCompiler_workspace (j : ℕ) :
    ∃ C, ∀ n, (rawFixedMergeCompiler j).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawFixedMergeCompiler j).workspaceBits_le⟩

/-- The arithmetic cutoff supplies the actual terminal premise.
An already-terminal raw ordinary operand takes one pass so that its
emitted cut row order need not be canonicalized at the root. -/
theorem ordinaryFixedMergeCompiler_cutoff {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let j := max 1 (passes (ordinaryBodyState p).chain.banks.length)
    ActiveCompileAction (ordinaryFixedMergeCompiler j) (Input.ofList (encode p).bits) (ordinaryBodyState p).chain := by
  let m := (ordinaryBodyState p).chain.banks.length
  have terminal := final_banks m
  apply ordinaryFixedMergeCompiler_exact p _ ord (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  by_cases zero : passes m = 0
  · rw [zero,Function.iterate_zero_apply] at terminal
    change pairCount^[max 1 (passes m)] m ≤ 4
    rw [zero,max_eq_left (by decide : 0 ≤ 1),Function.iterate_one]
    unfold pairCount
    omega
  · change pairCount^[max 1 (passes m)] m ≤ 4
    rw [max_eq_right (by omega : 1 ≤ passes m)]
    exact terminal

/-- The unary header of the decoded fixed-round circuit bounds its
physical width polynomially in the ordinary raw input length. -/
theorem ordinaryFixedMergeCompiler_width (j : ℕ) {t : Input} {N : ℕ} (p : Program (Fin N))
    (decoded : read ((ordinaryFixedMergeCompiler j).output t).toList = some ⟨N,p⟩) :
    N < (t.length+2)^(ordinaryFixedMergeCompiler j).lengthQuery.outputDegree := by
  have width : N ≤ ((ordinaryFixedMergeCompiler j).output t).length := by
    simpa only [Input.toList,List.length_ofFn] using readWidth_le_length _ p decoded
  exact width.trans_lt ((ordinaryFixedMergeCompiler j).output_length_lt t)

/-- The nonterminal parent charges only its local exterior width and
its source-derived merge/child elimination frame. The actual child's
additional wires remain a suffix of the combined layout. -/
def fixedMergeWidthBudget : ℕ → Input → ℕ
  | 0, t => (declaredCircuitWidth (rawNativeTerminal exteriorOldCount)).eval t 0
  | j+1, t =>
    (declaredCircuitWidth (rawNativeMergePrefix 12 exteriorOldCount)).eval t 0 +
      (successorFramedWidth 12 exteriorOldCount).eval t 0 +
      fixedMergeWidthBudget j ((rawCompactMergeSuccessor 12).output t)

/-- The width of the actual recursive physical circuit is bounded by the
sum of the local charges on the concrete compact operand stream. This
avoids multiplying the polynomial exponents of nested circuit encoders. -/
theorem rawFixedMergeCompiler_widthBudget (j : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c 12)
    (terminal : pairCount^[j] c.banks.length ≤ 4) :
    let t := mergeTape cuts (encodedBanks c name)
    (declaredCircuitWidth (rawFixedMergeCompiler j)).eval t 0 ≤ fixedMergeWidthBudget j t := by
  induction j generalizing c cuts with
  | zero => rfl
  | succ j ih =>
    let s : RoundState := ⟨c,⟨PEmpty,inferInstance,inferInstance⟩⟩
    let child := rawFixedMergeCompiler j
    let t := mergeTape cuts (encodedBanks c name)
    let middle := rawFramedSuccessorChild 12 exteriorOldCount child
    let preCircuit := rawNativeMergePrefix 12 exteriorOldCount
    let suffix := rawNativeMergeSuffix 12 exteriorOldCount
    let old := fun a : c.Register => name a.val
    have oldInj : Function.Injective old := inj.comp Subtype.val_injective
    have oldWidth : exteriorOldCount.eval t 0 = (activeNames c).length + Fintype.card s.spectators.Wire := by
      rw [exteriorOldCount_eval c name inj cuts,show Fintype.card s.spectators.Wire = 0 from Fintype.card_pempty,
        Nat.add_zero]
    obtain ⟨bs,h,F,preFit,front,back,symbolic,frontRead,backRead,_,_⟩ :=
      rawNativeMergeAroundChild_read 12 exteriorOldCount s name inj cuts table hd hro degree oldWidth
    let before := factorChildChain (factorExpandedBanks h)
    let after := Elim.elimChain before
    let childName := compactMergeName after (eliminatedName (c := before) (factorPositionCode old))
    let childTape := mergeTape (encodedCuts after childName) (encodedBanks after childName)
    obtain ⟨out,nextTable,nextHD,nextRO,nextDegree,nextInj,_⟩ :=
      rawCompactMergeSuccessor_output 12 s name inj cuts h symbolic
    have nextTape : (rawCompactMergeSuccessor 12).output t = childTape := out
    have nextEnd : pairCount^[j] after.banks.length ≤ 4 := by
      change pairCount^[j] (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4
      rw [(rawSuccessor_counts h).2.2,← Function.iterate_succ_apply]
      exact terminal
    have nextDegree' : DegreeLE after 12 := fun b hb a ha => (nextDegree b hb a ha).trans (by decide)
    obtain ⟨r,p,records,readP,action⟩ :=
      rawFixedMergeCompiler_exact j after childName nextInj _ nextTable nextHD nextRO nextDegree'
        nextEnd (fun _ => rfl)
    have readAux : read ((successorChildSource 12 child).output t).toList = some ⟨_,p⟩ := by
      rw [successorChildSource_output,nextTape]
      exact readP
    obtain ⟨fit,placed,placedRead,_,_⟩ :=
      rawFramedSuccessorChild_exact 12 exteriorOldCount child s name inj cuts table hd hro degree h symbolic
        oldWidth (d := 0) p readAux records (by simpa only [Nat.add_zero,cleanPrefix_same] using action)
    let n := CanonicalMergeOldWidth s
    let k := Fintype.card (Elim.roCopies before)
    let bodyWidth := n+k+r
    let W := max F bodyWidth
    let lift : n ≤ W := (fit.trans (Nat.le_add_right _ r)).trans (le_max_right ..)
    let placed' : Program (Fin bodyWidth) := placed
    have placedRead' : read (middle.output t).toList = some ⟨bodyWidth,placed'⟩ := placedRead
    let head := maximumSerialCircuitEmitter preCircuit middle
    let g := front.map (Layer.rename (Fin.castLEEmb (le_max_left F bodyWidth))) ++
      placed'.map (Layer.rename (Fin.castLEEmb (le_max_right F bodyWidth)))
    let b := back.map (Layer.rename (Fin.castLEEmb lift))
    have headRead : read (head.output t).toList = some ⟨W,g⟩ :=
      maximumSerialCircuitEmitter_read preCircuit middle t front placed' frontRead placedRead'
    let tail := prefixCircuitEmitter suffix (declaredCircuitWidth head)
    have tailRead : read (tail.output t).toList = some ⟨W,b⟩ :=
      prefixCircuitEmitter_read suffix (declaredCircuitWidth head) t back lift backRead
        (declaredCircuitWidth_eval head t g headRead 0)
    have readAll : read ((rawFixedMergeCompiler (j+1)).output t).toList = some ⟨W,g++b⟩ := by
      change read ((rawMergeWithPlacedChild 12 exteriorOldCount middle).output t).toList = _
      rw [rawMergeWithPlacedChild_eq]
      exact serialGen_read head tail t W g b headRead tailRead
    have pairBanks : (rawExteriorBanks 12).output t = nestedNameTape (encodedBanks before (factorPositionCode old)) := by
      rw [rawExteriorBanks,Transducer.comp_output,show (rawMergedBanks 12).output t = _ from symbolic]
      exact factorPhysicalBanks_output old oldInj h
    obtain ⟨post,_,_,_,_⟩ := rawFirstMergeSuccessor_output 12 s name inj cuts h symbolic
    have tagged : (rawFirstMergeSuccessor 12).output t =
        mergeTape (encodedCuts after (eliminatedName (factorPositionCode old)))
          (rewrittenBanks before (factorPositionCode old)) := post
    have frame : (successorFramedWidth 12 exteriorOldCount).eval t 0 = n+k := by
      rw [successorFramedWidth_eval,successorParentWidth_eval,oldWidth,
        rawExteriorFreshWidth_eval 12 c name inj cuts table hd hro degree h pairBanks,
        eliminationCopyCount_eval (rawFirstMergeSuccessor 12) t before (factorPositionCode old)
          (factorPositionCode_injective old oldInj)
          (factorChildChain_IsHD h (factorExpandedBanks h) (factorExpandedBanks_perm h)) tagged]
    have budget := ih after childName nextInj (encodedCuts after childName)
      nextTable nextHD nextRO nextDegree' nextEnd
    change (declaredCircuitWidth child).eval childTape 0 ≤ fixedMergeWidthBudget j childTape at budget
    rw [declaredCircuitWidth_eval child childTape p readP 0] at budget
    change (declaredCircuitWidth (rawFixedMergeCompiler (j+1))).eval t 0 ≤ _
    rw [declaredCircuitWidth_eval _ _ (g++b) readAll 0,fixedMergeWidthBudget,
      declaredCircuitWidth_eval preCircuit t front frontRead 0,frame,nextTape]
    dsimp only [W,bodyWidth]
    omega

end

end DepthReduction.Uniform.TerminalMergeReceiver
