module

public import DepthReduction.Uniform.TerminalMergeFixedCompiler

/-! # Physical clock cost of the fixed-round recursive emitter

Every emitted elimination frame contributes three clocks to the serial
schedule. This result counts actual decoded clocks, including idle rows.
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

private theorem decoded_depth_agrees (bytes : List Bool) {n m : ℕ}
    (p : Program (Fin n)) (q : Program (Fin m))
    (pRead : read bytes = some ⟨n,p⟩) (qRead : read bytes = some ⟨m,q⟩) :
    depth p = depth q := by
  obtain ⟨width,body⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (pRead.symm.trans qRead))
  subst m
  exact congrArg depth (eq_of_heq body)

/-- A serial join keeps every clock of the parent exteriors and the child.
The numeric width lifting used by the emitter does not change clock counts. -/
theorem rawMergeWithPlacedChild_decoded_depth (bound : ℕ) (oldWidth : Query) (child : Transducer)
    (t : Input) {F B M N : ℕ} (fits : B ≤ F)
    (front : Program (Fin F)) (back : Program (Fin B)) (body : Program (Fin M)) (p : Program (Fin N))
    (frontRead : read ((rawNativeMergePrefix bound oldWidth).output t).toList = some ⟨F,front⟩)
    (backRead : read ((rawNativeMergeSuffix bound oldWidth).output t).toList = some ⟨B,back⟩)
    (bodyRead : read (child.output t).toList = some ⟨M,body⟩)
    (pRead : read ((rawMergeWithPlacedChild bound oldWidth child).output t).toList = some ⟨N,p⟩) :
    depth p = depth front + depth body + depth back := by
  let W := max F M
  let f := front.map (Layer.rename (Fin.castLEEmb (le_max_left F M)))
  let m := body.map (Layer.rename (Fin.castLEEmb (le_max_right F M)))
  let pad : B ≤ W := fits.trans (le_max_left F M)
  let b := back.map (Layer.rename (Fin.castLEEmb pad))
  let first := maximumSerialCircuitEmitter (rawNativeMergePrefix bound oldWidth) child
  let last := prefixCircuitEmitter (rawNativeMergeSuffix bound oldWidth) (declaredCircuitWidth first)
  have fRead : read (first.output t).toList = some ⟨W,f ++ m⟩ :=
    maximumSerialCircuitEmitter_read _ _ t front body frontRead bodyRead
  have bRead : read (last.output t).toList = some ⟨W,b⟩ :=
    prefixCircuitEmitter_read _ _ t back pad backRead (declaredCircuitWidth_eval first t (f ++ m) fRead 0)
  have full : read ((rawMergeWithPlacedChild bound oldWidth child).output t).toList = some ⟨W,(f ++ m) ++ b⟩ :=
    serialGen_read first last t W (f ++ m) b fRead bRead
  rw [decoded_depth_agrees _ p ((f ++ m) ++ b) pRead full]
  simp only [depth,List.length_append,List.length_map,f,m,b]

private theorem serialDepth_cleanPrefix_same {n : ℕ} (ψ : Ket (Fin n)) :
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

/-- The actual serial compiler contains at least three decoded clocks per
round. This is a lower bound for this serialization, not for circuits
implementing the same operator after reassembly. -/
theorem rawFixedMergeCompiler_serial_depth (j : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c 12)
    (terminal : pairCount^[j] c.banks.length ≤ 4)
    {N : ℕ} (q : Program (Fin N))
    (decoded : read ((rawFixedMergeCompiler j).output (mergeTape cuts (encodedBanks c name))).toList =
      some ⟨N,q⟩) :
    3*j ≤ depth q := by
  induction j generalizing c cuts N with
  | zero => simp
  | succ j ih =>
    let s : RoundState := ⟨c,⟨PEmpty,inferInstance,inferInstance⟩⟩
    let child := rawFixedMergeCompiler j
    let middle := rawFramedSuccessorChild 12 exteriorOldCount child
    let t := mergeTape cuts (encodedBanks c name)
    have width : exteriorOldCount.eval t 0 = (activeNames c).length + Fintype.card s.spectators.Wire := by
      rw [exteriorOldCount_eval c name inj cuts,show Fintype.card s.spectators.Wire = 0 from Fintype.card_pempty,
        Nat.add_zero]
    obtain ⟨bs,h,F,preFit,front,back,symbolic,frontRead,backRead,_,_⟩ :=
      rawNativeMergeAroundChild_read 12 exteriorOldCount s name inj cuts table hd hro degree width
    let childChain := Elim.elimChain (factorChildChain (factorExpandedBanks h))
    let childRawName := eliminatedName (c := factorChildChain (factorExpandedBanks h))
      (factorPositionCode (fun a : c.Register => name a.val))
    let childName := compactMergeName childChain childRawName
    obtain ⟨output,childTable,childHD,childRO,childDegree,childInj,_⟩ :=
      rawCompactMergeSuccessor_output 12 s name inj cuts h symbolic
    have childBound : DegreeLE childChain 12 :=
      fun a ha u hu => (childDegree a ha u hu).trans (by decide)
    have childEnd : pairCount^[j] childChain.banks.length ≤ 4 := by
      change pairCount^[j] (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4
      rw [(rawSuccessor_counts h).2.2,← Function.iterate_succ_apply]
      exact terminal
    obtain ⟨r,p,records,readP,action⟩ :=
      rawFixedMergeCompiler_exact j childChain childName childInj (encodedCuts childChain childName)
        childTable childHD childRO childBound childEnd (fun _ => rfl)
    have lower : 3*j ≤ depth p :=
      ih childChain childName childInj (encodedCuts childChain childName)
        childTable childHD childRO childBound childEnd p readP
    have readP' : read ((successorChildSource 12 child).output t).toList = some ⟨_,p⟩ := by
      rw [successorChildSource_output,show (rawCompactMergeSuccessor 12).output t = _ from output]
      exact readP
    obtain ⟨_,P,readBody,depBody,_⟩ :=
      rawFramedSuccessorChild_exact 12 exteriorOldCount child s name inj cuts table hd hro degree h symbolic
        width (d := 0) p readP' records (by simpa only [Nat.add_zero,serialDepth_cleanPrefix_same] using action)
    rw [rawFixedMergeCompiler_succ] at decoded
    have dep := rawMergeWithPlacedChild_decoded_depth 12 exteriorOldCount middle t preFit
      front back P q frontRead backRead readBody decoded
    omega

/-- The same round-dependent obstructions hold on ordinary serialized input
whenever the derived operand meets the fixed-round cutoff. -/
theorem ordinaryFixedMergeCompiler_serial_depth {n : ℕ} (p : Program (Fin n)) (j : ℕ)
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (terminal : pairCount^[j] (ordinaryBodyState p).chain.banks.length ≤ 4)
    {N : ℕ} (q : Program (Fin N))
    (decoded : read ((ordinaryFixedMergeCompiler j).output (Input.ofList (encode p).bits)).toList =
      some ⟨N,q⟩) :
    3*j ≤ depth q := by
  rw [ordinaryFixedMergeCompiler_output,ordinaryBodyOperand,ordinaryEliminatedRaw_output p ord] at decoded
  exact rawFixedMergeCompiler_serial_depth j (ordinaryBodyState p).chain (ordinaryBodyName p)
    (ordinaryBodyName_injective p) (emittedEliminatedCuts p) (emittedEliminatedCuts_valid p ord)
    (orderedEliminated_isHD p ord) (orderedEliminated_noReadOnly p)
    (fun a ha u hu => (ordinaryEliminated_degree p ord a ha u hu).trans (by decide)) terminal q decoded

end

end DepthReduction.Uniform.TerminalMergeReceiver
