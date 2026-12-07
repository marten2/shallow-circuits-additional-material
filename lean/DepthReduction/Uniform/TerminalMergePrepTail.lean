module

public import DepthReduction.Uniform.TerminalMergeCopyClockDecode
public import DepthReduction.Uniform.TerminalMergeExteriorRaw

/-! # Emit and decode the four clocks after the pair preparation -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalMergeBanks TerminalNamedCut TerminalSerializedChain SerializedScan ShorProductCoefficientStream
  ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def rawCopyRetireClocks (bound : ℕ) (oldWidth : Query) : Transducer :=
  let copy := fun c => emittedCopyClock c (rawMergedBanks bound) (rawExteriorBanks bound) oldWidth
  let retire := retireLayerSerializer (rawExteriorBanks bound) oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
  (unaryStream (smallQuery 4)).append ((copy 0).append ((copy 1).append ((copy 2).append retire)))

/-- The source emits all three copy clocks and the retirement Hadamards.
The returned family map enumerates every copied record exactly once. -/
theorem rawCopyRetireClocks_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let owners := encoderOwnerValues (factorEvents (fun a : s.chain.Register => name a.val) bs)
    ∃ (family : Fin owners.length ≃ Copied s.chain) (ls : Fin 3 → Layer (Fin N)),
      (∀ j, owners[j.val] = factorPairName (fun a : s.chain.Register => name a.val) (family j).val + 1) ∧
      (∀ i, (ls i).gates =
        (List.finRange owners.length).flatMap (fun j => placedFamilyGateRow i s h (factorExpandedBanks h) (family j))) ∧
      let code := CircuitCode.mk N
        ((List.ofFn fun i : Fin 3 => emittedCopyClockRow i s h (factorExpandedBanks h) family) ++
          [sortedBoundaryRow (physicalRetireCut s h (factorExpandedBanks h))])
      (rawCopyRetireClocks bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
        Input.ofList (putList (putList putGate) code.clocks) ∧
      code.decode = some ((List.ofFn ls) ++ [sortedBoundary (physicalRetireCut s h (factorExpandedBanks h))]) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let N := (activeNames c).length + Fintype.card s.spectators.Wire + Fintype.card (Res c)
  let old : c.Register → ℕ := fun a => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let rows := factorExpandedBanks h
  let source := rawMergedBanks bound
  let banks := rawExteriorBanks bound
  have bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  let owners := encoderOwnerValues (factorEvents old bs)
  have line (clock : Fin 3) := emittedCopyClock_output clock s h rows (factorExpandedBanks_perm h)
    old oldInj source banks oldWidth t symbolic bankExact oldExact
  obtain ⟨pick,code,_⟩ := line 0
  have nd : owners.Nodup := (List.nodup_range).filter _
  have unique : Function.Injective pick := by
    intro a b eq
    apply (List.nodup_iff_injective_get.mp nd)
    exact (code a).trans ((congrArg (fun w : Copied c => factorPairName old w.val+1) eq).trans (code b).symm)
  have cover : Function.Surjective pick := by
    intro w
    have mem : factorPairName old w.val + 1 ∈ owners :=
      (encoderOwnerValues_copied h old oldInj _).mpr ⟨w,rfl⟩
    obtain ⟨i,hi⟩ := List.get_of_mem mem
    refine ⟨i,Subtype.ext (factorPairName_injective old oldInj ?_)⟩
    exact Nat.add_right_cancel ((code i).symm.trans hi)
  let family := Equiv.ofBijective pick ⟨unique,cover⟩
  have one (clock : Fin 3) : (emittedCopyClock clock source banks oldWidth).output t =
      Input.ofList (putList putGate (emittedCopyClockRow clock s h rows family)) := by
    obtain ⟨f,fc,out⟩ := line clock
    have eq : f = pick := funext fun j => Subtype.ext (factorPairName_injective old oldInj
      (Nat.add_right_cancel ((fc j).symm.trans (code j))))
    rw [eq] at out
    exact out
  have typed (clock : Fin 3) := emittedCopyClockRow_decodes clock s h rows family family.injective
  let ls (clock : Fin 3) : Layer (Fin N) := (typed clock).choose
  have retire := retireLayerSerializer_output s h rows old oldInj banks oldWidth (rawExteriorFreshWidth bound)
    retiredWidthQuery t bankExact oldExact (rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h bankExact)
    (retiredWidthQuery_eval c name inj cuts table)
  refine ⟨family,ls,code,fun i => (typed i).choose_spec.2,?_,?_⟩
  · rw [rawCopyRetireClocks]
    change ((unaryStream _).append ((emittedCopyClock 0 source banks oldWidth).append
      ((emittedCopyClock 1 source banks oldWidth).append ((emittedCopyClock 2 source banks oldWidth).append
        (retireLayerSerializer banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery))))).output t = _
    simp only [Transducer.append_output,unaryStream_output,smallQuery_eval,one,retire,Input.append_ofList]
    let r0 := emittedCopyClockRow 0 s h rows family
    let r1 := emittedCopyClockRow 1 s h rows family
    let r2 := emittedCopyClockRow 2 s h rows family
    let r3 := sortedBoundaryRow (physicalRetireCut s h rows)
    change Input.ofList (putNat 4 ++ (putList putGate r0 ++ (putList putGate r1 ++
      (putList putGate r2 ++ putList putGate r3)))) =
      Input.ofList (putList (putList putGate) [r0,r1,r2,r3])
    simp only [putList,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  · change (((List.ofFn fun i : Fin 3 => emittedCopyClockRow i s h rows family) ++
      [sortedBoundaryRow (physicalRetireCut s h rows)]).mapM (decodeClock N)) =
      some ((List.ofFn ls) ++ [sortedBoundary (physicalRetireCut s h rows)])
    have decode (i : Fin 3) : decodeClock N (emittedCopyClockRow i s h rows family) = some (ls i) :=
      (typed i).choose_spec.1
    have last : decodeClock N (sortedBoundaryRow (physicalRetireCut s h rows)) =
        some (sortedBoundary (physicalRetireCut s h rows)) := by
      rw [← sortedBoundaryRow_encode,decodeClock_encode]
    simp only [List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,List.mapM_cons,
      decode,last,List.mapM_nil]
    rfl

theorem rawCopyRetireClocks_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawCopyRetireClocks bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawCopyRetireClocks bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
