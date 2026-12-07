module

public import DepthReduction.Uniform.TerminalMergeCatalystOrdinaryAction
public import DepthReduction.Uniform.TerminalMergePortLabelAction
public import DepthReduction.Uniform.TerminalMergePhysicalExterior
public import DepthReduction.Uniform.ShorIntervalFrameDecode

/-! # Emit the port, label and canonical catalyst preparation on one chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks TerminalOrdinaryElimination SerializedScan SerializedSeedNames

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Widen the original port and label address bank without moving any wire. -/
def telPrefixEmbedding (s : RoundState) : Fin (CanonicalMergeOldWidth s) ↪ Fin (CanonicalMergeWidth s) :=
  Fin.castLEEmb (Nat.le_add_right ..)

/-- The order-independent old-address map of the enlarged catalyst allocation. -/
theorem telPrefixEmbedding_allocation (s : RoundState) (old : s.chain.Register → ℕ)
    (inj : Function.Injective old) (w : Fin (CanonicalMergeOldWidth s)) :
    telPrefixEmbedding s w = canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s) (.inl w) :=
  Fin.ext (canonicalCatalystAllocation_old old inj _ w).symm

/-- Prefix the combined clock count with the width of the canonical catalyst circuit. -/
@[no_expose] def rawTelPrepSchedule (bound : ℕ) (oldWidth : Query) : Transducer :=
  let ports := rawPortLabelPrepSerializer bound oldWidth
  let cats := rawCanonicalCatalystProgram bound (rawExteriorBanks bound) oldWidth retiredWidthQuery
    (.addLengths oldWidth (rawExteriorFreshWidth bound))
  let strip := suffixSerializer (unary 0 1)
  (unaryStream (queryThrough logicalWidthQuery cats)).append
    (countedClockAppend (strip.comp ports) (strip.comp cats))

@[no_expose] def ordinaryTelPrepSchedule : Transducer :=
  (rawTelPrepSchedule 4 exteriorOldCount).comp ordinaryBodyOperand

private theorem widenedClocks {a b : ℕ} (e : Fin a ↪ Fin b) (same : ∀ i, (e i).val = i.val)
    (raw : List (List GateCode)) (p : Program (Fin a)) (decoded : raw.mapM (decodeClock a) = some p) :
    raw.mapM (decodeClock b) = some (p.map (Layer.rename e)) := by
  have enlarged := ShorIntervalSource.clocks_decode_rename e id (fun i => (same i).symm) raw p decoded
  have gate : GateCode.mapWires id = id := by
    funext g
    cases g <;> simp [GateCode.mapWires]
  rw [gate,List.map_id_fun,List.map_id_fun] at enlarged
  exact enlarged

/-- The two emitted clock lists use the same factor-bank witness. The
port and label gates keep their original numbers on the enlarged allocation. -/
theorem rawTelPrepSchedule_read_of_banks (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let cap := (graphKeyLimitQuery bound).eval t 0
    ∃ (p : Program (Fin (CanonicalMergeOldWidth s))),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let cats := canonicalCatalystNativeProgram bound s h rows order old oldInj cap
      let prog := p.map (Layer.rename (telPrefixEmbedding s)) ++ cats
      read ((rawTelPrepSchedule bound oldWidth).output t).toList = some ⟨CanonicalMergeWidth s, prog⟩ ∧
      depth prog = 5 + catDepth (max bound 5) ∧
      (∀ a : CatalystSite s.chain, a ∈ catalystSiteRoster old cap) ∧
      (∀ ψ, run p ψ = run (numberedPortLabelProgram s h rows order old oldInj) ψ) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun a => name a.val
  let oldInj := inj.comp (Subtype.val_injective (p := fun v => v ∈ c.wires))
  let cap := (graphKeyLimitQuery bound).eval t 0
  let banks := rawExteriorBanks bound
  let fresh := rawExteriorFreshWidth bound
  let ret := retiredWidthQuery
  let wide : Query := .addLengths oldWidth fresh
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  have bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have freshex := rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h bankExact
  have retex := retiredWidthQuery_eval c name inj cuts table
  have base : wide.eval t 0 = CanonicalMergeOldWidth s := by
    change oldWidth.eval t 0 + fresh.eval t 0 = _
    rw [oldExact,freshex]
  let portCode := portLabelPrepCode s h rows order old oldInj
  let catCode := canonicalCatalystProgramCode bound s h rows order old oldInj cap
  let catProg := canonicalCatalystNativeProgram bound s h rows order old oldInj cap
  have pb := portLabelPrepSerializer_output bound banks oldWidth fresh ret s name inj cuts table hd hro degree
    h rows order bankExact oldExact freshex retex
  have cb := rawCanonicalCatalystProgram_output bound banks oldWidth ret wide s name inj cuts table hd hro degree
    h rows order bankExact oldExact retex base
  obtain ⟨p,pd,pdepth,pact⟩ := portLabelPrepCode_action s h rows order old oldInj
  refine ⟨p,?_,?_,?_,pact⟩
  · let ports := rawPortLabelPrepSerializer bound oldWidth
    let cats := rawCanonicalCatalystProgram bound banks oldWidth ret wide
    have pb' : ports.output t = Input.ofList portCode.bits := pb
    have cb' : cats.output t = Input.ofList catCode.bits := cb
    let strip := suffixSerializer (unary 0 1)
    have portClocks : (strip.comp ports).output t = Input.ofList (putList (putList putGate) portCode.clocks) := by
      rw [Transducer.comp_output,pb']
      exact stripUnary_output _ _
    have catClocks : (strip.comp cats).output t = Input.ofList (putList (putList putGate) catCode.clocks) := by
      rw [Transducer.comp_output,cb']
      exact stripUnary_output _ _
    have width : (queryThrough logicalWidthQuery cats).eval t 0 = CanonicalMergeWidth s := by
      change logicalWidthQuery.eval (cats.output t) 0 = _
      rw [cb']
      exact readFirstUnary _ _
    have out : (rawTelPrepSchedule bound oldWidth).output t =
        Input.ofList (CircuitCode.mk (CanonicalMergeWidth s) (portCode.clocks ++ catCode.clocks)).bits := by
      rw [rawTelPrepSchedule,Transducer.append_output,unaryStream_output,
        show (queryThrough logicalWidthQuery cats).eval t 0 = _ from width,
        countedClockAppend_output _ _ _ _ _ portClocks catClocks,Input.append_ofList]
      rfl
    have wp := widenedClocks (telPrefixEmbedding s) (fun _ => rfl) portCode.clocks p pd
    have cp := canonicalCatalystProgramCode_decode bound s h rows order old oldInj cap
    change read ((rawTelPrepSchedule bound oldWidth).output t).toList = _
    rw [out,Input.toList_ofList,read_bits,CircuitCode.decode,List.mapM_append,wp,
      show catCode.clocks.mapM (decodeClock (CanonicalMergeWidth s)) = some catProg from cp]
    rfl
  · change depth (p.map (Layer.rename (telPrefixEmbedding s)) ++ catProg) = _
    simp only [depth,List.length_append,List.length_map]
    exact congrArg₂ (· + ·) pdepth (canonicalCatalystNativeProgram_depth bound s h rows order old oldInj cap)
  · intro a
    exact (catalystSiteRoster_mem old oldInj cap a).mpr
      (graphKeyLimitQuery_covers bound c name cuts hd hro degree 0 (catalystSiteEdge a))

/-- The joined preparation obtains its common bank witness from the source scan. -/
theorem rawTelPrepSchedule_read (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let cap := (graphKeyLimitQuery bound).eval t 0
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
        (p : Program (Fin (CanonicalMergeOldWidth s))),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let cats := canonicalCatalystNativeProgram bound s h rows order old oldInj cap
      let prog := p.map (Layer.rename (telPrefixEmbedding s)) ++ cats
      (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      read ((rawTelPrepSchedule bound oldWidth).output t).toList = some ⟨CanonicalMergeWidth s, prog⟩ ∧
      depth prog = 5 + catDepth (max bound 5) ∧
      (∀ a : CatalystSite s.chain, a ∈ catalystSiteRoster old cap) ∧
      (∀ ψ, run p ψ = run (numberedPortLabelProgram s h rows order old oldInj) ψ) := by
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output bound s.chain name inj cuts table hd hro degree
  obtain ⟨p,decode,depth,coverage,pact⟩ := rawTelPrepSchedule_read_of_banks bound oldWidth s name inj cuts table hd hro
    degree oldExact h symbolic
  exact ⟨bs,h,p,symbolic,decode,depth,coverage,pact⟩

/-- The combined schedule needs only the original ordinary encoding. -/
theorem ordinaryTelPrepSchedule_read {n : ℕ} (source : Program (Fin n))
    (ordinary : ∀ l ∈ source, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := Input.ofList (encode source).bits
    let s := ordinaryBodyState source
    let old := fun a : s.chain.Register => ordinaryBodyName source a.val
    let oldInj := (ordinaryBodyName_injective source).comp Subtype.val_injective
    let cap := (graphKeyLimitQuery 4).eval (ordinaryBodyOperand.output t) 0
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
        (p : Program (Fin (CanonicalMergeOldWidth s))),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let cats := canonicalCatalystNativeProgram 4 s h rows order old oldInj cap
      let prog := p.map (Layer.rename (telPrefixEmbedding s)) ++ cats
      (rawMergedBanks 4).output (ordinaryBodyOperand.output t) =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      read (ordinaryTelPrepSchedule.output t).toList = some ⟨CanonicalMergeWidth s, prog⟩ ∧
      depth prog = 5 + catDepth 5 ∧
      (∀ a : CatalystSite s.chain, a ∈ catalystSiteRoster old cap) ∧
      (∀ ψ, run p ψ = run (numberedPortLabelProgram s h rows order old oldInj) ψ) := by
  let s := ordinaryBodyState source
  let name := ordinaryBodyName source
  let inj := ordinaryBodyName_injective source
  let cuts := emittedEliminatedCuts source
  let input := Input.ofList (encode source).bits
  let t := mergeTape cuts (encodedBanks s.chain name)
  have actual : ordinaryBodyOperand.output input = t := ordinaryEliminatedRaw_output source ordinary
  have oldExact : exteriorOldCount.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire := by
    rw [← actual,ordinaryBodyOperand_width source ordinary,
      show Fintype.card s.spectators.Wire = 0 from Fintype.card_pempty,Nat.add_zero]
  simp only [ordinaryTelPrepSchedule,Transducer.comp_output]
  rw [show ordinaryBodyOperand.output (Input.ofList (encode source).bits) = t from actual]
  exact rawTelPrepSchedule_read 4 exteriorOldCount s name inj cuts
    (emittedEliminatedCuts_valid source ordinary) (orderedEliminated_isHD source ordinary)
    (orderedEliminated_noReadOnly source) (ordinaryEliminated_degree source ordinary) oldExact

theorem ordinaryTelPrepSchedule_workspace :
    ∃ C, ∀ n, ordinaryTelPrepSchedule.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryTelPrepSchedule.workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
