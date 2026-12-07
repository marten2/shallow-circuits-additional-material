module

public import DepthReduction.Uniform.TerminalMergeMiddleBankTape
public import DepthReduction.Uniform.TerminalMergeMiddleFrame

/-! # Emit the complete native middle of one physical raw-input merge -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSerializedChain TerminalMergeSchedule TerminalSeedSerialize TerminalMergeBanks TerminalNamedCut
  TerminalNamedBankEmit TerminalCompose

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- The native terminal compiler consumes all ambient wires. Its private work is allocated after them. -/
@[no_expose] def rawPhysicalMiddle (bound : ℕ) (oldWidth : Query) : Transducer :=
  let width := oldWidth.addLengths (rawExteriorFreshWidth bound)
  MiddleFrame.physicalSerializer.comp ((unaryStream width).append (middleNumberedBody (rawExteriorBanks bound) oldWidth))

def physicalMiddleSteps (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :=
  let n := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
  let values := encodedBanks (factorChildChain rows) (factorPositionCode old)
  let physical := middlePhysicalName s h rows order old inj
  ((rankedBanks physical values).zip ((numericMergeCuts values).map (List.map physical))).map (reifyStep n)

theorem physicalMiddleSteps_length (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (physicalMiddleSteps s h rows order old inj).length = nPairs s.chain + 1 := by
  simp only [physicalMiddleSteps,List.length_map,List.length_zip,rankedBanks,numericMergeCuts_length,
    Nat.min_self,encodedBanks]
  change rows.length = _
  rw [order.length_eq,transportedBanks_length h]
  simp [mergeBanks,symBanks_length]

theorem physicalMiddleSteps_degree (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    ∀ st ∈ physicalMiddleSteps s h rows order old inj, Bank.degreeLE st.bank 10 := by
  let d := factorChildChain rows
  let physical := middlePhysicalName s h rows order old inj
  let values := encodedBanks d (factorPositionCode old)
  let n := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
  intro st hs term hterm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  change term ∈ p.1.map (List.filterMap (GateCode.decodeWire n)) at hterm
  obtain ⟨keys,hk,rfl⟩ := List.mem_map.mp hterm
  have hb : p.1 ∈ rankedBanks physical values := (List.of_mem_zip hp).1
  obtain ⟨bank,hm,eq⟩ := List.mem_map.mp hb
  rw [← eq] at hk
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
  obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hm
  obtain ⟨term0,hm0,rfl⟩ := List.mem_map.mp ht
  apply (List.length_filterMap_le ..).trans
  simp only [List.length_map]
  exact factorChildChain_degree h rows order orig ho term0 hm0

theorem physicalMiddleDepth (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (terminalChainCode (physicalMiddleSteps s h rows order old inj)).clocks.length ≤
      (nPairs s.chain + 1) * bankDepthBound := by
  rw [← physicalMiddleSteps_length s h rows order old inj]
  exact terminalChainCode_depth_bound _ (fun st hm => degree_mono (physicalMiddleSteps_degree s h rows order old inj st hm) (by decide))

/-- Exact bytes on the same symbolic occurrence witness as the raw merge exteriors. -/
theorem rawPhysicalMiddle_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (widthExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (emitted : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let ss := physicalMiddleSteps s h (factorExpandedBanks h) (factorExpandedBanks_perm h)
      (fun a => name a.val) (inj.comp Subtype.val_injective)
    (rawPhysicalMiddle bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (terminalChainCode ss).bits := by
  let c := s.chain
  let old := fun a : c.Register => name a.val
  let oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let d := factorChildChain rows
  let desc := factorPositionCode old
  let n := (activeNames c).length + Fintype.card s.spectators.Wire + Fintype.card (Res c)
  let physical := middlePhysicalName s h rows order old oldInj
  let values := encodedBanks d desc
  let b := rankedBanks physical values
  let cs := (numericMergeCuts values).map (List.map physical)
  let t := mergeTape cuts (encodedBanks c name)
  let banks := rawExteriorBanks bound
  have bankExact : banks.output t = nestedNameTape values := by
    rw [show banks = factorPhysicalBanks.comp (rawMergedBanks bound) from rfl,Transducer.comp_output,emitted]
    exact factorPhysicalBanks_output old oldInj h
  have body : (middleNumberedBody banks oldWidth).output t = nestedNameTape (cs::b) :=
    middleNumberedBody_output banks oldWidth s name inj cuts h rows order bankExact widthExact
  have wide : (oldWidth.addLengths (rawExteriorFreshWidth bound)).eval t 0 = n := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [widthExact,rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h bankExact]
  have same : cs.length = b.length := by simp [cs,b,rankedBanks,numericMergeCuts_length]
  have fits : ∀ bank ∈ b, ∀ term ∈ bank, ∀ x ∈ term, x < n := by
    intro bank hb term ht x hx
    obtain ⟨bank',hb',rfl⟩ := List.mem_map.mp hb
    obtain ⟨term',ht',rfl⟩ := List.mem_map.mp ht
    obtain ⟨key,hkey,rfl⟩ := List.mem_map.mp hx
    have mem : key ∈ flatNames values := List.mem_flatMap.mpr ⟨bank',hb',List.mem_flatten.mpr ⟨term',ht',hkey⟩⟩
    rw [show values = encodedBanks d desc from rfl,flatNames_encodedBanks] at mem
    obtain ⟨pos,live,rfl⟩ := List.mem_map.mp mem
    let a : d.Register := ⟨pos,List.mem_toFinset.mpr live⟩
    change middlePhysicalName s h rows order old oldInj (factorPositionCode old a.val) < _
    rw [middlePhysicalName_active]
    exact Fin.isLt _
  have small : ∀ bank ∈ b, ∀ term ∈ bank, (term : List ℕ).length ≤ 12 := by
    intro bank hb term ht
    obtain ⟨bank',hb',rfl⟩ := List.mem_map.mp hb
    obtain ⟨term',ht',rfl⟩ := List.mem_map.mp ht
    obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hb'
    obtain ⟨term,hm,rfl⟩ := List.mem_map.mp ht'
    simp only [List.length_map]
    exact (factorChildChain_degree h rows order orig ho term hm).trans (by decide)
  rw [rawPhysicalMiddle,Transducer.comp_output,Transducer.append_output,unaryStream_output,wide,body]
  rw [nestedNameTape,Input.append_ofList]
  change MiddleFrame.physicalSerializer.output (namedChainInput n cs b) = _
  exact MiddleFrame.physicalSerializer_output n cs b same fits small

/-- The exponent is fixed by the emitter and independent of the operand and its bank witnesses. -/
theorem rawPhysicalMiddle_width_lt (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (widthExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (emitted : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let ss := physicalMiddleSteps s h (factorExpandedBanks h) (factorExpandedBanks_perm h)
      (fun a => name a.val) (inj.comp Subtype.val_injective)
    let t := mergeTape cuts (encodedBanks s.chain name)
    (terminalChainCode ss).width < (t.length+2) ^
      (queryThrough logicalWidthQuery (rawPhysicalMiddle bound oldWidth)).outputDegree := by
  let ss := physicalMiddleSteps s h (factorExpandedBanks h) (factorExpandedBanks_perm h)
    (fun a => name a.val) (inj.comp Subtype.val_injective)
  let t := mergeTape cuts (encodedBanks s.chain name)
  let q := queryThrough logicalWidthQuery (rawPhysicalMiddle bound oldWidth)
  have read : q.eval t 0 = (terminalChainCode ss).width := by
    change logicalWidthQuery.eval ((rawPhysicalMiddle bound oldWidth).output t) 0 = _
    rw [rawPhysicalMiddle_output bound oldWidth s name inj cuts table hd hro degree widthExact h emitted]
    exact readFirstUnary _ _
  change (terminalChainCode ss).width < (t.length+2)^q.outputDegree
  rw [← read]
  exact q.eval_lt t 0

theorem rawPhysicalMiddle_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawPhysicalMiddle bound oldWidth).workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_,(rawPhysicalMiddle bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
