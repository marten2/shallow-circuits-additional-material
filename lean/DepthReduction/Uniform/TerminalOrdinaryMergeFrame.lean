module

public import DepthReduction.Uniform.TerminalMergeCombinedBank
public import DepthReduction.Uniform.TerminalMergeFactorBanks
public import DepthReduction.Uniform.TerminalMergeFreshPermutation

/-! # One complete raw ordinary-to-merged bank and cut transformation

The output is the raw successor frame before read-only elimination.
Its physical position names refer to the manuscript merge register.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge TerminalMergeReceiver
  TerminalMergeRecords TerminalNameFlatten TerminalSourceOrdinaryFrame TerminalSourceNamedFrame
  TerminalOrdinaryElimination SerializedSeedNames TerminalNamedCut TerminalSeedSerialize
  TerminalChain TerminalCompose TerminalSerializedChain Paper.Composition

noncomputable section

def ordinaryMergePhysicalBanks : Transducer :=
  factorPhysicalBanks.comp ordinaryMergedBanks

theorem ordinaryMergePhysicalBanks_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
    ∃ banks : List (Poly (Sym c)), ∃ h : List.Forall₂ List.Perm banks (symBanks c),
      ordinaryMergePhysicalBanks.output (Input.ofList (encode p).bits) =
        nestedNameTape (encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
  have inj : Function.Injective old := fun _ _ h => Subtype.ext
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective h)
  obtain ⟨banks,h,source⟩ := ordinaryMergedBanks_output p ordinary
  refine ⟨banks,h,?_⟩
  rw [ordinaryMergePhysicalBanks,Transducer.comp_output,source]
  exact factorPhysicalBanks_output old inj h

def ordinaryMergeChildTape : Transducer :=
  (numericMergeBody true factorPhysicalBanks).comp ordinaryMergedBanks

theorem ordinaryMergeChildTape_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
    ∃ banks : List (Poly (Sym c)), ∃ h : List.Forall₂ List.Perm banks (symBanks c),
      let d := factorChildChain (factorExpandedBanks h)
      let name := factorPositionCode old
      let cuts := encodedCuts d name
      ordinaryMergeChildTape.output (Input.ofList (encode p).bits) = mergeTape cuts (encodedBanks d name) ∧
      CutTable d name cuts ∧ IsHD d ∧ DegreeLE d 10 ∧
      List.Forall₂ List.Perm d.banks ((mergeBanks c).map (rename (receiverRelabel h))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
  have inj : Function.Injective old := fun _ _ h => Subtype.ext
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective h)
  obtain ⟨banks,h,source⟩ := ordinaryMergedBanks_output p ordinary
  refine ⟨banks,h,?_⟩
  rw [ordinaryMergeChildTape,Transducer.comp_output,source]
  exact factorPhysicalChild_output old inj h

theorem ordinaryMergeChildTape_workspace :
    ∃ C, ∀ n, ordinaryMergeChildTape.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryMergeChildTape.workspaceBits_le⟩

theorem ordinaryMergeFreshWidth_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    (ordinaryFreshWidthQuery ordinaryMergePhysicalBanks).eval (Input.ofList (encode p).bits) 0 =
      Fintype.card (Merge.Res c) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
  have inj : Function.Injective old := fun _ _ h => Subtype.ext
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective h)
  obtain ⟨banks,h,source⟩ := ordinaryMergePhysicalBanks_output p ordinary
  let actual := encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)
  let encodeRow := fun row : Poly (Pos c) => row.map (List.map (factorPositionCode old))
  have step (xs ys : List (Poly (Pos c))) (rel : List.Forall₂ List.Perm xs ys) :
      List.Forall₂ List.Perm (xs.map encodeRow) (ys.map encodeRow) := by
    induction rel with
    | nil => exact .nil
    | cons perm _ ih => exact .cons (perm.map _) ih
  have perm : List.Forall₂ List.Perm actual (factorEncodedBanks h old) := by
    exact step _ _ (factorExpandedBanks_perm h)
  exact ordinaryFreshWidthQuery_factor_perm_eval p ordinary h old inj ordinaryMergePhysicalBanks actual source perm

/-- Compile the merged child bank to a standalone terminal-chart circuit.
The chart keeps exactly the distinct bank wires, with zero extra
spectators. The enclosing pass's preparation and exteriors are separate. -/
def ordinaryMergeTerminalChart : Transducer :=
  indexedNamedSerializer.comp ((unaryStream (smallQuery 0)).append (numericMergeBody false ordinaryMergePhysicalBanks))

private theorem chartBankDegree {c : ActiveChain} {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (old : c.Register → ℕ) :
    ∀ bank ∈ encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old),
      ∀ term ∈ bank, (term : List ℕ).length ≤ 12 := by
  have cap := factorChildChain_degree h _ (factorExpandedBanks_perm h)
  intro bank hb term ht
  obtain ⟨b,inBank,rfl⟩ := List.mem_map.mp hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact (List.length_map _).le.trans ((cap b inBank u hu).trans (by decide))

private theorem chartTape_output (t : Input) (values : NamedBanks)
    (source : ordinaryMergePhysicalBanks.output t = nestedNameTape values) :
    ((unaryStream (smallQuery 0)).append (numericMergeBody false ordinaryMergePhysicalBanks)).output t =
      namedChainInput 0 (numericMergeCuts values) values := by
  have body := numericMergeBody_output false ordinaryMergePhysicalBanks t values source
  rw [Transducer.append_output,unaryStream_output,smallQuery_eval,body]
  unfold nestedNameTape namedChainInput
  rw [Input.append_ofList]
  simp only [Bool.false_eq_true,ite_false]

theorem ordinaryMergeTerminalChart_read {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
    ∃ banks : List (Poly (Sym c)), ∃ h : List.Forall₂ List.Perm banks (symBanks c),
      let child := factorChildChain (factorExpandedBanks h)
      let values := encodedBanks child (factorPositionCode old)
      let ss := namedSteps 0 (numericMergeCuts values) values
      CircuitCode.read (ordinaryMergeTerminalChart.output (Input.ofList (encode p).bits)).toList =
        some ⟨namedWidth 0 values+privateWidth ss,terminalChainProgram ss⟩ ∧
      ∀ ψ : Ket (Fin (namedWidth 0 values)),
        run (terminalChainProgram ss) (relabel (chainLayout ss) (cleanInput ψ)) =
          relabel (chainLayout ss) (cleanInput (execute ss ψ)) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
  let t := Input.ofList (encode p).bits
  obtain ⟨banks,h,source⟩ := ordinaryMergePhysicalBanks_output p ordinary
  refine ⟨banks,h,?_⟩
  let child := factorChildChain (factorExpandedBanks h)
  let values := encodedBanks child (factorPositionCode old)
  let cuts := numericMergeCuts values
  let ss := namedSteps 0 cuts values
  have tape := chartTape_output t values source
  have degree := chartBankDegree h old
  refine ⟨?_,terminalChainProgram_clean ss⟩
  change CircuitCode.read (ordinaryMergeTerminalChart.output t).toList =
    some ⟨namedWidth 0 values+privateWidth ss,terminalChainProgram ss⟩
  rw [ordinaryMergeTerminalChart,Transducer.comp_output,tape]
  exact indexedNamedSerializer_read 0 cuts values (numericMergeCuts_known values)
    (numericMergeCuts_length values) degree

/-- The emitted compact chart has one terminal tick per merged bank
and polynomial physical width. The width exponent comes from the
fixed transducer, independent of the encoded source circuit. -/
theorem ordinaryMergeTerminalChart_resources {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
    ∃ banks : List (Poly (Sym c)), ∃ h : List.Forall₂ List.Perm banks (symBanks c),
      let child := factorChildChain (factorExpandedBanks h)
      let values := encodedBanks child (factorPositionCode old)
      let ss := namedSteps 0 (numericMergeCuts values) values
      namedWidth 0 values+privateWidth ss <
        ((encode p).bits.length+2)^ordinaryMergeTerminalChart.lengthQuery.outputDegree ∧
      depth (terminalChainProgram ss) ≤ (nPairs c+1)*bankDepthBound := by
  let c := Elim.elimChain (orderedRelayChain p)
  let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
  let t := Input.ofList (encode p).bits
  obtain ⟨banks,h,source⟩ := ordinaryMergePhysicalBanks_output p ordinary
  let values := encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)
  let ss := namedSteps 0 (numericMergeCuts values) values
  let code := terminalChainCode ss
  have byte : ordinaryMergeTerminalChart.output t = Input.ofList code.bits := by
    rw [ordinaryMergeTerminalChart,Transducer.comp_output,chartTape_output t values source]
    exact indexedNamedSerializer_output 0 _ values (numericMergeCuts_known values)
      (numericMergeCuts_length values) (chartBankDegree h old)
  refine ⟨banks,h,?_,?_⟩
  · have width : namedWidth 0 values+privateWidth ss ≤ code.bits.length := by
      change code.width ≤ code.bits.length
      simp [CircuitCode.bits,putNat]
    have written := congrArg Input.length byte
    change ordinaryMergeTerminalChart.lengthQuery.eval t 0 = code.bits.length at written
    exact width.trans_lt (written ▸ ordinaryMergeTerminalChart.lengthQuery.eval_lt t 0)
  · have len : ss.length = nPairs c+1 := by
      rw [namedSteps_length _ _ _ (numericMergeCuts_length values)]
      have size := h.length_eq
      have total : (symBanks c).length = nPairs c+1 := by simp [symBanks]
      simpa only [values,encodedBanks,factorChildChain,factorExpandedBanks,List.length_map]
        using size.trans total
    have degree : ∀ st ∈ ss, Bank.degreeLE st.bank 12 :=
      namedSteps_degree 0 _ _ (chartBankDegree h old)
    have bounds := terminalChainCode_depth_bound ss degree
    rw [len,← terminalChainCode_encode] at bounds
    simpa only [encode,List.length_map,depth] using bounds

theorem ordinaryMergeTerminalChart_workspace :
    ∃ C, ∀ n, ordinaryMergeTerminalChart.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryMergeTerminalChart.workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule
