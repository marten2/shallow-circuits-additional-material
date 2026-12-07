module

public import DepthReduction.Uniform.TerminalMergePrepWriteAmbientMove
public import DepthReduction.Uniform.TerminalMergePrepWriteAmbientEmit

/-! # Decode the raw ambient writer and recover its actual pair action -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalOrigins TerminalInput
  TerminalCompose TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

def rawWriteOnAmbient (bound : ℕ) (oldWidth : Query) : Transducer :=
  prepWriteSandwichOnAmbient bound (rawExteriorBanks bound) oldWidth retiredWidthQuery
    (oldWidth.addLengths (rawExteriorFreshWidth bound))

/-- The factor witness is shared with the raw exterior parser. One decoded writer
acts on every ambient ket whose suffix is initially zero. -/
theorem rawWriteOnAmbient_exact (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (bounded : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (emitted : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let rows := factorExpandedBanks h
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let place := writePairAmbientPlace s h rows (factorExpandedBanks_perm h)
      (fun a => name a.val) (inj.comp Subtype.val_injective)
    ∃ P : Program (Fin N),
      read ((rawWriteOnAmbient bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name))).toList =
        some ⟨N,P⟩ ∧ depth P ≤ 13 ∧
      ∀ ξ : Ket (Fin N), (∀ word j, prepWritePrefix s h rows ≤ j.val → word j = true → ξ word = 0) →
        run P ξ = fun x => ξ (pairUFMove s.chain place x) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let N := (activeNames c).length + Fintype.card s.spectators.Wire + Fintype.card (Res c)
  let old := fun a : c.Register => name a.val
  let oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let banks := rawExteriorBanks bound
  let ambient := oldWidth.addLengths (rawExteriorFreshWidth bound)
  let n := prepWritePrefix s h rows
  have bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = factorPhysicalBanks.comp (rawMergedBanks bound) from rfl,Transducer.comp_output,emitted]
    exact factorPhysicalBanks_output old oldInj h
  have ambientExact : ambient.eval t 0 = N := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [oldExact,rawExteriorFreshWidth_eval bound c name inj cuts table hd hro bounded h bankExact]
  obtain ⟨cubic,numbered,perm,numbers,bytes,bankDepth,wide,mid⟩ := prepWriteNativeMiddleEmitter_output
    bound banks oldWidth retiredWidthQuery s name inj cuts table hd hro bounded h rows order bankExact oldExact
      (retiredWidthQuery_eval c name inj cuts table)
  let m := n+(bankSlots numbered).length
  have fits : m ≤ N := by
    change n+(bankSlots numbered).length = _ at wide
    rw [show m = n+(bankSlots numbered).length from rfl,wide,prepWriteRawWidth bound c name inj cuts table hd hro bounded cubic perm]
    exact prepWriteScratchFits s h rows order old oldInj cubic perm
  have third (term : List (Fin n)) (ht : term ∈ numbered) : term.length = 3 := by
    have mem : term.map Fin.val ∈ numbered.map (List.map Fin.val) := List.mem_map.mpr ⟨term,ht,rfl⟩
    rw [numbers] at mem
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp mem
    have size := congrArg List.length eq
    simpa only [List.length_map,actualPrepWriteBank_cubic _ _ (perm.mem_iff.mp hv)] using size.symm
  let targets := (numbered.map (List.map Fin.val)).map fun r => r[2]?.getD 0
  let gate := sortedBoundary (fun j : Fin m => decide (j.val ∈ targets))
  let P := [gate] ++ terminalBankProgram numbered ++ [gate]
  refine ⟨P.map (Layer.rename (Fin.castLEEmb fits)),?_,?_,?_⟩
  · exact prepWriteSandwichOnAmbient_readBank bound banks oldWidth retiredWidthQuery ambient t numbered
      ambientExact fits third bytes mid
  · have eq := congrArg (fun code : CircuitCode => code.clocks.length) (terminalBankCode_encode numbered)
    simp only [encode,List.length_map] at eq
    change (P.map _).length ≤ 13
    simp only [List.length_map,P,List.length_append,List.length_cons,List.length_nil]
    omega
  · intro ξ clean
    have pref : n ≤ N := (Nat.le_add_right n _).trans fits
    obtain ⟨ψ,rfl⟩ := writePrefix_factor pref ξ clean
    have out := numberedPrepWrite_ambient_move s h rows order old oldInj cubic numbered perm numbers fits ψ
    dsimp only at out
    rw [writePrefixEmbedding_eq_cast] at out
    exact out

end

end DepthReduction.Uniform.TerminalMergeReceiver
