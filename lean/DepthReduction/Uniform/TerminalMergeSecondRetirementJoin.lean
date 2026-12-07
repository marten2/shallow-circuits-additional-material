module

public import DepthReduction.Uniform.TerminalMergeSecondWriterRegroup
public import DepthReduction.Uniform.TerminalOrdinaryRetirementWriter

/-! # Emit both second-stage retirement tags from their source pair -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalMergeBanks TerminalNameFlatten TerminalOrdinaryElimination SerializedSeedNames
  ShorProductExtensionPacking TerminalNamedCut

noncomputable section

def secondRetirementWriter (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Sym c) :=
  ((secondWriterTagTargets c J .w1Z) ++ (secondWriterTagTargets c J .w2X)).flatMap fun x =>
    Bank.mul (retFrame c J x) (lit (.ret ⟨J,x⟩))

theorem indexedSecondRetirementTag_writer (bound k : ℕ) (tag : Ret)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : J.val < (t.length+2)^k)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (rightArity : ∀ a : (pairData c J).T2, (pairData c J).k2 a ≤ bound)
    (second : tag = .w1Z ∨ tag = .w2X) :
    ∃ rows : Poly (Sym c),
      rows.Perm ((secondWriterTagTargets c J tag).flatMap fun x =>
        Bank.mul (retFrame c J x) (lit (.ret ⟨J,x⟩))) ∧
      indexedOutput k (indexedSecondRetirementTag bound k tag) t J.val =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  obtain ⟨rows,perm,out⟩ := indexedSecondRetirementTag_output bound k tag c name inj cuts table hd hro
    J t raw fit leftArity
  exact ⟨rows,perm.trans (secondRawRetirement_perm_filteredWriter c J tag bound rightArity second),out⟩

def indexedSecondRetirementBank (bound k : ℕ) : Transducer :=
  indexedTermAppend k (indexedSecondRetirementTag bound k .w1Z) (indexedSecondRetirementTag bound k .w2X)

theorem indexedSecondRetirementBank_writer (bound k : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : J.val < (t.length+2)^k)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (rightArity : ∀ a : (pairData c J).T2, (pairData c J).k2 a ≤ bound) :
    ∃ rows : Poly (Sym c), rows.Perm (secondRetirementWriter c J) ∧
      indexedOutput k (indexedSecondRetirementBank bound k) t J.val =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  obtain ⟨xs,xOrder,xOut⟩ := indexedSecondRetirementTag_writer bound k .w1Z c name inj cuts table hd hro
    J t raw fit leftArity rightArity (Or.inl rfl)
  obtain ⟨ys,yOrder,yOut⟩ := indexedSecondRetirementTag_writer bound k .w2X c name inj cuts table hd hro
    J t raw fit leftArity rightArity (Or.inr rfl)
  refine ⟨xs ++ ys,?_,?_⟩
  · rw [secondRetirementWriter,List.flatMap_append]
    exact xOrder.append yOrder
  · rw [indexedSecondRetirementBank,List.map_append]
    exact indexedBankAppend_output _ _ _ _ _ fit _ _ xOut yOut

theorem ordinarySecondArityBound {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p)))) :
    let c := Elim.elimChain (orderedRelayChain p)
    ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ 12 := by
  dsimp only
  let c := Elim.elimChain (orderedRelayChain p)
  intro m
  let term := (pairData c J).D2.get m.val
  have termMem : term ∈ (pairData c J).D2 := List.get_mem _ _
  have retained : term.map (fun a => a.val.val) ∈ bankAt c (2*J.val+1) := by
    rw [← pairData_D2 (c := c) (orderedEliminated_isHD p ordinary) (orderedEliminated_noReadOnly p) J.val]
    exact List.mem_map_of_mem termMem
  have deg := ordinaryEliminated_term_arity p ordinary _ (bankAt_mem retained) _ retained
  change term.length ≤ 12
  calc
    term.length = (term.map (fun a => a.val.val)).length := (List.length_map _).symm
    _ ≤ 12 := deg

def ordinaryIndexedSecondRetirementBank (k : ℕ) : Transducer :=
  indexedPrecompose k (indexedSecondRetirementBank 12 k) ordinaryEliminatedRaw

theorem ordinaryIndexedSecondRetirementBank_writer {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k : ℕ) (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p))))
    (room : J.val < ((encode p).bits.length+2)^k)
    (virtualRoom : J.val < ((ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)).length+2)^k) :
    let c := Elim.elimChain (orderedRelayChain p)
    ∃ rows : Poly (Sym c), rows.Perm (secondRetirementWriter c J) ∧
      indexedOutput k (ordinaryIndexedSecondRetirementBank k) (Input.ofList (encode p).bits) J.val =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => eliminatedName wireName a.val))))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let t := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  have frame : t = mergeTape (emittedEliminatedCuts p) (encodedBanks c name) :=
    ordinaryEliminatedRaw_output p ordinary
  simp only [ordinaryIndexedSecondRetirementBank,indexedPrecompose_output _ _ _ _ _ _ room virtualRoom]
  exact indexedSecondRetirementBank_writer 12 k c name
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective)
    (emittedEliminatedCuts p) (emittedEliminatedCuts_valid p ordinary) (orderedEliminated_isHD p ordinary)
    (orderedEliminated_noReadOnly p) J t frame virtualRoom (ordinaryFirstArityBound p ordinary J)
    (ordinarySecondArityBound p ordinary J)

end

end DepthReduction.Uniform.TerminalMergeSchedule
