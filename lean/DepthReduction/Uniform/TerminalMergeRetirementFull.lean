module

public import DepthReduction.Uniform.TerminalMergeFirstRetirementNames
public import DepthReduction.Uniform.TerminalMergeSecondRetirementJoin

/-! # Exact retired-frame writer from an encoded ordinary source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalMergeBanks TerminalNameFlatten TerminalOrdinaryElimination SerializedSeedNames
  ShorProductExtensionPacking TerminalNamedCut

noncomputable section

private theorem retirementTargetSplit (c : ActiveChain) (J : Fin (nPairs c)) :
    (firstWriterTargets c J ++ secondWriterTagTargets c J .w1Z ++ secondWriterTagTargets c J .w2X).Perm
      (Finset.univ : Finset (ActiveRetirement c J)).toList := by
  have one (r : Ret) : (secondWriterTagTargets c J r).Nodup := Finset.nodup_toList _
  have first : (firstWriterTargets c J).Nodup := Finset.nodup_toList _
  have separate1 : (firstWriterTargets c J).Disjoint (secondWriterTagTargets c J .w1Z) := by
    rw [List.disjoint_left]
    intro x h g
    simp only [firstWriterTargets,secondWriterTagTargets,Finset.mem_toList,Finset.mem_filter,
      Finset.mem_univ,true_and] at h g
    rcases h with h | h <;> cases h.symm.trans g
  have separate2 : (firstWriterTargets c J ++ secondWriterTagTargets c J .w1Z).Disjoint
      (secondWriterTagTargets c J .w2X) := by
    rw [List.disjoint_left]
    intro x h g
    simp only [List.mem_append,firstWriterTargets,secondWriterTagTargets,Finset.mem_toList,
      Finset.mem_filter,Finset.mem_univ,true_and] at h g
    rcases h with (h | h) | h <;> cases h.symm.trans g
  have unique : (firstWriterTargets c J ++ secondWriterTagTargets c J .w1Z ++
      secondWriterTagTargets c J .w2X).Nodup :=
    List.nodup_append.mpr
      ⟨List.nodup_append.mpr ⟨first,one _,fun _ ha _ hb e => List.disjoint_left.mp separate1 ha (e.symm ▸ hb)⟩,
        one _,fun _ ha _ hb e => List.disjoint_left.mp separate2 ha (e.symm ▸ hb)⟩
  apply (List.perm_ext_iff_of_nodup unique (Finset.nodup_toList _)).2
  intro x
  simp only [List.mem_append,firstWriterTargets,secondWriterTagTargets,Finset.mem_toList,
    Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  cases x.val.1 <;> simp

theorem retirementWriters_perm (c : ActiveChain) (J : Fin (nPairs c)) :
    (firstRetirementWriter c J ++ secondRetirementWriter c J).Perm (retWriter c J) := by
  unfold firstRetirementWriter secondRetirementWriter retWriter Bank.sum
  rw [← List.flatMap_def,← List.flatMap_append,← List.append_assoc]
  exact (retirementTargetSplit c J).flatMap (fun x _ => .refl _)

def indexedFullRetirementBank (bound k : ℕ) : Transducer :=
  indexedTermAppend k (indexedFirstRetirementBank bound k) (indexedSecondRetirementBank bound k)

theorem indexedFullRetirementBank_writer (bound k : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : J.val < (t.length+2)^k)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (rightArity : ∀ a : (pairData c J).T2, (pairData c J).k2 a ≤ bound) :
    ∃ rows : Poly (Sym c), rows.Perm (retWriter c J) ∧
      indexedOutput k (indexedFullRetirementBank bound k) t J.val =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let first := firstRetirementSpec c J bound
  have firstPerm : first.Perm (firstRetirementWriter c J) :=
    (firstRetirementSpec_perm_reference c J bound leftArity).trans
      (firstRetirementReference_perm_filteredWriter c J)
  have firstOut := indexedFirstRetirementBank_output bound k c name inj cuts table hd hro J t raw fit
  obtain ⟨second,secondPerm,secondOut⟩ :=
    indexedSecondRetirementBank_writer bound k c name inj cuts table hd hro J t raw fit leftArity rightArity
  refine ⟨first++second,(firstPerm.append secondPerm).trans (retirementWriters_perm c J),?_⟩
  rw [indexedFullRetirementBank,List.map_append]
  exact indexedBankAppend_output _ _ _ _ _ fit _ _ firstOut secondOut

def ordinaryIndexedFullRetirementBank (k : ℕ) : Transducer :=
  indexedPrecompose k (indexedFullRetirementBank 12 k) ordinaryEliminatedRaw

theorem ordinaryIndexedFullRetirementBank_writer {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k : ℕ) (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p))))
    (room : J.val < ((encode p).bits.length+2)^k)
    (virtualRoom : J.val < ((ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)).length+2)^k) :
    let c := Elim.elimChain (orderedRelayChain p)
    ∃ rows : Poly (Sym c), rows.Perm (retWriter c J) ∧
      indexedOutput k (ordinaryIndexedFullRetirementBank k) (Input.ofList (encode p).bits) J.val =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => eliminatedName wireName a.val))))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let t := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  have frame : t = mergeTape (emittedEliminatedCuts p) (encodedBanks c name) :=
    ordinaryEliminatedRaw_output p ordinary
  simp only [ordinaryIndexedFullRetirementBank,indexedPrecompose_output _ _ _ _ _ _ room virtualRoom]
  exact indexedFullRetirementBank_writer 12 k c name
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective)
    (emittedEliminatedCuts p) (emittedEliminatedCuts_valid p ordinary) (orderedEliminated_isHD p ordinary)
    (orderedEliminated_noReadOnly p) J t frame virtualRoom (ordinaryFirstArityBound p ordinary J)
    (ordinarySecondArityBound p ordinary J)

end

end DepthReduction.Uniform.TerminalMergeSchedule
