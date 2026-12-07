module

public import DepthReduction.Uniform.TerminalMergeBankFirstOrder

/-! # Base-arm coverage for the actual ordinary source

The ordinary seed arity cap is preserved by read-only elimination
and by the first member of each merged pair. It therefore suffices
to use the fixed bound twelve for the entire base-arm serializer.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge Pair PairData TerminalNameFlatten
  TerminalSourceOrdinaryFrame TerminalSourceNamedFrame TerminalMergeReceiver TerminalOrdinaryElimination
  SerializedSeedNames ShorProductExtensionPacking

noncomputable section

def baseReference (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) : Poly (Sym c) := by
  classical
  exact ((Finset.univ : Finset (BaseDescriptor (pairData c J))).filter
    (fun x => Popout.oddBit ((pairData c J).k1_pos x.1) x.2.2.2 = false)).toList.filterMap
      (emitBaseDescriptor c J r)

theorem baseBankSpec_perm_reference (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ)
    (arity : ∀ m : (pairData c J).T1, (pairData c J).k1 m ≤ bound) :
    (baseBankSpec c J r bound).Perm (baseReference c J r) := by
  classical
  have same : (Finset.univ.filter (baseDescriptorAdmitted (P := pairData c J) bound)) =
      (Finset.univ.filter (fun x : BaseDescriptor (pairData c J) =>
        Popout.oddBit ((pairData c J).k1_pos x.1) x.2.2.2 = false)) := by
    ext x
    simp [baseDescriptorAdmitted,arity]
  have chart := baseBankSpec_perm_chart c J r bound
  unfold baseDescriptorChart at chart
  rw [same] at chart
  exact chart

theorem ordinaryEliminated_term_arity {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (bank : Poly (Elim.EName (orderedRelayChain p)))
    (mem : bank ∈ (Elim.elimChain (orderedRelayChain p)).banks)
    (term : List (Elim.EName (orderedRelayChain p))) (member : term ∈ bank) :
    term.length ≤ 12 := by
  let c := orderedRelayChain p
  obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp mem
  have row : (Elim.elimBanks c)[b]? = some bank := hb
  obtain ⟨fit,rfl⟩ := Elim.elimBanks_getElem? row
  rw [List.mem_ofFn'] at member
  obtain ⟨i,rfl⟩ := member
  let v : OccurrenceGraph.Site c.banks := ⟨⟨b,fit⟩,i⟩
  let banks := numericSeedBanks (tapeRelayBanks p)
  have bFit : b < banks.length := by
    simpa only [banks,numericSeedBanks,List.length_map] using fit
  have iFit : i.val < banks[b].length := by
    simpa only [banks,numericSeedBanks,List.getElem_map,List.length_map,List.get_eq_getElem,
      orderedRelayChain,c] using i.isLt
  have degree := tapeRelayBanks_degree p ordinary _ (List.getElem_mem bFit) _ (List.getElem_mem iFit)
  rw [bankCoordinate_equality p v,List.length_map] at degree
  rw [Elim.length_newTerm]
  exact degree

theorem ordinaryFirstArityBound {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p)))) :
    let c := Elim.elimChain (orderedRelayChain p)
    ∀ m : (pairData c J).T1, (pairData c J).k1 m ≤ 12 := by
  dsimp only
  let c := Elim.elimChain (orderedRelayChain p)
  intro m
  let term := (pairData c J).D1.get m.val
  have termMem : term ∈ (pairData c J).D1 := List.get_mem _ _
  have retained : term.map (fun a => a.val.val) ∈ bankAt c (2*J.val) := by
    rw [← pairData_D1 (c := c) (orderedEliminated_isHD p ordinary) (orderedEliminated_noReadOnly p) J.val]
    exact List.mem_map_of_mem termMem
  have deg := ordinaryEliminated_term_arity p ordinary _ (bankAt_mem retained) _ retained
  change term.length ≤ 12
  calc
    term.length = (term.map (fun a => a.val.val)).length := (List.length_map _).symm
    _ ≤ 12 := deg

theorem ordinaryFirstBaseArm_full {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k : ℕ) (r : Ret) (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p))))
    (room : J.val < ((encode p).bits.length+2)^k)
    (virtualRoom : J.val < ((ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)).length+2)^k) :
    let c := Elim.elimChain (orderedRelayChain p)
    let num : Sym c → ℕ := symbolicName (fun a => eliminatedName wireName a.val)
    ∃ emitted : Poly (Sym c), emitted.Perm (baseReference c J r) ∧
      indexedOutput k (ordinaryIndexedFirstRetirementArm 12 k r false)
        (Input.ofList (encode p).bits) J.val = Input.ofList (putBank (emitted.map (List.map num))) := by
  refine ⟨baseBankSpec _ J r 12, baseBankSpec_perm_reference _ J r 12
    (ordinaryFirstArityBound p ordinary J),?_⟩
  exact ordinaryIndexedFirstRetirementArm_output p ordinary 12 k r false J room virtualRoom

end

end DepthReduction.Uniform.TerminalMergeSchedule
