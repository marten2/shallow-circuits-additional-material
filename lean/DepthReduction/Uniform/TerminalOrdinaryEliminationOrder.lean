module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationRead

/-! # Read-only elimination in emitted source order

The ordinary byte emitter orders its monomials by its checked
schedule. Private copy names use that precise order. Only wire support
and cut membership are transferred from the manuscript ordering.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode Manuscript TerminalNameFlatten TerminalSourceOrdinaryFrame
  TerminalSourceNamedFrame TerminalSeedSerialize SerializedSeedNames TerminalMergeReceiver TerminalMergeRecords

@[reducible] noncomputable def orderedRelayChain {n : ℕ} (p : Program (Fin n)) : ActiveChain where
  Name := Seed.Wire n
  banks := tapeRelayBanks p
  cut := (relayChain (ofOrdinary p)).cut

theorem orderedRelay_wires {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (orderedRelayChain p).wires = (relayChain (ofOrdinary p)).wires := by
  change ((tapeRelayBanks p).flatMap List.flatten).toFinset =
    (((relayChain (ofOrdinary p)).banks : List (Bank.Poly (Seed.Wire n))).flatMap List.flatten).toFinset
  ext a
  constructor
  · intro ha
    exact List.mem_toFinset.mpr ((supportPerm (tapeRelayBanks_perm p ordinary)).mem_iff.mp
      (List.mem_toFinset.mp ha))
  · intro ha
    exact List.mem_toFinset.mpr ((supportPerm (tapeRelayBanks_perm p ordinary)).mem_iff.mpr
      (List.mem_toFinset.mp ha))

theorem orderedRelay_isHD {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    IsHD (orderedRelayChain p) := by
  let c := relayChain (ofOrdinary p)
  have h : IsHD c := relayChain_isHD (ofOrdinary p)
  have order : List.Forall₂ List.Perm (orderedRelayChain p).banks c.banks :=
    tapeRelayBanks_perm p ordinary
  have same := List.forall₂_iff_get.mp order
  refine ⟨h.unique,?_,?_⟩
  · intro a b cut
    rw [same.1]
    exact h.inRange a b cut
  · intro j row rowEq term mem a occurs b cut
    have jFit : j < (orderedRelayChain p).banks.length := (List.getElem?_eq_some_iff.mp rowEq).1
    have oldFit : j < c.banks.length := same.1 ▸ jFit
    let banks : List (Bank.Poly (Seed.Wire n)) := c.banks
    have rows := same.2 j jFit oldFit
    rw [List.getElem?_eq_getElem jFit,Option.some.injEq] at rowEq
    change (tapeRelayBanks p)[j]'jFit = row at rowEq
    change ((tapeRelayBanks p)[j]'jFit).Perm (banks[j]'oldFit) at rows
    have inside : term ∈ (tapeRelayBanks p)[j]'jFit := rowEq.symm ▸ mem
    exact h.local' j _ (List.getElem?_eq_getElem oldFit) term (rows.mem_iff.mp inside) a occurs b cut

theorem orderedEliminated_isHD {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    IsHD (Elim.elimChain (orderedRelayChain p)) :=
  Elim.elim_isHD (orderedRelay_isHD p ordinary)

theorem orderedEliminated_noReadOnly {n : ℕ} (p : Program (Fin n)) :
    NoReadOnly (Elim.elimChain (orderedRelayChain p)) :=
  Elim.elim_noReadOnly

/-- The recovered name uses the actual ordered site, including for a
read-only wire that occurs in more than one monomial. -/
theorem eliminatedLiteralQuery_ordered {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (v : OccurrenceGraph.Site (orderedRelayChain p).banks)
    (a : {a // a ∈ OccurrenceGraph.term (orderedRelayChain p).banks v})
    (wire bank mono : Query) (i : ℕ)
    (wVal : wire.eval (Input.ofList (encode p).bits) i = wireName a.val)
    (bVal : bank.eval (Input.ofList (encode p).bits) i = v.1.val)
    (mVal : mono.eval (Input.ofList (encode p).bits) i = v.2.val) :
    (eliminatedLiteralQuery wire bank mono).eval (Input.ofList (encode p).bits) i =
      eliminatedName wireName (Elim.lit (orderedRelayChain p) v a) := by
  classical
  let t := Input.ofList (encode p).bits
  change wire.eval t i = _ at wVal
  change bank.eval t i = _ at bVal
  change mono.eval t i = _ at mVal
  let key := eqQuery (.reindex ordinaryAnyCut wire) (smallQuery 0)
  have test : key.eval t i = (decide (Elim.ReadOnly (orderedRelayChain p) a.val)).toNat := by
    rw [show key = eqQuery (.reindex ordinaryAnyCut wire) (smallQuery 0) from rfl,
      eqQuery_eval,smallQuery_eval]
    change (decide (ordinaryAnyCut.eval t (wire.eval t i) = 0)).toNat = _
    rw [wVal]
    have mem : a.val ∈ (relayChain (ofOrdinary p)).wires := by
      rw [← orderedRelay_wires p ordinary]
      exact Elim.wire_of_term a.property
    have same : ordinaryAnyCut.eval t (wireName a.val) = 0 ↔
        Elim.ReadOnly (orderedRelayChain p) a.val :=
      ordinaryAnyCut_eval p ordinary ⟨a.val,mem⟩
    exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using same))
  have fit : key.eval t i ≤ 1 := test ▸ Bool.toNat_le _
  change (chooseQuery key _ _).eval t i = _
  rw [chooseQuery_eval _ _ _ _ _ fit,test]
  by_cases h : Elim.ReadOnly (orderedRelayChain p) a.val
  · rw [Elim.lit,dite_eq_left h]
    simp only [h,decide_true,Bool.toNat_true,ite_true,
      eliminatedName,pairQuery_eval,smallQuery_eval,wVal,bVal,mVal,monoName,siteMono]
  · rw [Elim.lit,dite_eq_right h]
    simp only [h,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false,
      eliminatedName,pairQuery_eval,smallQuery_eval,wVal]

noncomputable def orderedEliminatedBanks {n : ℕ} (p : Program (Fin n)) : NamedBanks :=
  (Elim.elimBanks (orderedRelayChain p)).map (List.map (List.map (eliminatedName wireName)))

theorem orderedEliminatedBanks_length {n : ℕ} (p : Program (Fin n)) :
    (orderedEliminatedBanks p).length = p.length+1 := by
  simp only [orderedEliminatedBanks,List.length_map,Elim.elimBanks,List.length_ofFn,
    orderedRelayChain,tapeRelayBanks_length]

theorem eliminatedBank_length {n : ℕ} (p : Program (Fin n))
    (b : Fin (tapeRelayBanks p).length) :
    ((orderedEliminatedBanks p)[b.val]'(by
      rw [orderedEliminatedBanks_length,← tapeRelayBanks_length p]; exact b.isLt)).length =
      ((tapeRelayBanks p).get b).length := by
  simp only [orderedEliminatedBanks,List.getElem_map,Elim.elimBanks,List.getElem_ofFn,
    List.length_ofFn,List.length_map,orderedRelayChain,List.get_eq_getElem]

theorem orderedEliminatedBanks_at {n : ℕ} (p : Program (Fin n))
    (v : OccurrenceGraph.Site (orderedRelayChain p).banks) :
    ((orderedEliminatedBanks p)[v.1.val]'(by
      rw [orderedEliminatedBanks_length,← tapeRelayBanks_length p]; exact v.1.isLt))[v.2.val]'(by
        rw [eliminatedBank_length p v.1]; exact v.2.isLt) =
      (Elim.newTerm (orderedRelayChain p) v).map (eliminatedName wireName) := by
  simp only [orderedEliminatedBanks,List.getElem_map,Elim.elimBanks,List.getElem_ofFn,Fin.eta]

theorem bankCoordinate_equality {n : ℕ} (p : Program (Fin n)) (v : OccurrenceGraph.Site (orderedRelayChain p).banks) :
    ((numericSeedBanks (tapeRelayBanks p))[v.1.val]'(by
      simp only [numericSeedBanks,List.length_map]; exact v.1.isLt))[v.2.val]'(by
        simp only [numericSeedBanks,List.getElem_map,List.length_map]; exact v.2.isLt) =
      (OccurrenceGraph.term (orderedRelayChain p).banks v).map wireName := by
  simp only [numericSeedBanks,OccurrenceGraph.term,List.getElem_map,List.get_eq_getElem,orderedRelayChain]

end DepthReduction.Uniform.TerminalOrdinaryElimination
