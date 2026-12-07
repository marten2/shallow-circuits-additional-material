module

public import DepthReduction.Uniform.TerminalMergeBankRetireRegroup

/-! # Exact first-stage manuscript retirement banks from an ordinary source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge TerminalNameFlatten
  TerminalOrdinaryElimination TerminalMergeReceiver SerializedSeedNames

noncomputable def firstRetirementWriter (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Sym c) :=
  (firstWriterTargets c J).flatMap fun x => Bank.mul (retFrame c J x) (lit (.ret ⟨J,x⟩))

theorem ordinaryFirstRetirementBanks_writer {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    let name : Sym c → ℕ := symbolicName (fun a => eliminatedName wireName a.val)
    ∃ banks : List (Poly (Sym c)),
      List.Forall₂ List.Perm banks ((List.finRange (nPairs c)).map (firstRetirementWriter c)) ∧
      (ordinaryFirstRetirementBanks 12).output (Input.ofList (encode p).bits) =
        nestedNameTape (banks.map (List.map (List.map name))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let num : Sym c → ℕ := symbolicName (fun a => eliminatedName wireName a.val)
  let reference := (List.finRange (nPairs c)).map (firstRetirementReference c)
  let writer := (List.finRange (nPairs c)).map (firstRetirementWriter c)
  change ∃ banks : List (Poly (Sym c)), List.Forall₂ List.Perm banks writer ∧
    (ordinaryFirstRetirementBanks 12).output (Input.ofList (encode p).bits) =
      nestedNameTape (banks.map (List.map (List.map num)))
  obtain ⟨banks, order, exactTape⟩ := ordinaryFirstRetirementBanks_order p ordinary
  have relation : List.Forall₂ List.Perm banks reference := order
  refine ⟨banks,?_,exactTape⟩
  rw [List.forall₂_iff_get] at relation ⊢
  have size : reference.length = writer.length := by simp [reference,writer]
  refine ⟨relation.1.trans size,?_⟩
  intro i hb hw
  have hr := size.symm ▸ hw
  apply (relation.2 i hb hr).trans
  simp only [reference,writer,List.get_eq_getElem,List.getElem_map,List.getElem_finRange]
  exact firstRetirementReference_perm_filteredWriter c _

end DepthReduction.Uniform.TerminalMergeSchedule
