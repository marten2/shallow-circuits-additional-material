module

public import DepthReduction.Uniform.TerminalMergePortPrepLaterRow

/-! # Decode the parallel teleportation-port clocks on the aligned layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Distinct source sites have disjoint placed ports, including shared
pre-hop wires and any physically allocated unused heads. -/
theorem placedAlignedTelPort_site (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    {J K : Fin (nPairs s.chain)} {a : ActiveY s.chain J} {b : ActiveY s.chain K}
    {u : (pairData s.chain J).PortW a} {v : (pairData s.chain K).PortW b}
    (eq : placedAlignedTelPort s h rows order old inj J a u =
      placedAlignedTelPort s h rows order old inj K b v) : J = K ∧ a.val = b.val := by
  let c := s.chain
  let P := pairData c J
  let Q := pairData c K
  change alignedPrepAmbient s h rows order old inj (.inr (pairPlace c ⟨J,P.telPlace ⟨.inl a,u⟩⟩)) =
    alignedPrepAmbient s h rows order old inj (.inr (pairPlace c ⟨K,Q.telPlace ⟨.inl b,v⟩⟩)) at eq
  have identified := (pairPlace c).injective (Sum.inr.inj ((alignedPrepAmbient s h rows order old inj).injective eq))
  have pairs := congrArg Sigma.fst identified
  cases pairs
  have inner := P.telPlace.injective (eq_of_heq (Sigma.mk.inj_iff.mp identified).2)
  exact ⟨rfl,congrArg Subtype.val (Sum.inl.inj (congrArg Sigma.fst inner))⟩

theorem portPrepLaterRow_decodes (clock : Fin 4) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let gates := (List.finRange _).flatMap (portPrepLaterSiteGates clock s h rows order old inj)
    ∃ l : Layer (Fin N), l.gates = gates ∧ decodeClock N (gates.map GateCode.encode) = some l := by
  let c := s.chain
  let n := nPairs c * (activeNames c).length
  let f := portPrepLaterSiteGates clock s h rows order old inj
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin n := finProdFinEquiv
  let localLayer (J : Fin (nPairs c)) (a : ActiveY c J) :=
    (((pairData c J).portProg a)[clock.val+1]?.getD idle)
  have shape (j : Fin n) : f j = [] ∨
      ∃ (a : ActiveY c (E.symm j).1), a.val = (activeDepthLayout c).symm (E.symm j).2 ∧
        f j = ((localLayer (E.symm j).1 a).rename (placedAlignedTelPort s h rows order old inj (E.symm j).1 a)).gates := by
    let J := (E.symm j).1
    let a := (activeDepthLayout c).symm (E.symm j).2
    by_cases active : inPair c J.val a.val = true
    · refine Or.inr ⟨⟨a,active⟩,rfl,?_⟩
      unfold f portPrepLaterSiteGates
      exact dite_eq_left active
    · exact Or.inl (by unfold f portPrepLaterSiteGates; exact dite_eq_right active)
  have inner (j : Fin n) : (f j).Pairwise (fun a b => Disjoint a.support b.support) := by
    rcases shape j with empty | ⟨a,_,full⟩
    · rw [empty]
      exact .nil
    · rw [full]
      exact ((localLayer (E.symm j).1 a).rename _).disjoint
  have cross (j k : Fin n) (different : j ≠ k) (g g' : Gate _) (hg : g ∈ f j) (hg' : g' ∈ f k) :
      Disjoint g.support g'.support := by
    rcases shape j with empty | ⟨a,ar,ja⟩
    · rw [empty] at hg
      exact False.elim (List.not_mem_nil hg)
    rcases shape k with empty | ⟨b,br,kb⟩
    · rw [empty] at hg'
      exact False.elim (List.not_mem_nil hg')
    rw [ja] at hg
    rw [kb] at hg'
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg'
    simp only [Gate.support_rename,Finset.disjoint_left,Finset.mem_map]
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,eq⟩
    obtain ⟨same,wire⟩ := placedAlignedTelPort_site s h rows order old inj eq.symm
    have ranks := (activeDepthLayout c).symm.injective (ar.symm.trans (wire.trans br))
    exact different (E.symm.injective (Prod.ext same ranks))
  let l : Layer _ := ⟨(List.finRange n).flatMap f, List.pairwise_flatMap.mpr
    ⟨fun i _ => inner i,(List.nodup_finRange n).imp fun {i j} different g hg g' hg' => cross i j different g g' hg hg'⟩⟩
  exact ⟨l,rfl,decodeClock_encode l⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
