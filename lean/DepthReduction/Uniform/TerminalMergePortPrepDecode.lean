module

public import DepthReduction.Uniform.TerminalMergePortPrepRow

/-! # Exact decoding of the parallel port-preparation row -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem portResources_distinct {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old)
    {J K : Fin (nPairs c)} {a : ActiveY c J} {b : ActiveY c K} {u v : Bool}
    (eq : endpointRes c J a u = endpointRes c K b v) : J = K ∧ a.val = b.val ∧ u = v := by
  have codes := congrArg (fun w : Res c => factorPositionCode old (.inr w)) eq
  rw [endpointRes_code,endpointRes_code] at codes
  obtain ⟨pair,localCode⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp codes).2
  obtain ⟨side,data⟩ := Nat.pair_eq_pair.mp localCode
  refine ⟨Fin.ext pair,inj data,?_⟩
  cases u <;> cases v <;> simp_all

set_option maxHeartbeats 900000 in
theorem portPrepFirstRow_decodes (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let gates := (List.finRange _).flatMap (portPrepFirstSiteGates s h rows old inj)
    ∃ l : Layer (Fin N), l.gates = gates ∧ decodeClock N (gates.map GateCode.encode) = some l := by
  let c := s.chain
  let n := nPairs c * (activeNames c).length
  let f := portPrepFirstSiteGates s h rows old inj
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin n := finProdFinEquiv
  let q := endpointAmbient s h rows old inj
  let target (J : Fin (nPairs c)) (a : ActiveY c J) (b : Bool) :=
    q (.inr (endpointRes c J a b))
  have siteShape (j : Fin n) : f j = [] ∨
      ∃ (a : ActiveY c (E.symm j).1), a.val = (activeDepthLayout c).symm (E.symm j).2 ∧
        f j = (if ySide c (E.symm j).1 a = .y1 then
          [.H (target (E.symm j).1 a false), .H (target (E.symm j).1 a true)]
          else [.H (target (E.symm j).1 a false)]) := by
    let J := (E.symm j).1
    let a := (activeDepthLayout c).symm (E.symm j).2
    by_cases active : inPair c J.val a.val = true
    · let b : ActiveY c J := ⟨a,active⟩
      refine Or.inr ⟨b,rfl,?_⟩
      have atSite : f j = (((pairData c J).portProg b).headD idle).gates.map
          (Gate.rename (placedTelPort s h rows old inj J b)) := by
        unfold f portPrepFirstSiteGates
        exact dite_eq_left active
      rw [atSite,portProg_first_gates]
      by_cases sh : ySide c J b = .y1
      · rw [ite_eq_left (show (pairData c J).side b = .y1 from sh),ite_eq_left sh]
        simp only [List.map_cons,List.map_nil,Gate.rename,placedTelPort_endpoints]
        rfl
      · rw [ite_eq_right (show (pairData c J).side b ≠ .y1 from sh),ite_eq_right sh]
        simp only [List.map_cons,List.map_nil,Gate.rename,placedTelPort_endpoints]
        rfl
    · exact Or.inl (by unfold f portPrepFirstSiteGates; exact dite_eq_right active)
  have coordinate (j : Fin n) (g : Gate _) (hg : g ∈ f j) :
      ∃ (a : ActiveY c (E.symm j).1), a.val = (activeDepthLayout c).symm (E.symm j).2 ∧
        ∃ b : Bool, g = .H (target (E.symm j).1 a b) := by
    rcases siteShape j with empty | ⟨a,ha,shape⟩
    · rw [empty] at hg
      exact False.elim (List.not_mem_nil hg)
    · refine ⟨a,ha,?_⟩
      rw [shape] at hg
      split_ifs at hg
      · rcases List.mem_cons.mp hg with first | second
        · exact ⟨false,first⟩
        · exact ⟨true,List.mem_singleton.mp second⟩
      · exact ⟨false,List.mem_singleton.mp hg⟩
  have distinct (j : Fin n) : (f j).Pairwise (fun a b => Disjoint a.support b.support) := by
    rcases siteShape j with empty | ⟨a,_,shape⟩
    · rw [empty]
      exact .nil
    · rw [shape]
      split_ifs
      · have diff : target (E.symm j).1 a false ≠ target (E.symm j).1 a true := by
          intro eq
          have same := Sum.inr.inj (q.injective eq)
          exact Bool.false_ne_true (portResources_distinct old inj same).2.2
        exact List.pairwise_pair.mpr (Finset.disjoint_singleton.mpr diff)
      · exact List.pairwise_singleton _ _
  have disjoint (ls : List (Fin n)) (nodup : ls.Nodup) :
      (ls.flatMap f).Pairwise (fun a b => Disjoint a.support b.support) := by
    induction ls with
    | nil => exact .nil
    | cons j rest ih =>
      obtain ⟨missing,tail⟩ := List.nodup_cons.mp nodup
      rw [List.flatMap_cons,List.pairwise_append]
      refine ⟨distinct j,ih tail,?_⟩
      intro g gmem b bmem
      obtain ⟨k,kmem,member⟩ := List.mem_flatMap.mp bmem
      obtain ⟨a,aVal,u,rfl⟩ := coordinate j g gmem
      obtain ⟨v,vVal,w,rfl⟩ := coordinate k b member
      apply Finset.disjoint_singleton.mpr
      intro eq
      obtain ⟨pairs,wires,_⟩ := portResources_distinct old inj (Sum.inr.inj (q.injective eq))
      have ranks : (E.symm j).2 = (E.symm k).2 :=
        (activeDepthLayout c).symm.injective (aVal.symm.trans (wires.trans vVal))
      have equal : j = k := E.symm.injective (Prod.ext pairs ranks)
      exact missing (equal.symm ▸ kmem)
  let l : Layer _ := ⟨(List.finRange n).flatMap f,disjoint _ (List.nodup_finRange _)⟩
  exact ⟨l,rfl,decodeClock_encode l⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
