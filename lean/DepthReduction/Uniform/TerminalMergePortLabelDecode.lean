module

public import DepthReduction.Uniform.TerminalMergeLabelPrepRow
public import DepthReduction.Uniform.TerminalMergePortPrepDecode

/-! # Decode the simultaneous first port and label Hadamard clock -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem labelPrepSite_shape (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (j : Fin (nPairs s.chain * (activeNames s.chain).length)) :
    let E : Fin (nPairs s.chain) × Fin (activeNames s.chain).length ≃ Fin _ := finProdFinEquiv
    let J := (E.symm j).1
    let a := (activeDepthLayout s.chain).symm (E.symm j).2
    let f := labelPrepSiteGates s h rows order old inj
    f j = [] ∨ ∃ (b : ActiveY s.chain J) (_ : b.val = a) (label : ySide s.chain J b = .y0),
      f j = [.H (alignedPrepAmbient s h rows order old inj (.inr (labelHeadRes s.chain J b label)))] := by
  dsimp only
  let c := s.chain
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin _ := finProdFinEquiv
  let J := (E.symm j).1
  let a := (activeDepthLayout c).symm (E.symm j).2
  by_cases live : inPair c J.val a.val = true
  · let b : ActiveY c J := ⟨a,live⟩
    have place : labelPrepSiteGates s h rows order old inj j =
        if label : ySide c J b = .y0 then
          [.H (alignedPrepAmbient s h rows order old inj (.inr (labelHeadRes c J b label)))] else [] := by
      unfold labelPrepSiteGates
      exact dite_eq_left live
    by_cases label : ySide c J b = .y0
    · exact .inr ⟨b,rfl,label,place.trans (dite_eq_left label)⟩
    · exact .inl (place.trans (dite_eq_right label))
  · exact .inl (by unfold labelPrepSiteGates; exact dite_eq_right live)

private theorem labelPrepSite_gate (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (j : Fin (nPairs s.chain * (activeNames s.chain).length)) (g : Gate _)
    (mem : g ∈ labelPrepSiteGates s h rows order old inj j) :
    let E : Fin (nPairs s.chain) × Fin (activeNames s.chain).length ≃ Fin _ := finProdFinEquiv
    let J := (E.symm j).1
    let a := (activeDepthLayout s.chain).symm (E.symm j).2
    ∃ (b : ActiveY s.chain J) (_ : b.val = a) (label : ySide s.chain J b = .y0),
      g = .H (alignedPrepAmbient s h rows order old inj (.inr (labelHeadRes s.chain J b label))) := by
  dsimp only
  rcases labelPrepSite_shape s h rows order old inj j with empty | ⟨a,reg,label,gate⟩
  · rw [empty] at mem
    exact False.elim (List.not_mem_nil mem)
  · rw [gate] at mem
    exact ⟨a,reg,label,List.mem_singleton.mp mem⟩

private theorem portPrepFirst_endpoint (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (j : Fin (nPairs s.chain * (activeNames s.chain).length)) (g : Gate _)
    (mem : g ∈ portPrepFirstSiteGates s h rows old inj j) :
    ∃ (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (b : Bool),
      g = .H (endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a b))) := by
  let c := s.chain
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin _ := finProdFinEquiv
  let J := (E.symm j).1
  let a := (activeDepthLayout c).symm (E.symm j).2
  by_cases live : inPair c J.val a.val = true
  · let y : ActiveY c J := ⟨a,live⟩
    have shape : portPrepFirstSiteGates s h rows old inj j =
        (((pairData c J).portProg y).headD idle).gates.map
          (Gate.rename (placedTelPort s h rows old inj J y)) := by
      unfold portPrepFirstSiteGates
      exact dite_eq_left live
    rw [shape,portProg_first_gates] at mem
    split_ifs at mem
    · simp only [List.map_cons,List.map_nil,Gate.rename,placedTelPort_endpoints,List.mem_cons,List.mem_nil_iff,or_false] at mem
      exact mem.elim (fun equal => ⟨J,y,false,equal⟩) (fun equal => ⟨J,y,true,equal⟩)
    · simp only [List.map_cons,List.map_nil,Gate.rename,placedTelPort_endpoints,List.mem_singleton] at mem
      exact ⟨J,y,false,mem⟩
  · have empty : portPrepFirstSiteGates s h rows old inj j = [] := by
      unfold portPrepFirstSiteGates
      exact dite_eq_right live
    rw [empty] at mem
    exact False.elim (List.not_mem_nil mem)

theorem portLabelFirstRow_decodes (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let ports := (List.finRange _).flatMap (portPrepFirstSiteGates s h rows old inj)
    let labels := (List.finRange _).flatMap (labelPrepSiteGates s h rows order old inj)
    ∃ l : Layer (Fin N), l.gates = ports ++ labels ∧
      decodeClock N ((ports ++ labels).map GateCode.encode) = some l := by
  let c := s.chain
  let n := nPairs c * (activeNames c).length
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin n := finProdFinEquiv
  let f := labelPrepSiteGates s h rows order old inj
  let ports := (List.finRange _).flatMap (portPrepFirstSiteGates s h rows old inj)
  let labels := (List.finRange _).flatMap f
  let q := alignedPrepAmbient s h rows order old inj
  obtain ⟨portLayer,portExact,_⟩ := portPrepFirstRow_decodes s h rows old inj
  have inside (j : Fin n) : (f j).Pairwise (fun a b => Disjoint a.support b.support) := by
    rcases labelPrepSite_shape s h rows order old inj j with off | ⟨b,_,label,on⟩
    · rw [show f j = [] from off]
      exact .nil
    · rw [show f j = _ from on]
      exact List.pairwise_singleton _ _
  have separation (i j : Fin n) (diff : i ≠ j) (g g' : Gate _) (hg : g ∈ f i) (hg' : g' ∈ f j) :
      Disjoint g.support g'.support := by
    obtain ⟨a,ar,al,rfl⟩ := labelPrepSite_gate s h rows order old inj i g hg
    obtain ⟨b,br,bl,rfl⟩ := labelPrepSite_gate s h rows order old inj j g' hg'
    apply Finset.disjoint_singleton.mpr
    intro eq
    have res := Sum.inr.inj (q.injective eq)
    have code := congrArg (fun w : Res c => factorPositionCode old (.inr w)) res
    change Nat.pair 1 (Nat.pair (E.symm i).1.val (Nat.pair 4 (old a.val))) =
      Nat.pair 1 (Nat.pair (E.symm j).1.val (Nat.pair 4 (old b.val))) at code
    obtain ⟨pair,localCode⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp code).2
    have same := inj (Nat.pair_eq_pair.mp localCode).2
    have ranks := (activeDepthLayout c).symm.injective (ar.symm.trans (same.trans br))
    exact diff (E.symm.injective (Prod.ext (Fin.ext pair) ranks))
  have cross (g g' : Gate _) (hg : g ∈ ports) (hg' : g' ∈ labels) :
      Disjoint g.support g'.support := by
    obtain ⟨i,_,mi⟩ := List.mem_flatMap.mp hg
    obtain ⟨j,_,mj⟩ := List.mem_flatMap.mp hg'
    obtain ⟨J,a,work,rfl⟩ := portPrepFirst_endpoint s h rows old inj i g mi
    obtain ⟨b,_,label,rfl⟩ := labelPrepSite_gate s h rows order old inj j g' mj
    apply Finset.disjoint_singleton.mpr
    intro eq
    rw [← alignedPrepAmbient_endpoint s h rows order old inj J a work] at eq
    have res := Sum.inr.inj (q.injective eq)
    have code := congrArg (fun w : Res c => factorPositionCode old (.inr w)) res
    rw [endpointRes_code] at code
    change Nat.pair 1 (Nat.pair J.val (Nat.pair (if work then 2 else 1) (old a.val))) =
      Nat.pair 1 (Nat.pair (E.symm j).1.val (Nat.pair 4 (old b.val))) at code
    have impossible := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp code).2).2).1
    cases work <;> contradiction
  have labelOK : labels.Pairwise (fun a b => Disjoint a.support b.support) :=
    List.pairwise_flatMap.mpr ⟨fun j _ => inside j,(List.nodup_finRange n).imp fun {i j} diff g hg g' hg' =>
      separation i j diff g g' hg hg'⟩
  have portOK : ports.Pairwise (fun a b => Disjoint a.support b.support) := by
    rw [← show portLayer.gates = ports from portExact]
    exact portLayer.disjoint
  let l : Layer _ := ⟨ports ++ labels,List.pairwise_append.mpr ⟨portOK,labelOK,fun g hg g' hg' => cross g g' hg hg'⟩⟩
  exact ⟨l,rfl,decodeClock_encode l⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
