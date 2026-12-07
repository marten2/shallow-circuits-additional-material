module

public import DepthReduction.Uniform.TerminalMergeGraphDiagonal
public import DepthReduction.Uniform.TerminalMergePrepFamilySerial
public import DepthReduction.Uniform.TerminalMergePrepCopyAction

/-! # The physical graph stage agrees with the parallel manuscript stage -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain Manuscript Merge Manuscript.Pair PairData

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
attribute [local instance] graphPortDecidableEq Merge.decRes

local instance (priority := 1200) (k : ℕ) : Fintype (CatalystSplitting.Subsets k) :=
  Subtype.fintype Finset.Nonempty

/-- Place all pair graph stages in the ambient chart. -/
def manuscriptGraphFamily {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) : Program (Fin n) :=
  FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire) ((pairPlace c).trans place)
    (List.finRange (nPairs c)) (List.nodup_finRange _) (fun J => (pairData c J).cQ0Prog)

private theorem lidNodup {n : ℕ} (l : Layer (Fin n)) : l.gates.Nodup := by
  refine l.disjoint.imp ?_
  intro g h d same
  subst h
  have contra := Finset.disjoint_left.mp d
  cases g with
  | H w => exact contra (a := w) (by simp [Gate.support]) (by simp [Gate.support])
  | S w => exact contra (a := w) (by simp [Gate.support]) (by simp [Gate.support])
  | T w => exact contra (a := w) (by simp [Gate.support]) (by simp [Gate.support])
  | cnot c w h => exact contra (a := c) (by simp [Gate.support]) (by simp [Gate.support])
  | fanout c w h => exact contra (a := c) (by simp [Gate.support]) (by simp [Gate.support])

private theorem hOdd_mem (P : PairData) (g : Gate P.PWire) :
    g ∈ copyClockGates P.hOddProg 0 ↔ ∃ r : P.Res, P.oddCat r.val = true ∧ Gate.H (.inl r) = g := by
  classical
  simp only [PairData.hOddProg,copyClockGates,List.getElem?_cons_zero,Option.getD_some,TerminalChain.boundary]
  constructor
  · intro hg
    obtain ⟨z,ok,rfl⟩ := List.mem_map.mp hg
    have test := (Finset.mem_filter.mp (Finset.mem_toList.mp ok)).2
    cases z with
    | inl r => exact ⟨r,test,rfl⟩
    | inr w => cases test
  · rintro ⟨r,hr,rfl⟩
    exact List.mem_map.mpr ⟨.inl r,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩),rfl⟩

private theorem manuscriptGraphOdd_action {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap)
    (ψ : Ket (Fin n)) :
    run [physicalGraphOdd old inj place cap] ψ =
      run (FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire)
        ((pairPlace c).trans place) (List.finRange (nPairs c)) (List.nodup_finRange _)
        (fun J => (pairData c J).hOddProg)) ψ := by
  classical
  let W := fun J : Fin (nPairs c) => (pairData c J).PWire
  let f := (pairPlace c).trans place
  let js := List.finRange (nPairs c)
  let nd := List.nodup_finRange (nPairs c)
  let odd := fun J : Fin (nPairs c) => (pairData c J).hOddProg
  let localP := FamilyPreparation.program W f js nd odd
  let l := physicalGraphOdd old inj place cap
  let b := ((localP[0]?).getD idle)
  have length : localP.length ≤ 1 :=
    FamilyPreparation.program_depth W f js nd odd 1 (fun _ _ => le_rfl)
  have atZero : b.gates =
      js.flatMap fun i => (copyClockGates (odd i) 0).map (Gate.rename (Pair.member W f i)) :=
    copyClockGates_placedFamily W f js nd odd 0
  have inLocal (g : Gate (Fin n)) : g ∈ b.gates ↔
      ∃ (q : Res c), graphOddMask q = true ∧ Gate.H (place q) = g := by
    rw [atZero]
    constructor
    · intro hg
      obtain ⟨J,_,mem⟩ := List.mem_flatMap.mp hg
      obtain ⟨k,inside,rfl⟩ := List.mem_map.mp mem
      obtain ⟨r,test,rfl⟩ := (hOdd_mem (pairData c J) k).mp inside
      exact ⟨.inl ⟨J,r⟩,test,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      rcases q with ⟨J,r⟩ | q
      · apply List.mem_flatMap.mpr
        exact ⟨J,List.mem_finRange J,List.mem_map.mpr ⟨Gate.H (.inl r),
          (hOdd_mem (pairData c J) _).mpr ⟨r,hq,rfl⟩,rfl⟩⟩
      · cases hq
  have inPhysical (g : Gate (Fin n)) : g ∈ l.gates ↔
      ∃ (q : Res c), graphOddMask q = true ∧ Gate.H (place q) = g := by
    change g ∈ (graphEdgesInKeyOrder old cap).map (fun p => Gate.H (place (.inl (graphControlHead true p)))) ↔ _
    simp only [List.mem_map,graphOddMask_iff,graphEdgesInKeyOrder_mem old inj]
    constructor
    · rintro ⟨p,_,rfl⟩
      exact ⟨_,⟨p,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,covers p,rfl⟩
  apply copyClockGates_run [l] localP length _ ψ
  intro i
  have fit : i.val < 1 := i.isLt
  have hi : i = ⟨0,by simp⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fit))
  subst i
  change l.gates.Perm b.gates
  exact (List.perm_ext_iff_of_nodup (lidNodup l) (lidNodup b)).mpr fun g =>
    (inPhysical g).trans (inLocal g).symm

private def localGraphPhase (P : PairData) (y : P.PWire → Bool) : ℂ :=
  ∏ p : P.QEdge, Slots.phase ((y (.inr (P.graphEw p)) ^^ y (.inl (P.qV p))) && y (.inl (P.qU p)))

private theorem prod_fintype_irrel {A : Type} (u v : Fintype A) (f : A → ℂ) :
    (@Finset.univ A u).prod f = (@Finset.univ A v).prod f := by
  cases Subsingleton.elim u v
  rfl

private theorem graphPhase_product {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n)
    (x : Fin n → Bool) :
    nativeGraphPhaseFactor place x =
    ((List.finRange (nPairs c)).map (fun J : Fin (nPairs c) => localGraphPhase (pairData c J)
      (fun w => x (place (pairPlace c ⟨J,w⟩))))).prod := by
  let factor (p : GraphPort c) := Slots.phase ((x (place (graphPortRes p)) ^^
    x (place (.inl (graphControlHead true p)))) && x (place (.inl (graphControlHead false p))))
  letI : Fintype (GraphPort c) := Sigma.instFintype
  calc
    nativeGraphPhaseFactor place x = ∏ p : GraphPort c, factor p := by
      unfold nativeGraphPhaseFactor
      exact prod_fintype_irrel _ _ factor
    _ = ∏ J : Fin (nPairs c), ∏ p : (pairData c J).QEdge, factor ⟨J,p⟩ := Fintype.prod_sigma factor
    _ = ∏ J : Fin (nPairs c), localGraphPhase (pairData c J) (fun w => x (place (pairPlace c ⟨J,w⟩))) := by
      apply Finset.prod_congr rfl
      intro J _
      unfold localGraphPhase
      exact prod_fintype_irrel _ _ (fun p : (pairData c J).QEdge => factor ⟨J,p⟩)
    _ = _ := Fin.prod_univ_def _

private theorem manuscriptGraphPhase_action {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap) (ψ : Ket (Fin n)) :
    run (physicalGraphPhaseProgram old inj place cap) ψ =
      run (FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire)
        ((pairPlace c).trans place) (List.finRange (nPairs c)) (List.nodup_finRange _)
        (fun J => (pairData c J).graphProg)) ψ := by
  funext x
  have left := physicalGraphPhase_diagonal_factor old inj place cap covers ψ x
  have split := congrArg (· * ψ x) (graphPhase_product place x)
  have right := placedFamily_diagonal (fun J : Fin (nPairs c) => (pairData c J).PWire) ((pairPlace c).trans place)
    (List.finRange (nPairs c)) (List.nodup_finRange _) (fun J => (pairData c J).graphProg)
    (fun J : Fin (nPairs c) => localGraphPhase (pairData c J)) (fun J => pairGraph_diagonal (pairData c J)) ψ x
  exact left.trans (split.trans right.symm)

/-- The placed six-clock graph program agrees exactly with the manuscript
 graph preparation for arbitrary ambient kets, including dirty graph ports. -/
theorem physicalGraphPreparation_manuscript {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap) (ψ : Ket (Fin n)) :
    run (physicalGraphPreparation old inj place cap) ψ = run (manuscriptGraphFamily place) ψ := by
  let W := fun J : Fin (nPairs c) => (pairData c J).PWire
  let f := (pairPlace c).trans place
  let js := List.finRange (nPairs c)
  let nd := List.nodup_finRange (nPairs c)
  let odd := fun J : Fin (nPairs c) => (pairData c J).hOddProg
  let gr := fun J : Fin (nPairs c) => (pairData c J).graphProg
  change run (physicalGraphPhaseProgram old inj place cap) (run [physicalGraphOdd old inj place cap] ψ) =
    run (FamilyPreparation.program W f js nd (fun J => odd J ++ gr J)) ψ
  rw [manuscriptGraphOdd_action old inj place cap covers]
  exact (manuscriptGraphPhase_action old inj place cap covers _).trans
    (placedFamily_serial_run W f js nd odd gr ψ)

end

end DepthReduction.Uniform.TerminalMergeReceiver
