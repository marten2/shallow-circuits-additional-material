module

public import DepthReduction.Uniform.TerminalMergePrepSwapCatalystScan

/-! # Identify each source-numbered swap link with the compiler gate -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Manuscript Merge Manuscript.Pair PairData Efficient ControlledSwap

noncomputable section

set_option backward.isDefEq.respectTransparency false

def outerCatalystSwap {c : ActiveChain} (J : Fin (nPairs c)) :
    (pairData c J).OuterPair → CatalystSwapSite c
  | .inl ⟨m,S,u⟩ => ⟨⟨J,.inl m⟩,S,u⟩
  | .inr ⟨m,S,u⟩ => ⟨⟨J,.inr (.inl m)⟩,S,u⟩

def innerCatalystSwap {c : ActiveChain} (J : Fin (nPairs c)) :
    (pairData c J).InnerPair → CatalystSwapSite c
  | ⟨z,S,u⟩ => ⟨⟨J,.inr (.inr z)⟩,S,u⟩

def manuscriptInnerLinkGate {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (J : Fin (nPairs c)) (d : (pairData c J).InnerPair) : Gate (Fin N) :=
  let P := pairData c J.val
  letI : DecidableEq P.Y := P.decY
  letI : DecidableEq P.InnerPair := Classical.decEq _
  letI : DecidableEq P.InnerCtl := Classical.decEq _
  let e := (Equiv.sumComm P.InnerPair (P.InnerCtl ⊕ P.InnerPair)).toEmbedding.trans
    (P.innerEa.trans ((swapPairResource J).trans place))
  (Scatter.gate (rightTarget (C := P.InnerCtl) (D := P.InnerPair)) d).rename e

private theorem targetIsSingleton {C D : Type} [DecidableEq C] [DecidableEq D]
    [Fintype C] [Fintype D] (d : D) :
    Scatter.targets (rightTarget (C := C) (D := D)) d = {Sum.inr (Sum.inr d)} := by
  ext x
  rcases x with (a | a | a) <;> simp [Scatter.targets,rightTarget]

theorem outerCatalystLink_action {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (J : Fin (nPairs c)) (d : (pairData c J).OuterPair) (ψ : Ket (Fin N)) :
    (catalystSwapLink place (outerCatalystSwap J d)).act ψ = (manuscriptOuterLinkGate place J d).act ψ := by
  let P := pairData c J.val
  let : DecidableEq P.Y := P.decY
  let : DecidableEq P.OuterPair := P.outerPairDec
  let e := (Equiv.sumComm P.OuterPair (P.OuterCtl ⊕ P.OuterPair)).toEmbedding.trans
    (P.outerEa.trans ((swapPairResource J).trans place))
  have lhs (side : Bool) : place (catalystSwapRes (outerCatalystSwap J d) side) =
      if side then e (.inl d) else e (.inr (.inr d)) := by
    rcases d with ⟨m,S,u⟩ | ⟨m,S,u⟩ <;> cases side <;> rfl
  change (fun x => ψ (flipTargets (place (catalystSwapRes (outerCatalystSwap J d) true))
    {place (catalystSwapRes (outerCatalystSwap J d) false)} x)) =
    fun x => ψ (flipTargets (e (.inl d)) ((Scatter.targets rightTarget d).map e) x)
  rw [lhs true,lhs false,targetIsSingleton,Finset.map_singleton]
  rfl

theorem innerCatalystLink_action {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (J : Fin (nPairs c)) (d : (pairData c J).InnerPair) (ψ : Ket (Fin N)) :
    (catalystSwapLink place (innerCatalystSwap J d)).act ψ = (manuscriptInnerLinkGate place J d).act ψ := by
  let P := pairData c J.val
  let : DecidableEq P.Y := P.decY
  let : DecidableEq P.InnerPair := Classical.decEq _
  let : DecidableEq P.InnerCtl := Classical.decEq _
  let e := (Equiv.sumComm P.InnerPair (P.InnerCtl ⊕ P.InnerPair)).toEmbedding.trans
    (P.innerEa.trans ((swapPairResource J).trans place))
  have lhs (side : Bool) : place (catalystSwapRes (innerCatalystSwap J d) side) =
      if side then e (.inl d) else e (.inr (.inr d)) := by
    rcases d with ⟨m,S,u⟩
    cases side <;> rfl
  change (fun x => ψ (flipTargets (place (catalystSwapRes (innerCatalystSwap J d) true))
    {place (catalystSwapRes (innerCatalystSwap J d) false)} x)) =
    fun x => ψ (flipTargets (e (.inl d)) ((Scatter.targets rightTarget d).map e) x)
  rw [lhs true,lhs false,targetIsSingleton,Finset.map_singleton]
  rfl

/-- Read the matching original scatter gate for any typed swap site. -/
def manuscriptCatalystLink {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N) :
    CatalystSwapSite c → Gate (Fin N)
  | ⟨⟨J,.inl m⟩,S,u⟩ => manuscriptOuterLinkGate place J (.inl ⟨m,S,u⟩)
  | ⟨⟨J,.inr (.inl m)⟩,S,u⟩ => manuscriptOuterLinkGate place J (.inr ⟨m,S,u⟩)
  | ⟨⟨J,.inr (.inr z)⟩,S,u⟩ => manuscriptInnerLinkGate place J ⟨z,S,u⟩

theorem catalystLink_exact {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (p : CatalystSwapSite c) (ψ : Ket (Fin N)) :
    (catalystSwapLink place p).act ψ = (manuscriptCatalystLink place p).act ψ := by
  rcases p with ⟨⟨J,m | m | z⟩,S,u⟩
  · exact outerCatalystLink_action place J (.inl ⟨m,S,u⟩) ψ
  · exact outerCatalystLink_action place J (.inr ⟨m,S,u⟩) ψ
  · exact innerCatalystLink_action place J ⟨z,S,u⟩ ψ

private theorem outerCatalystSwap_injective (c : ActiveChain) (J : Fin (nPairs c)) :
    Function.Injective (outerCatalystSwap J) := by
  rintro (⟨m,S,u⟩ | ⟨m,S,u⟩) (⟨m',T,v⟩ | ⟨m',T,v⟩) same <;>
    simp only [outerCatalystSwap,Sigma.mk.inj_iff] at same
  all_goals
    obtain ⟨⟨_,idx⟩,h⟩ := same
    simp at idx
  all_goals
    subst m'
    cases h
    rfl

private theorem innerCatalystSwap_injective (c : ActiveChain) (J : Fin (nPairs c)) :
    Function.Injective (innerCatalystSwap J) := by
  rintro ⟨z,S,u⟩ ⟨z',T,v⟩ same
  simp only [innerCatalystSwap,Sigma.mk.inj_iff] at same
  obtain ⟨⟨_,idx⟩,h⟩ := same
  simp at idx
  subst z'
  cases h
  rfl

def manuscriptSwapSitesAt {c : ActiveChain} (J : Fin (nPairs c)) (inner : Bool) : List (CatalystSwapSite c) :=
  if inner then ((Finset.univ : Finset (pairData c J).InnerPair).toList).map (innerCatalystSwap J)
    else ((Finset.univ : Finset (pairData c J).OuterPair).toList).map (outerCatalystSwap J)

/-- The original index enumeration for all pairs. -/
def manuscriptSwapSites (c : ActiveChain) (inner : Bool) : List (CatalystSwapSite c) :=
  (List.finRange (nPairs c)).flatMap fun J => manuscriptSwapSitesAt J inner

private theorem manuscriptSwapSitesAt_mem {c : ActiveChain} (J : Fin (nPairs c)) (inner : Bool)
    (p : CatalystSwapSite c) :
    p ∈ manuscriptSwapSitesAt J inner ↔ p.1.1 = J ∧ catalystSwapInner p.1 = inner := by
  rcases p with ⟨⟨K,m | m | z⟩,S,u⟩ <;> cases inner <;>
    simp only [manuscriptSwapSitesAt,catalystSwapInner,Bool.false_eq_true,Bool.true_eq_false,
      ite_true,ite_false,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,and_true,and_false]
  · constructor
    · rintro ⟨(⟨m',T,v⟩ | ⟨m',T,v⟩),hit⟩ <;> exact (congrArg (fun p : CatalystSwapSite c => p.1.1) hit).symm
    · rintro rfl
      exact ⟨.inl ⟨m,S,u⟩,rfl⟩
  · apply iff_false_intro
    rintro ⟨⟨z,T,v⟩,hit⟩
    exact Bool.false_ne_true (congrArg (fun p : CatalystSwapSite c => catalystSwapInner p.1) hit.symm)
  · constructor
    · rintro ⟨(⟨m',T,v⟩ | ⟨m',T,v⟩),hit⟩ <;> exact (congrArg (fun p : CatalystSwapSite c => p.1.1) hit).symm
    · rintro rfl
      exact ⟨.inr ⟨m,S,u⟩,rfl⟩
  · apply iff_false_intro
    rintro ⟨⟨z,T,v⟩,hit⟩
    exact Bool.false_ne_true (congrArg (fun p : CatalystSwapSite c => catalystSwapInner p.1) hit.symm)
  · apply iff_false_intro
    rintro ⟨(⟨m,T,v⟩ | ⟨m,T,v⟩),hit⟩ <;>
      exact Bool.false_ne_true (congrArg (fun p : CatalystSwapSite c => catalystSwapInner p.1) hit)
  · constructor
    · rintro ⟨⟨z',T,v⟩,hit⟩
      exact (congrArg (fun p : CatalystSwapSite c => p.1.1) hit).symm
    · rintro rfl
      exact ⟨⟨z,S,u⟩,rfl⟩

private theorem manuscriptSwapSites_nodup (c : ActiveChain) (inner : Bool) :
    (manuscriptSwapSites c inner).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,(List.nodup_finRange (nPairs c)).imp ?_⟩
  · intro J _
    cases inner
    · exact (Finset.nodup_toList _).map (outerCatalystSwap_injective c J)
    · exact (Finset.nodup_toList _).map (innerCatalystSwap_injective c J)
  · intro J K different
    unfold Function.onFun
    rw [List.disjoint_left]
    intro p hp hq
    exact different (((manuscriptSwapSitesAt_mem J inner p).mp hp).1.symm.trans
      ((manuscriptSwapSitesAt_mem K inner p).mp hq).1)

theorem catalystSwapRoster_perm {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (bound cap : ℕ) (bounded : DegreeLE c bound) (inner : Bool)
    (covers : ∀ a : CatalystSite c, catalystSiteKey old a < cap) :
    (catalystSwapRoster old bound cap inner).Perm (manuscriptSwapSites c inner) := by
  apply (List.perm_ext_iff_of_nodup (catalystSwapRoster_nodup old inj bound cap inner)
    (manuscriptSwapSites_nodup c inner)).mpr
  intro p
  rw [catalystSwapRoster_mem old inj bound cap bounded inner covers p]
  simp only [manuscriptSwapSites,List.mem_flatMap,List.mem_finRange,true_and,manuscriptSwapSitesAt_mem]
  exact ⟨fun side => ⟨p.1.1,rfl,side⟩,fun ⟨_,_,side⟩ => side⟩

/-- All source-emitted links act as their original singleton scatter gates
on arbitrary ambient states, for the full outer bank or the inner bank. -/
theorem physicalCatalystSwapLinks_action {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (old : c.Register → ℕ) (inj : Function.Injective old) (bound cap : ℕ)
    (bounded : DegreeLE c bound) (inner : Bool)
    (covers : ∀ a : CatalystSite c, catalystSiteKey old a < cap) (ψ : Ket (Fin N)) :
    run [physicalCatalystSwapLinks place old inj bound cap inner] ψ =
      sweep ((manuscriptSwapSites c inner).map (manuscriptCatalystLink place)) ψ := by
  let l := physicalCatalystSwapLinks place old inj bound cap inner
  change sweep ((catalystSwapRoster old bound cap inner).map (catalystSwapLink place)) ψ = _
  rw [copySweep_perm ((catalystSwapRoster_perm old inj bound cap bounded inner covers).map (catalystSwapLink place))
    l.disjoint ψ]
  have same (sites : List (CatalystSwapSite c)) (φ : Ket (Fin N)) :
      sweep (sites.map (catalystSwapLink place)) φ = sweep (sites.map (manuscriptCatalystLink place)) φ := by
    induction sites generalizing φ with
    | nil => rfl
    | cons p tail ih =>
      simp only [List.map_cons,sweep_cons,catalystLink_exact]
      exact ih _
  exact same _ ψ

end

end DepthReduction.Uniform.TerminalMergeReceiver
