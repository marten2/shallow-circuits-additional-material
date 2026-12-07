module

public import DepthReduction.Uniform.TerminalMergeCombinedEdgeKeys
public import DepthReduction.Uniform.TerminalMergeSecondShiftBank
public import DepthReduction.Uniform.TerminalMergeCombinedOccurrence

/-! # Exact two-wire edge switch monomials with the label kept separate -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  ShorProductCoefficientStream

noncomputable section

open scoped Classical

abbrev EdgeDeltaDescriptor (P : PairData) (x : P.InnerIdx) :=
  CatalystSplitting.Subsets (P.tOf x+2) × ZMod (2^(P.tOf x+2)) × Bool

def edgeDeltaGrid (P : PairData) (x : P.InnerIdx) (width : P.tOf x = 3)
    (i : Fin 512) : EdgeDeltaDescriptor P x :=
  ⟨subsetFromName _ (16+i.val/32) (by omega) (by rw [width]; have := i.isLt; norm_num; omega),
    ((2*(i.val/2%16)):ℕ),decide (i.val%2 = 1)⟩

def edgeDeltaIndex {P : PairData} {x : P.InnerIdx} (a : EdgeDeltaDescriptor P x) : ℕ :=
  (subsetName a.1-16)*32+(a.2.1.val/2)*2+a.2.2.toNat

theorem edgeDeltaGrid_mask (P : PairData) (x : P.InnerIdx) (width : P.tOf x = 3) (i : Fin 512) :
    subsetName (edgeDeltaGrid P x width i).1 = 16+i.val/32 :=
  by
    unfold edgeDeltaGrid
    apply subsetFromName_spec
    · omega
    · rw [width]; have := i.isLt; norm_num; omega

theorem edgeDeltaGrid_coord (P : PairData) (x : P.InnerIdx) (width : P.tOf x = 3) (i : Fin 512) :
    (edgeDeltaGrid P x width i).2.1.val = 2*(i.val/2%16) := by
  change (((2*(i.val/2%16)):ℕ) : ZMod (2^(P.tOf x+2))).val = _
  rw [ZMod.val_natCast,width]
  exact Nat.mod_eq_of_lt (by omega)

theorem edgeDeltaIndex_decode (P : PairData) (x : P.InnerIdx) (width : P.tOf x = 3) (i : Fin 512) :
    edgeDeltaIndex (P := P) (x := x) (edgeDeltaGrid P x width i) = i.val := by
  have bit : (decide (i.val%2 = 1)).toNat = i.val%2 := by
    by_cases h : i.val%2 = 1
    · simp [h]
    · have zero : i.val%2 = 0 := by omega
      simp [zero]
  change (subsetName (edgeDeltaGrid P x width i).1-16)*32+
    ((edgeDeltaGrid P x width i).2.1.val/2)*2+(decide (i.val%2 = 1)).toNat = i.val
  rw [edgeDeltaGrid_mask,edgeDeltaGrid_coord,bit]
  omega

def edgeSelectedSubset {k : ℕ} (a : CatalystSplitting.Subsets k) : Prop :=
  (subsetName a).testBit 4 = true

def edgeDeltaAllowed {P : PairData} {x : P.InnerIdx} (a : EdgeDeltaDescriptor P x) : Prop :=
  edgeSelectedSubset a.1 ∧ Popout.oddBit (Kernels.inner_hk _) a.2.1 = false

theorem edgeDeltaGrid_allowed (P : PairData) (x : P.InnerIdx) (width : P.tOf x = 3) (i : Fin 512) :
    edgeDeltaAllowed (P := P) (x := x) (edgeDeltaGrid P x width i) := by
  constructor
  · rw [edgeSelectedSubset,edgeDeltaGrid_mask]
    have hi : i.val/32 < 16 := by have := i.isLt; omega
    interval_cases h : i.val/32 <;> decide
  · rw [oddBit_eq,edgeDeltaGrid_coord]
    simp

theorem edgeDeltaGrid_complete (P : PairData) (x : P.InnerIdx) (width : P.tOf x = 3)
    (a : EdgeDeltaDescriptor P x) (live : edgeDeltaAllowed (P := P) (x := x) a) :
    ∃ i : Fin 512, edgeDeltaGrid P x width i = a := by
  have cap : 2^(P.tOf x+2) = 32 := by rw [width]; rfl
  have ltS : subsetName a.1 < 32 := (subsetName_lt a.1).trans_eq cap
  have lb : 16 ≤ subsetName a.1 := by
    have h := live.1
    change (subsetName a.1).testBit 4 = true at h
    by_contra neg
    have lt : subsetName a.1 < 16 := by omega
    interval_cases n : subsetName a.1 <;> exact absurd h (by decide)
  have ub : a.2.1.val < 32 := a.2.1.val_lt.trans_eq cap
  have even := live.2
  rw [oddBit_eq,decide_eq_false_iff_not] at even
  have bit := Bool.toNat_le a.2.2
  let i : Fin 512 := ⟨edgeDeltaIndex (P := P) (x := x) a,by unfold edgeDeltaIndex; omega⟩
  refine ⟨i,?_⟩
  have nameS : subsetName (edgeDeltaGrid P x width i).1 = subsetName a.1 := by
    rw [edgeDeltaGrid_mask]
    change 16+((subsetName a.1-16)*32+(a.2.1.val/2)*2+a.2.2.toNat)/32 = subsetName a.1
    omega
  have nameU : (edgeDeltaGrid P x width i).2.1.val = a.2.1.val := by
    rw [edgeDeltaGrid_coord]
    change 2*(((subsetName a.1-16)*32+(a.2.1.val/2)*2+a.2.2.toNat)/2%16) = a.2.1.val
    omega
  have code : i.val%2 = a.2.2.toNat := by change ((subsetName a.1-16)*32+(a.2.1.val/2)*2+a.2.2.toNat)%2 = _; omega
  have flag : decide (i.val%2 = 1) = a.2.2 := by rw [code]; cases a.2.2 <;> rfl
  exact Prod.ext (subsetName_injective nameS) (Prod.ext (ZMod.val_injective _ nameU) flag)

theorem edgeDeltaDescriptors_perm (P : PairData) (x : P.InnerIdx) (width : P.tOf x = 3) :
    ((List.finRange 512).map (edgeDeltaGrid P x width)).Perm
      ((Finset.univ : Finset (EdgeDeltaDescriptor P x)).filter (edgeDeltaAllowed (P := P) (x := x))).toList := by
  have inject : Function.Injective (edgeDeltaGrid P x width) := by
    intro i j e
    apply Fin.ext
    have h := congrArg (edgeDeltaIndex (P := P) (x := x)) e
    simpa only [edgeDeltaIndex_decode] using h
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map inject) (Finset.nodup_toList _)).mpr
  intro a
  simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ]
  constructor
  · rintro ⟨i,rfl⟩
    exact edgeDeltaGrid_allowed P x width i
  · exact edgeDeltaGrid_complete P x width a

def labelEdgeCore (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (u v : ZMod (2^((pairData c J).tOf x+2))) : List (Sym c) :=
  let coord := (pairData c J).kinCoord x S
  [pairPos c J (coord u),pairPos c J (coord v)]

def edgeDeltaOption (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (key : EdgeDeltaDescriptor (pairData c J) x) : Option (List (Sym c)) :=
  let K := (pairData c J).catIn x key.1
  if K.B key.2.1 ≠ (K.A*K.B*K.A) key.2.1 then
    some (labelEdgeCore c J x key.1 key.2.1 (innerSwitchPartner key.2.2 (pairData c J) x key.1 key.2.1))
  else none

def edgeDeltaGridSpec (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (width : (pairData c J).tOf x = 3) (i : ℕ) : Option (List (Sym c)) :=
  if hi : i < 512 then edgeDeltaOption c J x (edgeDeltaGrid (pairData c J) x width ⟨i,hi⟩) else none

def edgeDeltaRows (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) : Poly (Sym c) :=
  let P := pairData c J
  ((Finset.univ : Finset (CatalystSplitting.Subsets (P.tOf x+2))).filter edgeSelectedSubset).toList.flatMap fun S =>
    Manuscript.rename (pairPos c J) (dqR (P.catIn x S) (P.kinCoord x S))

private theorem edgeDeltaFinRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_map,List.getElem_range,List.getElem_finRange,Fin.val_cast]

theorem edgeDeltaGrid_perm (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (width : (pairData c J).tOf x = 3) :
    ((List.range 512).filterMap (edgeDeltaGridSpec c J x width)).Perm (edgeDeltaRows c J x) := by
  let P := pairData c J
  let masks := (Finset.univ : Finset (CatalystSplitting.Subsets (P.tOf x+2))).filter edgeSelectedSubset
  let evens := fun _ : CatalystSplitting.Subsets (P.tOf x+2) =>
    (Finset.univ : Finset (ZMod (2^(P.tOf x+2)) × Bool)).filter (fun a =>
      Popout.oddBit (Kernels.inner_hk _) a.1 = false)
  let opts := edgeDeltaOption c J x
  let all := ((Finset.univ : Finset (EdgeDeltaDescriptor P x)).filter
    (edgeDeltaAllowed (P := P) (x := x))).toList
  have destruct (a : EdgeDeltaDescriptor P x) :
      (∃ h ∈ masks, ∃ u ∈ evens h, (h,u) = a) ↔ a ∈ all := by
    simp only [masks,evens,all,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_toList,edgeDeltaAllowed]
    constructor
    · rintro ⟨S,hS,v,hv,rfl⟩
      exact ⟨hS,hv⟩
    · rintro ⟨hS,hv⟩
      exact ⟨a.1,hS,a.2,hv,Prod.eta _⟩
  have grouped := combinedGroupedKeys_perm masks evens Prod.mk (fun e => congrArg Prod.fst e)
    (fun _ _ _ e => congrArg Prod.snd e) all (Finset.nodup_toList _) destruct
  have grid := (edgeDeltaDescriptors_perm P x width).filterMap opts
  rw [List.filterMap_map] at grid
  have spec : edgeDeltaGridSpec c J x width ∘ (Fin.val : Fin 512 → ℕ) =
      opts ∘ edgeDeltaGrid P x width := by
    funext j
    simp only [Function.comp_apply,edgeDeltaGridSpec,dite_eq_left j.isLt,opts]
    rfl
  rw [← edgeDeltaFinRange 512,List.filterMap_map,spec]
  apply grid.trans
  apply (grouped.symm.filterMap opts).trans
  rw [List.filterMap_flatMap]
  apply (List.Perm.refl masks.toList).flatMap
  intro S _
  rw [List.filterMap_map]
  let live := fun a : ZMod (2^(P.tOf x+2)) × Bool =>
    ((P.catIn x S).B a.1 ≠ ((P.catIn x S).A*(P.catIn x S).B*(P.catIn x S).A) a.1)
  let f := fun a : ZMod (2^(P.tOf x+2)) × ZMod (2^(P.tOf x+2)) =>
    labelEdgeCore c J x S a.1 a.2
  have optsEq : opts ∘ Prod.mk S = fun a => if live a then some (f (innerEdgeOf (Kernels.inner_hk _) S a)) else none := by
    funext a
    rcases a with ⟨u,b⟩
    rfl
  rw [optsEq]
  have selected (l : List (ZMod (2^(P.tOf x+2)) × Bool)) :
      (l.filterMap fun a => if live a then some (f (innerEdgeOf (Kernels.inner_hk _) S a)) else none) =
        (l.filter (fun a => decide (live a))).map (f ∘ innerEdgeOf (Kernels.inner_hk _) S) := by
    induction l with
    | nil => rfl
    | cons h t ih => by_cases q : live h <;> simp [q,ih]
  rw [selected]
  have filtered : ((evens S).toList.filter (fun a => decide (live a))).Perm
      (Finset.univ.filter (innerEdgeLive (Kernels.inner_hk _) S)).toList := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr
    intro a
    simp only [List.mem_filter,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,
      evens,decide_eq_true_eq]
    rfl
  apply (filtered.map (f ∘ innerEdgeOf (Kernels.inner_hk _) S)).trans
  have sem := (innerEdgeKeys_perm (Kernels.inner_hk _) S).map f
  simp only [List.map_map] at sem
  change List.Perm _ (Manuscript.rename (pairPos c J) (dqR (P.catIn x S) (P.kinCoord x S)))
  rw [dqR,dqEdges_catReg,edgePoly,quadPoly,Manuscript.rename]
  simp only [List.map_map]
  apply sem.trans
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro e _
  rfl

end

end DepthReduction.Uniform.TerminalMergeSchedule
