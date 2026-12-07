module

public import DepthReduction.Uniform.TerminalMergeCombinedEdgeFactor

/-! # Regroup the combined edge sum by the original factor occurrence -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten

noncomputable section

open scoped Classical

private theorem edgeMul_flatMap_perm {A B : Type} (ls : Poly A) (xs : List B) (f : B → Poly A) :
    (Bank.mul ls (xs.flatMap f)).Perm (xs.flatMap (fun x => Bank.mul ls (f x))) := by
  induction ls with
  | nil => simp [Bank.mul,List.flatMap_eq_nil_iff]
  | cons a rest ih =>
    change (((xs.flatMap f).map (a ++ ·)) ++ Bank.mul rest (xs.flatMap f)).Perm
      (xs.flatMap (fun x => ((f x).map (a ++ ·)) ++ Bank.mul rest (f x)))
    rw [List.map_flatMap]
    exact (ih.append_left _).trans (List.flatMap_append_perm _ _ _)

private theorem edgeLabel_true {P : PairData} {f : Lit P} {i : P.T1}
    {T : CatalystSplitting.Subsets (P.k1 i)} {u v : ZMod (2^P.k1 i)} {p : Fin (P.k1 i)}
    (e : f = .edge i T u v p) (q : Fin f.t) :
    edgeInnerLabel f q = true ↔ q.val = 2 := by
  cases e
  simp [edgeInnerLabel]

private theorem edgeSwitch_eq (c : ActiveChain) (J : Fin (nPairs c)) {f : Lit (pairData c J)}
    {i : (pairData c J).T1} {T : CatalystSplitting.Subsets ((pairData c J).k1 i)}
    {u v : ZMod (2^((pairData c J).k1 i))} {p : Fin ((pairData c J).k1 i)}
    (e : f = .edge i T u v p) (q : Fin f.t) (h : q.val = 2) :
    switchSymL c J f q = labelSym c J i p := by
  cases e
  simp [switchSymL,h]

private theorem edgeLabel_has_edge {P : PairData} (f : Lit P) (q : Fin f.t)
    (live : edgeInnerLabel f q = true) : ∃ i T u v p, f = .edge i T u v p := by
  cases f <;> simp [edgeInnerLabel] at live ⊢

private def edgeSelectedKeys (c : ActiveChain) (J : Fin (nPairs c)) : List (pairData c J).SlotIdx :=
  (Finset.univ.filter (edgeInnerSelected c J)).toList

private theorem edgeSelectedKeys_mem (c : ActiveChain) (J : Fin (nPairs c))
    (z : (pairData c J).SlotIdx) : z ∈ edgeSelectedKeys c J ↔ edgeInnerSelected c J z := by
  simp only [edgeSelectedKeys,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]

set_option maxHeartbeats 540000 in
private theorem edgeRows_slots (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) :
    let slots := (Finset.univ : Finset (CatalystSplitting.Subsets ((pairData c J).tOf x+2) ×
      Fin ((pairData c J).tOf x))).filter (fun a => edgeInnerSelected c J ⟨x,a⟩)
    (edgeFactorRows c J x).Perm (slots.toList.flatMap (fun a => nativeInnerTerm c J ⟨x,a⟩)) := by
  let P := pairData c J
  let Tails := CatalystSplitting.Subsets (P.tOf x+2) × Fin (P.tOf x)
  let slots := (Finset.univ : Finset Tails).filter (fun a => edgeInnerSelected c J ⟨x,a⟩)
  change (edgeFactorRows c J x).Perm (slots.toList.flatMap (fun a => nativeInnerTerm c J ⟨x,a⟩))
  by_cases found : ∃ i T u v p, P.litOf x = .edge i T u v p
  · obtain ⟨i,T,u,v,p,form⟩ := found
    have width : P.tOf x = 3 := by change (P.litOf x).t = _; rw [form]; rfl
    let q : Fin (P.tOf x) := ⟨2,by omega⟩
    let masks := (Finset.univ : Finset (CatalystSplitting.Subsets (P.tOf x+2))).filter edgeSelectedSubset
    have bit (S : CatalystSplitting.Subsets (P.tOf x+2)) :
        edgeSelectedSubset S ↔ q.succ.succ ∈ S.val := by
      change (subsetName S).testBit q.succ.succ.val = true ↔ _
      rw [testBit_subsetName,decide_eq_true_eq]
    have keys : (masks.toList.map (fun S => (S,q))).Perm slots.toList := by
      apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map
        (fun _ _ h => congrArg Prod.fst h)) (Finset.nodup_toList _)).mpr
      rintro ⟨S,slot⟩
      simp only [List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,masks,slots]
      constructor
      · rintro ⟨U,hU,hEq⟩
        cases hEq
        exact ⟨(bit _).mp hU,(edgeLabel_true form q).mpr rfl⟩
      · rintro ⟨hS,hQ⟩
        have eq : q = slot := Fin.ext (((edgeLabel_true form slot).mp hQ).symm)
        have selected : q.succ.succ ∈ S.val := by rw [eq]; exact hS
        exact ⟨S,(bit S).mpr selected,Prod.ext rfl eq⟩
    have source : edgeFactorRows c J x = mul (labelSym c J i p) (edgeDeltaRows c J x) := by
      unfold edgeFactorRows
      rw [form]
    rw [source,edgeDeltaRows]
    apply (edgeMul_flatMap_perm _ _ _).trans
    have switch : ∀ S ∈ masks.toList,
        (mul (labelSym c J i p) (Manuscript.rename (pairPos c J) (dqR (P.catIn x S) (P.kinCoord x S)))).Perm
          (nativeInnerTerm c J ⟨x,S,q⟩) := by
      intro S _
      unfold nativeInnerTerm switchSym
      rw [edgeSwitch_eq c J form q rfl]
    apply ((List.Perm.refl masks.toList).flatMap switch).trans
    simpa only [List.flatMap_map] using keys.flatMap_right (fun a => nativeInnerTerm c J ⟨x,a⟩)
  · have nil : slots.toList = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a h
      have live := (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2.2
      exact found (edgeLabel_has_edge (P.litOf x) a.2 live)
    rw [nil,List.flatMap_nil]
    have absent : edgeFactorRows c J x = [] := by
      unfold edgeFactorRows
      split <;> first | rfl | exact False.elim (found ⟨_,_,_,_,_,by assumption⟩)
    rw [absent]

set_option maxHeartbeats 550000 in
theorem edgeFactorRows_perm (c : ActiveChain) (J : Fin (nPairs c)) :
    ((Finset.univ : Finset (pairData c J).InnerIdx).toList.flatMap (edgeFactorRows c J)).Perm
      (edgeInnerPart c J) := by
  let P := pairData c J
  let head : Finset P.InnerIdx := Finset.univ
  let tail := fun x : P.InnerIdx =>
    (Finset.univ : Finset (CatalystSplitting.Subsets (P.tOf x+2) × Fin (P.tOf x))).filter
      (fun a => edgeInnerSelected c J ⟨x,a⟩)
  have grouped := combinedGroupedKeys_perm head tail (fun x a => (⟨x,a⟩ : P.SlotIdx))
    (fun e => congrArg Sigma.fst e) (fun _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.mp e).2)
    (edgeSelectedKeys c J) (Finset.nodup_toList _) (fun z => by
      rw [edgeSelectedKeys_mem]
      constructor
      · rintro ⟨x,_,a,ha,rfl⟩
        exact (Finset.mem_filter.mp ha).2
      · rcases z with ⟨x,a⟩
        exact fun h => ⟨x,Finset.mem_univ _,a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
  have slots := (List.Perm.refl head.toList).flatMap (fun x _ => edgeRows_slots c J x)
  apply slots.trans
  have regrouped := grouped.flatMap_right (nativeInnerTerm c J)
  simp only [List.flatMap_assoc,List.flatMap_map] at regrouped
  apply regrouped.trans
  unfold edgeInnerPart
  have same (other : List P.SlotIdx) (nd : other.Nodup)
      (hm : ∀ z, z ∈ other ↔ edgeInnerSelected c J z) :
      (edgeSelectedKeys c J).Perm other := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) nd).mpr
    intro z
    exact (edgeSelectedKeys_mem c J z).trans (hm z).symm
  refine (same _ (Finset.nodup_toList _) ?_).flatMap ?_
  · intro z
    simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  · intro z _
    exact List.Perm.refl _

end

end DepthReduction.Uniform.TerminalMergeSchedule
