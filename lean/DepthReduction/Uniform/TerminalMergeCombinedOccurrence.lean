module

public import DepthReduction.Uniform.TerminalMergeCombinedInnerBank
public import DepthReduction.Uniform.TerminalMergeCombinedEdgeKeys

/-! # Exact multiplicity of native combined switches -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeReceiver TerminalMergeBanks

noncomputable section

open scoped Classical

theorem combinedGroupedKeys_perm {A C : Type} {B : A → Type} (head : Finset A) (tail : ∀ a, Finset (B a))
    (key : ∀ a, B a → C) (sameHead : ∀ {a a'} {b : B a} {b' : B a'}, key a b = key a' b' → a = a')
    (inject : ∀ a, Function.Injective (key a))
    (expected : List C) (expectedNodup : expected.Nodup)
    (covers : ∀ c, (∃ a ∈ head, ∃ b ∈ tail a, key a b = c) ↔ c ∈ expected) :
    (head.toList.flatMap fun a => (tail a).toList.map (key a)).Perm expected := by
  have hn : (head.toList.flatMap fun a => (tail a).toList.map (key a)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_,?_⟩
    · intro a _
      exact (Finset.nodup_toList _).map (inject a)
    · apply (Finset.nodup_toList head).imp
      intro a a' ne c left right
      obtain ⟨b,_,h⟩ := List.mem_map.mp left
      obtain ⟨b',_,h'⟩ := List.mem_map.mp right
      exact ne (sameHead (h.trans h'.symm))
  apply (List.perm_ext_iff_of_nodup hn expectedNodup).mpr
  intro c
  simpa only [List.mem_flatMap,List.mem_map,Finset.mem_toList] using covers c

private theorem filterMap_select {A B : Type} (l : List A) (p : A → Bool) (f : A → B) :
    (l.filterMap fun a => if p a then some (f a) else none) = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,ih]

private theorem nativeSlotLabel (c : ActiveChain) (J : Fin (nPairs c))
    (receiver : Receiver c) (f : Lit (pairData c J)) (p : Fin f.t)
    (h : nativeInnerLabel f = true) :
    switchSymL c J f p = lit (recvOr c J receiver (f.slots p).wire) := by
  cases f <;> simp only [nativeInnerLabel,Bool.false_eq_true] at h
  · rfl
  · rfl

def nativeFactorSlot (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (native : nativeInnerLabel ((pairData c J).litOf x) = true) :
    Fin ((pairData c J).tOf x) := ⟨0,by rw [nativeFactor_arity x native]; decide⟩

def nativeFactorMasks (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (native : nativeInnerLabel ((pairData c J).litOf x) = true) :
    Finset (CatalystSplitting.Subsets ((pairData c J).tOf x+2)) :=
  Finset.univ.filter (fun S => (nativeFactorSlot c J x native).succ.succ ∈ S.val)


def nativeFactorPiece (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (native : nativeInnerLabel ((pairData c J).litOf x) = true) : Poly (Sym c) :=
  (nativeFactorMasks c J x native).toList.flatMap fun S =>
    nativeInnerTerm c J ⟨x,S,nativeFactorSlot c J x native⟩

set_option maxHeartbeats 1300000 in
theorem nativeFactorReference_perm (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (native : nativeInnerLabel ((pairData c J).litOf x) = true) :
    (nativeFactorReference c J x native).Perm (nativeFactorPiece c J x native) := by
  let P := pairData c J
  let p := nativeFactorSlot c J x native
  let head : Finset (CatalystSplitting.Subsets (P.tOf x+2)) :=
    Finset.univ.filter fun S => p.succ.succ ∈ S.val
  let tail := fun S : CatalystSplitting.Subsets (P.tOf x+2) =>
    Finset.univ.filter (innerEdgeLive (Kernels.inner_hk _) S)
  let admissible : Finset (NativeGridDescriptor P x) :=
    Finset.univ.filter (nativeGridAdmitted (P := P) (x := x) p)
  let keep := fun a : NativeGridDescriptor P x =>
    ((P.catIn x a.1).B a.2.1 ≠ ((P.catIn x a.1).A * (P.catIn x a.1).B * (P.catIn x a.1).A) a.2.1)
  let write := fun a : NativeGridDescriptor P x =>
    innerSwitchReadTerm a.2.2 c J x a.1 p a.2.1
  let grouped := head.toList.flatMap fun S => (tail S).toList.map (Prod.mk S)
  have covers (a : NativeGridDescriptor P x) :
      (∃ S ∈ head, ∃ e ∈ tail S, (S,e) = a) ↔ a ∈ admissible.filter keep := by
    constructor
    · rintro ⟨S,hS,e,he,rfl⟩
      have chosen := (Finset.mem_filter.mp hS).2
      have ⟨even,ne⟩ := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,chosen,even⟩,ne⟩
    · intro h
      have ⟨admit,ne⟩ := Finset.mem_filter.mp h
      have ⟨chosen,even⟩ := (Finset.mem_filter.mp admit).2
      exact ⟨a.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,chosen⟩,
        a.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,even,ne⟩,rfl⟩
  have keyPerm : grouped.Perm (admissible.filter keep).toList :=
    combinedGroupedKeys_perm head tail Prod.mk (congrArg Prod.fst)
      (fun a => fun _ _ h => congrArg Prod.snd h) _ (Finset.nodup_toList _)
      (fun a => (covers a).trans Finset.mem_toList.symm)
  have restricted : nativeFactorReference c J x native =
      (admissible.toList.filter fun a => decide (keep a)).map write := by
    unfold nativeFactorReference
    change (admissible.toList.filterMap _) = _
    rw [← filterMap_select]
    apply List.filterMap_congr
    intro a ha
    have ha' := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2.1
    change (if nativeInnerSelected c J ⟨x,a.1,p⟩ ∧ keep a then some (write a) else none) = _
    have sel : nativeInnerSelected c J ⟨x,a.1,p⟩ := ⟨ha',native⟩
    simp only [sel,true_and,decide_eq_true_eq]
  have dropMask : (admissible.toList.filter fun a => decide (keep a)).Perm
      (admissible.filter keep).toList := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr
    intro a
    simp
  rw [restricted]
  apply ((dropMask.trans keyPerm.symm).map write).trans
  unfold nativeFactorPiece nativeFactorMasks nativeInnerTerm
  change (grouped.map write).Perm (head.toList.flatMap _)
  rw [List.map_flatMap]
  apply (List.Perm.refl head.toList).flatMap
  intro S _
  let f := fun e : ZMod (2^(P.tOf x+2)) × ZMod (2^(P.tOf x+2)) =>
    [recvOr c J (inRecv c J x) ((P.litOf x).slots p).wire,
      pairPos c J (P.kinCoord x S e.1), pairPos c J (P.kinCoord x S e.2)]
  have row := (innerEdgeKeys_perm (Kernels.inner_hk _) S).map f
  simp only [List.map_map] at row ⊢
  rw [show write ∘ Prod.mk S = f ∘ innerEdgeOf (Kernels.inner_hk _) S from by
    funext a
    rcases a with ⟨u,b⟩
    cases b <;> rfl]
  rw [show switchSym c J x p = lit (recvOr c J (inRecv c J x) ((P.litOf x).slots p).wire)
    from nativeSlotLabel c J _ _ p native, dqR,dqEdges_catReg,edgePoly,quadPoly,Manuscript.rename,lit,mul]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map]
  exact row

abbrev NativeFactor (c : ActiveChain) (J : Fin (nPairs c)) :=
  {x : (pairData c J).InnerIdx // nativeInnerLabel ((pairData c J).litOf x) = true}

def nativeFactorGrid (c : ActiveChain) (J : Fin (nPairs c)) (x : NativeFactor c J) : Poly (Sym c) :=
  (List.range 32).filterMap (nativeGridSpec c J x.val x.property)

theorem nativeFactorGrid_perm (c : ActiveChain) (J : Fin (nPairs c)) (x : NativeFactor c J) :
    (nativeFactorGrid c J x).Perm (nativeFactorPiece c J x.val x.property) :=
  (nativeGridSpec_perm_reference c J x.val x.property).trans (nativeFactorReference_perm c J x.val x.property)

/-- One occurrence per original inner-factor index, preserving its outer
monomial, subset, swap and factor ordinal. -/
def nativeCombinedGrid (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Sym c) := by
  classical
  exact (Finset.univ : Finset (NativeFactor c J)).toList.flatMap (nativeFactorGrid c J)

set_option maxHeartbeats 1000000 in
theorem nativeCombinedGrid_perm (c : ActiveChain) (J : Fin (nPairs c)) :
    (nativeCombinedGrid c J).Perm (nativeInnerPart c J) := by
  classical
  let P := pairData c J
  let factors := (Finset.univ : Finset (NativeFactor c J))
  let p := fun x : NativeFactor c J => nativeFactorSlot c J x.val x.property
  let tails := fun x : NativeFactor c J => nativeFactorMasks c J x.val x.property
  let key := fun (x : NativeFactor c J) (S : CatalystSplitting.Subsets (P.tOf x.val+2)) =>
    (⟨x.val,S,p x⟩ : P.SlotIdx)
  let piece := nativeInnerTerm c J
  have covers (z : P.SlotIdx) : (∃ x ∈ factors, ∃ S ∈ tails x, key x S = z) ↔
      z ∈ nativeInnerKeys c J := by
    rw [nativeInnerKeys_mem]
    constructor
    · rintro ⟨x,_,S,hS,rfl⟩
      exact ⟨(Finset.mem_filter.mp hS).2,x.property⟩
    · rintro h
      rcases z with ⟨x,S,q⟩
      have ⟨selected,native⟩ := h
      let f : NativeFactor c J := ⟨x,native⟩
      have same : p f = q := by
        apply Fin.ext
        have arity := nativeFactor_arity x native
        have hq := q.isLt
        change 0 = q.val
        omega
      have picked : (p f).succ.succ ∈ S.val := by rw [same]; exact selected
      have inside : S ∈ tails f := by
        unfold tails nativeFactorMasks
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,picked⟩
      exact ⟨f,Finset.mem_univ _,S,inside,by simp [key,f,same]⟩
  have grouping := combinedGroupedKeys_perm factors tails key
    (fun h => Subtype.ext (congrArg Sigma.fst h))
    (fun x S T h => by
      change (⟨x.val,S,p x⟩ : P.SlotIdx) = ⟨x.val,T,p x⟩ at h
      have eq := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact congrArg Prod.fst eq) _ (nativeInnerKeys_nodup c J) covers
  have grouped := grouping.flatMap (fun z _ => List.Perm.refl (piece z))
  change (factors.toList.flatMap (nativeFactorGrid c J)).Perm _
  apply ((List.Perm.refl factors.toList).flatMap (fun f _ => nativeFactorGrid_perm c J f)).trans
  simp only [List.flatMap_assoc,List.flatMap_map] at grouped
  rw [nativeInnerPart_keys]
  have pieces (x : NativeFactor c J) :
      (nativeFactorPiece c J x.val x.property).Perm ((tails x).toList.flatMap (piece ∘ key x)) := by
    exact List.Perm.refl _
  exact ((List.Perm.refl factors.toList).flatMap (fun x _ => pieces x)).trans grouped

end

end DepthReduction.Uniform.TerminalMergeSchedule
