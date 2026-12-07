module

public import DepthReduction.Uniform.TerminalMergeSecondNativeFactors

/-! # Exact support and ordering of the native factor producer -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Pair PairData TerminalMergeBanks

private theorem nativeLiteral_tag (kind : NativeFactorKind) (P : PairData) (a : P.Y) (f : Lit P)
    (h : kind.literal P a = some f) : factorTag f = kind.tag := by
  cases kind with
  | beta =>
    have eq : Lit.beta1 a = f := Option.some.inj h
    subst f
    rfl
  | alpha =>
    have eq : Lit.alpha2 a = f := Option.some.inj h
    subst f
    rfl
  | erase =>
    simp only [NativeFactorKind.literal] at h
    split at h
    · have eq := Option.some.inj h
      subst f
      rfl
    · cases h

private theorem nativeLiteral_inj (kind : NativeFactorKind) (P : PairData) (a b : P.Y) (f : Lit P)
    (ha : kind.literal P a = some f) (hb : kind.literal P b = some f) : a = b := by
  cases kind with
  | beta => exact Lit.beta1.inj (Option.some.inj (ha.trans hb.symm))
  | alpha => exact Lit.alpha2.inj (Option.some.inj (ha.trans hb.symm))
  | erase =>
    simp only [NativeFactorKind.literal] at ha hb
    split at ha
    · split at hb
      · exact congrArg Subtype.val (Lit.erase.inj (Option.some.inj (ha.trans hb.symm)))
      · cases hb
    · cases ha

private theorem nativeLiteral_occurs (kind : NativeFactorKind) (P : PairData)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (f : Lit P)
    (mem : f ∈ P.hPrime m S) (tag : factorTag f = kind.tag) :
    ∃ p : Fin (P.k2 m), kind.literal P (P.wire2 m p) = some f := by
  cases kind <;> cases f <;> simp [factorTag,NativeFactorKind.tag] at tag
  case beta.beta1 a =>
    obtain ⟨_,odd⟩ := (beta1_mem_hPrime P m S a).mp mem
    have positive : 0 < P.s1 m S a := Nat.pos_of_ne_zero (fun h => by simp [h] at odd)
    obtain ⟨p,hp⟩ := Finset.card_pos.mp positive
    have hit := (Finset.mem_filter.mp hp).2.2
    refine ⟨p,?_⟩
    rw [hit]
    rfl
  case erase.erase a =>
    have odd := (erase_mem_hPrime P m S a).mp mem
    have positive : 0 < P.s1 m S a.val := Nat.pos_of_ne_zero (fun h => by simp [h] at odd)
    obtain ⟨p,hp⟩ := Finset.card_pos.mp positive
    have hit := (Finset.mem_filter.mp hp).2.2
    refine ⟨p,?_⟩
    rw [hit]
    simp [NativeFactorKind.literal,a.property]
  case alpha.alpha2 a =>
    have odd := (alpha2_mem_hPrime P m S a).mp mem
    have positive : 0 < P.s2 m S a := Nat.pos_of_ne_zero (fun h => by simp [h] at odd)
    obtain ⟨p,hp⟩ := Finset.card_pos.mp positive
    have hit := (Finset.mem_filter.mp hp).2.2
    refine ⟨p,?_⟩
    rw [hit]
    rfl

private theorem exists_firstLiteral (P : PairData) (m : P.T2) (p : Fin (P.k2 m)) :
    ∃ q : Fin (P.k2 m), P.wire2 m q = P.wire2 m p ∧ firstRightOccurrence P m q := by
  classical
  let pred := fun j => ∃ h : j < P.k2 m, P.wire2 m ⟨j,h⟩ = P.wire2 m p
  have inhabited : ∃ j, pred j := ⟨p.val,p.isLt,rfl⟩
  obtain ⟨bound,hit⟩ := Nat.find_spec inhabited
  let q : Fin (P.k2 m) := ⟨Nat.find inhabited,bound⟩
  refine ⟨q,hit,?_⟩
  intro j earlier eq
  exact Nat.find_min inhabited earlier ⟨j.isLt,eq.trans hit⟩

theorem mem_nativeFactors_iff (kind : NativeFactorKind) (P : PairData)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (f : Lit P) :
    f ∈ nativeFactors kind P m S ↔ f ∈ P.hPrime m S ∧ factorTag f = kind.tag := by
  rw [nativeFactors,List.mem_filterMap]
  constructor
  · rintro ⟨p,_,ep⟩
    obtain ⟨_,literal,mem⟩ := (nativeFactorAt_eq_some_iff kind P m S p f).mp ep
    exact ⟨mem,nativeLiteral_tag kind P _ _ literal⟩
  · rintro ⟨mem,tag⟩
    obtain ⟨p,ep⟩ := nativeLiteral_occurs kind P m S f mem tag
    obtain ⟨q,eq,first⟩ := exists_firstLiteral P m p
    exact ⟨q,List.mem_finRange q,(nativeFactorAt_eq_some_iff kind P m S q f).mpr
      ⟨first,by rw [eq]; exact ep,mem⟩⟩

theorem nativeFactors_nodup (kind : NativeFactorKind) (P : PairData)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) : (nativeFactors kind P m S).Nodup := by
  unfold nativeFactors
  apply List.Nodup.filterMap _ (List.nodup_finRange _)
  intro a b f ha hb
  obtain ⟨firstA,hA,_⟩ := (nativeFactorAt_eq_some_iff kind P m S a f).mp (Option.mem_def.mp ha)
  obtain ⟨firstB,hB,_⟩ := (nativeFactorAt_eq_some_iff kind P m S b f).mp (Option.mem_def.mp hb)
  have same := nativeLiteral_inj kind P _ _ f hA hB
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with before|equal|after
  · exact (firstB a before same).elim
  · exact equal
  · exact (firstA b after same.symm).elim

/-- A repeated source literal only contributes through its first
position. This order is a permutation of the manuscript's native
factors of the same tag, with each factor present exactly once. -/
theorem nativeFactors_perm (kind : NativeFactorKind) (P : PairData)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) :
    (nativeFactors kind P m S).Perm
      ((P.hPrime m S).filter (fun f => decide (factorTag f = kind.tag))) := by
  apply (List.perm_ext_iff_of_nodup (nativeFactors_nodup kind P m S) ((hPrime_nodup P m S).filter _)).mpr
  intro f
  simp only [mem_nativeFactors_iff,List.mem_filter,decide_eq_true_eq]

end DepthReduction.Uniform.TerminalMergeSchedule
