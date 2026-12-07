module

public import DepthReduction.Uniform.TerminalMergeSecondWriterOrder
public import DepthReduction.Uniform.TerminalMergeBankRetireRegroup

/-! # Regroup second-stage occurrence keys by their actual target -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeReceiver TerminalMergeBanks

noncomputable section

open scoped Classical

abbrev SecondOccurrence (P : PairData) :=
  Σ i : P.T2, CatalystSplitting.Subsets (P.k2 i) × Fin (P.k2 i)

private def secondOccurrence {P : PairData} (a : SecondDescriptor P) : SecondOccurrence P :=
  ⟨a.1,a.2.1,a.2.2.1⟩

private def secondOccurrences (P : PairData) (a : P.Y) : List (SecondOccurrence P) :=
  (Finset.univ.filter fun x : SecondOccurrence P => x.2.2 ∈ x.2.1.val ∧ P.wire2 x.1 x.2.2 = a).toList

private theorem secondOccurrences_mem (P : PairData) (x : SecondOccurrence P) (a : P.Y) :
    x ∈ secondOccurrences P a ↔ x.2.2 ∈ x.2.1.val ∧ P.wire2 x.1 x.2.2 = a := by
  simp [secondOccurrences]

private def secondOccurrenceDescriptors (P : PairData) (x : SecondOccurrence P) :
    List (SecondDescriptor P) :=
  (evenCoords (2^(P.k2 x.1))).map fun u => ⟨x.1,x.2.1,x.2.2,u⟩

private theorem secondOccurrenceDescriptors_nodup (P : PairData) (x : SecondOccurrence P) :
    (secondOccurrenceDescriptors P x).Nodup :=
  List.Nodup.map (fun _ _ e => by
    simpa only [Sigma.mk.inj_iff,heq_eq_eq,Prod.mk.injEq,true_and] using e) evenCoords_nodup

private theorem secondOccurrenceDescriptors_mem (P : PairData) (x : SecondOccurrence P)
    (b : SecondDescriptor P) :
    b ∈ secondOccurrenceDescriptors P x ↔
      secondOccurrence b = x ∧ Popout.oddBit (P.k2_pos b.1) b.2.2.2 = false := by
  unfold secondOccurrenceDescriptors
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨rfl,(evenCoords_mem (P.k2_pos x.1) u).mp hu⟩
  · rintro ⟨same,even⟩
    rcases b with ⟨m,S,p,u⟩
    change (⟨m,S,p⟩ : SecondOccurrence P) = x at same
    subst x
    exact ⟨u,(evenCoords_mem (P.k2_pos m) u).mpr even,rfl⟩

private theorem disjoint_nodup_flatMap {A B : Type} (keys : List A) (f : A → List B) (key : B → A)
    (dk : keys.Nodup) (df : ∀ x ∈ keys, (f x).Nodup)
    (recover : ∀ x ∈ keys, ∀ b ∈ f x, key b = x) : (keys.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨df,?_⟩
  rw [List.pairwise_iff_get]
  intro i j ij
  apply List.disjoint_left.mpr
  intro b bi bj
  have eq := (recover (keys.get i) (List.get_mem _ _) b bi).symm.trans
    (recover (keys.get j) (List.get_mem _ _) b bj)
  exact (ne_of_lt ij) (dk.injective_get eq)

private def secondByTargets (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    List (SecondDescriptor (pairData c J)) :=
  (activeRetirementTargets c J r).flatMap fun a =>
    (secondOccurrences (pairData c J) a).flatMap (secondOccurrenceDescriptors (pairData c J))

private def secondDescriptorLive {c : ActiveChain} {J : Fin (nPairs c)} (r : Ret)
    (b : SecondDescriptor (pairData c J)) : Prop :=
  b.2.2.1 ∈ b.2.1.val ∧ retActive c J r ((pairData c J).wire2 b.1 b.2.2.1) = true

private theorem secondByTargets_mem (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (b : SecondDescriptor (pairData c J)) :
    b ∈ secondByTargets c J r ↔
      Popout.oddBit ((pairData c J).k2_pos b.1) b.2.2.2 = false ∧ secondDescriptorLive r b := by
  unfold secondByTargets
  simp only [List.mem_flatMap,activeRetirementTargets,Finset.mem_toList,Finset.mem_filter,
    Finset.mem_univ,true_and,secondOccurrences_mem,secondOccurrenceDescriptors_mem,secondDescriptorLive]
  constructor
  · rintro ⟨a,active,x,⟨selected,target⟩,rfl,even⟩
    exact ⟨even,selected,target.symm ▸ active⟩
  · rintro ⟨even,selected,active⟩
    exact ⟨_,active,secondOccurrence b,⟨selected,rfl⟩,rfl,even⟩

private theorem secondByTargets_nodup (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    (secondByTargets c J r).Nodup := by
  let P := pairData c J
  change ((activeRetirementTargets c J r).flatMap fun a =>
    (secondOccurrences P a).flatMap (secondOccurrenceDescriptors P)).Nodup
  apply disjoint_nodup_flatMap _ _ (fun b : SecondDescriptor P => P.wire2 b.1 b.2.2.1)
  · exact Finset.nodup_toList _
  · intro a _
    apply disjoint_nodup_flatMap _ _ secondOccurrence
    · exact Finset.nodup_toList _
    · intro x _
      exact secondOccurrenceDescriptors_nodup P x
    · intro x _ b hb
      exact ((secondOccurrenceDescriptors_mem _ _ _).mp hb).1
  · intro a _ b mem
    obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp mem
    have same := ((secondOccurrenceDescriptors_mem P x b).mp hb).1
    exact ((secondOccurrences_mem P (secondOccurrence b) a).mp (same.symm ▸ hx)).2

private theorem flatMap_live {A B : Type} (xs : List A) (f : A → List B)
    (live : A → Prop) [DecidablePred live] (zero : ∀ a, ¬live a → f a = []) :
    xs.flatMap f = (xs.filter fun a => decide (live a)).flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : live a
    · simp [h,ih]
    · simp [h,zero a h,ih]

private theorem chart_perm_byTargets (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (bound : ℕ) (arity : ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound) :
    ((secondDescriptorChart (pairData c J) bound).flatMap (emitSecondDescriptor c J r)).Perm
      ((secondByTargets c J r).flatMap (emitSecondDescriptor c J r)) := by
  let P := pairData c J
  let chart := secondDescriptorChart P bound
  let live := secondDescriptorLive (c := c) (J := J) r
  let emit := emitSecondDescriptor c J r
  have zero (b : SecondDescriptor P) (absent : ¬ live b) : emit b = [] := by
    by_cases h : retActive c J r (P.wire2 b.1 b.2.2.1) = true
    · have unselected : b.2.2.1 ∉ b.2.1.val := fun selected => absent ⟨selected,h⟩
      simp [emit,emitSecondDescriptor,h,unselected,P]
    · simp [emit,emitSecondDescriptor,h,P]
  have keys : (chart.filter (fun b => decide (live b))).Perm (secondByTargets c J r) := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (secondByTargets_nodup c J r)).mpr
    intro b
    rw [secondByTargets_mem]
    simp [secondDescriptorAdmitted,arity,live,P]
  change (chart.flatMap emit).Perm _
  rw [flatMap_live chart emit live zero]
  exact keys.flatMap (fun _ _ => .refl _)

private def secondTargetPart (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : ActiveY c J) (active : retActive c J r a = true) : Poly (Sym c) :=
  (m2AtR c J (fun _ => .ret r J a.val) a).map (· ++ [.ret ⟨J,⟨(r,a),active⟩⟩])

set_option backward.isDefEq.respectTransparency false in
private theorem group_one_second_target (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : ActiveY c J) (active : retActive c J r a = true) :
    (((secondOccurrences (pairData c J) a).flatMap
      (secondOccurrenceDescriptors (pairData c J))).flatMap (emitSecondDescriptor c J r)).Perm
      (secondTargetPart c J r a active) := by
  simp only [secondTargetPart,m2AtR,Bank.sum,← List.flatMap_def,List.flatMap_assoc,List.map_flatMap]
  refine List.Perm.flatMap ?keys ?terms
  case keys =>
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (Finset.nodup_toList _)).2
    intro x
    simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  case terms =>
    intro x mem
    obtain ⟨selected,route⟩ := (secondOccurrences_mem (pairData c J) x a).mp mem
    simp only [secondOccurrenceDescriptors,List.flatMap_map]
    have rows : (evenCoords (2^((pairData c J).k2 x.1))).flatMap
        (fun u => emitSecondDescriptor c J r ⟨x.1,x.2.1,x.2.2,u⟩) =
        (secondPieceTerms c J (.ret r J a.val) x.1 x.2.1).map (· ++ [.ret ⟨J,⟨(r,a),active⟩⟩]) := by
      unfold secondPieceTerms
      simp only [List.map_flatMap]
      apply List.flatMap_congr
      intro u _
      unfold emitSecondDescriptor
      dsimp only
      rw [route,dite_eq_left active,ite_eq_left selected]
      rfl
    rw [rows]
    exact (secondPieceTerms_perm _ _ _ _ _).map _

theorem secondRawRetirement_perm_taggedWriter (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (bound : ℕ) (arity : ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound)
    (second : r = .w1Z ∨ r = .w2X) :
    (secondRawRetirement c J r bound).Perm
      ((taggedRetirements c J r).flatMap fun x => Bank.mul (retFrame c J x) (lit (.ret ⟨J,x⟩))) := by
  apply ((secondRawRetirement_perm_chart c J r bound).trans
    (chart_perm_byTargets c J r bound arity)).trans
  unfold secondByTargets taggedRetirements
  rw [List.flatMap_assoc,List.flatMap_map]
  nth_rewrite 1 [← List.attach_map_subtype_val (activeRetirementTargets c J r)]
  rw [List.flatMap_map]
  apply (List.Perm.refl _).flatMap
  intro a _
  have active : retActive c J r a.val = true := by simpa [activeRetirementTargets] using a.property
  refine (group_one_second_target c J r a.val active).trans (.of_eq ?_)
  rcases second with rfl | rfl <;>
    simp [secondTargetPart,retFrame,Bank.mul,lit,← List.map_eq_flatMap]

def secondWriterTagTargets (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) : List (ActiveRetirement c J) :=
  (Finset.univ.filter fun x : ActiveRetirement c J => x.val.1 = r).toList

private theorem tagTargets_perm (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    (taggedRetirements c J r).Perm (secondWriterTagTargets c J r) := by
  have unique : (taggedRetirements c J r).Nodup := by
    apply List.Nodup.map _ ((Finset.nodup_toList _).attach)
    intro a b h
    exact Subtype.ext (congrArg (fun x : ActiveRetirement c J => x.val.2) h)
  apply (List.perm_ext_iff_of_nodup unique (Finset.nodup_toList _)).mpr
  rintro ⟨⟨tag,a⟩,h⟩
  simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [taggedRetirements,List.mem_map]
  constructor
  · rintro ⟨b,_,e⟩
    exact (congrArg (fun x : ActiveRetirement c J => x.val.1) e).symm
  · rintro rfl
    have found : a ∈ activeRetirementTargets c J tag := by simpa [activeRetirementTargets] using h
    exact ⟨⟨a,found⟩,List.mem_attach _ _,rfl⟩

theorem secondRawRetirement_perm_filteredWriter (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (bound : ℕ) (arity : ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound)
    (second : r = .w1Z ∨ r = .w2X) :
    (secondRawRetirement c J r bound).Perm
      ((secondWriterTagTargets c J r).flatMap fun x => Bank.mul (retFrame c J x) (lit (.ret ⟨J,x⟩))) :=
  (secondRawRetirement_perm_taggedWriter c J r bound arity second).trans
    ((tagTargets_perm c J r).flatMap (fun _ _ => .refl _))

end

end DepthReduction.Uniform.TerminalMergeSchedule
