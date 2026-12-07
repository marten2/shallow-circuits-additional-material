module

public import DepthReduction.Uniform.TerminalMergeBankSwitchOrder
public import DepthReduction.Uniform.TerminalMergeBanksRetire

/-! # Regroup the first-stage descriptor polynomials by retirement target -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeReceiver TerminalMergeBanks

noncomputable section

def baseOccurrence {P : PairData} (a : BaseDescriptor P) : FirstOccurrence P :=
  ⟨a.1,a.2.1,a.2.2.1⟩

def baseOccurrenceDescriptors (P : PairData) (x : FirstOccurrence P) : List (BaseDescriptor P) :=
  (evenCoords (2^(P.k1 x.1))).map fun u => ⟨x.1,x.2.1,x.2.2,u⟩

def switchOccurrenceDescriptors (P : PairData) (x : FirstOccurrence P) : List (SwitchDescriptor P) :=
  x.2.1.val.toList.flatMap fun label =>
    (evenCoords (2^(P.k1 x.1))).flatMap fun u =>
      [⟨⟨x.1,x.2.1,x.2.2,u⟩,label,false⟩,⟨⟨x.1,x.2.1,x.2.2,u⟩,label,true⟩]

private theorem flatMap_disjoint_nodup {A B : Type} (keys : List A) (f : A → List B) (key : B → A)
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

theorem baseOccurrenceDescriptors_nodup (P : PairData) (x : FirstOccurrence P) :
    (baseOccurrenceDescriptors P x).Nodup :=
  List.Nodup.map (fun _ _ e => by
    simpa only [Sigma.mk.inj_iff,heq_eq_eq,Prod.mk.injEq,true_and] using e) evenCoords_nodup

theorem baseOccurrenceDescriptors_mem (P : PairData) (x : FirstOccurrence P) (b : BaseDescriptor P) :
    b ∈ baseOccurrenceDescriptors P x ↔
      baseOccurrence b = x ∧ Popout.oddBit (P.k1_pos b.1) b.2.2.2 = false := by
  unfold baseOccurrenceDescriptors
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨rfl, (evenCoords_mem (P.k1_pos x.1) u).mp hu⟩
  · rintro ⟨same,even⟩
    rcases b with ⟨m,S,p,u⟩
    change (⟨m,S,p⟩ : FirstOccurrence P) = x at same
    subst x
    exact ⟨u,(evenCoords_mem (P.k1_pos m) u).mpr even,rfl⟩

theorem switchOccurrenceDescriptors_mem (P : PairData) (x : FirstOccurrence P) (b : SwitchDescriptor P) :
    b ∈ switchOccurrenceDescriptors P x ↔
      baseOccurrence b.1 = x ∧ Popout.oddBit (P.k1_pos b.1.1) b.1.2.2.2 = false ∧
        b.2.1 ∈ b.1.2.1.val := by
  constructor
  · intro mem
    obtain ⟨label,hl,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨u,hu,hb'⟩ := List.mem_flatMap.mp rest
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb'
    rcases hb' with rfl|rfl <;> exact ⟨rfl,(evenCoords_mem (P.k1_pos x.1) u).mp hu,Finset.mem_toList.mp hl⟩
  · rintro ⟨same,even,hl⟩
    rcases b with ⟨⟨m,S,p,u⟩,label,aba⟩
    change baseOccurrence (⟨m,S,p,u⟩ : BaseDescriptor P) = x at same
    subst x
    apply List.mem_flatMap.mpr
    refine ⟨label,Finset.mem_toList.mpr hl,List.mem_flatMap.mpr
      ⟨u,(evenCoords_mem (P.k1_pos m) u).mpr even,?_⟩⟩
    cases aba <;> simp [baseOccurrence]

open scoped Classical

def activeRetirementTargets (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) : List (ActiveY c J) :=
  (Finset.univ.filter (fun a => retActive c J r a = true)).toList

def baseByTargets (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    List (BaseDescriptor (pairData c J)) :=
  (activeRetirementTargets c J r).flatMap fun a =>
    (firstOccurrences (pairData c J) a).flatMap (baseOccurrenceDescriptors (pairData c J))

def baseDescriptorLive {c : ActiveChain} {J : Fin (nPairs c)} (r : Ret)
    (b : BaseDescriptor (pairData c J)) : Prop :=
  b.2.2.1 ∈ b.2.1.val ∧ retActive c J r ((pairData c J).wire1 b.1 b.2.2.1) = true

private theorem firstOccurrence_mem (P : PairData) (x : FirstOccurrence P) (a : P.Y) :
    x ∈ firstOccurrences P a ↔ x.2.2 ∈ x.2.1.val ∧ P.wire1 x.1 x.2.2 = a := by
  simp [firstOccurrences]

theorem baseByTargets_mem (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (b : BaseDescriptor (pairData c J)) :
    b ∈ baseByTargets c J r ↔
      Popout.oddBit ((pairData c J).k1_pos b.1) b.2.2.2 = false ∧ baseDescriptorLive r b := by
  unfold baseByTargets
  simp only [List.mem_flatMap,activeRetirementTargets,Finset.mem_toList,Finset.mem_filter,
    Finset.mem_univ,true_and,firstOccurrence_mem,baseOccurrenceDescriptors_mem]
  constructor
  · rintro ⟨a,active,x,⟨selected,target⟩,rfl,even⟩
    refine ⟨even,selected,?_⟩
    exact target.symm ▸ active
  · rintro ⟨even,selected,active⟩
    exact ⟨_,active,baseOccurrence b,⟨selected,rfl⟩,rfl,even⟩

theorem baseByTargets_nodup (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    (baseByTargets c J r).Nodup := by
  let P := pairData c J
  change ((activeRetirementTargets c J r).flatMap fun a =>
    (firstOccurrences P a).flatMap (baseOccurrenceDescriptors P)).Nodup
  apply flatMap_disjoint_nodup _ _ (fun b : BaseDescriptor P => P.wire1 b.1 b.2.2.1)
  · exact Finset.nodup_toList _
  · intro a _
    apply flatMap_disjoint_nodup _ _ baseOccurrence
    · exact Finset.nodup_toList _
    · intro x _
      exact baseOccurrenceDescriptors_nodup P x
    · intro x _ b hb
      exact ((baseOccurrenceDescriptors_mem _ _ _).mp hb).1
  · intro a _ b mem
    obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp mem
    have same := ((baseOccurrenceDescriptors_mem P x b).mp hb).1
    exact ((firstOccurrence_mem P (baseOccurrence b) a).mp (same.symm ▸ hx)).2

private theorem filterMap_live {A B : Type} (f : A → Option B) (s : A → Prop) [DecidablePred s]
    (h : ∀ a, ¬s a → f a = none) (xs : List A) :
    xs.filterMap f = (xs.filter fun a => decide (s a)).filterMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases live : s a
    · cases e : f a <;> simp [live,e,ih]
    · simp [live,ih,h]

theorem baseReference_perm_targets (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    (baseReference c J r).Perm ((baseByTargets c J r).filterMap (emitBaseDescriptor c J r)) := by
  classical
  let P := pairData c J
  let refs := ((Finset.univ : Finset (BaseDescriptor P)).filter
    (fun b => Popout.oddBit (P.k1_pos b.1) b.2.2.2 = false)).toList
  let live := (baseDescriptorLive (c := c) (J := J) r)
  have zero (b : BaseDescriptor P) (absent : ¬ live b) : emitBaseDescriptor c J r b = none := by
    by_cases h : retActive c J r (P.wire1 b.1 b.2.2.1) = true
    · have unselected : b.2.2.1 ∉ b.2.1.val := fun yes => absent ⟨yes,h⟩
      simp [emitBaseDescriptor,firstBaseTerm,h,unselected,P]
    · simp [emitBaseDescriptor,firstBaseTerm,h,P]
  have chart : (refs.filter fun b => decide (live b)).Perm (baseByTargets c J r) := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (baseByTargets_nodup c J r)).mpr
    intro b
    rw [baseByTargets_mem]
    simp [live]
  change (refs.filterMap (emitBaseDescriptor c J r)).Perm _
  rw [filterMap_live _ live zero]
  exact chart.filterMap _

def baseRetirementPart (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : ActiveY c J) (active : retActive c J r a = true) : Poly (Sym c) :=
  let P := pairData c J
  (firstOccurrences P a).flatMap fun x =>
    (bEdges (P.k1_pos x.1) x.2.1).map fun e =>
      let recv := recvOr c J (.retM r J a.val (mono1 c J x.1))
      let z := P.k1coord x.1 x.2.1
      [recv (z e.1),recv (z e.2),.ret ⟨J,⟨(r,a),active⟩⟩]

theorem baseReference_perm_retirementPart (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    (baseReference c J r).Perm
      ((activeRetirementTargets c J r).attach.flatMap (fun a =>
        baseRetirementPart c J r a.val (by simpa [activeRetirementTargets] using a.property))) := by
  apply (baseReference_perm_targets c J r).trans
  rw [baseByTargets,List.filterMap_flatMap]
  let P := pairData c J
  have route (a : ActiveY c J) (mem : a ∈ activeRetirementTargets c J r) :
      ((firstOccurrences P a).flatMap (baseOccurrenceDescriptors P)).filterMap (emitBaseDescriptor c J r) =
        baseRetirementPart c J r a (by simpa [activeRetirementTargets] using mem) := by
    rw [List.filterMap_flatMap]
    change (firstOccurrences P a).flatMap (fun x =>
      (baseOccurrenceDescriptors P x).filterMap (emitBaseDescriptor c J r)) = _
    unfold baseRetirementPart
    apply List.flatMap_congr
    intro x hx
    obtain ⟨sel,eq⟩ := (firstOccurrence_mem P x a).mp hx
    have live : retActive c J r a = true := by simpa [activeRetirementTargets] using mem
    simp only [baseOccurrenceDescriptors,bEdges,List.filterMap_map,List.map_map,Function.comp_def]
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro u _
    change firstBaseTerm c J r (P.wire1 x.1 x.2.2) x.1 x.2.1 x.2.2 u = _
    have eq' : (pairData c J).wire1 x.1 x.2.2 = a := eq
    rw [eq,firstBaseTerm,dite_eq_left live,ite_eq_left (And.intro sel eq')]
    rfl
  apply List.Perm.of_eq
  have h (xs : List (ActiveY c J)) (sub : xs ⊆ activeRetirementTargets c J r) :
      (xs.flatMap (fun a => ((firstOccurrences P a).flatMap
        (baseOccurrenceDescriptors P)).filterMap (emitBaseDescriptor c J r))) =
      xs.attach.flatMap (fun a =>
        baseRetirementPart c J r a.val (by simpa [activeRetirementTargets] using sub a.property)) := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons,List.attach_cons,List.flatMap_map]
      exact congrArg₂ List.append (route a (sub (by simp))) (ih (fun _ ha => sub (List.mem_cons_of_mem _ ha)))
  exact h _ (fun _ hx => hx)

private theorem flatMap_chart_nodup {A B C : Type} (keys : List A) (f : A → List B)
    (inputKey : A → C) (outputKey : B → C) (inj : Function.Injective inputKey)
    (dk : keys.Nodup) (df : ∀ x ∈ keys, (f x).Nodup)
    (recover : ∀ x ∈ keys, ∀ b ∈ f x, outputKey b = inputKey x) : (keys.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨df,?_⟩
  rw [List.pairwise_iff_get]
  intro i j ij
  apply List.disjoint_left.mpr
  intro b bi bj
  have eq := (recover (keys.get i) (List.get_mem _ _) b bi).symm.trans
    (recover (keys.get j) (List.get_mem _ _) b bj)
  exact (ne_of_lt ij) (dk.injective_get (inj eq))

theorem switchOccurrenceDescriptors_nodup (P : PairData) (x : FirstOccurrence P) :
    (switchOccurrenceDescriptors P x).Nodup := by
  unfold switchOccurrenceDescriptors
  apply flatMap_chart_nodup _ _ Fin.val (fun b : SwitchDescriptor P => b.2.1.val) Fin.val_injective
    (Finset.nodup_toList _)
  · intro label _
    apply flatMap_chart_nodup _ _ ZMod.val (fun b : SwitchDescriptor P => b.1.2.2.2.val)
      (ZMod.val_injective _) evenCoords_nodup
    · intro u _
      apply List.nodup_cons.mpr
      constructor
      · intro h
        simp only [List.mem_singleton] at h
        have bit := congrArg (fun b : SwitchDescriptor P => b.2.2) h
        cases bit
      · simp
    · intro u _ b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl <;> rfl
  · intro label _ b hb
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl <;> rfl

def switchByTargets (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    List (SwitchDescriptor (pairData c J)) :=
  (activeRetirementTargets c J r).flatMap fun a =>
    (firstOccurrences (pairData c J) a).flatMap (switchOccurrenceDescriptors (pairData c J))

theorem switchByTargets_mem (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (b : SwitchDescriptor (pairData c J)) :
    b ∈ switchByTargets c J r ↔
      Popout.oddBit ((pairData c J).k1_pos b.1.1) b.1.2.2.2 = false ∧
      (baseDescriptorLive r b.1 ∧ b.2.1 ∈ b.1.2.1.val) := by
  unfold switchByTargets
  simp only [List.mem_flatMap,activeRetirementTargets,Finset.mem_toList,Finset.mem_filter,
    Finset.mem_univ,true_and,firstOccurrence_mem,switchOccurrenceDescriptors_mem]
  constructor
  · rintro ⟨a,active,x,⟨selected,target⟩,rfl,even,label⟩
    exact ⟨even,⟨selected,target.symm ▸ active⟩,label⟩
  · rintro ⟨even,⟨selected,active⟩,label⟩
    exact ⟨_,active,baseOccurrence b.1,⟨selected,rfl⟩,rfl,even,label⟩

theorem switchByTargets_nodup (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    (switchByTargets c J r).Nodup := by
  let P := pairData c J
  change ((activeRetirementTargets c J r).flatMap fun a =>
    (firstOccurrences P a).flatMap (switchOccurrenceDescriptors P)).Nodup
  apply flatMap_disjoint_nodup _ _ (fun b : SwitchDescriptor P => P.wire1 b.1.1 b.1.2.2.1)
  · exact Finset.nodup_toList _
  · intro a _
    apply flatMap_disjoint_nodup _ _ (fun b : SwitchDescriptor P => baseOccurrence b.1)
    · exact Finset.nodup_toList _
    · intro x _
      exact switchOccurrenceDescriptors_nodup P x
    · intro x _ b hb
      exact ((switchOccurrenceDescriptors_mem _ _ _).mp hb).1
  · intro a _ b mem
    obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp mem
    have same := ((switchOccurrenceDescriptors_mem P x b).mp hb).1
    exact ((firstOccurrence_mem P (baseOccurrence b.1) a).mp (same.symm ▸ hx)).2

theorem switchReference_perm_targets (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    (switchReference c J r).Perm ((switchByTargets c J r).filterMap (emitSwitchDescriptor c J r)) := by
  classical
  let P := pairData c J
  let refs := ((Finset.univ : Finset (SwitchDescriptor P)).filter
    (fun b => Popout.oddBit (P.k1_pos b.1.1) b.1.2.2.2 = false)).toList
  let live := fun b : SwitchDescriptor P => baseDescriptorLive r b.1 ∧ b.2.1 ∈ b.1.2.1.val
  have zero (b : SwitchDescriptor P) (absent : ¬ live b) : emitSwitchDescriptor c J r b = none := by
    by_cases h : retActive c J r ((pairData c J).wire1 b.1.1 b.1.2.2.1) = true
    · by_cases selected : b.1.2.2.1 ∈ b.1.2.1.val
      · have label : b.2.1 ∉ b.1.2.1.val := fun yes => absent ⟨⟨selected,h⟩,yes⟩
        simp [emitSwitchDescriptor,firstSwitchTerm,h,selected,label]
      · simp [emitSwitchDescriptor,firstSwitchTerm,h,selected]
    · simp [emitSwitchDescriptor,firstSwitchTerm,h]
  have chart : (refs.filter fun b => decide (live b)).Perm (switchByTargets c J r) := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (switchByTargets_nodup c J r)).mpr
    intro b
    rw [switchByTargets_mem]
    simp [live]
  change (refs.filterMap (emitSwitchDescriptor c J r)).Perm _
  rw [filterMap_live _ live zero]
  exact chart.filterMap _

def switchRetirementPart (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : ActiveY c J) (active : retActive c J r a = true) : Poly (Sym c) :=
  let P := pairData c J
  (firstOccurrences P a).flatMap fun x =>
    x.2.1.val.toList.flatMap fun label =>
      (switchCoords (P.k1_pos x.1) x.2.1).map fun e =>
        let recv := recvOr c J (.retM r J a.val (mono1 c J x.1))
        let z := P.k1coord x.1 x.2.1
        [recv (P.labelLit1 x.1 label),recv (z e.1),recv (z e.2),.ret ⟨J,⟨(r,a),active⟩⟩]

theorem switchReference_perm_retirementPart (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    (switchReference c J r).Perm
      ((activeRetirementTargets c J r).attach.flatMap (fun a =>
        switchRetirementPart c J r a.val (by simpa [activeRetirementTargets] using a.property))) := by
  apply (switchReference_perm_targets c J r).trans
  rw [switchByTargets,List.filterMap_flatMap]
  let P := pairData c J
  have route (a : ActiveY c J) (mem : a ∈ activeRetirementTargets c J r) :
      ((firstOccurrences P a).flatMap (switchOccurrenceDescriptors P)).filterMap (emitSwitchDescriptor c J r) =
        switchRetirementPart c J r a (by simpa [activeRetirementTargets] using mem) := by
    rw [List.filterMap_flatMap]
    change (firstOccurrences P a).flatMap (fun x =>
      (switchOccurrenceDescriptors P x).filterMap (emitSwitchDescriptor c J r)) = _
    unfold switchRetirementPart
    apply List.flatMap_congr
    intro x hx
    obtain ⟨sel,eq⟩ := (firstOccurrence_mem P x a).mp hx
    have live : retActive c J r a = true := by simpa [activeRetirementTargets] using mem
    simp only [switchOccurrenceDescriptors,switchCoords,List.filterMap_flatMap,List.map_flatMap]
    apply List.flatMap_congr
    intro label hl
    have hLabel := Finset.mem_toList.mp hl
    apply List.flatMap_congr
    intro u _
    have eq' : (pairData c J).wire1 x.1 x.2.2 = a := eq
    let K := (pairData c J).catK1 x.1 x.2.1
    let recv := recvOr c J (.retM r J a.val (mono1 c J x.1))
    let z := (pairData c J).k1coord x.1 x.2.1
    have emit (aba : Bool) : emitSwitchDescriptor c J r ⟨⟨x.1,x.2.1,x.2.2,u⟩,label,aba⟩ =
        if K.B u = (K.A*K.B*K.A) u then none else
          some [recv ((pairData c J).labelLit1 x.1 label),recv (z u),
            recv (z (if aba then (K.A*K.B*K.A) u else K.B u)),.ret ⟨J,⟨(r,a),live⟩⟩] := by
      change firstSwitchTerm c J r (P.wire1 x.1 x.2.2) x.1 x.2.1 x.2.2 label u aba = _
      rw [eq,firstSwitchTerm]
      dsimp only
      rw [dite_eq_left live]
      change (if x.2.2 ∈ x.2.1.val ∧ (pairData c J).wire1 x.1 x.2.2 = a ∧ label ∈ x.2.1.val ∧
        K.B u ≠ (K.A*K.B*K.A) u then _ else _) = _
      by_cases inactive : K.B u = (K.A*K.B*K.A) u
      · simp [inactive]
      · rw [ite_eq_left ⟨sel,eq',hLabel,inactive⟩,ite_eq_right inactive]
    have chart : Popout.catReg (P.k1_pos x.1) x.2.1 = K := rfl
    by_cases inactive : K.B u = (K.A*K.B*K.A) u
    · simp only [List.filterMap_cons,emit,chart,inactive,ite_true,List.filterMap_nil,List.map_nil]
    · simp only [List.filterMap_cons,emit,chart,inactive,ite_false,List.filterMap_nil,
        Bool.false_eq_true,ite_true,List.map_cons,List.map_nil]
      rfl
  apply List.Perm.of_eq
  have h (xs : List (ActiveY c J)) (sub : xs ⊆ activeRetirementTargets c J r) :
      (xs.flatMap (fun a => ((firstOccurrences P a).flatMap
        (switchOccurrenceDescriptors P)).filterMap (emitSwitchDescriptor c J r))) =
      xs.attach.flatMap (fun a =>
        switchRetirementPart c J r a.val (by simpa [activeRetirementTargets] using sub a.property)) := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons,List.attach_cons,List.flatMap_map]
      exact congrArg₂ List.append (route a (sub (by simp))) (ih (fun _ ha => sub (List.mem_cons_of_mem _ ha)))
  exact h _ (fun _ hx => hx)

private theorem flatMap_pair_perm {A B : Type} (xs : List A) (f g : A → List B) :
    (xs.flatMap f ++ xs.flatMap g).Perm (xs.flatMap fun a => f a ++ g a) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    have shift : (as.flatMap f ++ g a ++ as.flatMap g).Perm
        (g a ++ as.flatMap f ++ as.flatMap g) := List.perm_append_comm.append_right _
    have normalized : (as.flatMap f ++ (g a ++ as.flatMap g)).Perm
        (g a ++ (as.flatMap f ++ as.flatMap g)) := by
      simpa only [List.append_assoc] using shift
    exact normalized.trans (ih.append_left (g a))

abbrev ActiveRetirement (c : ActiveChain) (J : Fin (nPairs c)) :=
  {x : Ret × ActiveY c J // retActive c J x.1 x.2 = true}

def taggedRetirements (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) : List (ActiveRetirement c J) :=
  (activeRetirementTargets c J r).attach.map (fun a => ⟨(r,a.val),by
    simpa [activeRetirementTargets] using a.property⟩)

private theorem parts_perm_writer (c : ActiveChain) (J : Fin (nPairs c))
    (r : Ret) (a : ActiveY c J) (active : retActive c J r a = true)
    (first : r = .w0Z ∨ r = .w1X) :
    (baseRetirementPart c J r a active ++ switchRetirementPart c J r a active).Perm
      (Bank.mul (retFrame c J ⟨(r,a),active⟩) (lit (.ret ⟨J,⟨(r,a),active⟩⟩))) := by
  apply List.Perm.trans _ (retireTerms_perm c J ⟨(r,a),active⟩)
  have frame : retireTerms c J ⟨(r,a),active⟩ =
      (firstRetireTerms c J r a).map (fun term => term ++ [.ret ⟨J,⟨(r,a),active⟩⟩]) := by
    rcases first with rfl|rfl <;> rfl
  rw [frame]
  simp only [baseRetirementPart,switchRetirementPart,firstRetireTerms,m1Terms,Manuscript.rename,
    List.map_flatMap,List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append]
  exact flatMap_pair_perm _ _ _

private theorem reference_parts_perm_tag (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (first : r = .w0Z ∨ r = .w1X) :
    (baseReference c J r ++ switchReference c J r).Perm
       ((taggedRetirements c J r).flatMap fun x =>
         Bank.mul (retFrame c J x) (lit (.ret ⟨J,x⟩))) := by
  let xs := (activeRetirementTargets c J r).attach
  let active (a : {a // a ∈ activeRetirementTargets c J r}) : retActive c J r a.val = true := by
    simpa [activeRetirementTargets] using a.property
  let f := fun a => baseRetirementPart c J r a.val (active a)
  let g := fun a => switchRetirementPart c J r a.val (active a)
  have regroup : (baseReference c J r ++ switchReference c J r).Perm (xs.flatMap f ++ xs.flatMap g) :=
    (baseReference_perm_retirementPart c J r).append (switchReference_perm_retirementPart c J r)
  apply regroup.trans
  apply (flatMap_pair_perm xs f g).trans
  rw [taggedRetirements,List.flatMap_map]
  apply (List.Perm.refl _).flatMap
  intro a _
  exact parts_perm_writer c J r a.val (active a) first

def firstWriterTargets (c : ActiveChain) (J : Fin (nPairs c)) : List (ActiveRetirement c J) :=
  (Finset.univ.filter (fun x : ActiveRetirement c J => x.val.1 = .w0Z ∨ x.val.1 = .w1X)).toList

private theorem taggedRetirements_mem (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : ActiveRetirement c J) : a ∈ taggedRetirements c J r ↔ a.val.1 = r := by
  rcases a with ⟨⟨tag,a⟩,h⟩
  rw [taggedRetirements,List.mem_map]
  constructor
  · rintro ⟨b,_,e⟩
    exact (congrArg (fun x : ActiveRetirement c J => x.val.1) e).symm
  · rintro rfl
    have found : a ∈ activeRetirementTargets c J tag := by simpa [activeRetirementTargets] using h
    exact ⟨⟨a,found⟩,List.mem_attach _ _,rfl⟩

private theorem taggedRetirements_nodup (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) :
    (taggedRetirements c J r).Nodup := by
  apply List.Nodup.map _ ((Finset.nodup_toList _).attach)
  intro a b h
  exact Subtype.ext (congrArg (fun x : ActiveRetirement c J => x.val.2) h)

theorem firstRetirementReference_perm_filteredWriter (c : ActiveChain) (J : Fin (nPairs c)) :
    (firstRetirementReference c J).Perm
      ((firstWriterTargets c J).flatMap fun x => Bank.mul (retFrame c J x) (lit (.ret ⟨J,x⟩))) := by
  have targets : (taggedRetirements c J .w0Z ++ taggedRetirements c J .w1X).Perm
      (firstWriterTargets c J) := by
    apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
    · intro a
      simp only [List.mem_append,taggedRetirements_mem,
        Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
    · rw [List.nodup_append]
      refine ⟨taggedRetirements_nodup _ _ _,taggedRetirements_nodup _ _ _,?_⟩
      intro a ha b hb same
      subst b
      rw [taggedRetirements_mem] at ha hb
      cases ha.symm.trans hb
  have refs := (reference_parts_perm_tag c J .w0Z (Or.inl rfl)).append
    (reference_parts_perm_tag c J .w1X (Or.inr rfl))
  apply refs.trans
  rw [← List.flatMap_append]
  exact targets.flatMap (fun x _ => List.Perm.refl (Bank.mul (retFrame c J x) (lit (.ret ⟨J,x⟩))))

end

end DepthReduction.Uniform.TerminalMergeSchedule
