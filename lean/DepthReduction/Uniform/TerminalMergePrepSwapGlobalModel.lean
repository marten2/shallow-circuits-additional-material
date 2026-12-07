module

public import DepthReduction.Uniform.TerminalMergePrepSwapInnerWriteBank

/-! # The common logical coordinates of the parallel controlled swaps -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Efficient ControlledSwap

noncomputable section

set_option backward.isDefEq.respectTransparency false

def localSwapCtl (c : ActiveChain) : Bool → Fin (nPairs c) → Type
  | false, J => (pairData c J).OuterCtl
  | true, J => (pairData c J).InnerCtl

def localSwapPair (c : ActiveChain) : Bool → Fin (nPairs c) → Type
  | false, J => (pairData c J).OuterPair
  | true, J => (pairData c J).InnerPair

instance localSwapCtlFin (c : ActiveChain) (inner : Bool) (J : Fin (nPairs c)) :
    Fintype (localSwapCtl c inner J) := by
  cases inner
  · exact inferInstanceAs (Fintype (pairData c J).OuterCtl)
  · exact inferInstanceAs (Fintype (pairData c J).InnerCtl)

instance localSwapPairFin (c : ActiveChain) (inner : Bool) (J : Fin (nPairs c)) :
    Fintype (localSwapPair c inner J) := by
  cases inner
  · exact inferInstanceAs (Fintype (pairData c J).OuterPair)
  · exact inferInstanceAs (Fintype (pairData c J).InnerPair)

abbrev globalSwapCtl (c : ActiveChain) (inner : Bool) :=
  Σ J : Fin (nPairs c), localSwapCtl c inner J

abbrev globalSwapPair (c : ActiveChain) (inner : Bool) :=
  Σ J : Fin (nPairs c), localSwapPair c inner J

def localSwapControls (c : ActiveChain) :
    (inner : Bool) → (J : Fin (nPairs c)) → localSwapPair c inner J → List (localSwapCtl c inner J)
  | false, J => (pairData c J).outerControls
  | true, J => (pairData c J).innerControls

def globalSwapControls (c : ActiveChain) (inner : Bool) (d : globalSwapPair c inner) :
    List (globalSwapCtl c inner) :=
  (localSwapControls c inner d.1 d.2).map (Sigma.mk d.1)

def localSwapResource (c : ActiveChain) :
    (inner : Bool) → (J : Fin (nPairs c)) →
      ControlledSwap.Raw (localSwapCtl c inner J) (localSwapPair c inner J) ↪ (pairData c J).Res
  | false, J => (pairData c J).outerEa
  | true, J => (pairData c J).innerEa

def globalSwapSlot (c : ActiveChain) (inner : Bool) :
    ControlledSwap.Raw (globalSwapCtl c inner) (globalSwapPair c inner) →
      Σ J : Fin (nPairs c), ControlledSwap.Raw (localSwapCtl c inner J) (localSwapPair c inner J)
  | .inl (.inl ⟨J,a⟩) => ⟨J,.inl (.inl a)⟩
  | .inl (.inr ⟨J,a⟩) => ⟨J,.inl (.inr a)⟩
  | .inr ⟨J,a⟩ => ⟨J,.inr a⟩

private theorem globalSwapSlot_injective (c : ActiveChain) (inner : Bool) :
    Function.Injective (globalSwapSlot c inner) := by
  intro a b eq
  have inv : ∀ z, (match globalSwapSlot c inner z with
      | ⟨J,.inl (.inl x)⟩ => Sum.inl (Sum.inl ⟨J,x⟩)
      | ⟨J,.inl (.inr x)⟩ => Sum.inl (Sum.inr ⟨J,x⟩)
      | ⟨J,.inr x⟩ => Sum.inr ⟨J,x⟩) = z := by
    rintro ((⟨J,x⟩ | ⟨J,x⟩) | ⟨J,x⟩) <;> rfl
  have same := congrArg (fun z :
      Σ J : Fin (nPairs c), ControlledSwap.Raw (localSwapCtl c inner J) (localSwapPair c inner J) =>
      match z with
      | ⟨J,.inl (.inl x)⟩ => Sum.inl (Sum.inl (⟨J,x⟩ : globalSwapCtl c inner))
      | ⟨J,.inl (.inr x)⟩ => Sum.inl (Sum.inr (⟨J,x⟩ : globalSwapPair c inner))
      | ⟨J,.inr x⟩ => Sum.inr (⟨J,x⟩ : globalSwapPair c inner)) eq
  exact (inv a).symm.trans (same.trans (inv b))

/-- The two sites of each pair and its controls occupy the actual pair
resource wires. The embedding neither assumes fresh controls nor allocates
extra copies of input wires. -/
def globalSwapResource (c : ActiveChain) (inner : Bool) :
    ControlledSwap.Raw (globalSwapCtl c inner) (globalSwapPair c inner) ↪ Res c where
  toFun x :=
    let site := globalSwapSlot c inner x
    .inl ⟨site.1,localSwapResource c inner site.1 site.2⟩
  inj' := by
    intro x y eq
    apply globalSwapSlot_injective c inner
    change (Sum.inl ⟨(globalSwapSlot c inner x).1,
      localSwapResource c inner (globalSwapSlot c inner x).1 (globalSwapSlot c inner x).2⟩ : Res c) =
      .inl ⟨(globalSwapSlot c inner y).1,
        localSwapResource c inner (globalSwapSlot c inner y).1 (globalSwapSlot c inner y).2⟩ at eq
    generalize globalSwapSlot c inner x = a at eq ⊢
    generalize globalSwapSlot c inner y = b at eq ⊢
    obtain ⟨J,a⟩ := a
    obtain ⟨K,b⟩ := b
    obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp (Sum.inl.inj eq)
    exact congrArg (Sigma.mk J) ((localSwapResource c inner J).injective (eq_of_heq same))

theorem globalSwapResource_local (c : ActiveChain) (inner : Bool) (J : Fin (nPairs c))
    (z : ControlledSwap.Raw (localSwapCtl c inner J) (localSwapPair c inner J)) :
    globalSwapResource c inner (Sum.map (Sum.map (Sigma.mk J) (Sigma.mk J)) (Sigma.mk J) z) =
      .inl ⟨J,localSwapResource c inner J z⟩ := by
  rcases z with (a | b) | d <;> rfl

/-- The indexed manuscript phase bank for either swap stage, with one
term per control occurrence rather than per distinct control. -/
def manuscriptSwapPhaseBank (c : ActiveChain) (inner : Bool) : Poly (Res c) :=
  (List.finRange (nPairs c)).flatMap fun J =>
    (CoherentWrite.controls (B := localSwapPair c inner J)).flatMap fun d =>
      (localSwapControls c inner J d).map fun a =>
        [.inl ⟨J,localSwapResource c inner J (.inl (.inr d))⟩,
         .inl ⟨J,localSwapResource c inner J (.inl (.inl a))⟩,
         .inl ⟨J,localSwapResource c inner J (.inr d)⟩]

private theorem globalSwapPair_controls (c : ActiveChain) (inner : Bool) :
    (CoherentWrite.controls (B := globalSwapPair c inner)).Perm
      ((List.finRange (nPairs c)).sigma fun J => CoherentWrite.controls (B := localSwapPair c inner J)) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    ((List.nodup_finRange _).sigma fun _ => Finset.nodup_toList _)).mpr
  rintro ⟨J,d⟩
  simp [CoherentWrite.controls,List.mem_sigma]

theorem controlledSwapPolynomial_terms {C D : Type} (controls : D → List C) (ds : List D) :
    CoherentWrite.polynomial (ControlledSwap.rows controls) ds =
      ds.flatMap fun d => (controls d).map fun a => [.inl (.inr d),.inl (.inl a),.inr d] := by
  unfold CoherentWrite.polynomial CoherentWrite.row ControlledSwap.rows Bank.sum Bank.mul Bank.lit
  simp only [List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id_eq,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.map_map,List.singleton_append,List.map_cons,List.map_nil]
  rfl

theorem manuscriptSwapPhaseBank_perm_global (c : ActiveChain) (inner : Bool) :
    (manuscriptSwapPhaseBank c inner).Perm
      (rename (globalSwapResource c inner)
        (CoherentWrite.polynomial (ControlledSwap.rows (globalSwapControls c inner)) CoherentWrite.controls)) := by
  rw [controlledSwapPolynomial_terms]
  let term (d : globalSwapPair c inner) (a : globalSwapCtl c inner) : List (Res c) :=
    [globalSwapResource c inner (.inl (.inr d)),globalSwapResource c inner (.inl (.inl a)),
      globalSwapResource c inner (.inr d)]
  let row (d : globalSwapPair c inner) := (globalSwapControls c inner d).map (term d)
  have matrix : rename (globalSwapResource c inner)
      (CoherentWrite.controls.flatMap fun d =>
        (globalSwapControls c inner d).map fun a => [.inl (.inr d),.inl (.inl a),.inr d]) =
      (CoherentWrite.controls (B := globalSwapPair c inner)).flatMap row := by
    simp only [rename,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,List.map_cons,List.map_nil,term,row]
  have unfoldRows : ((List.finRange (nPairs c)).sigma
      (fun J => CoherentWrite.controls (B := localSwapPair c inner J))).flatMap row = manuscriptSwapPhaseBank c inner := by
    unfold List.sigma manuscriptSwapPhaseBank
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro J _
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro d _
    simp only [row,globalSwapControls,List.map_map,Function.comp_def,term]
    rfl
  rw [matrix,← unfoldRows]
  exact (globalSwapPair_controls c inner).symm.flatMap (fun _ _ => List.Perm.refl _)

theorem manuscriptInnerSwapBank_perm_global (c : ActiveChain) :
    (manuscriptInnerSwapBank c).Perm
      (rename (globalSwapResource c true)
        (CoherentWrite.polynomial (ControlledSwap.rows (globalSwapControls c true)) CoherentWrite.controls)) := by
  have same : manuscriptInnerSwapBank c = manuscriptSwapPhaseBank c true := by
    unfold manuscriptInnerSwapBank manuscriptSwapPhaseBank
    apply List.flatMap_congr
    intro J _
    have controls : (CoherentWrite.controls (B := localSwapPair c true J)) =
        (Finset.univ : Finset (pairData c J).InnerPair).toList := by
      apply congrArg Finset.toList
      ext d
      simp [CoherentWrite.controls]
    rw [controls]
    rfl
  rw [same]
  exact manuscriptSwapPhaseBank_perm_global c true

/-- The semantic site behind each global low/high pair. -/
def globalSwapSite (c : ActiveChain) : (inner : Bool) → globalSwapPair c inner → CatalystSwapSite c
  | false, ⟨J,d⟩ => outerCatalystSwap J d
  | true, ⟨J,d⟩ => innerCatalystSwap J d

theorem manuscriptSwapSites_perm_global (c : ActiveChain) (inner : Bool) :
    (manuscriptSwapSites c inner).Perm
      ((CoherentWrite.controls (B := globalSwapPair c inner)).map (globalSwapSite c inner)) := by
  have shape : (((List.finRange (nPairs c)).sigma fun J =>
      CoherentWrite.controls (B := localSwapPair c inner J)).map (globalSwapSite c inner)) =
      manuscriptSwapSites c inner := by
    unfold List.sigma manuscriptSwapSites
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro J _
    rw [List.map_map]
    cases inner
    · change (CoherentWrite.controls (B := (pairData c J).OuterPair)).map _ =
          ((Finset.univ : Finset (pairData c J).OuterPair).toList).map (outerCatalystSwap J)
      have equal : (CoherentWrite.controls (B := (pairData c J).OuterPair)) =
          ((Finset.univ : Finset (pairData c J).OuterPair).toList) := by
        apply congrArg Finset.toList
        ext d
        simp
      rw [equal]
      rfl
    · change (CoherentWrite.controls (B := (pairData c J).InnerPair)).map _ =
          ((Finset.univ : Finset (pairData c J).InnerPair).toList).map (innerCatalystSwap J)
      have equal : (CoherentWrite.controls (B := (pairData c J).InnerPair)) =
          ((Finset.univ : Finset (pairData c J).InnerPair).toList) := by
        apply congrArg Finset.toList
        ext d
        simp
      rw [equal]
      rfl
  rw [← shape]
  exact ((globalSwapPair_controls c inner).map (globalSwapSite c inner)).symm

theorem globalSwapResource_high (c : ActiveChain) (inner : Bool) (d : globalSwapPair c inner) :
    globalSwapResource c inner (.inr d) = catalystSwapRes (globalSwapSite c inner d) true := by
  cases inner <;> obtain ⟨J,d⟩ := d
  · rcases d with ⟨m,S,u⟩ | ⟨m,S,u⟩ <;> rfl
  · rcases d with ⟨z,S,u⟩
    rfl

theorem globalSwapResource_low (c : ActiveChain) (inner : Bool) (d : globalSwapPair c inner) :
    globalSwapResource c inner (.inl (.inr d)) = catalystSwapRes (globalSwapSite c inner d) false := by
  cases inner <;> obtain ⟨J,d⟩ := d
  · rcases d with ⟨m,S,u⟩ | ⟨m,S,u⟩ <;> rfl
  · rcases d with ⟨z,S,u⟩
    rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
