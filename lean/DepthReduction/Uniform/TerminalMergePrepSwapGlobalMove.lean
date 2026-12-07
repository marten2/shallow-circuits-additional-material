module

public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalLinks
public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalAction
public import DepthReduction.Uniform.TerminalMergePrepSwapOuterWriteTerms

/-! # The global parity permutation is the original pair-local swap -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair Efficient ControlledSwap

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem manuscriptOuterSwapBank_perm_global (c : ActiveChain) :
    (manuscriptOuterSwapBank c).Perm
      (rename (globalSwapResource c false)
        (CoherentWrite.polynomial (ControlledSwap.rows (globalSwapControls c false)) CoherentWrite.controls)) := by
  have same : manuscriptOuterSwapBank c = manuscriptSwapPhaseBank c false := by
    unfold manuscriptOuterSwapBank manuscriptSwapPhaseBank
    apply List.flatMap_congr
    intro J _
    have controls : (CoherentWrite.controls (B := localSwapPair c false J)) =
        (Finset.univ : Finset (pairData c J).OuterPair).toList := by
      apply congrArg Finset.toList
      ext d
      simp
    rw [controls]
    rfl
  rw [same]
  exact manuscriptSwapPhaseBank_perm_global c false

def globalSwapLocalIn (c : ActiveChain) (inner : Bool) (J : Fin (nPairs c)) :
    ControlledSwap.Raw (localSwapCtl c inner J) (localSwapPair c inner J) →
      ControlledSwap.Raw (globalSwapCtl c inner) (globalSwapPair c inner) :=
  Sum.map (Sum.map (Sigma.mk J) (Sigma.mk J)) (Sigma.mk J)

/-- The aggregated controls only read the wires of their own pair. -/
theorem globalSwapMoved_local (c : ActiveChain) (inner : Bool)
    (x : ControlledSwap.Raw (globalSwapCtl c inner) (globalSwapPair c inner) → Bool)
    (J : Fin (nPairs c)) :
    ControlledSwap.moved (globalSwapControls c inner) x ∘ globalSwapLocalIn c inner J =
      ControlledSwap.moved (localSwapControls c inner J) (x ∘ globalSwapLocalIn c inner J) := by
  have fire (d : localSwapPair c inner J) :
      ControlledSwap.fire (globalSwapControls c inner) x ⟨J,d⟩ =
        ControlledSwap.fire (localSwapControls c inner J) (x ∘ globalSwapLocalIn c inner J) d := by
    simp only [ControlledSwap.fire,globalSwapControls,List.map_map,Function.comp_def,globalSwapLocalIn,
      Sum.map_inl]
  funext z
  rcases z with (a | d) | d
  · rfl
  · change (if ControlledSwap.fire (globalSwapControls c inner) x ⟨J,d⟩ then _ else _) = _
    rw [fire d]
    rfl
  · change (if ControlledSwap.fire (globalSwapControls c inner) x ⟨J,d⟩ then _ else _) = _
    rw [fire d]
    rfl

def globalSwapMove {W : Type} (c : ActiveChain) (inner : Bool) (place : Res c ↪ W) (x : W → Bool) : W → Bool :=
  let e := (globalSwapResource c inner).trans place
  glue e (ControlledSwap.moved (globalSwapControls c inner) (x ∘ e)) x

/-- The placed basis action on a pair reads its original manuscript wire map. -/
def manuscriptPairSwapWord (P : Manuscript.Pair.PairData) (inner : Bool) (x : P.Res → Bool) : P.Res → Bool :=
  fun i => if inner then P.innerSwMap (P.withZeroData x) i.val else P.outerSwMap (P.withZeroData x) i.val

theorem globalSwapMove_pair {W : Type} (c : ActiveChain) (inner : Bool) (place : Res c ↪ W)
    (x : W → Bool) (J : Fin (nPairs c)) (r : (pairData c J).Res) :
    globalSwapMove c inner place x (place (.inl ⟨J,r⟩)) =
      manuscriptPairSwapWord (pairData c J) inner (fun a => x (place (.inl ⟨J,a⟩))) r := by
  let e := (globalSwapResource c inner).trans place
  let g := localSwapResource c inner J
  let y (a : (pairData c J).Res) := x (place (.inl ⟨J,a⟩))
  let v := ControlledSwap.moved (globalSwapControls c inner) (x ∘ e)
  let u := ControlledSwap.moved (localSwapControls c inner J) (y ∘ g)
  have read : (x ∘ e) ∘ globalSwapLocalIn c inner J = y ∘ g := by
    funext a
    change x (place (globalSwapResource c inner (globalSwapLocalIn c inner J a))) =
      x (place (.inl ⟨J,g a⟩))
    rw [globalSwapLocalIn,globalSwapResource_local]
  have same : v ∘ globalSwapLocalIn c inner J = u := by
    change ControlledSwap.moved _ (x ∘ e) ∘ globalSwapLocalIn c inner J = _
    rw [globalSwapMoved_local,read]
  have h : glue e v x (place (.inl ⟨J,r⟩)) = glue g u y r := by
    by_cases active : r ∈ Set.range g
    · obtain ⟨a,rfl⟩ := active
      have index : e (globalSwapLocalIn c inner J a) = place (.inl ⟨J,g a⟩) := by
        change place (globalSwapResource c inner (globalSwapLocalIn c inner J a)) = _
        rw [globalSwapLocalIn,globalSwapResource_local]
      rw [← index,glue_e,glue_e]
      exact congrFun same a
    · have off : place (.inl ⟨J,r⟩) ∉ Set.range e := by
        rintro ⟨q,hq⟩
        have Eq := Sum.inl.inj (place.injective hq)
        change (⟨(globalSwapSlot c inner q).1,localSwapResource c inner
          (globalSwapSlot c inner q).1 (globalSwapSlot c inner q).2⟩ : PairRes c) = ⟨J,r⟩ at Eq
        obtain ⟨same,loc⟩ := Sigma.mk.inj_iff.mp Eq
        cases same
        exact active ⟨(globalSwapSlot c inner q).2,eq_of_heq loc⟩
      rw [glue_out _ _ _ _ off,glue_out _ _ _ _ active]
  change glue e v x _ = _
  rw [h]
  cases inner
  · exact (pairData c J).outerSw_key y r
  · exact (pairData c J).innerSw_key y r

theorem globalSwapMove_off_pairs {W : Type} (c : ActiveChain) (inner : Bool) (place : Res c ↪ W)
    (x : W → Bool) (w : W) (outside : ∀ a : PairRes c, place (.inl a) ≠ w) :
    globalSwapMove c inner place x w = x w := by
  apply glue_out
  rintro ⟨z,h⟩
  exact outside ⟨(globalSwapSlot c inner z).1,
    localSwapResource c inner (globalSwapSlot c inner z).1 (globalSwapSlot c inner z).2⟩ h

end

end DepthReduction.Uniform.TerminalMergeReceiver
