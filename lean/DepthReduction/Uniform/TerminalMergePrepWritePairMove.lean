module

public import DepthReduction.Uniform.TerminalMergePrepWritePairMap

/-! # The simultaneous physical write restricts to the manuscript on each pair -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The all-target move has no dependence on the enumeration or its instances. -/
private def coherentAllMove {A B : Type} (f : (A → Bool) → B → Bool) (x : A ⊕ B → Bool) :
    A ⊕ B → Bool :=
  Sum.elim (x ∘ Sum.inl) fun q => xor (x (.inr q)) (f (x ∘ Sum.inl) q)

private theorem coherentMove_all {A B : Type} [DecidableEq B] [Fintype B]
    (f : (A → Bool) → B → Bool) (x : A ⊕ B → Bool) :
    CoherentWrite.move f CoherentWrite.controls x = coherentAllMove f x := by
  funext z
  cases z with
  | inl a => rfl
  | inr b =>
    have hb : b ∈ (CoherentWrite.controls : List B) := Finset.mem_toList.mpr (Finset.mem_univ _)
    simp only [CoherentWrite.move,coherentAllMove,Sum.elim_inr,ite_eq_left hb]

private def localWriteValue (P : PairData) (x : P.Res → Bool) : P.KinW ⊕ P.RecT → Bool :=
  coherentAllMove (CoherentWrite.values P.uFRows) (x ∘ P.uFEa)

private theorem localWriteValue_glue (P : PairData) (x : P.Res → Bool) (r : P.Res) :
    glue P.uFEa (localWriteValue P x) x r = P.uFMap (P.withZeroData x) r.val := by
  have key := P.uF_key x r
  simp only [coherentMove_all] at key
  exact key

private theorem globalWriteMove_local {W : Type} (c : ActiveChain) (place : PairWriteResources c ↪ W)
    (x : W → Bool) (J : Fin (nPairs c)) (z : (pairData c J).KinW ⊕ (pairData c J).RecT) :
    CoherentWrite.move (CoherentWrite.values (globalWriteRows c)) CoherentWrite.controls
      (x ∘ ((globalWriteResource c).trans place)) (Sum.map (Sigma.mk J) (Sigma.mk J) z) =
    localWriteValue (pairData c J) (fun a => x (place ⟨J,a⟩)) z := by
  rw [coherentMove_all]
  cases z with
  | inl a => rfl
  | inr b =>
    simp only [Sum.map_inr,localWriteValue,coherentAllMove,Sum.elim_inr,Function.comp_apply,CoherentWrite.values]
    rw [globalWriteRows,eval_rename]
    rfl

/-- Restrict a global placement through a dependent family without computing any
of the member wire types. -/
private theorem glue_sigma_row {I W : Type} {A B R : I → Type}
    (localEmb : ∀ i, A i ⊕ B i ↪ R i)
    (whole : (Σ i,A i) ⊕ (Σ i,B i) ↪ Σ i,R i)
    (coord : ∀ i z, whole (Sum.map (Sigma.mk i) (Sigma.mk i) z) = ⟨i,localEmb i z⟩)
    (place : (Σ i,R i) ↪ W) (x : W → Bool)
    (value : (Σ i,A i) ⊕ (Σ i,B i) → Bool) (slot : ∀ i, A i ⊕ B i → Bool)
    (matchValue : ∀ i z, value (Sum.map (Sigma.mk i) (Sigma.mk i) z) = slot i z)
    (i : I) (r : R i) :
    glue (whole.trans place) value x (place ⟨i,r⟩) = glue (localEmb i) (slot i) (fun a => x (place ⟨i,a⟩)) r := by
  by_cases target : r ∈ Set.range (localEmb i)
  · obtain ⟨z,rfl⟩ := target
    have same : (whole.trans place) (Sum.map (Sigma.mk i) (Sigma.mk i) z) = place ⟨i,localEmb i z⟩ :=
      congrArg place (coord i z)
    calc
      _ = value (Sum.map (Sigma.mk i) (Sigma.mk i) z) :=
        (congrArg (glue (whole.trans place) value x) same).symm.trans (glue_e (whole.trans place) value x _)
      _ = _ := (matchValue i z).trans (glue_e (localEmb i) (slot i) _ _).symm
  · have off : place ⟨i,r⟩ ∉ Set.range (whole.trans place) := by
      rintro ⟨v,hv⟩
      have image : whole v = ⟨i,r⟩ := place.injective hv
      have noCoord (j : I) (z : A j ⊕ B j) (eq : whole (Sum.map (Sigma.mk j) (Sigma.mk j) z) = ⟨i,r⟩) : False := by
        rw [coord] at eq
        obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp eq
        exact target ⟨z,eq_of_heq same⟩
      rcases v with ⟨j,a⟩ | ⟨j,b⟩
      · exact noCoord j (.inl a) image
      · exact noCoord j (.inr b) image
    exact (glue_out (whole.trans place) value x _ off).trans
      (glue_out (localEmb i) (slot i) (fun a => x (place ⟨i,a⟩)) r target).symm

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency true in
/-- For every ambient basis word, the global write changes each pair's
resource word exactly by that pair's manuscript permutation. -/
theorem pairUFMove_on_pair {W : Type} (c : ActiveChain) (place : PairWriteResources c ↪ W)
    (x : W → Bool) (J : Fin (nPairs c)) (r : (pairData c J).Res) :
    pairUFMove c place x (place ⟨J,r⟩) =
      (pairData c J).uFMap ((pairData c J).withZeroData (fun a => x (place ⟨J,a⟩))) r.val := by
  let localValue (K : Fin (nPairs c)) : (pairData c K).KinW ⊕ (pairData c K).RecT → Bool :=
    localWriteValue (pairData c K) (fun a => x (place ⟨K,a⟩))
  let value : GlobalWriteIn c ⊕ GlobalWriteOut c → Bool := CoherentWrite.move (CoherentWrite.values (globalWriteRows c)) CoherentWrite.controls
    (x ∘ ((globalWriteResource c).trans place))
  have rows := @glue_sigma_row (Fin (nPairs c)) W
    (fun K => (pairData c K).KinW) (fun K => (pairData c K).RecT) (fun K => (pairData c K).Res)
    (fun K => (pairData c K).uFEa)
    (globalWriteResource c) (globalWriteResource_local c) place x value localValue
    (globalWriteMove_local c place x) J r
  change glue ((globalWriteResource c).trans place) value x (place ⟨J,r⟩) = _
  refine rows.trans ?_
  exact localWriteValue_glue (pairData c J) (fun a => x (place ⟨J,a⟩)) r

theorem pairUFMove_off_pairs {W : Type} (c : ActiveChain) (place : PairWriteResources c ↪ W)
    (x : W → Bool) (q : W) (off : q ∉ Set.range place) :
    pairUFMove c place x q = x q := by
  apply glue_out
  rintro ⟨v,rfl⟩
  exact off ⟨globalWriteResource c v,rfl⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
