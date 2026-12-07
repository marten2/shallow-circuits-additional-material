module

public import DepthReduction.Uniform.TerminalMergeCollectedSeed
public import DepthReduction.Uniform.TerminalMergeCollectedTerminalContract

/-! # Identify the seed operator on the live collected chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Circuit.TerminalChain Manuscript Manuscript.Pair Paper.Composition TerminalOrdinaryElimination

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local instance seedNamedDec (s : RoundState) : DecidableEq (s.old.sum (Elim.elimEmitter.fresh s)).Wire :=
  (s.old.sum (Elim.elimEmitter.fresh s)).decidable

private theorem transportPlaced {A B C : Type} (e : A ≃ B) (f : B ↪ C)
    (U : Ket A → Ket A) (V : Ket B → Ket B)
    (rel : ∀ ψ, V (relabel e ψ) = relabel e (U ψ)) (ξ : Ket C) :
    placedKetAction f V ξ = placedKetAction (e.toEmbedding.trans f) U ξ := by
  funext y
  let β := fun x => ξ (glue f x y)
  change V β (y ∘ f) = U (fun x => ξ (glue (e.toEmbedding.trans f) x y)) (y ∘ e.toEmbedding.trans f)
  rw [← Kernels.relabel_relabel_symm e β,rel]
  change U (fun x => ξ (glue f (x ∘ e.symm) y)) (y ∘ e.toEmbedding.trans f) = _
  apply congrArg (fun φ => U φ (y ∘ e.toEmbedding.trans f))
  funext x
  apply congrArg ξ
  funext c
  by_cases live : c ∈ Set.range f
  · obtain ⟨b,rfl⟩ := live
    let a := e.symm b
    have hb : (e.toEmbedding.trans f) a = f b := congrArg f (e.apply_symm_apply b)
    rw [glue_e,← hb,glue_e]
    rfl
  · have off : c ∉ Set.range (e.toEmbedding.trans f) := by
      rintro ⟨a,rfl⟩
      exact live ⟨e a,rfl⟩
    rw [glue_out _ _ _ _ live,glue_out _ _ _ _ off]

private theorem retainPlaced {A C : Type} [DecidableEq A] (v : Register) (e : A ⊕ v.Wire ↪ C)
    (ss : List (Step A)) (ξ : Ket C) :
    placedKetAction e (execute (ss.map (retain v))) ξ =
      placedKetAction ((Function.Embedding.inl : A ↪ A ⊕ v.Wire).trans e) (execute ss) ξ := by
  funext y
  let f := (Function.Embedding.inl : A ↪ A ⊕ v.Wire).trans e
  let input := fun x => ξ (glue e x y)
  let b := y ∘ e ∘ Sum.inr
  have yb : Sum.elim (y ∘ f) b = y ∘ e := by funext z; cases z <;> rfl
  have slices : (fun x => input (Sum.elim x b)) = fun x => ξ (glue f x y) := by
    funext x
    apply congrArg ξ
    funext c
    by_cases inE : c ∈ Set.range e
    · obtain ⟨z,rfl⟩ := inE
      cases z with
      | inl a =>
        change glue e (Sum.elim x b) y (e (.inl a)) = glue f x y (f a)
        rw [glue_e,glue_e]
        rfl
      | inr j =>
        have off : e (.inr j) ∉ Set.range f := by
          rintro ⟨a,ha⟩
          have bad : (Sum.inl a : A ⊕ v.Wire) = .inr j := e.injective ha
          cases bad
        rw [glue_e,glue_out _ _ _ _ off]
        rfl
    · have off : c ∉ Set.range f := fun ⟨a,ha⟩ => inE ⟨.inl a,ha⟩
      rw [glue_out _ _ _ _ inE,glue_out _ _ _ _ off]
  change execute (ss.map (retain v)) input (y ∘ e) = execute ss _ (y ∘ f)
  rw [← yb]
  exact (congrFun (retained_slices v ss input b) (y ∘ f)).trans (congrArg (fun ψ => execute ss ψ (y ∘ f)) slices)

private theorem roundState_cast_execute {a b : RoundState} (eq : a = b) (ψ : Ket a.old.Wire) :
    let t := Equiv.cast (congrArg (fun s : RoundState => s.old.Wire) eq)
    execute b.steps (relabel t ψ) = relabel t (execute a.steps ψ) := by
  subst b
  rfl

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable {k : ℕ} (positive : 0 < k)

/-- The selected first round's old wires, included in the live collection
without its permanent resource branch. -/
def ordinaryCollectedSeedCompactFrame : (ordinaryRoundOriginOperand p ord 0).state.old.Wire ↪
    OrdinaryEntryAmbient p ord k :=
  (Function.Embedding.inl : (ordinaryRoundOriginOperand p ord 0).state.old.Wire ↪ _).trans
    (collectedRoundFrame (ordinaryPreparationSet p ord k) n (⟨0,positive⟩ : Fin k)
      (ordinaryCollectedRoundOrigins p ord k ⟨0,positive⟩))

/-- The selected first round's old active names embedded in the named seed.
Only its empty compact spectator summand has no image. -/
def ordinarySeedFirstOld : (ordinaryRoundOriginOperand p ord 0).state.old.Wire ↪ Elim.NW (OrdinarySeedOrderedState p) :=
  (ordinarySeedOldChart p ord positive).toEmbedding.trans
    ⟨Sum.elim (fun v => Elim.iota (OrdinarySeedOrderedState p) v.val) PEmpty.elim,by
      rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subtype.ext (Elim.iota_injective _ h))
      · exact b.elim
      · exact a.elim
      · exact a.elim⟩

theorem ordinarySeedFirstOld_ambient (w : (ordinaryRoundOriginOperand p ord 0).state.old.Wire) :
    ordinaryCollectedSeedCompactFrame p ord positive w =
      ordinaryCollectedSeedFrame p ord k (ordinarySeedFirstOld p ord positive w) := by
  let e := ordinarySeedOldChart p ord positive
  obtain ⟨z,rfl⟩ := e.symm.surjective w
  cases z with
  | inl v =>
    have h := ordinaryCollectedSeedFrame_first p ord positive v
    change ordinaryCollectedSeedCompactFrame p ord positive (e.symm (.inl v)) =
      ordinaryCollectedSeedFrame p ord k (Elim.iota (OrdinarySeedOrderedState p) v.val) at h
    rw [h,ordinarySeedFirstOld,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
    change _ = ordinaryCollectedSeedFrame p ord k (Sum.elim _ PEmpty.elim (e (e.symm (.inl v))))
    rw [Equiv.apply_symm_apply]
    rfl
  | inr off => exact off.elim

/-- The exact seed operator on its broad named layout and the compact
first-merge operator act identically on every collected ket. This keeps
all seed spectators, including an entangled original logical input. -/
private theorem ordinarySeedNamed_place {T : Type}
    (f : Elim.NW (OrdinarySeedOrderedState p) ↪ T) (ξ : Ket T) :
    placedKetAction f (execute (Elim.elimEmitter.namedSteps (OrdinarySeedOrderedState p))) ξ =
    placedKetAction ((ordinarySeedFirstOld p ord positive).trans f)
      (execute (ordinaryRoundOriginOperand p ord 0).state.steps) ξ := by
  let s := OrdinarySeedOrderedState p
  let b := Elim.elimEmitter.advance s
  let e := Elim.elimEmitter.layout s
  let a := (ordinaryRoundOriginOperand p ord 0).state
  let q := (ordinarySeedFirstOld p ord positive).trans f
  let t := ordinarySeedOldChart p ord positive
  have same : a = ordinaryBodyState p := by
    change (compactPreparationOperand (compactMergeRun (ordinaryCompactSeed p ord) 0)).state = _
    rw [compactMergeRun_zero]
    rfl
  have cast : t.symm = Equiv.cast (congrArg (fun z : RoundState => z.old.Wire) same.symm) := by
    unfold t ordinarySeedOldChart
    exact (Equiv.cast_symm _)
  have rename (ψ : Ket ((ordinaryBodyState p).old.Wire)) :
      execute a.steps (relabel t.symm ψ) = relabel t.symm (execute (ordinaryBodyState p).steps ψ) := by
    rw [cast]
    exact roundState_cast_execute same.symm ψ
  have named (ψ : Ket b.old.Wire) : execute (Elim.elimEmitter.namedSteps s) (relabel e ψ) =
      relabel e (execute b.steps ψ) := rename_execute e b.steps ψ
  change placedKetAction f (execute (Elim.elimEmitter.namedSteps s)) ξ = placedKetAction q (execute a.steps) ξ
  rw [transportPlaced e f _ _ named,transportPlaced t.symm q _ _ rename]
  have left := retainPlaced b.spectators (e.toEmbedding.trans f) b.chain.steps ξ
  have right := retainPlaced (ordinaryBodyState p).spectators (t.symm.toEmbedding.trans q) b.chain.steps ξ
  refine left.trans (Eq.trans ?_ right.symm)
  congr 1
  apply Function.Embedding.ext
  intro v
  change f (e (.inl v)) = q (t.symm (.inl v))
  rw [show e (.inl v) = Elim.iota s v.val from Elim.elimLayout_inl s v]
  change f (Elim.iota s v.val) = f (ordinarySeedFirstOld p ord positive (t.symm (.inl v)))
  unfold ordinarySeedFirstOld
  rw [Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
  change f (Elim.iota s v.val) = f (Sum.elim _ PEmpty.elim (t (t.symm (.inl v))))
  rw [Equiv.apply_symm_apply]
  rfl


/-- The selected first-round operator on the full named seed register. -/
theorem ordinarySeedFirstOld_action (χ : Ket (Elim.NW (OrdinarySeedOrderedState p))) :
    placedKetAction (ordinarySeedFirstOld p ord positive) (execute (ordinaryRoundOriginOperand p ord 0).state.steps) χ =
      execute (Elim.elimEmitter.namedSteps (OrdinarySeedOrderedState p)) χ := by
  have run := ordinarySeedNamed_place p ord positive (Function.Embedding.refl _) χ
  have whole {W : Type} (U : Ket W → Ket W) (ξ : Ket W) :
      placedKetAction (Function.Embedding.refl W) U ξ = U ξ := by
    funext y
    change U (fun x => ξ (glue (Function.Embedding.refl W) x y)) y = U ξ y
    have word (x : W → Bool) : glue (Function.Embedding.refl W) x y = x := by
      funext a
      exact glue_e (Function.Embedding.refl W) x y a
    simp only [word]
  rw [whole,Function.Embedding.trans_refl] at run
  exact run.symm

/-- On the full collected chart, the named seed and compact first round
select the same active wires and preserve their joint spectators. -/
theorem ordinaryCollectedSeedNamed_eq_compact (ξ : Ket (OrdinaryEntryAmbient p ord k)) :
    placedKetAction (ordinaryCollectedSeedFrame p ord k)
      (execute (Elim.elimEmitter.namedSteps (OrdinarySeedOrderedState p))) ξ =
    placedKetAction (ordinaryCollectedSeedCompactFrame p ord positive)
      (execute (ordinaryRoundOriginOperand p ord 0).state.steps) ξ := by
  have place : ordinaryCollectedSeedCompactFrame p ord positive =
      (ordinarySeedFirstOld p ord positive).trans (ordinaryCollectedSeedFrame p ord k) :=
    Function.Embedding.ext (ordinarySeedFirstOld_ambient p ord positive)
  rw [place]
  exact ordinarySeedNamed_place p ord positive _ ξ

end
end DepthReduction.Uniform.TerminalMergeReceiver
