module

public import DepthReduction.Efficient.ProbeSixPlacement
public import DepthReduction.RoundComposition

/-! # A shared layout for the six-qubit resource and its emitted banks -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.Placement

open Bank Circuit Pairing.RoundLayout Paper.Composition TerminalChain

noncomputable section
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

/-- The target of the optimized rewrite uses the six-qubit correction rows. -/
def nextChain : ActiveChain := ⟨Pairing.Wire, Efficient.rewrite cut ps, Pairing.nextCut⟩

theorem next_count : (nextChain ps cut).banks.length = pairCount ps.length :=
  (Efficient.rewrite_bounds cut ps).1

theorem next_degree : ∀ p ∈ (nextChain ps cut).banks, degreeLE p 10 :=
  (Efficient.rewrite_bounds cut ps).2

/-- The emitted banks and the preparation share qubits by wire name.
Include any additional names needed by the generated bank coordinates. -/
def roundNames : Finset Pairing.Wire := names ps cut ∪ (nextChain ps cut).wires

abbrev RoundNamed := ↥(roundNames ps cut)
abbrev RoundResource :=
  (RoundNamed ps cut ⊕ Private ps cut) ⊕ DetectorPrivate ps cut

noncomputable instance roundResourceEq : DecidableEq (RoundResource ps cut) := Classical.decEq _

def fromPhysical : Physical ps cut ↪ RoundResource ps cut :=
  Function.Embedding.sumMap
    (Function.Embedding.sumMap
      (⟨fun w : Named ps cut => (⟨w.val, Finset.mem_union_left _ w.property⟩ : RoundNamed ps cut),
        fun _ _ eq => Subtype.ext (congrArg (fun v : RoundNamed ps cut => v.val) eq)⟩)
      (Function.Embedding.refl (Private ps cut))) (Function.Embedding.refl (DetectorPrivate ps cut))

/-- Attach the named terminal coordinates without disturbing any existing
Bell port, detector coordinate, or factory workspace. -/
def activeWire : (nextChain ps cut).Register ↪ RoundResource ps cut where
  toFun w := .inl (.inl ⟨w.val, Finset.mem_union_right _ w.property⟩)
  inj' := by
    intro a b h
    have eq : (⟨a.val, Finset.mem_union_right _ a.property⟩ : RoundNamed ps cut) =
        ⟨b.val, Finset.mem_union_right _ b.property⟩ := Sum.inl.inj (Sum.inl.inj h)
    exact Subtype.ext (congrArg (fun v : RoundNamed ps cut => v.val) eq)

theorem active_fromPhysical (a : (nextChain ps cut).Register) (w : Named ps cut) (h : a.val = w.val) :
    activeWire ps cut a = fromPhysical ps cut (.inl (.inl w)) :=
  by
    change Sum.inl (Sum.inl (⟨a.val, _⟩ : RoundNamed ps cut)) = .inl (.inl (⟨w.val, _⟩ : RoundNamed ps cut))
    exact congrArg (fun x : RoundNamed ps cut => Sum.inl (Sum.inl x)) (Subtype.ext h)

theorem round_resource_width :
    Fintype.card (RoundResource ps cut) ≤ Fintype.card (Physical ps cut) + 10*(nextChain ps cut).sites := by
  have vars := (nextChain ps cut).register_by_arity 10 (next_degree ps cut)
  have union : Fintype.card (RoundNamed ps cut) ≤
      Fintype.card (Named ps cut) + Fintype.card (nextChain ps cut).Register := by
    rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, roundNames]
    exact Finset.card_union_le _ _
  simp only [Fintype.card_sum]
  omega

set_option maxHeartbeats 800000 in
/-- The detector's additional public names and private gates use bounded
space per numbered job. -/
theorem detector_width :
    Fintype.card (Physical ps cut) ≤ Fintype.card (Fresh ps cut) + 992 * Fintype.card (RoundJob ps cut) := by
  have selectorsBound (j : RoundJob ps cut) : (selectors ps cut j).length ≤ 3 :=
    job_selectors_degree _ _ _ j.2
  have namedBound : (names ps cut).card ≤
      (Pairing.RoundLayout.names ps cut).card + 9 * Fintype.card (RoundJob ps cut) := by
    unfold names
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans ?_) _)
    have portsBound := Finset.card_image_le
      (s := (Finset.univ : Finset (RoundJob ps cut × Ports)))
      (f := fun w => name ps cut w.1 w.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at portsBound
    have recordBound :=
      (Finset.card_biUnion_le (s := (Finset.univ : Finset (RoundJob ps cut)))
        (t := fun j => (selectors ps cut j).toFinset)).trans
      (Finset.sum_le_sum fun j _ => (List.toFinset_card_le _).trans (selectorsBound j))
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ] at recordBound
    exact (Nat.add_le_add portsBound recordBound).trans_eq (by omega)
  have innerBound (j : RoundJob ps cut) : Fintype.card (Control ps cut j ⊕ Work ps cut j) ≤ 983 := by
    have work := CubicStage.Fast.width_bound (ProbeSix.signs (List.finRange (selectors ps cut j).length))
    have length : (ProbeSix.signs (List.finRange (selectors ps cut j).length)).length = 5 := rfl
    rw [length] at work
    change Fintype.card (Work ps cut j) ≤ 980 at work
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add (selectorsBound j) work
  have privateBound : Fintype.card (DetectorPrivate ps cut) ≤ 983 * Fintype.card (RoundJob ps cut) := by
    rw [Fintype.card_sigma]
    have constant : (∑ _ : RoundJob ps cut, (983 : ℕ)) = 983 * Fintype.card (RoundJob ps cut) := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.mul_comm]
    exact (Finset.sum_le_sum fun j _ => innerBound j).trans_eq constant
  change Fintype.card ((Named ps cut ⊕ Private ps cut) ⊕ DetectorPrivate ps cut) ≤
    Fintype.card (Pairing.RoundLayout.Named ps cut ⊕ Private ps cut) + _
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

/-- Keep the enlarged resource and the old layout as spectators wherever
the emitted banks do not use their wires. -/
def activeOver (L S : Type) : (nextChain ps cut).Register ↪ (L ⊕ (RoundResource ps cut ⊕ S)) :=
  ((activeWire ps cut).trans Function.Embedding.inl).trans Function.Embedding.inr

abbrev RoundSpectators (L S : Type) :=
  {w : L ⊕ (RoundResource ps cut ⊕ S) // w ∉ Set.range (activeOver ps cut L S)}

def splitRound (L S : Type) :
    (nextChain ps cut).Register ⊕ RoundSpectators ps cut L S ≃ L ⊕ (RoundResource ps cut ⊕ S) := by
  classical
  let active := activeOver ps cut L S
  exact (Equiv.sumCongr (Equiv.ofInjective active active.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range active))

@[simp] theorem split_round_active (L S : Type) (w : (nextChain ps cut).Register) :
    splitRound ps cut L S (.inl w) = activeOver ps cut L S w := rfl

def roundRegister : Paper.Composition.Register :=
  ⟨RoundResource ps cut, inferInstance, roundResourceEq ps cut⟩

end
end DepthReduction.Efficient.ProbeSix.Placement
