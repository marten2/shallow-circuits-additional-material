module

public import DepthReduction.SeedTranscriptScalar
public import DepthReduction.SeedTurningContraction

/-! # Regrouping physical Choi and spectator coordinates by source site -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

def bitDelta (x y : Bool) : ℂ := if y=x then 1 else 0

theorem basis_prod {I : Type} [Fintype I] (x y : I → Bool) :
    basis x y = ∏ i, bitDelta (x i) (y i) := by
  classical
  simp [basis,bitDelta,Finset.prod_ite_zero,funext_iff]

private theorem delta_word (x a : Bool) (k : Word 2) :
    bitDelta x (k 0) * bitDelta a (k 1) = basis (word2 x a) k := by
  rw [basis_prod,Fin.prod_univ_two]; rfl

def turnOnly (f : Turning p → ℂ) (i : Link p) :=
  if h : spinning p i then f ⟨i,h⟩ else 1

theorem product_turns (f : Turning p → ℂ) : (∏ i : Link p, turnOnly p f i) = ∏ t : Turning p, f t := by
  rw [←Fintype.prod_subtype_mul_prod_subtype (spinning p) (turnOnly p f)]
  have a (t : {i // spinning p i}) : turnOnly p f t.val = f t := dite_eq_left t.property
  have b (t : {i // ¬spinning p i}) : turnOnly p f t.val = 1 := dite_eq_right t.property
  simp only [a,b,Finset.prod_const_one,mul_one]
  apply Finset.prod_congr (Finset.ext (fun x => ⟨fun _ => Finset.mem_univ x, fun _ => Finset.mem_univ x⟩)); intros; rfl

def stays (y : W → Bool) (a ℓ : Link p → Bool) (i : Link p) :=
  if spinning p i then 1 else bitDelta (ℓ i) (nextWord p y a i.1 i.2)

def railTail (y : W → Bool) (a : Link p → Bool) (t : Turning p) : Word 2 :=
  word2 (nextWord p y a t.val.1 t.val.2) (auxBit p y t.val.1 t.val.2)

noncomputable def routingField (y : W → Bool) (a ℓ : Link p → Bool)
    (t : Turning p) (A b : Endpoints) :=
  basis (word2 (ℓ t.val) false) (A false) *
    railState ((ofPhysical (p.get t.val.1)).rotation t.val.2)
      (Sum.elim (Sum.elim (b false) (A true)) (Sum.elim (b true) (railTail p y a t)))

private theorem one_field (y : W → Bool) (a ℓ : Link p → Bool) (A b : GraphPair p → Bool) (i : Link p) :
    bitDelta (ℓ i) (initialOutput p y a A i.1 i.2) * bitDelta false (dummyInput p y A i.1 i.2) *
      railState ((ofPhysical (p.get i.1)).rotation i.2) (railInput p y a A b i.1 i.2) =
    idleScalar p y i * stays p y a ℓ i * turnOnly p (fun t => routingField p y a ℓ t (railsWord p A t) (railsWord p b t)) i := by
  obtain ⟨j,q⟩ := i
  by_cases h : spinning p (j,q)
  · simp only [initialOutput,dummyInput,chooseSite,railInput,turnOnly,stays,idleScalar,h,dite_true,ite_true,
      one_mul,routingField,railTail]
    congr 1; exact delta_word (ℓ (j,q)) false (railsWord p A ⟨(j,q),h⟩ false)
  · have idle : (ofPhysical (p.get j)).rotation q = .identity := Classical.not_not.mp h
    simp only [initialOutput,dummyInput,chooseSite,railInput,turnOnly,stays,idleScalar,h,dite_false,ite_false,
      mul_one,railState,idle,ite_true]
    cases e : rawSlot p y j (.inr (.inr (.inl q))) <;> simp [bitDelta,mul_comm]

noncomputable def choiFactors (y : W → Bool) (a ℓ : Link p → Bool) :=
  ∏ j : Fin p.length, choiState [p.get j] (Sum.elim (fun q => xor (μAt p y (j,q)) (a (j,q))) (fun q => ℓ (j,q)))

theorem expand_fields (y : W → Bool) (a : Link p → Bool) (A Z b : GraphPair p → Bool) :
    (∏ j, stageCore (p.get j) (fun w => pathState p (setStations p y A Z) a b (.inl (j,w)))) =
      ∑ ℓ : Link p → Bool, choiFactors p y a ℓ * retainedScalar p y * (∏ i, stays p y a ℓ i) *
        ∏ t : Turning p, routingField p y a ℓ t (railsWord p A t) (railsWord p b t) := by
  classical
  let output := fun i : Link p => initialOutput p y a A i.1 i.2
  let F := fun ℓ : Link p → Bool => choiFactors p y a ℓ *
    ((∏ i : Link p, bitDelta false (dummyInput p y A i.1 i.2)) *
     ((∏ i : Link p, railState ((ofPhysical (p.get i.1)).rotation i.2) (railInput p y a A b i.1 i.2)) *
       (∏ j, basis (fun _ => false) (rawLabel p y j ∘ coordinate.symm))))
  have packed : (∏ j, stageCore (p.get j) (fun w => pathState p (setStations p y A Z) a b (.inl (j,w)))) = F output := by
    simp only [stage_factors,F,choiFactors,Fintype.prod_prod_type,Finset.prod_mul_distrib,output]
    have d (j : Fin p.length) : basis (fun _ => false) (dummyInput p y A j) = ∏ q, bitDelta false (dummyInput p y A j q) := basis_prod ..
    simp only [d]
    ring
  rw [packed]
  calc F output = ∑ ℓ : Link p → Bool, basis ℓ output * F ℓ := by simp [basis,ite_mul]
       _ = _ := by
         apply Finset.sum_congr rfl; intro ℓ _
         have h := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => one_field p y a ℓ A b i)
         simp only [Finset.prod_mul_distrib,product_turns] at h
         rw [basis_prod]
         unfold F retainedScalar output
         linear_combination (choiFactors p y a ℓ * (∏ j, basis (fun _ => false) (rawLabel p y j ∘ coordinate.symm))) * h

end DepthReduction.Seed.Native.Spatial
