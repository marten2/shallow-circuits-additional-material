module

public import DepthReduction.SeedStationSigns
public import DepthReduction.SeedStageFactors

/-! # Independent finite contractions over all enabled stations -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots Teleportation

abbrev Endpoints := Bool → Word 2

def stationWords (p : Program (Fin n)) : (GraphPair p → Bool) ≃ (Turning p → Endpoints) where
  toFun v := railsWord p v
  invFun k := fun g => k g.1 g.2.1 (rail g.2.2)
  left_inv v := by funext g; obtain ⟨t,u,r⟩ := g; cases r <;> rfl
  right_inv k := by funext t u i; fin_cases i <;> rfl

private def twoWords : (Word 2 × Word 2) ≃ Endpoints where
  toFun z := fun u => if u then z.2 else z.1
  invFun k := (k false,k true)
  left_inv z := rfl
  right_inv k := by funext u; cases u <;> rfl

noncomputable def stationEntry (chosen : Bool) (r : Record) (a z b : Word 2) :=
  character a z * walsh b z * Slots.phase (chosen && difference a z) *
    walsh a (word2 r.a₀ r.a₁) * walsh z (word2 r.b₀ r.b₁)

private theorem char_comm' (a b : Word n) : character a b = character b a := by simp [character,Bool.and_comm]

private theorem sum_entry (sw : Bool) (r : Record) (a b : Word 2) :
    (∑ z : Word 2, stationEntry sw r a z b) = stationFourier sw r a b := by
  unfold stationFourier; apply Finset.sum_congr rfl; intro z _
  rw [graph_basis]
  change _ = (basis a a * (scale^2 * (character b z * character a z))) * _ * _ * _
  simp only [stationEntry,walsh,basis,ite_true,one_mul,char_comm' (word2 r.a₀ r.a₁) a,
    char_comm' (word2 r.b₀ r.b₁) z]
  ring

noncomputable def turningEntry (spin : Rotation) (sw : Bool) (r : Bool → Record)
    (input out : Word 2) (A Z b : Endpoints) :=
  basis input (A false) *
    ((∏ u : Bool, stationEntry sw (r u) (A u) (Z u) (b u)) *
      railState spin (Sum.elim (Sum.elim (b false) (A true)) (Sum.elim (b true) out)))

theorem turning_sum (spin : Rotation) (on : spin ≠ .identity) (sw : Bool) (r : Bool → Record)
    (input out : Word 2) :
    (∑ A : Endpoints, ∑ Z : Endpoints, ∑ b : Endpoints, turningEntry spin sw r input out A Z b) =
      routeContraction spin sw (r false) (r true) input out := by
  rw [routeContraction,ite_eq_right on]
  unfold turningEntry
  conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
  have step (A b : Endpoints) :
      (∑ Z : Endpoints, basis input (A false) * ((∏ u : Bool, stationEntry sw (r u) (A u) (Z u) (b u)) *
        railState spin (Sum.elim (Sum.elim (b false) (A true)) (Sum.elim (b true) out)))) =
      basis input (A false) * ((∏ u : Bool, stationFourier sw (r u) (A u) (b u)) *
        railState spin (Sum.elim (Sum.elim (b false) (A true)) (Sum.elim (b true) out))) := by
    rw [←Finset.mul_sum,←Finset.sum_mul,←Fintype.prod_sum (fun (u : Bool) (z : Word 2) => stationEntry sw (r u) (A u) z (b u))]
    simp only [sum_entry]
  simp only [step,←Finset.mul_sum]
  rw [←twoWords.sum_comp,Fintype.sum_prod_type]
  change (∑ x : Word 2, ∑ z : Word 2, basis input x * _) = _
  simp only [basis,ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply Finset.sum_congr rfl; intro mid _
  rw [←twoWords.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  rw [Fintype.prod_bool,mul_comm (stationFourier _ (r true) _ _)]; rfl

/-- All three sets of graph variables (A, post-graph B, input B) can be
summed separately at each actual rotating site. -/
theorem sum_site_products (p : Program (Fin n)) (f : Turning p → Endpoints → Endpoints → Endpoints → ℂ) :
    (∑ A : GraphPair p → Bool, ∑ Z : GraphPair p → Bool, ∑ b : GraphPair p → Bool,
      ∏ t : Turning p, f t (railsWord p A t) (railsWord p Z t) (railsWord p b t)) =
    ∏ t : Turning p, ∑ A : Endpoints, ∑ Z : Endpoints, ∑ b : Endpoints, f t A Z b := by
  have local_sum (g : Turning p → Endpoints → ℂ) :
      (∑ b : GraphPair p → Bool, ∏ t : Turning p, g t (railsWord p b t)) = ∏ t, ∑ b, g t b := by
    rw [Fintype.prod_sum]; exact (stationWords p).sum_comp (fun k : Turning p → Endpoints => ∏ t, g t (k t))
  calc _ = ∑ A : GraphPair p → Bool, ∑ Z : GraphPair p → Bool, ∏ t : Turning p, ∑ b : Endpoints, f t (railsWord p A t) (railsWord p Z t) b := by
             apply Finset.sum_congr rfl; intro A _; apply Finset.sum_congr rfl; intro Z _
             exact local_sum (fun t b => f t (railsWord p A t) (railsWord p Z t) b)
       _ = ∑ A : GraphPair p → Bool, ∏ t : Turning p, ∑ Z : Endpoints, ∑ b : Endpoints, f t (railsWord p A t) Z b := by
             apply Finset.sum_congr rfl; intro A _
             exact local_sum (fun t Z => ∑ b, f t (railsWord p A t) Z b)
       _ = _ := local_sum (fun t A => ∑ Z, ∑ b, f t A Z b)

end DepthReduction.Seed.Native.Spatial
