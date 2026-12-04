module

public import DepthReduction.SeedFieldProducts

/-! # Contracting the actual spatial seed station sum into a source path sum -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots Teleportation
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

noncomputable def linkWeight (y : W → Bool) (a : Link p → Bool) :=
  scale^Fintype.card (Link p) * chi a (νAt p y)

noncomputable def routingWeight (y : W → Bool) (a ℓ : Link p → Bool) (i : Link p) :=
  routeContraction ((ofPhysical (p.get i.1)).rotation i.2) (values p y (.write i.1 (i.2,.X)))
    (record i.1 i.2 (values p y) false) (record i.1 i.2 (values p y) true)
    (word2 (ℓ i) false) (word2 (nextWord p y a i.1 i.2) (auxBit p y i.1 i.2))

private noncomputable def graphField (y : W → Bool) (t : Turning p) (A Z b : Endpoints) :=
  ∏ u : Bool, stationEntry (branchSwitch p y t) (record t.val.1 t.val.2 (values p y) u) (A u) (Z u) (b u)

private theorem all_graph_factors (y : W → Bool) (A Z b : GraphPair p → Bool) :
    chi A Z * (scale^Fintype.card (GraphPair p) * chi b Z) *
      (∏ j, graphSign p (setStations p y A Z) y j) * stationWeight p y A Z =
    ∏ t, graphField p y t (railsWord p A t) (railsWord p Z t) (railsWord p b t) := by
  rw [stationWeight,pair_characters,pair_walsh,pair_walsh,pair_walsh,switch_signs]
  have wa (t : Turning p) (u : Bool) := congrArg Prod.fst (frame_words p y t u)
  have wb (t : Turning p) (u : Bool) := congrArg Prod.snd (frame_words p y t u)
  dsimp only at wa wb
  simp only [graphField,stationEntry,wa,wb,Finset.prod_mul_distrib]
  ring

private noncomputable def entry (y : W → Bool) (a ℓ : Link p → Bool) (t : Turning p) :=
  turningEntry ((ofPhysical (p.get t.val.1)).rotation t.val.2) (branchSwitch p y t)
    (record t.val.1 t.val.2 (values p y)) (word2 (ℓ t.val) false) (railTail p y a t)

private theorem entry_products (y : W → Bool) (a ℓ : Link p → Bool) (A Z b : GraphPair p → Bool) :
    (∏ t, routingField p y a ℓ t (railsWord p A t) (railsWord p b t)) *
      (∏ t, graphField p y t (railsWord p A t) (railsWord p Z t) (railsWord p b t)) =
    ∏ t, entry p y a ℓ t (railsWord p A t) (railsWord p Z t) (railsWord p b t) := by
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro t _
  unfold routingField graphField entry turningEntry
  ring

private theorem routed_sites (y : W → Bool) (a ℓ : Link p → Bool) :
    (∏ i, stays p y a ℓ i) * (∏ t : Turning p, routingWeight p y a ℓ t.val) = ∏ i, routingWeight p y a ℓ i := by
  rw [←product_turns p (fun t => routingWeight p y a ℓ t.val),←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  unfold stays turnOnly; split
  · simp_all
  · rename_i h
    have idle : (ofPhysical (p.get i.1)).rotation i.2 = .identity := Classical.not_not.mp h
    have off : auxBit p y i.1 i.2 = false := ite_eq_right h
    simp only [routingWeight,routeContraction,idle,ite_true,off,mul_one]
    rw [basis_prod,Fin.prod_univ_two]
    change bitDelta (ℓ i) (nextWord p y a i.1 i.2) = _ * bitDelta false false
    by_cases hv : nextWord p y a i.1 i.2 = ℓ i <;> simp [bitDelta,word2,hv]

private theorem sites (y : W → Bool) (a ℓ : Link p → Bool) :
    (∑ A : GraphPair p → Bool, ∑ Z : GraphPair p → Bool, ∑ b : GraphPair p → Bool,
        ∏ t : Turning p, entry p y a ℓ t (railsWord p A t) (railsWord p Z t) (railsWord p b t)) =
      ∏ t : Turning p, routingWeight p y a ℓ t.val := by
  rw [sum_site_products]
  apply Finset.prod_congr rfl; intro t _
  exact turning_sum _ t.property _ _ _ _

private theorem entrance_integrand (ψ : Ket (Fin n)) (y : W → Bool) (A Z : GraphPair p → Bool) :
    entranceCore p ψ (setStations p y A Z) *
      (∏ j, graphSign p (setStations p y A Z) y j) * stationWeight p y A Z =
    ∑ a : Link p → Bool, ∑ b : GraphPair p → Bool, ∑ ℓ : Link p → Bool,
      (ψ (input (Function.curry a) (finalWord p y)) * linkWeight p y a *
        choiFactors p y a ℓ * retainedScalar p y * (∏ i, stays p y a ℓ i)) *
      ∏ t : Turning p, entry p y a ℓ t (railsWord p A t) (railsWord p Z t) (railsWord p b t) := by
  have sA : stationBits p (setStations p y A Z) true = A := funext fun g => setStations_at p y A Z true g
  have sZ : stationBits p (setStations p y A Z) false = Z := funext fun g => setStations_at p y A Z false g
  have ν : νAt p (setStations p y A Z) = νAt p y := funext (setStations_upstream p y A Z)
  simp only [entranceCore,path_data,finalWord_setStations,sA,sZ,ν,expand_fields,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro ℓ _
  rw [←entry_products,←all_graph_factors]
  unfold linkWeight; ring

private theorem reorder {I J R : Type} [Fintype I] [Fintype J] [AddCommMonoid R]
    (f : I → I → J → I → J → R) :
    (∑ A, ∑ Z, ∑ a, ∑ b, ∑ ℓ, f A Z a b ℓ) = ∑ a, ∑ ℓ, ∑ A, ∑ Z, ∑ b, f A Z a b ℓ := by
  conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  conv_lhs => arg 2; ext A; arg 2; ext Z; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem native_paths (ψ : Ket (Fin n)) (y : W → Bool) :
    (∑ A : GraphPair p → Bool, ∑ Z : GraphPair p → Bool,
      entranceCore p ψ (setStations p y A Z) *
        (∏ j, graphSign p (setStations p y A Z) y j) * stationWeight p y A Z) =
    retainedScalar p y * ∑ a : Link p → Bool, ψ (input (Function.curry a) (finalWord p y)) * linkWeight p y a *
      ∑ ℓ : Link p → Bool, choiFactors p y a ℓ * ∏ i : Link p, routingWeight p y a ℓ i := by
  simp only [entrance_integrand]
  rw [reorder]
  simp only [←Finset.mul_sum,sites]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro ℓ _
  rw [←routed_sites]; ring

end DepthReduction.Seed.Native.Spatial
