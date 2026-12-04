module

public import DepthReduction.SeedStageReadout

/-! # Factorization of the emitted station phases on the actual physical ports -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots Teleportation
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

theorem named_station (x : W → Bool) (t : Turning p) (back s r : Bool) :
    values p x (.bell t.val.1 t.val.2 back s r) = stationBits p x s (t,back,r) := by
  have h : Valid p.length (.bell t.val.1 t.val.2 back s r) := by simp [Valid,clock]
  simp [values,h,stationBits,stationPort,locate]

noncomputable def branchSwitch (y : W → Bool) (t : Turning p) :=
  values p y (.write t.val.1 (t.val.2,.X))

private theorem by_sites (f : Link p → ℂ) (one : ∀ i : Link p, (ofPhysical (p.get i.1)).rotation i.2 = .identity → f i = 1) :
    (∏ i, f i) = ∏ t : Turning p, f t.val := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Link p => (ofPhysical (p.get i.1)).rotation i.2 ≠ .identity) f]
  have hi : ∀ t : {i : Link p // ¬ (ofPhysical (p.get i.1)).rotation i.2 ≠ .identity}, f t.val = 1 :=
    fun t => one _ (Classical.not_not.mp t.property)
  simp only [hi,Finset.prod_const_one,mul_one]

private theorem phase2 (c u v : Bool) : Slots.phase (c && xor u v) = Slots.phase (c && u) * Slots.phase (c && v) := by
  cases c <;> cases u <;> cases v <;> norm_num [Slots.phase]

private theorem rails_at (v : GraphPair p → Bool) (t : Turning p) (u r : Bool) :
    railsWord p v t u (rail r) = v (t,u,r) := by cases r <;> rfl

theorem switch_signs (y : W → Bool) (A Z : GraphPair p → Bool) :
    (∏ j, graphSign p (setStations p y A Z) y j) =
      ∏ t : Turning p, ∏ u : Bool, Slots.phase (branchSwitch p y t &&
        difference (railsWord p A t u) (railsWord p Z t u)) := by
  classical
  let v := values p (setStations p y A Z)
  let f := fun i : Link p => Slots.phase (values p y (.write i.1 (i.2,.X)) &&
    Seed.difference (ofPhysical (p.get i.1)) i.1 v (i.2,.X))
  have clockEq (j : Fin p.length) : graphSign p (setStations p y A Z) y j = ∏ q, f (j,q) := by
    unfold graphSign; rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro q _
    have ax : (Finset.univ : Finset Axis) = {.X,.Z} := by decide
    simp [ax,Seed.difference,f,v,Slots.phase]
  rw [show (∏ j, graphSign p (setStations p y A Z) y j) = ∏ i : Link p, f i from
    (Finset.prod_congr rfl (fun j _ => clockEq j)).trans (Fintype.prod_prod_type _).symm,by_sites p f]
  · apply Finset.prod_congr rfl; intro t _
    have h := t.property
    have get (u s r : Bool) : v (.bell t.val.1 t.val.2 u s r) = if s then A (t,u,r) else Z (t,u,r) :=
      (named_station p _ t u s r).trans (setStations_at p y A Z s (t,u,r))
    have pair : Seed.difference (ofPhysical (p.get t.val.1)) t.val.1 v (t.val.2,.X) =
        xor (difference (railsWord p A t false) (railsWord p Z t false))
            (difference (railsWord p A t true) (railsWord p Z t true)) := by
      simp only [Seed.difference,true_and,ite_eq_left h,stationGraph,get,ite_true,Bool.false_eq_true,ite_false,
        difference,Function.comp_def,rails_at]
      generalize Readout.graph false _ _ = e
      generalize Readout.graph true _ _ = h₁
      simp only [Bool.xor_assoc,Bool.xor_left_comm]
    change Slots.phase (_ && Seed.difference _ _ _ _) = _
    rw [pair,phase2,Fintype.prod_bool]
    exact mul_comm _ _
  · intro i idle
    change (ofPhysical p[i.1.val]).rotation i.2 = .identity at idle
    simp [f,Seed.difference,idle,Slots.phase]

private theorem rails_chi (v z : GraphPair p → Bool) (t : Turning p) (u : Bool) :
    (∏ r : Bool, Slots.phase (v (t,u,r) && z (t,u,r))) = character (railsWord p v t u) (railsWord p z t u) := by
  simp only [Fintype.prod_bool,character,Fin.prod_univ_two]
  exact mul_comm _ _

theorem pair_characters (v z : GraphPair p → Bool) :
    chi v z = ∏ t : Turning p, ∏ u : Bool, character (railsWord p v t u) (railsWord p z t u) := by
  simp only [chi,Fintype.prod_prod_type,rails_chi]

theorem pair_walsh (v z : GraphPair p → Bool) :
    scale^Fintype.card (GraphPair p) * chi v z =
      ∏ t : Turning p, ∏ u : Bool, walsh (railsWord p v t u) (railsWord p z t u) := by
  rw [pair_characters]
  simp only [walsh,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_bool]
  congr 1
  simp only [Fintype.card_prod,Fintype.card_bool,←pow_mul]
  congr 1; omega

theorem frame_words (y : W → Bool) (t : Turning p) (u : Bool) :
    let r :=  record t.val.1 t.val.2 (values p y) u
    (word2 r.a₀ r.a₁,word2 r.b₀ r.b₁) =
    (railsWord p (stationBits p y true) t u,railsWord p (stationBits p y false) t u) := by
  simp only [record,named_station,railsWord]

end DepthReduction.Seed.Native.Spatial
