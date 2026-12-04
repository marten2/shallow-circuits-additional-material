module

public import DepthReduction.SeedClockHistories

/-! # Resource paths on the physical seed register

The entrance coefficient is expanded into exactly one word for the interstage
Bell contractions and one word for the graph preparations.  The connection
ports and the turning-station ports are disjoint, including at idle clocks.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

noncomputable def beforeLabels (y : W → Bool) : W → Bool :=
  tableMove (labelIndex p) (controls p) Finset.univ.toList y

private theorem unchanged (y : W → Bool) (w : W) (h : labelIndex p w = none) :
    beforeLabels p y w = y w := by simp [beforeLabels,tableMove,h]

def μAt (y : W → Bool) (i : Link p) := y (downstream p i)
def νAt (y : W → Bool) (i : Link p) := y (upstream p i)
def stationBits (y : W → Bool) (s : Bool) (g : GraphPair p) := y (.inr (stationPort p s g))

noncomputable def beforeLinks (y : W → Bool) (a : Link p → Bool) :=
  overwrite (linkPorts p) (beforeLabels p y) (Sum.elim a (fun i => xor (μAt p y i) (a i)))

private theorem lμ (y : W → Bool) (i : Link p) : beforeLabels p y (downstream p i) = μAt p y i :=
  unchanged p y _ (measure_label_free p i.1 (i.2,.X))
private theorem lν (y : W → Bool) (i : Link p) : beforeLabels p y (upstream p i) = νAt p y i :=
  unchanged p y _ (measure_label_free p i.1 (i.2,.Z))

theorem live_station_separate (l : Circuit.Layer (Fin n)) (q t : Fin n) (u s r : Bool)
    (ht : (ofPhysical l).rotation t ≠ .identity) : live l q ≠ bell t u s r := by
  unfold live
  split <;> rename_i h
  all_goals cases u <;> cases s <;> cases r <;> simp [bell]
  intro e; exact ht (e ▸ h)

theorem station_outside_links (s : Bool) (g : GraphPair p) :
    (.inr (stationPort p s g) : W) ∉ Set.range (linkPorts p) := by
  rintro ⟨h,eq⟩
  obtain ⟨⟨⟨j,t⟩,ht⟩,u,r⟩ := g
  cases h with
  | inl i =>
    obtain ⟨⟨_|k,hk⟩,q⟩ := i
    · contradiction
    · change Sum.inr (Sum.inl ((⟨k,by omega⟩ : Fin p.length),live p[k] q)) =
        (Sum.inr (Sum.inl (j,bell t u s r)) : W) at eq
      obtain ⟨ej,ew⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj eq))
      subst j
      exact live_station_separate _ q t u s r ht ew
  | inr i =>
    change Sum.inr (Sum.inl (i.1,Sum.inl (Sum.inl i.2))) =
      (Sum.inr (Sum.inl (j,bell t u s r)) : W) at eq
    cases u <;> cases s <;> cases r <;> simp [bell] at eq

private theorem station_unlabelled (s : Bool) (g : GraphPair p) :
    labelIndex p (.inr (stationPort p s g)) = none := by
  obtain ⟨t,u,r⟩ := g
  cases u <;> cases s <;> cases r <;> rfl

theorem beforeLinks_station (y : W → Bool) (a : Link p → Bool) (s : Bool) (g : GraphPair p) :
    beforeLinks p y a (.inr (stationPort p s g)) = stationBits p y s g := by
  rw [beforeLinks,overwrite_else _ _ _ _ (station_outside_links p s g)]
  exact unchanged p y _ (station_unlabelled p s g)

noncomputable def pathState (y : W → Bool) (a : Link p → Bool) (b : GraphPair p → Bool) :=
  overwrite (graphPorts p) (beforeLinks p y a ∘ Sum.inr) (Sum.elim (stationBits p y true) b)

noncomputable def resourceFactor (y : W → Bool) (a : Link p → Bool) (b : GraphPair p → Bool) :=
  (∏ j, stageState (p.get j) (fun w => pathState p y a b (.inl (j,w)))) * scale^(2*n)

theorem entrance_expansion (ψ : Ket (Fin n)) (y : W → Bool) :
    run (entrance p) (tensor ψ (resource p)) y =
      ∑ a : Link p → Bool, (scale^Fintype.card (Link p) * chi a (νAt p y)) *
        (ψ (beforeLinks p y a ∘ Sum.inl) *
          (chi (stationBits p y true) (stationBits p y false) *
            ∑ b : GraphPair p → Bool, (scale^Fintype.card (GraphPair p) * chi b (stationBits p y false)) *
                resourceFactor p y a b)) := by
  rw [entrance,run_append,labels_run,connected]
  change (∑ a : Link p → Bool, (scale^_ * chi a (fun i => beforeLabels p y (upstream p i))) *
    tensor ψ (resource p) (overwrite _ (beforeLabels p y)
      (Sum.elim a (fun i => xor (beforeLabels p y (downstream p i)) (a i))))) = _
  simp only [lμ,lν]
  apply Finset.sum_congr rfl; intro a _
  change _ * (_ * resource p (beforeLinks p y a ∘ Sum.inr)) = _
  rw [graph_resource]
  simp only [Function.comp_apply,beforeLinks_station,state_coefficient,resourceFactor,pathState]
  rfl

end DepthReduction.Seed.Native.Spatial
