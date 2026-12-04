module

public import DepthReduction.SeedResourcePaths
public import DepthReduction.SeedClockWrites

/-! # Fourier-target independence and normalization at the seed entrance -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

private def used : W → Bool
  | .inr (.inr _) | .inr (.inl (_,.inr (.inr (.inr (.inr _))))) => false
  | _ => true

private theorem with_agree (y : W → Bool) (t o) (w : W) (h : used p w) :
    withWrites p y t o w = y w := by
  rcases w with q|⟨⟨j,(s|v)⟩|c⟩
  · rfl
  · rcases s with q|q <;> rfl
  · rcases v with ⟨q,(⟨i|i⟩|⟨i|i⟩)⟩ | (q|(i|i)) <;> first | rfl | contradiction
  · contradiction

private theorem link_used (i : Link p) (z : Axis) : used p (measured p i.1 (i.2,z)) := by
  rcases i with ⟨⟨_|j,h⟩,q⟩ <;> cases z <;> try rfl
  simp only [measured,upstream,live]; split <;> rfl

private theorem station_used (s : Bool) (g : GraphPair p) : used p (.inr (stationPort p s g)) := by
  obtain ⟨t,u,r⟩ := g; cases u <;> cases s <;> cases r <;> rfl

private theorem label_agree {x y : W → Bool} (agree : ∀ w, used p w → x w = y w)
    (w : W) (h : used p w) : beforeLabels p x w = beforeLabels p y w := by
  unfold beforeLabels tableMove
  cases e : labelIndex p w with
  | none => exact agree _ h
  | some i =>
    simp only [Finset.mem_toList,Finset.mem_univ,ite_true,agree w h,controls,List.map_map]
    congr 2
    apply List.map_congr_left
    rintro ⟨q,z⟩ _
    exact agree _ (link_used p (i.1,q) z)

private theorem overwrite_congr {A B : Type} (e : A ↪ B) (x y : B → Bool)
    (b : A → Bool) (w : B) (h : x w = y w) : overwrite e x b w = overwrite e y b w := by
  by_cases hw : w ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hw
    rw [overwrite_at,overwrite_at]
  · rw [overwrite_else _ _ _ _ hw,overwrite_else _ _ _ _ hw,h]

private theorem link_agree {x y : W → Bool} (agree : ∀ w, used p w → x w = y w)
    (a : Link p → Bool) (w : W) (h : used p w) : beforeLinks p x a w = beforeLinks p y a w := by
  have μ : μAt p x = μAt p y := funext fun i => agree _ (link_used p i .X)
  rw [beforeLinks,beforeLinks,μ]
  exact overwrite_congr _ _ _ _ _ (label_agree p agree w h)

private theorem path_agree {x y : W → Bool} (agree : ∀ w, used p w → x w = y w)
    (a : Link p → Bool) (b : GraphPair p → Bool) (w : Fresh n p.length) (h : used p (.inr w)) :
    pathState p x a b w = pathState p y a b w := by
  have sa : stationBits p x true = stationBits p y true := funext fun i => agree _ (station_used p true i)
  rw [pathState,pathState,sa]
  exact overwrite_congr _ _ _ _ _ (link_agree p agree a _ h)

/-- Raw coefficient with the normalization of the private plus targets removed. -/
noncomputable def stageCore (l : Circuit.Layer (Fin n)) (v : Stage n → Bool) : ℂ :=
  choiState [l] (fun i => v (.inl i)) *
    ((∏ q, railState ((ofPhysical l).rotation q) (fun r => v (.inr (.inl (q,r))))) *
      (basis (fun _ => false) (fun q => v (.inr (.inr (.inl q)))) *
        basis (fun _ => false) (fun i => v (.inr (.inr (.inr (.inl i)))))))

theorem stage_core (l : Circuit.Layer (Fin n)) (v : Stage n → Bool) :
    stageState l v = stageCore l v * scale^(2*n) := by
  simp only [stageState,stageCore,tensor,packed_coeff,plusState,Function.comp_def]
  ring

private theorem core_agree {x y : W → Bool} (agree : ∀ w, used p w → x w = y w)
    (a : Link p → Bool) (b : GraphPair p → Bool) (j : Fin p.length) :
    stageCore (p.get j) (fun w => pathState p x a b (.inl (j,w))) =
    stageCore (p.get j) (fun w => pathState p y a b (.inl (j,w))) := by
  unfold stageCore
  have h := path_agree p agree a b
  congr 1
  · exact congrArg _ (funext fun i => h _ rfl)
  · congr 1
    · exact Finset.prod_congr rfl fun q _ => congrArg _ (funext fun i => h _ rfl)
    · congr 1 <;> exact congrArg _ (funext fun i => h _ rfl)

noncomputable def entranceCore (ψ : Ket (Fin n)) (y : W → Bool) : ℂ :=
  ∑ a : Link p → Bool, (scale^Fintype.card (Link p) * chi a (νAt p y)) *
    (ψ (beforeLinks p y a ∘ Sum.inl) * (chi (stationBits p y true) (stationBits p y false) *
      ∑ b : GraphPair p → Bool, (scale^Fintype.card (GraphPair p) * chi b (stationBits p y false)) *
        ∏ j, stageCore (p.get j) (fun w => pathState p y a b (.inl (j,w)))))

theorem entrance_prefactor (ψ : Ket (Fin n)) (y : W → Bool) :
    run (entrance p) (tensor ψ (resource p)) y = scale^(2*n*(p.length+1)) * entranceCore p ψ y := by
  rw [entrance_expansion,entranceCore]
  simp only [resourceFactor,stage_core,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Nat.mul_add,mul_one,pow_add,pow_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem core_withWrites (ψ : Ket (Fin n)) (y : W → Bool) (t o) :
    entranceCore p ψ (withWrites p y t o) = entranceCore p ψ y := by
  let ag := with_agree p y t o
  have ν : νAt p (withWrites p y t o) = νAt p y := funext fun i => ag _ (link_used p i .Z)
  have s (b) : stationBits p (withWrites p y t o) b = stationBits p y b := funext fun i => ag _ (station_used p b i)
  have ψeq (a : Link p → Bool) : (beforeLinks p (withWrites p y t o) a ∘ Sum.inl) = beforeLinks p y a ∘ Sum.inl :=
    funext fun _ => link_agree p ag a _ rfl
  simp only [entranceCore,ν,s,ψeq,core_agree p ag]

theorem entrance_withWrites (ψ : Ket (Fin n)) (y : W → Bool) (t o) :
    run (entrance p) (tensor ψ (resource p)) (withWrites p y t o) =
      run (entrance p) (tensor ψ (resource p)) y := by
  rw [entrance_prefactor,entrance_prefactor,core_withWrites]

end DepthReduction.Seed.Native.Spatial
