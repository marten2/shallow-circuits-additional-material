module

public import DepthReduction.SeedEntranceWrites

/-! # Reading the physical resource on a fixed interstage path -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

noncomputable def setStations (y : W → Bool) (A B : GraphPair p → Bool) : W → Bool :=
  Sum.elim (y ∘ Sum.inl) (overwrite (graphPorts p) (y ∘ Sum.inr) (Sum.elim A B))

theorem setStations_at (y : W → Bool) (A B : GraphPair p → Bool) (s : Bool) (g : GraphPair p) :
    stationBits p (setStations p y A B) s g = if s then A g else B g := by
  cases s
  · exact overwrite_at (graphPorts p) _ _ (.inr g)
  · exact overwrite_at (graphPorts p) _ _ (.inl g)

noncomputable def stationWeight (y : W → Bool) (A B : GraphPair p → Bool) :=
  (scale^Fintype.card (GraphPair p) * chi A (stationBits p y true)) *
    (scale^Fintype.card (GraphPair p) * chi B (stationBits p y false))

private theorem not_graph {w : Fresh n p.length} (h : ∀ s g, stationPort p s g ≠ w) : w ∉ Set.range (graphPorts p) := by
  rintro ⟨g|g,e⟩
  · exact h true g e
  · exact h false g e

private theorem live_not_graph (i : Link p) : (.inl (i.1,live (p.get i.1) i.2) : Fresh n p.length) ∉ Set.range (graphPorts p) := by
  apply not_graph
  rintro s ⟨⟨⟨j,t⟩,ht⟩,u,r⟩ eq
  obtain ⟨ej,ew⟩ := Prod.mk.inj (Sum.inl.inj eq)
  change j = i.1 at ej
  subst j
  exact live_station_separate _ i.2 t u s r ht ew.symm

private theorem unnamed_not_graph (w : Fresh n p.length) (h : unname _ w = none) : w ∉ Set.range (graphPorts p) := by
  apply not_graph; rintro s g e
  have h' := (stationPort_name p s g).symm.trans ((congrArg (unname _) e).trans h)
  contradiction

private theorem unused_link (w : W) (hp : producer w = none) (hd : ∀ i, downstream p i ≠ w) : w ∉ Set.range (linkPorts p) := by
  rintro ⟨g|g,e⟩
  · have bad := (producer_upstream p g).symm.trans ((congrArg producer e).trans hp)
    contradiction
  · exact hd g e

private theorem unused_station_link (w : Fresh n p.length) (i : Link p) (hw : .inr w = upstream p i ∨ .inr w = downstream p i) :
    w ∉ Set.range (graphPorts p) := by
  apply not_graph; rintro s g rfl
  rcases hw with h|h
  · exact station_outside_links p s g ⟨.inl i,h.symm⟩
  · exact station_outside_links p s g ⟨.inr i,h.symm⟩

theorem setStations_upstream (y : W → Bool) (A B : GraphPair p → Bool) (i : Link p) :
    νAt p (setStations p y A B) i = νAt p y i := by
  rcases e : upstream p i with q|w
  · simp [νAt,e,setStations]
  · simp only [νAt,e,setStations,Sum.elim_inr]
    exact overwrite_else _ _ _ _ (unused_station_link p w i (Or.inl e.symm))

theorem setStations_downstream (y : W → Bool) (A B : GraphPair p → Bool) (i : Link p) :
    μAt p (setStations p y A B) i = μAt p y i :=
  overwrite_else _ _ _ _ (unused_station_link p _ i (Or.inr rfl))

theorem path_input (y : W → Bool) (a : Link p → Bool) (b : GraphPair p → Bool) (i : Link p) :
    pathState p y a b (.inl (i.1,.inl (.inl i.2))) = xor (μAt p y i) (a i) := by
  rw [pathState,overwrite_else _ _ _ _ (unused_station_link p _ i (Or.inr rfl))]
  exact overwrite_at (linkPorts p) _ _ (.inr i)

theorem path_station (y : W → Bool) (a : Link p → Bool) (b : GraphPair p → Bool) (s : Bool) (g : GraphPair p) :
    pathState p y a b (stationPort p s g) = if s then stationBits p y s g else b g := by
  cases s
  · exact overwrite_at (graphPorts p) _ _ (.inr g)
  · exact overwrite_at (graphPorts p) _ _ (.inl g)

def nextWord (y : W → Bool) (a : Link p → Bool) (j : Fin p.length) (q : Fin n) :=
  if h : j.val+1 < p.length then a (⟨j.val+1,h⟩,q)
  else y (.inr (.inl (j,live (p.get j) q)))

def finalWord (y : W → Bool) (q : Fin n) :=
  if h : p.length = 0 then y (.inl q)
  else y (.inr (.inl (⟨p.length-1,by omega⟩,live p[p.length-1] q)))

theorem nextWord_setStations (y : W → Bool) (A Z : GraphPair p → Bool) (a : Link p → Bool) (j : Fin p.length) :
    nextWord p (setStations p y A Z) a j = nextWord p y a j := by
  funext q; unfold nextWord; split
  · rfl
  · exact overwrite_else _ _ _ _ (live_not_graph p (j,q))

theorem finalWord_setStations (y : W → Bool) (A Z : GraphPair p → Bool) :
    finalWord p (setStations p y A Z) = finalWord p y := by
  funext q; unfold finalWord; split
  · rfl
  · rename_i h; exact overwrite_else _ _ _ _ (live_not_graph p (⟨p.length-1,by omega⟩,q))

theorem path_live (y : W → Bool) (a : Link p → Bool) (b : GraphPair p → Bool) (j : Fin p.length) (q : Fin n) :
    pathState p y a b (.inl (j,live (p.get j) q)) = nextWord p y a j q := by
  rw [pathState,overwrite_else _ _ _ _ (live_not_graph p (j,q))]
  unfold nextWord
  split
  · rename_i h
    exact overwrite_at (linkPorts p) _ _ (.inl (⟨j.val+1,h⟩,q))
  · rename_i h
    have prod : producer (Sum.inr (.inl (j,live (p.get j) q))) = some (j.val+1,q) := by unfold live; split <;> rfl
    have outside : (.inr (.inl (j,live (p.get j) q)) : W) ∉ Set.range (linkPorts p) := by
      rintro ⟨i|i,e⟩
      · have bad := Option.some.inj ((producer_upstream p i).symm.trans ((congrArg producer e).trans prod))
        have hij := congrArg Prod.fst bad
        have hi := i.1.isLt
        change i.1.val = j.val+1 at hij
        omega
      · have bad : none = some (j.val+1,q) := (congrArg producer e).trans prod
        contradiction
    change overwrite _ _ _ _ = _
    rw [overwrite_else _ _ _ _ outside]
    by_cases idle : (ofPhysical p[j.val]).rotation q = .identity <;> simp [beforeLabels,tableMove,live,idle,labelIndex]

theorem path_data (y : W → Bool) (a : Link p → Bool) :
    beforeLinks p y a ∘ Sum.inl = input (Function.curry a) (finalWord p y) := by
  rcases p with _|⟨l,ls⟩
  · funext q
    have outside : (Sum.inl q : Physical n 0) ∉ Set.range (linkPorts []) := by rintro ⟨i|i,h⟩ <;> exact Fin.elim0 i.1
    exact overwrite_else _ _ _ _ outside
  · funext q; exact overwrite_at (linkPorts (l::ls)) _ _ (.inl (0,q))

end DepthReduction.Seed.Native.Spatial
