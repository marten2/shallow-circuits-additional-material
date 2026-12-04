module

public import DepthReduction.SeedStationPorts

/-! # The resource entries at one actual station and one interstage link -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

private theorem stage_outside (j : Fin p.length) (w : Stage n)
    (hl : ∀ q, live (p.get j) q ≠ w) (hd : ∀ q, (Sum.inl (.inl q) : Stage n) ≠ w) :
    (Sum.inr (.inl (j,w)) : W) ∉ Set.range (linkPorts p) := by
  rintro ⟨i|i,h⟩
  · obtain ⟨⟨_|k,hk⟩,q⟩ := i
    · contradiction
    · change Sum.inr (Sum.inl ((⟨k,by omega⟩ : Fin p.length),live p[k] q)) = (Sum.inr (Sum.inl (j,w)) : W) at h
      obtain ⟨e,ew⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
      subst j; exact hl q ew
  · exact hd i.2 (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h)))

private theorem nonstation (w : Fresh n p.length) (hn : ∀ s g, stationPort p s g ≠ w) :
    w ∉ Set.range (graphPorts p) := by
  rintro ⟨g|g,e⟩
  · exact hn true g e
  · exact hn false g e

def site : Stage n → Option (Fin n)
  | .inl (.inr q) | .inr (.inl (q,_)) | .inr (.inr (.inl q)) => some q
  | _ => none

theorem site_bell (q : Fin n) (u s r : Bool) : site (bell q u s r) = some q := by
  cases u <;> cases s <;> cases r <;> rfl

private theorem idle_not_graph {j : Fin p.length} {q : Fin n} (idle : (ofPhysical (p.get j)).rotation q = .identity)
    (w : Stage n) (hw : site w = some q) : (Sum.inl (j,w) : Fresh n p.length) ∉ Set.range (graphPorts p) := by
  apply nonstation
  rintro s ⟨⟨⟨k,t⟩,ht⟩,u,r⟩ h
  obtain ⟨ej,ew⟩ := Prod.mk.inj (Sum.inl.inj h)
  change k = j at ej
  subst k
  have et : t=q := Option.some.inj ((site_bell t u s r).symm.trans ((congrArg site ew).trans hw))
  subst t; exact ht idle

private theorem stable (y : W → Bool) (A Z b : GraphPair p → Bool) (a : Link p → Bool)
    (j : Fin p.length) (w : Stage n) (hs : (.inl (j,w) : Fresh n p.length) ∉ Set.range (graphPorts p))
    (hl : (.inr (.inl (j,w)) : W) ∉ Set.range (linkPorts p)) :
    pathState p (setStations p y A Z) a b (.inl (j,w)) =
      beforeLabels p (setStations p y A Z) (.inr (.inl (j,w))) := by
  rw [pathState,overwrite_else _ _ _ _ hs]
  change overwrite _ _ _ _ = _
  rw [overwrite_else _ _ _ _ hl]

private theorem after_labels (y : W → Bool) (A Z b : GraphPair p → Bool) (a : Link p → Bool)
    (j : Fin p.length) (w : Stage n) (hs : (.inl (j,w) : Fresh n p.length) ∉ Set.range (graphPorts p))
    (hl : (.inr (.inl (j,w)) : W) ∉ Set.range (linkPorts p))
    (hb : labelIndex p (.inr (.inl (j,w))) = none) :
    pathState p (setStations p y A Z) a b (.inl (j,w)) = y (.inr (.inl (j,w))) := by
  rw [stable _ _ _ _ _ _ _ _ hs hl]
  simp only [beforeLabels,tableMove,hb,setStations,Sum.elim_inr]
  exact overwrite_else _ _ _ _ hs

def rawSlot (y : W → Bool) (j : Fin p.length) (w : Stage n) := y (.inr (.inl (j,w)))

theorem idle_dummy (y : W → Bool) (A Z b : GraphPair p → Bool) (a : Link p → Bool) (j : Fin p.length) (q : Fin n)
    (idle : (ofPhysical (p.get j)).rotation q = .identity) :
    pathState p (setStations p y A Z) a b (.inl (j,.inr (.inr (.inl q)))) = rawSlot p y j (.inr (.inr (.inl q))) := by
  apply after_labels p _ _ _ _ _ _ _ (idle_not_graph p idle _ rfl) _ rfl
  apply stage_outside <;> intro t
  · unfold live; split <;> simp
  · simp

theorem idle_rails (y : W → Bool) (A Z b : GraphPair p → Bool) (a : Link p → Bool) (j : Fin p.length) (q : Fin n)
    (idle : (ofPhysical (p.get j)).rotation q = .identity) (r : Rails) :
    pathState p (setStations p y A Z) a b (.inl (j,.inr (.inl (q,r)))) = rawSlot p y j (.inr (.inl (q,r))) := by
  apply after_labels p _ _ _ _ _ _ _ (idle_not_graph p idle _ rfl) _ rfl
  apply stage_outside <;> intro t
  · unfold live; split <;> simp
    intro eq; subst t; contradiction
  · simp

theorem return_dummy (y : W → Bool) (A Z b : GraphPair p → Bool) (a : Link p → Bool) (j : Fin p.length) (q : Fin n) :
    pathState p (setStations p y A Z) a b (.inl (j,.inr (.inl (q,.inr (.inr 1))))) =
      rawSlot p y j (.inr (.inl (q,.inr (.inr 1)))) := by
  apply after_labels p _ _ _ _ _ _ _ _ _ rfl
  · apply nonstation
    rintro s ⟨t,u,r⟩ h
    cases u <;> cases s <;> cases r <;> simp [stationPort,bell] at h
  · apply stage_outside <;> intro t
    · unfold live; split <;> simp
    · simp

theorem path_labels (y : W → Bool) (A Z b : GraphPair p → Bool) (a : Link p → Bool) (j : Fin p.length) (i : Coord n) :
    pathState p (setStations p y A Z) a b (.inl (j,sourceAt i)) =
      xor (y (labelPort p (j,i))) (rowBits (ofPhysical (p.get j)).transfer
        (bellBits (fun q => μAt p y (j,q)) (fun q => νAt p y (j,q))) i) := by
  have hs : (.inl (j,sourceAt i) : Fresh n p.length) ∉ Set.range (graphPorts p) := by
    apply nonstation; rintro s ⟨t,u,r⟩ h
    cases u <;> cases s <;> cases r <;> simp [stationPort,bell,sourceAt] at h
  have hl : (.inr (.inl (j,sourceAt i)) : W) ∉ Set.range (linkPorts p) := by
    apply stage_outside <;> intro t
    · unfold live; split <;> simp [sourceAt]
    · simp [sourceAt]
  rw [stable _ _ _ _ _ _ _ _ hs hl]
  change tableMove _ _ _ _ (labelPort p (j,i)) = _
  rw [label_value]
  have lab : setStations p y A Z (labelPort p (j,i)) = y (labelPort p (j,i)) :=
    overwrite_else _ _ _ _ hs
  rw [lab]
  change xor _ (rowBits _ (bellBits (fun q => μAt p (setStations p y A Z) (j,q)) (fun q => νAt p (setStations p y A Z) (j,q))) _) = _
  simp only [setStations_upstream,setStations_downstream]

def railsWord (v : GraphPair p → Bool) (t : Turning p) (back : Bool) : Word 2 :=
  word2 (v (t,back,false)) (v (t,back,true))

end DepthReduction.Seed.Native.Spatial
