module

public import DepthReduction.SeedStageReadout

/-! # Spatial Choi, rail, dummy and label factors on an assigned path -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

def spinning (i : Link p) := (ofPhysical (p.get i.1)).rotation i.2 ≠ .identity
instance (i : Link p) : Decidable (spinning p i) := by unfold spinning; infer_instance

def chooseSite (f : Turning p → Bool) (z : Link p → Bool) (j : Fin p.length) (q : Fin n) :=
  if h : spinning p (j,q) then f ⟨(j,q),h⟩ else z (j,q)

def auxBit (y : W → Bool) (j : Fin p.length) (q : Fin n) : Bool :=
  if spinning p (j,q) then rawSlot p y j (.inr (.inl (q,.inr (.inr 1)))) else false

def rawLabel (y : W → Bool) (j : Fin p.length) (i : Coord n) :=
  xor (y (labelPort p (j,i))) (rowBits (ofPhysical (p.get j)).transfer
    (bellBits (fun q => μAt p y (j,q)) (fun q => νAt p y (j,q))) i)

def railInput (y : W → Bool) (a : Link p → Bool) (A b : GraphPair p → Bool)
    (j : Fin p.length) (q : Fin n) :=
  if h : spinning p (j,q) then
    let t : Turning p := ⟨(j,q),h⟩
    Sum.elim (Sum.elim (railsWord p b t false) (railsWord p A t true))
      (Sum.elim (railsWord p b t true) (word2 (nextWord p y a j q) (auxBit p y j q)))
  else fun r => rawSlot p y j (.inr (.inl (q,r)))

def initialOutput (y : W → Bool) (a : Link p → Bool) (A : GraphPair p → Bool) (j : Fin p.length) :=
  chooseSite p (fun t => A (t,false,false)) (fun i => nextWord p y a i.1 i.2) j

def dummyInput (y : W → Bool) (A : GraphPair p → Bool) (j : Fin p.length) :=
  chooseSite p (fun t => A (t,false,true)) (fun i => rawSlot p y i.1 (.inr (.inr (.inl i.2)))) j

private theorem at_station (y : W → Bool) (a : Link p → Bool) (A Z b : GraphPair p → Bool)
    (t : Turning p) (back side r : Bool) :
    pathState p (setStations p y A Z) a b (.inl (t.val.1,bell t.val.2 back side r)) =
      if side then A (t,back,r) else b (t,back,r) := by
  change pathState _ _ _ _ (stationPort p side (t,back,r)) = _
  rw [path_station,setStations_at]
  cases side <;> rfl

private theorem sourceOut (y : W → Bool) (a : Link p → Bool) (A Z b : GraphPair p → Bool)
    (j : Fin p.length) (q : Fin n) :
    pathState p (setStations p y A Z) a b (.inl (j,.inl (.inr q))) = initialOutput p y a A j q := by
  unfold initialOutput chooseSite; split
  · rename_i h
    exact at_station p y a A Z b ⟨(j,q),h⟩ false true false
  · rename_i h
    have e : live (p.get j) q = .inl (.inr q) := ite_eq_left (Classical.not_not.mp h)
    rw [←e,path_live,nextWord_setStations]

private theorem dummy (y : W → Bool) (a : Link p → Bool) (A Z b : GraphPair p → Bool)
    (j : Fin p.length) (q : Fin n) :
    pathState p (setStations p y A Z) a b (.inl (j,.inr (.inr (.inl q)))) = dummyInput p y A j q := by
  unfold dummyInput chooseSite; split
  · rename_i h; exact at_station p y a A Z b ⟨(j,q),h⟩ false true true
  · rename_i h; exact idle_dummy _ _ _ _ _ _ _ _ (Classical.not_not.mp h)

private theorem rails (y : W → Bool) (a : Link p → Bool) (A Z b : GraphPair p → Bool)
    (j : Fin p.length) (q : Fin n) (r : Rails) :
    pathState p (setStations p y A Z) a b (.inl (j,.inr (.inl (q,r)))) = railInput p y a A b j q r := by
  unfold railInput; split
  · rename_i h
    let t : Turning p := ⟨(j,q),h⟩
    rcases r with (i|i)|(i|i)
    · fin_cases i
      · exact at_station p y a A Z b t false false false
      · exact at_station p y a A Z b t false false true
    · fin_cases i
      · exact at_station p y a A Z b t true true false
      · exact at_station p y a A Z b t true true true
    · fin_cases i
      · exact at_station p y a A Z b t true false false
      · exact at_station p y a A Z b t true false true
    · fin_cases i
      · have e : live (p.get j) q = .inr (.inl (q,.inr (.inr 0))) := ite_eq_right h
        exact (e ▸ path_live p (setStations p y A Z) a b j q).trans (congrFun (nextWord_setStations p y A Z a j) q)
      · change _ = auxBit p y j q
        rw [auxBit,ite_eq_left h]
        exact return_dummy p y A Z b a j q
  · rename_i h; exact idle_rails _ _ _ _ _ _ _ _ (Classical.not_not.mp h) r

theorem stage_factors (y : W → Bool) (a : Link p → Bool) (A Z b : GraphPair p → Bool) (j : Fin p.length) :
    stageCore (p.get j) (fun w => pathState p (setStations p y A Z) a b (.inl (j,w))) =
      choiState [p.get j] (Sum.elim (fun q => xor (μAt p y (j,q)) (a (j,q))) (initialOutput p y a A j)) *
        ((∏ q, railState ((ofPhysical (p.get j)).rotation q) (railInput p y a A b j q)) *
          (basis (fun _ => false) (dummyInput p y A j) *
            basis (fun _ => false) (rawLabel p y j ∘ coordinate.symm))) := by
  unfold stageCore
  congr 1
  · apply congrArg; funext i
    rcases i with q|q
    · exact (path_input p _ a b (j,q)).trans (congrArg (xor · _) (setStations_downstream p y A Z (j,q)))
    · exact sourceOut p y a A Z b j q
  · congr 1
    · apply Finset.prod_congr rfl; intro q _
      apply congrArg; funext r; exact rails p y a A Z b j q r
    · congr 1
      · exact congrArg _ (funext (dummy p y a A Z b j))
      · apply congrArg; funext i
        obtain ⟨c,rfl⟩ := coordinate.surjective i
        simpa only [Function.comp_apply,Equiv.symm_apply_apply,sourceAt,rawLabel] using path_labels p y A Z b a j c

end DepthReduction.Seed.Native.Spatial
