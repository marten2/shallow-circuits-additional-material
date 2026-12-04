module

public import DepthReduction.ExteriorBellRecords

/-! # Eliminating the free exterior of the physical preparation

On every input half, the idle preparation fixes its bit to the Choi sample.
The independent probe controls remain free until the final Fourier sum.
-/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit NativeBank Paper.Composition RoundLayout RoundEntrance.Placed
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable (s : RoundState)

abbrev AxisBits := BellAxis s → Bool

def mix (p a : AxisBits s) (q : BellBit s) := if q.2 then a q.1 else p q.1

def sideAssignments : (AxisBits s × AxisBits s) ≃ (BellBit s → Bool) where
  toFun z := mix s z.1 z.2
  invFun f := (fun a => f (a,false),fun a => f (a,true))
  left_inv _ := rfl
  right_inv f := by funext ⟨a,i⟩; cases i <;> rfl

def sourceFields (a : s.fresh.Wire → Bool) : AxisBits s := fun v => a (sourcePort _ s.chain.cut v)

def onlyInputOutside (a : s.fresh.Wire → Bool) := ∀ w, w ∉ Set.range (blockRegisters _ s.chain.cut) →
  (∀ v : BellAxis s, w ≠ sourcePort _ s.chain.cut v) → a w = false

def spareDefault (f : BellSpare s → Bool) := spareWeight s (bellField s (fun _ => false) f) (fun _ => false)

private theorem probe_ne_source (v w : BellAxis s) : RoundEntrance.probePort _ s.chain.cut v ≠ sourcePort _ s.chain.cut w :=
  fun eq => RoundEntrance.Placed.probe_ne_input (O := s.old.Wire) _ _ v w (congrArg Sum.inr eq)

private theorem source_clear (w : BellAxis s) : sourcePort _ s.chain.cut w ∉ probePorts _ s.chain.cut := by
  rintro hit
  obtain ⟨v,_,eq⟩ := List.mem_map.mp hit
  exact probe_ne_source s v w eq

theorem spareWeight_fixed (a : s.fresh.Wire → Bool) (support : onlyInputOutside s a)
    (p : AxisBits s) (f : BellSpare s → Bool) :
    spareWeight s (bellField s (mix s p (sourceFields s a)) f) a = spareDefault s f := by
  classical
  let t := mix s p (sourceFields s a)
  have aux (b : Pair s) : scratch s (bellField s t f) b = scratch s (bellField s (fun _ => false) f) b := by
    funext u; apply external_clear
    intro v hv edge
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    rcases (Finset.mem_insert.mp edge) with h|h
    · cases h
    · cases Finset.mem_singleton.mp h
  change spareWeight s (bellField s t f) a = _
  unfold spareDefault spareWeight
  simp only [aux]
  apply congrArg (_ * ·)
  rw [FamilyPreparation.idle_full _ _ _ _ (fun i => List.mem_finRange i),FamilyPreparation.idle_full _ _ _ _ (fun i => List.mem_finRange i)]
  congr 1
  apply propext
  have one (w : s.fresh.Wire) (out : w ∉ Set.range (blockRegisters _ s.chain.cut)) :
      clearProbes _ s.chain.cut (external s (bellField s t f)) w = a w ↔
      clearProbes _ s.chain.cut (external s (bellField s (fun _ => false) f)) w = false := by
    by_cases source : ∃ v : BellAxis s, w = sourcePort _ s.chain.cut v
    · obtain ⟨v,rfl⟩ := source
      simp only [clearProbes,ite_eq_right (source_clear s v)]
      change external s _ (bellWire s (v,true)) = _ ↔ external s _ (bellWire s (v,true)) = _
      rw [bellField_read,bellField_read]; simp [t,mix,sourceFields]
    · have nope : ∀ v : BellAxis s, w ≠ sourcePort _ s.chain.cut v := fun v eq => source ⟨v,eq⟩
      rw [support w out nope]
      by_cases probe : w ∈ probePorts _ s.chain.cut
      · simp [clearProbes,probe]
      · simp only [clearProbes,ite_eq_right probe]
        rw [external_clear s t w f (by
          intro v hv edge; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
          rcases (show w = RoundEntrance.probePort _ s.chain.cut u ∨ w = sourcePort _ s.chain.cut u from
            by simpa [EntranceBell.Pair.ports,pair] using edge) with h|h
          · exact probe (List.mem_map.mpr ⟨u,hu,h.symm⟩)
          · exact nope u h)]
  exact forall_congr' (fun w => forall_congr' (fun h => one w h))

theorem spareWeight_delta (a : s.fresh.Wire → Bool) (support : onlyInputOutside s a)
    (p v : AxisBits s) (f : BellSpare s → Bool) :
    spareWeight s (bellField s (mix s p v) f) a = if v = sourceFields s a then spareDefault s f else 0 := by
  classical
  split
  · rename_i h; subst v; exact spareWeight_fixed s a support p f
  · rename_i ne; by_contra nz; apply ne; funext w
    have h := sign_source_record s (bellField s (mix s p v) f) a w nz
    exact (bellField_read s (mix s p v) f (w,true)).symm.trans h

theorem sum_spareWeight (a : s.fresh.Wire → Bool) (support : onlyInputOutside s a) (F : (Exterior s → Bool) → ℂ) :
    (∑ z, spareWeight s z a * F z) =
      ∑ p : AxisBits s, ∑ f : BellSpare s → Bool, spareDefault s f *
        F (bellField s (mix s p (sourceFields s a)) f) := by
  classical
  rw [←(extAssignment s).sum_comp (fun z => spareWeight s z a * F z),Fintype.sum_prod_type]
  change (∑ t : BellBit s → Bool, ∑ f : BellSpare s → Bool, spareWeight s (bellField s t f) a * F (bellField s t f)) = _
  rw [←(sideAssignments s).sum_comp (fun t => ∑ f, spareWeight s (bellField s t f) a * F (bellField s t f)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro p _
  change (∑ v : AxisBits s, ∑ f : BellSpare s → Bool, spareWeight s (bellField s (mix s p v) f) a * F (bellField s (mix s p v) f)) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro f _
  rw [Finset.sum_eq_single (sourceFields s a),spareWeight_fixed s a support]
  · intro t _ ne; rw [spareWeight_delta s a support,ite_eq_right ne,zero_mul]
  · simp

end
end DepthReduction.Pairing.BlockResidual
