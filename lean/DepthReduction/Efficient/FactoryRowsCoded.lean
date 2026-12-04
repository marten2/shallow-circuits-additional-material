module

public import DepthReduction.Efficient.FactoryRows
public import DepthReduction.Efficient.FactoryCodePhase

/-! # Compiling the controlled residue factory rows -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows

open Circuit CodeSeed

noncomputable instance codedSeedEq (k : ℕ) : DecidableEq (ControlledWire k) := Classical.decEq _

noncomputable def codedPhasePolys (k : ℕ) : List (Bank.Poly (ControlledWire k)) :=
  Finset.univ.toList.map (controlledPhaseRows k)

noncomputable def codedWritePolys (k : ℕ) : List (Bank.Poly (ControlledWire k)) :=
  Finset.univ.toList.map (controlledEncodeRows k)

noncomputable def codedPhases (k : ℕ) : Polys (ControlledWire k) :=
  phasePolys (codedPhasePolys k)

noncomputable def codedWrites (k : ℕ) : Polys (ControlledWire k) :=
  (codedWritePolys k).map ofPoly

theorem coded_height (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    ∀ ts ∈ codedPhases k ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 5 := by
  intro ts hts
  rcases List.mem_append.mp hts with hp|hw
  · apply phasePolys_height _ _ _ _ hp
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact Bank.degree_mono (controlledPhaseRows_degree k lo hi i) (by decide)
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    apply ofPoly_height
    exact Bank.degree_mono (controlledEncodeRows_degree k i) (max_le (hi.trans (by decide)) (by decide))

theorem coded_phase_exact (k : ℕ) (lo : 3 ≤ k) (x : ControlledWire k → Bool) :
    eighthRoot ^ phaseConstant (codedPhasePolys k) * eighthRoot ^ power x (codedPhases k) =
      totalPhase k (∑ i, reflectTuple k (x ∘ Sum.inl) (codeword k x) i) := by
  rw [codedPhases, phasePolys_power, ← controlledPhaseRows_exact k lo]
  unfold codedPhasePolys PhaseLayer.factor
  rw [List.map_map, Finset.sum_map_toList, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  change eighthRoot ^ (Bank.eval (controlledPhaseRows k i) x).toNat =
    PhaseLayer.Kind.T.factor (Bank.eval (controlledPhaseRows k i) x)
  cases Bank.eval (controlledPhaseRows k i) x <;>
    simp [PhaseLayer.Kind.factor, PhaseLayer.Kind.root]

theorem coded_write_exact (k : ℕ) (x : ControlledWire k → Bool) (i : ControlledColumn k) :
    xor (bias (controlledEncodeRows k i)) (value x (ofPoly (controlledEncodeRows k i))) =
      controlledEncode k x i := by
  rw [ofPoly_value, congrFun (controlledEncodeRows_exact k x) i]

theorem coded_phase_constant_norm (k : ℕ) : ‖eighthRoot ^ phaseConstant (codedPhasePolys k)‖ = 1 := by
  have e : ‖eighthRoot‖ ^ 8 = 1 := by rw [← norm_pow, root_eight, norm_one]
  have h := (pow_eq_one_iff_of_nonneg (norm_nonneg eighthRoot) (by decide : 8 ≠ 0)).1 e
  rw [norm_pow, h, one_pow]

theorem coded_prefix_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    depth (leading (codedPhases k) (codedWrites k)) ≤ 36 :=
  leading_depth _ _ (coded_height k lo hi)

theorem coded_tail_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    depth (tail (codedPhases k) (codedWrites k)) ≤ 2 :=
  tail_depth _ _ (coded_height k lo hi)

end DepthReduction.Efficient.Factory.Schedule.Rows
