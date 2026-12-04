module

public import DepthReduction.RoundWriteClocks

/-! # Composing a terminal Hadamard clock with a disjoint internal cut -/

@[expose] public section
namespace DepthReduction.Circuit.FourierClockKernel
open CutKernel Slots NativeBank

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A state at a fixed input column has a diagonal coefficient followed
by coordinatewise H entries. The last clock may be combined with this
kernel when its output coordinates do not enter that coefficient. -/
theorem read_matrix (first last : Finset W) (disj : Disjoint first last) (D : Ket W)
    (external : ∀ y z : W → Bool, (∀ i ∉ last, y i = z i) → D y = D z)
    (x y : W → Bool) :
    run (Pairing.RoundWriteClocks.clock last) (fun z => D z * entries first x z) y =
      D y * entries (first ∪ last) x y := by
  classical
  let ψ : Ket W := fun z => D z * entries first x z
  have span : ψ = ∑ z, ψ z • basis z := by funext q; simp [basis,Finset.sum_apply,mul_ite]
  have expand := congrArg (fun v => linearRun (Pairing.RoundWriteClocks.clock last) v y) span
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearRun_apply,Pairing.RoundWriteClocks.clock_entry] at expand
  change run _ ψ y = _
  rw [expand]
  let mid (w : W) := if w ∈ last then x w else y w
  rw [Finset.sum_eq_single mid]
  · have same := external mid y (by intro i h; simp [mid,h])
    change (D mid * entries first x mid) * entries last mid y = _
    rw [same,mul_assoc]; congr 1
    rw [entries,entries,entries,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    by_cases l : i ∈ last
    · have f : i ∉ first := fun h => Finset.disjoint_left.mp disj h l
      simp [mid,l,f]
    · simp [mid,l]
  · intro z _ diff
    obtain ⟨i,ne⟩ : ∃ i, z i ≠ mid i := by simpa [funext_iff] using diff
    by_cases l : i ∈ last
    · have f : i ∉ first := fun h => Finset.disjoint_left.mp disj h l
      have h : z i ≠ x i := by simpa [mid,l] using ne
      have zero : entries first x z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,h])
      simp [ψ,zero]
    · have h : y i ≠ z i := Ne.symm (by simpa [mid,l] using ne)
      have zero : entries last z y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [l,h])
      simp [zero]
  · simp

end DepthReduction.Circuit.FourierClockKernel
