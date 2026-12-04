module

public import DepthReduction.NamedWriteMatrix
public import DepthReduction.FourierClockKernel
public import DepthReduction.PassAmplitude

/-! # The matrix after terminal readout on the full fresh register -/

@[expose] public section
namespace DepthReduction.Pairing.NamedWriteMatrix
open Bank Circuit TerminalChain NativeBank CutKernel Paper.Composition RoundWriteKernel Slots
noncomputable section
variable (s : RoundState)

def internal := seen (fun j (q : s.fresh.Wire) => s.cutAt j (.inr q)) (banks s).length

def terminal := RoundWriteClocks.targets s.chain.banks s.chain.cut RoundWriteClocks.endBit

def into (x : s.fresh.Wire → Bool) : Reg s → Bool := Sum.elim (fun _ => false) x

def freshDiagonal (x y : s.fresh.Wire → Bool) := diagonal s (into s x) (into s y)

theorem fresh_matrix (x y : s.fresh.Wire → Bool) :
    s.freshMiddle 1 s.advance.chain.steps (basis x) y =
      freshDiagonal s x y * entries (internal s) x y := by
  classical
  have eq := matrix s (into s x) (into s y)
  rw [show basis (into s x) = tensor (basis (fun _ => false)) (basis x) from tensor_basis ..,
    s.scheduled_tensor] at eq
  have init : tensor (basis (fun _ : s.old.Wire => false)) (s.freshMiddle 1 s.advance.chain.steps (basis x)) (into s y) =
      s.freshMiddle 1 s.advance.chain.steps (basis x) y := by
    change basis (fun _ : s.old.Wire => false) (fun _ => false) * _ = _
    simp [basis]; rfl
  rw [init] at eq
  rw [eq]; congr 1
  rw [entries,Fintype.prod_sum_type]
  have no (i : s.old.Wire) : (.inl i : Reg s) ∉ seen s.cutAt (banks s).length := by
    simp only [seen,Finset.mem_filter,Finset.mem_univ,true_and]; rintro ⟨_,_,_,h⟩; cases h
  simp only [no,ite_false,into,Sum.elim_inl,ite_true,Finset.prod_const_one,one_mul]
  apply Finset.prod_congr rfl; intro w _
  have e : Sum.inr w ∈ seen s.cutAt (banks s).length ↔ w ∈ internal s := by
    simp only [internal,seen,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : w ∈ internal s <;> by_cases v : y w = x w <;> simp only [e,h,Sum.elim_inr,v,ite_true,ite_false]

theorem disjoint : Disjoint (internal s) (terminal s) := by
  classical
  apply Finset.disjoint_left.mpr
  intro q inside final
  obtain ⟨k,_,_,hit⟩ : ∃ k, 0 < k ∧ k ≤ (banks s).length ∧ s.cutAt k (.inr q) := by simpa [internal,seen] using inside
  have last : RoundWriteClocks.onFresh RoundWriteClocks.endBit q := (RoundWriteClocks.mem_targets ..).mp final
  rcases q with ⟨w,h⟩|w
  · cases w <;> simp_all [RoundState.cutAt,nextCut,RoundWriteClocks.endBit,RoundWriteClocks.onFresh]
  · cases last

private theorem output_eq (x y z : s.fresh.Wire → Bool) (off : ∀ q ∉ terminal s, y q = z q) :
    freshDiagonal s x y = freshDiagonal s x z := by
  classical
  unfold freshDiagonal diagonal
  apply Finset.prod_congr rfl; intro i _
  have eq : mixed i.val (raw s (into s x)) (raw s (into s y)) =
      mixed i.val (raw s (into s x)) (raw s (into s z)) := by
    funext w
    dsimp only [mixed]
    split
    · rename_i c
      unfold raw
      split
      · rename_i hw
        change y (.inl ⟨w,hw⟩) = z (.inl ⟨w,hw⟩)
        apply off
        intro last
        have endBit : RoundWriteClocks.endBit w := (RoundWriteClocks.mem_targets ..).mp last
        cases w <;> simp_all [nextCut,RoundWriteClocks.endBit]
      · rfl
    · rfl
  rw [eq]

/-- The generated terminal Clifford and every internal Fourier gate have
now been combined into one normalized H entry per changing coordinate.
The diagonal is still the product of the actual scheduled bank phases. -/
theorem fresh_read_matrix (x y : s.fresh.Wire → Bool) :
    run (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut)
      (s.freshMiddle 1 s.advance.chain.steps (basis x)) y =
        freshDiagonal s x y * entries (internal s ∪ terminal s) x y := by
  have m := funext (fresh_matrix s x)
  rw [m]
  exact FourierClockKernel.read_matrix _ _ (disjoint s) _ (output_eq s x) x y

end
end DepthReduction.Pairing.NamedWriteMatrix
