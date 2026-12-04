module

public import DepthReduction.Efficient.ProbeSixPhysicalFactors
public import DepthReduction.Efficient.ProbeSixJunction

/-! # Normalized matrix entries of the six-qubit and right Bell readouts -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Bank Pairing ProbeProgram.Links SiteCompiler
open Pairing.Preparation.SlotSupport (coefficient)
open Pairing.Preparation.SiteBellReadout (atNat oddPorts)
open Seed.Native (character)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

/-- The normalized Fourier entry of an individual detector is the
computational six-port graph phase followed by its six Hadamard reads.
The incoming Fourier eigensector leaves four uniform source bits. -/
theorem job_weight_matrix (j : Jobs cut ls rs) (v : Wire → Bool) (a b : Bool) :
    let t := jobSelectors cut ls rs j
    let out := jobWord cut ls rs j v
    jobWeight cut ls rs j v a b =
      ∑ x : Ports → Bool, coefficient x out *
        (Slots.phase (eval (signs (List.finRange t.length)) (Sum.elim (v ∘ t.get) x)) *
          (if x 0 = a ∧ x 1 = b then Slots.scale^4 else 0)) := by
  dsimp only
  rw [jobWeight, runReadout_exact, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [signs_graph, Placement.slot_coefficient_walsh]
  simp only [OrderedData.walsh, Seed.Native.Spatial.walsh, readoutInput, Sum.elim_inr, mul_one, mul_assoc]

/-- One receiving-mask entry uses the default Bell phase and the native
normalized odd-side and final Hadamard coefficients. -/
theorem mask_branch_matrix (i : Fin rs.length) (m : Masks (rs.get i)) (v : Wire → Bool)
    (q : ZMod (2^arity rs i)) :
    let n := 2^arity rs i
    let out := fun j => v ((right cut ls (rs.get i)).bell m.val j)
    maskBranch cut ls rs i m v q =
      ∑ z : Fin n → Bool,
        (Slots.phase (PreparationGraph.bit (matching n (m.val.length%2 == 1) false) (atNat z)) *
          coefficient z (fun j => out j.val)) *
        ∑ y : Fin n → Bool, CutKernel.entries (oddPorts n) y z * maskMatrix cut ls rs i m v q y := by
  dsimp only
  rw [maskBranch]
  simp only [Preparation.SiteBellReadout.path, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  ring

end
end DepthReduction.Efficient.ProbeSix
