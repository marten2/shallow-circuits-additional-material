module

public import DepthReduction.NativeProbeRoute
public import DepthReduction.ProbeLinks

/-! # Contracting the spatial Choi links against the switched graph phases

One link block is the graph-basis Choi state prepared between neighbouring
stations. Every term of its contraction consists of this state, the selected
CZ phase, and the two normalized Hadamard readout factors. Summing its
outgoing endpoint word enforces the selected permutation and X correction.
-/

@[expose] public section
namespace DepthReduction.ProbeProgram.Kernel
open Circuit NativeBank Seed.Native Slots Native ProbeAmplitude

noncomputable def link (u b : Seed.Native.Word n) := scale^(2*n) * character u b

def matching (π : Equiv.Perm (Fin n)) (a u : Seed.Native.Word n) :=
  ∏ j, phase (a (π.symm j) && u j)

noncomputable def readout (ν μ a u : Seed.Native.Word n) :=
  scale^(2*n) * character a ν * character u μ

private theorem bit_sum (a b μ : Bool) :
    (∑ u : Bool, (scale*scale) * phase (u && b) * phase (a && u) * phase (u && μ)) =
      if b = xor a μ then 1 else 0 := by
  cases a <;> cases b <;> cases μ <;> norm_num [scale_sq,phase]

theorem link_contraction (π : Equiv.Perm (Fin n)) (ν μ a b : Seed.Native.Word n) :
    (∑ u : Seed.Native.Word n, link u b * matching π a u * readout ν μ a u) =
      scale^(2*n) * character a ν * basis (fun j => xor (a (π.symm j)) (μ j)) b := by
  have norm : (∏ _i : Fin n, (scale*scale)) = scale^(2*n) := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul,pow_two]
  have term (u : Seed.Native.Word n) :
      link u b * matching π a u * readout ν μ a u =
        (scale^(2*n) * character a ν) *
          ∏ i, (scale*scale) * phase (u i && b i) * phase (a (π.symm i) && u i) * phase (u i && μ i) := by
    simp only [link,matching,readout,Finset.prod_mul_distrib,norm,character]
    ring
  simp only [term,←Finset.mul_sum]
  rw [←Fintype.prod_sum (fun i u => (scale*scale) * phase (u && b i) * phase (a (π.symm i) && u) * phase (u && μ i))]
  simp only [bit_sum,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one,basis,funext_iff]

/-- The path integral of a station on an arbitrary incoming amplitude
function. Each static link, graph edge and readout appears exactly once. -/
noncomputable def step (h : ProbeAmplitude.Hop (Fin n)) (ψ : Ket (Fin n)) : Ket (Fin n) := fun b =>
  ∑ a : Seed.Native.Word n, ψ a * ∑ u : Seed.Native.Word n,
    link u b * matching h.matchRail a u * readout (word h.z) (word h.x) a u

theorem step_exact (h : ProbeAmplitude.Hop (Fin n)) (ψ : Ket (Fin n)) :
    step h ψ = hopBranch h ψ := by
  funext b
  simp only [step,hopBranch,teleport_matched_exact,link_contraction,run_nil,Sum.elim_inl,Sum.elim_inr,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  change ψ a * (scale^(2*n) * character a (word h.z) * basis (fun j => xor (a (h.matchRail.symm j)) (word h.x j)) b) =
    scale^(2*n) * (ψ a * character a (word h.z) * basis (fun j => xor (a (h.matchRail.symm j)) (word h.x j)) b)
  ring

noncomputable def contract (hs : List (ProbeAmplitude.Hop (Fin n))) (ψ : Ket (Fin n)) : Ket (Fin n) :=
  hs.foldl (fun η h => step h η) ψ

theorem contract_exact (hs : List (ProbeAmplitude.Hop (Fin n))) (ψ : Ket (Fin n)) :
    contract hs ψ = Native.contract hs ψ := by
  simp only [contract,Native.contract,step_exact]

/-- Both spatial route sums yield exactly the branch of the paper probe,
including the normalized dummy readouts and the accepting CZ. -/
theorem routed (r : Route α) (v : α → Bool) (a b : Bit) :
    let k := r.program.length
    let left := contract (r.hops v false) (signedState (insertBit vacuum 0 a 0))
    let right := contract (r.hops v true) (signedState (insertBit vacuum 0 b 0))
    exitAmp (Fin.last k) (r.exitWord v false) (r.exitWord v true) left right =
      scale^(2*(k+1)*(2*k+1)) * sign (r.exponent v 0 0 + bit (r.controls.all v)*a*b +
        a*bit (Bank.eval (r.compile false) v) + b*bit (Bank.eval (r.compile true) v)) := by
  dsimp only
  rw [contract_exact,contract_exact]
  exact Native.routed_probe r v a b

end DepthReduction.ProbeProgram.Kernel
