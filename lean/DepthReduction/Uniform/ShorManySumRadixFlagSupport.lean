module

public import DepthReduction.Uniform.ShorManySumRadixFlagReadout
public import DepthReduction.Uniform.ShorManySumRadixFlagConstants

/-! # The zero-probe readout writes the Hamming-weight flag on its exact support -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagSupport

open Circuit
open Exact.WeightProbe (weight block block_decides Probes Coset)
open ShorManySumRadixFlagReadout
open ShorManySumRadixFlagScatter (layout probes)
open ShorManySumRadixFlagPrefix (width seedWidth onlineWidth)
open ShorManySumRadixFlagConstants (seedCoord)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

noncomputable section

def dataWire (u : ℕ) (i : Fin u) : Frame u :=
  embedPrefix u (finSumFinEquiv (.inl (layout u (.inl (.inl i)))))

def digitWire (u : ℕ) (j : Tests u) (k : Probes u) (i : Coset u k.val) : Frame u :=
  embedPrefix u (finSumFinEquiv (.inr (seedCoord u ⟨((j,k),i.1),i.2⟩)))

def data {u : ℕ} (x : Frame u → Bool) : Fin u → Bool := x ∘ dataWire u

def markWord {u : ℕ} (x : Frame u → Bool) : Frame u → Bool :=
  Sum.elim (x ∘ embedPrefix u) (fun j => xor (x (targetWire u j)) (decide (weight (data x) = j.val))) ∘
    (finSumFinEquiv : Fin (width u) ⊕ Tests u ≃ Frame u).symm

theorem markWord_prefix (u : ℕ) (x : Frame u → Bool) (i : Fin (width u)) :
    markWord x (embedPrefix u i) = x (embedPrefix u i) := by
  have h : embedPrefix u i = finSumFinEquiv (.inl i : Fin (width u) ⊕ Tests u) := rfl
  rw [h,markWord,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem markWord_target (u : ℕ) (x : Frame u → Bool) (j : Tests u) :
    markWord x (targetWire u j) = xor (x (targetWire u j)) (decide (weight (data x) = j.val)) := by
  simp [markWord,targetWire,Function.comp_apply]

theorem toggle_prefix (u : ℕ) (x : Frame u → Bool) (i : Fin (width u)) :
    toggle u x (embedPrefix u i) = x (embedPrefix u i) := by
  by_cases live : embedPrefix u i ∈ Set.range (ports u)
  · obtain ⟨⟨j,k|v⟩,eq⟩ := live
    · change probeWire u j k = embedPrefix u i at eq
      rw [← eq,toggle_probe]
    · cases v
      change ((finSumFinEquiv : Fin (width u) ⊕ Tests u ≃ Frame u) (.inr j)) = finSumFinEquiv (.inl i) at eq
      have impossible := (finSumFinEquiv : Fin (width u) ⊕ Tests u ≃ Frame u).injective eq
      cases impossible
  · exact toggle_idle u x _ live

def probeAmplitude {u : ℕ} (x : Frame u → Bool) (j : Tests u) : ℂ :=
  block j.val (data x) (x ∘ probeWire u j) (fun k => x ∘ digitWire u j k)

/-- All nonzero probe amplitudes encode the same weight predicate. -/
def Supported {u : ℕ} (ψ : Ket (Frame u)) : Prop :=
  ∀ x, ψ x ≠ 0 → ∀ j : Tests u,
    (∀ k, x (probeWire u j k) = false) ↔ weight (data x) = j.val

theorem supported_product (u : ℕ) (f : Ket (Frame u)) :
    Supported (fun x => f x * ∏ j : Tests u, probeAmplitude x j) := by
  intro x h j
  have nz : probeAmplitude x j ≠ 0 := by
    intro hz
    apply h
    change f x * (∏ j : Tests u, probeAmplitude x j) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,mul_zero]
  exact block_decides (Nat.le_of_lt_succ j.isLt) (data x) (x ∘ probeWire u j)
    (fun k => x ∘ digitWire u j k) nz

private theorem moves_eq {u : ℕ} (x : Frame u → Bool)
    (s : ∀ j : Tests u, (∀ k, x (probeWire u j k) = false) ↔ weight (data x) = j.val) :
    toggle u x = markWord x := by
  funext i
  obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin (width u) ⊕ Tests u ≃ Frame u).surjective i
  cases a with
  | inl a => exact (toggle_prefix u x a).trans (markWord_prefix u x a).symm
  | inr j =>
    change toggle u x (targetWire u j) = markWord x (targetWire u j)
    rw [toggle_target,markWord_target]
    exact congrArg (xor (x (targetWire u j))) (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using s j))

/-- The placed native zero tests act as weight equality XORs on the
physical probe-output sector, even with arbitrary target amplitudes. -/
theorem toggle_on_support {u : ℕ} (ψ : Ket (Frame u)) (h : Supported ψ) :
    ψ ∘ toggle u = ψ ∘ markWord := by
  funext x
  have fromMove (f : Frame u → Bool) (same : ∀ i, f (embedPrefix u i) = x (embedPrefix u i))
      (nz : ψ f ≠ 0) : toggle u x = markWord x := by
    apply moves_eq
    intro j
    have d : data f = data x := funext (fun i => same _)
    have p : ∀ k, f (probeWire u j k) = x (probeWire u j k) := fun k => same _
    simpa only [d,p] using h f nz j
  change ψ (toggle u x) = ψ (markWord x)
  by_cases nonzero : ψ (toggle u x) = 0
  · rw [nonzero]
    apply Eq.symm
    by_contra absent
    have e := fromMove (markWord x) (markWord_prefix u x) absent
    rw [← e] at absent
    exact absent nonzero
  · rw [fromMove (toggle u x) (toggle_prefix u x) nonzero]

theorem program_marks_weight {u : ℕ} (a : Paper.Composition.Register)
    (p : Program (Readout u ⊕ a.Wire)) (z : ℂ)
    (localExact : ∀ ψ, run p (cleanInput ψ) = z • cleanInput (Exact.SmallArithmetic.zeroTest ψ))
    (ψ : Ket (Frame u)) (h : Supported ψ) :
    run (program a p) (cleanInput ψ) =
      ((List.finRange (u+1)).map (fun _ => z)).prod • cleanInput (ψ ∘ markWord) := by
  rw [program_action a p z localExact ψ,toggle_on_support ψ h]

end

end DepthReduction.Uniform.ShorManySumRadixFlagSupport
