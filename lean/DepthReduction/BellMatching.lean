module

public import DepthReduction.SubsetShifts
public import DepthReduction.Teleportation

/-! # Contraction of the first involution against physical Bell bras -/

@[expose] public section

namespace DepthReduction.BellMatching
open Slots Teleportation

variable {P R : Type*} [Fintype P]

/-- The endpoints of a matching, indexed by Bell pair and side. -/
abbrev Matching (P R : Type*) := (P × Bool) ≃ R

noncomputable def amplitude (π : Matching P R) (μ ν : P → Bool) (w : R → Bool) : ℂ :=
  ∏ p, bra (μ p) (ν p) (w (π (p,false))) (w (π (p,true)))

def eigenSign (μ ν : P → Bool) : ℂ := ∏ p, phase (μ p && ν p)

theorem swap_matching (π : Matching P R) (B : R → R)
    (pairs : ∀ p b, B (π (p,b)) = π (p,!b)) (μ ν : P → Bool) (w : R → Bool) :
    amplitude π μ ν (w ∘ B) = eigenSign μ ν * amplitude π μ ν w := by
  simp only [amplitude, eigenSign, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  simp [Function.comp_apply, pairs, swap_bra (μ p) (ν p) (w (π (p,false))) (w (π (p,true)))]

/-- In one-hot coordinates, moving the occupied wire by a matching has the
same eigenvalue as swapping all of its physical qubit pairs. -/
theorem one_hot_bra [DecidableEq R] (π : Matching P R) (B : R → R)
    (inv : Function.Involutive B) (pairs : ∀ p b, B (π (p,b)) = π (p,!b))
    (μ ν : P → Bool) (r : R) :
    amplitude π μ ν (fun j => decide (j = B r)) =
      eigenSign μ ν * amplitude π μ ν (fun j => decide (j = r)) := by
  rw [← swap_matching π B pairs]
  congr 1
  funext j
  change decide (j = B r) = decide (B j = r)
  apply decide_eq_decide.mpr
  exact ⟨fun h => by rw [h, inv], fun h => by rw [← h, inv]⟩

/-- A Pauli frame on the two endpoints shifts *both* Bell labels. The
record-only phase includes the Z frame at the odd endpoint. -/
theorem shifted_bra (μ ν x₀ x₁ z₀ z₁ i j : Bool) :
    let μ' := xor μ (xor x₀ x₁)
    let ν' := xor ν (xor z₀ z₁)
    phase (xor (z₀ && i) (z₁ && j)) * bra μ ν (xor i x₀) (xor j x₁) =
      phase (xor (ν && x₀) (z₁ && μ')) * bra μ' ν' i j := by
  have support : (xor (xor i x₀) (xor j x₁) = μ) ↔ (xor i j = xor μ (xor x₀ x₁)) := by
    decide +revert
  have signs : xor i j = xor μ (xor x₀ x₁) →
      xor (xor (z₀ && i) (z₁ && j)) (ν && xor i x₀) =
      xor (xor (ν && x₀) (z₁ && xor μ (xor x₀ x₁))) (xor ν (xor z₀ z₁) && i) := by
    decide +revert
  have pm (a b : Bool) : phase a * phase b = phase (xor a b) := by
    cases a <;> cases b <;> simp [phase]
  simp only [bra, support]
  split
  · rename_i h
    rw [mul_left_comm _ scale, mul_left_comm _ scale, pm, pm, signs h]
  · simp

/-- Compensating a physical incoming flip at the left site changes the
matching to ABA. The corrected bra, on the unflipped coordinates, reads B. -/
theorem conjugate_matching {X : Type*} (A B : X → X) (inv : Function.Involutive A)
    (bell : X → ℂ) (m : ℂ) (eigen : ∀ r, bell (A (B (A r))) = m * bell r) (r : X) :
    (bell ∘ A) (B r) = m * (bell ∘ A) r := by
  simpa only [Function.comp_apply, inv r] using eigen (A r)

/-- Fine-grained amplitude identity. T = BA is the translation of the cyclic
registers. Omitting B leaves its Bell sign. The overlap is independent of the
logical control bits once the matching and raw transcript are fixed. -/
theorem contract {X : Type*} [Fintype X] (T : X ≃ X) (A : X → X)
    (bell κ : X → ℂ) (g m : Bool)
    (shift : ∀ r, κ (T r) = phase g * κ r)
    (read : ∀ r, bell (T r) = phase m * bell (A r)) :
    ∑ r, bell (A r) * κ r = phase g * phase m * ∑ r, bell r * κ r := by
  have hs : ∀ b, phase b * phase b = 1 := by intro b; cases b <;> simp [phase]
  calc
    _ = ∑ r, (phase g * phase m) * (bell (T r) * κ (T r)) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [shift, read]
      calc
        _ = (phase g * phase g) * (phase m * phase m) * (bell (A r) * κ r) := by simp [hs]
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum, T.sum_comp (fun r => bell r * κ r)]

/-- The selected second matchings supply this product of singlet signs. -/
def readSign (xs : List Bool) (singlet : Catalyst.Mask xs → Bool) : ℂ :=
  ∏ m, if (Catalyst.controls xs false false m).2 then phase (singlet m) else 1

/-- Contract all first involutions on all subset registers at once. The only
condition on each physical readout is its SWAP eigenbit, supplied for tensor
Bell bras by `one_hot_bra`. Unsupported Bell records give zero on both sides. -/
theorem monomial_branch (x : Bool) (xs : List Bool)
    (bell : Catalyst.Mask (x :: xs) → ZMod (2 ^ (xs.length + 1)) → ℂ)
    (singlet : Catalyst.Mask (x :: xs) → Bool)
    (eigen : ∀ m j, bell m (Catalyst.B j) = phase (singlet m) * bell m j) :
    let bits := x :: xs
    let κ := fun (r : Catalyst.Mask bits → ZMod (2 ^ (xs.length + 1))) =>
      (Catalyst.amplitude (2 ^ xs.length) (∑ m, r m) : ℂ)
    let first := fun m j =>
      let (pos, fire) := Catalyst.controls bits false false m
      if fire then Catalyst.A pos j else j
    ∑ r, (∏ m, bell m (first m (r m))) * κ r =
      phase (bits.all id) * readSign bits singlet * ∑ r, (∏ m, bell m (r m)) * κ r := by
  classical
  intro bits κ first
  let shift := fun (r : Catalyst.Mask bits → ZMod (2 ^ (xs.length + 1))) m =>
    Catalyst.registerStep bits m (r m)
  have equiv : Function.Bijective shift := by
    let e := Equiv.addRight (fun m => (Catalyst.weight bits false m : ZMod (2 ^ (xs.length + 1))))
    convert e.bijective using 1
    funext r m
    exact Catalyst.registerStep_eq bits m (r m)
  have hκ (r) : κ (shift r) = phase (bits.all id) * κ r := by
    have h := Catalyst.subset_catalyst x xs r
    dsimp only at h
    unfold κ shift
    rw [h]
    cases bits.all id <;> simp [phase, bits] at *
  have hb (r) : (∏ m, bell m (shift r m)) =
      readSign bits singlet * ∏ m, bell m (first m (r m)) := by
    rw [readSign, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m _
    simp only [shift, first, Catalyst.registerStep]
    obtain ⟨pos, fire⟩ := Catalyst.controls bits false false m
    cases fire <;> simp [eigen]
  have hσ : readSign bits singlet * readSign bits singlet = 1 := by
    rw [readSign, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro m _
    cases (Catalyst.controls bits false false m).2 <;> cases singlet m <;> simp [phase]
  have hg : phase (bits.all id) * phase (bits.all id) = 1 := by cases bits.all id <;> simp [phase]
  let scalar := phase (bits.all id) * readSign bits singlet
  calc
    (∑ r, (∏ m, bell m (first m (r m))) * κ r) = ∑ r, scalar * ((∏ m, bell m (shift r m)) * κ (shift r)) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hb, hκ]
      calc
        _ = (phase (bits.all id) * phase (bits.all id)) *
            (readSign bits singlet * readSign bits singlet) * ((∏ m, bell m (first m (r m))) * κ r) := by
              rw [hg, hσ]; ring
        _ = _ := by dsimp [scalar]; ring
    _ = _ := by rw [← Finset.mul_sum, equiv.sum_comp (fun r => (∏ m, bell m (r m)) * κ r)]

end DepthReduction.BellMatching
