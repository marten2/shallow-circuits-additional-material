module

public import DepthReduction.Exact.WeightProbe

/-! # Native Hadamard boundaries for the supplied-coset probe bank -/

@[expose] public section

namespace DepthReduction.Exact.WeightProbe

open Circuit BigOperators

noncomputable section

def probeWire {u : ℕ} (k : Probes u) : Wires u := .inl (.inl k)

private theorem probeWire_injective {u : ℕ} : Function.Injective (probeWire (u := u)) :=
  fun _ _ h => Sum.inl.inj (Sum.inl.inj h)

/-- All probe Hadamards act in one disjoint layer. -/
def hadamards (u : ℕ) : Layer (Wires u) :=
  ⟨(Finset.univ.toList : List (Probes u)).map (fun k => .H (probeWire k)), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList Finset.univ)
    intro i j ne
    simpa [Gate.support] using probeWire_injective.ne ne⟩

abbrev Factors (u : ℕ) := (Fin u → Bool) → (k : Probes u) → (Coset u k.val → Bool) → Bool → ℂ

def factorKet {u : ℕ} (ψ : Ket (Data u)) (f : Factors u) : Ket (Wires u) := fun x =>
  ψ (Sum.elim (dataBits x) (fun _ => targetBit x)) *
    ∏ k : Probes u, f (dataBits x) k (resourceBits x k) (probeBits x k)

def partlyHad {u : ℕ} (hs : List (Probes u)) (f : Factors u) : Factors u :=
  fun d k v => if k ∈ hs then Slots.H (f d k v) else f d k v

theorem probeHad {u : ℕ} (k : Probes u) (ψ : Ket (Data u)) (f : Factors u) :
    (Gate.H (probeWire k)).act (factorKet ψ f) = factorKet ψ (partlyHad [k] f) := by
  funext x
  let changed := fun b => Function.update x (probeWire k) b
  have d (b : Bool) : dataBits (changed b) = dataBits x := by
    funext i
    simp [changed, probeWire, dataBits]
  have t (b : Bool) : targetBit (changed b) = targetBit x := by
    simp [changed, probeWire, targetBit]
  have r (b : Bool) (j : Probes u) : resourceBits (changed b) j = resourceBits x j := by
    funext i
    simp [changed, probeWire, resourceBits]
  have other (b : Bool) (j : Probes u) (ne : j ≠ k) :
      probeBits (changed b) j = probeBits x j := by
    simp [changed, probeWire, probeBits, ne]
  have same (b : Bool) : probeBits (changed b) k = b := by
    simp [changed, probeWire, probeBits]
  let old := fun j : Probes u => f (dataBits x) j (resourceBits x j) (probeBits x j)
  let rest := ∏ j ∈ (Finset.univ.erase k), old j
  have changeVal (b : Bool) :
      factorKet ψ f (changed b) =
        ψ (Sum.elim (dataBits x) (fun _ => targetBit x)) * rest *
          f (dataBits x) k (resourceBits x k) b := by
    unfold factorKet
    rw [d, t]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    have prodEq : ∏ j ∈ Finset.univ.erase k, f (dataBits x) j (resourceBits (changed b) j)
        (probeBits (changed b) j) = rest := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [r, other _ _ (Finset.mem_erase.mp hj).1]
    rw [prodEq, r, same, mul_assoc]
  have newVal : factorKet ψ (partlyHad [k] f) x =
      ψ (Sum.elim (dataBits x) (fun _ => targetBit x)) * rest *
        Slots.H (f (dataBits x) k (resourceBits x k)) (probeBits x k) := by
    unfold factorKet
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    have prodEq : (∏ j ∈ Finset.univ.erase k, partlyHad [k] f (dataBits x) j
        (resourceBits x j) (probeBits x j)) = rest := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [partlyHad, (Finset.mem_erase.mp hj).1, old]
    rw [prodEq]
    simp [partlyHad, mul_assoc]
  rw [newVal]
  change Slots.H (fun b => factorKet ψ f (changed b)) (probeBits x k) = _
  simp only [Slots.H, changeVal]
  ring

private theorem sweep_hadamards {u : ℕ} (hs : List (Probes u)) (nd : hs.Nodup)
    (ψ : Ket (Data u)) (f : Factors u) :
    sweep (hs.map (fun k => .H (probeWire k))) (factorKet ψ f) =
      factorKet ψ (partlyHad hs f) := by
  induction hs generalizing f with
  | nil =>
    change factorKet ψ f = factorKet ψ (partlyHad [] f)
    apply congrArg (factorKet ψ)
    funext d k v
    simp [partlyHad]
  | cons k hs ih =>
    have h := List.nodup_cons.mp nd
    simp only [List.map_cons, sweep_cons, probeHad, ih h.2]
    congr 1
    funext d j v
    by_cases e : j = k
    · subst j
      simp [partlyHad, h.1]
    · simp [partlyHad, e]

theorem hadamards_exact {u : ℕ} (ψ : Ket (Data u)) (f : Factors u) :
    run [hadamards u] (factorKet ψ f) = factorKet ψ (fun x k v => Slots.H (f x k v)) := by
  rw [run_singleton]
  change sweep ((Finset.univ.toList : List (Probes u)).map (fun k => .H (probeWire k))) _ = _
  rw [sweep_hadamards _ (Finset.nodup_toList _)]
  apply congrArg (factorKet ψ)
  funext d k v
  simp [partlyHad]

private def initialFactors (u : ℕ) : Factors u :=
  fun _ k v b => if b then 0 else SumCoset.signed (u + 1) k.val v

private theorem input_factors {u : ℕ} (ψ : Ket (Data u)) :
    input ψ = factorKet ψ (initialFactors u) := by
  funext x
  by_cases clear : ∀ k, probeBits x k = false
  · simp [input, factorKet, initialFactors, clear]
  · push Not at clear
    obtain ⟨k, hk⟩ := clear
    have zero : (∏ j : Probes u, initialFactors u (dataBits x) j (resourceBits x j) (probeBits x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [initialFactors, hk])
    have notClear : ¬ ∀ j, probeBits x j = false := fun h => hk (h k)
    simp [input, factorKet, notClear, zero]

/-- The inverse-coordinate form of the controlled translations. Each row
is shifted by its input bit or by the fixed offset, conditional on its
own probe wire. Nonresource coordinates are preserved. -/
def translateBack {u : ℕ} (j : ℕ) (x : Wires u → Bool) : Wires u → Bool
  | .inr (.inr ⟨k, i⟩) =>
    if probeBits x k then ((SumCoset.shift (shifts k.val j (dataBits x))).symm (resourceBits x k)) i
    else resourceBits x k i
  | w => x w

private theorem factor_translate {u : ℕ} (j : ℕ) (ψ : Ket (Data u)) :
    (factorKet ψ (fun _ k v _ => Slots.scale * SumCoset.signed (u + 1) k.val v)) ∘ translateBack j =
      factorKet ψ (fun d k v b => Slots.scale *
        SumCoset.signed (u + 1) k.val
          (if b then (SumCoset.shift (shifts k.val j d)).symm v else v)) := by
  funext x
  unfold factorKet
  have data : dataBits (translateBack j x) = dataBits x := rfl
  have target : targetBit (translateBack j x) = targetBit x := rfl
  have resource (k : Probes u) : resourceBits (translateBack j x) k =
      (if probeBits x k then (SumCoset.shift (shifts k.val j (dataBits x))).symm (resourceBits x k)
       else resourceBits x k) := by
    funext i
    cases h : probeBits x k <;> simp [resourceBits, translateBack, h]
  simp only [Function.comp_apply, data, target, resource]

/-- Build the physical Hadamard-test boundaries around a clean native
implementation of the controlled translations. -/
theorem compute_from_translation_scaled {u j : ℕ} (a : Paper.Composition.Register)
    (p : Program (Wires u ⊕ a.Wire)) (z : ℂ)
    (shiftExact : ∀ ψ, run p (cleanInput ψ) = z • cleanInput (ψ ∘ translateBack j)) :
    ∃ q : Program (Wires u ⊕ a.Wire), depth q = depth p + 2 ∧
      ∀ ψ : Ket (Data u), run q (cleanInput (input ψ)) = cleanInput (computed j (z • ψ)) := by
  let h := parallel [hadamards u] ([] : Program a.Wire)
  refine ⟨h ++ p ++ h, ?_, fun ψ => ?_⟩
  · have dh : depth h = 1 := rfl
    simp only [depth, List.length_append] at dh ⊢
    omega
  · simp only [run_append, h, logical_action, input_factors, hadamards_exact]
    have first : (fun d k v => Slots.H (initialFactors u d k v)) =
        (fun _ k v _ => Slots.scale * SumCoset.signed (u + 1) k.val v : Factors u) := by
      funext d k v b
      cases b <;> simp [initialFactors, Slots.H]
    rw [first, shiftExact, factor_translate, ← clean_scale]
    have sf (f : Factors u) : z • factorKet ψ f = factorKet (z • ψ) f := by
      funext x
      simp only [factorKet, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [sf, logical_action, hadamards_exact]
    rfl

/-- Build the physical Hadamard-test boundaries around a clean native
implementation of the controlled translations. -/
theorem compute_from_translation {u j : ℕ} (a : Paper.Composition.Register)
    (p : Program (Wires u ⊕ a.Wire))
    (shiftExact : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ translateBack j)) :
    ∃ q : Program (Wires u ⊕ a.Wire), depth q = depth p + 2 ∧
      ∀ ψ : Ket (Data u), run q (cleanInput (input ψ)) = cleanInput (computed j ψ) := by
  obtain ⟨q, h, eq⟩ := compute_from_translation_scaled a p 1
    (fun ψ => by simpa only [one_smul] using shiftExact ψ)
  exact ⟨q, h, fun ψ => by simpa only [one_smul] using eq ψ⟩

/-- The full online test given the clean controlled-translation program. -/
theorem test_from_translation {u j : ℕ} (hj : j ≤ u) (a : Paper.Composition.Register)
    (p : Program (Wires u ⊕ a.Wire))
    (shiftExact : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ translateBack j)) :
    ∃ (b : Paper.Composition.Register) (q : Program (Wires u ⊕ (a.Wire ⊕ b.Wire))),
      depth q ≤ 5 * (depth p + 2) + SmallArithmetic.depthBudget (Nat.clog 2 (u + 1)) ∧
      ∀ ψ : Ket (Data u), run q (cleanInput (input ψ)) =
        cleanInput (input (weightXor j ψ)) := by
  obtain ⟨c, hc, ec⟩ := compute_from_translation a p shiftExact
  obtain ⟨b, q, dq, eq⟩ := finish hj a c ec
  exact ⟨b, q, by simpa only [hc] using dq, eq⟩

end

end DepthReduction.Exact.WeightProbe
