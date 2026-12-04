module

public import DepthReduction.Exact.WeightProbePolynomial
public import DepthReduction.Exact.ParallelKetFamilies
public import DepthReduction.Exact.WeightFlagDecoder

/-! # A parallel bank of supplied-coset weight equality tests -/

@[expose] public section

namespace DepthReduction.Exact.WeightFlagBank

open Circuit NativeBank BigOperators WeightProbe

noncomputable section

set_option synthInstance.maxSize 512

abbrev Tests (u : ℕ) := Fin (u + 1)
abbrev Work (u : ℕ) := Tests u → Paper.Composition.Register
abbrev Member {u : ℕ} (w : Work u) (j : Tests u) := Wires u ⊕ (w j).Wire
abbrev Bank {u : ℕ} (w : Work u) := Σ j, Member w j
abbrev Physical {u : ℕ} (w : Work u) := Fin u ⊕ Bank w

instance bankEq {u : ℕ} (w : Work u) : DecidableEq (Bank w) := Classical.decEq _
instance bankFin {u : ℕ} (w : Work u) : Fintype (Bank w) := inferInstanceAs
  (Fintype (Sigma (Member w)))

abbrev FlagState (u : ℕ) := (Fin u → Bool) → Tests u → Bool

def allClear {u : ℕ} : FlagState u := fun _ _ => false

def flags {u : ℕ} : FlagState u := fun x j => decide (weight x = j.val)

def memberKet {u : ℕ} (w : Work u) (j : Tests u) (x : Fin u → Bool) (b : Bool) : Ket (Member w j) :=
  cleanInput (input (basis (Sum.elim x (fun _ => b))))

/-- The untouched data is correlated with the supplied-coset member
states. Copies of the data can be present or cleared. -/
def packed {u : ℕ} (w : Work u) (copied : Bool) (mark : FlagState u) (ψ : Ket (Fin u)) :
    Ket (Physical w) := fun v =>
  let x := v ∘ Sum.inl
  ψ x * ParallelKetFamilies.productKet
    (fun j => memberKet w j (if copied then x else fun _ => false) (mark x j)) (v ∘ Sum.inr)

private def copySrc {u : ℕ} {w : Work u} : Bank w → Option (Fin u)
  | ⟨_, .inl (.inr (.inl i))⟩ => some i
  | _ => none

private def copyLayer {u : ℕ} (w : Work u) : Layer (Physical w) :=
  Scatter.layer copySrc

theorem memberKet_coord {u : ℕ} (w : Work u) (j : Tests u)
    (x : Fin u → Bool) (b : Bool) (v : Member w j → Bool) :
    memberKet w j x b v =
      if (∀ a : (w j).Wire, v (.inr a) = false) ∧
          (∀ k, probeBits (v ∘ Sum.inl) k = false) ∧
          dataBits (v ∘ Sum.inl) = x ∧ targetBit (v ∘ Sum.inl) = b then
        ∏ k : Probes u, SumCoset.signed (u + 1) k.val (resourceBits (v ∘ Sum.inl) k)
      else 0 := by
  have bits : Sum.elim (dataBits (v ∘ Sum.inl)) (fun _ : Unit => targetBit (v ∘ Sum.inl)) =
      Sum.elim x (fun _ : Unit => b) ↔ dataBits (v ∘ Sum.inl) = x ∧ targetBit (v ∘ Sum.inl) = b := by
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i), congrFun h (.inr ())⟩
    · rintro ⟨h, ht⟩
      rw [h, ht]
  simp only [memberKet, cleanInput, input, basis, bits]
  by_cases a : ∀ j' : (w j).Wire, v (.inr j') = false <;>
    by_cases p : ∀ k, probeBits (v ∘ Sum.inl) k = false <;>
    by_cases q : dataBits (v ∘ Sum.inl) = x <;>
    by_cases t : targetBit (v ∘ Sum.inl) = b <;>
      simp [a, p, q, t]

private theorem copy_loaded {u : ℕ} (w : Work u) (mark : FlagState u) (ψ : Ket (Fin u)) :
    run [copyLayer w] (packed w false mark ψ) = packed w true mark ψ := by
  funext v
  rw [run_singleton, copyLayer, Scatter.layer_act]
  let x := v ∘ Sum.inl
  let changed := Scatter.copyWord (copySrc (w := w)) v
  simp only [packed, Bool.false_eq_true, ite_false, ite_true]
  apply congrArg (ψ x * ·)
  unfold ParallelKetFamilies.productKet
  apply Finset.prod_congr rfl
  intro j _
  let old := fun k : Member w j => v (.inr ⟨j, k⟩)
  let new := fun k : Member w j => changed (.inr ⟨j, k⟩)
  change memberKet w j (fun _ => false) (mark x j) new = memberKet w j x (mark x j) old
  rw [memberKet_coord, memberKet_coord]
  have aux (a : (w j).Wire) : new (.inr a) = old (.inr a) := by
    simp [new, old, changed, Scatter.copyWord, copySrc]
  have probe (k : Probes u) : probeBits (new ∘ Sum.inl) k = probeBits (old ∘ Sum.inl) k := by
    simp [probeBits, new, old, changed, Scatter.copyWord, copySrc]
  have target : targetBit (new ∘ Sum.inl) = targetBit (old ∘ Sum.inl) := by
    simp [targetBit, new, old, changed, Scatter.copyWord, copySrc]
  have res (k : Probes u) : resourceBits (new ∘ Sum.inl) k = resourceBits (old ∘ Sum.inl) k := by
    funext i
    simp [resourceBits, new, old, changed, Scatter.copyWord, copySrc]
  have copied : dataBits (new ∘ Sum.inl) = (fun _ => false) ↔ dataBits (old ∘ Sum.inl) = x := by
    simp only [funext_iff]
    apply forall_congr'
    intro i
    change xor (dataBits (old ∘ Sum.inl) i) (x i) = false ↔ _
    cases dataBits (old ∘ Sum.inl) i <;> cases x i <;> decide
  simp only [aux, probe, target, res]
  simp [copied]

private theorem copy_unloaded {u : ℕ} (w : Work u) (mark : FlagState u) (ψ : Ket (Fin u)) :
    run [copyLayer w] (packed w true mark ψ) = packed w false mark ψ := by
  rw [← copy_loaded]
  funext v
  simp only [run_singleton, copyLayer, Scatter.layer_act, Scatter.copy_twice]

private theorem set_flag_basis {u : ℕ} (j : Tests u) (x : Fin u → Bool) :
    weightXor j.val (basis (Sum.elim x (fun _ : Unit => false))) =
      basis (Sum.elim x (fun _ : Unit => flags x j)) := by
  classical
  funext v
  have bits (a : Fin u → Bool) (t : Bool) :
      Sum.elim a (fun _ : Unit => t) = Sum.elim x (fun _ : Unit => false) ↔
        a = x ∧ t = false := by
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i), congrFun h (.inr ())⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  have rhs : v = Sum.elim x (fun _ : Unit => flags x j) ↔
      v ∘ Sum.inl = x ∧ v (.inr ()) = flags x j := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨a, b⟩
      funext i
      rcases i with i | ⟨⟩
      · exact congrFun a i
      · exact b
  simp only [weightXor, basis, bits, rhs]
  by_cases h : v ∘ Sum.inl = x
  · simp [h, flags]
  · simp [h]

/-- Compute every weight-equality flag in parallel with two copy layers.
Each supplied signed coset is restored, and the copied inputs are erased. -/
theorem parallel_flags (u : ℕ) :
    ∃ (w : Work u) (p : Program (Physical w)) (z : ℂ),
      ‖z‖ = 1 ∧ depth p ≤ 6 * Manuscript.depthBound + 22 ∧
      Fintype.card (Physical w) ≤ u + (u + 1) *
        (familyWidth u (compiledRowWidth (Nat.clog 2 (u + 1))) + compiledReadoutWidth (Nat.clog 2 (u + 1))) ∧
      ∀ ψ : Ket (Fin u), run p (packed w false allClear ψ) = z • packed w false flags ψ := by
  have localTest (j : Tests u) := online_weight_test_constant_depth (Nat.lt_succ_iff.mp j.isLt)
  choose w q phase hphase using localTest
  let tests := parallel ([] : Program (Fin u)) (ParallelKetFamilies.family q)
  let p := [copyLayer w] ++ tests ++ [copyLayer w]
  let z := ∏ j, phase j
  have hz : ‖z‖ = 1 := by
    simp [z, norm_prod, fun j => (hphase j).1]
  refine ⟨w, p, z, hz, ?_, ?_, fun ψ => ?_⟩
  · have d : depth (ParallelKetFamilies.family q) ≤ 6 * Manuscript.depthBound + 20 :=
      ParallelKetFamilies.depth_family q _ (fun j => (hphase j).2.1)
    have t : depth tests = depth (ParallelKetFamilies.family q) :=
      (parallel_depth ([] : Program (Fin u)) _).trans (zero_max _)
    simp only [p, depth, List.length_append, List.length_singleton] at t d ⊢
    omega
  · simp only [Physical, Fintype.card_sum, Fintype.card_fin]
    change u + Fintype.card (Sigma (Member w)) ≤ _
    rw [Fintype.card_sigma]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ : Tests u, (familyWidth u (compiledRowWidth (Nat.clog 2 (u + 1))) +
          compiledReadoutWidth (Nat.clog 2 (u + 1))) :=
        Finset.sum_le_sum (fun j _ => (hphase j).2.2.1)
      _ = _ := by simp [Tests]
  · have each (x : Fin u → Bool) (j : Tests u) :
        run (q j) (memberKet w j x false) = phase j • memberKet w j x (flags x j) := by
      rw [memberKet, (hphase j).2.2.2, set_flag_basis]
      rfl
    have compute : run tests (packed w true allClear ψ) = z • packed w true flags ψ := by
      change run (parallel ([] : Program (Fin u)) (ParallelKetFamilies.family q))
        (fun v => ψ (v ∘ Sum.inl) *
          ParallelKetFamilies.productKet (fun j => memberKet w j (v ∘ Sum.inl) false) (v ∘ Sum.inr)) = _
      rw [ParallelKetFamilies.dependent_exact q (fun x j => memberKet w j x false) ψ]
      funext v
      simp only [each, ParallelKetFamilies.productKet, Pi.smul_apply, smul_eq_mul,
        Finset.prod_mul_distrib, z, packed, ite_true]
      ring
    simp only [p, run_append]
    rw [copy_loaded, compute, ← linearRun_apply, map_smul, linearRun_apply, copy_unloaded]

end

end DepthReduction.Exact.WeightFlagBank
