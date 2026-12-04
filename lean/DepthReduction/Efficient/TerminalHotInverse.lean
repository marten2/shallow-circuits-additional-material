module

public import DepthReduction.Efficient.ConjugateFactoryPlaced
public import DepthReduction.Efficient.TerminalHotFactory

/-! # Same-depth inverse for the unreflected terminal catalyst

Seven copies of each phase row prepare the conjugate catalyst from the
code-only Hadamard seed. Transposing that preparation uses native gates
and schedules the Clifford exterior first.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.Terminal

open Circuit NativeBank CodeSeed Catalyst SignResource Encoding
open Pairing.PreparationUndo
open TerminalBellBank (HotWires hotState)
open WithPhases (FactoryWorkFor RegisterFor WorkFor negativePhases negative_height)

noncomputable section

local instance inverseSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance inverseSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

private theorem zero_tensor {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  rw [← tensor_basis]
  congr 1
  funext j
  cases j <;> rfl

private theorem reindex_zero {A B : Type} (e : A ≃ B) :
    relabel e (basis (fun _ : A => false)) = basis (fun _ : B => false) := by
  classical
  funext y
  have hy : y ∘ e = (fun _ => false) ↔ y = fun _ => false := by
    constructor
    · intro h
      funext j
      simpa [Function.comp_apply] using congrFun h (e.symm j)
    · rintro rfl
      rfl
  simp only [relabel, basis, hy]

def prefixWith (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  WithPhases.placeRows k ps (SeedClock.leadingWith (seedLayer k) ps (codedWrites k))

def prepareWith (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  WithPhases.placeRows k ps (SeedClock.leadingWith (seedLayer k) ps (codedWrites k) ++
    finish ps (codedWrites k)) ++ (WithPhases.correct k ps ++ WithPhases.erase k ps)

private theorem place_append (k : ℕ) (ps : Polys (Seed k)) (p q : Program (Seed k ⊕ FactoryWorkFor k ps)) :
    WithPhases.placeRows k ps (p ++ q) = WithPhases.placeRows k ps p ++ WithPhases.placeRows k ps q := by
  have h (u : Program (Seed k ⊕ FactoryWorkFor k ps)) :
      parallel u ([] : Program (DecoderWork k)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [WithPhases.placeRows, h, List.map_append]

theorem prepare_with_split (k : ℕ) (ps : Polys (Seed k)) :
    prepareWith k ps = prefixWith k ps ++ WithPhases.exterior k ps := by
  simp only [prepareWith, prefixWith, WithPhases.exterior, place_append, List.append_assoc]

theorem prepare_with_positive (k : ℕ) : prepareWith k (codedPhases k) = prepare k := rfl

private theorem seed_exact (k : ℕ) (ps : Polys (Seed k)) :
    run (parallel [seedLayer k] ([] : Program (FactoryWorkFor k ps)))
      (basis (fun _ : Seed k ⊕ FactoryWorkFor k ps => false)) = cleanInput (seedState k) := by
  rw [← zero_tensor, parallel_run, run_nil, ← clean_tensor]
  apply congrArg cleanInput
  rw [← zero_tensor (A := Fin k) (B := CodeWire k)]
  change run (parallel ([] : Program (Fin k)) [SignedCube.uniformLayer])
    (tensor (basis fun _ : Fin k => false) (basis fun _ : CodeWire k => false)) = _
  rw [parallel_run, run_nil]
  simp only [seedState]
  congr 1
  funext x
  exact SignedCube.uniform_action x

private theorem prepare_sum (k : ℕ) (ps : Polys (Seed k)) :
    run (prepareWith k ps) (basis fun _ => false) =
      ∑ x : Seed k → Bool, (seedState k x * eighthRoot ^ power x ps) •
        tensor (basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
          (basis (fun _ : WorkFor k ps => false)) := by
  have init : relabel (WithPhases.rowLayout k ps)
      (tensor (basis (fun _ : Seed k ⊕ FactoryWorkFor k ps => false))
        (basis (fun _ : DecoderWork k => false))) = basis (fun _ => false) := by
    rw [zero_tensor, reindex_zero]
  have row : run (SeedClock.leadingWith (seedLayer k) ps (codedWrites k) ++
      finish ps (codedWrites k)) (basis (fun _ => false)) =
        ∑ x : Seed k → Bool, (seedState k x * eighthRoot ^ power x ps) •
          basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x ps (codedWrites k)))) := by
    rw [run_append, SeedClock.leading_with_run, seed_exact, finish_exact]
  rw [← init, prepareWith, run_append, WithPhases.place_exact, row]
  have port_sum (f : (Seed k → Bool) → Ket (Seed k ⊕ FactoryWorkFor k ps)) :
      relabel (WithPhases.rowLayout k ps) (tensor (∑ x, f x) (basis (fun _ : DecoderWork k => false))) =
        ∑ x, relabel (WithPhases.rowLayout k ps) (tensor (f x) (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp only [relabel, tensor, Finset.sum_apply, Finset.sum_mul]
  rw [port_sum, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  have scalar (c : ℂ) (φ : Ket (Seed k ⊕ FactoryWorkFor k ps)) :
      relabel (WithPhases.rowLayout k ps) (tensor (c • φ) (basis (fun _ : DecoderWork k => false))) =
        c • relabel (WithPhases.rowLayout k ps) (tensor φ (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp only [relabel, tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [scalar, map_smul, linearRun_apply, WithPhases.word_placed, run_append,
    WithPhases.correct_basis, WithPhases.erase_basis]

def logicalWith (k : ℕ) (ps : Polys (Seed k)) : Ket (Logical k) :=
  ∑ x : Seed k → Bool, (seedState k x * eighthRoot ^ power x ps) •
    basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x))

theorem prepare_logical (k : ℕ) (ps : Polys (Seed k)) :
    run (prepareWith k ps) (basis fun _ => false) =
      tensor (logicalWith k ps) (basis (fun _ : WorkFor k ps => false)) := by
  rw [prepare_sum]
  funext w
  simp only [logicalWith, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem positive_logical (k : ℕ) (lo : 3 ≤ k+1) :
    logicalWith (k+1) (codedPhases (k+1)) =
      tensor (basis (fun _ : Seed (k+1) => false))
        (tensor (basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false))
          (hotState k (codedAmplitude k (Encoded.normalization k)))) := by
  have h : run (prepareWith (k+1) (codedPhases (k+1))) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k+1) => false))
        (tensor (basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false))
          (hotState k (codedAmplitude k (Encoded.normalization k)))))
        (basis (fun _ : WorkFor (k+1) (codedPhases (k+1)) => false)) :=
    prepare_exact k lo
  rw [prepare_logical] at h
  funext y
  let z := fun _ : WorkFor (k+1) (codedPhases (k+1)) => false
  have q := congrFun h (Sum.elim y z)
  change logicalWith (k+1) (codedPhases (k+1)) y * basis z z =
    tensor (basis (fun _ : Seed (k+1) => false))
      (tensor (basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false))
        (hotState k (codedAmplitude k (Encoded.normalization k)))) y * basis z z at q
  have bz : basis z z = 1 := by classical simp [basis]
  simpa only [bz, mul_one] using q

private theorem root_star : star eighthRoot = eighthRoot ^ 7 := by
  have e := congrArg Complex.normSq root_sq
  simp only [map_pow, Complex.normSq_I] at e
  have h : Complex.normSq eighthRoot = 1 := by
    nlinarith [Complex.normSq_nonneg eighthRoot]
  have unit : eighthRoot * star eighthRoot = 1 := by simpa [h] using Complex.mul_conj eighthRoot
  have ne : eighthRoot ≠ 0 := by intro he; simp [he] at unit
  apply mul_left_cancel₀ ne
  rw [unit, ← pow_succ']
  exact root_eight.symm

private theorem conj_seed (k : ℕ) (x : Seed k → Bool) : star (seedState k x) = seedState k x := by
  have s : star Slots.scale = Slots.scale := by simp [Slots.scale]
  change conjKet (seedState k) x = _
  rw [seedState, conjKet_tensor, conjKet_basis]
  simp only [tensor, conjKet, star_pow, s]

theorem logical_negative (k : ℕ) :
    logicalWith k (negativePhases k) = conjKet (logicalWith k (codedPhases k)) := by
  rw [logicalWith, logicalWith, conjKet_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [conjKet_smul, conjKet_basis, star_mul, conj_seed, star_pow, root_star, ← pow_mul,
    negativePhases, WithPhases.replicate_rows_power, mul_comm (seedState k x)]

abbrev NegativeHotScratch (k : ℕ) :=
  Seed (k+1) ⊕ ((Fin (k+1) ⊕ Fin (k+1)) ⊕ WithPhases.NegativeWork (k+1))

instance negativeHotScratchEq (k : ℕ) : DecidableEq (NegativeHotScratch k) := by
  unfold NegativeHotScratch
  infer_instance

/-- Distinguish the supplied hot wires from the conjugate factory's work. -/
def negativeHotLayout (k : ℕ) :
    WithPhases.NegativeRegister (k+1) ≃ HotWires k ⊕ NegativeHotScratch k where
  toFun
    | .inl (.inl s) => .inr (.inl s)
    | .inl (.inr (.inl b)) => .inr (.inr (.inl b))
    | .inl (.inr (.inr q)) => .inl q
    | .inr w => .inr (.inr (.inr w))
  invFun
    | .inl q => .inl (.inr (.inr q))
    | .inr (.inl s) => .inl (.inl s)
    | .inr (.inr (.inl b)) => .inl (.inr (.inl b))
    | .inr (.inr (.inr w)) => .inr w
  left_inv := by rintro ((s|(b|q))|w) <;> rfl
  right_inv := by rintro (q|(s|(b|w))) <;> rfl

def negativeHotPrefix (k : ℕ) : Program (HotWires k ⊕ NegativeHotScratch k) :=
  (prefixWith (k+1) (negativePhases (k+1))).map (Layer.rename (negativeHotLayout k).toEmbedding)

def negativeHotTail (k : ℕ) : Program (HotWires k ⊕ NegativeHotScratch k) :=
  (WithPhases.exterior (k+1) (negativePhases (k+1))).map (Layer.rename (negativeHotLayout k).toEmbedding)

theorem negative_hot_prefix_depth (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) :
    depth (negativeHotPrefix k) ≤ 36 := by
  simp only [negativeHotPrefix, prefixWith, depth, List.length_map]
  change depth (WithPhases.placeRows _ _ _) ≤ 36
  rw [WithPhases.place_depth]
  exact SeedClock.leading_with_depth _ _ _ (negative_height (k+1) lo hi)

theorem negative_hot_tail_depth (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) :
    depth (negativeHotTail k) ≤ 15 := by
  simpa only [negativeHotTail, depth, List.length_map] using WithPhases.negative_exterior_depth (k+1) lo hi

theorem negative_hot_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (negativeHotPrefix k ++ negativeHotTail k) (basis fun _ => false) =
      conjKet (cleanInput (hotState k (codedAmplitude k (Encoded.normalization k)))) := by
  rw [negativeHotPrefix, negativeHotTail, ← List.map_append, ← prepare_with_split,
    ← reindex_zero (negativeHotLayout k), rename_run, prepare_logical, logical_negative,
    positive_logical k lo, conjKet_tensor, conjKet_tensor, conjKet_basis, conjKet_basis,
    clean_tensor, conjKet_tensor, conjKet_basis]
  have zeros : tensor (basis (fun _ : Seed (k+1) => false))
      (tensor (basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false))
        (basis (fun _ : WithPhases.NegativeWork (k+1) => false))) =
        basis (fun _ : NegativeHotScratch k => false) := by
    rw [zero_tensor, zero_tensor]
  rw [← zeros]
  funext z
  let seed := basis (fun _ : Seed (k+1) => false) (fun s => z (.inr (.inl s)))
  let bells := basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false) (fun b => z (.inr (.inr (.inl b))))
  let hot := conjKet (hotState k (codedAmplitude k (Encoded.normalization k))) (z ∘ Sum.inl)
  let work := basis (fun _ : WithPhases.NegativeWork (k+1) => false) (fun w => z (.inr (.inr (.inr w))))
  change (seed * (bells * hot)) * work = hot * (seed * (bells * work))
  ring

/-- Clifford restoration of the conjugate preparation's seed and copied labels. -/
def reverseHotExterior (k : ℕ) : Program (HotWires k ⊕ NegativeHotScratch k) :=
  reverse (negativeHotTail k)

/-- All non-Clifford clocks of the transpose appear in the final block. -/
def reverseHotSuffix (k : ℕ) : Program (HotWires k ⊕ NegativeHotScratch k) :=
  reverse (negativeHotPrefix k)

theorem reverse_hot_exterior_depth (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) :
    depth (reverseHotExterior k) ≤ 15 := by
  rw [reverseHotExterior, reverse_depth]
  exact negative_hot_tail_depth k lo hi

theorem reverse_hot_suffix_depth (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) :
    depth (reverseHotSuffix k) ≤ 36 := by
  rw [reverseHotSuffix, reverse_depth]
  exact negative_hot_prefix_depth k lo hi

theorem reverse_hot_exterior_clifford (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) :
    GeneralClifford.IsClifford (reverseHotExterior k) := by
  have hc : GeneralClifford.IsClifford (negativeHotTail k) :=
    CubicStage.map_clifford _
      (WithPhases.exterior_clifford (k+1) _ (negative_height (k+1) lo hi))
  intro l hl g hg i
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  exact hc r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

theorem clear_hot_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (reverseHotExterior k ++ reverseHotSuffix k)
      (cleanInput (hotState k (codedAmplitude k (Encoded.normalization k)))) =
        basis (fun _ => false) := by
  have undo := reverse_of_conj _ _ _ (negative_hot_exact k lo)
  simpa only [reverseHotExterior, reverseHotSuffix, reverse, List.reverse_append,
    List.map_append, conjKet_basis] using undo

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.Terminal
