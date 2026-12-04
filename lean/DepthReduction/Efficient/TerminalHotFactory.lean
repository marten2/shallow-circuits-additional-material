module

public import DepthReduction.Efficient.FastRowFactorySplit
public import DepthReduction.Efficient.FactoryPhaseConstant
public import DepthReduction.Efficient.TerminalBellPlacement

/-! # Native preparation of the unreflected terminal coded catalyst

The first clock superposes the code bits and leaves the Bell controls at
zero. The row factory then prepares the unreflected tuple, with both Bell
halves and all private work returned to zero.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.Terminal

open Circuit NativeBank CodeSeed
open Catalyst SignResource Encoding
open TerminalBellBank (HotWires hotState)

noncomputable section

local instance terminalSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance terminalSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

abbrev CodeWire (k : ℕ) := CodeSeed.Wire (Fin k) (lowPlanes k) k

/-- Apply Hadamards to the code bits in the first setup clock. -/
def seedLayer (k : ℕ) : Layer (Seed k) :=
  parallelLayer (idle : Layer (Fin k)) (SignedCube.uniformLayer (A := CodeWire k))

def terminalPrefix (k : ℕ) : Program (Register k) :=
  placeRows k (SeedClock.leadingWith (seedLayer k) (codedPhases k) (codedWrites k))

def prepare (k : ℕ) : Program (Register k) :=
  placeRows k (SeedClock.leadingWith (seedLayer k) (codedPhases k) (codedWrites k) ++
    finish (codedPhases k) (codedWrites k)) ++ (correct k ++ erase k)

theorem prefix_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : depth (terminalPrefix k) ≤ 36 := by
  rw [terminalPrefix, place_depth]
  exact SeedClock.leading_with_depth _ _ _ (coded_height k lo hi)

private theorem place_append (k : ℕ) (p q : Program (Seed k ⊕ FactoryWork k)) :
    placeRows k (p ++ q) = placeRows k p ++ placeRows k q := by
  have h (u : Program (Seed k ⊕ FactoryWork k)) :
      parallel u ([] : Program (DecoderWork k)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [placeRows, h, List.map_append]

theorem physical_split (k : ℕ) : prepare k = terminalPrefix k ++ cliffordTail k := by
  simp only [prepare, terminalPrefix, cliffordTail, place_append, List.append_assoc]

theorem prepare_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : depth (prepare k) ≤ 51 := by
  have hp := prefix_depth k lo hi
  have ht := clifford_tail_depth k lo hi
  rw [physical_split, show ∀ (p q : Program (Register k)), depth (p ++ q) = depth p + depth q
    from fun _ _ => List.length_append]
  omega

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

def seedState (k : ℕ) : Ket (Seed k) :=
  tensor (basis (fun _ : Fin k => false)) (fun _ : CodeWire k → Bool =>
    Slots.scale ^ Fintype.card (CodeWire k))

private theorem seed_exact (k : ℕ) :
    run (parallel [seedLayer k] ([] : Program (FactoryWork k)))
      (basis (fun _ : Seed k ⊕ FactoryWork k => false)) = cleanInput (seedState k) := by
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

def extend (k : ℕ) (a : CodeWire k → Bool) : Seed k → Bool :=
  Sum.elim (fun _ => false) a

private theorem prepare_sum (k : ℕ) :
    run (prepare k) (basis fun _ => false) =
      ∑ x : Seed k → Bool, (seedState k x * eighthRoot ^ power x (codedPhases k)) •
        tensor (basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
          (basis (fun _ : Work k => false)) := by
  have init : relabel (rowLayout k)
      (tensor (basis (fun _ : Seed k ⊕ FactoryWork k => false))
        (basis (fun _ : DecoderWork k => false))) = basis (fun _ => false) := by
    rw [zero_tensor, reindex_zero]
  have row : run (SeedClock.leadingWith (seedLayer k) (codedPhases k) (codedWrites k) ++
      finish (codedPhases k) (codedWrites k)) (basis (fun _ => false)) =
        ∑ x : Seed k → Bool, (seedState k x * eighthRoot ^ power x (codedPhases k)) •
          basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x (codedPhases k) (codedWrites k)))) := by
    rw [run_append, SeedClock.leading_with_run, seed_exact, finish_exact]
  rw [← init, prepare, run_append, place_exact, row]
  have port_sum (f : (Seed k → Bool) → Ket (Seed k ⊕ FactoryWork k)) :
      relabel (rowLayout k) (tensor (∑ x, f x) (basis (fun _ : DecoderWork k => false))) =
        ∑ x, relabel (rowLayout k) (tensor (f x) (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp only [relabel, tensor, Finset.sum_apply, Finset.sum_mul]
  rw [port_sum, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  have scalar (c : ℂ) (φ : Ket (Seed k ⊕ FactoryWork k)) :
      relabel (rowLayout k) (tensor (c • φ) (basis (fun _ : DecoderWork k => false))) =
        c • relabel (rowLayout k) (tensor φ (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp only [relabel, tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [scalar, map_smul, linearRun_apply, word_placed, run_append, correct_basis, erase_basis]

private theorem prepare_selected (k : ℕ) :
    run (prepare k) (basis fun _ => false) =
      ∑ a : CodeWire k → Bool,
        (Slots.scale ^ Fintype.card (CodeWire k) * eighthRoot ^ power (extend k a) (codedPhases k)) •
          tensor (basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k (extend k a))))
            (basis (fun _ : Work k => false)) := by
  classical
  let e := Equiv.sumArrowEquivProdArrow (Fin k) (CodeWire k) Bool
  rw [prepare_sum, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : Fin k => false)]
  · apply Finset.sum_congr rfl
    intro a _
    have z : seedState k (e.symm ((fun _ => false),a)) =
        Slots.scale ^ Fintype.card (CodeWire k) := by
      simp [seedState, tensor, basis, e, Function.comp_def]
    rw [z]
    rfl
  · intro v _ hv
    apply Finset.sum_eq_zero
    intro a _
    have z : seedState k (e.symm (v,a)) = 0 := by
      simp [seedState, tensor, basis, e, Function.comp_def, hv]
    rw [z, zero_mul, zero_smul]
  · simp

private theorem control_zero (n : ℕ) (m : BitMask n) (o : Bool) :
    (controlWord n (fun _ => false) o false m).2 = false := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    obtain ⟨p,m⟩ := m
    cases p with
    | false => exact ih m o
    | true => simpa [controlWord] using ih m (!o)

private theorem reflect_zero (k : ℕ) (q : SiteTuple k) : siteReflect (fun _ => false) q = q := by
  funext j
  simp [siteReflect, reflection, control_zero]

private theorem selected_phase (k : ℕ) (lo : 3 ≤ k+1) (a : CodeWire (k+1) → Bool) :
    eighthRoot ^ power (extend (k+1) a) (codedPhases (k+1)) =
      totalPhase (k+1) (∑ j, (physicalSeedEquiv (k+1) a).val j) := by
  have h := coded_phase_exact (k+1) lo (extend (k+1) a)
  rw [coded_phase_constant_one (k+1) lo, one_mul] at h
  change _ = totalPhase (k+1) (∑ j, siteReflect (fun _ => false) (physicalSeedEquiv (k+1) a).val j) at h
  rwa [reflect_zero] at h

private theorem selected_word (k : ℕ) (a : CodeWire (k+1) → Bool) :
    basis (ResourceEncoding.outputWord (A := Seed (k+1)) (controlledEncode (k+1) (extend (k+1) a))) =
      tensor (basis (fun _ : Seed (k+1) => false))
        (tensor (basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false))
          (basis (oneHot k (physicalSeedEquiv (k+1) a).val))) := by
  rw [← tensor_basis, ← tensor_basis]
  apply congrArg basis
  funext w
  rcases w with a | ((b|b)|j) <;> rfl

/-- Both Bell halves and the private registers are zero. The one-hot
register contains the exact unreflected catalyst used by the terminal bank. -/
theorem prepare_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (prepare (k+1)) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k+1) => false))
        (tensor (basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false))
          (hotState k (codedAmplitude k (Encoded.normalization k)))))
        (basis (fun _ : Work (k+1) => false)) := by
  classical
  let term (q : SiteTuple k) :=
    codedAmplitude k (Encoded.normalization k) q • tensor (tensor (basis (fun _ : Seed (k+1) => false))
      (tensor (basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false)) (basis (oneHot k q))))
      (basis (fun _ : Work (k+1) => false))
  have target : (∑ q : SiteTuple k, term q) = tensor
      (tensor (basis (fun _ : Seed (k+1) => false))
        (tensor (basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false))
          (hotState k (codedAmplitude k (Encoded.normalization k)))))
      (basis (fun _ : Work (k+1) => false)) := by
    funext x
    simp only [term, tensor, hotState, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [prepare_selected, ← target]
  let supported := Finset.univ.filter (physicalCode (k+1) : SiteTuple k → Prop)
  have restrict : (∑ q ∈ supported, term q) = ∑ q, term q := by
    apply Finset.sum_filter_of_ne
    intro q _ hn
    by_contra outside
    exact hn (by simp [term, codedAmplitude, outside])
  have sub : (∑ q ∈ supported, term q) =
      ∑ q : {q : SiteTuple k // physicalCode (k+1) q}, term q.val :=
    Finset.sum_subtype supported (by simp [supported]) _
  rw [← restrict, sub, ← Equiv.sum_comp (physicalSeedEquiv (k+1))]
  apply Finset.sum_congr rfl
  intro a _
  rw [selected_word, selected_phase k lo]
  simp [term, codedAmplitude, (physicalSeedEquiv (k+1) a).property, Encoded.normalization]

abbrev HotScratch (k : ℕ) :=
  Seed (k+1) ⊕ ((Fin (k+1) ⊕ Fin (k+1)) ⊕ Work (k+1))

instance hotWireEq (k : ℕ) : DecidableEq (HotWires k) := by
  unfold HotWires Output Catalyst.SignResource.Rows
  infer_instance

instance hotScratchEq (k : ℕ) : DecidableEq (HotScratch k) := by
  unfold HotScratch
  infer_instance

/-- Put the actual one-hot catalyst first and group every zero wire as scratch. -/
def hotLayout (k : ℕ) : Register (k+1) ≃ HotWires k ⊕ HotScratch k where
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

def hotPrefix (k : ℕ) : Program (HotWires k ⊕ HotScratch k) :=
  (terminalPrefix (k+1)).map (Layer.rename (hotLayout k).toEmbedding)

def hotTail (k : ℕ) : Program (HotWires k ⊕ HotScratch k) :=
  (cliffordTail (k+1)).map (Layer.rename (hotLayout k).toEmbedding)

theorem hot_prefix_depth (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) :
    depth (hotPrefix k) ≤ 36 := by
  simpa only [hotPrefix, depth, List.length_map] using prefix_depth (k+1) lo hi

theorem hot_tail_depth (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) :
    depth (hotTail k) ≤ 15 := by
  simpa only [hotTail, depth, List.length_map] using clifford_tail_depth (k+1) lo hi

theorem hot_tail_clifford (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) :
    Circuit.GeneralClifford.IsClifford (hotTail k) :=
  CubicStage.map_clifford _ (tail_clifford (k+1) lo hi)

/-- Use the existing terminal bank's hot wires directly. -/
theorem hot_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (hotPrefix k ++ hotTail k) (basis fun _ => false) =
      cleanInput (hotState k (codedAmplitude k (Encoded.normalization k))) := by
  rw [hotPrefix, hotTail, ← List.map_append, ← physical_split,
    ← reindex_zero (hotLayout k), rename_run, prepare_exact k lo, clean_tensor]
  have zeros : tensor (basis (fun _ : Seed (k+1) => false))
      (tensor (basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false))
        (basis (fun _ : Work (k+1) => false))) =
        basis (fun _ : HotScratch k => false) := by
    rw [zero_tensor, zero_tensor]
  rw [← zeros]
  funext z
  let seed := basis (fun _ : Seed (k+1) => false) (fun s => z (.inr (.inl s)))
  let bells := basis (fun _ : Fin (k+1) ⊕ Fin (k+1) => false) (fun b => z (.inr (.inr (.inl b))))
  let hot := hotState k (codedAmplitude k (Encoded.normalization k)) (z ∘ Sum.inl)
  let work := basis (fun _ : Work (k+1) => false) (fun w => z (.inr (.inr (.inr w))))
  change (seed * (bells * hot)) * work = hot * (seed * (bells * work))
  ring

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.Terminal
