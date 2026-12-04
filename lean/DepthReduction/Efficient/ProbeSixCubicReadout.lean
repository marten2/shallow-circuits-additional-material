module

public import DepthReduction.Efficient.ProbeSixPhysicalGraphProduct

/-! # Contraction of a physical six-qubit cubic column with the graph weights -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.CubicReadout

open Circuit Circuit.NativeBank Paper.Composition Pairing Pairing.RoundLayout
open Pairing.Preparation Pairing.Preparation.SlotSupport PreparationGraph
open CubicPreparation PhysicalPartition
open PhysicalGraphProduct (Word writeSupported blockWeight rows raw_observe)
open PhysicalMatrix (raw)
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)
local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- The actual local column of the placed direct cubic clock. -/
def localColumn (b : PairIndex P) (ψ : Ket (SixRoundRaw P D b)) :
    Ket (SixRoundLocal P D b) :=
  run (sixRoundLocalClocks P D false b).program (cleanInput (cleanInput ψ))

/-- The positive physical cubic clock keeps every local work register blank. -/
theorem localColumn_zero (b : PairIndex P) (ψ : Ket (SixRoundRaw P D b))
    (z : SixRoundBits P D b → Bool) (w : SixRoundWork P D b → Bool)
    (nonzero : ¬ ∀ q, w q = false) :
    localColumn s b ψ (Sum.elim z w) = 0 := by
  unfold localColumn sixRoundLocalClocks
  rw [six_block_clock_exact]
  simp only [cleanInput, Sum.elim_inr, ite_eq_right nonzero]

/-- At the level of the actual placed state, the positive cubic clock
applies the independent local columns to every numbered pair. -/
theorem placed_cubic_columns (ψ : (b : PairIndex P) → Ket (SixRoundRaw P D b))
    (φ : Ket (SixRoundUnused P D)) :
    run (directSixRoundClocks P D false).program
      (sixPlacedInput P D (fun b => cleanInput (cleanInput (ψ b))) φ) =
      sixPlacedInput P D (fun b => localColumn s b (ψ b)) φ :=
  direct_six_round_exact P D false _ _

private theorem family_product_value {I : Type} (W : I → Type)
    (χ : (i : I) → Ket (W i)) (a : (i : I) → W i → Bool) (ids : List I) :
    FamilyPreparation.product W χ ids
      (fun q => a (FamilyPreparation.index W ids q).1 (FamilyPreparation.index W ids q).2) =
    (ids.map fun i => χ i (a i)).prod := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change χ i (a i) * FamilyPreparation.product W χ ids
      (fun q => a (FamilyPreparation.index W ids q).1 (FamilyPreparation.index W ids q).2) = _
    rw [ih]
    rfl

/-- Read the placed local columns and spectators at their actual physical addresses. -/
theorem placed_at (χ : (b : PairIndex P) → Ket (SixRoundLocal P D b))
    (φ : Ket (SixRoundUnused P D)) (x : SixRoundReg P D → Bool) :
    sixPlacedInput P D χ φ x =
      (∏ b, χ b (fun q => x (sixRoundAddresses P D ⟨b,q⟩))) * φ (x ∘ Subtype.val) := by
  let R := SixRoundLocal P D
  let a (b : PairIndex P) (q : R b) := x (sixRoundAddresses P D ⟨b,q⟩)
  change FamilyPreparation.product R χ (roundIndices P)
    (fun q => a (FamilyPreparation.index R (roundIndices P) q).1
      (FamilyPreparation.index R (roundIndices P) q).2) * φ (x ∘ Subtype.val) = _
  rw [family_product_value, ← List.prod_toFinset _ (List.nodup_finRange _)]
  apply congrArg (· * φ (x ∘ Subtype.val))
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext q
  simp

/-- Additional factory bits are spectators of the actual padded cubic clock. -/
theorem padded_cubic_slice (η : Ket (DirectFactoryReg P D))
    (w : FactoryExtra P ConjugateExtra → Bool) :
    Spectator.slice (run (paddedCubicClocks P D false).program η) w =
      run (directSixRoundClocks P D false).program (Spectator.slice η w) := by
  classical
  let p := (paddedCubicClocks P D false).program
  let q := (directSixRoundClocks P D false).program
  have expand : η = ∑ a : FactoryExtra P ConjugateExtra → Bool, tensor (Spectator.slice η a) (basis a) := by
    funext v
    have same : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext q
      cases q <;> rfl
    simp [tensor, Spectator.slice, basis, Finset.sum_apply, mul_ite, same]
  have exact_clock : run p η = run (parallel q []) η := by
    rw [← linearRun_apply, ← linearRun_apply, expand, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [linearRun_apply, p, q, paddedCubicClocks, Pivots.NamedClocks.parallel_exact,
      Pivots.NamedClocks.idleClocks_exact, parallel_run, run_nil]
  change Spectator.slice (run p η) w = _
  rw [exact_clock, Spectator.parallel_slice]

/-- The local columns of the padded factory can be evaluated directly from
a product description of the indicated spectator slice. -/
theorem padded_cubic_at (η : Ket (DirectFactoryReg P D)) (y : DirectFactoryReg P D → Bool)
    (ψ : (b : PairIndex P) → Ket (SixRoundRaw P D b)) (φ : Ket (SixRoundUnused P D))
    (input : Spectator.slice η (y ∘ Sum.inr) =
      sixPlacedInput P D (fun b => cleanInput (cleanInput (ψ b))) φ) :
    run (paddedCubicClocks P D false).program η y =
      (∏ b, localColumn s b (ψ b) (fun q => y (.inl (sixRoundAddresses P D ⟨b,q⟩)))) *
        φ ((y ∘ Sum.inl) ∘ Subtype.val) := by
  have placed := padded_cubic_slice s η (y ∘ Sum.inr)
  rw [input, placed_cubic_columns, funext (placed_at s _ _)] at placed
  have same : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
    funext q
    cases q <;> rfl
  simpa only [Spectator.slice, same, Function.comp_apply] using congrFun placed (y ∘ Sum.inl)

/-- The complete cut at a numbered block contracts its occupied cubic
column with the actual graph weight. Tap disagreement gives zero. -/
theorem block_contraction (out : Word s) (good : writeSupported s out)
    (b : PairIndex P) (ψ : Ket (SixRoundRaw P D b)) :
    let c := innerCut P D b
    let ls := leftSites P b
    let rs := rightSites P b
    let prev := (WriteKernel.previous P D b).outgoing
    let record := raw s out
    let obs := observe s out b
    let full := selected (sixSwitches c ls rs) (Adaptive.record record record)
    (∑ z : SixRoundBits P D b → Bool, localColumn s b ψ (Sum.elim z (fun _ => false)) *
      blockWeight s out b z) =
      if agrees (fun p : SixRoundPort P D b => p.1) obs then
        ∑ x : SixRoundRaw P D b → Bool,
          let z := sixPhysicalWord c ls rs x
          Slots.phase (bit (Efficient.defaultEdges c ls rs ++ full) z) *
            Slots.phase (sixLeftBit (D (2*b.val)) ls prev record z) *
            ψ x * coefficient x (record ∘ sixName c ls rs)
      else 0 := by
  intro c ls rs prev record obs full
  have lu : (ls.map OldSite.id).Nodup := number_unique (2*b.val) (bankAt P (2*b.val))
  have ru : (rs.map OldSite.id).Nodup := number_unique (2*b.val+1) (bankAt P (2*b.val+1))
  have unique : ((ls ++ rs).map OldSite.id).Nodup :=
    TerminalWrites.numbered_ids (bankAt P (2*b.val)) (bankAt P (2*b.val+1)) (2*b.val)
  have obs_eq : obs = record ∘ sixSlotName c ls rs :=
    (funext (raw_observe s out b)).symm
  have writes := WriteKernel.writes_checked P D record b good
  let f := sixWeightedState c ls rs (D (2*b.val)) prev record ψ
  have cut_entry :
      run (parallel [SignedCube.uniformLayer] []) f (Sum.elim obs (fun _ => false)) =
        ∑ z : SixRoundBits P D b → Bool, f (Sum.elim z (fun _ => false)) * coefficient z obs := by
    have layout := six_weighted_state_encoded c ls rs (D (2*b.val)) prev lu ru record ψ
    change f = _ at layout
    rw [layout, clean_tensor, parallel_run, run_nil]
    simp only [tensor, Function.comp_def, Sum.elim_inl, Sum.elim_inr, basis, ite_true, mul_one]
    exact transform_sum _ _
  calc
    _ = ∑ z : SixRoundBits P D b → Bool, f (Sum.elim z (fun _ => false)) * coefficient z obs := by
      apply Finset.sum_congr rfl
      intro z _
      let a := localColumn s b ψ (Sum.elim z (fun _ => false))
      let p := PhysicalGraphProduct.blockPhase s out b z
      change a * (p * coefficient z obs) = (p * a) * coefficient z obs
      rw [← mul_assoc, mul_comm a p]
    _ = run (parallel [SignedCube.uniformLayer] []) f (Sum.elim obs (fun _ => false)) := cut_entry.symm
    _ = _ := by
      rw [obs_eq]
      exact six_recorded_contraction c ls rs (D (2*b.val)) prev unique record record ψ writes

end
end DepthReduction.Efficient.ProbeSix.CubicReadout
