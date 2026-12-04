module

public import DepthReduction.Efficient.DirectCubicBlock
public import DepthReduction.Efficient.FamilyClocks
public import DepthReduction.Efficient.ProbeSixPlacement

/-! # One cubic clock on an augmented numbered round register -/

@[expose] public section
namespace DepthReduction.Efficient.CubicPreparation

open Circuit Circuit.NativeBank FamilyPreparation GeneralClifford Pivots
open Pairing Pairing.Preparation Pairing.RoundLayout OccurrenceGraph

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

section Placement

variable {I W : Type} [DecidableEq W] (R : I → Type) [∀ i, DecidableEq (R i)]
variable (e : ((i : I) × R i) ↪ W) (ids : List I) (nd : ids.Nodup)

abbrev PlacedUnused := Unused R e ids nd

def placedLayer (l : Layer (Bundle R ids)) : Layer W :=
  (parallelLayer l (idle : Layer (PlacedUnused R e ids nd))).rename (layout R e ids nd).toEmbedding

/-- Batch independent blocks with one shared T clock, even when the
lengths of their surrounding Clifford programs differ. -/
def placeFamily (c : (i : I) → NamedClocks (R i) 1) : NamedClocks W 1 :=
  let b := FamilyClocks.batch R c ids
  let f := (layout R e ids nd).toEmbedding
  { before := fun j => (b.before j).map (placedLayer R e ids nd)
    before_clifford := fun j => pad_clifford f _ (b.before_clifford j)
    clock := fun j => placedLayer R e ids nd (b.clock j)
    clock_only_T := fun j => pad_layer_only_T _ f (b.clock_only_T j)
    after := b.after.map (placedLayer R e ids nd)
    after_clifford := pad_clifford f _ b.after_clifford }

theorem place_family_program (c : (i : I) → NamedClocks (R i) 1) :
    (placeFamily R e ids nd c).program =
      (parallel (FamilyClocks.batch R c ids).program ([] : Program (PlacedUnused R e ids nd))).map
        (Layer.rename (layout R e ids nd).toEmbedding) := by
  have pad (p : Program (Bundle R ids)) :
      parallel p ([] : Program (PlacedUnused R e ids nd)) = p.map (parallelLayer · idle) := by
    cases p <;> rfl
  rw [pad, List.map_map]
  simp [NamedClocks.program, placeFamily, placedLayer, List.map_append, Function.comp_def]
  rfl

/-- Arbitrary local kets and arbitrary spectator amplitudes on the placed
representation. No hypotheses on the basis of the matching data. -/
theorem place_family_exact (c : (i : I) → NamedClocks (R i) 1)
    (χ : (i : I) → Ket (R i)) (φ : Ket (PlacedUnused R e ids nd)) :
    run (placeFamily R e ids nd c).program (relabel (layout R e ids nd) (tensor (product R χ ids) φ)) =
      relabel (layout R e ids nd) (tensor (product R (fun i => run (c i).program (χ i)) ids) φ) := by
  rw [place_family_program, rename_run, parallel_run, run_nil, FamilyClocks.batch_exact]

private theorem relabel_basis {U V : Type} (f : U ≃ V) (x : V → Bool) :
    relabel f (basis (x ∘ f)) = basis x := by
  funext y
  have same : y ∘ f = x ∘ f ↔ y = x := by
    constructor
    · intro eq
      funext q
      simpa using congrFun eq (f.symm q)
    · rintro rfl
      rfl
  classical
  change (if y ∘ f = x ∘ f then (1 : ℂ) else 0) = if y = x then 1 else 0
  by_cases h : y = x <;> simp only [same,h,ite_true,ite_false]

omit [DecidableEq W] [(i : I) → DecidableEq (R i)] in
/-- The placed product of local computational basis inputs and the unused
basis word is the corresponding global computational input. -/
theorem family_input_basis (x : W → Bool) :
    relabel (layout R e ids nd) (tensor (product R
        (fun i => basis fun q => x (e ⟨i,q⟩)) ids)
      (basis (fun q : PlacedUnused R e ids nd => x q.val))) = basis x := by
  rw [product_basis R (fun z => x (e z)), ← tensor_basis]
  have shape : Sum.elim ((fun z => x (e z)) ∘ index R ids)
      (fun q : PlacedUnused R e ids nd => x q.val) = x ∘ layout R e ids nd := by
    funext q
    cases q <;> rfl
  rw [shape]
  exact relabel_basis (layout R e ids nd) x

end Placement

section Round

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

abbrev RoundWork (b : PairIndex ps) :=
  Work (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b)

abbrev RoundExtra := (b : PairIndex ps) × RoundWork ps cut b
abbrev RoundBlock (b : PairIndex ps) := BlockBits ps cut b ⊕ RoundWork ps cut b

noncomputable instance round_extra_eq : DecidableEq (RoundExtra ps cut) := Classical.decEq _

noncomputable instance round_extra_finite : Fintype (RoundExtra ps cut) := by
  unfold RoundExtra RoundWork
  infer_instance

noncomputable instance round_block_eq (b : PairIndex ps) : DecidableEq (RoundBlock ps cut b) := by
  unfold RoundBlock
  infer_instance

/-- Reuse the location of each raw qubit and physical Fourier copy. The
larger cubic workspace on the right is separate from all former work. -/
def splitRoundAddress : ((b : PairIndex ps) × RoundBlock ps cut b) ≃ Blocks ps cut ⊕ RoundExtra ps cut where
  toFun
    | ⟨b,.inl q⟩ => .inl ⟨b,q⟩
    | ⟨b,.inr w⟩ => .inr ⟨b,w⟩
  invFun
    | .inl ⟨b,q⟩ => ⟨b,.inl q⟩
    | .inr ⟨b,w⟩ => ⟨b,.inr w⟩
  left_inv := by rintro ⟨b,q|w⟩ <;> rfl
  right_inv := by rintro (⟨b,q⟩|⟨b,w⟩) <;> rfl

variable {W : Type} [DecidableEq W] (base : Fresh ps cut ↪ W)

def roundAddresses : ((b : PairIndex ps) × RoundBlock ps cut b) ↪ W ⊕ RoundExtra ps cut :=
  (splitRoundAddress ps cut).toEmbedding.trans
    ((((RoundLayout.block ps cut).trans Function.Embedding.inl).trans base).sumMap (Function.Embedding.refl _))

omit [DecidableEq W] in
theorem round_addresses_block (b : PairIndex ps) (q : BlockBits ps cut b) :
    roundAddresses ps cut base ⟨b,.inl q⟩ = .inl (base (blockRegisters ps cut ⟨b,.inl q⟩)) := rfl

omit [DecidableEq W] in
theorem round_addresses_work (b : PairIndex ps) (q : RoundWork ps cut b) :
    roundAddresses ps cut base ⟨b,.inr q⟩ = .inr ⟨b,q⟩ := rfl

abbrev roundIndices := List.finRange ((ps.length+1)/2)

def roundLocal (undo : Bool) (b : PairIndex ps) : NamedClocks (RoundBlock ps cut b) 1 :=
  slottedClocks (innerCut ps cut b) (leftSites ps b) (rightSites ps b) undo

/-- A batch of native cubic blocks on the physical wire names. Choosing
`base` as the old-wire inclusion also places it alongside the six-qubit
probe's extra registers without changing the original block addresses. -/
def roundClocks (undo : Bool) : NamedClocks (W ⊕ RoundExtra ps cut) 1 :=
  placeFamily (RoundBlock ps cut) (roundAddresses ps cut base) (roundIndices ps) (List.nodup_finRange _)
    (roundLocal ps cut undo)

abbrev RoundUnused := Unused (RoundBlock ps cut) (roundAddresses ps cut base)
  (roundIndices ps) (List.nodup_finRange _)

abbrev roundLayout := layout (RoundBlock ps cut) (roundAddresses ps cut base)
  (roundIndices ps) (List.nodup_finRange _)

def placedInput (χ : (b : PairIndex ps) → Ket (RoundBlock ps cut b))
    (φ : Ket (RoundUnused ps cut base)) : Ket (W ⊕ RoundExtra ps cut) :=
  relabel (roundLayout ps cut base) (tensor (product (RoundBlock ps cut) χ (roundIndices ps)) φ)

theorem round_clock_exact (undo : Bool) (χ : (b : PairIndex ps) → Ket (RoundBlock ps cut b))
    (φ : Ket (RoundUnused ps cut base)) :
    run (roundClocks ps cut base undo).program (placedInput ps cut base χ φ) =
      placedInput ps cut base (fun b => run (roundLocal ps cut undo b).program (χ b)) φ :=
  place_family_exact _ _ _ _ _ χ φ

def roundRawOutput (b : PairIndex ps) (χ : Ket (RawBlock ps cut b)) : Ket (BlockBits ps cut b) :=
  let ss := matchingSwitches ps cut b
  let es := matchingEdges ps cut b
  let ambient := matchingReadouts ps cut b
  encoded (fun p : Port (innerCut ps cut b) (leftSites ps b) (rightSites ps b) => p.1)
    (fun x => GraphPhase.phase (first ss es ambient) (second ss es ambient) (moved ss es ambient x) *
      χ (moved ss es ambient x))

theorem round_local_clean (b : PairIndex ps) (χ : Ket (RawBlock ps cut b)) :
    run (roundLocal ps cut false b).program (cleanInput (cleanInput χ)) =
      cleanInput (roundRawOutput ps cut b χ) := by
  rw [roundLocal, slotted_clock_forward]
  exact slotted_exact (innerCut ps cut b) (leftSites ps b) (rightSites ps b) χ

/-- The placed cubic block implements the paper's local readout formula
with its original Fourier copy coordinates and clean new work. -/
theorem round_clock_clean (χ : (b : PairIndex ps) → Ket (RawBlock ps cut b))
    (φ : Ket (RoundUnused ps cut base)) :
    run (roundClocks ps cut base false).program
      (placedInput ps cut base (fun b => cleanInput (cleanInput (χ b))) φ) =
    placedInput ps cut base (fun b => cleanInput (roundRawOutput ps cut b (χ b))) φ := by
  rw [round_clock_exact ps cut base false]
  exact congrArg (fun χ' => placedInput ps cut base χ' φ)
    (funext fun b => round_local_clean ps cut b (χ b))

theorem round_clock_undo_clean (χ : (b : PairIndex ps) → Ket (RawBlock ps cut b))
    (φ : Ket (RoundUnused ps cut base)) :
    let x := placedInput ps cut base (fun b => cleanInput (cleanInput (χ b))) φ
    run (roundClocks ps cut base true).program (run (roundClocks ps cut base false).program x) = x := by
  dsimp only
  rw [round_clock_exact ps cut base false, round_clock_exact ps cut base true]
  exact congrArg (fun χ' => placedInput ps cut base χ' φ)
    (funext fun b => slotted_clock_undo_clean (innerCut ps cut b) (leftSites ps b) (rightSites ps b) (χ b))

abbrev sixAddresses := roundAddresses ps cut (ProbeSix.Placement.oldWire ps cut)

/-- Placement on the six-probe augmented round register, including all
spectator ports and the detector's own private work. -/
def paperClocksOnSixLayout (undo : Bool) := roundClocks ps cut (ProbeSix.Placement.oldWire ps cut) undo

end Round
end
end DepthReduction.Efficient.CubicPreparation
