module

public import DepthReduction.Efficient.DirectSixCubicBlock
public import DepthReduction.Efficient.ProbeSixRoundLayout

/-! # Match optimized block wires to the numbered six-qubit round -/

@[expose] public section
namespace DepthReduction.Efficient.CubicPreparation

open Circuit Circuit.NativeBank FamilyPreparation Pivots
open Pairing Pairing.Preparation Pairing.RoundLayout OccurrenceGraph SiteCompiler ProbeProgram
open ProbeSix (portIndex job_address_port)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

abbrev SixRoundRaw (b : PairIndex ps) :=
  SixRaw (innerCut ps cut b) (leftSites ps b) (rightSites ps b)

abbrev SixRoundPort (b : PairIndex ps) :=
  SixPort (innerCut ps cut b) (leftSites ps b) (rightSites ps b)

abbrev SixRoundBits (b : PairIndex ps) := SixRoundRaw ps cut b ⊕ SixRoundPort ps cut b

abbrev SixRoundWork (b : PairIndex ps) :=
  SixWork (innerCut ps cut b) (leftSites ps b) (rightSites ps b)

abbrev SixRoundExtra := (b : PairIndex ps) × SixRoundWork ps cut b

noncomputable instance six_round_extra_finite : Fintype (SixRoundExtra ps cut) := by
  unfold SixRoundExtra SixRoundWork
  infer_instance

def sixRoundName (b : PairIndex ps) : SixRoundBits ps cut b → Wire :=
  Sum.elim (sixName (innerCut ps cut b) (leftSites ps b) (rightSites ps b))
    (sixPortName (innerCut ps cut b) (leftSites ps b) (rightSites ps b))

private theorem probe_named (b : PairIndex ps) {w : Wire}
    (h : w ∈ sixProbeRecords (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) :
    w ∈ ProbeSix.Placement.names ps cut := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi⟩ := List.get_of_mem hr
  subst r
  obtain ⟨sub,hs,h⟩ := List.mem_flatMap.mp h
  obtain ⟨sw,hsw,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
  let key : ProbeSix.Placement.RoundJob ps cut :=
    ⟨b,i, ⟨sub,List.mem_toFinset.mpr hs⟩,
     ⟨sw.1,List.mem_toFinset.mpr (List.mem_map.mpr ⟨sw,hsw,rfl⟩)⟩,j⟩
  have exists_at (r : Bool) (q : Fin 3) :
      Wire.probeExit ((rightSites ps b).get i).id (sub.map Fin.val) sw.1 j r q ∈
        ProbeSix.Placement.names ps cut := by
    let addr := ProbeSix.Placement.portWire ps cut (key,portIndex.symm (r,q))
    have shape : addr.val = Wire.probeExit ((rightSites ps b).get i).id (sub.map Fin.val) sw.1 j r q :=
      job_address_port (innerCut ps cut b) (leftSites ps b) (rightSites ps b) key.2 r q
    rw [← shape]
    exact addr.property
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact exists_at false 0
  · exact exists_at true 0
  · exact exists_at false 1
  · exact exists_at true 1
  · exact exists_at false 2
  · exact exists_at true 2

/-- Every optimized raw or slot position has an existing physical name.
The detector ports and Fourier copies do not get duplicate allocations. -/
theorem six_round_name_mem (b : PairIndex ps) (z : SixRoundBits ps cut b) :
    sixRoundName ps cut b z ∈ ProbeSix.Placement.names ps cut := by
  cases z with
  | inl q =>
    rcases six_raw_cover (innerCut ps cut b) (leftSites ps b) (rightSites ps b) q with ⟨v,hv⟩ | hp
    · let a := RoundLayout.block ps cut ⟨b,.inl v⟩
      have val : a.val = sixRoundName ps cut b (.inl q) := hv
      rw [← val]
      exact Finset.mem_union_left _ a.property
    · exact probe_named ps cut b hp
  | inr q =>
    obtain ⟨v,hv⟩ := six_port_cover (innerCut ps cut b) (leftSites ps b) (rightSites ps b) q
    let a := RoundLayout.block ps cut ⟨b,.inr v⟩
    have val : a.val = sixRoundName ps cut b (.inr q) := hv
    rw [← val]
    exact Finset.mem_union_left _ a.property

private theorem six_round_name_bank (b : PairIndex ps) (q : SixRoundBits ps cut b) :
    (owner (sixRoundName ps cut b q)).bank = 2*b.val ∨
      (owner (sixRoundName ps cut b q)).bank = 2*b.val+1 := by
  obtain ⟨s,hs,eq⟩ := six_names_owner (innerCut ps cut b) (leftSites ps b) (rightSites ps b) q
  change owner (sixRoundName ps cut b q) = s.id at eq
  rw [eq]
  exact (List.mem_append.mp hs).elim (fun hm => Or.inl (site_bank ps hm)) (fun hm => Or.inr (site_bank ps hm))

theorem six_round_name_injective : Function.Injective
    (fun z : (b : PairIndex ps) × SixRoundBits ps cut b => sixRoundName ps cut z.1 z.2) := by
  rintro ⟨b,q⟩ ⟨c,w⟩ eq
  change sixRoundName ps cut b q = sixRoundName ps cut c w at eq
  have bb := six_round_name_bank ps cut b q
  have cc := six_round_name_bank ps cut c w
  have idx : b = c := Fin.ext (by rw [eq] at bb; omega)
  subst c
  apply congrArg (Sigma.mk b)
  exact six_names_injective (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
    (number_unique (2*b.val) (bankAt ps (2*b.val)))
    (number_unique (2*b.val+1) (bankAt ps (2*b.val+1))) eq

def sixRoundNamed : ((b : PairIndex ps) × SixRoundBits ps cut b) ↪ ProbeSix.Placement.Named ps cut :=
  ⟨fun z => ⟨sixRoundName ps cut z.1 z.2,six_round_name_mem ps cut z.1 z.2⟩,
    fun _ _ eq => six_round_name_injective ps cut (congrArg Subtype.val eq)⟩

abbrev SixRoundLocal (b : PairIndex ps) := SixRoundBits ps cut b ⊕ SixRoundWork ps cut b

noncomputable instance six_round_local_eq (b : PairIndex ps) : DecidableEq (SixRoundLocal ps cut b) := by
  unfold SixRoundLocal
  infer_instance

abbrev SixRoundReg := ProbeSix.Placement.RoundResource ps cut ⊕ SixRoundExtra ps cut

noncomputable instance six_round_reg_eq : DecidableEq (SixRoundReg ps cut) := Classical.decEq _

noncomputable instance six_round_reg_finite : Fintype (SixRoundReg ps cut) := by
  unfold SixRoundReg
  infer_instance

/-- Right summands are the fresh work of individual numbered pairing blocks. -/
def sixSplitAddress : ((b : PairIndex ps) × SixRoundLocal ps cut b) ≃
    ((b : PairIndex ps) × SixRoundBits ps cut b) ⊕ SixRoundExtra ps cut where
  toFun
    | ⟨b,.inl w⟩ => .inl ⟨b,w⟩
    | ⟨b,.inr w⟩ => .inr ⟨b,w⟩
  invFun
    | .inl ⟨b,w⟩ => ⟨b,.inl w⟩
    | .inr ⟨b,w⟩ => ⟨b,.inr w⟩
  left_inv := by rintro ⟨b,q|q⟩ <;> rfl
  right_inv := by rintro (⟨b,q⟩|⟨b,q⟩) <;> rfl

def sixRoundAddresses : ((b : PairIndex ps) × SixRoundLocal ps cut b) ↪ SixRoundReg ps cut :=
  let named := ((sixRoundNamed ps cut).trans Function.Embedding.inl).trans Function.Embedding.inl
  let live := named.trans (ProbeSix.Placement.fromPhysical ps cut)
  (sixSplitAddress ps cut).toEmbedding.trans (live.sumMap (Function.Embedding.refl _))

theorem six_round_addresses_named (b : PairIndex ps) (q : SixRoundBits ps cut b) :
    sixRoundAddresses ps cut ⟨b,.inl q⟩ =
      .inl (ProbeSix.Placement.fromPhysical ps cut (.inl (.inl (sixRoundNamed ps cut ⟨b,q⟩)))) := rfl

theorem six_round_addresses_private (b : PairIndex ps) (q : SixRoundWork ps cut b) :
    sixRoundAddresses ps cut ⟨b,.inr q⟩ = .inr ⟨b,q⟩ := rfl

theorem six_round_detector_private_unused (d : ProbeSix.Placement.DetectorPrivate ps cut) :
    (Sum.inl (Sum.inr d) : SixRoundReg ps cut) ∉ Set.range (sixRoundAddresses ps cut) := by
  rintro ⟨⟨b,q|q⟩,eq⟩ <;> cases eq

def sixRoundLocalClocks (undo : Bool) (b : PairIndex ps) : NamedClocks (SixRoundLocal ps cut b) 1 :=
  sixBlockClocks (innerCut ps cut b) (leftSites ps b) (rightSites ps b) undo

/-- A single positive-T clock for all direct six-qubit pairing blocks. -/
def directSixRoundClocks (undo : Bool) : NamedClocks (SixRoundReg ps cut) 1 :=
  placeFamily (SixRoundLocal ps cut) (sixRoundAddresses ps cut) (roundIndices ps) (List.nodup_finRange _)
    (sixRoundLocalClocks ps cut undo)

abbrev SixRoundUnused := Unused (SixRoundLocal ps cut) (sixRoundAddresses ps cut) (roundIndices ps)
  (List.nodup_finRange _)

abbrev sixRoundLayout := layout (SixRoundLocal ps cut) (sixRoundAddresses ps cut) (roundIndices ps)
  (List.nodup_finRange _)

def sixPlacedInput (χ : (b : PairIndex ps) → Ket (SixRoundLocal ps cut b))
    (φ : Ket (SixRoundUnused ps cut)) : Ket (SixRoundReg ps cut) :=
  relabel (sixRoundLayout ps cut) (tensor (product (SixRoundLocal ps cut) χ (roundIndices ps)) φ)

theorem direct_six_round_exact (undo : Bool) (χ : (b : PairIndex ps) → Ket (SixRoundLocal ps cut b))
    (φ : Ket (SixRoundUnused ps cut)) :
    run (directSixRoundClocks ps cut undo).program (sixPlacedInput ps cut χ φ) =
      sixPlacedInput ps cut (fun b => run (sixRoundLocalClocks ps cut undo b).program (χ b)) φ :=
  place_family_exact _ _ _ _ _ χ φ

theorem direct_six_round_undo_clean (χ : (b : PairIndex ps) → Ket (SixRoundRaw ps cut b))
    (φ : Ket (SixRoundUnused ps cut)) :
    let input := sixPlacedInput ps cut (fun b => cleanInput (cleanInput (χ b))) φ
    run (directSixRoundClocks ps cut true).program
      (run (directSixRoundClocks ps cut false).program input) = input := by
  dsimp only
  rw [direct_six_round_exact ps cut false, direct_six_round_exact ps cut true]
  exact congrArg (fun χ' => sixPlacedInput ps cut χ' φ)
    (funext fun b => six_block_clock_undo_clean (innerCut ps cut b) (leftSites ps b) (rightSites ps b) (χ b))

/-- Initial slots and private cubic work must be zero. All live readouts
and every spectator can otherwise be entangled. -/
def SixRoundBlank (x : SixRoundReg ps cut → Bool) : Prop :=
  (∀ (b : PairIndex ps) (p : SixRoundPort ps cut b),
    x (sixRoundAddresses ps cut ⟨b,.inl (.inr p)⟩) = false) ∧
  (∀ (b : PairIndex ps) (w : SixRoundWork ps cut b),
    x (sixRoundAddresses ps cut ⟨b,.inr w⟩) = false)

private theorem placed_basis (x : SixRoundReg ps cut → Bool) :
    sixPlacedInput ps cut (fun b => basis fun q => x (sixRoundAddresses ps cut ⟨b,q⟩))
      (basis (fun q : SixRoundUnused ps cut => x q.val)) = basis x :=
  family_input_basis (SixRoundLocal ps cut) (sixRoundAddresses ps cut) (roundIndices ps)
    (List.nodup_finRange _) x

private theorem direct_six_round_undo_basis (x : SixRoundReg ps cut → Bool)
    (blank : SixRoundBlank ps cut x) :
    run (directSixRoundClocks ps cut true).program
      (run (directSixRoundClocks ps cut false).program (basis x)) = basis x := by
  have sampled (b : PairIndex ps) :
      (fun q => x (sixRoundAddresses ps cut ⟨b,q⟩)) =
      Sum.elim (Sum.elim (fun q : SixRoundRaw ps cut b => x (sixRoundAddresses ps cut ⟨b,.inl (.inl q)⟩))
        (fun _ : SixRoundPort ps cut b => false)) (fun _ : SixRoundWork ps cut b => false) := by
    funext q
    rcases q with (q|p)|w
    · rfl
    · exact blank.1 b p
    · exact blank.2 b w
  let χ := fun (b : PairIndex ps) => basis (fun q : SixRoundRaw ps cut b =>
    x (sixRoundAddresses ps cut ⟨b,.inl (.inl q)⟩))
  have eq (b : PairIndex ps) : basis (fun q => x (sixRoundAddresses ps cut ⟨b,q⟩)) =
    cleanInput (A := SixRoundWork ps cut b) (cleanInput (A := SixRoundPort ps cut b) (χ b)) := by
    rw [sampled b, clean_tensor, clean_tensor, tensor_basis, tensor_basis]
  rw [← placed_basis ps cut x, funext eq]
  exact direct_six_round_undo_clean ps cut χ _

/-- The inverse remains exact for any entangled input supported on clean
slots and cubic workspace, including entanglement with unused wires. -/
theorem direct_six_round_undo_supported (ψ : Ket (SixRoundReg ps cut))
    (empty : ∀ x, ψ x ≠ 0 → SixRoundBlank ps cut x) :
    run (directSixRoundClocks ps cut true).program
      (run (directSixRoundClocks ps cut false).program ψ) = ψ := by
  classical
  have expand : ψ = ∑ x, ψ x • basis x := by
    funext y
    simp [Finset.sum_apply, Pi.smul_apply, basis, mul_ite]
  rw [← run_append, ← linearRun_apply]
  conv_lhs => arg 2; rw [expand]
  conv_rhs => rw [expand]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases nz : ψ x = 0
  · simp [nz]
  · rw [map_smul, linearRun_apply, run_append, direct_six_round_undo_basis ps cut x (empty _ nz)]

end
end DepthReduction.Efficient.CubicPreparation
