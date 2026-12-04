module

public import DepthReduction.Efficient.ProbeSixPhysicalColumn

/-! # Bell basis resolution on the physical data ports

The Bell labels resolve the original pairs of data wires. Each component
retains a ket on every spectator wire, allowing entanglement between the
physical Bell ports and the spectators.
-/

public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank FamilyPreparation
open Pairing RoundLayout ProbeProgram

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

private def dataEmbedding : RoundGroup ps × Bool ↪ Unused ps cut where
  toFun z := dataUnused ps cut z.1 z.2
  inj' := by
    rintro ⟨g,b⟩ ⟨h,c⟩ eq
    have physical : loaderEmbedding ps cut ⟨g,.inl b⟩ = loaderEmbedding ps cut ⟨h,.inl c⟩ :=
      congrArg Subtype.val eq
    exact congrArg (fun z : (j : RoundGroup ps) × LoadArea ps cut j =>
      (z.1, match z.2 with | .inl bit => bit | .inr _ => false))
      ((loaderEmbedding ps cut).injective physical)

private def spectatorComplement : BellSpectator ps cut ≃
    {w : Unused ps cut // w ∉ Set.range (dataEmbedding ps cut)} where
  toFun w := ⟨otherDetector ps cut w, by
    rintro ⟨z, eq⟩
    exact w.property.2 ⟨z, congrArg Subtype.val eq⟩⟩
  invFun w := ⟨w.val.val, by
    constructor
    · have complete := complete_range (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut)
        (fun j => Finset.mem_toList.mpr (Finset.mem_univ j))
      exact fun inDetector => w.val.property ((Set.ext_iff.mp complete w.val.val).mpr inDetector)
    · rintro ⟨z, eq⟩
      exact w.property ⟨z, Subtype.ext eq⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def unusedLayout : (RoundGroup ps × Bool) ⊕ BellSpectator ps cut ≃ Unused ps cut := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ (dataEmbedding ps cut).injective)
    (spectatorComplement ps cut)).trans (Equiv.Set.sumCompl _)

private def joinedWord (data : RoundGroup ps → Bool → Bool) (spectator : BellSpectator ps cut → Bool) :
    Unused ps cut → Bool :=
  Sum.elim (fun gb : RoundGroup ps × Bool => data gb.1 gb.2) spectator ∘ (unusedLayout ps cut).symm

private theorem joined_restrictions (y : Unused ps cut → Bool) :
    joinedWord ps cut (fun g b => y (dataUnused ps cut g b)) (y ∘ otherDetector ps cut) = y := by
  funext w
  obtain ⟨i,rfl⟩ := (unusedLayout ps cut).surjective w
  simp only [joinedWord, Function.comp_apply, Equiv.symm_apply_apply]
  cases i <;> rfl

private def pairCoefficient (x : Bool → Bool) (label : Bool × Bool) : ℂ :=
  SwapReadout.encode (fun i j => basis x (Load.bits i j)) label.1 label.2

private theorem pair_resolution (x y : Bool → Bool) :
    (∑ l : Bool × Bool, Load.bell l.1 l.2 y * pairCoefficient x l) = basis x y := by
  rw [Fintype.sum_prod_type]
  have h := congrFun (congrFun
    (SwapReadout.decode_encode (fun i j => basis x (Load.bits i j))) (y false)) (y true)
  have hy : Load.bits (y false) (y true) = y := by
    funext b
    cases b <;> rfl
  rw [hy] at h
  simpa only [SwapReadout.decode, Load.bell, pairCoefficient] using h

omit [DecidableEq A] in
private theorem all_pairs_resolution (x y : RoundGroup ps → Bool → Bool) :
    (∑ l : RoundGroup ps → Bool × Bool,
      ((groups ps).map (fun g => Load.bell (l g).1 (l g).2 (y g))).prod *
        ∏ g, pairCoefficient (x g) (l g)) = if y = x then 1 else 0 := by
  classical
  have groups_product (f : RoundGroup ps → ℂ) : ((groups ps).map f).prod = ∏ g, f g := by
    rw [← List.prod_toFinset _ (groups_nodup ps)]
    simp [groups]
  simp only [groups_product, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (g : RoundGroup ps) (l : Bool × Bool) =>
    Load.bell l.1 l.2 (y g) * pairCoefficient (x g) l)]
  simp only [pair_resolution, basis, Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff]

/-- The joint Bell coefficient of a physical ket, with the spectator word
left free. The sum contracts only the physical Bell ports. -/
def bellCoefficient (χ : Ket (Unused ps cut)) (labels : RoundGroup ps → Bool × Bool) :
    Ket (BellSpectator ps cut) := fun θ =>
  ∑ z : RoundGroup ps → Bool → Bool,
    (∏ g, pairCoefficient (z g) (labels g)) * χ (joinedWord ps cut z θ)

/-- Every ket on the detector's unused wires decomposes into exact Bell
components on the original pairs, with arbitrary coherent spectator kets. -/
theorem bell_spectator_expansion (χ : Ket (Unused ps cut)) :
    χ = ∑ labels : RoundGroup ps → Bool × Bool,
      bellSpectator ps cut (fun g => (labels g).1) (fun g => (labels g).2)
        (bellCoefficient ps cut χ labels) := by
  classical
  funext y
  simp only [Finset.sum_apply, bellSpectator, bellCoefficient, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, all_pairs_resolution, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact congrArg χ (joined_restrictions ps cut y).symm


/-- The loaded detector circuit realizes the Bell-component column formula
for arbitrary input on its unused wires, including entangled spectators. -/
theorem coherent_loaded_native_arbitrary_unused (x : Physical ps cut → Bool)
    (χ : Ket (Unused ps cut)) (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) χ) x =
    ∑ labels : RoundGroup ps → Bool × Bool,
      (((jobs ps cut).map fun j => localWeight ps cut j (value ps cut x)
        (labels (jobGroup ps cut j)).1 (labels (jobGroup ps cut j)).2).prod) *
      bellSpectator ps cut (fun g => (labels g).1) (fun g => (labels g).2)
        (bellCoefficient ps cut χ labels) (x ∘ Subtype.val) := by
  have expand := congrArg
    (fun η => run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) η) x)
    (bell_spectator_expansion ps cut χ)
  exact expand.trans (coherent_loaded_native_sum ps cut x (bellCoefficient ps cut χ) sel zero)

end
end DepthReduction.Efficient.ProbeSix.Placement
