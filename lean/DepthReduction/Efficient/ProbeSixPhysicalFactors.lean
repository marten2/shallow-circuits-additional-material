module

public import DepthReduction.Efficient.ProbeSixSyntheticRecords
public import DepthReduction.Efficient.ProbeSixLeftBranch
public import DepthReduction.Efficient.ProbeSixRoundProduct

/-! # Factors of an occupied column of the physical six-qubit resource -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Bank Circuit NativeBank Pairing RoundLayout OccurrenceGraph SiteCompiler FamilyPreparation
open Preparation.SiteReadout
open Preparation.SlotSupport (coefficient)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

/-- The sampled mask positions are the physical, already reflected
positions. The amplitude evaluates the unreflected catalyst at their
inverse image under the very same occupied Bell control. -/
theorem reflected_tuple_entry (κ : Amplitudes) (u : SignTuple (k+1)) :
    resourceEntry κ (k+1) u.1 u.2 = Slots.scale^(k+1) * κ k (Factory.siteReflect u.1 u.2) :=
  Factory.siteState_one_hot (κ k) u.1 u.2

/-- The signed offset may move between the mask positions and the occupied
Bell control before the downstream Bell bra is evaluated. -/
theorem reflected_tuple_offset (κ : Amplitudes) (a b : Left.Data (k+1)) (q : Left.Locations (k+1)) :
    resourceEntry κ (k+1) (Catalyst.SignResource.flipWord a b) q =
      resourceEntry κ (k+1) a (Factory.siteReflect b q) :=
  Factory.siteState_flip (κ k) a b q

theorem sampled_numbered_input (t : SignTuples ps) :
    numberedMaskInput ps cut (tupleMaskInput ps t) (basis (fun w => placedSampleWord ps cut t w.val.val)) =
      basis (placedSampleWord ps cut t ∘ Subtype.val) :=
  numbered_mask_input_basis ps cut _ _ (sample_mask_hot ps cut t)

private theorem relabel_basis_word {U V : Type} (e : U ≃ V) (x : V → Bool) :
    relabel e (basis (x ∘ e)) = basis x := by
  funext y
  have eq : y ∘ e = x ∘ e ↔ y = x :=
    ⟨fun h => funext fun v => by simpa using congrFun h (e.symm v), fun h => h ▸ rfl⟩
  simp only [relabel, basis, eq]

/-- The certified reflected placement sends an occupied tuple column to the
same computational word used by the numbered masks. The additional factory
register is blank. -/
theorem reflected_sample_basis (t : SignTuples ps) :
    reflectedState ps cut (tensor (basis (sampleWord ps cut (tupleSamples ps t))) (basis fun _ => false)) =
      basis (Sum.elim (placedSampleWord ps cut t) (fun _ => false) : FactoryProbe ps cut → Bool) := by
  let sample := sampleWord ps cut (tupleSamples ps t)
  let placed : FactoryProbe ps cut → Bool := Sum.elim (placedSampleWord ps cut t) (fun _ => false)
  have word : Sum.elim (Sum.elim sample (fun _ => false)) (fun _ => false) =
      placed ∘ reflectedLayout ps cut := by
    funext w
    rcases w with (w|w)|⟨w,unused⟩
    · change sample w = placedSampleWord ps cut t (oldWire ps cut w)
      exact ((oldWire ps cut).injective.extend_apply ..).symm
    · rfl
    · rcases w with w|w
      · change false = placedSampleWord ps cut t w
        have free : w ∉ Set.range (oldWire ps cut) := by
          rintro ⟨a,hit⟩
          exact unused ⟨.inl a,congrArg Sum.inl hit⟩
        exact (Function.extend_apply' (f := oldWire ps cut) sample (fun _ => false) w free).symm
      · exact (unused ⟨.inr w,rfl⟩).elim
  change reflectedState ps cut (tensor (basis sample) (basis fun _ => false)) = basis placed
  rw [reflectedState, ← tensor_basis sample, ← tensor_basis, word, relabel_basis_word]

private theorem clean_basis_word {W S : Type} [Fintype S] (x : W → Bool) :
    cleanInput (basis x) = basis (Sum.elim x (fun _ : S => false)) := by
  funext y
  have eq : y = Sum.elim x (fun _ : S => false) ↔
      y ∘ Sum.inl = x ∧ ∀ w : S, y (.inr w) = false := by
    constructor
    · rintro rfl
      exact ⟨rfl,fun _ => rfl⟩
    · rintro ⟨left,right⟩
      funext w
      cases w with
      | inl w => exact congrFun left w
      | inr w => exact right w
  simp only [cleanInput, basis, eq]
  by_cases h : ∀ w : S, y (.inr w) = false <;> simp [h]

private theorem blank_cold (x : Physical ps cut → Bool)
    (blank : ∀ j p, x (embed ps cut ⟨j,p⟩) = false) :
    cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
      (basis (x ∘ Subtype.val)) = basis x := by
  have local_zero (j : RoundJob ps cut) :
      localCold ps cut (fun _ => false) j false false =
        basis (fun p => x (embed ps cut ⟨j,p⟩)) := by
    rw [localCold, ← tensor_basis, clean_basis_word]
    apply congrArg basis
    funext p
    rw [blank]
    rcases p with (p|p)|p
    · rfl
    · simp [eigenWord]
    · rfl
  rw [cold, funext local_zero, product_basis _ (fun z => x (embed ps cut z)), ← tensor_basis]
  have word : Sum.elim ((fun z => x (embed ps cut z)) ∘ index (Local ps cut) (jobs ps cut))
      (x ∘ Subtype.val) = x ∘ layout ps cut := by
    funext p
    cases p <;> rfl
  rw [word, relabel_basis_word]

private theorem sample_away (t : SignTuples ps) (w : Physical ps cut)
    (away : w ∉ Set.range (fun u : Choi ps => oldWire ps cut (choiAddress ps cut u))) :
    placedSampleWord ps cut t w = false := by
  unfold placedSampleWord
  by_cases h : w ∈ Set.range (oldWire ps cut)
  · obtain ⟨a,rfl⟩ := h
    rw [(oldWire ps cut).injective.extend_apply]
    apply sample_else
    rintro ⟨u,rfl⟩
    exact away ⟨u,rfl⟩
  · exact Function.extend_apply' _ _ _ h

/-- An occupied reflected Choi column starts each native detector in its
blank basis word, including its private selector copies. -/
theorem sampled_detector_blank (t : SignTuples ps) (j : RoundJob ps cut) (p : Local ps cut j) :
    placedSampleWord ps cut t (embed ps cut ⟨j,p⟩) = false := by
  apply sample_away
  rintro ⟨⟨v,u⟩,hit⟩
  rcases p with (p|p)|p
  · rw [embed_selector] at hit
    cases hit
  · exact factory_choi_ne_port ps cut v u j p (congrArg Sum.inl hit)
  · rw [embed_work] at hit
    cases hit

/-- Evaluate the actual occupied input word with synthetic selector copies;
the only remaining indicator tests the unchanged spectator coordinates. -/
theorem sampled_completed_readout (t : SignTuples ps) (x : Physical ps cut → Bool) (clean : ScratchZero ps cut x) :
    run (numberedPairingReadout ps cut) (cleanInput (basis (placedSampleWord ps cut t)))
      (completeNumberedOutput ps cut x) =
    numberedMaskBranch ps cut (value ps cut x) (tupleMaskInput ps t) *
      basis (fun w : OutsideMasks ps cut => placedSampleWord ps cut t w.val.val) (fun w => x w.val.val) := by
  have column := numbered_pairing_readout_on_completed ps cut (tupleMaskInput ps t)
    (basis fun w => placedSampleWord ps cut t w.val.val) x clean
  rw [sampled_numbered_input, blank_cold ps cut _ (sampled_detector_blank ps cut t)] at column
  exact column

theorem slot_coefficient_walsh (a d : Left.Data n) :
    coefficient a d = OrderedData.walsh a d :=
  by simp [Preparation.SlotSupport.coefficient, OrderedData.walsh, Seed.Native.Spatial.walsh,
    Seed.Native.character, Finset.prod_mul_distrib]

/-- The completed detector output and the adaptive left spectator columns
give exactly the occurrence-indexed measured matrix. The scalar on any
untouched spectator ket is retained. -/
theorem completed_occurrence_factors (t : SignTuples ps) (v out : Wire → Bool) (x : Physical ps cut → Bool)
    (clean : ScratchZero ps cut x) (φ : Ket (OutsideMasks ps cut)) :
    (∏ b : PairIndex ps, ∏ i : Fin (leftSites ps b).length,
        let j : NumberedLeft ps := ⟨b,i⟩
        leftDetectorRow ps cut j v out
          (fun p => placedSampleWord ps cut t (leftSpectator ps cut j p).val.val)) *
      ((∏ r : NumberedReceiver ps, coefficient (receiverTuple ps t r).1
          (receiverReadout ps cut r (value ps cut x)).exit) *
        run (numberedPairingReadout ps cut)
          (cleanInput (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
            (numberedMaskInput ps cut (tupleMaskInput ps t) φ))) (completeNumberedOutput ps cut x)) =
      (∏ o : Site ps, occurrenceMatrix ps cut v out (value ps cut x) o (t o).1 (t o).2) *
        φ (fun w => x w.val.val) := by
  rw [numbered_pairing_readout_on_completed ps cut _ φ x clean]
  let left : ℂ := ∏ b : PairIndex ps, ∏ i : Fin (leftSites ps b).length,
    let j : NumberedLeft ps := ⟨b,i⟩
    leftDetectorRow ps cut j v out (fun p => placedSampleWord ps cut t (leftSpectator ps cut j p).val.val)
  let exits : ℂ := ∏ r : NumberedReceiver ps, coefficient (receiverTuple ps t r).1
    (receiverReadout ps cut r (value ps cut x)).exit
  let right := numberedMaskBranch ps cut (value ps cut x) (tupleMaskInput ps t)
  let measured : ℂ := ∏ b : PairIndex ps, ∏ i : Fin (leftSites ps b).length,
    let q : BlockSite ps := ⟨b,.inl i⟩
    let u := localTuple ps t q
    Left.measuredColumn (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (bothUnique ps cut b) i v out u.1 u.2
  change left * (exits * (right * φ (fun w => x w.val.val))) = _
  have left_eq : left = measured := by
    apply Finset.prod_congr rfl
    intro b _
    apply Finset.prod_congr rfl
    intro i _
    exact placed_left_column ps cut t ⟨b,i⟩ v out
  rw [left_eq, ← mul_assoc exits, ← mul_assoc measured]
  exact congrArg (· * φ (fun w => x w.val.val)) (round_tuple_columns ps cut v out (value ps cut x) t)

end
end DepthReduction.Efficient.ProbeSix.Placement
