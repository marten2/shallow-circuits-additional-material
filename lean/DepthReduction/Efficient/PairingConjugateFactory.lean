module

public import DepthReduction.Efficient.PairingFastFactory
public import DepthReduction.Efficient.ConjugateFactoryPlaced
public import DepthReduction.Efficient.FactoryDecoderLastClock
public import DepthReduction.Efficient.SmallPaperPlaced

/-! # Conjugate resource cleanup on a physical pairing layout -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit NativeBank OccurrenceGraph SiteCompiler
open Catalyst SignResource SiteCompiler
open Efficient.Factory
open Efficient.Factory.Encoded (normalization)
open Efficient.Factory.Schedule.Rows.CodedPlacement (Seed)
open Efficient.Factory.Schedule.Rows (codedPhases)
open Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases
  (NegativeWork negativePhases negative_exact positive_exact decoderOverlapPrepare decoder_overlap_prepare_run
    early_decoder_prepare_run compact_prepare_run decoder_overlap_prepare_depth subset_height)
open Pairing.PreparationUndo (reverse reverse_of_conj reverse_depth conjKet conjKet_basis conjKet_tensor)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

abbrev SmallExtra (k : ℕ) := SmallPaper.Seed k ⊕ SmallPaper.Work (SmallPaper.paperCoordinates k)

/-- The preparer and conjugate cleanup share a seed and use their own phase work. -/
def ConjugateExtra : ℕ → Type
  | 0 => Empty
  | 1 => SmallExtra 0
  | 2 => SmallExtra 1
  | k+3 => Seed (k+3) ⊕ (Schedule.Rows.CodedPlacement.Work (k+3) ⊕ NegativeWork (k+3))

local instance conjugateSiteSeedEq (n : ℕ) : DecidableEq (Seed n) := FastDecoder.seedEq n
local instance conjugateChoiEq (k : ℕ) : DecidableEq (ChoiBits (k+3)) := FastDecoder.siteEq (k+3)

noncomputable instance conjugateExtraEq : (n : ℕ) → DecidableEq (ConjugateExtra n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | 1 => inferInstanceAs (DecidableEq (SmallExtra 0))
  | 2 => inferInstanceAs (DecidableEq (SmallExtra 1))
  | k+3 => inferInstanceAs (DecidableEq (Seed (k+3) ⊕ (Schedule.Rows.CodedPlacement.Work (k+3) ⊕ NegativeWork (k+3))))

noncomputable instance conjugateExtraFinite : (n : ℕ) → Fintype (ConjugateExtra n)
  | 0 => inferInstanceAs (Fintype Empty)
  | 1 => inferInstanceAs (Fintype (SmallExtra 0))
  | 2 => inferInstanceAs (Fintype (SmallExtra 1))
  | k+3 => inferInstanceAs (Fintype (Seed (k+3) ⊕ (Schedule.Rows.CodedPlacement.Work (k+3) ⊕ NegativeWork (k+3))))

def positiveInto (k : ℕ) :
    (Seed (k+3) ⊕ Schedule.Rows.CodedPlacement.Work (k+3)) ↪ SiteWork (k+3) ⊕ ConjugateExtra (k+3) :=
  ((Function.Embedding.refl (Seed (k+3))).sumMap Function.Embedding.inl).trans Function.Embedding.inr

def negativeInto (k : ℕ) :
    (Seed (k+3) ⊕ NegativeWork (k+3)) ↪ SiteWork (k+3) ⊕ ConjugateExtra (k+3) :=
  ((Function.Embedding.refl (Seed (k+3))).sumMap Function.Embedding.inr).trans Function.Embedding.inr

def moveConjugate (k : ℕ) :
    ChoiBits (k+3) ⊕ (SiteWork (k+3) ⊕ ConjugateExtra (k+3)) ≃ SitePart (k+3) ⊕ ConjugateExtra (k+3) :=
  (Equiv.sumAssoc _ _ _).symm

def smallInto (k : ℕ) : SmallExtra k ↪ SiteWork (k+1) ⊕ SmallExtra k := Function.Embedding.inr

def moveSmall (k : ℕ) :
    ChoiBits (k+1) ⊕ (SiteWork (k+1) ⊕ SmallExtra k) ≃ SitePart (k+1) ⊕ SmallExtra k :=
  (Equiv.sumAssoc _ _ _).symm

def smallPrepare (k : ℕ) : Program (SitePart (k+1) ⊕ SmallExtra k) :=
  letI : DecidableEq (ChoiBits (k+1)) := SignResource.physicalEq k
  (SmallPaper.placedPrepare (smallInto k)).map (Layer.rename (moveSmall k).toEmbedding)

def smallUnprepare (k : ℕ) : Program (SitePart (k+1) ⊕ SmallExtra k) :=
  letI : DecidableEq (ChoiBits (k+1)) := SignResource.physicalEq k
  (SmallPaper.placedUnprepare (smallInto k)).map (Layer.rename (moveSmall k).toEmbedding)

def conjugateSitePrepare : (n : ℕ) → Program (SitePart n ⊕ ConjugateExtra n)
  | 0 => fastSitePrepare 0
  | 1 => smallPrepare 0
  | 2 => smallPrepare 1
  | k+3 => (Placement.program (positiveInto k) (decoderOverlapPrepare (k+3) (codedPhases (k+3)))).map
      (Layer.rename (moveConjugate k).toEmbedding)

def compactClear (k : ℕ) : Program (ChoiBits (k+3) ⊕ (SiteWork (k+3) ⊕ ConjugateExtra (k+3))) :=
  reverse (Placement.program (negativeInto k) (decoderOverlapPrepare (k+3) (negativePhases (k+3))))

def conjugateSiteUnprepare : (n : ℕ) → Program (SitePart n ⊕ ConjugateExtra n)
  | 0 => fastSiteUnprepare 0
  | 1 => smallUnprepare 0
  | 2 => smallUnprepare 1
  | k+3 => (compactClear k).map (Layer.rename (moveConjugate k).toEmbedding)

private theorem zero_tensor {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  have e : Sum.elim (fun _ : A => false) (fun _ : B => false) = (fun _ => false) := by
    funext i
    cases i <;> rfl
  simpa only [e] using (tensor_basis (fun _ : A => false) (fun _ : B => false)).symm

private theorem zero_relabel {A B : Type} (e : A ≃ B) :
    relabel e (basis (fun _ : A => false)) = basis (fun _ : B => false) := by
  classical
  funext x
  have test : (x ∘ e = fun _ => false) ↔ x = fun _ => false :=
    ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i),fun h => h ▸ rfl⟩
  simp [relabel, basis, test]

private theorem smallPrepare_exact (k : ℕ) :
    run (smallPrepare k) (basis fun _ => false) =
      tensor (tensor (SignResource.state k) (basis fun _ => false)) (basis fun _ => false) := by
  let _ : DecidableEq (ChoiBits (k+1)) := SignResource.physicalEq k
  rw [smallPrepare,←zero_relabel (moveSmall k),rename_run]
  apply (congrArg (relabel (moveSmall k)) (SmallPaper.placed_prepare_exact (smallInto k))).trans
  rw [←zero_tensor]
  funext y
  simp only [relabel,tensor,moveSmall,Function.comp_def,Equiv.sumAssoc_symm_apply_inl,
    Equiv.sumAssoc_symm_apply_inr_inl,Equiv.sumAssoc_symm_apply_inr_inr,mul_assoc]

private theorem smallUnprepare_exact (k : ℕ) :
    run (smallUnprepare k) (run (smallPrepare k) (basis fun _ => false)) = basis fun _ => false := by
  let _ : DecidableEq (ChoiBits (k+1)) := SignResource.physicalEq k
  rw [smallUnprepare,smallPrepare,←zero_relabel (moveSmall k),rename_run,rename_run]
  exact congrArg (relabel (moveSmall k)) (SmallPaper.placed_unprepare_exact (smallInto k))

private theorem smallDepth (k : ℕ) (hk : k ≤ 1) :
    depth (smallPrepare k) ≤ 39 ∧ depth (smallUnprepare k) ≤ 39 := by
  constructor
  · have h : depth (smallPrepare k) = depth (SmallPaper.placedPrepare (smallInto k)) := by
      simp only [smallPrepare,depth,List.length_map]
    exact h.trans_le (SmallPaper.placed_depth (smallInto k) hk).1
  · have h : depth (smallUnprepare k) = depth (SmallPaper.placedUnprepare (smallInto k)) := by
      simp only [smallUnprepare,depth,List.length_map]
    exact h.trans_le (SmallPaper.placed_depth (smallInto k) hk).2

theorem conjugateSitePrepare_exact (n : ℕ) :
    run (conjugateSitePrepare n) (basis fun _ => false) =
      tensor (tensor (resourceKet codedFactoryAmplitude n) (basis fun _ => false))
        (basis fun _ => false) := by
  match n with
  | 0 => exact fastSitePrepare_exact 0
  | 1 => simpa only [conjugateSitePrepare,ConjugateExtra,resourceKet,codedFactoryAmplitude,paper_siteState] using smallPrepare_exact 0
  | 2 => simpa only [conjugateSitePrepare,ConjugateExtra,resourceKet,codedFactoryAmplitude,paper_siteState] using smallPrepare_exact 1
  | k+3 =>
    let state := Efficient.Factory.siteState (codedAmplitude (k+2) (normalization (k+2)))
    have h : run (Placement.program (positiveInto k) (decoderOverlapPrepare (k+3) (codedPhases (k+3))))
        (basis fun _ => false) = tensor state (basis fun _ => false) :=
      Placement.prepare_exact (positiveInto k) (decoderOverlapPrepare (k+3) (codedPhases (k+3))) state (by rw [decoder_overlap_prepare_run, early_decoder_prepare_run, compact_prepare_run]; exact positive_exact (k+2) (by omega))
    rw [conjugateSitePrepare,← zero_relabel (moveConjugate k),rename_run]
    apply (congrArg (relabel (moveConjugate k)) h).trans
    rw [← zero_tensor]
    unfold state resourceKet codedFactoryAmplitude
    funext y
    simp only [relabel,tensor,moveConjugate,Function.comp_def,Equiv.sumAssoc_symm_apply_inl,
      Equiv.sumAssoc_symm_apply_inr_inl,Equiv.sumAssoc_symm_apply_inr_inr,mul_assoc]
    rfl

theorem conjugateSiteUnprepare_exact (n : ℕ) :
    run (conjugateSiteUnprepare n) (run (conjugateSitePrepare n) (basis fun _ => false)) =
      basis fun _ => false := by
  match n with
  | 0 => exact fastSiteUnprepare_exact 0
  | 1 => exact smallUnprepare_exact 0
  | 2 => exact smallUnprepare_exact 1
  | k+3 =>
    let X := SiteWork (k+3) ⊕ ConjugateExtra (k+3)
    let ψ := Efficient.Factory.siteState (codedAmplitude (k+2) (normalization (k+2)))
    have hp : run (Placement.program (positiveInto k) (decoderOverlapPrepare (k+3) (codedPhases (k+3))))
        (basis fun _ => false) = tensor ψ (basis (fun _ : X => false)) :=
      Placement.prepare_exact (positiveInto k) (decoderOverlapPrepare (k+3) (codedPhases (k+3))) ψ
        (by rw [decoder_overlap_prepare_run, early_decoder_prepare_run, compact_prepare_run]; exact positive_exact (k+2) (by omega))
    have hn : run (Placement.program (negativeInto k) (decoderOverlapPrepare (k+3) (negativePhases (k+3)))) (basis fun _ => false) =
        conjKet (tensor ψ (basis (fun _ : X => false))) := by
      rw [conjKet_tensor,conjKet_basis]
      exact Placement.prepare_exact (negativeInto k) (decoderOverlapPrepare (k+3) (negativePhases (k+3))) (conjKet ψ) (by rw [decoder_overlap_prepare_run, early_decoder_prepare_run, compact_prepare_run]; exact negative_exact (k+2) (by omega))
    rw [conjugateSiteUnprepare,conjugateSitePrepare,← zero_relabel (moveConjugate k),rename_run,rename_run]
    apply congrArg (relabel (moveConjugate k))
    have clear : run (compactClear k) (tensor ψ (basis (fun _ : X => false))) =
        basis fun _ => false := by
      exact (reverse_of_conj _ _ _ hn).trans (conjKet_basis _)
    exact (congrArg (run (compactClear k)) hp).trans clear

theorem conjugateSiteDecoderOverlapDepth_large (k : ℕ) (hi : k+3 ≤ 12) :
    depth (conjugateSitePrepare (k+3)) ≤ 56 ∧ depth (conjugateSiteUnprepare (k+3)) ≤ 56 := by
  have height := Schedule.Rows.CodedPlacement.coded_height_twelve (k+3) (by omega) hi
  have hp := decoder_overlap_prepare_depth (k+3) (codedPhases (k+3)) height
  have hu := decoder_overlap_prepare_depth (k+3) (negativePhases (k+3)) (subset_height _ _ height)
  constructor
  · calc
      depth (conjugateSitePrepare (k+3)) =
          depth (Placement.program (positiveInto k) (decoderOverlapPrepare (k+3) (codedPhases (k+3)))) := by
        simp only [conjugateSitePrepare,depth,List.length_map]
      _ ≤ _ := (Placement.program_depth (positiveInto k) _).trans_le hp
  · calc
      depth (conjugateSiteUnprepare (k+3)) = depth (compactClear k) := by
        simp only [conjugateSiteUnprepare,depth,List.length_map]
      _ ≤ _ := by
        rw [compactClear,reverse_depth,Placement.program_depth]
        exact hu

theorem conjugateSiteDecoderOverlapDepth (n : ℕ) (hi : n ≤ 12) :
    depth (conjugateSitePrepare n) ≤ 56 ∧ depth (conjugateSiteUnprepare n) ≤ 56 := by
  match n with
  | 0 => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | 1 =>
    have h := smallDepth 0 (by decide)
    exact ⟨h.1.trans (by decide : 39 ≤ 56),h.2.trans (by decide : 39 ≤ 56)⟩
  | 2 =>
    have h := smallDepth 1 (by decide)
    exact ⟨h.1.trans (by decide : 39 ≤ 56),h.2.trans (by decide : 39 ≤ 56)⟩
  | k+3 => exact conjugateSiteDecoderOverlapDepth_large k hi

theorem conjugateSiteFusedDecoderDepth_large (k : ℕ) (hi : k+3 ≤ 12) :
    depth (conjugateSitePrepare (k+3)) ≤ 57 ∧ depth (conjugateSiteUnprepare (k+3)) ≤ 57 :=
  let h := conjugateSiteDecoderOverlapDepth_large k hi
  ⟨h.1.trans (by decide),h.2.trans (by decide)⟩

theorem conjugateSiteFusedDecoderDepth (n : ℕ) (hi : n ≤ 12) :
    depth (conjugateSitePrepare n) ≤ 57 ∧ depth (conjugateSiteUnprepare n) ≤ 57 :=
  let h := conjugateSiteDecoderOverlapDepth n hi
  ⟨h.1.trans (by decide),h.2.trans (by decide)⟩

theorem conjugateSiteEarlyDecoderDepth_large (k : ℕ) (hi : k+3 ≤ 12) :
    depth (conjugateSitePrepare (k+3)) ≤ 58 ∧ depth (conjugateSiteUnprepare (k+3)) ≤ 58 :=
  let h := conjugateSiteFusedDecoderDepth_large k hi
  ⟨h.1.trans (by decide),h.2.trans (by decide)⟩

theorem conjugateSiteEarlyDecoderDepth (n : ℕ) (hi : n ≤ 12) :
    depth (conjugateSitePrepare n) ≤ 58 ∧ depth (conjugateSiteUnprepare n) ≤ 58 :=
  let h := conjugateSiteFusedDecoderDepth n hi
  ⟨h.1.trans (by decide),h.2.trans (by decide)⟩

theorem conjugateSiteCompactDepth_large (k : ℕ) (hi : k+3 ≤ 12) :
    depth (conjugateSitePrepare (k+3)) ≤ 59 ∧ depth (conjugateSiteUnprepare (k+3)) ≤ 59 :=
  let h := conjugateSiteEarlyDecoderDepth_large k hi
  ⟨h.1.trans (by decide),h.2.trans (by decide)⟩

theorem conjugateSiteCompactDepth (n : ℕ) (hi : n ≤ 12) :
    depth (conjugateSitePrepare n) ≤ 59 ∧ depth (conjugateSiteUnprepare n) ≤ 59 :=
  let h := conjugateSiteEarlyDecoderDepth n hi
  ⟨h.1.trans (by decide),h.2.trans (by decide)⟩

theorem conjugateSiteDepth_large (k : ℕ) (hi : k+3 ≤ 12) :
    depth (conjugateSitePrepare (k+3)) ≤ 64 ∧ depth (conjugateSiteUnprepare (k+3)) ≤ 63 :=
  let h := conjugateSiteEarlyDecoderDepth_large k hi
  ⟨h.1.trans (by decide),h.2.trans (by decide)⟩

theorem conjugateSiteFusedDepth (n : ℕ) (hi : n ≤ 12) :
    depth (conjugateSitePrepare n) ≤ 63 ∧ depth (conjugateSiteUnprepare n) ≤ 63 :=
  let h := conjugateSiteCompactDepth n hi
  ⟨h.1.trans (by decide),h.2.trans (by decide)⟩

theorem conjugateSiteDepth (n : ℕ) (hi : n ≤ 12) :
    depth (conjugateSitePrepare n) ≤ 64 ∧ depth (conjugateSiteUnprepare n) ≤ 63 :=
  ⟨(conjugateSiteFusedDepth n hi).1.trans (by decide), (conjugateSiteFusedDepth n hi).2⟩

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

noncomputable def conjugateFactoryStage :
    Program (Fresh ps cut ⊕ FactoryExtra ps ConjugateExtra) :=
  factoryStage ps cut ConjugateExtra (fun v => conjugateSitePrepare (term ps v).length)

noncomputable def conjugateFactoryUnstage :
    Program (Fresh ps cut ⊕ FactoryExtra ps ConjugateExtra) :=
  factoryStage ps cut ConjugateExtra (fun v => conjugateSiteUnprepare (term ps v).length)

theorem conjugateFactoryStage_exact :
    run (conjugateFactoryStage ps cut) (basis fun _ => false) =
      tensor (resourceProduct ps cut codedFactoryAmplitude) (basis fun _ => false) :=
  factoryStage_exact ps cut ConjugateExtra codedFactoryAmplitude _ (fun v =>
    conjugateSitePrepare_exact (term ps v).length)

theorem conjugateFactoryStage_decoder_overlap_depth (h : ∀ v : Site ps, (term ps v).length ≤ 12) :
    depth (conjugateFactoryStage ps cut) ≤ 56 ∧ depth (conjugateFactoryUnstage ps cut) ≤ 56 :=
  ⟨factoryStage_depth ps cut ConjugateExtra _ _ (fun v => (conjugateSiteDecoderOverlapDepth _ (h v)).1),
    factoryStage_depth ps cut ConjugateExtra _ _ (fun v => (conjugateSiteDecoderOverlapDepth _ (h v)).2)⟩

theorem conjugateFactoryStage_fused_decoder_depth (h : ∀ v : Site ps, (term ps v).length ≤ 12) :
    depth (conjugateFactoryStage ps cut) ≤ 57 ∧ depth (conjugateFactoryUnstage ps cut) ≤ 57 :=
  let d := conjugateFactoryStage_decoder_overlap_depth ps cut h
  ⟨d.1.trans (by decide), d.2.trans (by decide)⟩

theorem conjugateFactoryStage_early_decoder_depth (h : ∀ v : Site ps, (term ps v).length ≤ 12) :
    depth (conjugateFactoryStage ps cut) ≤ 58 ∧ depth (conjugateFactoryUnstage ps cut) ≤ 58 :=
  let d := conjugateFactoryStage_fused_decoder_depth ps cut h
  ⟨d.1.trans (by decide), d.2.trans (by decide)⟩

theorem conjugateFactoryStage_compact_depth (h : ∀ v : Site ps, (term ps v).length ≤ 12) :
    depth (conjugateFactoryStage ps cut) ≤ 59 ∧ depth (conjugateFactoryUnstage ps cut) ≤ 59 :=
  ⟨factoryStage_depth ps cut ConjugateExtra _ _ (fun v => (conjugateSiteCompactDepth _ (h v)).1),
    factoryStage_depth ps cut ConjugateExtra _ _ (fun v => (conjugateSiteCompactDepth _ (h v)).2)⟩

theorem conjugateFactoryStage_fused_depth (h : ∀ v : Site ps, (term ps v).length ≤ 12) :
    depth (conjugateFactoryStage ps cut) ≤ 63 ∧ depth (conjugateFactoryUnstage ps cut) ≤ 63 :=
  ⟨factoryStage_depth ps cut ConjugateExtra _ _ (fun v => (conjugateSiteFusedDepth _ (h v)).1),
    factoryStage_depth ps cut ConjugateExtra _ _ (fun v => (conjugateSiteFusedDepth _ (h v)).2)⟩

theorem conjugateFactoryStage_depth (h : ∀ v : Site ps, (term ps v).length ≤ 12) :
    depth (conjugateFactoryStage ps cut) ≤ 64 ∧ depth (conjugateFactoryUnstage ps cut) ≤ 63 :=
  ⟨(conjugateFactoryStage_fused_depth ps cut h).1.trans (by decide),
    (conjugateFactoryStage_fused_depth ps cut h).2⟩

theorem conjugateFactoryStage_undo :
    run (conjugateFactoryUnstage ps cut) (run (conjugateFactoryStage ps cut) (basis fun _ => false)) =
      basis fun _ => false :=
  factoryStage_undo ps cut ConjugateExtra _ _ (fun v => conjugateSiteUnprepare_exact (term ps v).length)

end
end DepthReduction.Pairing.RoundLayout
