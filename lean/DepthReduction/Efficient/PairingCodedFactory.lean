module

public import DepthReduction.Efficient.PairingFactoryPlacement

/-! # The coded catalyst on the widened physical pairing layout -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit NativeBank OccurrenceGraph SiteCompiler
open Catalyst SignResource
open Efficient.Factory
open Efficient.Factory.Encoded (Seed normalization)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Use the coded catalyst where its residue phase is defined. -/
def codedFactoryAmplitude : Preparation.SiteReadout.Amplitudes
  | 0 => paperAmplitude 0
  | 1 => paperAmplitude 1
  | k+2 => codedAmplitude (k+2) (normalization (k+2))

theorem codedFactoryAmplitude_shift (k : ℕ) : ShiftEigen (codedFactoryAmplitude k) := by
  cases k with
  | zero => exact paperAmplitude_shift _
  | succ k =>
    cases k with
    | zero => exact paperAmplitude_shift _
    | succ k => exact Coded.amplitude_shift_all (k+2) (by omega)

def CodedExtra : ℕ → Type
  | 0 | 1 | 2 => Empty
  | k+3 => Seed (k+2) ⊕ Coded.Work (k+2)

noncomputable instance codedExtraEq : (n : ℕ) → DecidableEq (CodedExtra n)
  | 0 | 1 | 2 => inferInstanceAs (DecidableEq Empty)
  | k+3 => inferInstanceAs (DecidableEq (Seed (k+2) ⊕ Coded.Work (k+2)))

noncomputable instance codedExtraFinite : (n : ℕ) → Fintype (CodedExtra n)
  | 0 | 1 | 2 => inferInstanceAs (Fintype Empty)
  | k+3 => inferInstanceAs (Fintype (Seed (k+2) ⊕ Coded.Work (k+2)))

noncomputable instance oldWorkEq (k : ℕ) : DecidableEq (SiteWork (k+1)) :=
  inferInstanceAs (DecidableEq (SeedBit k ⊕ Work k))

def intoExtra (k : ℕ) : (Seed (k+2) ⊕ Coded.Work (k+2)) ↪
    SiteWork (k+3) ⊕ CodedExtra (k+3) := Function.Embedding.inr

def moveExtra (k : ℕ) :
    Encoded.Site (k+2) ⊕ (SiteWork (k+3) ⊕ CodedExtra (k+3)) ≃ SitePart (k+3) ⊕ CodedExtra (k+3) :=
  (Equiv.sumAssoc _ _ _).symm

noncomputable def codedSitePrepare : (n : ℕ) → Program (SitePart n ⊕ CodedExtra n)
  | 0 => parallel (siteProgram 0) []
  | 1 => parallel (siteProgram 1) []
  | 2 => parallel (siteProgram 2) []
  | k+3 => (Coded.placedPrepare (intoExtra k)).map (Layer.rename (moveExtra k).toEmbedding)

noncomputable def codedSiteUnprepare : (n : ℕ) → Program (SitePart n ⊕ CodedExtra n)
  | 0 => parallel (unsiteProgram 0) []
  | 1 => parallel (unsiteProgram 1) []
  | 2 => parallel (unsiteProgram 2) []
  | k+3 => (Coded.placedUnprepare (intoExtra k)).map (Layer.rename (moveExtra k).toEmbedding)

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

private theorem siteFallback (n : ℕ) :
    run (parallel (siteProgram n) ([] : Program (CodedExtra n))) (basis fun _ => false) =
      tensor (tensor (signKet n) (basis fun _ => false)) (basis fun _ => false) := by
  rw [← zero_tensor, parallel_run, run_nil, siteProgram_exact, sign_scratch]

private theorem fallback_resource (n : ℕ) (h : n ≤ 2) :
    resourceKet codedFactoryAmplitude n = signKet n := by
  rw [← resourceKet_paper]
  interval_cases n <;> rfl

theorem codedSitePrepare_exact (n : ℕ) :
    run (codedSitePrepare n) (basis fun _ => false) =
      tensor (tensor (resourceKet codedFactoryAmplitude n) (basis fun _ => false))
        (basis fun _ => false) := by
  match n with
  | 0 => rw [fallback_resource 0 (by decide)]; exact siteFallback 0
  | 1 => rw [fallback_resource 1 (by decide)]; exact siteFallback 1
  | 2 => rw [fallback_resource 2 (by decide)]; exact siteFallback 2
  | k+3 =>
    rw [codedSitePrepare, ← zero_relabel (moveExtra k), rename_run,
      Coded.placed_prepare_exact (intoExtra k) (by omega), ← zero_tensor]
    unfold resourceKet codedFactoryAmplitude
    funext y
    simp only [relabel,tensor,moveExtra,Function.comp_def,mul_assoc]
    rfl

private theorem siteFallback_undo (n : ℕ) :
    run (parallel (unsiteProgram n) ([] : Program (CodedExtra n)))
      (run (parallel (siteProgram n) ([] : Program (CodedExtra n))) (basis fun _ => false)) =
      basis fun _ => false := by
  rw [← zero_tensor, parallel_run, parallel_run, run_nil, run_nil, unsiteProgram_exact]

theorem codedSiteUnprepare_exact (n : ℕ) :
    run (codedSiteUnprepare n) (run (codedSitePrepare n) (basis fun _ => false)) =
      basis fun _ => false := by
  match n with
  | 0 => exact siteFallback_undo 0
  | 1 => exact siteFallback_undo 1
  | 2 => exact siteFallback_undo 2
  | k+3 =>
    rw [codedSiteUnprepare,codedSitePrepare,←zero_relabel (moveExtra k),rename_run,rename_run,
      Coded.placed_unprepare_exact (intoExtra k)]

private theorem fallback_depth (k : ℕ) (hk : k ≤ 1) :
    depth (siteProgram (k+1)) ≤ 111 ∧ depth (unsiteProgram (k+1)) ≤ 111 := by
  have rows : Fintype.card (Rows k) ≤ 4 :=
    ((Fintype.card_subtype_le _).trans_eq (mask_card (k+1))).trans
      (Nat.pow_le_pow_right (by decide) (by omega : k+1 ≤ 2))
  have smallSeeds : Fintype.card (SeedBit k) ≤ (k+1) + (1 + 4*2) := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul
      ((Fintype.card_subtype_le _).trans rows) (by omega : k+1 ≤ 2)) _) _
  have seeds : Fintype.card (SeedBit k) ≤ 11 := by omega
  have fw : Nat.clog 2 (Fintype.card (SeedBit k)+1) ≤ 4 :=
    Nat.clog_le_of_le_pow (by omega)
  have dw : Nat.clog 2 (2^k+1) ≤ 2 := Nat.clog_le_of_le_pow (by
    have cap : 2^k ≤ 2 := Nat.pow_le_pow_right (by decide) hk
    omega)
  have b := costs_tree k
  have h : depth (prepare k) ≤ 111 := by omega
  have hu : depth (unprepare k) = depth (prepare k) := by
    rw [unprepare,prepare,ResourceEncoding.Compressed.unprepare_depth]
  constructor
  · simpa only [siteProgram,depth,List.length_map] using h
  · simpa only [unsiteProgram,depth,List.length_map] using hu.le.trans h

theorem codedSite_depth (n : ℕ) (hi : n ≤ 12) :
    depth (codedSitePrepare n) ≤ 344 ∧ depth (codedSiteUnprepare n) ≤ 350 := by
  have h (A B : Type) [DecidableEq A] [DecidableEq B] (p : Program A) :
      depth (parallel p ([] : Program B)) = depth p := by
    rw [parallel_depth, show depth ([] : Program B) = 0 from rfl, Nat.max_zero]
  match n with
  | 0 => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | 1 =>
    have s := fallback_depth 0 (by decide)
    simpa only [codedSitePrepare,codedSiteUnprepare,h] using
      And.intro (s.1.trans (by decide : 111 ≤ 344)) (s.2.trans (by decide : 111 ≤ 350))
  | 2 =>
    have s := fallback_depth 1 (by decide)
    simpa only [codedSitePrepare,codedSiteUnprepare,h] using
      And.intro (s.1.trans (by decide : 111 ≤ 344)) (s.2.trans (by decide : 111 ≤ 350))
  | k+3 =>
    have d := Coded.depth_twelve (k+2) (by omega) (by omega)
    have e := Coded.placed_depth (intoExtra k)
    constructor
    · calc
        depth (codedSitePrepare (k+3)) = depth (Coded.placedPrepare (intoExtra k)) :=
          by simp only [codedSitePrepare,depth,List.length_map]
        _ ≤ 344 := e.1.trans_le d.1
    · calc
        depth (codedSiteUnprepare (k+3)) = depth (Coded.placedUnprepare (intoExtra k)) :=
          by simp only [codedSiteUnprepare,depth,List.length_map]
        _ ≤ 350 := e.2.trans_le d.2

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

noncomputable def codedFactoryStage :
    Program (Fresh ps cut ⊕ FactoryExtra ps CodedExtra) :=
  factoryStage ps cut CodedExtra (fun v => codedSitePrepare (term ps v).length)

noncomputable def codedFactoryUnstage :
    Program (Fresh ps cut ⊕ FactoryExtra ps CodedExtra) :=
  factoryStage ps cut CodedExtra (fun v => codedSiteUnprepare (term ps v).length)

theorem codedFactoryStage_exact :
    run (codedFactoryStage ps cut) (basis fun _ => false) =
      tensor (resourceProduct ps cut codedFactoryAmplitude) (basis fun _ => false) :=
  factoryStage_exact ps cut CodedExtra codedFactoryAmplitude _ (fun v =>
    codedSitePrepare_exact (term ps v).length)

theorem codedFactoryStage_depth (h : ∀ v : Site ps, (term ps v).length ≤ 12) :
    depth (codedFactoryStage ps cut) ≤ 344 ∧ depth (codedFactoryUnstage ps cut) ≤ 350 :=
  ⟨factoryStage_depth ps cut CodedExtra _ _ (fun v => (codedSite_depth _ (h v)).1),
    factoryStage_depth ps cut CodedExtra _ _ (fun v => (codedSite_depth _ (h v)).2)⟩

theorem codedFactoryStage_undo :
    run (codedFactoryUnstage ps cut) (run (codedFactoryStage ps cut) (basis fun _ => false)) =
      basis fun _ => false :=
  factoryStage_undo ps cut CodedExtra _ _ (fun v => codedSiteUnprepare_exact (term ps v).length)

end
end DepthReduction.Pairing.RoundLayout
