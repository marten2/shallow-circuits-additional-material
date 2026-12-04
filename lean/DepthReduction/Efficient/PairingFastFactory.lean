module

public import DepthReduction.Efficient.PairingCodedFactory
public import DepthReduction.Efficient.FastRowFactoryExact
public import DepthReduction.Efficient.FastRowFactoryInverse

/-! # Fast residue factories on a physical pairing layout -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit NativeBank OccurrenceGraph SiteCompiler
open Catalyst SignResource SiteCompiler
open Efficient.Factory
open Efficient.Factory.Encoded (Seed normalization)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Seed and row work allocated to the faster residue factory. -/
def FastExtra : ℕ → Type
  | 0 | 1 | 2 => Empty
  | k+3 => Schedule.Rows.CodedPlacement.Seed (k+3) ⊕ Schedule.Rows.CodedPlacement.Work (k+3)

local instance (n : ℕ) : DecidableEq (Schedule.Rows.CodedPlacement.Seed n) := FastDecoder.seedEq n

local instance fastChoiEq (k : ℕ) : DecidableEq (ChoiBits (k+3)) := FastDecoder.siteEq (k+3)

noncomputable instance fastExtraEq : (n : ℕ) → DecidableEq (FastExtra n)
  | 0 | 1 | 2 => inferInstanceAs (DecidableEq Empty)
  | k+3 => inferInstanceAs (DecidableEq (Schedule.Rows.CodedPlacement.Seed (k+3) ⊕ Schedule.Rows.CodedPlacement.Work (k+3)))

noncomputable instance fastExtraFinite : (n : ℕ) → Fintype (FastExtra n)
  | 0 | 1 | 2 => inferInstanceAs (Fintype Empty)
  | k+3 => inferInstanceAs (Fintype (Schedule.Rows.CodedPlacement.Seed (k+3) ⊕ Schedule.Rows.CodedPlacement.Work (k+3)))

def intoFast (k : ℕ) :
    (Schedule.Rows.CodedPlacement.Seed (k+3) ⊕ Schedule.Rows.CodedPlacement.Work (k+3)) ↪
      SiteWork (k+3) ⊕ FastExtra (k+3) :=
  Function.Embedding.inr

def moveFast (k : ℕ) :
    ChoiBits (k+3) ⊕ (SiteWork (k+3) ⊕ FastExtra (k+3)) ≃ SitePart (k+3) ⊕ FastExtra (k+3) :=
  (Equiv.sumAssoc _ _ _).symm

noncomputable def fastSitePrepare : (n : ℕ) → Program (SitePart n ⊕ FastExtra n)
  | 0 => codedSitePrepare 0
  | 1 => codedSitePrepare 1
  | 2 => codedSitePrepare 2
  | k+3 => (Placement.program (intoFast k) (Schedule.Rows.CodedPlacement.prepare (k+3))).map
      (Layer.rename (moveFast k).toEmbedding)

noncomputable def fastSiteUnprepare : (n : ℕ) → Program (SitePart n ⊕ FastExtra n)
  | 0 => codedSiteUnprepare 0
  | 1 => codedSiteUnprepare 1
  | 2 => codedSiteUnprepare 2
  | k+3 => (Placement.program (intoFast k) (Schedule.Rows.CodedPlacement.compactUnprepare (k+3))).map
      (Layer.rename (moveFast k).toEmbedding)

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

theorem fastSitePrepare_exact (n : ℕ) :
    run (fastSitePrepare n) (basis fun _ => false) =
      tensor (tensor (resourceKet codedFactoryAmplitude n) (basis fun _ => false))
        (basis fun _ => false) := by
  match n with
  | 0 => exact codedSitePrepare_exact 0
  | 1 => exact codedSitePrepare_exact 1
  | 2 => exact codedSitePrepare_exact 2
  | k+3 =>
    let state := Efficient.Factory.siteState (codedAmplitude (k+2) (normalization (k+2)))
    have h : run (Placement.program (intoFast k) (Schedule.Rows.CodedPlacement.prepare (k+3)))
        (basis fun _ => false) = tensor state (basis fun _ => false) :=
      Placement.prepare_exact (intoFast k) (Schedule.Rows.CodedPlacement.prepare (k+3)) state (Schedule.Rows.CodedPlacement.prepare_resource (k+2) (by omega))
    rw [fastSitePrepare,← zero_relabel (moveFast k),rename_run]
    apply (congrArg (relabel (moveFast k)) h).trans
    rw [← zero_tensor]
    unfold state resourceKet codedFactoryAmplitude
    funext y
    simp only [relabel,tensor,moveFast,Function.comp_def,Equiv.sumAssoc_symm_apply_inl,
      Equiv.sumAssoc_symm_apply_inr_inl,Equiv.sumAssoc_symm_apply_inr_inr,mul_assoc]
    rfl

theorem fastSiteUnprepare_exact (n : ℕ) :
    run (fastSiteUnprepare n) (run (fastSitePrepare n) (basis fun _ => false)) =
      basis fun _ => false := by
  match n with
  | 0 => exact codedSiteUnprepare_exact 0
  | 1 => exact codedSiteUnprepare_exact 1
  | 2 => exact codedSiteUnprepare_exact 2
  | k+3 =>
    rw [fastSiteUnprepare,fastSitePrepare,← zero_relabel (moveFast k),rename_run,rename_run]
    exact congrArg (relabel (moveFast k))
      (Placement.unprepare_exact (intoFast k) (Schedule.Rows.CodedPlacement.prepare (k+3))
        (Schedule.Rows.CodedPlacement.compactUnprepare (k+3))
        (Schedule.Rows.CodedPlacement.compact_unprepare_exact (k+3) _))

private theorem fallback_depth (k : ℕ) (hk : k ≤ 1) :
    depth (siteProgram (k+1)) ≤ 91 ∧ depth (unsiteProgram (k+1)) ≤ 91 := by
  have emp (m : ℕ) : maskPositions m (emptyMask m) = [] := by
    induction m with
    | zero => rfl
    | succ m ih => simp [emptyMask,maskPositions,ih]
  have live := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : Rows k → BitMask (k+1)) Subtype.val_injective (by
      intro h
      obtain ⟨m,hm⟩ := h (emptyMask (k+1))
      exact m.property (by rw [hm,emp]))
  rw [mask_card] at live
  change Fintype.card (Rows k) < 2^(k+1) at live
  have nonpivot := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : {i : Rows k // i ≠ pivotMask k} → Rows k) Subtype.val_injective (by
      intro h
      obtain ⟨m,hm⟩ := h (pivotMask k)
      exact m.property hm)
  have masks : 2^(k+1) ≤ 4 := Nat.pow_le_pow_right (by decide) (by omega : k+1 ≤ 2)
  have small : Fintype.card {i : Rows k // i ≠ pivotMask k} ≤ 2 := by omega
  have seeds : Fintype.card (SeedBit k) ≤ 7 := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    have top : k+1 ≤ 2 := by omega
    exact Nat.add_le_add top (Nat.add_le_add_left (Nat.mul_le_mul small top) 1)
  have fw : Nat.clog 2 (Fintype.card (SeedBit k)+1) ≤ 3 :=
    Nat.clog_le_of_le_pow (by omega)
  have dw : Nat.clog 2 (2^k+1) ≤ 2 := Nat.clog_le_of_le_pow (by
    have cap : 2^k ≤ 2 := Nat.pow_le_pow_right (by decide) hk
    omega)
  have b := costs_tree k
  have h : depth (prepare k) ≤ 91 := by omega
  have hu : depth (unprepare k) = depth (prepare k) := by
    rw [unprepare,prepare,ResourceEncoding.Compressed.unprepare_depth]
  constructor
  · simpa only [siteProgram,depth,List.length_map] using h
  · simpa only [unsiteProgram,depth,List.length_map] using hu.le.trans h

theorem fastSite_depth (n : ℕ) (hi : n ≤ 12) :
    depth (fastSitePrepare n) ≤ 91 ∧ depth (fastSiteUnprepare n) ≤ 113 := by
  have h (A B : Type) [DecidableEq A] [DecidableEq B] (p : Program A) :
      depth (parallel p ([] : Program B)) = depth p := by
    rw [parallel_depth,show depth ([] : Program B) = 0 from rfl,Nat.max_zero]
  match n with
  | 0 => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | 1 =>
    have s := fallback_depth 0 (by decide)
    simpa only [fastSitePrepare,fastSiteUnprepare,codedSitePrepare,codedSiteUnprepare,h] using
      And.intro s.1 (s.2.trans (by decide : 91 ≤ 113))
  | 2 =>
    have s := fallback_depth 1 (by decide)
    simpa only [fastSitePrepare,fastSiteUnprepare,codedSitePrepare,codedSiteUnprepare,h] using
      And.intro s.1 (s.2.trans (by decide : 91 ≤ 113))
  | k+3 =>
    have prep : depth (fastSitePrepare (k+3)) = depth (Schedule.Rows.CodedPlacement.prepare (k+3)) := by
      unfold fastSitePrepare
      exact (List.length_map ..).trans (Placement.program_depth (intoFast k) (Schedule.Rows.CodedPlacement.prepare (k+3)))
    have unprep : depth (fastSiteUnprepare (k+3)) = depth (Schedule.Rows.CodedPlacement.compactUnprepare (k+3)) := by
      unfold fastSiteUnprepare
      exact (List.length_map ..).trans (Placement.program_depth (intoFast k)
        (Schedule.Rows.CodedPlacement.compactUnprepare (k+3)))
    exact ⟨prep.trans_le ((Schedule.Rows.CodedPlacement.prepare_depth_twelve _ (by omega) (by omega)).trans
            (by decide : 64 ≤ 91)),
      unprep.trans_le (Schedule.Rows.CodedPlacement.compact_unprepare_depth_twelve_clifford _ (by omega) (by omega))⟩

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

noncomputable def fastFactoryStage :
    Program (Fresh ps cut ⊕ FactoryExtra ps FastExtra) :=
  factoryStage ps cut FastExtra (fun v => fastSitePrepare (term ps v).length)

noncomputable def fastFactoryUnstage :
    Program (Fresh ps cut ⊕ FactoryExtra ps FastExtra) :=
  factoryStage ps cut FastExtra (fun v => fastSiteUnprepare (term ps v).length)

theorem fastFactoryStage_exact :
    run (fastFactoryStage ps cut) (basis fun _ => false) =
      tensor (resourceProduct ps cut codedFactoryAmplitude) (basis fun _ => false) :=
  factoryStage_exact ps cut FastExtra codedFactoryAmplitude _ (fun v =>
    fastSitePrepare_exact (term ps v).length)

theorem fastFactoryStage_depth (h : ∀ v : Site ps, (term ps v).length ≤ 12) :
    depth (fastFactoryStage ps cut) ≤ 91 ∧ depth (fastFactoryUnstage ps cut) ≤ 113 :=
  ⟨factoryStage_depth ps cut FastExtra _ _ (fun v => (fastSite_depth _ (h v)).1),
    factoryStage_depth ps cut FastExtra _ _ (fun v => (fastSite_depth _ (h v)).2)⟩

theorem fastFactoryStage_undo :
    run (fastFactoryUnstage ps cut) (run (fastFactoryStage ps cut) (basis fun _ => false)) =
      basis fun _ => false :=
  factoryStage_undo ps cut FastExtra _ _ (fun v => fastSiteUnprepare_exact (term ps v).length)

end
end DepthReduction.Pairing.RoundLayout
