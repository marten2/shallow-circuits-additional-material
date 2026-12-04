module

public import DepthReduction.Efficient.FactoryCleanupLastClock

/-! # Start decoder fan-in during row teardown -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases

open Circuit NativeBank TemporaryAnd FamilyPreparation Circuit.OverlappingPrograms
open Pairing.PreparationUndo
open SeedClock (second)
noncomputable section

local instance relaySeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance relaySiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

private theorem second_parallel_eq {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) :
    second (parallel p q) = parallelLayer (second p) (second q) := by
  simp only [second, drop_parallel]
  cases (p.drop 1) <;> cases (q.drop 1) <;> rfl

private def ThreeOrLess {W : Type} [DecidableEq W] (p : Program W) : Prop :=
  depth p = 0 ∨ depth p = 1 ∨ depth p = 3

private theorem three_parallel {A B : Type} [DecidableEq A] [DecidableEq B]
    {p : Program A} {q : Program B} (hp : ThreeOrLess p) (hq : ThreeOrLess q) :
    ThreeOrLess (parallel p q) := by
  unfold ThreeOrLess at *
  rw [parallel_depth, max_def]
  split <;> assumption

private theorem three_forest {X : Type} (ts : Trees X) : ThreeOrLess (forestSetup ts) := by
  induction ts with
  | nil => exact Or.inl rfl
  | cons t ts ih =>
    apply three_parallel _ ih
    have ht : ∀ t : AndTree X, depth (TreeSetup.setup t) = 3 := by
      intro t
      cases t with
      | leaf => rfl
      | node l r =>
        have bound := TreeSetup.setup_depth (.node l r)
        change depth (setupNode (TreeSetup.setup l) (TreeSetup.setup r)) = _
        change depth (setupNode (TreeSetup.setup l) (TreeSetup.setup r)) ≤ 3 at bound
        simp only [setupNode, depth, List.length_map] at bound ⊢
        change depth (parallel _ _) ≤ 3 at bound
        rw [parallel_depth] at bound
        rw [← depth, parallel_depth]
        have prepare : depth (TemporaryAnd.prepare (L := Empty) (R := Empty)) = 3 := rfl
        rw [prepare]
        omega
    exact Or.inr (Or.inr (ht t))

private theorem second_reverse {W : Type} [DecidableEq W] (p : Program W) (h : ThreeOrLess p) :
    second (reverse p) = Inverse.reversed (second p) := by
  unfold ThreeOrLess at h
  cases p with
  | nil => rfl
  | cons a p =>
    cases p with
    | nil => rfl
    | cons b p =>
      cases p with
      | nil => simp [depth] at h
      | cons c p =>
        have hp : p = [] := by simpa [depth] using h
        subst p
        rfl

private theorem lift_second {A B : Type} [DecidableEq A] [DecidableEq B]
    (p p' : Program A) (q q' : Program B)
    (hp : ∀ g ∈ (second p).gates, g ∈ (second p').gates)
    (hq : ∀ g ∈ (second q).gates, g ∈ (second q').gates) :
    ∀ g ∈ (second (parallel p q)).gates, g ∈ (second (parallel p' q')).gates := by
  rw [second_parallel_eq, second_parallel_eq]
  intro g hg
  rcases List.mem_append.mp hg with hl|hr
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    exact List.mem_append_left _ (List.mem_map.mpr ⟨a, hp a ha, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a, hq a ha, rfl⟩)

private theorem bank_second {X : Type} (ps ws : Polys X) :
    ∀ g ∈ (second (unsetupBank ps ws)).gates,
      g ∈ (second (runTogether WriteWire (fun ts => setupWithPointer (forestSetup ts)) (ps ++ ws))).gates := by
  induction ps with
  | nil =>
    induction ws with
    | nil => simp [runTogether, idle, unsetupBank]
    | cons ts ws ih =>
      apply lift_second _ _ _ _ _ ih
      unfold unsetupWrite withData unsetupForest setupWithPointer
      apply lift_second
      · intro g hg
        exact (List.not_mem_nil hg).elim
      · apply lift_second
        · simp only [second_reverse _ (three_forest ts), Inverse.reversed, List.mem_reverse, imp_self,
            implies_true]
        · intro g hg
          exact (List.not_mem_nil hg).elim
  | cons ts ps ih =>
    apply lift_second _ _ _ _ _ ih
    have hp : ThreeOrLess (setupWithPointer (forestSetup ts)) :=
      three_parallel (Or.inr (Or.inl rfl)) (three_parallel (three_forest ts) (Or.inl rfl))
    simp only [unsetupPhase, second_reverse _ hp, Inverse.reversed, List.mem_reverse, imp_self, implies_true]

private theorem unsetup_second {X : Type} [DecidableEq X] (ps ws : Polys X) :
    ∀ g ∈ (second (parallel ([] : Program X) (unsetup ps ws))).gates,
      g ∈ (second (parallel ([] : Program X) (setup [] (ps ++ ws)))).gates := by
  apply lift_second
  · intro g hg
    exact (List.not_mem_nil hg).elim
  · unfold unsetup setup
    apply lift_second
    · intro g hg
      exact (List.not_mem_nil hg).elim
    · exact bank_second ps ws

private theorem place_map (k : ℕ) (ps : Polys (Seed k)) (p : Program (Seed k ⊕ FactoryWorkFor k ps)) :
    placeRows k ps p = p.map (fun l => (parallelLayer l idle).rename (rowLayout k ps).toEmbedding) := by
  have empty : parallel p ([] : Program (DecoderWork k)) = p.map (parallelLayer · idle) := by
    cases p <;> rfl
  simp only [placeRows, empty, List.map_map, Function.comp_def]

private theorem place_second (k : ℕ) (ps : Polys (Seed k)) (p : Program (Seed k ⊕ FactoryWorkFor k ps)) :
    second (placeRows k ps p) = (parallelLayer (second p) idle).rename (rowLayout k ps).toEmbedding := by
  rw [place_map]
  cases p with
  | nil => rfl
  | cons l p => cases p <;> rfl

theorem placed_second_disjoint (k : ℕ) (ps : Polys (Seed k)) :
    ∀ g ∈ (second (placedUnsetup k ps)).gates,
      ∀ f ∈ (placedCopy k ps).gates, Disjoint g.support f.support := by
  rw [placedUnsetup, place_second, placedCopy]
  simp only [parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil, List.map_map, List.mem_map]
  rintro _ ⟨g, hg, rfl⟩ _ ⟨f, hf, rfl⟩
  have h := SeedClock.copy_second ([] : Trees (Seed k)) (ps ++ codedWrites k) f hf g
    (unsetup_second _ _ _ hg)
  simpa [Function.comp_apply, Gate.support_rename] using h.symm

private theorem placed_unsetup_depth (k : ℕ) (ps : Polys (Seed k)) :
    depth (placedUnsetup k ps) ≤ 3 := by
  rw [placedUnsetup, place_depth, parallel_depth]
  exact max_le (Nat.zero_le _) (unsetup_depth ps (codedWrites k))

def cleanupLead (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  let p := placedUnsetup k ps
  let l := second p
  let r := placedCopy k ps
  [p.headD idle, ⟨l.gates ++ r.gates,
    List.pairwise_append.mpr ⟨l.disjoint, r.disjoint, placed_second_disjoint k ps⟩⟩]

private theorem cleanup_lead_run (k : ℕ) (ps : Polys (Seed k)) (ψ : Ket (RegisterFor k ps)) :
    run (cleanupLead k ps) ψ =
      sweep (placedCopy k ps).gates (run ((placedUnsetup k ps).take 2) ψ) := by
  have head (p : Program (RegisterFor k ps)) :
      run [p.headD idle, second p] ψ = run (p.take 2) ψ := by
    cases p with
    | nil => simp [idle, run_cons, run_nil, sweep_nil]
    | cons l p =>
      cases p with
      | nil => simp [idle, run_cons, run_nil, sweep_nil]
      | cons m p => rfl
  rw [← head]
  simp only [cleanupLead, run_cons, run_nil, sweep_append]

private theorem drop_two_last {W : Type} [DecidableEq W] (p : Program W) (h : depth p ≤ 3) :
    p.drop 2 = [] ∨ p.drop 2 = [p.getLastD idle] := by
  cases p with
  | nil => exact Or.inl rfl
  | cons l p =>
    cases p with
    | nil => exact Or.inl rfl
    | cons m p =>
      cases p with
      | nil => exact Or.inl rfl
      | cons n p =>
        have e : p = [] := List.eq_nil_of_length_eq_zero (by simp only [depth, List.length_cons] at h; omega)
        subst p
        exact Or.inr rfl

private theorem cleanup_as_append (k : ℕ) (ps : Polys (Seed k)) :
    placeRows k ps (cleanup ps (codedWrites k)) = placedUnsetup k ps ++ [placedCopy k ps] := by
  rw [cleanup, place_map, List.map_append, ← place_map]
  rfl

theorem cleanup_lead_tail_run (k : ℕ) (ps : Polys (Seed k)) (ψ : Ket (RegisterFor k ps)) :
    run ((placedUnsetup k ps).drop 2) (run (cleanupLead k ps) ψ) =
      run (placeRows k ps (cleanup ps (codedWrites k))) ψ := by
  have commute (φ : Ket (RegisterFor k ps)) :
      run ((placedUnsetup k ps).drop 2) (sweep (placedCopy k ps).gates φ) =
        sweep (placedCopy k ps).gates (run ((placedUnsetup k ps).drop 2) φ) := by
    rcases drop_two_last _ (placed_unsetup_depth k ps) with h | h
    · rw [h, run_nil, run_nil]
    · rw [h, run_singleton, run_singleton]
      exact ExtractionOrdering.sweep_commute _ _ (placed_last_disjoint k ps) φ
  rw [cleanup_lead_run, commute, ← run_append, List.take_append_drop, cleanup_as_append,
    run_append, run_singleton]

private theorem cleanup_lead_gate (k : ℕ) (ps : Polys (Seed k))
    {l : Layer (RegisterFor k ps)} (hl : l ∈ cleanupLead k ps)
    {g : Gate (RegisterFor k ps)} (hg : g ∈ l.gates) :
    ∃ r ∈ placeRows k ps (cleanup ps (codedWrites k)), g ∈ r.gates := by
  rw [cleanup_as_append]
  have put (r : Layer (RegisterFor k ps)) (hr : r = idle ∨ r ∈ placedUnsetup k ps)
      (hg : g ∈ r.gates) : ∃ q ∈ placedUnsetup k ps ++ [placedCopy k ps], g ∈ q.gates := by
    rcases hr with rfl | hr
    · exact (List.not_mem_nil hg).elim
    · exact ⟨r, List.mem_append_left _ hr, hg⟩
  rw [cleanupLead] at hl
  rcases List.mem_cons.mp hl with rfl | hl
  · apply put _ _ hg
    generalize placedUnsetup k ps = p
    cases p with
    | nil => exact Or.inl rfl
    | cons l p => exact Or.inr (by simp)
  · obtain rfl := List.mem_singleton.mp hl
    rcases List.mem_append.mp hg with hg | hg
    · apply put _ _ hg
      generalize placedUnsetup k ps = p
      cases p with
      | nil => exact Or.inl rfl
      | cons l p =>
        cases p with
        | nil => exact Or.inl rfl
        | cons m p => exact Or.inr (List.mem_cons_of_mem _ (by simp))
    · exact ⟨_, List.mem_append_right _ (by simp), hg⟩

theorem cleanup_lead_separate (k : ℕ) (ps : Polys (Seed k)) :
    Separate (placeRows k ps (Rows.tail ps (codedWrites k)) ++ cleanupLead k ps)
      (correct k ps ++ earlyDecoder k ps) := by
  intro l hl r hr g hg f hf
  rcases List.mem_append.mp hl with hl | hl
  · exact row_tail_separate k ps l (List.mem_append_left _ hl) r hr g hg f hf
  · obtain ⟨q, hq, hqg⟩ := cleanup_lead_gate k ps hl hg
    exact row_tail_separate k ps q (List.mem_append_right _ hq) r hr g hqg f hf

private def DecoderWorkspace (k : ℕ) (ps : Polys (Seed k)) : RegisterFor k ps → Prop
  | .inl (.inl _) | .inr (.inl _) => True
  | _ => False

private theorem unsetup_uses (k : ℕ) (ps : Polys (Seed k)) :
    Uses (placedUnsetup k ps) (fun w => ¬ DecoderWorkspace k ps w) := by
  have empty {W : Type} [DecidableEq W] : Uses ([] : Program W) (fun _ => False) :=
    fun l h => (List.not_mem_nil h).elim
  have raw : Uses (unsetup ps (codedWrites k)) (fun _ => True) :=
    fun _ _ _ _ _ _ => trivial
  refine Uses.rename ((empty.parallel raw).parallel empty) (rowLayout k ps).toEmbedding ?_
  rintro ((a | f) | d) h
  · exact h.elim
  · cases e : (layout k ps).symm f <;> simp [rowLayout, e, DecoderWorkspace]
  · exact h.elim

private theorem decoder_start_uses (k : ℕ) (ps : Polys (Seed k)) :
    Uses (((erase k ps).drop 1).take 1) (DecoderWorkspace k ps) := by
  let target : DecoderWork k → Seed k := Sigma.fst
  let p := LinearWriteFast.fanin target
  have empty {W : Type} [DecidableEq W] : Uses ([] : Program W) (fun _ => False) :=
    fun l h => (List.not_mem_nil h).elim
  have allUses : Uses p (fun _ => True) := fun _ _ _ _ _ _ => trivial
  have raw := (empty.parallel allUses).rename
    (Equiv.sumAssoc (Site k) (Seed k) (DecoderWork k)).symm.toEmbedding
    (Q := fun
      | .inl (.inl _) => False
      | _ => True)
    (by rintro (i | (j | d)) h <;> exact h)
  have logical := raw.rename (FastDecoder.layout k).toEmbedding
    (Q := fun
      | .inl (.inr _) => False
      | _ => True)
    (by rintro ((i | j) | d) h <;> exact h)
  have physical := (logical.parallel empty).rename
    (Equiv.sumAssoc (Logical k) (DecoderWork k) (Scratch k ps)).toEmbedding
    (Q := DecoderWorkspace k ps) (by rintro (((i | j) | d) | q) h <;> exact h)
  intro l hl
  apply physical l
  change l ∈ (List.map (Layer.rename (Equiv.sumAssoc (Logical k) (DecoderWork k) (Scratch k ps)).toEmbedding)
      (parallel ((LinearWriteFast.place (Site k) target).map
        (Layer.rename (FastDecoder.layout k).toEmbedding)) ([] : Program (Scratch k ps)))).take 1 at hl
  exact List.mem_of_mem_take hl

theorem decoder_start_separate (k : ℕ) (ps : Polys (Seed k)) :
    Separate ((placedUnsetup k ps).drop 2) (((erase k ps).drop 1).take 1) := by
  refine separate_of_uses (P := fun w => ¬ DecoderWorkspace k ps w)
    ?_ (decoder_start_uses k ps) (fun _ h e => h e)
  exact fun l hl => unsetup_uses k ps l (List.mem_of_mem_drop hl)

private theorem run_commute_layer {W : Type} [DecidableEq W] (p : Program W) (r : Layer W)
    (h : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ f ∈ r.gates, Disjoint g.support f.support) (ψ : Ket W) :
    run p (sweep r.gates ψ) = sweep r.gates (run p ψ) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    rw [run_cons, ExtractionOrdering.sweep_commute _ _ (h l (by simp)),
      ih (fun m hm => h m (List.mem_cons_of_mem _ hm)), ← run_cons]

private theorem last_cleanup_commutes (k : ℕ) (ps : Polys (Seed k)) (ψ : Ket (RegisterFor k ps)) :
    run ((placedUnsetup k ps).drop 2) (run (correct k ps ++ earlyDecoder k ps) ψ) =
      run (correct k ps ++ earlyDecoder k ps) (run ((placedUnsetup k ps).drop 2) ψ) := by
  rcases drop_two_last _ (placed_unsetup_depth k ps) with h | h
  · rw [h, run_nil, run_nil]
  · rw [h, run_singleton, run_singleton]
    apply Eq.symm
    apply run_commute_layer
    intro l hl g hg f hf
    have hr : (placedUnsetup k ps).getLastD idle ∈ placedUnsetup k ps :=
      List.mem_of_mem_drop (l := placedUnsetup k ps) (by rw [h]; simp)
    have hc : (placedUnsetup k ps).getLastD idle ∈ placeRows k ps (cleanup ps (codedWrites k)) := by
      rw [cleanup_as_append]
      exact List.mem_append_left _ hr
    exact (row_tail_separate k ps _ (List.mem_append_right _ hc) l hl f hf g hg).symm

/-- Erase the literal copies on the second teardown clock. Start decoder
fan-in at the same time as the final row-workspace Hadamards. -/
def decoderOverlapPrepare (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  phasePrefix k ps ++
    zip (placeRows k ps (Rows.tail ps (codedWrites k)) ++ cleanupLead k ps)
      (correct k ps ++ earlyDecoder k ps) (cleanup_lead_separate k ps) ++
    zip ((placedUnsetup k ps).drop 2) (((erase k ps).drop 1).take 1) (decoder_start_separate k ps) ++
    ((erase k ps).drop 1).drop 1

theorem decoder_overlap_prepare_run (k : ℕ) (ps : Polys (Seed k)) (ψ : Ket (RegisterFor k ps)) :
    run (decoderOverlapPrepare k ps) ψ = run (earlyDecoderPrepare k ps) ψ := by
  simp only [decoderOverlapPrepare, earlyDecoderPrepare, run_append, zip_run,
    ← run_append (((erase k ps).drop 1).take 1) (((erase k ps).drop 1).drop 1), List.take_append_drop]
  rw [← run_append (correct k ps) (earlyDecoder k ps), last_cleanup_commutes, cleanup_lead_tail_run, run_append]

theorem decoder_overlap_prepare_depth (k : ℕ) (ps : Polys (Seed k))
    (h : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 7) : depth (decoderOverlapPrepare k ps) ≤ 56 := by
  have hdn := down_depth [] (ps ++ codedWrites k) (by simp) h
  have hp : depth (phasePrefix k ps) ≤ 42 := by
    rw [phasePrefix, place_depth]
    have hu := up_depth [] (ps ++ codedWrites k) (by simp) h
    have hc := Rows.center_depth ps (codedWrites k)
    have hp := leading_bound (X := Seed k) SignedCube.uniformLayer ps (codedWrites k)
    simp only [depth, List.length_take] at *
    omega
  have ht : depth (Rows.tail ps (codedWrites k)) ≤ 8 := by
    rw [Rows.tail, copiedTail, parallel_depth, Schedule.tail]
    simp only [depth, List.length_nil, Nat.zero_max, List.length_drop] at *
    omega
  have hco := correct_depth k ps
  have he := erase_depth k ps
  have hu := placed_unsetup_depth k ps
  have read : depth (earlyDecoder k ps) = 1 := rfl
  have prep : depth (cleanupLead k ps) = 2 := rfl
  have append {W : Type} [DecidableEq W] (p q : Program W) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  rw [decoderOverlapPrepare, append, append, append, zip_depth, zip_depth, append, append, place_depth,
    read, prep]
  simp only [depth, List.length_drop, List.length_take] at *
  omega

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases
