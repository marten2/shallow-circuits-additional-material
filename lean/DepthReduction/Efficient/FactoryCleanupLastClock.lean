module

public import DepthReduction.Efficient.FactoryCleanupOverlap

/-! # Fuse literal erasure with the last row-unsetup clock -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases

open Circuit NativeBank TemporaryAnd FamilyPreparation Circuit.OverlappingPrograms
open Pairing.PreparationUndo
noncomputable section

local instance lastClockSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance lastClockSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

private theorem padded_left {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) :
    parallel p ([] : Program B) = p.map (parallelLayer · idle) := by cases p <;> rfl

private theorem last_left {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) :
    (parallel p ([] : Program B)).getLastD idle = parallelLayer (p.getLastD idle) idle := by
  rw [padded_left]
  change (p.map (fun l => parallelLayer l idle)).getLastD (parallelLayer idle idle) = _
  exact List.getLastD_map

private theorem last_right {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program B) :
    (parallel ([] : Program A) p).getLastD idle = parallelLayer idle (p.getLastD idle) := by
  change (p.map (parallelLayer idle)).getLastD (parallelLayer idle idle) = _
  rw [List.getLastD_map]

private theorem last_parallel_subset {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) (g : Gate (A ⊕ B))
    (hg : g ∈ ((parallel p q).getLastD idle).gates) :
    g ∈ (parallelLayer (p.getLastD idle) (q.getLastD idle)).gates := by
  induction p generalizing q with
  | nil => rwa [last_right] at hg
  | cons a p ih =>
    cases q with
    | nil => rwa [last_left] at hg
    | cons b q =>
      cases p with
      | nil =>
        cases q with
        | nil => exact hg
        | cons d q =>
          change g ∈ ((parallel ([] : Program A) (d::q)).getLastD idle).gates at hg
          rw [last_right] at hg
          exact List.mem_append_right _ hg
      | cons c p =>
        cases q with
        | nil =>
          change g ∈ ((parallel (c::p) ([] : Program B)).getLastD idle).gates at hg
          rw [last_left] at hg
          exact List.mem_append_left _ (by simpa [parallelLayer, idle, Layer.rename] using hg)
        | cons d q =>
          change g ∈ ((parallel (c::p) (d::q)).getLastD idle).gates at hg
          exact ih (d::q) hg

private theorem head_parallel_exact {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) :
    (parallel p q).headD idle = parallelLayer (p.headD idle) (q.headD idle) := by
  cases p <;> cases q <;> rfl

private theorem last_to_head {W : Type} [DecidableEq W] (p : Program W) :
    (reverse p).getLastD idle = Inverse.reversed (p.headD idle) := by
  cases p with
  | nil => rfl
  | cons a p =>
    have last (qs : Program W) (d : Layer W) :
        (qs ++ [Inverse.reversed a]).getLastD d = Inverse.reversed a := by
      induction qs generalizing d with
      | nil => rfl
      | cons b bs ih =>
        rw [List.cons_append, List.getLastD_cons]
        exact ih b
    simpa only [reverse, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.headD_cons]
      using last (p.reverse.map Inverse.reversed) idle

private theorem lift_subsets {A B : Type} [DecidableEq A] [DecidableEq B]
    (p p' : Program A) (q q' : Program B)
    (hp : ∀ g ∈ (p.getLastD idle).gates, g ∈ (p'.headD idle).gates)
    (hq : ∀ g ∈ (q.getLastD idle).gates, g ∈ (q'.headD idle).gates) :
    ∀ g ∈ ((parallel p q).getLastD idle).gates, g ∈ ((parallel p' q').headD idle).gates := by
  rw [head_parallel_exact]
  intro g hg
  have h := last_parallel_subset p q g hg
  rcases List.mem_append.mp h with hl|hr
  · obtain ⟨a, ha,rfl⟩ := List.mem_map.mp hl
    exact List.mem_append_left _ (List.mem_map.mpr ⟨a,hp a ha,rfl⟩)
  · obtain ⟨a, ha,rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a,hq a ha,rfl⟩)

private theorem write_last {X : Type} (ts : Trees X) :
    ∀ g ∈ ((unsetupWrite ts).getLastD idle).gates,
      g ∈ ((setupWithPointer (forestSetup ts)).headD idle).gates := by
  unfold unsetupWrite withData unsetupForest setupWithPointer
  apply lift_subsets
  · intro g hg
    exact (List.not_mem_nil hg).elim
  · apply lift_subsets
    · simp only [last_to_head, Inverse.reversed, List.mem_reverse, imp_self, implies_true]
    · intro g hg
      exact (List.not_mem_nil hg).elim

private theorem bank_last {X : Type} (ps ws : Polys X) :
    ∀ g ∈ ((unsetupBank ps ws).getLastD idle).gates,
      g ∈ ((runTogether WriteWire (fun ts => setupWithPointer (forestSetup ts)) (ps ++ ws)).headD idle).gates := by
  induction ps with
  | nil =>
    induction ws with
    | nil => simp [runTogether, idle, unsetupBank]
    | cons ts ws ih =>
      exact lift_subsets _ _ _ _ (write_last ts) ih
  | cons ts ps ih =>
    apply lift_subsets _ _ _ _ _ ih
    simp only [unsetupPhase, last_to_head, Inverse.reversed, List.mem_reverse, imp_self, implies_true]

private theorem unsetup_last {X : Type} [DecidableEq X] (ps ws : Polys X) :
    ∀ g ∈ ((parallel ([] : Program X) (unsetup ps ws)).getLastD idle).gates,
      g ∈ ((parallel ([] : Program X) (setup [] (ps ++ ws))).headD idle).gates := by
  apply lift_subsets
  · intro g hg
    exact (List.not_mem_nil hg).elim
  · unfold unsetup setup
    apply lift_subsets
    · intro g hg
      exact (List.not_mem_nil hg).elim
    · exact bank_last ps ws

private theorem place_map (k : ℕ) (ps : Polys (Seed k)) (p : Program (Seed k ⊕ FactoryWorkFor k ps)) :
    placeRows k ps p = p.map (fun l => (parallelLayer l idle).rename (rowLayout k ps).toEmbedding) := by
  simp only [placeRows, padded_left, List.map_map, Function.comp_def]

private theorem place_append_eq (k : ℕ) (ps : Polys (Seed k))
    (p q : Program (Seed k ⊕ FactoryWorkFor k ps)) :
    placeRows k ps (p ++ q) = placeRows k ps p ++ placeRows k ps q := by simp [place_map]

private theorem place_last (k : ℕ) (ps : Polys (Seed k)) (p : Program (Seed k ⊕ FactoryWorkFor k ps)) :
    (placeRows k ps p).getLastD idle = (parallelLayer (p.getLastD idle) idle).rename (rowLayout k ps).toEmbedding := by
  rw [place_map]
  change (p.map _).getLastD ((parallelLayer idle idle).rename (rowLayout k ps).toEmbedding) = _
  rw [List.getLastD_map]

def placedUnsetup (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  placeRows k ps (parallel [] (unsetup ps (codedWrites k)))

def placedCopy (k : ℕ) (ps : Polys (Seed k)) : Layer (RegisterFor k ps) :=
  (parallelLayer (copyLiterals [] (ps ++ codedWrites k)) idle).rename (rowLayout k ps).toEmbedding

theorem placed_last_disjoint (k : ℕ) (ps : Polys (Seed k)) :
    ∀ g ∈ ((placedUnsetup k ps).getLastD idle).gates,
      ∀ f ∈ (placedCopy k ps).gates, Disjoint g.support f.support := by
  rw [placedUnsetup, place_last, placedCopy]
  simp only [parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil, List.map_map, List.mem_map]
  rintro _ ⟨g,hg,rfl⟩ _ ⟨f,hf,rfl⟩
  have h := copy_separate ([] : Trees (Seed k)) (ps ++ codedWrites k) f hf g (unsetup_last _ _ _ hg)
  simpa [Function.comp_apply, Gate.support_rename] using h.symm

def fusedCleanup (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  let p := placedUnsetup k ps
  let l := p.getLastD idle
  let r := placedCopy k ps
  p.dropLast ++ [⟨l.gates ++ r.gates,
    List.pairwise_append.mpr ⟨l.disjoint,r.disjoint,placed_last_disjoint k ps⟩⟩]

private theorem dropLast_concat {W : Type} [DecidableEq W] (p : Program W) (h : p ≠ []) :
    p.dropLast ++ [p.getLastD idle] = p := by
  induction p with
  | nil => contradiction
  | cons l p ih =>
    cases p with
    | nil => rfl
    | cons m p =>
      change l :: ((m::p).dropLast ++ [(m::p).getLastD idle]) = l :: m :: p
      rw [ih (by simp)]

theorem fused_cleanup_run (k : ℕ) (ps : Polys (Seed k)) (ψ : Ket (RegisterFor k ps)) :
    run (fusedCleanup k ps) ψ = run (placeRows k ps (cleanup ps (codedWrites k))) ψ := by
  have hcopy : placeRows k ps [copyLiterals [] (ps ++ codedWrites k)] = [placedCopy k ps] := by
    rw [place_map]
    rfl
  have action : run (fusedCleanup k ps) ψ =
      run [placedCopy k ps] (run ([((placedUnsetup k ps).getLastD idle)] : Program (RegisterFor k ps))
        (run (placedUnsetup k ps).dropLast ψ)) := by
    simp only [fusedCleanup, run_append, run_singleton, sweep_append]
  rw [action, cleanup, place_append_eq, hcopy, run_append]
  change run [placedCopy k ps] (run [(placedUnsetup k ps).getLastD idle] (run (placedUnsetup k ps).dropLast ψ)) =
    run [placedCopy k ps] (run (placedUnsetup k ps) ψ)
  rw [← run_append (placedUnsetup k ps).dropLast]
  by_cases h : placedUnsetup k ps = []
  · rw [h]
    simp [run_singleton, idle, run_nil, sweep_nil]
  · rw [dropLast_concat _ h]

theorem fused_cleanup_depth (k : ℕ) (ps : Polys (Seed k)) : depth (fusedCleanup k ps) ≤ 3 := by
  have h := unsetup_depth ps (codedWrites k)
  have hp : depth (placedUnsetup k ps) ≤ 3 := by
    rw [placedUnsetup, place_depth, parallel_depth]
    exact max_le (Nat.zero_le _) h
  simp only [fusedCleanup, depth, List.length_append, List.length_dropLast, List.length_singleton] at ⊢
  change (placedUnsetup k ps).length ≤ 3 at hp
  omega

private theorem fused_cleanup_gate (k : ℕ) (ps : Polys (Seed k))
    {l : Layer (RegisterFor k ps)} (hl : l ∈ fusedCleanup k ps)
    {g : Gate (RegisterFor k ps)} (hg : g ∈ l.gates) :
    ∃ r ∈ placeRows k ps (cleanup ps (codedWrites k)), g ∈ r.gates := by
  have hcopy : placeRows k ps [copyLiterals [] (ps ++ codedWrites k)] = [placedCopy k ps] := by
    rw [place_map]
    rfl
  rw [cleanup, place_append_eq, hcopy]
  change ∃ r ∈ placedUnsetup k ps ++ [placedCopy k ps], g ∈ r.gates
  rw [fusedCleanup] at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact ⟨l, List.mem_append_left _ (List.mem_of_mem_dropLast hl), hg⟩
  · obtain rfl := List.mem_singleton.mp hl
    rcases List.mem_append.mp hg with hg | hg
    · have hn : placedUnsetup k ps ≠ [] := by
        intro h
        rw [h] at hg
        exact List.not_mem_nil hg
      have hm : (placedUnsetup k ps).getLastD idle ∈ placedUnsetup k ps := by
        simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn, Option.getD_some]
        exact List.getLast_mem hn
      exact ⟨_, List.mem_append_left _ hm, hg⟩
    · exact ⟨_, List.mem_append_right _ (by simp), hg⟩

theorem fused_row_tail_separate (k : ℕ) (ps : Polys (Seed k)) :
    Separate (placeRows k ps (Rows.tail ps (codedWrites k)) ++ fusedCleanup k ps)
      (correct k ps ++ earlyDecoder k ps) := by
  intro l hl r hr g hg f hf
  rcases List.mem_append.mp hl with hl | hl
  · exact row_tail_separate k ps l (List.mem_append_left _ hl) r hr g hg f hf
  · obtain ⟨q, hq, hqg⟩ := fused_cleanup_gate k ps hl hg
    exact row_tail_separate k ps q (List.mem_append_right _ hq) r hr g hqg f hf

/-- Reset the literal copies in the final row-unsetup layer. -/
def fusedDecoderPrepare (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  phasePrefix k ps ++
    zip (placeRows k ps (Rows.tail ps (codedWrites k)) ++ fusedCleanup k ps)
      (correct k ps ++ earlyDecoder k ps) (fused_row_tail_separate k ps) ++
    (erase k ps).drop 1

theorem fused_decoder_prepare_run (k : ℕ) (ps : Polys (Seed k)) (ψ : Ket (RegisterFor k ps)) :
    run (fusedDecoderPrepare k ps) ψ = run (earlyDecoderPrepare k ps) ψ := by
  simp only [fusedDecoderPrepare, earlyDecoderPrepare, run_append, zip_run, fused_cleanup_run]

theorem fused_decoder_prepare_depth (k : ℕ) (ps : Polys (Seed k))
    (h : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 7) : depth (fusedDecoderPrepare k ps) ≤ 57 := by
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
  have hcl := fused_cleanup_depth k ps
  have hco := correct_depth k ps
  have he := erase_depth k ps
  have read : depth (earlyDecoder k ps) = 1 := rfl
  have append {W : Type} [DecidableEq W] (p q : Program W) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  rw [fusedDecoderPrepare, append, append, zip_depth, append, append, place_depth, read]
  simp only [depth, List.length_drop] at *
  omega

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases
