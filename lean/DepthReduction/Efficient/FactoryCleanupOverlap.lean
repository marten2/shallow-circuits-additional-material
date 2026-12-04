module

public import DepthReduction.Efficient.ConjugateFactoryDepth
public import DepthReduction.Efficient.OverlappingPrograms

/-! # Overlap output correction with resetting factory scratch -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases

open Circuit NativeBank FamilyPreparation TemporaryAnd
open Circuit.OverlappingPrograms
open Pairing.PreparationUndo

noncomputable section

local instance overlapSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance overlapSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

private def Avoids {W : Type} [DecidableEq W] (p : Program W) (i : W) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, i ∉ g.support

private theorem avoids_empty {W : Type} [DecidableEq W] (i : W) :
    Avoids ([] : Program W) i := by
  simp [Avoids]

private theorem avoids_rename {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) {p : Program A} {i : A} (h : Avoids p i) :
    Avoids (p.map (Layer.rename e)) (e i) := by
  intro l hl g hg hi
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  rw [Gate.support_rename] at hi
  obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hi
  exact h l' hl' g' hg' (e.injective eq ▸ hj)

private theorem layer_avoids_left {A B : Type} [DecidableEq A] [DecidableEq B]
    (l : Layer A) (r : Layer B) (i : A) (h : ∀ g ∈ l.gates, i ∉ g.support) :
    ∀ g ∈ (parallelLayer l r).gates, Sum.inl i ∉ g.support := by
  intro g hg hi
  change g ∈ l.gates.map (Gate.rename Function.Embedding.inl) ++ r.gates.map (Gate.rename Function.Embedding.inr) at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    rw [Gate.support_rename] at hi
    obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hi
    cases eq
    exact h g' hg' hj
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    rw [Gate.support_rename] at hi
    obtain ⟨u, _, e⟩ := Finset.mem_map.mp hi
    cases e

private theorem layer_avoids_right {A B : Type} [DecidableEq A] [DecidableEq B]
    (l : Layer A) (r : Layer B) (i : B) (h : ∀ g ∈ r.gates, i ∉ g.support) :
    ∀ g ∈ (parallelLayer l r).gates, Sum.inr i ∉ g.support := by
  intro g hg hi
  change g ∈ l.gates.map (Gate.rename Function.Embedding.inl) ++ r.gates.map (Gate.rename Function.Embedding.inr) at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    rw [Gate.support_rename] at hi
    obtain ⟨u, _, e⟩ := Finset.mem_map.mp hi
    cases e
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    rw [Gate.support_rename] at hi
    obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hi
    cases eq
    exact h g' hg' hj

private theorem parallel_avoids_left {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) (i : A) (h : Avoids p i) :
    Avoids (parallel p q) (Sum.inl i) := by
  induction p generalizing q with
  | nil =>
    intro l hl
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
    exact layer_avoids_left _ _ _ (by simp [idle])
  | cons a p ih =>
    cases q with
    | nil =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact layer_avoids_left _ _ _ (h a (by simp))
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
        exact layer_avoids_left _ _ _ (h r (List.mem_cons_of_mem _ hr))
    | cons b q =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact layer_avoids_left _ _ _ (h a (by simp))
      · exact ih q (fun k hk => h k (List.mem_cons_of_mem _ hk)) l hl

private theorem parallel_avoids_right {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) (i : B) (h : Avoids q i) :
    Avoids (parallel p q) (Sum.inr i) := by
  induction p generalizing q with
  | nil =>
    intro l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    exact layer_avoids_right _ _ _ (h r hr)
  | cons a p ih =>
    cases q with
    | nil =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact layer_avoids_right _ _ _ (by simp [idle])
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
        exact layer_avoids_right _ _ _ (by simp [idle])
    | cons b q =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact layer_avoids_right _ _ _ (h b (by simp))
      · exact ih q (fun k hk => h k (List.mem_cons_of_mem _ hk)) l hl

private theorem bank_avoids_pointer {X : Type} (rs : Polys X)
    (f : (ts : Trees X) → Program (WriteWire ts))
    (off : ∀ ts, Avoids (f ts) (Sum.inl ())) (i : Fin rs.length) :
    Avoids (runTogether WriteWire f rs) (pointer rs i) := by
  induction rs with
  | nil => exact i.elim0
  | cons ts rs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact parallel_avoids_left _ _ _ (off ts)
    · exact parallel_avoids_right _ _ _ (ih j)

private theorem bank_avoids_write {X : Type} (ps ws : Polys X) (i : Fin ws.length) :
    Avoids (unsetupBank ps ws) (writeAddress ps ws i) := by
  induction ps with
  | nil =>
    exact bank_avoids_pointer ws unsetupWrite
      (fun _ => parallel_avoids_left _ _ _ (avoids_empty _)) i
  | cons ts ps ih => exact parallel_avoids_right _ _ _ ih

private def IsPointer {X : Type} {ts : Trees X} : WriteWire ts → Prop
  | .inl _ => True
  | .inr _ => False

private theorem index_is_pointer {X : Type} (ws : Polys X) (i : Fin ws.length) :
    IsPointer (index WriteWire ws (pointer ws i)).2 := by
  induction ws with
  | nil => exact i.elim0
  | cons ts ws ih => exact Fin.cases trivial ih i

private theorem write_is_pointer {X : Type} (ps ws : Polys X) (i : Fin ws.length) :
    IsPointer (index WriteWire (ps ++ ws) (writeAddress ps ws i)).2 := by
  induction ps with
  | nil => exact index_is_pointer ws i
  | cons ts ps ih => exact ih

private theorem write_no_origin {X : Type} (ps ws : Polys X) (i : Fin ws.length) :
    workOrigin [] (ps ++ ws) (.inr (writeAddress ps ws i)) = none := by
  have h := write_is_pointer ps ws i
  cases eq : (index WriteWire (ps ++ ws) (writeAddress ps ws i)).2 with
  | inl => simp [workOrigin, eq]
  | inr => rw [eq] at h; exact h.elim

private theorem place_avoids_site (k : ℕ) (ps : Polys (Seed k)) (i : Site k)
    (p : Program (Seed k ⊕ FactoryWorkFor k ps)) (off : Avoids p (.inr (address k ps i))) :
    Avoids (placeRows k ps p) (.inl (.inr i)) := by
  have placed := avoids_rename (rowLayout k ps).toEmbedding
    (parallel_avoids_left _ ([] : Program (DecoderWork k)) _ off)
  have addr : rowLayout k ps (.inl (.inr (address k ps i))) = .inl (.inr i) := by
    have eq : (layout k ps).symm (address k ps i) = .inl i :=
      (layout k ps).symm_apply_eq.mpr rfl
    simp [rowLayout, eq]
  simpa only [placeRows, Equiv.coe_toEmbedding, addr] using placed

private theorem cleanup_avoids_site (k : ℕ) (ps : Polys (Seed k)) (i : Site k) :
    Avoids (placeRows k ps (cleanup ps (codedWrites k))) (Sum.inl (Sum.inr i)) := by
  have h := bank_avoids_write ps (codedWrites k) ((columnOrder k).symm i)
  have bank : Avoids (unsetup ps (codedWrites k)) (address k ps i) :=
    parallel_avoids_right _ _ _ h
  have lifted := parallel_avoids_right ([] : Program (Seed k)) _ _ bank
  have allClocks : Avoids (cleanup ps (codedWrites k)) (.inr (address k ps i)) := by
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact lifted l hl
    · obtain rfl := List.mem_singleton.mp hl
      intro g hg hw
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hg
      have contradiction := (Scatter.covers (workOrigin [] (ps ++ codedWrites k)) x _).mp hw
      change workOrigin [] (ps ++ codedWrites k)
        (.inr (writeAddress ps (codedWrites k) ((columnOrder k).symm i))) = some x at contradiction
      rw [write_no_origin] at contradiction
      cases contradiction
  exact place_avoids_site k ps i _ allClocks

private theorem tail_avoids_site (k : ℕ) (ps : Polys (Seed k)) (i : Site k) :
    Avoids (placeRows k ps (Rows.tail ps (codedWrites k))) (Sum.inl (Sum.inr i)) := by
  have h (ws : Polys (Seed k)) (j : Fin ws.length) :
      Avoids (runTogether WriteWire (fun ts => withData (uncompute ts)) (ps ++ ws))
        (writeAddress ps ws j) := by
    induction ps with
    | nil =>
      exact bank_avoids_pointer ws _ (fun _ => parallel_avoids_left _ _ _ (avoids_empty _)) j
    | cons rs ps ih => exact parallel_avoids_right _ _ _ ih
  have avoid : Avoids (down [] (ps ++ codedWrites k)) (address k ps i) :=
    parallel_avoids_right _ _ _ (h (codedWrites k) ((columnOrder k).symm i))
  apply place_avoids_site
  rw [Rows.tail, copiedTail, Schedule.tail]
  exact parallel_avoids_right _ _ _ (fun l hl => avoid l (List.mem_of_mem_drop hl))

private theorem padded_support_right {A B : Type} [DecidableEq A] [DecidableEq B]
    {p : Program B} {l : Layer (A ⊕ B)} (hl : l ∈ parallel ([] : Program A) p)
    {g : Gate (A ⊕ B)} (hg : g ∈ l.gates) {w : A ⊕ B} (hw : w ∈ g.support) :
    ∃ i, w = Sum.inr i := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
  have h : g ∈ r.gates.map (Gate.rename Function.Embedding.inr) := by
    simpa [parallelLayer, idle, Layer.rename] using hg
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp h
  rw [Gate.support_rename] at hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact ⟨i,rfl⟩

private theorem padded_support_left {A B : Type} [DecidableEq A] [DecidableEq B]
    {p : Program A} {l : Layer (A ⊕ B)} (hl : l ∈ parallel p ([] : Program B))
    {g : Gate (A ⊕ B)} (hg : g ∈ l.gates) {w : A ⊕ B} (hw : w ∈ g.support) :
    ∃ i, i ∈ p ∧ ∃ f ∈ i.gates, ∃ v ∈ f.support, w = Sum.inl v := by
  have e : parallel p ([] : Program B) = p.map (parallelLayer · idle) := by cases p <;> rfl
  rw [e] at hl
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  have h : g ∈ r.gates.map (Gate.rename Function.Embedding.inl) := by
    simpa [parallelLayer, idle, Layer.rename] using hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp h
  rw [Gate.support_rename] at hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hw
  exact ⟨r,hr,g',hg',i,hi,rfl⟩

private theorem correct_only_site (k : ℕ) (ps : Polys (Seed k))
    (l : Layer (RegisterFor k ps)) (hl : l ∈ correct k ps)
    (g : Gate (RegisterFor k ps)) (hg : g ∈ l.gates)
    (w : RegisterFor k ps) (hw : w ∈ g.support) : ∃ i : Site k, w = .inl (.inr i) := by
  rw [correct] at hl
  obtain ⟨i,hi,f,hf,v,hv,rfl⟩ := padded_support_left hl hg hw
  obtain ⟨j,rfl⟩ := padded_support_right hi hf hv
  exact ⟨j,rfl⟩

theorem separated_cleanup_correct (k : ℕ) (ps : Polys (Seed k)) :
    Separate (placeRows k ps (cleanup ps (codedWrites k))) (correct k ps) := by
  intro l hl r hr g hg f hf
  refine Finset.disjoint_left.mpr ?_
  intro w hw hq
  obtain ⟨i,rfl⟩ := correct_only_site k ps r hr f hf w hq
  exact cleanup_avoids_site k ps i l hl g hg hw

/-- The output corrections and the reset of the row work use disjoint wires.
Both run after all one-hot outputs have been written. -/
def compactPrepare (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  phasePrefix k ps ++ placeRows k ps (Rows.tail ps (codedWrites k)) ++
    zip (placeRows k ps (cleanup ps (codedWrites k))) (correct k ps)
      (separated_cleanup_correct k ps) ++ erase k ps

theorem compact_prepare_run (k : ℕ) (ps : Polys (Seed k)) (ψ : Ket (RegisterFor k ps)) :
    run (compactPrepare k ps) ψ = run (prepare k ps) ψ := by
  rw [compactPrepare, prepare_split, exterior, finish]
  have placeConcat (p q : Program (Seed k ⊕ FactoryWorkFor k ps)) :
      placeRows k ps (p ++ q) = placeRows k ps p ++ placeRows k ps q := by
    have padded (v : Program (Seed k ⊕ FactoryWorkFor k ps)) :
        parallel v ([] : Program (DecoderWork k)) = v.map (parallelLayer · idle) := by cases v <;> rfl
    simp only [placeRows, padded, List.map_append]
  rw [placeConcat]
  simp only [run_append, zip_run]

theorem compact_prepare_depth (k d : ℕ) (ps : Polys (Seed k))
    (h : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ d) :
    depth (compactPrepare k ps) ≤ 6*d+17 := by
  have hu := up_depth [] (ps ++ codedWrites k) (by simp) h
  have hdn := down_depth [] (ps ++ codedWrites k) (by simp) h
  have hc := Rows.center_depth ps (codedWrites k)
  have hp := leading_bound (X := Seed k) SignedCube.uniformLayer ps (codedWrites k)
  have ho := cleanup_depth ps (codedWrites k)
  have hx := correct_depth k ps
  have he := erase_depth k ps
  have hs : depth ((down [] (ps ++ codedWrites k)).take 13) +
      depth ((down [] (ps ++ codedWrites k)).drop 13) = depth (down [] (ps ++ codedWrites k)) := by
    simpa only [depth, List.length_append] using
      congrArg List.length (List.take_append_drop 13 (down [] (ps ++ codedWrites k)))
  have ht : depth (Rows.tail ps (codedWrites k)) =
      depth ((down [] (ps ++ codedWrites k)).drop 13) := by
    rw [Rows.tail, copiedTail, parallel_depth, Schedule.tail]
    simp [depth]
  have zipped : depth (zip (placeRows k ps (cleanup ps (codedWrites k))) (correct k ps)
      (separated_cleanup_correct k ps)) ≤ 4 := by
    rw [zip_depth, place_depth]
    exact max_le ho hx
  rw [← place_depth k ps] at hp
  change depth (phasePrefix k ps) ≤ _ at hp
  rw [compactPrepare]
  simp only [show ∀ (u v : Program (RegisterFor k ps)), depth (u ++ v) = depth u + depth v
    from fun u v => List.length_append, place_depth, ht]
  omega

/-- These are the factory wires used in the first decoder clock. -/
def DecoderSide (k : ℕ) (ps : Polys (Seed k)) : RegisterFor k ps → Prop
  | .inl (.inr _) | .inr (.inl _) => True
  | _ => False

def decoderSources (k : ℕ) : DecoderWork k → Option (Site k ⊕ Seed k) :=
  fun e => some (.inl ((FastDecoder.sourceRows k e.1).get e.2))

def decoderControls (k : ℕ) : List (Site k ⊕ Seed k) :=
  Finset.univ.toList.filter fun a =>
    match a with
    | .inl _ => true
    | .inr _ => false

def decoderLoad (k : ℕ) : Layer ((Site k ⊕ Seed k) ⊕ DecoderWork k) :=
  ⟨(decoderControls k).map (Scatter.gate (decoderSources k)), by
    apply List.Pairwise.map _ _ ((Finset.nodup_toList _).filter _)
    intro a b hab
    exact Finset.disjoint_left.mpr fun w ha hb =>
      hab (Option.some.inj (((Scatter.covers (decoderSources k) a w).mp ha).symm.trans
        ((Scatter.covers (decoderSources k) b w).mp hb)))⟩

def placeDecoderLoad (k : ℕ) (ps : Polys (Seed k))
    (l : Layer ((Site k ⊕ Seed k) ⊕ DecoderWork k)) : Layer (RegisterFor k ps) :=
  (parallelLayer (l.rename (FastDecoder.layout k).toEmbedding) (idle : Layer (Scratch k ps))).rename
    (Equiv.sumAssoc _ _ _).toEmbedding

def earlyDecoder (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  [placeDecoderLoad k ps (decoderLoad k)]

private theorem erase_first (k : ℕ) (ps : Polys (Seed k)) :
    (erase k ps).take 1 = [placeDecoderLoad k ps (Scatter.layer (decoderSources k))] := rfl

private theorem early_decoder_run (k : ℕ) (ps : Polys (Seed k)) (ψ : Ket (RegisterFor k ps)) :
    run (earlyDecoder k ps) ψ = run ((erase k ps).take 1) ψ := by
  rw [earlyDecoder, erase_first, run_singleton, run_singleton]
  simp only [placeDecoderLoad, parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil,
    List.map_map, decoderLoad, decoderControls, Scatter.layer]
  have action (a : Seed k) (ξ : Ket (RegisterFor k ps)) :
      (Gate.rename (Equiv.sumAssoc _ _ _).toEmbedding
        (Gate.rename Function.Embedding.inl
          (Gate.rename (FastDecoder.layout k).toEmbedding (Scatter.gate (decoderSources k) (.inr a))))).act ξ = ξ := by
    have empty : Scatter.targets (decoderSources k) (.inr a) = ∅ := by
      ext w
      simp [Scatter.targets, decoderSources]
    unfold Scatter.gate
    simp only [Gate.rename, empty, Finset.map_empty]
    funext x
    rw [Gate.act]
    apply congrArg ξ
    funext w
    simp [flipTargets]
  generalize (Finset.univ : Finset (Site k ⊕ Seed k)).toList = cs
  induction cs generalizing ψ with
  | nil => rfl
  | cons a cs ih =>
    cases a with
    | inl a => simpa only [List.filter_cons, ite_true, List.map_cons, sweep_cons] using ih _
    | inr a =>
      simp only [List.filter_cons, Bool.false_eq_true, ite_false, List.map_cons, sweep_cons, Function.comp_apply, action]
      exact ih _

private theorem early_decoder_uses (k : ℕ) (ps : Polys (Seed k)) :
    Uses (earlyDecoder k ps) (DecoderSide k ps) := by
  let Raw : Type := (Site k ⊕ Seed k) ⊕ DecoderWork k
  let P : Raw → Prop := fun
    | .inl (.inr _) => False
    | _ => True
  have used : Uses [decoderLoad k] P := by
    intro l hl g hg w hw
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    have hc := (List.mem_filter.mp ha).2
    cases a with
    | inr a => cases hc
    | inl a =>
      cases w with
      | inr _ => trivial
      | inl j =>
        cases j with
        | inl _ => trivial
        | inr j => cases ((Scatter.covers (decoderSources k) (Sum.inl a) (Sum.inl (Sum.inr j))).mp hw)
  let Q : ((Seed k ⊕ Site k) ⊕ DecoderWork k) → Prop := fun
    | .inl (.inl _) => False
    | _ => True
  have shifted : Uses ([decoderLoad k].map (Layer.rename (FastDecoder.layout k).toEmbedding)) Q :=
    used.rename _ (by rintro ((s|a)|d) h <;> exact h)
  have empty : Uses ([] : Program (Scratch k ps)) (fun _ => False) :=
    fun _ h => (List.not_mem_nil h).elim
  exact (shifted.parallel empty).rename (Equiv.sumAssoc _ _ _).toEmbedding (by
    rintro (((a|s)|d)|u) h <;> exact h)

private theorem place_avoids_decoder (k : ℕ) (ps : Polys (Seed k))
    (p : Program (Seed k ⊕ FactoryWorkFor k ps)) (i : DecoderWork k) :
    Avoids (placeRows k ps p) (.inr (.inl i)) := by
  exact avoids_rename (rowLayout k ps).toEmbedding
    (parallel_avoids_right p [] i (avoids_empty i))

private theorem row_tail_uses (k : ℕ) (ps : Polys (Seed k)) :
    Uses (placeRows k ps (Rows.tail ps (codedWrites k)) ++ placeRows k ps (cleanup ps (codedWrites k)))
      (fun w => ¬ DecoderSide k ps w) := by
  intro l hl g hg w hw
  rcases w with ((a|i)|(j|z))
  · exact id
  · rcases List.mem_append.mp hl with h | h
    · exact fun _ => tail_avoids_site k ps i l h g hg hw
    · exact fun _ => cleanup_avoids_site k ps i l h g hg hw
  · rcases List.mem_append.mp hl with h | h
    · exact fun _ => place_avoids_decoder k ps _ j l h g hg hw
    · exact fun _ => place_avoids_decoder k ps _ j l h g hg hw
  · exact id

theorem row_tail_separate (k : ℕ) (ps : Polys (Seed k)) :
    Separate
      (placeRows k ps (Rows.tail ps (codedWrites k)) ++ placeRows k ps (cleanup ps (codedWrites k)))
      (correct k ps ++ earlyDecoder k ps) := by
  refine separate_of_uses (row_tail_uses k ps) ?_ (fun _ h e => h e)
  intro l hl g hg w hw
  rcases List.mem_append.mp hl with h | h
  · obtain ⟨i,rfl⟩ := correct_only_site k ps l h g hg w hw
    trivial
  · exact early_decoder_uses k ps l h g hg w hw

/-- The correction begins once all output pointers are written.
The decoder's first read finishes before the remaining seed-erasure clocks. -/
def earlyDecoderPrepare (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  phasePrefix k ps ++
    zip (placeRows k ps (Rows.tail ps (codedWrites k)) ++ placeRows k ps (cleanup ps (codedWrites k)))
      (correct k ps ++ earlyDecoder k ps) (row_tail_separate k ps) ++
    (erase k ps).drop 1

theorem early_decoder_prepare_run (k : ℕ) (ps : Polys (Seed k)) (ψ : Ket (RegisterFor k ps)) :
    run (earlyDecoderPrepare k ps) ψ = run (compactPrepare k ps) ψ := by
  rw [earlyDecoderPrepare, compactPrepare]
  simp only [run_append, zip_run, early_decoder_run, ← run_append ((erase k ps).take 1) ((erase k ps).drop 1),
    List.take_append_drop]

theorem early_decoder_prepare_depth (k : ℕ) (ps : Polys (Seed k))
    (h : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 7) : depth (earlyDecoderPrepare k ps) ≤ 58 := by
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
  have hcl := cleanup_depth ps (codedWrites k)
  have hco := correct_depth k ps
  have he := erase_depth k ps
  have read : depth (earlyDecoder k ps) = 1 := rfl
  have append {W : Type} [DecidableEq W] (p q : Program W) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  rw [earlyDecoderPrepare, append, append, zip_depth, append, append, place_depth, place_depth, read]
  simp only [depth, List.length_drop] at *
  omega

end

end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases
