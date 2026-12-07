module

public import DepthReduction.Efficient.FactorySharedTail23
public import DepthReduction.Efficient.ThreeLevelReflectedFactory
public import DepthReduction.Efficient.TerminalFactory23
public import DepthReduction.Efficient.SeedSpatialSplit
public import DepthReduction.Efficient.UnswitchedBridge

/-! # Exact T-clock slot membership for all 23-layer height-3 factories

Tracks the exact clock indices at which `Gate.T` can appear via `hasT`, `tClocks`,
and `TSlots S p`. Every 23-layer height-3 leaf-fused factory in `Direct99`
(`SharedTail23`, `SmallPaper23`, `ThreeLevelReflectedFactory`, `TerminalFactory23`,
and `UnswitchedBridge`) uses at most 7 T-clocks on preparation, all lying in
`prepSlots7 = {4, 7, 10, 13, 16, 19, 22}`, and at most 7 T-clocks on cleanup, all
lying in `cleanSlots7 = {0, 3, 6, 9, 12, 15, 18}`.

Also provides `spatialAtAligned`, a budget-23 spatial seed `FactorySplit` whose
preparation and cleanup T-clocks are aligned into `prepSlots7` and `cleanSlots7`
while satisfying `EntranceClocks 23` and `ExitClocks`.
-/

@[expose] public section

namespace DepthReduction.Efficient.FactoryTSlots23

open Circuit
open NativeBank FamilyPreparation Factory.TemporaryAnd
open GeneralClifford (IsClifford)
open Pairing.PreparationUndo (reverse reverse_depth Reflection reflectionProgram)
open Factory.Schedule (setup down withData copyLiterals mergeHead forestSetup setupWithPointer
  Trees Forest WriteWire PhaseWire)
open Factory.Schedule.LeafFusion (complete completeForest completeBank initializeWith
  leadingWithCenterAt finishLeafPair finishNode atNode readAndPhase readLeaves finishLeaves
  singleT singleH addLeft addRight)
open Factory.Schedule.TreeClock (tick ClockAt PhaseAt down_clock_at ExitClocks
  alignedForward alignedReverse)
open Factory.Schedule.Rows (ofPoly phasePolys phase bankCenter center)
open Factory.Schedule.Rows.CodedPlacement.WithPhases (placeRows rowLayout)
open Factory.Schedule.Rows.CodedPlacement.WithPhases.SharedTail (maskedPhase maskedBank
  maskedCenter)
open Factory.Schedule.Rows.CodedPlacement.WithPhases.SharedTail23
open Factory.SmallPaper23
open Relay.EntrancePrefill (EntranceClocks)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

local instance tslotsSeedEq (k : ℕ) : DecidableEq (Factory.Schedule.Rows.CodedPlacement.Seed k) :=
  Factory.FastDecoder.seedEq k

local instance tslotsSiteEq (k : ℕ) : DecidableEq (Factory.Schedule.Rows.CodedPlacement.Site k) :=
  Factory.FastDecoder.siteEq k

/-! ## 1. Core `hasT`, `tClocks`, `TSlots` definitions and closure lemmas -/

/-- Whether a clock layer contains any `T` gate. -/
def hasT {W : Type} [DecidableEq W] (l : Layer W) : Bool :=
  l.gates.any (fun g => match g with | .T _ => true | _ => false)

/-- Number of clock layers in a program that contain at least one `T` gate. -/
def tClocks {W : Type} [DecidableEq W] (p : Program W) : ℕ :=
  (p.filter hasT).length

/-- Every `T`-bearing clock index of `p` lies in the finite slot set `S`. -/
def TSlots {W : Type} [DecidableEq W] (S : Finset ℕ) (p : Program W) : Prop :=
  ∀ i, hasT (p.getD i idle) = true → i ∈ S

section CoreLemmas

variable {W A B : Type} [DecidableEq W] [DecidableEq A] [DecidableEq B]

@[simp] theorem hasT_idle : hasT (idle : Layer W) = false := rfl

theorem hasT_eq_true_iff {l : Layer W} :
    hasT l = true ↔ ∃ q, Gate.T q ∈ l.gates := by
  simp only [hasT, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, h⟩
    cases g with
    | T q => exact ⟨q, hg⟩
    | H _ | S _ | cnot _ _ _ | fanout _ _ _ => simp at h
  · rintro ⟨q, hq⟩
    exact ⟨.T q, hq, rfl⟩

theorem hasT_eq_false_iff {l : Layer W} :
    hasT l = false ↔ ∀ g ∈ l.gates, ∀ q, g ≠ Gate.T q := by
  simp only [hasT, List.any_eq_false]
  constructor
  · intro h g hg q hq
    subst hq
    exact h (.T q) hg rfl
  · intro h g hg
    cases g with
    | T q => exact (h (.T q) hg q rfl).elim
    | H _ | S _ | cnot _ _ _ | fanout _ _ _ => simp

@[simp] theorem hasT_rename (e : A ↪ B) (l : Layer A) :
    hasT (l.rename e) = hasT l := by
  simp only [hasT, Layer.rename, List.any_map]
  apply List.any_congr rfl
  intro g
  cases g <;> rfl

@[simp] theorem hasT_reversed (l : Layer W) :
    hasT (Inverse.reversed l) = hasT l := by
  simp only [hasT, Inverse.reversed]
  exact List.any_reverse

@[simp] theorem hasT_parallelLayer (l : Layer A) (r : Layer B) :
    hasT (parallelLayer l r) = (hasT l || hasT r) := by
  unfold hasT parallelLayer
  rw [List.any_append]
  exact congrArg₂ (· || ·) (hasT_rename _ l) (hasT_rename _ r)

theorem hasT_of_clifford {p : Program W} (h : IsClifford p) {l : Layer W} (hl : l ∈ p) :
    hasT l = false :=
  hasT_eq_false_iff.mpr (h l hl)

theorem hasT_of_reflection {l : Layer W} (h : ∀ g ∈ l.gates, Reflection g) :
    hasT l = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  subst hq
  exact h (.T q) hg

theorem getD_eq_getElem?_getD (p : Program W) (i : ℕ) :
    p.getD i idle = p[i]?.getD idle := by
  simp [List.getD]

theorem tick_eq_getD (p : Program W) (i : ℕ) :
    tick p i = p.getD i idle := by
  rw [Relay.EntrancePrefill.tick_eq_getD, getD_eq_getElem?_getD]

theorem getD_of_length_le (p : Program W) {i : ℕ} (hi : p.length ≤ i) :
    p.getD i idle = idle := by
  rw [getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

theorem getD_rename (e : A ↪ B) (p : Program A) (i : ℕ) :
    (p.map (Layer.rename e)).getD i idle = (p.getD i idle).rename e := by
  rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD, List.getElem?_map]
  cases p[i]? <;> rfl

theorem getD_parallel (p : Program A) (q : Program B) (i : ℕ) :
    (parallel p q).getD i idle = parallelLayer (p.getD i idle) (q.getD i idle) := by
  rw [← tick_eq_getD, ← tick_eq_getD, ← tick_eq_getD]
  exact Relay.EntrancePrefill.tick_parallel p q i

theorem getD_append_left (p q : Program W) {i : ℕ} (hi : i < p.length) :
    (p ++ q).getD i idle = p.getD i idle := by
  rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_right (p q : Program W) {i : ℕ} (hi : p.length ≤ i) :
    (p ++ q).getD i idle = q.getD (i - p.length) idle := by
  rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem getD_reverse (p : Program W) {i : ℕ} (hi : i < p.length) :
    (reverse p).getD i idle = Inverse.reversed (p.getD (p.length - 1 - i) idle) := by
  rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD, reverse, List.getElem?_map,
    List.getElem?_reverse hi]
  cases p[p.length - 1 - i]? <;> rfl

/-! ### `tClocks` lemmas -/

@[simp] theorem tClocks_nil : tClocks ([] : Program W) = 0 := rfl

theorem tClocks_cons (l : Layer W) (p : Program W) :
    tClocks (l :: p) = (if hasT l then 1 else 0) + tClocks p := by
  unfold tClocks
  cases h : hasT l <;> simp [h, Nat.add_comm]

theorem tClocks_append (p q : Program W) :
    tClocks (p ++ q) = tClocks p + tClocks q := by
  simp [tClocks, List.filter_append]

theorem tClocks_rename (e : A ↪ B) (p : Program A) :
    tClocks (p.map (Layer.rename e)) = tClocks p := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    simp [tClocks_cons, hasT_rename, ih]

theorem tClocks_reverse (p : Program W) :
    tClocks (reverse p) = tClocks p := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    simp only [reverse, List.reverse_cons, List.map_append, List.map_singleton,
      tClocks_append, tClocks_cons, tClocks_nil, Nat.add_zero, hasT_reversed] at ih ⊢
    rw [ih, Nat.add_comm]

theorem tClocks_of_clifford {p : Program W} (h : IsClifford p) :
    tClocks p = 0 := by
  unfold tClocks
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro l hl
  simp [hasT_of_clifford h hl]

private theorem tClocks_eq_card_filter (p : Program W) :
    tClocks p = ((Finset.range p.length).filter (fun i => hasT (p.getD i idle) = true)).card := by
  induction p using List.reverseRecOn with
  | nil => simp [tClocks]
  | append_singleton p l ih =>
    rw [tClocks_append, ih, List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.filter_insert]
    have hnot : p.length ∉ (Finset.range p.length).filter (fun i => hasT ((p ++ [l]).getD i idle) = true) := by
      simp
    have hcongr : (Finset.range p.length).filter (fun i => hasT ((p ++ [l]).getD i idle) = true) =
        (Finset.range p.length).filter (fun i => hasT (p.getD i idle) = true) := by
      apply Finset.filter_congr
      intro i hi
      rw [getD_append_left p [l] (Finset.mem_range.mp hi)]
    have hlast : (p ++ [l]).getD p.length idle = l := by
      rw [getD_append_right p [l] le_rfl]
      simp [List.getD]
    rw [hlast]
    cases hl : hasT l with
    | false =>
      simp only [tClocks_cons, tClocks_nil, hl, Bool.false_eq_true, ite_false, Nat.add_zero, hcongr]
    | true =>
      rw [ite_eq_left rfl, Finset.card_insert_of_notMem hnot, hcongr]
      simp [tClocks_cons, tClocks_nil, hl]

theorem tClocks_le_card {S : Finset ℕ} {p : Program W} (h : TSlots S p) :
    tClocks p ≤ S.card := by
  rw [tClocks_eq_card_filter]
  exact Finset.card_le_card fun i hi => h i (Finset.mem_filter.mp hi).2

theorem tClocks_parallel_left_clifford {p : Program A} {q : Program B}
    (hp : IsClifford p) : tClocks (parallel p q) = tClocks q := by
  induction p generalizing q with
  | nil =>
    change tClocks (q.map (parallelLayer (idle : Layer A))) = tClocks q
    induction q with
    | nil => rfl
    | cons r q ihq =>
      simp [tClocks_cons, hasT_parallelLayer, ihq]
  | cons l p ih =>
    have hl : hasT l = false := hasT_of_clifford hp (by simp)
    have hp' : IsClifford p := fun r hr => hp r (List.mem_cons_of_mem l hr)
    cases q with
    | nil =>
      change tClocks (parallelLayer l (idle : Layer B) :: p.map (parallelLayer · idle)) = 0
      rw [tClocks_cons, hasT_parallelLayer, hl, hasT_idle]
      simp only [Bool.or_self, Bool.false_eq_true, ite_false, Nat.zero_add]
      have hsub : IsClifford (p.map (parallelLayer · (idle : Layer B))) := by
        intro r hr
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        have hu0 : hasT u = false := hasT_of_clifford hp' hu
        exact hasT_eq_false_iff.mp (by rw [hasT_parallelLayer, hu0, hasT_idle]; rfl)
      exact tClocks_of_clifford hsub
    | cons r q =>
      change tClocks (parallelLayer l r :: parallel p q) = tClocks (r :: q)
      rw [tClocks_cons, tClocks_cons, hasT_parallelLayer, hl, Bool.false_or, ih hp']

theorem tClocks_parallel_right_clifford {p : Program A} {q : Program B}
    (hq : IsClifford q) : tClocks (parallel p q) = tClocks p := by
  have hmap : ∀ ps : Program A, tClocks (ps.map (parallelLayer · (idle : Layer B))) = tClocks ps := by
    intro ps
    induction ps with
    | nil => rfl
    | cons u ps ihp =>
      simp [tClocks_cons, hasT_parallelLayer, ihp]
  induction p generalizing q with
  | nil =>
    change tClocks (q.map (parallelLayer (idle : Layer A))) = 0
    apply tClocks_of_clifford
    intro r hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    have hu0 : hasT u = false := hasT_of_clifford hq hu
    exact hasT_eq_false_iff.mp (by rw [hasT_parallelLayer, hasT_idle, hu0]; rfl)
  | cons l p ih =>
    cases q with
    | nil =>
      change tClocks (parallelLayer l (idle : Layer B) :: p.map (parallelLayer · idle)) =
        tClocks (l :: p)
      rw [tClocks_cons, tClocks_cons, hasT_parallelLayer, hasT_idle, Bool.or_false, hmap p]
    | cons r q =>
      have hr : hasT r = false := hasT_of_clifford hq (by simp)
      have hq' : IsClifford q := fun u hu => hq u (List.mem_cons_of_mem r hu)
      change tClocks (parallelLayer l r :: parallel p q) = tClocks (l :: p)
      rw [tClocks_cons, tClocks_cons, hasT_parallelLayer, hr, Bool.or_false, ih hq']

theorem tClocks_take_le (k : ℕ) (p : Program W) :
    tClocks (p.take k) ≤ tClocks p := by
  have h := congrArg tClocks (List.take_append_drop k p)
  rw [tClocks_append] at h
  omega

theorem tClocks_replicate_idle (k : ℕ) :
    tClocks (List.replicate k (idle : Layer W)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, tClocks_cons, hasT_idle]
    simpa using ih

theorem tClocks_padRight (p : Program W) (k : ℕ) :
    tClocks (p ++ List.replicate k idle) = tClocks p := by
  rw [tClocks_append, tClocks_replicate_idle, Nat.add_zero]

theorem tClocks_padLeft (p : Program W) (k : ℕ) :
    tClocks (List.replicate k idle ++ p) = tClocks p := by
  rw [tClocks_append, tClocks_replicate_idle, Nat.zero_add]

/-! ### `TSlots` closure lemmas -/

theorem TSlots.nil {S : Finset ℕ} : TSlots S ([] : Program W) := by
  intro i hi
  simp [List.getD] at hi

theorem TSlots.clifford {S : Finset ℕ} {p : Program W} (h : IsClifford p) :
    TSlots S p := by
  intro i hi
  rw [getD_eq_getElem?_getD] at hi
  cases hp : p[i]? with
  | none => simp [hp] at hi
  | some l =>
    have hmem : l ∈ p := List.mem_of_getElem? hp
    simp [hp, hasT_of_clifford h hmem] at hi

theorem TSlots.mono {S T : Finset ℕ} {p : Program W} (hST : S ⊆ T) (hp : TSlots S p) :
    TSlots T p :=
  fun i hi => hST (hp i hi)

theorem TSlots.parallel {S : Finset ℕ} {p : Program A} {q : Program B}
    (hp : TSlots S p) (hq : TSlots S q) :
    TSlots S (Circuit.parallel p q) := by
  intro i hi
  rw [getD_parallel, hasT_parallelLayer, Bool.or_eq_true] at hi
  rcases hi with h | h
  · exact hp i h
  · exact hq i h

theorem TSlots.rename {S : Finset ℕ} {p : Program A}
    (hp : TSlots S p) (e : A ↪ B) :
    TSlots S (p.map (Layer.rename e)) := by
  intro i hi
  rw [getD_rename, hasT_rename] at hi
  exact hp i hi

theorem TSlots.append {S T : Finset ℕ} {p q : Program W}
    (hp : TSlots S p) (hq : TSlots T q) :
    TSlots (S ∪ T.image (p.length + ·)) (p ++ q) := by
  intro i hi
  by_cases hlt : i < p.length
  · rw [getD_append_left p q hlt] at hi
    exact Finset.mem_union_left _ (hp i hi)
  · have hge : p.length ≤ i := Nat.le_of_not_lt hlt
    rw [getD_append_right p q hge] at hi
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i - p.length, hq _ hi, ?_⟩)
    omega

theorem TSlots.padRight {S : Finset ℕ} {p : Program W}
    (hp : TSlots S p) (k : ℕ) :
    TSlots S (p ++ List.replicate k idle) := by
  intro i hi
  by_cases hlt : i < p.length
  · rw [getD_append_left p _ hlt] at hi
    exact hp i hi
  · have hge : p.length ≤ i := Nat.le_of_not_lt hlt
    rw [getD_append_right p _ hge, getD_eq_getElem?_getD] at hi
    by_cases hk : i - p.length < k
    · rw [List.getElem?_replicate] at hi
      simp [hk] at hi
    · rw [List.getElem?_eq_none (by simp; omega)] at hi
      simp at hi

theorem TSlots.padLeft {S : Finset ℕ} {p : Program W}
    (hp : TSlots S p) (k : ℕ) :
    TSlots (S.image (k + ·)) (List.replicate k idle ++ p) := by
  intro i hi
  by_cases hlt : i < k
  · rw [getD_append_left _ p (by simp [hlt]), getD_eq_getElem?_getD, List.getElem?_replicate] at hi
    simp [hlt] at hi
  · have hge : k ≤ i := Nat.le_of_not_lt hlt
    rw [getD_append_right _ p (by simp [hge]), List.length_replicate] at hi
    exact Finset.mem_image.mpr ⟨i - k, hp _ hi, by omega⟩

theorem TSlots.reverse_of_length {S : Finset ℕ} {p : Program W} {n : ℕ}
    (hlen : p.length = n) (hp : TSlots S p) :
    TSlots ((S.filter (· < n)).image (fun j => n - 1 - j)) (reverse p) := by
  intro i hi
  by_cases hlt : i < p.length
  · rw [getD_reverse p hlt, hasT_reversed] at hi
    have hj : p.length - 1 - i ∈ S := hp _ hi
    refine Finset.mem_image.mpr ⟨n - 1 - i, Finset.mem_filter.mpr ⟨hlen ▸ hj, by omega⟩, ?_⟩
    omega
  · have hge : (reverse p).length ≤ i := by
      have hr : (reverse p).length = p.length := reverse_depth p
      omega
    rw [getD_of_length_le (reverse p) hge] at hi
    simp at hi

theorem TSlots.runTogether {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    {S : Finset ℕ} (p : (i : I) → Program (W i)) (is : List I)
    (h : ∀ i ∈ is, TSlots S (p i)) :
    TSlots S (FamilyPreparation.runTogether W p is) := by
  induction is with
  | nil => exact TSlots.nil
  | cons i is ih =>
    exact (h i (by simp)).parallel (ih fun j hj => h j (by simp [hj]))

set_option linter.style.haveILetI false in
theorem TSlots.placement {S_w Q W X : Type} [DecidableEq S_w] [DecidableEq Q]
    [DecidableEq W] [DecidableEq X] {T : Finset ℕ}
    (e : (S_w ⊕ W) ↪ X) {p : Program ((S_w ⊕ Q) ⊕ W)} (hp : TSlots T p) :
    TSlots T (Factory.Placement.program e p) := by
  letI : DecidableEq (Factory.Placement.Unused e) :=
    inferInstanceAs (DecidableEq {i : X // i ∉ Set.range e})
  letI : DecidableEq (((S_w ⊕ Q) ⊕ W) ⊕ Factory.Placement.Unused e) :=
    @instDecidableEqSum _ _ inferInstance inferInstance
  unfold Factory.Placement.program
  exact (hp.parallel TSlots.nil).rename _

end CoreLemmas

/-! ## 2. Concrete T-clock slot sets -/

/-- Exact 7 T-clock slots used by all 23-layer height-3 factory preparations. -/
def prepSlots7 : Finset ℕ := {4, 7, 10, 13, 16, 19, 22}

/-- Exact 7 T-clock slots used by all 23-layer height-3 factory cleanups. -/
def cleanSlots7 : Finset ℕ := {0, 3, 6, 9, 12, 15, 18}

/-- 8 preparation T-clock slots (7 factory prep slots plus the relay entrance slot 30). -/
def prepSlots8 : Finset ℕ := {4, 7, 10, 13, 16, 19, 22, 30}

/-- 8 cleanup T-clock slots (relay exit slot 7 plus the 7 factory cleanup slots shifted by 19). -/
def unprepSlots8 : Finset ℕ := {7, 19, 22, 25, 28, 31, 34, 37}

theorem prepSlots7_card : prepSlots7.card = 7 := by decide
theorem cleanSlots7_card : cleanSlots7.card = 7 := by decide
theorem prepSlots8_card : prepSlots8.card = 8 := by decide
theorem unprepSlots8_card : unprepSlots8.card = 8 := by decide

/-! ## 3. Exact depths and T-clock slots of height-3 leaf-fused row factories -/

section LeafFusedAnalysis

/-! ### 3a. Exact depth of `runTogether` and maximum tree heights -/

private theorem runTogether_depth_eq {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (is : List I) :
    depth (FamilyPreparation.runTogether W p is) =
      is.foldr (fun i acc => max (depth (p i)) acc) 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change depth (parallel (p i) (FamilyPreparation.runTogether W p is)) = _
    rw [parallel_depth, ih, List.foldr_cons]

private theorem foldr_max_const {I : Type} (f : I → ℕ) (is : List I) (c : ℕ)
    (hne : is ≠ []) (h : ∀ i ∈ is, f i = c) :
    is.foldr (fun i acc => max (f i) acc) 0 = c := by
  induction is with
  | nil => exact (hne rfl).elim
  | cons a is ih =>
    rw [List.foldr_cons, h a (by simp)]
    cases is with
    | nil => simp
    | cons b is' =>
      rw [ih (List.cons_ne_nil b is') (fun i hi => h i (List.mem_cons_of_mem a hi)), max_self]

private theorem queries_ne_nil : queries ≠ [] := by
  simp [queries, group]

/-- Maximum height of any tree in a forest (`0` if empty or all leaves). -/
def forestMaxHeight {A : Type} (ts : Trees A) : ℕ :=
  ts.foldr (fun t acc => max t.height acc) 0

/-- Maximum height of any tree across a list of forests (`0` if empty or all leaves). -/
def rowsMaxHeight {A : Type} (rows : List (Trees A)) : ℕ :=
  rows.foldr (fun ts acc => max (forestMaxHeight ts) acc) 0

private theorem forestMaxHeight_le {A : Type} (ts : Trees A) (d : ℕ)
    (h : ∀ t ∈ ts, t.height ≤ d) : forestMaxHeight ts ≤ d := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    rw [forestMaxHeight, List.foldr_cons]
    exact max_le (h t (by simp)) (ih fun u hu => h u (by simp [hu]))

private theorem rowsMaxHeight_le {A : Type} (rows : List (Trees A)) (d : ℕ)
    (h : ∀ ts ∈ rows, ∀ t ∈ ts, t.height ≤ d) : rowsMaxHeight rows ≤ d := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons ts rows ih =>
    rw [rowsMaxHeight, List.foldr_cons]
    exact max_le (forestMaxHeight_le ts d (h ts (by simp)))
      (ih fun us hus => h us (by simp [hus]))

private theorem le_forestMaxHeight {A : Type} {ts : Trees A} {t : AndTree A}
    (ht : t ∈ ts) : t.height ≤ forestMaxHeight ts := by
  induction ts with
  | nil => exact (List.not_mem_nil ht).elim
  | cons u ts ih =>
    rw [forestMaxHeight, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact (ih hmem).trans (Nat.le_max_right _ _)

private theorem le_rowsMaxHeight {A : Type} {rows : List (Trees A)} {ts : Trees A} {t : AndTree A}
    (hts : ts ∈ rows) (ht : t ∈ ts) : t.height ≤ rowsMaxHeight rows := by
  induction rows with
  | nil => exact (List.not_mem_nil hts).elim
  | cons us rows ih =>
    rw [rowsMaxHeight, List.foldr_cons]
    rcases List.mem_cons.mp hts with rfl | hmem
    · exact (le_forestMaxHeight ht).trans (Nat.le_max_left _ _)
    · exact (ih hmem).trans (Nat.le_max_right _ _)

/-! ### 3b. Piece 1: `(initializeWith seed rows).take 2` is Clifford with exact length 2 -/

private theorem spreadHadamards_clifford {L R : Type} [DecidableEq L] [DecidableEq R] :
    IsClifford (spreadHadamards (L := L) (R := R)) := by
  unfold spreadHadamards
  apply CubicStage.clifford_parallel _ _ (by simp [IsClifford])
  apply Efficient.FamilyClocks.together_clifford
  intro _ l hl g hg q hq
  obtain rfl := List.mem_singleton.mp hl
  obtain rfl := List.mem_singleton.mp hg
  cases hq

private theorem prepare_clifford {L R : Type} [DecidableEq L] [DecidableEq R]
    [Fintype (Wire L R)] :
    IsClifford (Factory.TemporaryAnd.prepare (L := L) (R := R)) := by
  unfold Factory.TemporaryAnd.prepare
  apply CubicStage.clifford_append _ spreadHadamards_clifford
  intro l hl g hg q hq
  simp only [serial, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · obtain rfl := List.mem_singleton.mp hg
    cases hq
  · obtain rfl := List.mem_singleton.mp hg
    cases hq

private theorem tree_setup_clifford {A : Type} (t : AndTree A) :
    IsClifford (Factory.Schedule.TreeSetup.setup t) := by
  induction t with
  | leaf _ =>
    intro l hl g hg q hq
    simp only [Factory.Schedule.TreeSetup.setup, serial, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact (List.not_mem_nil hg).elim
    · exact (List.not_mem_nil hg).elim
    · obtain rfl := List.mem_singleton.mp hg
      cases hq
  | node l r hl hr =>
    change IsClifford (Factory.Schedule.setupNode _ _)
    unfold Factory.Schedule.setupNode
    apply CubicStage.map_clifford
    apply CubicStage.clifford_parallel _ _ prepare_clifford
    exact Efficient.FamilyClocks.together_clifford _ _ _ fun _ =>
      CubicStage.clifford_parallel _ _ hl hr

private theorem setupWithPointer_clifford {W : Type} [DecidableEq W] {p : Program W}
    (hp : IsClifford p) : IsClifford (setupWithPointer p) := by
  unfold setupWithPointer
  apply CubicStage.clifford_parallel
  · intro l hl g hg q hq
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp hg
    cases hq
  · exact CubicStage.clifford_parallel _ _ hp (by simp [IsClifford])

private theorem setup_clifford {A : Type} (ps : Trees A) (ws : List (Trees A)) :
    IsClifford (setup ps ws) := by
  unfold setup
  apply CubicStage.clifford_parallel
  · exact Efficient.FamilyClocks.together_clifford _ _ _ fun t =>
      setupWithPointer_clifford (tree_setup_clifford t)
  · exact Efficient.FamilyClocks.together_clifford _ _ _ fun ts =>
      setupWithPointer_clifford (Efficient.FamilyClocks.together_clifford _ _ _ fun t =>
        tree_setup_clifford t)

private theorem initializeWith_clifford {X : Type} [Fintype X] [DecidableEq X]
    (seed : Layer X) (hseed : hasT seed = false) (rows : List (Trees X)) :
    IsClifford (initializeWith seed rows) := by
  have hsetup : IsClifford (setup ([] : Trees X) rows) := setup_clifford [] rows
  have hhead : hasT ((setup ([] : Trees X) rows).headD idle) = false := by
    cases hs : setup ([] : Trees X) rows with
    | nil => rfl
    | cons l rest =>
      exact hasT_of_clifford hsetup (by rw [hs]; simp)
  have hpar : IsClifford (parallel ([] : Program X) (setup [] rows)) :=
    CubicStage.clifford_parallel _ _ (by simp [IsClifford]) hsetup
  have hdrop : IsClifford ((parallel ([] : Program X) (setup [] rows)).drop 1) :=
    fun l hl => hpar l (List.mem_of_mem_drop hl)
  have hcopy : hasT (copyLiterals ([] : Trees X) rows) = false :=
    hasT_of_clifford (CubicStage.scatter_clifford (Factory.Schedule.workOrigin ([] : Trees X) rows))
      (by simp [copyLiterals])
  unfold initializeWith
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl'
  · exact hasT_eq_false_iff.mp (by rw [hasT_parallelLayer, hseed, hhead]; rfl)
  · unfold mergeHead at hl'
    rcases List.mem_cons.mp hl' with rfl | htail
    · have hdropHead : hasT (((parallel ([] : Program X) (setup [] rows)).drop 1).headD idle) = false := by
        cases hd : (parallel ([] : Program X) (setup [] rows)).drop 1 with
        | nil => rfl
        | cons r _ => exact hasT_of_clifford hdrop (by rw [hd]; simp)
      exact hasT_eq_false_iff.mp (by
        unfold hasT
        dsimp only
        rw [List.any_append]
        change (hasT (copyLiterals [] rows) ||
          hasT (((parallel ([] : Program X) (setup [] rows)).drop 1).headD idle)) = false
        rw [hcopy, hdropHead]
        rfl)
    · exact hdrop l (List.mem_of_mem_tail htail)

private theorem initializeWith_take_two_length {X : Type} [Fintype X] [DecidableEq X]
    (seed : Layer X) (rows : List (Trees X)) :
    ((initializeWith seed rows).take 2).length = 2 := by
  unfold initializeWith mergeHead
  simp

private theorem initializeWith_take_two_clifford {X : Type} [Fintype X] [DecidableEq X]
    (seed : Layer X) (hseed : hasT seed = false) (rows : List (Trees X)) :
    IsClifford ((initializeWith seed rows).take 2) :=
  fun l hl => initializeWith_clifford seed hseed rows l (List.mem_of_mem_take hl)

/-! ### 3c. Piece 2: `complete`, `completeForest`, `completeBank` exact depth and T slots -/

private theorem readAndPhase_hasT (q : Query) (i : ℕ)
    (hi : hasT ((readAndPhase q).getD i idle) = true) : i = 2 := by
  rcases q with ⟨l, r, f, s⟩
  match i with
  | 0 => cases l <;> simp [readAndPhase, readLeaves, addLeft, serial, List.getD, hasT, idle] at hi
  | 1 => cases r <;> simp [readAndPhase, readLeaves, addRight, serial, List.getD, hasT, idle] at hi
  | 2 => rfl
  | k + 3 =>
    have hge : (readAndPhase ⟨l, r, f, s⟩).length ≤ k + 3 := by
      have : (readAndPhase ⟨l, r, f, s⟩).length = 3 := rfl
      omega
    rw [getD_of_length_le _ hge] at hi
    simp at hi

private theorem finishLeafPair_depth_eq : depth finishLeafPair = 3 := by
  rw [finishLeafPair, parallel_depth, show depth ([] : Program Unit) = 0 from rfl, Nat.zero_max,
    runTogether_depth_eq]
  exact foldr_max_const _ queries 3 queries_ne_nil (fun _ _ => rfl)

private theorem finishLeafPair_hasT (i : ℕ)
    (hi : hasT (finishLeafPair.getD i idle) = true) : i = 2 := by
  have hslot : TSlots {2} finishLeafPair := by
    unfold finishLeafPair
    exact TSlots.nil.parallel (TSlots.runTogether _ _ _ fun q _ j hj =>
      Finset.mem_singleton.mpr (readAndPhase_hasT q j hj))
  exact Finset.mem_singleton.mp (hslot i hi)

private theorem forwardPort_depth_eq {L R : Type} [DecidableEq L] [DecidableEq R]
    [Fintype L] [Fintype R] (useL : L → Bool) (useR : R → Bool) (q : Query) :
    depth (forwardPort useL useR q) = 3 := rfl

private theorem forwardPort_hasT {L R : Type} [DecidableEq L] [DecidableEq R]
    [Fintype L] [Fintype R] (useL : L → Bool) (useR : R → Bool) (q : Query) (i : ℕ)
    (hi : hasT ((forwardPort useL useR q).getD i idle) = true) : i = 2 := by
  match i with
  | 0 => simp [forwardPort, serial, fan, List.getD, hasT] at hi
  | 1 => simp [forwardPort, serial, had, List.getD, hasT] at hi
  | 2 => rfl
  | k + 3 =>
    have hge : (forwardPort useL useR q).length ≤ k + 3 := by
      have : (forwardPort useL useR q).length = 3 := rfl
      omega
    rw [getD_of_length_le _ hge] at hi
    simp at hi

private theorem forward_depth_eq {L R : Type} [DecidableEq L] [DecidableEq R]
    [Fintype L] [Fintype R] (useL : L → Bool) (useR : R → Bool) :
    depth (forward useL useR) = 3 := by
  rw [forward, parallel_depth, show depth ([] : Program Unit) = 0 from rfl, Nat.zero_max,
    runTogether_depth_eq]
  exact foldr_max_const _ queries 3 queries_ne_nil (fun q _ => forwardPort_depth_eq useL useR q)

private theorem forward_hasT {L R : Type} [DecidableEq L] [DecidableEq R]
    [Fintype L] [Fintype R] (useL : L → Bool) (useR : R → Bool) (i : ℕ)
    (hi : hasT ((forward useL useR).getD i idle) = true) : i = 2 := by
  have hslot : TSlots {2} (forward useL useR) := by
    unfold forward
    exact TSlots.nil.parallel (TSlots.runTogether _ _ _ fun q _ j hj =>
      Finset.mem_singleton.mpr (forwardPort_hasT useL useR q j hj))
  exact Finset.mem_singleton.mp (hslot i hi)

private theorem spreadHadamards_depth_eq {L R : Type} [DecidableEq L] [DecidableEq R] :
    depth (spreadHadamards (L := L) (R := R)) = 1 := by
  rw [spreadHadamards, parallel_depth, show depth ([] : Program Unit) = 0 from rfl, Nat.zero_max,
    runTogether_depth_eq]
  exact foldr_max_const _ queries 1 queries_ne_nil (fun _ _ => rfl)

private theorem atNode_spread_depth_eq {L R : Type} [DecidableEq L] [DecidableEq R]
    (p : Program L) (q : Program R) :
    depth (atNode spreadHadamards p q) = max 1 (max (depth p) (depth q)) := by
  unfold atNode
  simp only [depth, List.length_map]
  change depth (parallel (spreadHadamards (L := Empty) (R := Empty)) _) = _
  rw [parallel_depth, spreadHadamards_depth_eq, runTogether_depth_eq,
    foldr_max_const _ queries (max (depth p) (depth q)) queries_ne_nil
      (fun _ _ => parallel_depth p q)]
  rfl

private theorem atNode_spread_hasT {L R : Type} [DecidableEq L] [DecidableEq R]
    (p : Program L) (q : Program R) (i : ℕ)
    (hi : hasT ((atNode spreadHadamards p q).getD i idle) = true) :
    hasT (p.getD i idle) = true ∨ hasT (q.getD i idle) = true := by
  unfold atNode at hi
  rw [getD_rename, hasT_rename, getD_parallel, hasT_parallelLayer] at hi
  have hc : hasT ((spreadHadamards (L := Empty) (R := Empty)).getD i idle) = false := by
    rw [getD_eq_getElem?_getD]
    cases hs : (spreadHadamards (L := Empty) (R := Empty))[i]? with
    | none => rfl
    | some l => exact hasT_of_clifford spreadHadamards_clifford (List.mem_of_getElem? hs)
  rw [hc, Bool.false_or] at hi
  have hrun : ∀ is : List Query,
      hasT ((FamilyPreparation.runTogether (fun _ : Query => L ⊕ R)
        (fun _ => parallel p q) is).getD i idle) = true →
      hasT (p.getD i idle) = true ∨ hasT (q.getD i idle) = true := by
    intro is
    induction is with
    | nil => intro h; simp [FamilyPreparation.runTogether, List.getD] at h
    | cons _ is ih =>
      intro h
      change hasT ((parallel (parallel p q) _).getD i idle) = true at h
      rw [getD_parallel, hasT_parallelLayer, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rw [getD_parallel, hasT_parallelLayer, Bool.or_eq_true] at h1
        exact h1
      · exact ih h2
  exact hrun queries hi

private theorem complete_leaf_hasT {A : Type} (a : A) (i : ℕ) :
    hasT ((complete (.leaf a)).getD i idle) = false := by
  match i with
  | 0 => rfl
  | k + 1 => rfl

private theorem complete_depth_and_hasT {A : Type} (t : AndTree A) :
    (t.height = 0 → depth (complete t) = 1) ∧
    (1 ≤ t.height → depth (complete t) = 3 * t.height) ∧
    (∀ i, hasT ((complete t).getD i idle) = true → i % 3 = 2 ∧ i < 3 * t.height) := by
  induction t with
  | leaf a =>
    refine ⟨fun _ => rfl, fun h => by simp [AndTree.height] at h, fun i hi => ?_⟩
    rw [complete_leaf_hasT] at hi
    simp at hi
  | node l r hl hr =>
    have hstep (nonleaf : 1 ≤ max l.height r.height) :
        depth (finishNode l r (complete l) (complete r)) = 3 * (AndTree.node l r).height ∧
        ∀ i, hasT ((finishNode l r (complete l) (complete r)).getD i idle) = true →
          i % 3 = 2 ∧ i < 3 * (AndTree.node l r).height := by
      have hmax_depth : max (depth (complete l)) (depth (complete r)) = 3 * max l.height r.height := by
        by_cases hzl : l.height = 0
        · by_cases hzr : r.height = 0
          · omega
          · rw [hl.1 hzl, hr.2.1 (by omega)]
            omega
        · by_cases hzr : r.height = 0
          · rw [hl.2.1 (by omega), hr.1 hzr]
            omega
          · rw [hl.2.1 (by omega), hr.2.1 (by omega)]
            omega
      have hnode_len : (atNode spreadHadamards (complete l) (complete r)).length =
          3 * max l.height r.height := by
        change depth (atNode spreadHadamards (complete l) (complete r)) = _
        rw [atNode_spread_depth_eq, hmax_depth]
        omega
      have hfin_depth : depth (finishNode l r (complete l) (complete r)) =
          3 * (AndTree.node l r).height := by
        unfold finishNode
        change (atNode spreadHadamards (complete l) (complete r) ++
          forward (Tree.maskOn l) (Tree.maskOn r)).length = _
        rw [List.length_append, hnode_len]
        have hf : (forward (Tree.maskOn l) (Tree.maskOn r)).length = 3 := forward_depth_eq _ _
        rw [hf, AndTree.height]
        omega
      refine ⟨hfin_depth, fun i hi => ?_⟩
      unfold finishNode at hi
      by_cases hlt : i < (atNode spreadHadamards (complete l) (complete r)).length
      · rw [getD_append_left _ _ hlt] at hi
        rcases atNode_spread_hasT (complete l) (complete r) i hi with h1 | h2
        · obtain ⟨hmod, hlt'⟩ := hl.2.2 i h1
          exact ⟨hmod, by simp only [AndTree.height]; omega⟩
        · obtain ⟨hmod, hlt'⟩ := hr.2.2 i h2
          exact ⟨hmod, by simp only [AndTree.height]; omega⟩
      · have hge : (atNode spreadHadamards (complete l) (complete r)).length ≤ i :=
          Nat.le_of_not_lt hlt
        rw [getD_append_right _ _ hge] at hi
        have heq := forward_hasT (Tree.maskOn l) (Tree.maskOn r) _ hi
        rw [hnode_len] at hge heq
        simp only [AndTree.height]
        omega
    cases l with
    | leaf a =>
      cases r with
      | leaf b =>
        refine ⟨fun h => by simp [AndTree.height] at h,
          fun _ => finishLeafPair_depth_eq,
          fun i hi => ?_⟩
        have h2 := finishLeafPair_hasT i hi
        subst h2
        simp [AndTree.height]
      | node r₁ r₂ =>
        have hs := hstep (by simp [AndTree.height])
        exact ⟨fun h => by simp [AndTree.height] at h, fun _ => hs.1, hs.2⟩
    | node l₁ l₂ =>
      cases r with
      | leaf b =>
        have hs := hstep (by simp [AndTree.height])
        exact ⟨fun h => by simp [AndTree.height] at h, fun _ => hs.1, hs.2⟩
      | node r₁ r₂ =>
        have hs := hstep (by simp [AndTree.height])
        exact ⟨fun h => by simp [AndTree.height] at h, fun _ => hs.1, hs.2⟩

private theorem completeForest_depth_and_hasT {A : Type} (ts : Trees A) :
    (forestMaxHeight ts = 0 → depth (completeForest ts) ≤ 1) ∧
    (1 ≤ forestMaxHeight ts → depth (completeForest ts) = 3 * forestMaxHeight ts) ∧
    (∀ i, hasT ((completeForest ts).getD i idle) = true →
      i % 3 = 2 ∧ i < 3 * forestMaxHeight ts) := by
  induction ts with
  | nil =>
    refine ⟨fun _ => Nat.zero_le _, fun h => by simp [forestMaxHeight] at h, fun i hi => ?_⟩
    simp [completeForest, FamilyPreparation.runTogether, List.getD] at hi
  | cons t ts ih =>
    have ht := complete_depth_and_hasT t
    have hdep : depth (completeForest (t :: ts)) =
        max (depth (complete t)) (depth (completeForest ts)) :=
      parallel_depth (complete t) (completeForest ts)
    have hfh : forestMaxHeight (t :: ts) = max t.height (forestMaxHeight ts) := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      rw [hfh] at h0
      have h1 : t.height = 0 := by omega
      have h2 : forestMaxHeight ts = 0 := by omega
      rw [hdep, ht.1 h1]
      exact max_le le_rfl (ih.1 h2)
    · intro hpos
      rw [hfh] at hpos ⊢
      rw [hdep]
      by_cases h1 : t.height = 0
      · have h2 : 1 ≤ forestMaxHeight ts := by omega
        rw [ht.1 h1, ih.2.1 h2]
        omega
      · by_cases h2 : forestMaxHeight ts = 0
        · rw [ht.2.1 (by omega)]
          have hle := ih.1 h2
          omega
        · rw [ht.2.1 (by omega), ih.2.1 (by omega)]
          omega
    · intro i hi
      change hasT ((parallel (complete t) (completeForest ts)).getD i idle) = true at hi
      rw [getD_parallel, hasT_parallelLayer, Bool.or_eq_true] at hi
      rw [hfh]
      rcases hi with h1 | h2
      · obtain ⟨hm, hl⟩ := ht.2.2 i h1
        exact ⟨hm, by omega⟩
      · obtain ⟨hm, hl⟩ := ih.2.2 i h2
        exact ⟨hm, by omega⟩

private theorem withData_hasT {W : Type} [DecidableEq W] (p : Program W) (i : ℕ) :
    hasT ((withData p).getD i idle) = hasT (p.getD i idle) := by
  unfold withData
  rw [getD_parallel, hasT_parallelLayer, getD_parallel, hasT_parallelLayer]
  simp [List.getD]

private theorem completeBank_depth_and_hasT {A : Type} (rows : List (Trees A)) :
    (rowsMaxHeight rows = 0 → depth (completeBank rows) ≤ 1) ∧
    (1 ≤ rowsMaxHeight rows → depth (completeBank rows) = 3 * rowsMaxHeight rows) ∧
    (∀ i, hasT ((completeBank rows).getD i idle) = true →
      i % 3 = 2 ∧ i < 3 * rowsMaxHeight rows) := by
  have aux : ∀ rs : List (Trees A),
      (rowsMaxHeight rs = 0 →
        depth (FamilyPreparation.runTogether WriteWire (fun ts => withData (completeForest ts)) rs) ≤ 1) ∧
      (1 ≤ rowsMaxHeight rs →
        depth (FamilyPreparation.runTogether WriteWire (fun ts => withData (completeForest ts)) rs) =
          3 * rowsMaxHeight rs) ∧
      (∀ i, hasT ((FamilyPreparation.runTogether WriteWire
          (fun ts => withData (completeForest ts)) rs).getD i idle) = true →
        i % 3 = 2 ∧ i < 3 * rowsMaxHeight rs) := by
    intro rs
    induction rs with
    | nil =>
      refine ⟨fun _ => Nat.zero_le _, fun h => by simp [rowsMaxHeight] at h, fun i hi => ?_⟩
      simp [FamilyPreparation.runTogether, List.getD] at hi
    | cons ts rs ih =>
      have hts := completeForest_depth_and_hasT ts
      have hdep : depth (FamilyPreparation.runTogether WriteWire
          (fun us => withData (completeForest us)) (ts :: rs)) =
          max (depth (completeForest ts))
            (depth (FamilyPreparation.runTogether WriteWire
              (fun us => withData (completeForest us)) rs)) := by
        change depth (parallel (withData (completeForest ts)) _) = _
        rw [parallel_depth, Factory.Schedule.withData_depth]
      have hrh : rowsMaxHeight (ts :: rs) = max (forestMaxHeight ts) (rowsMaxHeight rs) := rfl
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        rw [hrh] at h0
        have h1 : forestMaxHeight ts = 0 := by omega
        have h2 : rowsMaxHeight rs = 0 := by omega
        rw [hdep]
        exact max_le (hts.1 h1) (ih.1 h2)
      · intro hpos
        rw [hrh] at hpos ⊢
        rw [hdep]
        by_cases h1 : forestMaxHeight ts = 0
        · have h2 : 1 ≤ rowsMaxHeight rs := by omega
          have hle := hts.1 h1
          rw [ih.2.1 h2]
          omega
        · by_cases h2 : rowsMaxHeight rs = 0
          · rw [hts.2.1 (by omega)]
            have hle := ih.1 h2
            omega
          · rw [hts.2.1 (by omega), ih.2.1 (by omega)]
            omega
      · intro i hi
        change hasT ((parallel (withData (completeForest ts)) _).getD i idle) = true at hi
        rw [getD_parallel, hasT_parallelLayer, withData_hasT, Bool.or_eq_true] at hi
        rw [hrh]
        rcases hi with h1 | h2
        · obtain ⟨hm, hl⟩ := hts.2.2 i h1
          exact ⟨hm, by omega⟩
        · obtain ⟨hm, hl⟩ := ih.2.2 i h2
          exact ⟨hm, by omega⟩
  have h := aux rows
  have hdep : depth (completeBank rows) =
      depth (FamilyPreparation.runTogether WriteWire (fun ts => withData (completeForest ts)) rows) := by
    rw [completeBank, parallel_depth,
      show depth ([] : Program (Factory.Schedule.PhaseBank ([] : Trees A))) = 0 from rfl,
      Nat.zero_max]
  refine ⟨fun h0 => hdep.le.trans (h.1 h0), fun hp => hdep.trans (h.2.1 hp), fun i hi => ?_⟩
  rw [completeBank, getD_parallel, hasT_parallelLayer] at hi
  simp only [List.getD, List.getElem?_nil, Option.getD_none, hasT_idle, Bool.false_or] at hi
  exact h.2.2 i hi

/-! ### 3d. Piece 3: `Rows.center` and `maskedCenter` exact depth 5 and T slot 2 -/

private theorem writeCenter_clifford {X : Type} (ts : Trees X) :
    IsClifford (Factory.Schedule.writeCenter ts) := by
  intro l hl g hg q hq
  simp only [Factory.Schedule.writeCenter, writePointer, serial, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · obtain rfl := List.mem_singleton.mp hg
    cases hq
  · obtain rfl := List.mem_singleton.mp hg
    cases hq

private theorem writeCenter_depth_le {X : Type} (ts : Trees X) :
    depth (Factory.Schedule.writeCenter ts) ≤ 5 := by
  have : depth (Factory.Schedule.writeCenter ts) = 2 := rfl
  omega

private theorem maskedPhase_depth {X : Type} (active : Bool) (ts : Trees X) :
    depth (maskedPhase active ts) = 5 := rfl

private theorem maskedPhase_hasT {X : Type} (active : Bool) (ts : Trees X) (i : ℕ)
    (hi : hasT ((maskedPhase active ts).getD i idle) = true) : i = 2 := by
  match i with
  | 0 => simp [maskedPhase, serial, fan, List.getD, hasT] at hi
  | 1 => simp [maskedPhase, serial, had, List.getD, hasT] at hi
  | 2 => rfl
  | 3 => simp [maskedPhase, serial, had, List.getD, hasT] at hi
  | 4 => simp [maskedPhase, serial, fan, List.getD, hasT] at hi
  | k + 5 =>
    have hge : (maskedPhase active ts).length ≤ k + 5 := by
      have : (maskedPhase active ts).length = 5 := rfl
      omega
    rw [getD_of_length_le _ hge] at hi
    simp at hi

private theorem phase_eq_maskedPhase {X : Type} (ts : Trees X) :
    phase ts = maskedPhase true ts := rfl

private theorem maskedCenter_depth_eq {X : Type} (ps ws : Factory.Schedule.Rows.Polys X)
    (mask : List Bool) (hne : ps ≠ []) :
    depth (maskedCenter ps ws mask) = 5 := by
  have hle := Factory.Schedule.Rows.CodedPlacement.WithPhases.SharedTail.masked_center_depth ps ws mask
  cases ps with
  | nil => exact (hne rfl).elim
  | cons ts ps' =>
    have hge : 5 ≤ depth (maskedCenter (ts :: ps') ws mask) := by
      rw [maskedCenter, parallel_depth]
      refine le_trans ?_ (Nat.le_max_right _ _)
      change 5 ≤ depth (parallel (maskedPhase (mask.headD true) ts) (maskedBank ps' ws mask.tail))
      rw [parallel_depth, maskedPhase_depth]
      exact Nat.le_max_left _ _
    omega

private theorem maskedCenter_hasT {X : Type} (ps ws : Factory.Schedule.Rows.Polys X)
    (mask : List Bool) (i : ℕ)
    (hi : hasT ((maskedCenter ps ws mask).getD i idle) = true) : i = 2 := by
  have hslot : TSlots {2} (maskedCenter ps ws mask) := by
    clear hi
    unfold maskedCenter
    apply TSlots.nil.parallel
    induction ps generalizing mask with
    | nil =>
      exact TSlots.runTogether _ _ _ fun ts _ => TSlots.clifford (writeCenter_clifford ts)
    | cons ts ps' ih =>
      exact TSlots.parallel (fun j hj => Finset.mem_singleton.mpr (maskedPhase_hasT _ ts j hj)) (ih _)
  exact Finset.mem_singleton.mp (hslot i hi)

private theorem rowsCenter_depth_eq {X : Type} (ps ws : Factory.Schedule.Rows.Polys X)
    (hne : ps ≠ []) :
    depth (center ps ws) = 5 := by
  have hle := Factory.Schedule.Rows.center_depth ps ws
  cases ps with
  | nil => exact (hne rfl).elim
  | cons ts ps' =>
    have hge : 5 ≤ depth (center (ts :: ps') ws) := by
      rw [center, parallel_depth]
      refine le_trans ?_ (Nat.le_max_right _ _)
      change 5 ≤ depth (parallel (phase ts) (bankCenter ps' ws))
      rw [parallel_depth, phase_eq_maskedPhase, maskedPhase_depth]
      exact Nat.le_max_left _ _
    omega

private theorem rowsCenter_hasT {X : Type} (ps ws : Factory.Schedule.Rows.Polys X) (i : ℕ)
    (hi : hasT ((center ps ws).getD i idle) = true) : i = 2 := by
  have hslot : TSlots {2} (center ps ws) := by
    clear hi
    unfold center
    apply TSlots.nil.parallel
    induction ps with
    | nil =>
      exact TSlots.runTogether _ _ _ fun ts _ => TSlots.clifford (writeCenter_clifford ts)
    | cons ts ps' ih =>
      exact TSlots.parallel (fun j hj => Finset.mem_singleton.mpr (maskedPhase_hasT true ts j hj)) ih
  exact Finset.mem_singleton.mp (hslot i hi)

/-! ### 3e. Piece 4: `down [] rows` exact depth `3 * rowsMaxHeight` and T slots `i % 3 = 0` -/

private theorem onChildren_depth_eq {L R : Type} [DecidableEq L] [DecidableEq R]
    (p : Program L) (q : Program R) :
    depth (onChildren p q) = max (depth p) (depth q) := by
  rw [onChildren, parallel_depth, show depth ([] : Program Unit) = 0 from rfl, Nat.zero_max,
    runTogether_depth_eq]
  apply foldr_max_const _ queries (max (depth p) (depth q)) queries_ne_nil
  intro _ _
  rw [parallel_depth, parallel_depth, show depth ([] : Program Unit) = 0 from rfl, Nat.zero_max]

private theorem tree_uncompute_depth_eq {A : Type} (t : AndTree A) :
    depth (Tree.uncompute t) = 3 * t.height := by
  induction t with
  | leaf _ => rfl
  | node l r hl hr =>
    change (backward (Tree.maskOn l) (Tree.maskOn r) ++
      onChildren (Tree.uncompute l) (Tree.uncompute r)).length = 3 * (max l.height r.height + 1)
    rw [List.length_append]
    have hb : (backward (Tree.maskOn l) (Tree.maskOn r)).length = 3 :=
      Factory.Schedule.backward_length _ _
    have hc : (onChildren (Tree.uncompute l) (Tree.uncompute r)).length =
        max (depth (Tree.uncompute l)) (depth (Tree.uncompute r)) :=
      onChildren_depth_eq _ _
    rw [hb, hc, hl, hr]
    omega

private theorem forest_uncompute_depth_eq {A : Type} (ts : Trees A) :
    depth (Factory.Schedule.uncompute ts) = 3 * forestMaxHeight ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change depth (parallel (Tree.uncompute t) (Factory.Schedule.uncompute ts)) = _
    rw [parallel_depth, tree_uncompute_depth_eq, ih]
    change max (3 * t.height) (3 * forestMaxHeight ts) = 3 * max t.height (forestMaxHeight ts)
    omega

private theorem down_depth_eq {A : Type} (rows : List (Trees A)) :
    depth (down ([] : Trees A) rows) = 3 * rowsMaxHeight rows := by
  rw [down, parallel_depth, show depth (FamilyPreparation.runTogether PhaseWire
      (fun t => withData (Tree.uncompute t)) ([] : Trees A)) = 0 from rfl, Nat.zero_max]
  induction rows with
  | nil => rfl
  | cons ts rows ih =>
    change depth (parallel (withData (Factory.Schedule.uncompute ts)) _) = _
    rw [parallel_depth, Factory.Schedule.withData_depth, forest_uncompute_depth_eq, ih]
    change max (3 * forestMaxHeight ts) (3 * rowsMaxHeight rows) =
      3 * max (forestMaxHeight ts) (rowsMaxHeight rows)
    omega

private theorem down_take_hasT {A : Type} (rows : List (Trees A)) (cut i : ℕ)
    (hi : hasT (((down ([] : Trees A) rows).take cut).getD i idle) = true) :
    i % 3 = 0 ∧ i < min (3 * rowsMaxHeight rows) cut := by
  have hlen : ((down ([] : Trees A) rows).take cut).length = min (3 * rowsMaxHeight rows) cut := by
    rw [List.length_take]
    have hd : (down ([] : Trees A) rows).length = 3 * rowsMaxHeight rows := down_depth_eq rows
    rw [hd, min_comm]
  have hlt : i < ((down ([] : Trees A) rows).take cut).length := by
    by_contra hge
    rw [getD_of_length_le _ (Nat.le_of_not_lt hge)] at hi
    simp at hi
  have hlt_cut : i < cut := by omega
  have hget : ((down ([] : Trees A) rows).take cut).getD i idle =
      (down ([] : Trees A) rows).getD i idle := by
    rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt_cut]
  rw [hget, ← tick_eq_getD] at hi
  obtain ⟨q, hq⟩ := hasT_eq_true_iff.mp hi
  have hclk := down_clock_at ([] : Trees A) rows (i / 3) ⟨i % 3, Nat.mod_lt i (by decide)⟩
  have hdiv : 3 * (i / 3) + i % 3 = i := Nat.div_add_mod i 3
  rw [hdiv] at hclk
  have hph := hclk (.T q) hq
  simp only [PhaseAt] at hph
  exact ⟨hph.1, hlen ▸ hlt⟩

/-! ### 3f. Putting Pieces 1–4 together for `leadingWithCenterAt 7` and `alignedForward 7` -/

private theorem leadingWithCenterAt_7_profile {X : Type} [Fintype X] [DecidableEq X]
    (seed : Layer X) (hseed : hasT seed = false)
    (ps ws : Factory.Schedule.Rows.Polys X)
    (center : Program (Factory.Schedule.Rows.Work ps ws))
    (hcenter_len : depth center = 5)
    (hcenter_hasT : ∀ i, hasT (center.getD i idle) = true → i = 2)
    (hlo : 1 ≤ rowsMaxHeight (ps ++ ws))
    (hhi : rowsMaxHeight (ps ++ ws) ≤ 3) :
    let hMax := rowsMaxHeight (ps ++ ws)
    let raw := leadingWithCenterAt 7 seed ps ws center
    TSlots prepSlots7 raw ∧
    raw.length = 7 + 3 * hMax + min (3 * hMax) 7 := by
  intro hMax raw
  have hinit_len : ((initializeWith seed (ps ++ ws)).take 2).length = 2 :=
    initializeWith_take_two_length seed (ps ++ ws)
  have hinit_cliff : IsClifford ((initializeWith seed (ps ++ ws)).take 2) :=
    initializeWith_take_two_clifford seed hseed (ps ++ ws)
  have hcb := completeBank_depth_and_hasT (ps ++ ws)
  have hcb_len : (completeBank (ps ++ ws)).length = 3 * hMax := hcb.2.1 hlo
  have hd_len : ((down ([] : Trees X) (ps ++ ws)).take 7).length = min (3 * hMax) 7 := by
    rw [List.length_take]
    have hd : (down ([] : Trees X) (ps ++ ws)).length = 3 * hMax := down_depth_eq (ps ++ ws)
    rw [hd, min_comm]
  have hraw_len : raw.length = 7 + 3 * hMax + min (3 * hMax) 7 := by
    change ((initializeWith seed (ps ++ ws)).take 2 ++
      parallel ([] : Program X) (completeBank (ps ++ ws) ++ center ++
        (down [] (ps ++ ws)).take 7)).length = _
    rw [List.length_append, hinit_len]
    have hpar : (parallel ([] : Program X) (completeBank (ps ++ ws) ++ center ++
        (down [] (ps ++ ws)).take 7)).length =
        (completeBank (ps ++ ws) ++ center ++ (down [] (ps ++ ws)).take 7).length := by
      change depth (parallel ([] : Program X) _) = _
      rw [parallel_depth, show depth ([] : Program X) = 0 from rfl, Nat.zero_max]
      rfl
    rw [hpar, List.length_append, List.length_append, hcb_len, hd_len]
    have hc : center.length = 5 := hcenter_len
    omega
  refine ⟨?_, hraw_len⟩
  intro i hi
  change hasT (((initializeWith seed (ps ++ ws)).take 2 ++
    parallel ([] : Program X) (completeBank (ps ++ ws) ++ center ++
      (down [] (ps ++ ws)).take 7)).getD i idle) = true at hi
  by_cases h1 : i < 2
  · rw [getD_append_left _ _ (by omega)] at hi
    exact (TSlots.clifford (S := prepSlots7) hinit_cliff i hi)
  · have hge2 : 2 ≤ i := Nat.le_of_not_lt h1
    rw [getD_append_right _ _ (by omega), hinit_len, getD_parallel, hasT_parallelLayer] at hi
    simp only [List.getD, List.getElem?_nil, Option.getD_none, hasT_idle, Bool.false_or] at hi
    let j := i - 2
    change hasT ((completeBank (ps ++ ws) ++ center ++
      (down [] (ps ++ ws)).take 7).getD j idle) = true at hi
    rw [List.append_assoc] at hi
    by_cases h2 : j < 3 * hMax
    · rw [getD_append_left _ _ (by omega)] at hi
      obtain ⟨hmod, hlt⟩ := hcb.2.2 j hi
      have hi_eq : i = j + 2 := by omega
      have hj_cases : j = 2 ∨ j = 5 ∨ j = 8 := by omega
      rcases hj_cases with hj | hj | hj <;> (rw [hi_eq, hj]; decide)
    · have hge_cb : 3 * hMax ≤ j := Nat.le_of_not_lt h2
      rw [getD_append_right _ _ (by omega), hcb_len] at hi
      let k := j - 3 * hMax
      change hasT ((center ++ (down [] (ps ++ ws)).take 7).getD k idle) = true at hi
      by_cases h3 : k < 5
      · rw [getD_append_left _ _ (by change k < depth center; omega)] at hi
        have hk2 : k = 2 := hcenter_hasT k hi
        have hi_eq : i = 3 * hMax + 4 := by omega
        have hh_cases : hMax = 1 ∨ hMax = 2 ∨ hMax = 3 := by omega
        rcases hh_cases with h | h | h <;> (rw [hi_eq, h]; decide)
      · have hge_c : 5 ≤ k := Nat.le_of_not_lt h3
        rw [getD_append_right _ _ (by change depth center ≤ k; omega)] at hi
        have hc5 : center.length = 5 := hcenter_len
        rw [hc5] at hi
        obtain ⟨hmod, hlt⟩ := down_take_hasT (ps ++ ws) 7 (k - 5) hi
        have hi_eq : i = 3 * hMax + 7 + (k - 5) := by omega
        have hh_cases : hMax = 1 ∨ hMax = 2 ∨ hMax = 3 := by omega
        rcases hh_cases with h | h | h
        · have hm : k - 5 = 0 := by omega
          rw [hi_eq, h, hm]; decide
        · have hm : k - 5 = 0 ∨ k - 5 = 3 := by omega
          rcases hm with hm | hm <;> (rw [hi_eq, h, hm]; decide)
        · have hm : k - 5 = 0 ∨ k - 5 = 3 ∨ k - 5 = 6 := by omega
          rcases hm with hm | hm | hm <;> (rw [hi_eq, h, hm]; decide)

private theorem alignedForward_7_tslots {W : Type} [DecidableEq W] {q : Program W} {hMax : ℕ}
    (hlo : 1 ≤ hMax) (hhi : hMax ≤ 3)
    (hq : TSlots prepSlots7 q)
    (hlen : q.length = 7 + 3 * hMax + min (3 * hMax) 7) :
    TSlots prepSlots7 (alignedForward 7 (3 * hMax) q) ∧
    TSlots cleanSlots7 (reverse (alignedForward 7 (3 * hMax) q)) := by
  have hh_cases : hMax = 1 ∨ hMax = 2 ∨ hMax = 3 := by omega
  rcases hh_cases with rfl | rfl | rfl
  · have hdef : alignedForward 7 (3 * 1) q = q ++ [idle] := by simp [alignedForward]
    have hq_aligned : TSlots prepSlots7 (alignedForward 7 (3 * 1) q) := by
      rw [hdef]
      simpa using hq.padRight 1
    refine ⟨hq_aligned, ?_⟩
    have hlen' : (alignedForward 7 (3 * 1) q).length = 14 := by
      rw [hdef, List.length_append, List.length_singleton, hlen]; omega
    exact (hq_aligned.reverse_of_length hlen').mono (by decide)
  · have hdef : alignedForward 7 (3 * 2) q = q ++ [idle] := by simp [alignedForward]
    have hq_aligned : TSlots prepSlots7 (alignedForward 7 (3 * 2) q) := by
      rw [hdef]
      simpa using hq.padRight 1
    refine ⟨hq_aligned, ?_⟩
    have hlen' : (alignedForward 7 (3 * 2) q).length = 20 := by
      rw [hdef, List.length_append, List.length_singleton, hlen]; omega
    exact (hq_aligned.reverse_of_length hlen').mono (by decide)
  · have hdef : alignedForward 7 (3 * 3) q = q := by simp [alignedForward]
    have hq_aligned : TSlots prepSlots7 (alignedForward 7 (3 * 3) q) := by
      rw [hdef]; exact hq
    refine ⟨hq_aligned, ?_⟩
    have hlen' : (alignedForward 7 (3 * 3) q).length = 23 := by
      rw [hdef, hlen]; omega
    exact (hq_aligned.reverse_of_length hlen').mono (by decide)

/-! ### 3g. Non-triviality witnesses (`ps ≠ []` and `1 ≤ rowsMaxHeight (ps ++ ws)`) -/

private theorem mem_table_of_true {α : Type*} (as : List α) (f : List Bool → Bool)
    (bs : List Bool) (hlen : bs.length = as.length) (hf : f bs = true) :
    as ∈ Bank.table as f := by
  induction as generalizing f bs with
  | nil =>
    cases bs with
    | nil => simp [Bank.table, hf]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = as.length := by simpa using hlen
      simp only [Bank.table, Bank.select, Bank.mul, Bank.lit, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨as, ?_, rfl⟩
      cases b
      · exact List.mem_append_left _ (ih (fun s => f (false :: s)) bs hlen' hf)
      · exact List.mem_append_right _ (ih (fun s => f (true :: s)) bs hlen' hf)

private theorem height_ofList_ge_one {α : Type*} (a b : α) (rest : List α) :
    1 ≤ (AndTree.ofList a (b :: rest)).height := by
  rw [AndTree.ofList]
  cases AndTree.ofList b rest <;> simp [AndTree.insert, AndTree.height]

private theorem exists_tree_height_ge_one_of_poly {α : Type} {p : Bank.Poly α} {m : List α}
    (hm : m ∈ p) (hlen : 2 ≤ m.length) :
    ∃ t ∈ ofPoly p, 1 ≤ t.height := by
  rcases m with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · refine ⟨AndTree.ofList a (b :: rest), ?_, height_ofList_ge_one a b rest⟩
    exact List.mem_filterMap.mpr ⟨a :: b :: rest, hm, rfl⟩

private theorem mem_phasePolys_of_mem {X : Type} {ps : List (Bank.Poly X)} {p : Bank.Poly X}
    (hp : p ∈ ps) : ofPoly p ∈ phasePolys ps := by
  apply List.mem_flatMap.mpr
  refine ⟨p, hp, List.mem_replicate.mpr ⟨?_, rfl⟩⟩
  cases Factory.Schedule.Rows.bias p <;> decide

private theorem uniformLayer_hasT_false {A : Type} [DecidableEq A] [Fintype A] :
    hasT (SignedCube.uniformLayer (A := A)) = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  cases hq

private theorem terminalSeedLayer_hasT_false (k : ℕ) :
    hasT (Factory.Schedule.Rows.CodedPlacement.Terminal.seedLayer k) = false := by
  unfold Factory.Schedule.Rows.CodedPlacement.Terminal.seedLayer
  rw [hasT_parallelLayer, hasT_idle, uniformLayer_hasT_false]
  rfl

private theorem negativePhases23_witness (k : ℕ) (lo : 3 ≤ k) :
    negativePhases23 k ≠ [] ∧
    1 ≤ rowsMaxHeight (negativePhases23 k ++ Factory.Schedule.Rows.codedWrites k) := by
  let as : List (Factory.Schedule.Rows.CodedPlacement.Seed k) :=
    ((List.finRange k).take 4).map Sum.inl
  have has_len : 2 ≤ as.length := by
    simp only [as, List.length_map, List.length_take, List.length_finRange]
    omega
  have hmem_bell : as ∈ Factory.Schedule.Rows.bellOrLow k := by
    apply mem_table_of_true as (fun bits => bits.any id) (List.replicate as.length true)
      (List.length_replicate)
    cases h : as.length with
    | zero => omega
    | succ n => simp [List.replicate_succ]
  have hbell_mem_polys : Factory.Schedule.Rows.bellOrLow k ∈
      Factory.Schedule.Rows.splitCodedPhasePolys 8 k := by
    apply List.mem_append_right
    simp [Factory.Schedule.Rows.bellOrSplitPolys]
  have hmem_phases : ofPoly (Factory.Schedule.Rows.bellOrLow k) ∈ phases23 k :=
    mem_phasePolys_of_mem hbell_mem_polys
  have hmem_neg : ofPoly (Factory.Schedule.Rows.bellOrLow k) ∈ negativePhases23 k := by
    unfold negativePhases23 Factory.Schedule.Rows.CodedPlacement.WithPhases.replicateRows
    exact List.mem_flatMap.mpr ⟨_, hmem_phases, List.mem_replicate.mpr ⟨by decide, rfl⟩⟩
  obtain ⟨t, ht, hth⟩ := exists_tree_height_ge_one_of_poly hmem_bell has_len
  refine ⟨List.ne_nil_of_mem hmem_neg, ?_⟩
  exact hth.trans (le_rowsMaxHeight (List.mem_append_left _ hmem_neg) ht)

private theorem smallPaper_witness {k : ℕ} (c : Factory.SmallPaper.Coordinates k) :
    Factory.SmallPaper.phaseForests c ≠ [] ∧
    1 ≤ rowsMaxHeight (Factory.SmallPaper.phaseForests c ++ Factory.SmallPaper.writeForests c) := by
  have hmem_tables : Factory.SmallPaper.phaseRow c ∈ Factory.SmallPaper.phaseTables c := by
    simp [Factory.SmallPaper.phaseTables]
  have hmem_forests : ofPoly (Factory.SmallPaper.phaseRow c) ∈ Factory.SmallPaper.phaseForests c :=
    mem_phasePolys_of_mem hmem_tables
  let s : Factory.SmallPaper.Seed k → Bool := c.order (fun _ => true)
  have hsign : Factory.SmallPaper.signBit c s = true := by
    simp [Factory.SmallPaper.signBit, s]
  have hval : Bank.eval (Factory.SmallPaper.phaseRow c) s = true := by
    rw [Factory.SmallPaper.phase_row_exact, hsign]
  unfold Factory.SmallPaper.phaseRow ResourceEncoding.rows at hval
  rw [Bank.eval_table] at hval
  have hmem_ctrl : CoherentWrite.controls (B := Factory.SmallPaper.Seed k) ∈
      Factory.SmallPaper.phaseRow c := by
    unfold Factory.SmallPaper.phaseRow ResourceEncoding.rows
    exact mem_table_of_true CoherentWrite.controls _ (CoherentWrite.controls.map s)
      (by simp) hval
  have hctrl_len : 2 ≤ (CoherentWrite.controls (B := Factory.SmallPaper.Seed k)).length := by
    change 2 ≤ (Finset.univ : Finset (Factory.SmallPaper.Seed k)).toList.length
    rw [Finset.length_toList]
    change 2 ≤ Fintype.card (Fin (k + 1) ⊕ Catalyst.Encoding.Input (SiteCompiler.pivotMask k) k)
    rw [Fintype.card_sum, Fintype.card_fin]
    change 2 ≤ k + 1 + Fintype.card (Unit ⊕ _)
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  obtain ⟨t, ht, hth⟩ := exists_tree_height_ge_one_of_poly hmem_ctrl hctrl_len
  refine ⟨List.ne_nil_of_mem hmem_forests, ?_⟩
  exact hth.trans (le_rowsMaxHeight (List.mem_append_left _ hmem_forests) ht)

private theorem placeRows_tslots {k : ℕ} {ps : Factory.Schedule.Rows.Polys (Factory.Schedule.Rows.CodedPlacement.Seed k)}
    {S : Finset ℕ} {p : Program (Factory.Schedule.Rows.CodedPlacement.Seed k ⊕
      Factory.Schedule.Rows.CodedPlacement.WithPhases.FactoryWorkFor k ps)}
    (hp : TSlots S p) : TSlots S (placeRows k ps p) := by
  unfold placeRows
  exact (hp.parallel TSlots.nil).rename _

private theorem smallPlaceRows_tslots {k : ℕ} {c : Factory.SmallPaper.Coordinates k}
    {S : Finset ℕ} {p : Program (Factory.SmallPaper.Seed k ⊕ Factory.SmallPaper.FactoryWork c)}
    (hp : TSlots S p) : TSlots S (Factory.SmallPaper.placeRows c p) := by
  unfold Factory.SmallPaper.placeRows
  exact (hp.parallel TSlots.nil).rename _

end LeafFusedAnalysis

/-! ## 4. Main factory `TSlots` theorems -/

/-- `SharedTail23.positivePrefix23 k` (`3 ≤ k ≤ 8`) has all T-clocks in `prepSlots7`. -/
theorem positivePrefix23_tslots (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    TSlots prepSlots7 (positivePrefix23 k) := by
  obtain ⟨hne, hlo⟩ := negativePhases23_witness k lo
  have hhi : rowsMaxHeight (negativePhases23 k ++ Factory.Schedule.Rows.codedWrites k) ≤ 3 :=
    rowsMaxHeight_le _ 3 (negative23_height k lo hi)
  have hprof := leadingWithCenterAt_7_profile SignedCube.uniformLayer uniformLayer_hasT_false
    (negativePhases23 k) (Factory.Schedule.Rows.codedWrites k)
    (maskedCenter (negativePhases23 k) (Factory.Schedule.Rows.codedWrites k) (mask23 k))
    (maskedCenter_depth_eq _ _ _ hne) (maskedCenter_hasT _ _ _) hlo hhi
  have hdown : downLen23 k =
      3 * rowsMaxHeight (negativePhases23 k ++ Factory.Schedule.Rows.codedWrites k) :=
    down_depth_eq _
  have hraw_len : (rawPositivePrefix23 k).length =
      7 + 3 * rowsMaxHeight (negativePhases23 k ++ Factory.Schedule.Rows.codedWrites k) +
      min (3 * rowsMaxHeight (negativePhases23 k ++ Factory.Schedule.Rows.codedWrites k)) 7 := by
    change depth (rawPositivePrefix23 k) = _
    rw [rawPositivePrefix23, Factory.Schedule.Rows.CodedPlacement.WithPhases.place_depth]
    exact hprof.2
  rw [positivePrefix23, hdown]
  exact (alignedForward_7_tslots hlo hhi (placeRows_tslots hprof.1) hraw_len).1

/-- `reverse (SharedTail23.negativePrefix23 k)` (`3 ≤ k ≤ 8`) has all T-clocks in `cleanSlots7`. -/
theorem reverse_negativePrefix23_tslots (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    TSlots cleanSlots7 (reverse (negativePrefix23 k)) := by
  obtain ⟨hne, hlo⟩ := negativePhases23_witness k lo
  have hhi : rowsMaxHeight (negativePhases23 k ++ Factory.Schedule.Rows.codedWrites k) ≤ 3 :=
    rowsMaxHeight_le _ 3 (negative23_height k lo hi)
  have hprof := leadingWithCenterAt_7_profile SignedCube.uniformLayer uniformLayer_hasT_false
    (negativePhases23 k) (Factory.Schedule.Rows.codedWrites k)
    (center (negativePhases23 k) (Factory.Schedule.Rows.codedWrites k))
    (rowsCenter_depth_eq _ _ hne) (rowsCenter_hasT _ _) hlo hhi
  have hdown : downLen23 k =
      3 * rowsMaxHeight (negativePhases23 k ++ Factory.Schedule.Rows.codedWrites k) :=
    down_depth_eq _
  have hraw_len : (rawNegativePrefix23 k).length =
      7 + 3 * rowsMaxHeight (negativePhases23 k ++ Factory.Schedule.Rows.codedWrites k) +
      min (3 * rowsMaxHeight (negativePhases23 k ++ Factory.Schedule.Rows.codedWrites k)) 7 := by
    change depth (rawNegativePrefix23 k) = _
    rw [rawNegativePrefix23, Factory.Schedule.Rows.CodedPlacement.WithPhases.place_depth]
    exact hprof.2
  rw [negativePrefix23, hdown]
  exact (alignedForward_7_tslots hlo hhi (placeRows_tslots hprof.1) hraw_len).2

/-- `SharedTail23.hotPrefix23 k` (`3 ≤ k + 1 ≤ 8`) has all T-clocks in `prepSlots7`. -/
theorem hotPrefix23_tslots (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 8) :
    TSlots prepSlots7 (hotPrefix23 k) := by
  obtain ⟨hne, hlo⟩ := negativePhases23_witness (k + 1) lo
  have hhi : rowsMaxHeight (negativePhases23 (k + 1) ++ Factory.Schedule.Rows.codedWrites (k + 1)) ≤ 3 :=
    rowsMaxHeight_le _ 3 (negative23_height (k + 1) lo hi)
  have hprof := leadingWithCenterAt_7_profile
    (Factory.Schedule.Rows.CodedPlacement.Terminal.seedLayer (k + 1))
    (terminalSeedLayer_hasT_false (k + 1))
    (negativePhases23 (k + 1)) (Factory.Schedule.Rows.codedWrites (k + 1))
    (maskedCenter (negativePhases23 (k + 1)) (Factory.Schedule.Rows.codedWrites (k + 1)) (mask23 (k + 1)))
    (maskedCenter_depth_eq _ _ _ hne) (maskedCenter_hasT _ _ _) hlo hhi
  have hdown : downLen23 (k + 1) =
      3 * rowsMaxHeight (negativePhases23 (k + 1) ++ Factory.Schedule.Rows.codedWrites (k + 1)) :=
    down_depth_eq _
  have hraw_len : (rawHotPrefix23 k).length =
      7 + 3 * rowsMaxHeight (negativePhases23 (k + 1) ++ Factory.Schedule.Rows.codedWrites (k + 1)) +
      min (3 * rowsMaxHeight (negativePhases23 (k + 1) ++ Factory.Schedule.Rows.codedWrites (k + 1))) 7 := by
    simp only [rawHotPrefix23, List.length_map]
    change depth (placeRows _ _ _) = _
    rw [Factory.Schedule.Rows.CodedPlacement.WithPhases.place_depth]
    exact hprof.2
  rw [hotPrefix23, hdown]
  exact (alignedForward_7_tslots hlo hhi ((placeRows_tslots hprof.1).rename _) hraw_len).1

/-- `SharedTail23.reverseHotSuffix23 k` (`3 ≤ k + 1 ≤ 8`) has all T-clocks in `cleanSlots7`. -/
theorem reverseHotSuffix23_tslots (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 8) :
    TSlots cleanSlots7 (reverseHotSuffix23 k) := by
  obtain ⟨hne, hlo⟩ := negativePhases23_witness (k + 1) lo
  have hhi : rowsMaxHeight (negativePhases23 (k + 1) ++ Factory.Schedule.Rows.codedWrites (k + 1)) ≤ 3 :=
    rowsMaxHeight_le _ 3 (negative23_height (k + 1) lo hi)
  have hprof := leadingWithCenterAt_7_profile
    (Factory.Schedule.Rows.CodedPlacement.Terminal.seedLayer (k + 1))
    (terminalSeedLayer_hasT_false (k + 1))
    (negativePhases23 (k + 1)) (Factory.Schedule.Rows.codedWrites (k + 1))
    (center (negativePhases23 (k + 1)) (Factory.Schedule.Rows.codedWrites (k + 1)))
    (rowsCenter_depth_eq _ _ hne) (rowsCenter_hasT _ _) hlo hhi
  have hdown : downLen23 (k + 1) =
      3 * rowsMaxHeight (negativePhases23 (k + 1) ++ Factory.Schedule.Rows.codedWrites (k + 1)) :=
    down_depth_eq _
  have hraw_len : (rawNegHotPrefix23 k).length =
      7 + 3 * rowsMaxHeight (negativePhases23 (k + 1) ++ Factory.Schedule.Rows.codedWrites (k + 1)) +
      min (3 * rowsMaxHeight (negativePhases23 (k + 1) ++ Factory.Schedule.Rows.codedWrites (k + 1))) 7 := by
    simp only [rawNegHotPrefix23, List.length_map]
    change depth (placeRows _ _ _) = _
    rw [Factory.Schedule.Rows.CodedPlacement.WithPhases.place_depth]
    exact hprof.2
  rw [reverseHotSuffix23, negHotPrefix23, hdown]
  exact (alignedForward_7_tslots hlo hhi ((placeRows_tslots hprof.1).rename _) hraw_len).2

private theorem smallPaper23_both_tslots {k : ℕ} (c : Factory.SmallPaper.Coordinates k) (hk : k ≤ 1) :
    TSlots prepSlots7 (phasePrefix23 c) ∧ TSlots cleanSlots7 (reversePrefix23 c) := by
  obtain ⟨hne, hlo⟩ := smallPaper_witness c
  have hhi : rowsMaxHeight (Factory.SmallPaper.phaseForests c ++ Factory.SmallPaper.writeForests c) ≤ 3 :=
    rowsMaxHeight_le _ 3 (Factory.SmallPaper.height_three c hk)
  have hprof := leadingWithCenterAt_7_profile SignedCube.uniformLayer uniformLayer_hasT_false
    (Factory.SmallPaper.phaseForests c) (Factory.SmallPaper.writeForests c)
    (center (Factory.SmallPaper.phaseForests c) (Factory.SmallPaper.writeForests c))
    (rowsCenter_depth_eq _ _ hne) (rowsCenter_hasT _ _) hlo hhi
  have hdown : smallDownLen c =
      3 * rowsMaxHeight (Factory.SmallPaper.phaseForests c ++ Factory.SmallPaper.writeForests c) :=
    down_depth_eq _
  have hraw_len : (rawPhasePrefix23 c).length =
      7 + 3 * rowsMaxHeight (Factory.SmallPaper.phaseForests c ++ Factory.SmallPaper.writeForests c) +
      min (3 * rowsMaxHeight (Factory.SmallPaper.phaseForests c ++ Factory.SmallPaper.writeForests c)) 7 := by
    change depth (rawPhasePrefix23 c) = _
    rw [rawPhasePrefix23, Factory.SmallPaper.place_depth]
    exact hprof.2
  rw [reversePrefix23, phasePrefix23, hdown]
  exact alignedForward_7_tslots hlo hhi (smallPlaceRows_tslots hprof.1) hraw_len

/-- `SmallPaper23.phasePrefix23` (`k ≤ 1`) has all T-clocks in `prepSlots7`. -/
theorem smallPaper23_prefix_tslots (k : ℕ) (hk : k ≤ 1) :
    TSlots prepSlots7 (phasePrefix23 (Factory.SmallPaper.paperCoordinates k)) :=
  (smallPaper23_both_tslots (Factory.SmallPaper.paperCoordinates k) hk).1

/-- `SmallPaper23.reversePrefix23` (`k ≤ 1`) has all T-clocks in `cleanSlots7`. -/
theorem smallPaper23_reverse_tslots (k : ℕ) (hk : k ≤ 1) :
    TSlots cleanSlots7 (reversePrefix23 (Factory.SmallPaper.paperCoordinates k)) :=
  (smallPaper23_both_tslots (Factory.SmallPaper.paperCoordinates k) hk).2

/-- Bare-Choi 23-layer prefix (`n ≤ 8`) has all T-clocks in `prepSlots7`. -/
theorem choiSitePrefix23_tslots (n : ℕ) (hn : n ≤ 8) :
    TSlots prepSlots7 (Pairing.RoundLayout.choiSitePrefix23 n) := by
  match n with
  | 0 => exact TSlots.nil
  | 1 =>
    unfold Pairing.RoundLayout.choiSitePrefix23 Pairing.RoundLayout.smallChoiPlace23
    exact TSlots.placement _ (smallPaper23_prefix_tslots 0 (by decide))
  | 2 =>
    unfold Pairing.RoundLayout.choiSitePrefix23 Pairing.RoundLayout.smallChoiPlace23
    exact TSlots.placement _ (smallPaper23_prefix_tslots 1 (by decide))
  | k + 3 =>
    rw [Pairing.RoundLayout.choiSitePrefix23, ite_eq_left hn]
    unfold Pairing.RoundLayout.largeChoiPlace23
    exact TSlots.placement _ (positivePrefix23_tslots (k + 3) (by omega) hn)

/-- Bare-Choi 23-layer suffix (`n ≤ 8`) has all T-clocks in `cleanSlots7`. -/
theorem choiSiteSuffix23_tslots (n : ℕ) (hn : n ≤ 8) :
    TSlots cleanSlots7 (Pairing.RoundLayout.choiSiteSuffix23 n) := by
  match n with
  | 0 => exact TSlots.nil
  | 1 =>
    unfold Pairing.RoundLayout.choiSiteSuffix23 Pairing.RoundLayout.smallChoiPlace23
    exact TSlots.placement _ (smallPaper23_reverse_tslots 0 (by decide))
  | 2 =>
    unfold Pairing.RoundLayout.choiSiteSuffix23 Pairing.RoundLayout.smallChoiPlace23
    exact TSlots.placement _ (smallPaper23_reverse_tslots 1 (by decide))
  | k + 3 =>
    rw [Pairing.RoundLayout.choiSiteSuffix23, ite_eq_left hn]
    unfold Pairing.RoundLayout.largeChoiPlace23
    exact TSlots.placement _ (reverse_negativePrefix23_tslots (k + 3) (by omega) hn)

/-- `parallelSiteFactory23` certifies `TSlots prepSlots7` on `prefix23` and
`TSlots cleanSlots7` on `suffix23`. -/
theorem parallelSiteFactory23_tslots {I : Type} [Fintype I] [DecidableEq I]
    (arity : I → ℕ) (hArity : ∀ i : I, arity i ≤ 8) :
    let fac := Pairing.RoundLayout.parallelSiteFactory23 arity hArity
    TSlots prepSlots7 fac.prefix23 ∧ TSlots cleanSlots7 fac.suffix23 := by
  dsimp only [Pairing.RoundLayout.parallelSiteFactory23, Pairing.RoundLayout.parallelSiteBatch]
  exact ⟨(TSlots.runTogether _ _ _ fun i _ => choiSitePrefix23_tslots (arity i) (hArity i)).rename _,
    (TSlots.runTogether _ _ _ fun i _ => choiSiteSuffix23_tslots (arity i) (hArity i)).rename _⟩

/-- `UnswitchedBridge.factorySplit23_with_cubic` preserves `TSlots` on both
`prepare` and `cleanup`. -/
theorem factorySplit23_with_cubic_tslots {I : Type} [Fintype I] [DecidableEq I]
    {arity : I → ℕ} (fac : Pairing.RoundLayout.ParallelSiteFactory23 arity)
    {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (C_pre : Program (Pairing.RoundLayout.ParallelChoi arity ⊕ Aux))
    (hC_pre : IsClifford C_pre)
    (sw : Bank.Poly (Pairing.RoundLayout.ParallelChoi arity ⊕ Aux))
    (hdeg : Bank.degreeLE sw 3)
    {Sp Sc : Finset ℕ}
    (hprep : TSlots Sp fac.prefix23) (hclean : TSlots Sc fac.suffix23) :
    TSlots Sp (UnswitchedBridge.factorySplit23_with_cubic fac C_pre hC_pre sw hdeg).prepare ∧
    TSlots Sc (UnswitchedBridge.factorySplit23_with_cubic fac C_pre hC_pre sw hdeg).cleanup :=
  ⟨(hprep.parallel TSlots.nil).parallel TSlots.nil,
   (hclean.parallel TSlots.nil).parallel TSlots.nil⟩

/-- `TerminalBellBank.stagePrefix23 p` (`degreeLE p 8`) has all T-clocks in `prepSlots7`. -/
theorem stagePrefix23_tslots {A : Type} (p : Bank.Poly A) (hd : Bank.degreeLE p 8) :
    TSlots prepSlots7 (TerminalBellBank.stagePrefix23 p) := by
  unfold TerminalBellBank.stagePrefix23 TerminalBellBank.factoryPrefix23
    TerminalBellBank.batchFactory23
  refine ((TSlots.nil.parallel (TSlots.runTogether _ _ _ fun t ht => ?_)).rename _).parallel TSlots.nil
  unfold TerminalBellBank.localPrefix23 TerminalBellBank.localFactoryPlace23
  exact ((hotPrefix23_tslots t.2.length (TerminalBellBank.split_high_arity p t ht)
    (TerminalBellBank.split_high_degree p hd t ht)).parallel TSlots.nil).rename _

/-- `TerminalBellBank.stageInverseSuffix23 p` (`degreeLE p 8`) has all T-clocks in `cleanSlots7`. -/
theorem stageInverseSuffix23_tslots {A : Type} (p : Bank.Poly A) (hd : Bank.degreeLE p 8) :
    TSlots cleanSlots7 (TerminalBellBank.stageInverseSuffix23 p) := by
  unfold TerminalBellBank.stageInverseSuffix23 TerminalBellBank.factoryInverseSuffix23
    TerminalBellBank.batchFactory23
  refine ((TSlots.nil.parallel (TSlots.runTogether _ _ _ fun t ht => ?_)).rename _).parallel TSlots.nil
  unfold TerminalBellBank.localInverseSuffix23 TerminalBellBank.localFactoryPlace23
  exact ((reverseHotSuffix23_tslots t.2.length (TerminalBellBank.split_high_arity p t ht)
    (TerminalBellBank.split_high_degree p hd t ht)).parallel TSlots.nil).rename _

/-- `Pivots.terminalBankStage23 p hd` certifies `TSlots prepSlots7` on `prep` and
`TSlots cleanSlots7` on `suffix`. -/
theorem terminalBankStage23_tslots {A : Type} [Fintype A] [DecidableEq A]
    (p : Bank.Poly A) (hd : Bank.degreeLE p 8) :
    TSlots prepSlots7 (Pivots.terminalBankStage23 p hd).prep ∧
    TSlots cleanSlots7 (Pivots.terminalBankStage23 p hd).suffix :=
  ⟨stagePrefix23_tslots p hd, stageInverseSuffix23_tslots p hd⟩

/-! ### `FactorySplit` combinator `TSlots` preservation -/

/-- Combining two `FactorySplit`s via `FactorySplit.parallel` preserves `TSlots` on
both `prepare` and `cleanup`. -/
theorem FactorySplit.parallel_tslots {R S : Type} [DecidableEq R] [DecidableEq S]
    [Fintype R] [Fintype S] {ρ : Ket R} {σ : Ket S} {budget : ℕ} {interleave : Bool}
    {Sp Sc : Finset ℕ}
    (p : FactorySplit ρ budget interleave) (q : FactorySplit σ budget interleave)
    (hp : TSlots Sp p.prepare ∧ TSlots Sc p.cleanup)
    (hq : TSlots Sp q.prepare ∧ TSlots Sc q.cleanup) :
    TSlots Sp (p.parallel q).prepare ∧ TSlots Sc (p.parallel q).cleanup :=
  ⟨hp.1.parallel hq.1, hp.2.parallel hq.2⟩

private theorem factory_eq_mpr_prepare {W : Type} [Fintype W] [DecidableEq W]
    {s₁ s₂ : Ket W} {b : ℕ} {i : Bool} (h : s₁ = s₂) (f : FactorySplit s₂ b i) :
    (Eq.mpr (id (congrArg (fun s => FactorySplit s b i) h)) f).prepare = f.prepare := by
  subst h; rfl

private theorem factory_eq_mpr_cleanup {W : Type} [Fintype W] [DecidableEq W]
    {s₁ s₂ : Ket W} {b : ℕ} {i : Bool} (h : s₁ = s₂) (f : FactorySplit s₂ b i) :
    (Eq.mpr (id (congrArg (fun s => FactorySplit s b i) h)) f).cleanup = f.cleanup := by
  subst h; rfl

/-- Composing two passes via `FactorySplit.appendPass` preserves `TSlots` on both
`prepare` and `cleanup`. -/
theorem FactorySplit.appendPass_tslots {x y z : Paper.Composition.Active}
    {budget : ℕ} {interleave : Bool} {Sp Sc : Finset ℕ}
    (u : Paper.Composition.Pass x y) (v : Paper.Composition.Pass y z)
    (p : FactorySplit (Circuit.run u.prep (Relay.vacuum u.resource.Wire)) budget interleave)
    (q : FactorySplit (Circuit.run v.prep (Relay.vacuum v.resource.Wire)) budget interleave)
    (hp : TSlots Sp p.prepare ∧ TSlots Sc p.cleanup)
    (hq : TSlots Sp q.prepare ∧ TSlots Sc q.cleanup) :
    TSlots Sp (FactorySplit.appendPass u v p q).prepare ∧
    TSlots Sc (FactorySplit.appendPass u v p q).cleanup := by
  have hvac : Circuit.run (Circuit.parallel u.prep v.prep)
      (Relay.vacuum (u.resource.Wire ⊕ v.resource.Wire)) =
      Circuit.run (Circuit.parallel u.prep v.prep)
        (tensor (Relay.vacuum u.resource.Wire) (Relay.vacuum v.resource.Wire)) := by
    congr 1
    exact vacuum_sum u.resource.Wire v.resource.Wire
  have hprep : (FactorySplit.appendPass u v p q).prepare = Circuit.parallel p.prepare q.prepare := by
    dsimp only [FactorySplit.appendPass, id]
    rw [factory_eq_mpr_prepare, factory_eq_mpr_prepare]
    · rfl
    · exact parallel_run ..
    · exact hvac
  have hclean : (FactorySplit.appendPass u v p q).cleanup = Circuit.parallel p.cleanup q.cleanup := by
    dsimp only [FactorySplit.appendPass, id]
    rw [factory_eq_mpr_cleanup, factory_eq_mpr_cleanup]
    · rfl
    · exact parallel_run ..
    · exact hvac
  rw [hprep, hclean]
  exact ⟨hp.1.parallel hq.1, hp.2.parallel hq.2⟩

/-! ### Folded 6-clock Clifford stage at budget 23 with certified `TSlots` -/

section FoldedCliffordTSlots

variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
private theorem run_scalar_tslots (p : Program A) (z : ℂ) (ψ : Ket A) :
    Circuit.run p (z • ψ) = z • Circuit.run p ψ := by
  rw [← linearRun_apply, map_smul, linearRun_apply]

omit [Fintype A] [DecidableEq A] in
private theorem bank_scalar_tslots (p : Bank.Poly A) (z : ℂ) (ψ : Ket A) :
    NativeBank.action p (z • ψ) = z • NativeBank.action p ψ := by
  funext x
  simp only [NativeBank.action, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype A] in
private theorem append_within_tslots {m n budget : ℕ} {U V : Ket A → Ket A}
    (s : Pivots.FactoryStage A m U) (t : Pivots.FactoryStage A n V)
    (hs : s.Within budget) (ht : t.Within budget) : (s.append t).Within budget := by
  unfold Pivots.FactoryStage.Within
  change depth (parallel s.prep t.prep) ≤ budget ∧ depth (parallel s.suffix t.suffix) ≤ budget
  rw [parallel_depth, parallel_depth]
  exact ⟨max_le hs.1 ht.1, max_le hs.2 ht.2⟩

omit [Fintype A] in
private theorem cast_within_tslots {m n budget : ℕ} {V : Ket A → Ket A}
    (t : Pivots.FactoryStage A m V) (eq : m = n) (hw : t.Within budget) :
    (show Pivots.FactoryStage A n V from eq ▸ t).Within budget := by
  subst n; exact hw

omit [Fintype A] in
private theorem cast_exit_tslots {m n : ℕ} {V : Ket A → Ket A}
    (t : Pivots.FactoryStage A m V) (eq : m = n) (hex : ExitClocks t.suffix) :
    ExitClocks (show Pivots.FactoryStage A n V from eq ▸ t).suffix := by
  subst n; exact hex

omit [Fintype A] in
private theorem cast_entrance_tslots {m n budget : ℕ} {V : Ket A → Ket A}
    (t : Pivots.FactoryStage A m V) (eq : m = n) (hen : EntranceClocks budget t.prep) :
    EntranceClocks budget (show Pivots.FactoryStage A n V from eq ▸ t).prep := by
  subst n; exact hen

omit [Fintype A] in
private theorem cast_prep_tslots {m n : ℕ} {V : Ket A → Ket A} {S : Finset ℕ}
    (t : Pivots.FactoryStage A m V) (eq : m = n) (ht : TSlots S t.prep) :
    TSlots S (show Pivots.FactoryStage A n V from eq ▸ t).prep := by
  subst n; exact ht

omit [Fintype A] in
private theorem cast_suffix_tslots {m n : ℕ} {V : Ket A → Ket A} {S : Finset ℕ}
    (t : Pivots.FactoryStage A m V) (eq : m = n) (ht : TSlots S t.suffix) :
    TSlots S (show Pivots.FactoryStage A n V from eq ▸ t).suffix := by
  subst n; exact ht

private theorem folded_clifford_stages_clocks_tslots (p : Turn.SignedPauli A)
    (outerClocks centerClocks : ℕ) (ss : List (CliffordStep A))
    (budget totalWidthFactor : ℕ) (hb : 1 ≤ budget) (Sp Sc : Finset ℕ)
    (outer : ∀ st ∈ ss.dropLast,
      ∃ s : Pivots.FactoryStage A outerClocks (NativeBank.action st.bank),
        s.Within budget ∧ ExitClocks s.suffix ∧ EntranceClocks budget s.prep ∧
        TSlots Sp s.prep ∧ TSlots Sc s.suffix ∧
        Fintype.card s.Work + Fintype.card s.Work ≤ totalWidthFactor * st.bank.length)
    (center : ∀ st, ss.getLast? = some st →
      ∃ s : Pivots.FactoryStage A centerClocks
          (NativeBank.action (midpoint p.mask st.bank)),
        s.Within budget ∧ ExitClocks s.suffix ∧ EntranceClocks budget s.prep ∧
        TSlots Sp s.prep ∧ TSlots Sc s.suffix ∧
        Fintype.card s.Work ≤ totalWidthFactor * st.bank.length) :
    ∃ (U : Ket A → Ket A)
      (s : Pivots.FactoryStage A (CliffordTurn.foldedClocks outerClocks centerClocks ss.length) U),
      s.Within budget ∧ ExitClocks s.suffix ∧ EntranceClocks budget s.prep ∧
      TSlots Sp s.prep ∧ TSlots Sc s.suffix ∧
      Fintype.card s.Work ≤ totalWidthFactor * (ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, p.scalar • U ψ = Turn.run (Turn.schedule (CliffordTurn.cliffordCut ss)
        p.mask p.weight true 0 (ss.map CliffordStep.bank)) ψ := by
  induction ss with
  | nil =>
    refine ⟨Circuit.run p.program, Pivots.FactoryStage.ofClifford p.program p.program_clifford,
      ⟨Nat.zero_le _, Nat.zero_le _⟩, ExitClocks.nil, EntranceClocks.nil hb,
      TSlots.nil, TSlots.nil, ?_, ?_⟩
    · rw [Pivots.FactoryStage.ofClifford_width]; exact Nat.zero_le _
    · intro ψ; exact p.program_action ψ
  | cons st ss ih =>
    cases ss with
    | nil =>
      let m := midpoint p.mask st.bank
      obtain ⟨b, bTime, bEx, bEn, bTp, bTc, bWidth⟩ := center st rfl
      let z := Pivots.FactoryStage.ofClifford p.program p.program_clifford
      refine ⟨_, z.append b,
        append_within_tslots z b ⟨Nat.zero_le _, Nat.zero_le _⟩ bTime,
        ExitClocks.nil.parallel bEx,
        (EntranceClocks.nil hb).parallel bEn,
        TSlots.nil.parallel bTp,
        TSlots.nil.parallel bTc, ?_, ?_⟩
      · rw [Pivots.FactoryStage.append_width z b, Pivots.FactoryStage.ofClifford_width, Nat.zero_add]
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using bWidth
      · intro ψ
        change p.scalar • NativeBank.action m (Circuit.run p.program ψ) =
          NativeBank.action m (Turn.pauli p.mask p.weight ψ)
        rw [← bank_scalar_tslots, p.program_action]
    | cons next ss =>
      obtain ⟨U, s, sTime, sEx, sEn, sTp, sTc, sWidth, exactInner⟩ := ih
        (fun t ht => outer t (by
          change t ∈ st :: (next :: ss).dropLast
          exact List.mem_cons_of_mem st ht))
        (fun t ht => center t (List.getLast?_cons_cons.trans ht))
      obtain ⟨b, bTime, bEx, bEn, bTp, bTc, bWidth⟩ := outer st (by simp)
      let f := Pivots.FactoryStage.ofClifford st.boundary st.boundary_clifford
      let r := Pivots.FactoryStage.ofClifford (Inverse.program st.boundary) st.boundary_inverse_clifford
      let chain := ((((b.append f).append s).append r).append b)
      have clockEq : outerClocks + 0 +
          CliffordTurn.foldedClocks outerClocks centerClocks (next :: ss).length +
          0 + outerClocks =
          CliffordTurn.foldedClocks outerClocks centerClocks (st :: next :: ss).length := by
        simp only [List.length_cons, CliffordTurn.foldedClocks]
        ring
      have hW : chain.Within budget :=
        append_within_tslots _ b
          (append_within_tslots _ r
            (append_within_tslots _ s
              (append_within_tslots b f bTime ⟨Nat.zero_le _, Nat.zero_le _⟩) sTime)
            ⟨Nat.zero_le _, Nat.zero_le _⟩) bTime
      have hEx : ExitClocks chain.suffix :=
        ((((bEx.parallel ExitClocks.nil).parallel sEx).parallel ExitClocks.nil).parallel bEx)
      have hEn : EntranceClocks budget chain.prep :=
        ((((bEn.parallel (EntranceClocks.nil hb)).parallel sEn).parallel
          (EntranceClocks.nil hb)).parallel bEn)
      have hTp : TSlots Sp chain.prep :=
        ((((bTp.parallel TSlots.nil).parallel sTp).parallel TSlots.nil).parallel bTp)
      have hTc : TSlots Sc chain.suffix :=
        ((((bTc.parallel TSlots.nil).parallel sTc).parallel TSlots.nil).parallel bTc)
      refine ⟨_, clockEq ▸ chain,
        cast_within_tslots chain clockEq hW,
        cast_exit_tslots chain clockEq hEx,
        cast_entrance_tslots chain clockEq hEn,
        cast_prep_tslots chain clockEq hTp,
        cast_suffix_tslots chain clockEq hTc, ?_, ?_⟩
      · rw [Pivots.FactoryStage.cast_width chain clockEq]
        simp only [chain, Pivots.FactoryStage.append_width, Nat.add_zero]
        change (Fintype.card b.Work + Fintype.card s.Work) + Fintype.card b.Work ≤ _
        simp only [List.map_cons, List.sum_cons, Nat.mul_add] at sWidth ⊢
        omega
      · intro ψ
        have hsched : ∀ (c1 c2 : ℕ → Turn.Boundary A) (j1 j2 : ℕ) (ps : List (Bank.Poly A)),
            (∀ i, c1 (j1 + i) = c2 (j2 + i)) →
            Turn.schedule c1 p.mask p.weight true j1 ps =
              Turn.schedule c2 p.mask p.weight true j2 ps := by
          intro c1 c2 j1 j2 ps
          induction ps generalizing j1 j2 with
          | nil => intro _; rfl
          | cons q qs ihs =>
            cases qs with
            | nil => intro _; rfl
            | cons r rs =>
              intro hEq
              simp only [Turn.schedule]
              rw [show c1 j1 = c2 j2 from by simpa using hEq 0,
                ihs (j1 + 1) (j2 + 1) fun i => by
                  simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hEq (i + 1)]
        have hshift :
            Turn.schedule (CliffordTurn.cliffordCut (st :: next :: ss)) p.mask p.weight true 1
              ((next :: ss).map CliffordStep.bank) =
            Turn.schedule (CliffordTurn.cliffordCut (next :: ss)) p.mask p.weight true 0
              ((next :: ss).map CliffordStep.bank) :=
          hsched _ _ 1 0 _ fun i => by rw [Nat.zero_add, Nat.add_comm]; rfl
        change p.scalar • NativeBank.action st.bank (Circuit.run (Inverse.program st.boundary)
          (U (Circuit.run st.boundary (NativeBank.action st.bank ψ)))) =
          Turn.run ([Turn.Step.bank st.bank,
            Turn.Step.other (CliffordTurn.cliffordCut (st :: next :: ss) 0).forward] ++
            Turn.schedule (CliffordTurn.cliffordCut (st :: next :: ss)) p.mask p.weight true 1
              ((next :: ss).map CliffordStep.bank) ++
            [Turn.Step.other (CliffordTurn.cliffordCut (st :: next :: ss) 0).backward,
             Turn.Step.bank st.bank]) ψ
        rw [hshift]
        simp only [Turn.run, List.foldl_append, List.foldl_cons, List.foldl_nil,
          CliffordTurn.cliffordCut, CliffordTurn.cliffordBoundary]
        rw [← bank_scalar_tslots, ← run_scalar_tslots, exactInner]
        rfl

/-- Direct 6-clock folded `CliffordStep` stage at `budget = 23` mirroring
`CliffordTurn.folded_clifford_stage_six_23` while additionally certifying
`TSlots prepSlots7 s.prep ∧ TSlots cleanSlots7 s.suffix`. -/
theorem folded_clifford_stage_six_23_with_tslots (p : Turn.SignedPauli A)
    (ss : List (CliffordStep A))
    (small : ss.length ≤ 2)
    (allDeg : ∀ st ∈ ss, Bank.degreeLE st.bank 9)
    (outerDeg : ∀ st ∈ ss.dropLast, Bank.degreeLE st.bank 8) :
    ∃ (U : Ket A → Ket A) (s : Pivots.FactoryStage A 6 U),
      s.Within 23 ∧
      ExitClocks s.suffix ∧
      EntranceClocks 23 s.prep ∧
      TSlots prepSlots7 s.prep ∧
      TSlots cleanSlots7 s.suffix ∧
      Fintype.card s.Work ≤
        Pivots.terminal23WidthFactor * (2 + 2 ^ 9) * (ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, p.scalar • U ψ = Turn.run (Turn.schedule (CliffordTurn.cliffordCut ss)
        p.mask p.weight true 0 (ss.map CliffordStep.bank)) ψ := by
  have count : CliffordTurn.foldedClocks 2 2 ss.length ≤ 6 := by
    cases ss <;> simp [CliffordTurn.foldedClocks] at small ⊢
    omega
  obtain ⟨U, s, time, ex, en, tp, tc, width, exactTurn⟩ :=
    folded_clifford_stages_clocks_tslots p 2 2 ss 23
      (Pivots.terminal23WidthFactor * (2 + 2 ^ 9)) (by decide) prepSlots7 cleanSlots7
      (fun st hst => by
        let b := Pivots.terminalBankStage23 st.bank (outerDeg st hst)
        have hb := Pivots.terminal_bank_23 st.bank (outerDeg st hst)
        have hts := terminalBankStage23_tslots st.bank (outerDeg st hst)
        refine ⟨b, hb.1, hb.2.1, hb.2.2.1, hts.1, hts.2, ?_⟩
        calc
          Fintype.card b.Work + Fintype.card b.Work
              ≤ Pivots.terminal23WidthFactor * st.bank.length +
                Pivots.terminal23WidthFactor * st.bank.length :=
            Nat.add_le_add hb.2.2.2 hb.2.2.2
          _ = (Pivots.terminal23WidthFactor * 2) * st.bank.length := by ring
          _ ≤ (Pivots.terminal23WidthFactor * (2 + 2 ^ 9)) * st.bank.length :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
      (fun st hlast => by
        have hdeg9 : Bank.degreeLE st.bank 9 := allDeg st (List.mem_of_getLast? hlast)
        let m := midpoint p.mask st.bank
        have hm8 : Bank.degreeLE m 8 := midpoint_degree p.mask st.bank hdeg9
        let b := Pivots.terminalBankStage23 m hm8
        have hb := Pivots.terminal_bank_23 m hm8
        have hts := terminalBankStage23_tslots m hm8
        refine ⟨b, hb.1, hb.2.1, hb.2.2.1, hts.1, hts.2, ?_⟩
        calc
          Fintype.card b.Work ≤ Pivots.terminal23WidthFactor * m.length := hb.2.2.2
          _ ≤ Pivots.terminal23WidthFactor * (2 ^ 9 * st.bank.length) :=
            Nat.mul_le_mul_left _ (Turn.midpoint_length p.mask st.bank 9 hdeg9)
          _ = (Pivots.terminal23WidthFactor * 2 ^ 9) * st.bank.length := by ring
          _ ≤ (Pivots.terminal23WidthFactor * (2 + 2 ^ 9)) * st.bank.length :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
  refine ⟨U, s.pad count, time, ex, en, tp, tc, ?_, exactTurn⟩
  rwa [Pivots.FactoryStage.pad_width]

end FoldedCliffordTSlots

/-! ## 5. Aligned spatial seed split (`spatialAtAligned`) at budget 23 -/

section SpatialAligned

private theorem run_replicate_idle {W : Type} [DecidableEq W] (k : ℕ) (ψ : Ket W) :
    run (List.replicate k (idle : Layer W)) ψ = ψ := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, run_cons, show (idle : Layer W).gates = [] from rfl, sweep_nil, ih]

private theorem correctionLayer_clifford {W : Type} [DecidableEq W] (l : Layer W) (b : Bool) :
    hasT (Inverse.correctionLayer l b) = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  subst hq
  obtain ⟨f, _, hf⟩ := List.mem_filterMap.mp hg
  cases f <;> cases b <;> simp [Inverse.corrector] at hf

private theorem compactLayer_prefix_clifford {W : Type} [DecidableEq W] (l : Layer W) :
    IsClifford (((Inverse.layer l).take 3).filter (fun r => !r.gates.isEmpty)) := by
  intro r hr
  have hmem := (List.mem_filter.mp hr).1
  simp only [Inverse.layer, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> exact hasT_eq_false_iff.mp (correctionLayer_clifford _ _)

private theorem compactLayer_clifford_of_reflection {W : Type} [DecidableEq W] {l : Layer W}
    (hl : ∀ g ∈ l.gates, Reflection g) :
    IsClifford (Inverse.compactLayer l) := by
  unfold Inverse.compactLayer
  apply CubicStage.clifford_append (compactLayer_prefix_clifford l)
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact hasT_eq_false_iff.mp (by rw [hasT_reversed, hasT_of_reflection hl])

private theorem compact_clifford_of_reflection {W : Type} [DecidableEq W] {p : Program W}
    (hp : reflectionProgram p) :
    IsClifford (Inverse.compact p) := by
  induction p with
  | nil => simp [Inverse.compact, IsClifford]
  | cons l p ih =>
    rw [Inverse.compact]
    exact CubicStage.clifford_append
      (ih fun r hr => hp r (List.mem_cons_of_mem l hr))
      (compactLayer_clifford_of_reflection (hp l (by simp)))

/-- Helper constructing the T-slot-aligned cleanup for `pre := (Seed.Native.Spatial.prepare p).take 3`. -/
def spatialAlignedCleanup {W : Type} [DecidableEq W] (pre : Program W) : Program W :=
  if h : pre.length = 3 then
    let l2 := pre.get ⟨2, by omega⟩
    let c := (((Inverse.layer l2).take 3).filter (fun r => !r.gates.isEmpty)).length
    List.replicate (6 - c) idle ++ Inverse.compact pre
  else
    idle :: Inverse.compact pre

theorem spatialAlignedCleanup_exit {W : Type} [DecidableEq W] (pre : Program W) :
    ExitClocks (spatialAlignedCleanup pre) := by
  unfold spatialAlignedCleanup
  split
  · rename_i h
    dsimp only
    let l2 := pre.get ⟨2, by omega⟩
    let c := (((Inverse.layer l2).take 3).filter (fun r => !r.gates.isEmpty)).length
    have hc : c ≤ 3 :=
      (List.length_filter_le _ _).trans (by simp [Inverse.layer])
    have hpos : 6 - c = (5 - c) + 1 := by omega
    change ExitClocks (List.replicate (6 - c) idle ++ Inverse.compact pre)
    rw [hpos, List.replicate_succ, List.cons_append]
    exact ExitClocks.frontIdle _
  · exact ExitClocks.frontIdle _

theorem spatialAlignedCleanup_run {W : Type} [DecidableEq W] (pre : Program W) (ψ : Ket W) :
    run (spatialAlignedCleanup pre) ψ = run (Inverse.compact pre) ψ := by
  unfold spatialAlignedCleanup
  split
  · dsimp only
    rw [run_append, run_replicate_idle]
  · rw [run_cons, show (idle : Layer W).gates = [] from rfl, sweep_nil]

theorem spatialAlignedCleanup_depth {W : Type} [DecidableEq W] (pre : Program W)
    (hcomp : depth (Inverse.compact pre) ≤ 6) :
    depth (spatialAlignedCleanup pre) ≤ 23 := by
  unfold spatialAlignedCleanup
  split
  · dsimp only
    change (List.replicate _ idle ++ Inverse.compact pre).length ≤ 23
    rw [List.length_append, List.length_replicate]
    change _ + depth (Inverse.compact pre) ≤ 23
    omega
  · change (Inverse.compact pre).length + 1 ≤ 23
    change depth (Inverse.compact pre) + 1 ≤ 23
    omega

theorem spatialAlignedCleanup_tslots {W : Type} [DecidableEq W] (pre : Program W)
    (hlen : pre.length ≤ 3) (hrefl : reflectionProgram (pre.take 2)) :
    TSlots cleanSlots7 (spatialAlignedCleanup pre) := by
  unfold spatialAlignedCleanup
  split
  · rename_i h3
    dsimp only
    rcases pre with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, rest⟩⟩⟩
    · simp at h3
    · simp at h3
    · simp at h3
    · cases rest with
      | cons _ _ => simp at h3
      | nil =>
        have hl0 : ∀ g ∈ l0.gates, Reflection g := hrefl l0 (by simp)
        have hl1 : ∀ g ∈ l1.gates, Reflection g := hrefl l1 (by simp)
        let corr2 := ((Inverse.layer l2).take 3).filter (fun r => !r.gates.isEmpty)
        have hc : corr2.length ≤ 3 :=
          (List.length_filter_le _ _).trans (by simp [Inverse.layer])
        have hcomp_eq : Inverse.compact [l0, l1, l2] =
            corr2 ++ [Inverse.reversed l2] ++
              (Inverse.compactLayer l1 ++ Inverse.compactLayer l0) := by
          simp [Inverse.compact, Inverse.compactLayer, corr2, List.append_assoc]
        have hfull : List.replicate (6 - corr2.length) idle ++ Inverse.compact [l0, l1, l2] =
            (List.replicate (6 - corr2.length) idle ++ corr2) ++
              ([Inverse.reversed l2] ++ (Inverse.compactLayer l1 ++ Inverse.compactLayer l0)) := by
          rw [hcomp_eq]
          simp [List.append_assoc]
        change TSlots cleanSlots7 (List.replicate (6 - corr2.length) idle ++
          Inverse.compact [l0, l1, l2])
        rw [hfull]
        have hpref_cliff : IsClifford (List.replicate (6 - corr2.length) idle ++ corr2) :=
          CubicStage.clifford_append
            (fun l hl => by
              rw [List.eq_of_mem_replicate hl]
              intro g hg; exact (List.not_mem_nil hg).elim)
            (compactLayer_prefix_clifford l2)
        have hpref_len : (List.replicate (6 - corr2.length) idle ++ corr2).length = 6 := by
          rw [List.length_append, List.length_replicate]
          omega
        have hsuf_cliff : IsClifford (Inverse.compactLayer l1 ++ Inverse.compactLayer l0) :=
          CubicStage.clifford_append (compactLayer_clifford_of_reflection hl1)
            (compactLayer_clifford_of_reflection hl0)
        intro i hi
        by_cases hlt : i < 6
        · rw [getD_append_left _ _ (by omega)] at hi
          exact TSlots.clifford hpref_cliff i hi
        · have hge : 6 ≤ i := Nat.le_of_not_lt hlt
          rw [getD_append_right _ _ (by omega), hpref_len] at hi
          cases hk : i - 6 with
          | zero =>
            have hi6 : i = 6 := by omega
            rw [hi6]; decide
          | succ m =>
            rw [hk] at hi
            have hi_suf : (([Inverse.reversed l2] ++
                (Inverse.compactLayer l1 ++ Inverse.compactLayer l0)).getD (m + 1) idle) =
                (Inverse.compactLayer l1 ++ Inverse.compactLayer l0).getD m idle := by
              rw [getD_append_right [Inverse.reversed l2] _ (by simp)]
              simp
            rw [hi_suf] at hi
            exact (Finset.notMem_empty m (TSlots.clifford (S := ∅) hsuf_cliff m hi)).elim
  · rename_i hne
    have htake : pre.take 2 = pre := List.take_of_length_le (by omega)
    rw [htake] at hrefl
    apply TSlots.clifford
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hmem
    · intro g hg; exact (List.not_mem_nil hg).elim
    · exact compact_clifford_of_reflection hrefl l hmem

/-- Budget-23 spatial seed `FactorySplit` whose preparation and cleanup T-clocks
are aligned into `prepSlots7` (clock 4) and `cleanSlots7` (clock 6) while
satisfying both `EntranceClocks 23` and `ExitClocks`. -/
def spatialAtAligned {n : ℕ} (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    FactorySplit (run (Seed.Native.Spatial.pass p record contract).prep
      (Relay.vacuum (Seed.Native.Spatial.pass p record contract).resource.Wire)) 23 true :=
  let pre := (Seed.Native.Spatial.prepare p).take 3
  let tail := (Seed.Native.Spatial.prepare p).drop 3 ++ Seed.Native.Spatial.graph p
  let htail : IsClifford tail := SeedSpatialSplit.prepare_drop_three_clifford p
  { prepare := [idle, idle] ++ pre ++ [idle]
    finish := (Pivots.NamedClocks.idleClocks _ 1).append (Pivots.NamedClocks.ofClifford tail htail)
    startCleanup :=
      (Pivots.NamedClocks.ofClifford (Inverse.program tail) (Pivots.inverse_clifford tail htail)).append
        (Pivots.NamedClocks.idleClocks _ 1)
    cleanup := spatialAlignedCleanup pre
    prep_depth := by
      have h3 : pre.length ≤ 3 := List.length_take_le 3 _
      change ([idle, idle] ++ pre ++ [idle]).length ≤ 23
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    cleanup_depth :=
      spatialAlignedCleanup_depth pre (SeedSpatialSplit.prepare_take_three_compact_depth p)
    cleanup_clocks _ := spatialAlignedCleanup_exit pre
    prepared := by
      change run ((Pivots.NamedClocks.idleClocks _ 1).append
          (Pivots.NamedClocks.ofClifford tail htail)).program
          (run ([idle, idle] ++ pre ++ [idle]) (Relay.vacuum _)) =
        run (Seed.Native.Spatial.prepareAll p) (Relay.vacuum _)
      have hidle : run ([idle, idle] ++ pre ++ [idle])
          (Relay.vacuum (Seed.Native.Spatial.Fresh n p.length)) =
          run pre (Relay.vacuum (Seed.Native.Spatial.Fresh n p.length)) := by
        rw [run_append, run_append, run_cons, run_cons, run_nil, run_singleton,
          show (idle : Layer _).gates = [] from rfl, sweep_nil, sweep_nil, sweep_nil]
      rw [Pivots.NamedClocks.append_program, Pivots.NamedClocks.ofClifford_program,
        run_append, Pivots.NamedClocks.idleClocks_exact, hidle,
        ← run_append, ← SeedSpatialSplit.prepareAll_split p]
    restored := by
      change run (spatialAlignedCleanup pre)
          (run ((Pivots.NamedClocks.ofClifford (Inverse.program tail)
              (Pivots.inverse_clifford tail htail)).append
            (Pivots.NamedClocks.idleClocks _ 1)).program
            (run (Seed.Native.Spatial.prepareAll p) (Relay.vacuum _))) = Relay.vacuum _
      rw [SeedSpatialSplit.prepareAll_split p, Pivots.NamedClocks.append_program,
        Pivots.NamedClocks.ofClifford_program, run_append, Pivots.NamedClocks.idleClocks_exact,
        run_append, Inverse.cancel, spatialAlignedCleanup_run, Inverse.compact_cancel] }

theorem spatialAtAligned_entrance {n : ℕ} (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    EntranceClocks 23 (spatialAtAligned p record contract).prepare := by
  apply EntranceClocks.of_depth_lt (by decide)
  have h3 : ((Seed.Native.Spatial.prepare p).take 3).length ≤ 3 := List.length_take_le 3 _
  change ([idle, idle] ++ (Seed.Native.Spatial.prepare p).take 3 ++ [idle]).length < 23
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem spatialAtAligned_prep_tslots {n : ℕ} (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    TSlots prepSlots7 (spatialAtAligned p record contract).prepare := by
  let pre := (Seed.Native.Spatial.prepare p).take 3
  have hlen : pre.length ≤ 3 := List.length_take_le 3 _
  have hrefl : reflectionProgram (pre.take 2) := by
    have ht : pre.take 2 = (Seed.Native.Spatial.prepare p).take 2 := by
      simp [pre, List.take_take]
    rw [ht]
    exact SeedSpatialSplit.prepare_take_two_reflection p
  change TSlots prepSlots7 ([idle, idle] ++ pre ++ [idle])
  rw [List.append_assoc]
  have hpre : TSlots ({2} : Finset ℕ) (pre ++ [idle]) := by
    refine TSlots.padRight ?_ 1
    intro j hj
    match j with
    | 0 =>
      rw [getD_eq_getElem?_getD] at hj
      cases h0 : pre[0]? with
      | none => simp [h0] at hj
      | some l =>
        have hmem : l ∈ pre.take 2 := by
          have : (pre.take 2)[0]? = some l := by rw [List.getElem?_take_of_lt (by decide), h0]
          exact List.mem_of_getElem? this
        simp [h0, hasT_of_reflection (hrefl l hmem)] at hj
    | 1 =>
      rw [getD_eq_getElem?_getD] at hj
      cases h1 : pre[1]? with
      | none => simp [h1] at hj
      | some l =>
        have hmem : l ∈ pre.take 2 := by
          have : (pre.take 2)[1]? = some l := by rw [List.getElem?_take_of_lt (by decide), h1]
          exact List.mem_of_getElem? this
        simp [h1, hasT_of_reflection (hrefl l hmem)] at hj
    | 2 => exact Finset.mem_singleton_self 2
    | k + 3 =>
      rw [getD_of_length_le pre (by omega)] at hj
      simp at hj
  have hpad : TSlots (({2} : Finset ℕ).image (2 + ·)) (List.replicate 2 idle ++ (pre ++ [idle])) :=
    hpre.padLeft 2
  exact hpad.mono (by decide)

theorem spatialAtAligned_cleanup_tslots {n : ℕ} (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    TSlots cleanSlots7 (spatialAtAligned p record contract).cleanup := by
  let pre := (Seed.Native.Spatial.prepare p).take 3
  have hlen : pre.length ≤ 3 := List.length_take_le 3 _
  have hrefl : reflectionProgram (pre.take 2) := by
    have ht : pre.take 2 = (Seed.Native.Spatial.prepare p).take 2 := by
      simp [pre, List.take_take]
    rw [ht]
    exact SeedSpatialSplit.prepare_take_two_reflection p
  exact spatialAlignedCleanup_tslots pre hlen hrefl

end SpatialAligned

end
end DepthReduction.Efficient.FactoryTSlots23
