module

public import DepthReduction.Uniform.CliffordFixedPauli
public import DepthReduction.Manuscript.Teleport
public import DepthReduction.Uniform.GraphPhaseEmit
public import DepthReduction.Uniform.LinearExitCircuit
public import DepthReduction.Uniform.TerminalMergePrefixJoin

/-! # Exact 20-clock native Clifford circuit semantics

For any fixed depth bound `D ≥ 1`, wire count `n : ℕ` (including `n = 0`),
and Clifford program `p : Program (Fin n)` with `p.length ≤ D` (including
unbounded fanout), constructs the six explicit native circuit stages:

* Stage A (5 clocks, width `W = (2*D+1)*n`): parallel Choi prep + Bell measurements.
* Stage B (5 clocks, width `(W+1) + M*W`): combined `GraphPhase` cancelling
  `Z^{U b}`, the quadratic commutation sign `(-1)^{∑_{j < k} b_j b_k ⟨v_k, u_j⟩}`,
  and the `Z`-part of `(-i)^{c_k b_k}` (using wire `W` as a clean dummy `|0⟩`).
* Stage C (5 clocks, width `2*M + M*M`): `LinearExitCircuit.write` cancelling `X^{V b}`.
* Stage D (1 clock, width `W`): `S` layer on `{k < M | c_k % 2 = 1}`.
* Stage E (1 clock, width `W`): `H` erasure on all `M = 2*D*n` Bell wires.
* Stage F (3 clocks, width `W`): 3-CNOT swap returning `out_{D-1}` to `0..n-1`.

Lifting all stages to `finalW D n = max ((W+1) + M*W) (2*M + M*M)` gives a
validated 20-clock program with exact action `cleanPrefix fits (run p ψ)`.
-/

@[expose] public section

namespace DepthReduction.Uniform.CliffordFixedCircuit

open Circuit Paper.Composition CliffordFixedPauli Manuscript.Teleport
open TerminalMergeReceiver (cleanPrefix cleanPrefix_trans cleanPrefix_lift writePrefixLayout
  writePrefixClean_iff writePrefixLayout_numbered_clean prefixCircuit_logical)

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Layout dimensions and wire indexing -/

abbrev bellWidth (D n : ℕ) : ℕ := 2 * D * n
abbrev baseWidth (D n : ℕ) : ℕ := (2 * D + 1) * n
abbrev graphWidth (D n : ℕ) : ℕ := (baseWidth D n + 1) + bellWidth D n * baseWidth D n
abbrev writeWidth (D n : ℕ) : ℕ := LinearExitCircuit.width (bellWidth D n)
abbrev finalWidth (D n : ℕ) : ℕ := max (graphWidth D n) (writeWidth D n)

theorem data_le_base (D n : ℕ) : n ≤ baseWidth D n := by
  unfold baseWidth
  have : 1 ≤ 2 * D + 1 := by omega
  simpa using Nat.mul_le_mul_right n this

theorem bell_le_base (D n : ℕ) : bellWidth D n ≤ baseWidth D n := by
  unfold bellWidth baseWidth
  exact Nat.mul_le_mul_right n (by omega)

theorem base_eq_bell_add (D n : ℕ) : baseWidth D n = bellWidth D n + n := by
  unfold baseWidth bellWidth; ring

theorem base_le_graph (D n : ℕ) : baseWidth D n ≤ graphWidth D n := by
  unfold graphWidth; omega

theorem base_le_write (D n : ℕ) (hD : 0 < D) : baseWidth D n ≤ writeWidth D n := by
  unfold baseWidth writeWidth LinearExitCircuit.width bellWidth
  have h1 : n ≤ 2 * D * n := by
    have : 1 ≤ 2 * D := by omega
    simpa using Nat.mul_le_mul_right n this
  have h2 : (2 * D + 1) * n = 2 * D * n + n := by ring
  omega

theorem base_le_final (D n : ℕ) : baseWidth D n ≤ finalWidth D n :=
  (base_le_graph D n).trans (le_max_left ..)

theorem data_le_final (D n : ℕ) : n ≤ finalWidth D n :=
  (data_le_base D n).trans (base_le_final D n)

/-- Wire `(b, q) ↦ b*n + q` inside `Fin (baseWidth D n)` for block `b < 2*D+1`. -/
def blockWire (D n : ℕ) (b : ℕ) (hb : b < 2 * D + 1) (q : Fin n) : Fin (baseWidth D n) :=
  ⟨b * n + q.val, by
    have hq := q.isLt
    have h1 : b * n + q.val < (b + 1) * n := by nlinarith
    have h2 : (b + 1) * n ≤ (2 * D + 1) * n := Nat.mul_le_mul_right n (by omega)
    exact lt_of_lt_of_le h1 h2⟩

def blockEmb (D n : ℕ) (b : ℕ) (hb : b < 2 * D + 1) : Fin n ↪ Fin (baseWidth D n) :=
  ⟨blockWire D n b hb, fun q₁ q₂ h => by
    apply Fin.ext
    have hv := congrArg Fin.val h
    change b * n + q₁.val = b * n + q₂.val at hv
    omega⟩

def bellWire (D n : ℕ) (k : Fin (bellWidth D n)) : Fin (baseWidth D n) :=
  ⟨k.val, lt_of_lt_of_le k.isLt (bell_le_base D n)⟩

def bellBits (D n : ℕ) (y : Fin (baseWidth D n) → Bool) : Fin (bellWidth D n) → Bool :=
  fun k => y (bellWire D n k)

def blockBits (D n : ℕ) (b : ℕ) (hb : b < 2 * D + 1) (y : Fin (baseWidth D n) → Bool) :
    Fin n → Bool :=
  fun q => y (blockWire D n b hb q)

def outBits (D n : ℕ) (y : Fin (baseWidth D n) → Bool) : Fin n → Bool :=
  blockBits D n (2 * D) (by omega) y

/-- Decode `(t, q)` from a flat index `g : Fin (D * n)`. -/
def flatStage {D n : ℕ} (g : Fin (D * n)) : ℕ := g.val / n
def flatWire {D n : ℕ} (g : Fin (D * n)) : Fin n :=
  ⟨g.val % n, Nat.mod_lt _ (by
    have hg := g.isLt
    by_contra h
    have hn : n = 0 := by omega
    subst hn; simp at hg)⟩

theorem flatStage_lt {D n : ℕ} (g : Fin (D * n)) : flatStage g < D := by
  have hg := g.isLt
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := by omega
    subst hz; simp at hg
  exact (Nat.div_lt_iff_lt_mul hn).mpr hg

def prevWire (D n : ℕ) (g : Fin (D * n)) : Fin (baseWidth D n) :=
  blockWire D n (2 * flatStage g) (by have := flatStage_lt g; omega) (flatWire g)

def inWire (D n : ℕ) (g : Fin (D * n)) : Fin (baseWidth D n) :=
  blockWire D n (2 * flatStage g + 1) (by have := flatStage_lt g; omega) (flatWire g)

def outWire (D n : ℕ) (g : Fin (D * n)) : Fin (baseWidth D n) :=
  blockWire D n (2 * flatStage g + 2) (by have := flatStage_lt g; omega) (flatWire g)

private theorem blockWire_eq_iff {D n b₁ b₂ : ℕ} {hb₁ : b₁ < 2 * D + 1} {hb₂ : b₂ < 2 * D + 1}
    {q₁ q₂ : Fin n} :
    blockWire D n b₁ hb₁ q₁ = blockWire D n b₂ hb₂ q₂ ↔ b₁ = b₂ ∧ q₁ = q₂ := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change b₁ * n + q₁.val = b₂ * n + q₂.val at hv
    have hq₁ := q₁.isLt; have hq₂ := q₂.isLt
    have hn : 0 < n := by omega
    have hdiv := congrArg (· / n) hv
    have hmod := congrArg (· % n) hv
    rw [Nat.mul_comm b₁ n, Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hq₁, Nat.zero_add,
      Nat.mul_comm b₂ n, Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hq₂, Nat.zero_add] at hdiv
    rw [Nat.mul_comm b₁ n, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq₁,
      Nat.mul_comm b₂ n, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq₂] at hmod
    exact ⟨hdiv, Fin.ext hmod⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem flat_inj {D n : ℕ} {g₁ g₂ : Fin (D * n)}
    (hs : flatStage g₁ = flatStage g₂) (hw : flatWire g₁ = flatWire g₂) : g₁ = g₂ := by
  apply Fin.ext
  have h1 := Nat.div_add_mod g₁.val n
  have h2 := Nat.div_add_mod g₂.val n
  have hdv : g₁.val / n = g₂.val / n := hs
  have hmd : g₁.val % n = g₂.val % n := congrArg Fin.val hw
  rw [← h1, ← h2, hdv, hmd]

theorem inWire_ne_outWire (D n : ℕ) (g : Fin (D * n)) : inWire D n g ≠ outWire D n g := by
  intro h
  have := (blockWire_eq_iff.mp h).1
  omega

theorem prevWire_ne_inWire (D n : ℕ) (g : Fin (D * n)) : prevWire D n g ≠ inWire D n g := by
  intro h
  have := (blockWire_eq_iff.mp h).1
  omega

/-! ## Generic disjoint-gate sweep commutation lemmas -/

private theorem sweep_perm_disjoint {W : Type*} [DecidableEq W] {xs ys : List (Gate W)}
    (hperm : xs.Perm ys)
    (hdisj : xs.Pairwise (fun g h => Disjoint g.support h.support)) (ψ : Ket W) :
    sweep xs ψ = sweep ys ψ := by
  induction hperm generalizing ψ with
  | nil => rfl
  | cons x _ ih =>
    rw [List.pairwise_cons] at hdisj
    simpa only [sweep_cons] using ih hdisj.2 (x.act ψ)
  | swap x y zs =>
    rw [List.pairwise_cons] at hdisj
    have hxy : Disjoint y.support x.support := hdisj.1 x List.mem_cons_self
    simp only [sweep_cons]
    rw [ExtractionOrdering.gate_commute y x hxy]
  | trans p1 p2 ih1 ih2 =>
    have hdisj_mid : _ := hdisj.perm p1 (fun h => h.symm)
    exact (ih1 hdisj ψ).trans (ih2 hdisj_mid ψ)

private theorem sweep_interleave_comm {W : Type*} [DecidableEq W] {α : Type*}
    (xs : List α) (A B : α → List (Gate W))
    (hdisj : xs.Pairwise (fun a b => ∀ g ∈ A a, ∀ h ∈ B b, Disjoint g.support h.support))
    (ψ : Ket W) :
    sweep (xs.flatMap A) (sweep (xs.flatMap B) ψ) =
      sweep (xs.flatMap (fun a => B a ++ A a)) ψ := by
  induction xs generalizing ψ with
  | nil => rfl
  | cons a xs ih =>
    rw [List.pairwise_cons] at hdisj
    simp only [List.flatMap_cons, sweep_append]
    have hcomm : sweep (A a) (sweep (xs.flatMap B) (sweep (B a) ψ)) =
        sweep (xs.flatMap B) (sweep (A a) (sweep (B a) ψ)) := by
      apply ExtractionOrdering.sweep_commute
      intro g hg h hh
      obtain ⟨b, hb, hhb⟩ := List.mem_flatMap.mp hh
      exact hdisj.1 b hb g hg h hhb
    rw [hcomm, ih hdisj.2]

private theorem finRange_mul_flatMap {α : Type*} (D n : ℕ) (f : Fin (D * n) → α) :
    (List.finRange (D * n)).map f =
      (List.finRange D).flatMap (fun t =>
        (List.finRange n).map (fun q => f ⟨t.val * n + q.val, by
          have ht := t.isLt; have hq := q.isLt
          have h1 : t.val * n + q.val < (t.val + 1) * n := by nlinarith
          have h2 : (t.val + 1) * n ≤ D * n := Nat.mul_le_mul_right n (by omega)
          exact lt_of_lt_of_le h1 h2⟩)) := by
  have hlen (m : ℕ) (g : Fin (m * n) → α) :
      ((List.finRange m).flatMap (fun t =>
        (List.finRange n).map (fun q => g ⟨t.val * n + q.val, by
          have ht := t.isLt; have hq := q.isLt
          have h1 : t.val * n + q.val < (t.val + 1) * n := by nlinarith
          have h2 : (t.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
          exact lt_of_lt_of_le h1 h2⟩))).length = m * n := by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map,
        List.length_append, List.length_map, List.length_finRange]
      have hsub := ihm (fun x => g ⟨x.val, lt_of_lt_of_le x.isLt (Nat.mul_le_mul_right n (Nat.le_succ m))⟩)
      have heq : (List.finRange m).flatMap (fun a : Fin m =>
          (List.finRange n).map (fun q : Fin n => g ⟨a.castSucc.val * n + q.val, by
            have ht := a.castSucc.isLt; have hq := q.isLt
            have h1 : a.castSucc.val * n + q.val < (a.castSucc.val + 1) * n := by nlinarith
            have h2 : (a.castSucc.val + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
            exact lt_of_lt_of_le h1 h2⟩)) =
          (List.finRange m).flatMap (fun t : Fin m =>
            (List.finRange n).map (fun q : Fin n => g ⟨t.val * n + q.val, by
              have ht := t.isLt; have hq := q.isLt
              have h1 : t.val * n + q.val < (t.val + 1) * n := by nlinarith
              have h2 : (t.val + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
              exact lt_of_lt_of_le h1 h2⟩)) := rfl
      rw [heq, hsub]
      ring
  apply List.ext_getElem
  · rw [List.length_map, List.length_finRange, hlen D f]
  · induction D with
    | zero => intro i hi; simp at hi
    | succ d ih =>
      intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_finRange] at hi₁ ⊢
      have hi : i < (d + 1) * n := by simpa using hi₁
      have hsplit : ((List.finRange (d + 1)).flatMap (fun t =>
          (List.finRange n).map (fun q => f ⟨t.val * n + q.val, by
            have ht := t.isLt; have hq := q.isLt
            have h1 : t.val * n + q.val < (t.val + 1) * n := by nlinarith
            have h2 : (t.val + 1) * n ≤ (d + 1) * n := Nat.mul_le_mul_right n (by omega)
            exact lt_of_lt_of_le h1 h2⟩))) =
          ((List.finRange d).flatMap (fun t =>
            (List.finRange n).map (fun q => f ⟨t.val * n + q.val, by
              have ht := t.isLt; have hq := q.isLt
              have h1 : t.val * n + q.val < (t.val + 1) * n := by nlinarith
              have h2 : (t.val + 1) * n ≤ (d + 1) * n := Nat.mul_le_mul_right n (by omega)
              exact lt_of_lt_of_le h1 h2⟩))) ++
          ((List.finRange n).map (fun q => f ⟨d * n + q.val, by
            have hq := q.isLt; nlinarith⟩)) := by
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
        rfl
      have hlen_left : ((List.finRange d).flatMap (fun t =>
          (List.finRange n).map (fun q => f ⟨t.val * n + q.val, by
            have ht := t.isLt; have hq := q.isLt
            have h1 : t.val * n + q.val < (t.val + 1) * n := by nlinarith
            have h2 : (t.val + 1) * n ≤ (d + 1) * n := Nat.mul_le_mul_right n (by omega)
            exact lt_of_lt_of_le h1 h2⟩))).length = d * n :=
        hlen d (fun g => f ⟨g.val, lt_of_lt_of_le g.isLt (Nat.mul_le_mul_right n (Nat.le_succ d))⟩)
      by_cases hlt : i < d * n
      · have ih_inst := ih (fun g => f ⟨g.val, lt_of_lt_of_le g.isLt (Nat.mul_le_mul_right n (Nat.le_succ d))⟩)
          i (by simpa using hlt) (by rw [hlen_left]; exact hlt)
        simp only [List.getElem_map, List.getElem_finRange] at ih_inst
        rw [List.getElem_of_eq hsplit hi₂, List.getElem_append_left (by omega)]
        exact ih_inst
      · rw [List.getElem_of_eq hsplit hi₂, List.getElem_append_right (by omega)]
        have hsub : i - d * n < n := by
          have : (d + 1) * n = d * n + n := by ring
          omega
        simp only [hlen_left, List.getElem_map, List.getElem_finRange]
        congr 1; apply Fin.ext; dsimp; omega

/-! ## Stage A: 5-clock parallel Choi preparation + Bell measurement -/

def inHLayer (D n : ℕ) : Layer (Fin (baseWidth D n)) :=
  ⟨(List.finRange (D * n)).map (fun g => Gate.H (inWire D n g)), by
    rw [List.pairwise_map]
    refine (List.nodup_finRange (D * n)).imp_of_mem fun {a b} _ _ hab => ?_
    simp only [Gate.support, Finset.disjoint_singleton]
    intro h
    obtain ⟨hs, hw⟩ := blockWire_eq_iff.mp h
    exact hab (flat_inj (by omega) hw)⟩

def bellCNOTLayer (D n : ℕ) : Layer (Fin (baseWidth D n)) :=
  ⟨(List.finRange (D * n)).map (fun g => Gate.cnot (inWire D n g) (outWire D n g) (inWire_ne_outWire D n g)), by
    rw [List.pairwise_map]
    refine (List.nodup_finRange (D * n)).imp_of_mem fun {a b} _ _ hab => ?_
    simp only [Gate.support, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) (h | h)
    · obtain ⟨hs, hw⟩ := blockWire_eq_iff.mp h; exact hab (flat_inj (by omega) hw)
    · have := (blockWire_eq_iff.mp h).1; omega
    · have := (blockWire_eq_iff.mp h).1; omega
    · obtain ⟨hs, hw⟩ := blockWire_eq_iff.mp h; exact hab (flat_inj (by omega) hw)⟩

def parallelLayersLayer (D : ℕ) {n : ℕ} (p : Program (Fin n)) : Layer (Fin (baseWidth D n)) :=
  ⟨(List.finRange D).flatMap (fun t =>
      ((paddedLayer p t.val).rename (blockEmb D n (2 * t.val + 2) (by have := t.isLt; omega))).gates), by
    rw [List.pairwise_flatMap]
    refine ⟨fun t _ => ((paddedLayer p t.val).rename _).disjoint, ?_⟩
    refine (List.nodup_finRange D).imp_of_mem fun {t₁ t₂} _ _ hne g₁ hg₁ g₂ hg₂ => ?_
    obtain ⟨u₁, _, rfl⟩ := List.mem_map.mp hg₁
    obtain ⟨u₂, _, rfl⟩ := List.mem_map.mp hg₂
    simp only [Gate.support_rename, Finset.disjoint_left, Finset.mem_map]
    rintro _ ⟨q₁, _, rfl⟩ ⟨q₂, _, heq⟩
    change blockWire D n (2 * t₂.val + 2) (by have := t₂.isLt; omega) q₂ =
      blockWire D n (2 * t₁.val + 2) (by have := t₁.isLt; omega) q₁ at heq
    have := (blockWire_eq_iff.mp heq).1
    exact hne (Fin.ext (by omega))⟩

def measCNOTLayer (D n : ℕ) : Layer (Fin (baseWidth D n)) :=
  ⟨(List.finRange (D * n)).map (fun g => Gate.cnot (prevWire D n g) (inWire D n g) (prevWire_ne_inWire D n g)), by
    rw [List.pairwise_map]
    refine (List.nodup_finRange (D * n)).imp_of_mem fun {a b} _ _ hab => ?_
    simp only [Gate.support, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) (h | h)
    · obtain ⟨hs, hw⟩ := blockWire_eq_iff.mp h; exact hab (flat_inj (by omega) hw)
    · have := (blockWire_eq_iff.mp h).1; omega
    · have := (blockWire_eq_iff.mp h).1; omega
    · obtain ⟨hs, hw⟩ := blockWire_eq_iff.mp h; exact hab (flat_inj (by omega) hw)⟩

def prevHLayer (D n : ℕ) : Layer (Fin (baseWidth D n)) :=
  ⟨(List.finRange (D * n)).map (fun g => Gate.H (prevWire D n g)), by
    rw [List.pairwise_map]
    refine (List.nodup_finRange (D * n)).imp_of_mem fun {a b} _ _ hab => ?_
    simp only [Gate.support, Finset.disjoint_singleton]
    intro h
    obtain ⟨hs, hw⟩ := blockWire_eq_iff.mp h
    exact hab (flat_inj (by omega) hw)⟩

def stageAProgram (D : ℕ) {n : ℕ} (p : Program (Fin n)) : Program (Fin (baseWidth D n)) :=
  [inHLayer D n, bellCNOTLayer D n, parallelLayersLayer D p, measCNOTLayer D n, prevHLayer D n]

theorem stageAProgram_depth (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    depth (stageAProgram D p) = 5 := rfl

/-! ### Stage A semantics via `Manuscript.Teleport.gate_teleport` -/

private def stageHInGates (D n : ℕ) (t : Fin D) : List (Gate (Fin (baseWidth D n))) :=
  (List.finRange n).map fun q => Gate.H (blockWire D n (2 * t.val + 1) (by have := t.isLt; omega) q)

private def stageBellCNOTGates (D n : ℕ) (t : Fin D) : List (Gate (Fin (baseWidth D n))) :=
  (List.finRange n).map fun q =>
    Gate.cnot (blockWire D n (2 * t.val + 1) (by have := t.isLt; omega) q)
              (blockWire D n (2 * t.val + 2) (by have := t.isLt; omega) q)
              (fun h => by have := (blockWire_eq_iff.mp h).1; omega)

private def stageLayerGates (D : ℕ) {n : ℕ} (p : Program (Fin n)) (t : Fin D) :
    List (Gate (Fin (baseWidth D n))) :=
  ((paddedLayer p t.val).rename (blockEmb D n (2 * t.val + 2) (by have := t.isLt; omega))).gates

private def stageMeasCNOTGates (D n : ℕ) (t : Fin D) : List (Gate (Fin (baseWidth D n))) :=
  (List.finRange n).map fun q =>
    Gate.cnot (blockWire D n (2 * t.val) (by have := t.isLt; omega) q)
              (blockWire D n (2 * t.val + 1) (by have := t.isLt; omega) q)
              (fun h => by have := (blockWire_eq_iff.mp h).1; omega)

private def stageHPrevGates (D n : ℕ) (t : Fin D) : List (Gate (Fin (baseWidth D n))) :=
  (List.finRange n).map fun q => Gate.H (blockWire D n (2 * t.val) (by have := t.isLt; omega) q)

private def stageChoiGates (D : ℕ) {n : ℕ} (p : Program (Fin n)) (t : Fin D) :
    List (Gate (Fin (baseWidth D n))) :=
  stageHInGates D n t ++ stageBellCNOTGates D n t ++ stageLayerGates D p t

private def stageMeasGates (D n : ℕ) (t : Fin D) : List (Gate (Fin (baseWidth D n))) :=
  stageMeasCNOTGates D n t ++ stageHPrevGates D n t

private def stageSeqGates (D : ℕ) {n : ℕ} (p : Program (Fin n)) (t : Fin D) :
    List (Gate (Fin (baseWidth D n))) :=
  stageChoiGates D p t ++ stageMeasGates D n t

private theorem flat_div_mod {D n : ℕ} (t : Fin D) (q : Fin n) (h : t.val * n + q.val < D * n) :
    flatStage (⟨t.val * n + q.val, h⟩ : Fin (D * n)) = t.val ∧
    flatWire (⟨t.val * n + q.val, h⟩ : Fin (D * n)) = q := by
  have hq := q.isLt
  have hn : 0 < n := by omega
  constructor
  · unfold flatStage
    change (t.val * n + q.val) / n = t.val
    rw [Nat.mul_comm t.val n, Nat.add_comm, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hq, Nat.zero_add]
  · apply Fin.ext
    change (t.val * n + q.val) % n = q.val
    rw [Nat.mul_comm t.val n, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

private theorem stageA_eq_sequential (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (ψ : Ket (Fin (baseWidth D n))) :
    run (stageAProgram D p) ψ = sweep ((List.finRange D).flatMap (stageSeqGates D p)) ψ := by
  have h0 : (inHLayer D n).gates = (List.finRange D).flatMap (stageHInGates D n) := by
    simp only [inHLayer, finRange_mul_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    simp only [stageHInGates]
    refine List.map_congr_left fun q _ => ?_
    have hdm := flat_div_mod t q (by
      have ht := t.isLt; have hq := q.isLt
      have h1 : t.val * n + q.val < (t.val + 1) * n := by nlinarith
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right n (by omega)))
    simp [inWire, hdm.1, hdm.2]
  have h1 : (bellCNOTLayer D n).gates = (List.finRange D).flatMap (stageBellCNOTGates D n) := by
    simp only [bellCNOTLayer, finRange_mul_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    simp only [stageBellCNOTGates]
    refine List.map_congr_left fun q _ => ?_
    have hdm := flat_div_mod t q (by
      have ht := t.isLt; have hq := q.isLt
      have h1 : t.val * n + q.val < (t.val + 1) * n := by nlinarith
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right n (by omega)))
    simp [inWire, outWire, hdm.1, hdm.2]
  have h2 : (parallelLayersLayer D p).gates = (List.finRange D).flatMap (stageLayerGates D p) := rfl
  have h3 : (measCNOTLayer D n).gates = (List.finRange D).flatMap (stageMeasCNOTGates D n) := by
    simp only [measCNOTLayer, finRange_mul_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    simp only [stageMeasCNOTGates]
    refine List.map_congr_left fun q _ => ?_
    have hdm := flat_div_mod t q (by
      have ht := t.isLt; have hq := q.isLt
      have h1 : t.val * n + q.val < (t.val + 1) * n := by nlinarith
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right n (by omega)))
    simp [prevWire, inWire, hdm.1, hdm.2]
  have h4 : (prevHLayer D n).gates = (List.finRange D).flatMap (stageHPrevGates D n) := by
    simp only [prevHLayer, finRange_mul_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    simp only [stageHPrevGates]
    refine List.map_congr_left fun q _ => ?_
    have hdm := flat_div_mod t q (by
      have ht := t.isLt; have hq := q.isLt
      have h1 : t.val * n + q.val < (t.val + 1) * n := by nlinarith
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right n (by omega)))
    simp [prevWire, hdm.1, hdm.2]
  have supp_in (t : Fin D) (g : Gate (Fin (baseWidth D n))) (hg : g ∈ stageHInGates D n t) :
      ∀ w ∈ g.support, (2 * t.val + 1) * n ≤ w.val ∧ w.val < (2 * t.val + 2) * n := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    intro w hw
    have : w = blockWire D n (2 * t.val + 1) (by have := t.isLt; omega) q := by simpa [Gate.support] using hw
    subst this; have hq := q.isLt; dsimp [blockWire]; constructor <;> [exact Nat.le_add_right ..; nlinarith]
  have supp_bell (t : Fin D) (g : Gate (Fin (baseWidth D n))) (hg : g ∈ stageBellCNOTGates D n t) :
      ∀ w ∈ g.support, (2 * t.val + 1) * n ≤ w.val ∧ w.val < (2 * t.val + 3) * n := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    intro w hw
    have hq := q.isLt
    rcases (by simpa [Gate.support] using hw :
        w = blockWire D n (2 * t.val + 1) (by have := t.isLt; omega) q ∨
        w = blockWire D n (2 * t.val + 2) (by have := t.isLt; omega) q) with rfl | rfl <;>
      (dsimp [blockWire]; constructor <;> nlinarith)
  have supp_layer (t : Fin D) (g : Gate (Fin (baseWidth D n))) (hg : g ∈ stageLayerGates D p t) :
      ∀ w ∈ g.support, (2 * t.val + 2) * n ≤ w.val ∧ w.val < (2 * t.val + 3) * n := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
    intro w hw
    rw [Gate.support_rename, Finset.mem_map] at hw
    obtain ⟨q, _, rfl⟩ := hw
    have hq := q.isLt
    dsimp [blockEmb, blockWire]
    constructor <;> nlinarith
  have supp_choi (t : Fin D) (g : Gate (Fin (baseWidth D n))) (hg : g ∈ stageChoiGates D p t) :
      ∀ w ∈ g.support, (2 * t.val + 1) * n ≤ w.val ∧ w.val < (2 * t.val + 3) * n := by
    simp only [stageChoiGates, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · intro w hw; have h := supp_in t g hg w hw; constructor <;> nlinarith
    · exact supp_bell t g hg
    · intro w hw; have h := supp_layer t g hg w hw; constructor <;> nlinarith
  have supp_mcn (t : Fin D) (g : Gate (Fin (baseWidth D n))) (hg : g ∈ stageMeasCNOTGates D n t) :
      ∀ w ∈ g.support, (2 * t.val) * n ≤ w.val ∧ w.val < (2 * t.val + 2) * n := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    intro w hw
    have hq := q.isLt
    rcases (by simpa [Gate.support] using hw :
        w = blockWire D n (2 * t.val) (by have := t.isLt; omega) q ∨
        w = blockWire D n (2 * t.val + 1) (by have := t.isLt; omega) q) with rfl | rfl <;>
      (dsimp [blockWire]; constructor <;> nlinarith)
  have supp_prev (t : Fin D) (g : Gate (Fin (baseWidth D n))) (hg : g ∈ stageHPrevGates D n t) :
      ∀ w ∈ g.support, (2 * t.val) * n ≤ w.val ∧ w.val < (2 * t.val + 1) * n := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    intro w hw
    have : w = blockWire D n (2 * t.val) (by have := t.isLt; omega) q := by simpa [Gate.support] using hw
    subst this; have hq := q.isLt; dsimp [blockWire]; constructor <;> [exact Nat.le_add_right ..; nlinarith]
  have supp_meas (t : Fin D) (g : Gate (Fin (baseWidth D n))) (hg : g ∈ stageMeasGates D n t) :
      ∀ w ∈ g.support, (2 * t.val) * n ≤ w.val ∧ w.val < (2 * t.val + 2) * n := by
    simp only [stageMeasGates, List.mem_append] at hg
    rcases hg with hg | hg
    · exact supp_mcn t g hg
    · intro w hw; have h := supp_prev t g hg w hw; constructor <;> nlinarith
  have hord : (List.finRange D).Pairwise (fun a b : Fin D => a.val < b.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij; simpa using hij
  simp only [stageAProgram, run_cons, run_nil, h0, h1, h2, h3, h4]
  have step1 : sweep ((List.finRange D).flatMap (stageBellCNOTGates D n))
      (sweep ((List.finRange D).flatMap (stageHInGates D n)) ψ) =
      sweep ((List.finRange D).flatMap (fun t => stageHInGates D n t ++ stageBellCNOTGates D n t)) ψ := by
    apply sweep_interleave_comm
    refine hord.imp fun {a b} hab g hg h hh => Finset.disjoint_left.mpr fun w hwg hwh => ?_
    have hga := supp_bell a g hg w hwg
    have hhb := supp_in b h hh w hwh
    have : (2 * a.val + 3) * n ≤ (2 * b.val + 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
  rw [step1]
  have step2 : sweep ((List.finRange D).flatMap (stageLayerGates D p))
      (sweep ((List.finRange D).flatMap (fun t => stageHInGates D n t ++ stageBellCNOTGates D n t)) ψ) =
      sweep ((List.finRange D).flatMap (stageChoiGates D p)) ψ := by
    apply sweep_interleave_comm
    refine hord.imp fun {a b} hab g hg h hh => Finset.disjoint_left.mpr fun w hwg hwh => ?_
    have hga := supp_layer a g hg w hwg
    have hhb : (2 * b.val + 1) * n ≤ w.val ∧ w.val < (2 * b.val + 3) * n := by
      rcases List.mem_append.mp hh with hh | hh
      · have := supp_in b h hh w hwh; constructor <;> nlinarith
      · exact supp_bell b h hh w hwh
    have : (2 * a.val + 3) * n ≤ (2 * b.val + 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
  rw [step2]
  have step3 (φ : Ket (Fin (baseWidth D n))) :
      sweep ((List.finRange D).flatMap (stageHPrevGates D n))
        (sweep ((List.finRange D).flatMap (stageMeasCNOTGates D n)) φ) =
      sweep ((List.finRange D).flatMap (stageMeasGates D n)) φ := by
    apply sweep_interleave_comm
    refine hord.imp fun {a b} hab g hg h hh => Finset.disjoint_left.mpr fun w hwg hwh => ?_
    have hga := supp_prev a g hg w hwg
    have hhb := supp_mcn b h hh w hwh
    have : (2 * a.val + 1) * n ≤ (2 * b.val) * n := Nat.mul_le_mul_right n (by omega)
    omega
  rw [step3]
  apply sweep_interleave_comm
  refine hord.imp fun {a b} hab g hg h hh => Finset.disjoint_left.mpr fun w hwg hwh => ?_
  have hga := supp_meas a g hg w hwg
  have hhb := supp_choi b h hh w hwh
  have : (2 * a.val + 2) * n ≤ (2 * b.val + 1) * n := Nat.mul_le_mul_right n (by omega)
  omega

/-- Spectator wires outside blocks `{2*t, 2*t+1, 2*t+2}`. -/
private abbrev StageSpec (D n : ℕ) (t : Fin D) :=
  {w : Fin (baseWidth D n) // ¬ (2 * t.val * n ≤ w.val ∧ w.val < (2 * t.val + 3) * n)}

private def stageEquiv (D n : ℕ) (t : Fin D) :
    Seed.Native.Triple n ⊕ StageSpec D n t ≃ Fin (baseWidth D n) where
  toFun
    | .inl (.inl (.inl q)) => blockWire D n (2 * t.val) (by have := t.isLt; omega) q
    | .inl (.inl (.inr q)) => blockWire D n (2 * t.val + 1) (by have := t.isLt; omega) q
    | .inl (.inr q) => blockWire D n (2 * t.val + 2) (by have := t.isLt; omega) q
    | .inr w => w.val
  invFun w :=
    if h : 2 * t.val * n ≤ w.val ∧ w.val < (2 * t.val + 3) * n then
      if h1 : w.val < (2 * t.val + 1) * n then
        .inl (.inl (.inl ⟨w.val - 2 * t.val * n, by
          have : (2 * t.val + 1) * n = 2 * t.val * n + n := by ring
          omega⟩))
      else if h2 : w.val < (2 * t.val + 2) * n then
        .inl (.inl (.inr ⟨w.val - (2 * t.val + 1) * n, by
          have : (2 * t.val + 2) * n = (2 * t.val + 1) * n + n := by ring
          omega⟩))
      else
        .inl (.inr ⟨w.val - (2 * t.val + 2) * n, by
          have : (2 * t.val + 3) * n = (2 * t.val + 2) * n + n := by ring
          omega⟩)
    else .inr ⟨w, h⟩
  left_inv x := by
    rcases x with ((q | q) | q) | ⟨w, hw⟩
    · have hq := q.isLt
      have hrange : 2 * t.val * n ≤ (2 * t.val) * n + q.val ∧
          (2 * t.val) * n + q.val < (2 * t.val + 3) * n := by constructor <;> nlinarith
      have h1 : (2 * t.val) * n + q.val < (2 * t.val + 1) * n := by nlinarith
      simp [blockWire, hrange, h1]
    · have hq := q.isLt
      have hrange : 2 * t.val * n ≤ (2 * t.val + 1) * n + q.val ∧
          (2 * t.val + 1) * n + q.val < (2 * t.val + 3) * n := by constructor <;> nlinarith
      have h1 : ¬ (2 * t.val + 1) * n + q.val < (2 * t.val + 1) * n := by omega
      have h2 : (2 * t.val + 1) * n + q.val < (2 * t.val + 2) * n := by nlinarith
      simp [blockWire, hrange, h1, h2]
    · have hq := q.isLt
      have hrange : 2 * t.val * n ≤ (2 * t.val + 2) * n + q.val ∧
          (2 * t.val + 2) * n + q.val < (2 * t.val + 3) * n := by constructor <;> nlinarith
      have h1 : ¬ (2 * t.val + 2) * n + q.val < (2 * t.val + 1) * n := by nlinarith
      have h2 : ¬ (2 * t.val + 2) * n + q.val < (2 * t.val + 2) * n := by omega
      simp [blockWire, hrange, h1, h2]
    · simp [hw]
  right_inv w := by
    by_cases h : 2 * t.val * n ≤ w.val ∧ w.val < (2 * t.val + 3) * n
    · by_cases h1 : w.val < (2 * t.val + 1) * n
      · simp only [h, h1, dite_true]; apply Fin.ext; dsimp [blockWire]; omega
      · by_cases h2 : w.val < (2 * t.val + 2) * n
        · simp only [h, h1, h2, dite_true, dite_false]; apply Fin.ext; dsimp [blockWire]; omega
        · simp only [h, h1, h2, dite_false]; apply Fin.ext; dsimp [blockWire]; omega
    · simp [h]

private theorem scatter_some_eq_cnot_sweep {W : Type*} [DecidableEq W] {n : ℕ}
    (e : Fin n ⊕ Fin n ↪ W) (ψ : Ket W) :
    sweep ((Scatter.layer (some : Fin n → Option (Fin n))).rename e).gates ψ =
      sweep ((List.finRange n).map fun q =>
        Gate.cnot (e (.inl q)) (e (.inr q)) (e.injective.ne (by simp))) ψ := by
  have htargets : ∀ q : Fin n, Scatter.targets (some : Fin n → Option (Fin n)) q = {Sum.inr q} := by
    intro q; ext x; cases x with
    | inl a => simp [Scatter.targets]
    | inr a => simp [Scatter.targets, eq_comm]
  have h1 : sweep ((Scatter.layer (some : Fin n → Option (Fin n))).rename e).gates ψ =
      sweep ((List.finRange n).map fun q =>
        Gate.fanout (e (.inl q)) {e (.inr q)} (by simp [e.injective.ne])) ψ := by
    let gs₁ := ((Scatter.layer (some : Fin n → Option (Fin n))).rename e).gates
    let gs₂ := (List.finRange n).map fun q =>
      Gate.fanout (e (.inl q)) {e (.inr q)} (by simp [e.injective.ne])
    have hperm : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)).mpr fun q => by simp
    have hsc : gs₁ = (Finset.univ : Finset (Fin n)).toList.map fun q =>
        Gate.fanout (e (.inl q)) {e (.inr q)} (by simp [e.injective.ne]) := by
      simp only [gs₁, Layer.rename, Scatter.layer, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp [Scatter.gate, Gate.rename, htargets]
    have hgs₁_disj : gs₁.Pairwise (fun g h => Disjoint g.support h.support) :=
      ((Scatter.layer (some : Fin n → Option (Fin n))).rename e).disjoint
    have hgs_perm : gs₁.Perm gs₂ := by rw [hsc]; exact hperm.map _
    exact sweep_perm_disjoint hgs_perm hgs₁_disj ψ
  rw [h1]
  clear h1 htargets
  generalize List.finRange n = qs
  induction qs generalizing ψ with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, sweep_cons]
    exact ih _

private theorem single_stage_teleport (D : ℕ) {n : ℕ} (p : Program (Fin n)) (t : Fin D)
    (Ψ : Ket (Fin (baseWidth D n))) :
    sweep (stageSeqGates D p t) Ψ =
      relabel (stageEquiv D n t)
        (run (parallel (Seed.Native.teleportRegister [paddedLayer p t.val])
          ([] : Program (StageSpec D n t)))
          (relabel (stageEquiv D n t).symm Ψ)) := by
  let e := stageEquiv D n t
  have h_inv : relabel e (relabel e.symm Ψ) = Ψ := by
    funext x; unfold relabel; congr 1; funext j; simp
  conv_lhs => rw [← h_inv]
  rw [← rename_run e]
  set Φ := relabel e (relabel e.symm Ψ)
  -- Expand teleportRegister [L] into its 5 layers
  have hprog :
      ((parallel (Seed.Native.teleportRegister [paddedLayer p t.val])
        ([] : Program (StageSpec D n t))).map (Layer.rename e.toEmbedding)) =
      [(Seed.Native.allH n).rename ((Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n).trans
          ((Function.Embedding.inr : Fin n ⊕ Fin n ↪ Fin n ⊕ (Fin n ⊕ Fin n)).trans
            ((Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm.toEmbedding.trans
              (Function.Embedding.inl.trans e.toEmbedding)))),
       (Scatter.layer (some : Fin n → Option (Fin n))).rename
          ((Function.Embedding.inr : Fin n ⊕ Fin n ↪ Fin n ⊕ (Fin n ⊕ Fin n)).trans
            ((Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm.toEmbedding.trans
              (Function.Embedding.inl.trans e.toEmbedding))),
       (paddedLayer p t.val).rename ((Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n).trans
          ((Function.Embedding.inr : Fin n ⊕ Fin n ↪ Fin n ⊕ (Fin n ⊕ Fin n)).trans
            ((Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm.toEmbedding.trans
              (Function.Embedding.inl.trans e.toEmbedding)))),
       (Scatter.layer (some ∘ id : Fin n → Option (Fin n))).rename
          ((Function.Embedding.inl : Fin n ⊕ Fin n ↪ (Fin n ⊕ Fin n) ⊕ Fin n).trans
            (Function.Embedding.inl.trans e.toEmbedding)),
       (Seed.Native.allH n).rename ((Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n).trans
          ((Function.Embedding.inl : Fin n ⊕ Fin n ↪ (Fin n ⊕ Fin n) ⊕ Fin n).trans
            (Function.Embedding.inl.trans e.toEmbedding)))] := by
    simp only [Seed.Native.teleportRegister, Seed.Native.teleportMatched, Seed.Native.choiProgram,
      Seed.Native.bellProgram, Seed.Native.copy, Circuit.parallel, parallelLayer, idle,
      List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil,
      Layer.rename, List.map_map, Function.comp_def]
    refine List.ext_getElem (by rfl) fun i hi₁ hi₂ => ?_
    have hi : i < 5 := hi₁
    interval_cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ, Layer.mk.injEq] <;>
      apply List.map_congr_left <;> intro g _ <;>
      cases g <;> simp [Gate.rename, Finset.map_map] <;> rfl
  rw [hprog]
  simp only [run_cons, run_nil, stageSeqGates, stageChoiGates, stageMeasGates, sweep_append]
  have hL0 (χ : Ket (Fin (baseWidth D n))) :
      sweep ((Seed.Native.allH n).rename ((Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n).trans
        ((Function.Embedding.inr : Fin n ⊕ Fin n ↪ Fin n ⊕ (Fin n ⊕ Fin n)).trans
          ((Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm.toEmbedding.trans
            (Function.Embedding.inl.trans e.toEmbedding))))).gates χ =
      sweep (stageHInGates D n t) χ := by
    congr 1
    simp only [Seed.Native.allH, NativePauli.gates, List.filter_true, Layer.rename, List.map_map,
      stageHInGates]
    refine List.map_congr_left fun q _ => rfl
  have hL1 (χ : Ket (Fin (baseWidth D n))) :
      sweep ((Scatter.layer (some : Fin n → Option (Fin n))).rename
        ((Function.Embedding.inr : Fin n ⊕ Fin n ↪ Fin n ⊕ (Fin n ⊕ Fin n)).trans
          ((Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm.toEmbedding.trans
            (Function.Embedding.inl.trans e.toEmbedding)))).gates χ =
      sweep (stageBellCNOTGates D n t) χ := by
    rw [scatter_some_eq_cnot_sweep]
    rfl
  have hL2 (χ : Ket (Fin (baseWidth D n))) :
      sweep ((paddedLayer p t.val).rename ((Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n).trans
        ((Function.Embedding.inr : Fin n ⊕ Fin n ↪ Fin n ⊕ (Fin n ⊕ Fin n)).trans
          ((Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm.toEmbedding.trans
            (Function.Embedding.inl.trans e.toEmbedding))))).gates χ =
      sweep (stageLayerGates D p t) χ := by
    congr 1
  have hL3 (χ : Ket (Fin (baseWidth D n))) :
      sweep ((Scatter.layer (some ∘ id : Fin n → Option (Fin n))).rename
        ((Function.Embedding.inl : Fin n ⊕ Fin n ↪ (Fin n ⊕ Fin n) ⊕ Fin n).trans
          (Function.Embedding.inl.trans e.toEmbedding))).gates χ =
      sweep (stageMeasCNOTGates D n t) χ := by
    exact scatter_some_eq_cnot_sweep _ χ
  have hL4 (χ : Ket (Fin (baseWidth D n))) :
      sweep ((Seed.Native.allH n).rename ((Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n).trans
        ((Function.Embedding.inl : Fin n ⊕ Fin n ↪ (Fin n ⊕ Fin n) ⊕ Fin n).trans
          (Function.Embedding.inl.trans e.toEmbedding)))).gates χ =
      sweep (stageHPrevGates D n t) χ := by
    congr 1
    simp only [Seed.Native.allH, NativePauli.gates, List.filter_true, Layer.rename, List.map_map,
      stageHPrevGates]
    refine List.map_congr_left fun q _ => rfl
  rw [hL0, hL1, hL2, hL3, hL4]

/-- Exact action of Stage A on `cleanPrefix (data_le_base D n) ψ`. -/
theorem stageAProgram_action (D : ℕ) {n : ℕ} (p : Program (Fin n)) (ψ : Ket (Fin n))
    (y : Fin (baseWidth D n) → Bool) :
    run (stageAProgram D p) (cleanPrefix (data_le_base D n) ψ) y =
      ((1 / 2 : ℂ) ^ (D * n)) *
        teleportedKet D p (bellBits D n y) ψ (outBits D n y) := by
  rw [stageA_eq_sequential]
  -- Prove invariant by induction on prefix `s ≤ D` of `List.finRange D`
  have hprefix : ∀ (s : ℕ) (hs : s ≤ D) (y : Fin (baseWidth D n) → Bool),
      sweep (((List.finRange D).take s).flatMap (stageSeqGates D p))
        (cleanPrefix (data_le_base D n) ψ) y =
      if ∀ w : Fin (baseWidth D n), (2 * s + 1) * n ≤ w.val → y w = false then
        ((1 / 2 : ℂ) ^ (s * n)) *
          teleportedPrefix D p (bellBits D n y) s hs ψ
            (blockBits D n (2 * s) (by omega) y)
      else 0 := by
    intro s
    induction s with
    | zero =>
      intro _ y
      simp only [List.take_zero, List.flatMap_nil, sweep_nil, zero_mul, pow_zero, one_mul,
        teleportedPrefix, Nat.mul_zero, zero_add]
      simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
      by_cases h : ∀ w : Fin (baseWidth D n), n ≤ w.val → y w = false
      · rw [ite_eq_left ((writePrefixClean_iff (data_le_base D n) y).mpr h), ite_eq_left h]
        congr 1; funext q
        exact congrArg y (Fin.ext (by simp [writePrefixLayout, blockWire]))
      · rw [ite_eq_right (mt (writePrefixClean_iff (data_le_base D n) y).mp h), ite_eq_right h]
    | succ s ih =>
      intro hs y
      have hs_lt : s < D := by omega
      have htake : (List.finRange D).take (s + 1) =
          (List.finRange D).take s ++ [⟨s, hs_lt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hs_lt)]
        simp
      rw [htake, List.flatMap_append, List.flatMap_singleton, sweep_append]
      set Ψ := sweep (((List.finRange D).take s).flatMap (stageSeqGates D p))
        (cleanPrefix (data_le_base D n) ψ)
      have hΨ : ∀ z : Fin (baseWidth D n) → Bool,
          Ψ z = if ∀ w : Fin (baseWidth D n), (2 * s + 1) * n ≤ w.val → z w = false then
            ((1 / 2 : ℂ) ^ (s * n)) *
              teleportedPrefix D p (bellBits D n z) s (by omega) ψ
                (blockBits D n (2 * s) (by omega) z)
          else 0 := ih (by omega)
      let t : Fin D := ⟨s, hs_lt⟩
      let e := stageEquiv D n t
      rw [single_stage_teleport D p t Ψ]
      -- Construct the pre-teleportation state on `Fin n ⊕ StageSpec D n t`
      let Φ_in : Ket (Fin n ⊕ StageSpec D n t) := fun x =>
        if ∀ w : StageSpec D n t, (2 * s + 3) * n ≤ w.val.val → x (.inr w) = false then
          let z : Fin (baseWidth D n) → Bool := fun w =>
            match e.symm w with
            | .inl (.inl (.inl q)) => x (.inl q)
            | .inl (.inl (.inr _)) => false
            | .inl (.inr _) => false
            | .inr u => x (.inr u)
          ((1 / 2 : ℂ) ^ (s * n)) *
            teleportedPrefix D p (bellBits D n z) s (by omega) ψ (x ∘ Sum.inl)
        else 0
      have h_gateIn : relabel e.symm Ψ = Manuscript.Teleport.gateInput Φ_in := by
        funext x
        simp only [relabel, Manuscript.Teleport.gateInput]
        rw [hΨ]
        -- Check fresh condition on blocks 2*s+1, 2*s+2 and higher blocks
        have hcond :
            (∀ w : Fin (baseWidth D n), (2 * s + 1) * n ≤ w.val → x (e.symm w) = false) ↔
            ((∀ i : Fin n, x (.inl (.inl (.inr i))) = false) ∧
             (∀ i : Fin n, x (.inl (.inr i)) = false)) ∧
            (∀ w : StageSpec D n t, (2 * s + 3) * n ≤ w.val.val → x (.inr w) = false) := by
          constructor
          · intro hall
            refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun w hw => ?_⟩
            · have hi := hall (blockWire D n (2 * s + 1) (by omega) i) (Nat.le_add_right ..)
              have hinv : e.symm (blockWire D n (2 * s + 1) (by omega) i) = .inl (.inl (.inr i)) :=
                e.symm_apply_apply (.inl (.inl (.inr i)))
              rwa [hinv] at hi
            · have hi := hall (blockWire D n (2 * s + 2) (by omega) i)
                (by dsimp [blockWire]; nlinarith [i.isLt])
              have hinv : e.symm (blockWire D n (2 * s + 2) (by omega) i) = .inl (.inr i) :=
                e.symm_apply_apply (.inl (.inr i))
              rwa [hinv] at hi
            · have hw' := hall w.val (by nlinarith)
              have hinv : e.symm w.val = .inr w := e.symm_apply_apply (.inr w)
              rwa [hinv] at hw'
          · rintro ⟨⟨h1, h2⟩, h3⟩ w hw
            cases hx : e.symm w with
            | inl u =>
              have hw_eq : e (.inl u) = w := by rw [← hx, e.apply_symm_apply]
              rcases u with (q | q) | q
              · exfalso
                have : w.val = (2 * s) * n + q.val := by rw [← hw_eq]; rfl
                have hq := q.isLt; nlinarith
              · exact h1 q
              · exact h2 q
            | inr u =>
              have hu_eq : u.val = w := by
                have : e (.inr u) = w := by rw [← hx, e.apply_symm_apply]
                exact this
              have hu_not := u.property
              have hu_ge : (2 * s + 3) * n ≤ u.val.val := by
                rw [hu_eq] at hu_not ⊢
                by_contra hlt; push Not at hlt
                exact hu_not ⟨by nlinarith, hlt⟩
              exact h3 u hu_ge
        by_cases hA : (∀ i : Fin n, x (.inl (.inl (.inr i))) = false) ∧
            (∀ i : Fin n, x (.inl (.inr i)) = false)
        · rw [ite_eq_left hA]
          simp only [Φ_in, Sum.elim_inr, Function.comp_apply]
          by_cases hB : ∀ w : StageSpec D n t, (2 * s + 3) * n ≤ w.val.val → x (.inr w) = false
          · rw [ite_eq_left (hcond.mpr ⟨hA, hB⟩), ite_eq_left hB]
            congr 1
            · have hbell : ∀ (b₁ b₂ : Fin (bellWidth D n) → Bool),
                  (∀ k : Fin (bellWidth D n), k.val < 2 * s * n → b₁ k = b₂ k) →
                  ∀ (r : ℕ) (hr : r ≤ s),
                    teleportedPrefix D p b₁ r (by omega) ψ =
                    teleportedPrefix D p b₂ r (by omega) ψ := by
                intro b₁ b₂ hagree r
                induction r with
                | zero => intro _; rfl
                | succ r ihr =>
                  intro hr
                  simp only [teleportedPrefix]
                  rw [ihr (by omega)]
                  have hnu : nuOf b₁ r (by omega) = nuOf b₂ r (by omega) := by
                    funext q; apply hagree
                    have hq := q.isLt; dsimp; nlinarith
                  have hmu : muOf b₁ r (by omega) = muOf b₂ r (by omega) := by
                    funext q; apply hagree
                    have hq := q.isLt; dsimp; nlinarith
                  rw [hnu, hmu]
              have hblock : blockBits D n (2 * s) (by omega) (x ∘ e.symm) =
                  fun q => x (.inl (.inl (.inl q))) := by
                funext q
                change x (e.symm (blockWire D n (2 * s) (by omega) q)) = _
                rw [show e.symm (blockWire D n (2 * s) (by omega) q) = .inl (.inl (.inl q)) from
                  e.symm_apply_apply (.inl (.inl (.inl q)))]
              rw [hblock]
              refine congrFun (hbell _ _ ?_ s (le_refl s)) _
              intro k hk
              simp only [bellBits, Function.comp_apply]
              have hnotin : ¬ (2 * t.val * n ≤ (bellWire D n k).val ∧
                  (bellWire D n k).val < (2 * t.val + 3) * n) := by
                dsimp [bellWire, t]; omega
              have hinv : e.symm (bellWire D n k) = .inr ⟨bellWire D n k, hnotin⟩ :=
                e.symm_apply_apply (.inr ⟨bellWire D n k, hnotin⟩)
              rw [hinv]
          · rw [ite_eq_right hB]
            have hnot : ¬ ∀ w : Fin (baseWidth D n), (2 * s + 1) * n ≤ w.val → x (e.symm w) = false :=
              fun hall => hB (hcond.mp hall).2
            rw [ite_eq_right hnot]
        · rw [ite_eq_right hA]
          have hnot : ¬ ∀ w : Fin (baseWidth D n), (2 * s + 1) * n ≤ w.val → (x ∘ e.symm) w = false :=
            fun hall => hA (hcond.mp hall).1
          rw [ite_eq_right hnot]
      rw [h_gateIn]
      -- Apply `Manuscript.Teleport.gate_teleport`!
      let ν := blockBits D n (2 * s) (by omega) y
      let μ := blockBits D n (2 * s + 1) (by omega) y
      let w_out : Fin n ⊕ StageSpec D n t → Bool :=
        Sum.elim (blockBits D n (2 * s + 2) (by omega) y) (fun u => y u.val)
      have hy_eq : y ∘ e =
          Sum.elim (Sum.elim (Sum.elim ν μ) (w_out ∘ Sum.inl)) (w_out ∘ Sum.inr) := by
        funext x
        rcases x with ((q | q) | q) | u <;> rfl
      change run (parallel (Seed.Native.teleportRegister [paddedLayer p t.val])
        ([] : Program (StageSpec D n t))) (Manuscript.Teleport.gateInput Φ_in) (y ∘ e) = _
      rw [hy_eq]
      change Manuscript.Teleport.gateBranch [paddedLayer p t.val] μ ν Φ_in w_out = _
      rw [Manuscript.Teleport.gate_teleport [paddedLayer p t.val] μ ν Φ_in]
      simp only [Pi.smul_apply, smul_eq_mul]
      -- Now evaluate `Spectator.parallel_slice` on `w_out`!
      have hslice := congrFun (Spectator.parallel_slice [paddedLayer p t.val]
        (Manuscript.Teleport.pauliX μ (Manuscript.Teleport.pauliZ ν Φ_in)) (w_out ∘ Sum.inr))
        (w_out ∘ Sum.inl)
      have hrec : Sum.elim (w_out ∘ Sum.inl) (w_out ∘ Sum.inr) = w_out := by
        funext x; cases x <;> rfl
      simp only [Spectator.slice, hrec] at hslice
      rw [hslice]
      -- Check freshness of wires `≥ (2*(s+1)+1)*n = (2*s+3)*n`
      have hfresh_iff :
          (∀ w : Fin (baseWidth D n), (2 * (s + 1) + 1) * n ≤ w.val → y w = false) ↔
          (∀ u : StageSpec D n t, (2 * s + 3) * n ≤ u.val.val → (w_out ∘ Sum.inr) u = false) := by
        constructor
        · intro h u hu; exact h u.val (by simpa [show 2 * (s + 1) + 1 = 2 * s + 3 by omega] using hu)
        · intro h w hw
          have hnot : ¬ (2 * t.val * n ≤ w.val ∧ w.val < (2 * t.val + 3) * n) := by
            rintro ⟨_, hlt⟩
            dsimp [t] at hlt
            have : (2 * (s + 1) + 1) * n = (2 * s + 3) * n := by ring
            omega
          exact h ⟨w, hnot⟩ (by simpa [show 2 * (s + 1) + 1 = 2 * s + 3 by omega] using hw)
      by_cases hfresh : ∀ w : Fin (baseWidth D n), (2 * (s + 1) + 1) * n ≤ w.val → y w = false
      · rw [ite_eq_left hfresh]
        have hfresh_u := hfresh_iff.mp hfresh
        -- Show the slice of `pauliX μ (pauliZ ν Φ_in)` equals `(1/2)^(s*n) • pauliX μ (pauliZ ν (teleportedPrefix ... s ψ))`
        have hslice_in : Spectator.slice
            (Manuscript.Teleport.pauliX μ (Manuscript.Teleport.pauliZ ν Φ_in))
            (w_out ∘ Sum.inr) =
            ((1 / 2 : ℂ) ^ (s * n)) •
              CliffordFixedPauli.pauliX (muOf (bellBits D n y) s hs_lt)
                (CliffordFixedPauli.pauliZ (nuOf (bellBits D n y) s hs_lt)
                  (teleportedPrefix D p (bellBits D n y) s (by omega) ψ)) := by
          funext x
          simp only [Spectator.slice, Manuscript.Teleport.pauliX, Manuscript.Teleport.pauliZ, Φ_in,
            Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr,
            CliffordFixedPauli.pauliX, CliffordFixedPauli.pauliZ, Pi.smul_apply, smul_eq_mul]
          rw [ite_eq_left hfresh_u]
          have hν_eq : ν = nuOf (bellBits D n y) s hs_lt := rfl
          have hμ_eq : μ = muOf (bellBits D n y) s hs_lt := rfl
          have htp_eq :
              teleportedPrefix D p
                (bellBits D n fun w =>
                  match e.symm w with
                  | .inl (.inl (.inl q)) => xor (x q) (μ q)
                  | .inl (.inl (.inr _)) => false
                  | .inl (.inr _) => false
                  | .inr u => (w_out ∘ Sum.inr) u)
                s (by omega) ψ =
              teleportedPrefix D p (bellBits D n y) s (by omega) ψ := by
            have hbell : ∀ (b₁ b₂ : Fin (bellWidth D n) → Bool),
                (∀ k : Fin (bellWidth D n), k.val < 2 * s * n → b₁ k = b₂ k) →
                ∀ (r : ℕ) (hr : r ≤ s),
                  teleportedPrefix D p b₁ r (by omega) ψ =
                  teleportedPrefix D p b₂ r (by omega) ψ := by
              intro b₁ b₂ hagree r
              induction r with
              | zero => intro _; rfl
              | succ r ihr =>
                intro hr; simp only [teleportedPrefix]; rw [ihr (by omega)]
                have hnu : nuOf b₁ r (by omega) = nuOf b₂ r (by omega) := by
                  funext q; apply hagree; have hq := q.isLt; dsimp; nlinarith
                have hmu : muOf b₁ r (by omega) = muOf b₂ r (by omega) := by
                  funext q; apply hagree; have hq := q.isLt; dsimp; nlinarith
                rw [hnu, hmu]
            refine hbell _ _ (fun k hk => ?_) s (le_refl s)
            simp only [bellBits]
            have hnotin : ¬ (2 * t.val * n ≤ (bellWire D n k).val ∧
                (bellWire D n k).val < (2 * t.val + 3) * n) := by
              dsimp [bellWire, t]; omega
            have hinv : e.symm (bellWire D n k) = .inr ⟨bellWire D n k, hnotin⟩ :=
              e.symm_apply_apply (.inr ⟨bellWire D n k, hnotin⟩)
            rw [hinv]; rfl
          rw [htp_eq, hν_eq, hμ_eq]
          have harg : (fun i => xor (x i) (muOf (bellBits D n y) s hs_lt i)) =
              (Sum.elim (fun i => xor (x i) (muOf (bellBits D n y) s hs_lt i)) (w_out ∘ Sum.inr)) ∘ Sum.inl := rfl
          rw [← harg]
          ring
        rw [hslice_in, ← linearRun_apply, map_smul]
        simp only [linearRun_apply, Pi.smul_apply, smul_eq_mul, teleportedPrefix]
        have hpow : (1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ (s * n) = (1 / 2 : ℂ) ^ ((s + 1) * n) := by
          rw [← pow_add, show n + s * n = (s + 1) * n by ring]
        rw [← mul_assoc, hpow]
        rfl
      · rw [ite_eq_right hfresh]
        have hnot_u : ¬ ∀ u : StageSpec D n t, (2 * s + 3) * n ≤ u.val.val → (w_out ∘ Sum.inr) u = false :=
          fun h => hfresh (hfresh_iff.mpr h)
        have hzero : Spectator.slice
            (Manuscript.Teleport.pauliX μ (Manuscript.Teleport.pauliZ ν Φ_in))
            (w_out ∘ Sum.inr) = (0 : Ket (Fin n)) := by
          funext x
          simp only [Spectator.slice, Manuscript.Teleport.pauliX, Manuscript.Teleport.pauliZ, Φ_in,
            Sum.elim_comp_inr, Sum.elim_inr, Pi.zero_apply]
          rw [ite_eq_right hnot_u, mul_zero]
        rw [hzero, ← linearRun_apply, map_zero]
        simp
  have hD := hprefix D (le_refl D) y
  rw [List.take_of_length_le (by simp)] at hD
  rw [hD]
  have hvac : ∀ w : Fin (baseWidth D n), (2 * D + 1) * n ≤ w.val → y w = false := fun w hw =>
    (not_le_of_gt w.isLt hw).elim
  rw [ite_eq_left hvac]
  rfl

/-! ## Stage B: 5-clock combined GraphPhase (Z^{Ub} + commutation + Z-part of (-i)^{c_k}) -/

def graphActive (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (idx : Fin (bellWidth D n * baseWidth D n)) : Bool :=
  have hW : 0 < baseWidth D n := by
    have hi := idx.isLt
    by_contra h
    have hz : baseWidth D n = 0 := by omega
    have h0 : bellWidth D n * baseWidth D n = 0 := by rw [hz, Nat.mul_zero]
    omega
  let j : Fin (bellWidth D n) := ⟨idx.val / baseWidth D n, (Nat.div_lt_iff_lt_mul hW).mpr idx.isLt⟩
  let r : Fin (baseWidth D n) := ⟨idx.val % baseWidth D n, Nat.mod_lt _ hW⟩
  if r.val < j.val then false
  else if r.val = j.val then decide (2 ≤ (4 - framePhase D p j) % 4)
  else if hM : r.val < bellWidth D n then frameComm D p j ⟨r.val, hM⟩
  else frameU D p j ⟨r.val - bellWidth D n, by
    have hr := r.isLt; have heq := base_eq_bell_add D n; omega⟩

def graphU (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (idx : Fin (bellWidth D n * baseWidth D n)) : Fin (baseWidth D n + 1) :=
  have hW : 0 < baseWidth D n := by
    have hi := idx.isLt
    by_contra h
    have hz : baseWidth D n = 0 := by omega
    have h0 : bellWidth D n * baseWidth D n = 0 := by rw [hz, Nat.mul_zero]
    omega
  let j := idx.val / baseWidth D n
  if graphActive D p idx then
    ⟨j, lt_trans (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hW).mpr idx.isLt) (bell_le_base D n))
      (Nat.lt_succ_self _)⟩
  else ⟨baseWidth D n, Nat.lt_succ_self _⟩

def graphV (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (idx : Fin (bellWidth D n * baseWidth D n)) : Fin (baseWidth D n + 1) :=
  have hW : 0 < baseWidth D n := by
    have hi := idx.isLt
    by_contra h
    have hz : baseWidth D n = 0 := by omega
    have h0 : bellWidth D n * baseWidth D n = 0 := by rw [hz, Nat.mul_zero]
    omega
  let r := idx.val % baseWidth D n
  if graphActive D p idx then
    ⟨r, Nat.lt_succ_of_lt (Nat.mod_lt _ hW)⟩
  else ⟨baseWidth D n, Nat.lt_succ_self _⟩

def stageBProgram (D : ℕ) {n : ℕ} (p : Program (Fin n)) : Program (Fin (graphWidth D n)) :=
  GraphPhaseEmit.program (graphU D p) (graphV D p)

theorem stageBProgram_depth (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    depth (stageBProgram D p) = 5 := rfl

/-- Diagonal phase applied by Stage B on `Fin (baseWidth D n)`. -/
def stageBPhase (D : ℕ) {n : ℕ} (p : Program (Fin n)) (y : Fin (baseWidth D n) → Bool) : ℂ :=
  (∏ j : Fin (bellWidth D n),
      if bellBits D n y j then Slots.phase (decide (2 ≤ (4 - framePhase D p j) % 4)) else 1) *
  (∏ j : Fin (bellWidth D n), ∏ k : Fin (bellWidth D n),
      if j < k then Slots.phase (bellBits D n y j && bellBits D n y k && frameComm D p j k) else 1) *
  (∏ q : Fin n, Slots.phase (totalFrameU D p (bellBits D n y) q && outBits D n y q))

theorem stageBProgram_action (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (Φ : Ket (Fin (baseWidth D n))) :
    run (stageBProgram D p) (cleanPrefix (base_le_graph D n) Φ) =
      cleanPrefix (base_le_graph D n) (fun y => stageBPhase D p y * Φ y) := by
  have hclean1 : cleanPrefix (base_le_graph D n) Φ =
      relabel finSumFinEquiv (cleanInput (cleanPrefix (Nat.le_succ (baseWidth D n)) Φ)) := by
    rw [← cleanPrefix_trans (Nat.le_succ (baseWidth D n)) (Nat.le_add_right _ _)]
    exact writePrefixLayout_numbered_clean (Equiv.refl _) _
  have hclean2 : cleanPrefix (base_le_graph D n) (fun y => stageBPhase D p y * Φ y) =
      relabel finSumFinEquiv (cleanInput (cleanPrefix (Nat.le_succ (baseWidth D n))
        (fun y => stageBPhase D p y * Φ y))) := by
    rw [← cleanPrefix_trans (Nat.le_succ (baseWidth D n)) (Nat.le_add_right _ _)]
    exact writePrefixLayout_numbered_clean (Equiv.refl _) _
  rw [hclean1, hclean2, stageBProgram, GraphPhaseEmit.program_clean]
  congr 1; congr 1
  funext x
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
  by_cases hx : ∀ q : Fin (baseWidth D n + 1), baseWidth D n ≤ q.val → x q = false
  · have hx' := (writePrefixClean_iff (Nat.le_succ (baseWidth D n)) x).mpr hx
    rw [ite_eq_left hx', ite_eq_left hx']
    have hdummy : x ⟨baseWidth D n, Nat.lt_succ_self _⟩ = false := hx _ (le_refl _)
    let y : Fin (baseWidth D n) → Bool := fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hy_eq : ((x ∘ writePrefixLayout (baseWidth D n) (baseWidth D n).succ
        (Nat.le_succ _)) ∘ Sum.inl) = y := rfl
    rw [hy_eq]
    congr 1
    -- Show `GraphPhase.phase (graphU D p) (graphV D p) x = stageBPhase D p y`
    unfold GraphPhase.phase
    rw [← Equiv.prod_comp (finProdFinEquiv : Fin (bellWidth D n) × Fin (baseWidth D n) ≃
        Fin (bellWidth D n * baseWidth D n))]
    rw [Fintype.prod_prod_type]
    have hpair (j : Fin (bellWidth D n)) (r : Fin (baseWidth D n)) :
        Slots.phase (x (graphV D p (finProdFinEquiv (j, r))) &&
          x (graphU D p (finProdFinEquiv (j, r)))) =
        if r.val < j.val then 1
        else if r.val = j.val then
          if bellBits D n y j then Slots.phase (decide (2 ≤ (4 - framePhase D p j) % 4)) else 1
        else if hM : r.val < bellWidth D n then
          Slots.phase (bellBits D n y j && bellBits D n y ⟨r.val, hM⟩ && frameComm D p j ⟨r.val, hM⟩)
        else
          Slots.phase (bellBits D n y j &&
            frameU D p j ⟨r.val - bellWidth D n, by
              have hr := r.isLt; have heq := base_eq_bell_add D n; omega⟩ &&
            outBits D n y ⟨r.val - bellWidth D n, by
              have hr := r.isLt; have heq := base_eq_bell_add D n; omega⟩) := by
      have hW : 0 < baseWidth D n := Nat.pos_of_ne_zero fun hz => by
        have := r.isLt; omega
      have hval : (finProdFinEquiv (j, r)).val = j.val * baseWidth D n + r.val := by
        simp [finProdFinEquiv]; ring
      have hdiv : (finProdFinEquiv (j, r)).val / baseWidth D n = j.val := by
        rw [hval, Nat.mul_comm j.val _, Nat.add_comm, Nat.add_mul_div_left _ _ hW,
          Nat.div_eq_of_lt r.isLt, Nat.zero_add]
      have hmod : (finProdFinEquiv (j, r)).val % baseWidth D n = r.val := by
        rw [hval, Nat.mul_comm j.val _, Nat.add_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt r.isLt]
      have hact : graphActive D p (finProdFinEquiv (j, r)) =
          if r.val < j.val then false
          else if r.val = j.val then decide (2 ≤ (4 - framePhase D p j) % 4)
          else if hM : r.val < bellWidth D n then frameComm D p j ⟨r.val, hM⟩
          else frameU D p j ⟨r.val - bellWidth D n, by
            have hr := r.isLt; have heq := base_eq_bell_add D n; omega⟩ := by
        unfold graphActive
        simp only [hdiv, hmod]
      have hU : graphU D p (finProdFinEquiv (j, r)) =
          if graphActive D p (finProdFinEquiv (j, r)) then
            ⟨j.val, lt_trans (lt_of_lt_of_le j.isLt (bell_le_base D n)) (Nat.lt_succ_self _)⟩
          else ⟨baseWidth D n, Nat.lt_succ_self _⟩ := by
        unfold graphU; simp only [hdiv]
      have hV : graphV D p (finProdFinEquiv (j, r)) =
          if graphActive D p (finProdFinEquiv (j, r)) then
            ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
          else ⟨baseWidth D n, Nat.lt_succ_self _⟩ := by
        unfold graphV; simp only [hmod]
      rw [hU, hV]
      by_cases hlt : r.val < j.val
      · simp [hact, hlt, hdummy, Slots.phase]
      · by_cases heq : r.val = j.val
        · simp only [hact, heq, ite_true]
          have hxr : x ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ = bellBits D n y j := by
            simp only [bellBits, bellWire, y, heq]
          have hxj : x ⟨j.val, lt_trans (lt_of_lt_of_le j.isLt (bell_le_base D n)) (Nat.lt_succ_self _)⟩ =
              bellBits D n y j := rfl
          cases hdec : decide (2 ≤ (4 - framePhase D p j) % 4) <;>
            cases hb : bellBits D n y j <;>
            simp [hdummy, hxj, hb, Slots.phase]
        · by_cases hM : r.val < bellWidth D n
          · simp only [hact, hlt, heq, hM, ite_false, dite_true]
            have hxr : x ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ = bellBits D n y ⟨r.val, hM⟩ := rfl
            have hxj : x ⟨j.val, lt_trans (lt_of_lt_of_le j.isLt (bell_le_base D n)) (Nat.lt_succ_self _)⟩ =
                bellBits D n y j := rfl
            cases hc : frameComm D p j ⟨r.val, hM⟩ <;>
              cases hbj : bellBits D n y j <;>
              cases hbr : bellBits D n y ⟨r.val, hM⟩ <;>
              simp [hdummy, hxr, hxj, hbj, hbr, Slots.phase]
          · simp only [hact, hlt, heq, hM, ite_false, dite_false]
            let q : Fin n := ⟨r.val - bellWidth D n, by
              have hr := r.isLt; have heq := base_eq_bell_add D n; omega⟩
            have hxr : x ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ = outBits D n y q := by
              simp only [outBits, blockBits, blockWire, y, q]
              congr 1; apply Fin.ext; change r.val = 2 * D * n + (r.val - 2 * D * n)
              unfold bellWidth at hM; omega
            have hxj : x ⟨j.val, lt_trans (lt_of_lt_of_le j.isLt (bell_le_base D n)) (Nat.lt_succ_self _)⟩ =
                bellBits D n y j := rfl
            cases hu : frameU D p j q <;>
              cases hbj : bellBits D n y j <;>
              cases hbq : outBits D n y q <;>
              simp [hdummy, hxr, hxj, hbj, hbq, Slots.phase]
    simp_rw [hpair]
    -- Split the inner product over `Fin (baseWidth D n)` into `Fin (bellWidth D n)` and `Fin n`
    let splitW : Fin (bellWidth D n) ⊕ Fin n ≃ Fin (baseWidth D n) :=
      finSumFinEquiv.trans (finCongr (base_eq_bell_add D n).symm)
    have hinner (j : Fin (bellWidth D n)) :
        (∏ r : Fin (baseWidth D n),
          if r.val < j.val then 1
          else if r.val = j.val then
            if bellBits D n y j then Slots.phase (decide (2 ≤ (4 - framePhase D p j) % 4)) else 1
          else if hM : r.val < bellWidth D n then
            Slots.phase (bellBits D n y j && bellBits D n y ⟨r.val, hM⟩ && frameComm D p j ⟨r.val, hM⟩)
          else
            Slots.phase (bellBits D n y j &&
              frameU D p j ⟨r.val - bellWidth D n, by
                have hr := r.isLt; have heq := base_eq_bell_add D n; omega⟩ &&
              outBits D n y ⟨r.val - bellWidth D n, by
                have hr := r.isLt; have heq := base_eq_bell_add D n; omega⟩)) =
        (if bellBits D n y j then Slots.phase (decide (2 ≤ (4 - framePhase D p j) % 4)) else 1) *
        (∏ k : Fin (bellWidth D n),
          if j < k then Slots.phase (bellBits D n y j && bellBits D n y k && frameComm D p j k) else 1) *
        (∏ q : Fin n, Slots.phase (bellBits D n y j && frameU D p j q && outBits D n y q)) := by
      rw [← Equiv.prod_comp splitW, Fintype.prod_sum_type]
      have hleft :
          (∏ k : Fin (bellWidth D n),
            if (splitW (.inl k)).val < j.val then 1
            else if (splitW (.inl k)).val = j.val then
              if bellBits D n y j then Slots.phase (decide (2 ≤ (4 - framePhase D p j) % 4)) else 1
            else if hM : (splitW (.inl k)).val < bellWidth D n then
              Slots.phase (bellBits D n y j && bellBits D n y ⟨(splitW (.inl k)).val, hM⟩ &&
                frameComm D p j ⟨(splitW (.inl k)).val, hM⟩)
            else
              Slots.phase (bellBits D n y j &&
                frameU D p j ⟨(splitW (.inl k)).val - bellWidth D n, by
                  have hr := (splitW (.inl k)).isLt; have heq := base_eq_bell_add D n; omega⟩ &&
                outBits D n y ⟨(splitW (.inl k)).val - bellWidth D n, by
                  have hr := (splitW (.inl k)).isLt; have heq := base_eq_bell_add D n; omega⟩)) =
          (if bellBits D n y j then Slots.phase (decide (2 ≤ (4 - framePhase D p j) % 4)) else 1) *
          (∏ k : Fin (bellWidth D n),
            if j < k then Slots.phase (bellBits D n y j && bellBits D n y k && frameComm D p j k) else 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ
          (fun k => if j < k then Slots.phase (bellBits D n y j && bellBits D n y k && frameComm D p j k) else 1)
          (Finset.mem_univ j)]
        have hjval : (splitW (.inl j)).val = j.val := rfl
        simp only [hjval, lt_self_iff_false, ite_false, ite_true, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        have hne : k.val ≠ j.val := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
        have hkval : (splitW (.inl k)).val = k.val := rfl
        have hlt_k : k.val < bellWidth D n := k.isLt
        by_cases hkj : k.val < j.val
        · have hnotjk : ¬ j < k := fun h => by have := Fin.lt_def.mp h; omega
          simp [hkval, hkj, hnotjk]
        · have hjk : j < k := Fin.lt_def.mpr (by omega)
          simp [hkval, hkj, hne, hlt_k, hjk]
      have hright :
          (∏ q : Fin n,
            if (splitW (.inr q)).val < j.val then 1
            else if (splitW (.inr q)).val = j.val then
              if bellBits D n y j then Slots.phase (decide (2 ≤ (4 - framePhase D p j) % 4)) else 1
            else if hM : (splitW (.inr q)).val < bellWidth D n then
              Slots.phase (bellBits D n y j && bellBits D n y ⟨(splitW (.inr q)).val, hM⟩ &&
                frameComm D p j ⟨(splitW (.inr q)).val, hM⟩)
            else
              Slots.phase (bellBits D n y j &&
                frameU D p j ⟨(splitW (.inr q)).val - bellWidth D n, by
                  have hr := (splitW (.inr q)).isLt; have heq := base_eq_bell_add D n; omega⟩ &&
                outBits D n y ⟨(splitW (.inr q)).val - bellWidth D n, by
                  have hr := (splitW (.inr q)).isLt; have heq := base_eq_bell_add D n; omega⟩)) =
          ∏ q : Fin n, Slots.phase (bellBits D n y j && frameU D p j q && outBits D n y q) := by
        refine Finset.prod_congr rfl fun q _ => ?_
        have hqval : (splitW (.inr q)).val = bellWidth D n + q.val := rfl
        have hjlt := j.isLt
        have h1 : ¬ (splitW (.inr q)).val < j.val := by omega
        have h2 : (splitW (.inr q)).val ≠ j.val := by omega
        have h3 : ¬ (splitW (.inr q)).val < bellWidth D n := by omega
        simp only [h1, h2, h3, ite_false, dite_false]
        have hsub : (⟨(splitW (.inr q)).val - bellWidth D n, by
          have hr := (splitW (.inr q)).isLt; have heq := base_eq_bell_add D n; omega⟩ : Fin n) = q := by
          apply Fin.ext; dsimp; omega
        rw [hsub]
      rw [hleft, hright]
    simp_rw [hinner, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun q _ => ?_
    unfold totalFrameU
    cases hq : outBits D n y q
    · simp [Slots.phase]
    · simp [phase_boolDot]
  · have hx' := mt (writePrefixClean_iff (Nat.le_succ (baseWidth D n)) x).mp hx
    rw [ite_eq_right hx', ite_eq_right hx', mul_zero]

/-! ## Stage C: 5-clock `LinearExitCircuit.write` cancelling `X^{V b}` -/

def linearMat (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    LinearExitCircuit.Incidence (bellWidth D n) → Bool :=
  fun idx =>
    let pair := (finProdFinEquiv : Fin (bellWidth D n) × Fin (bellWidth D n) ≃
      LinearExitCircuit.Incidence (bellWidth D n)).symm idx
    if hj : pair.2.val < n then frameV D p pair.1 ⟨pair.2.val, hj⟩ else false

def stageCProgram (D : ℕ) {n : ℕ} (p : Program (Fin n)) : Program (Fin (writeWidth D n)) :=
  LinearExitCircuit.write (linearMat D p)

theorem stageCProgram_depth (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    depth (stageCProgram D p) = 5 := by
  have h : (ShorParityEmit.nativeProgram (bellWidth D n) (bellWidth D n) (bellWidth D n)).length = 3 :=
    ShorParityEmit.nativeProgram_depth _ _ _
  simp [stageCProgram, LinearExitCircuit.write, LinearExitCircuit.load, LinearExitCircuit.gather,
    depth, h]

/-- XOR `totalFrameV D p (bellBits y)` into the output block `M..M+n-1` of `y`. -/
def xorOutFrame (D : ℕ) {n : ℕ} (p : Program (Fin n)) (y : Fin (baseWidth D n) → Bool) :
    Fin (baseWidth D n) → Bool :=
  fun w =>
    if h : bellWidth D n ≤ w.val then
      xor (y w) (totalFrameV D p (bellBits D n y)
        ⟨w.val - bellWidth D n, by have hw := w.isLt; have heq := base_eq_bell_add D n; omega⟩)
    else y w

theorem stageCProgram_action (D : ℕ) (hD : 0 < D) {n : ℕ} (p : Program (Fin n))
    (Φ : Ket (Fin (baseWidth D n))) :
    run (stageCProgram D p) (cleanPrefix (base_le_write D n hD) Φ) =
      cleanPrefix (base_le_write D n hD) (fun y => Φ (xorOutFrame D p y)) := by
  let M := bellWidth D n
  have hW_le_2M : baseWidth D n ≤ M + M := by
    rw [base_eq_bell_add]
    have : n ≤ M := by
      unfold M bellWidth
      have : 1 ≤ 2 * D := by omega
      simpa using Nat.mul_le_mul_right n this
    omega
  let Φ_data : Ket (LinearExitCircuit.Data M) :=
    relabel finSumFinEquiv.symm (cleanPrefix hW_le_2M Φ)
  have hlift (χ : Ket (Fin (baseWidth D n))) :
      cleanPrefix (base_le_write D n hD) χ =
        relabel (LinearExitCircuit.frame M)
          (cleanInput (relabel finSumFinEquiv.symm (cleanPrefix hW_le_2M χ))) := by
    rw [← cleanPrefix_trans hW_le_2M (Nat.le_add_right (M + M) (M * M))]
    funext x
    change relabel (writePrefixLayout (M + M) (writeWidth D n) (Nat.le_add_right (M + M) (M * M)))
        (cleanInput (cleanPrefix hW_le_2M χ)) x =
      relabel (LinearExitCircuit.frame M)
        (cleanInput (relabel finSumFinEquiv.symm (cleanPrefix hW_le_2M χ))) x
    simp only [relabel, cleanInput, Function.comp_apply]
    have hclean_iff :
        (∀ q : Fin (writeWidth D n), M + M ≤ q.val → x q = false) ↔
        (∀ i : LinearExitCircuit.Incidence M, x (LinearExitCircuit.frame M (.inr i)) = false) := by
      constructor
      · intro h i
        exact h (LinearExitCircuit.frame M (.inr i)) (Nat.le_add_right (M + M) i.val)
      · intro h q hq
        have hlt : q.val - (M + M) < M * M := by
          have hqlt : q.val < M + M + M * M := q.isLt
          omega
        have heq : LinearExitCircuit.frame M (.inr ⟨q.val - (M + M), hlt⟩) = q := by
          apply Fin.ext; change M + M + (q.val - (M + M)) = q.val; omega
        exact heq ▸ h ⟨q.val - (M + M), hlt⟩
    by_cases hc : ∀ q : Fin (writeWidth D n), M + M ≤ q.val → x q = false
    · rw [ite_eq_left ((writePrefixClean_iff (Nat.le_add_right (M + M) (M * M)) x).mpr hc),
        ite_eq_left (hclean_iff.mp hc)]
      have hpt (j : Fin (M + M)) :
          writePrefixLayout (M + M) (writeWidth D n) (Nat.le_add_right (M + M) (M * M)) (.inl j) =
          LinearExitCircuit.frame M (.inl (finSumFinEquiv.symm j)) := by
        apply Fin.ext
        obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective j
        rw [Equiv.symm_apply_apply]
        cases u <;> rfl
      have hfun : ((x ∘ writePrefixLayout (M + M) (writeWidth D n) (Nat.le_add_right (M + M) (M * M))) ∘ Sum.inl) =
          (((x ∘ LinearExitCircuit.frame M) ∘ Sum.inl) ∘ finSumFinEquiv.symm) :=
        funext fun j => congrArg x (hpt j)
      simp only [hpt, hfun]
      split_ifs <;> rfl
    · rw [ite_eq_right (mt (writePrefixClean_iff (Nat.le_add_right (M + M) (M * M)) x).mp hc),
        ite_eq_right (fun h => hc (hclean_iff.mpr h))]
  rw [hlift Φ, hlift (fun y => Φ (xorOutFrame D p y)), stageCProgram, LinearExitCircuit.write_clean]
  congr 1; congr 1
  funext z
  change cleanPrefix hW_le_2M Φ (LinearExitCircuit.writeMove (linearMat D p) z ∘ finSumFinEquiv.symm) =
    cleanPrefix hW_le_2M (fun y => Φ (xorOutFrame D p y)) (z ∘ finSumFinEquiv.symm)
  simp only [cleanPrefix, relabel, cleanInput]
  have hval (j : Fin M) :
      LinearExitCircuit.value (linearMat D p) (z ∘ Sum.inl) j =
        if hj : j.val < n then totalFrameV D p (z ∘ Sum.inl) ⟨j.val, hj⟩ else false := by
    unfold LinearExitCircuit.value linearMat
    by_cases hj : j.val < n
    · simp only [hj, dite_true, Equiv.symm_apply_apply]
      unfold totalFrameV boolDot
      congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Bool.and_comm]
    · simp [hj, Equiv.symm_apply_apply]
  have hclean_eq :
      (∀ q : Fin (M + M), baseWidth D n ≤ q.val →
        (LinearExitCircuit.writeMove (linearMat D p) z ∘ finSumFinEquiv.symm) q = false) ↔
      (∀ q : Fin (M + M), baseWidth D n ≤ q.val → (z ∘ finSumFinEquiv.symm) q = false) := by
    refine forall₂_congr fun q hq => ?_
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective q
    rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
    cases u with
    | inl i =>
      exfalso
      have hi := i.isLt
      have : M ≤ baseWidth D n := bell_le_base D n
      change baseWidth D n ≤ i.val at hq
      omega
    | inr j =>
      have hj : ¬ j.val < n := by
        change baseWidth D n ≤ M + j.val at hq
        rw [base_eq_bell_add] at hq; omega
      simp [LinearExitCircuit.writeMove, hval j, hj]
  by_cases hc : ∀ q : Fin (M + M), baseWidth D n ≤ q.val → (z ∘ finSumFinEquiv.symm) q = false
  · have hL : ∀ a : Fin (M + M - baseWidth D n),
        ((LinearExitCircuit.writeMove (linearMat D p) z ∘ finSumFinEquiv.symm) ∘
          writePrefixLayout (baseWidth D n) (M + M) hW_le_2M) (.inr a) = false :=
      (writePrefixClean_iff hW_le_2M (LinearExitCircuit.writeMove (linearMat D p) z ∘ finSumFinEquiv.symm)).mpr
        (hclean_eq.mpr hc)
    have hR : ∀ a : Fin (M + M - baseWidth D n),
        ((z ∘ finSumFinEquiv.symm) ∘
          writePrefixLayout (baseWidth D n) (M + M) hW_le_2M) (.inr a) = false :=
      (writePrefixClean_iff hW_le_2M (z ∘ finSumFinEquiv.symm)).mpr hc
    rw [ite_eq_left hL, ite_eq_left hR]
    congr 1; funext w
    change (LinearExitCircuit.writeMove (linearMat D p) z)
      (finSumFinEquiv.symm ⟨w.val, lt_of_lt_of_le w.isLt hW_le_2M⟩) = _
    by_cases hw : bellWidth D n ≤ w.val
    · have hjlt : w.val - M < n := by
        have := w.isLt; have heq := base_eq_bell_add D n; unfold M; omega
      have hjm : w.val - M < M := by
        have : n ≤ M := by
          unfold M bellWidth; have : 1 ≤ 2 * D := by omega
          simpa using Nat.mul_le_mul_right n this
        omega
      have hsymm : finSumFinEquiv.symm (⟨w.val, lt_of_lt_of_le w.isLt hW_le_2M⟩ : Fin (M + M)) =
          .inr ⟨w.val - M, hjm⟩ := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext; change w.val = M + (w.val - M); unfold M at *; omega
      rw [hsymm]
      simp only [LinearExitCircuit.writeMove, Sum.elim_inr, hval, hjlt, dite_true, xorOutFrame, hw]
      congr 1
      · change z (.inr ⟨w.val - M, hjm⟩) = z (finSumFinEquiv.symm ⟨w.val, _⟩)
        rw [hsymm]
      · congr 1; funext k
        change z (.inl k) = z (finSumFinEquiv.symm ⟨k.val, _⟩)
        have hks : finSumFinEquiv.symm (⟨k.val, lt_of_lt_of_le (lt_of_lt_of_le k.isLt (bell_le_base D n)) hW_le_2M⟩ : Fin (M + M)) =
            .inl k := by
          apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [hks]
    · have hkm : w.val < M := by unfold M; omega
      have hsymm : finSumFinEquiv.symm (⟨w.val, lt_of_lt_of_le w.isLt hW_le_2M⟩ : Fin (M + M)) =
          .inl ⟨w.val, hkm⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
      rw [hsymm]
      simp only [LinearExitCircuit.writeMove, Sum.elim_inl, xorOutFrame, hw, dite_false,
        Function.comp_apply]
      change z (.inl ⟨w.val, hkm⟩) = z (finSumFinEquiv.symm ⟨w.val, _⟩)
      rw [hsymm]
  · have hL : ¬ ∀ a : Fin (M + M - baseWidth D n),
        ((LinearExitCircuit.writeMove (linearMat D p) z ∘ finSumFinEquiv.symm) ∘
          writePrefixLayout (baseWidth D n) (M + M) hW_le_2M) (.inr a) = false :=
      mt (writePrefixClean_iff hW_le_2M (LinearExitCircuit.writeMove (linearMat D p) z ∘ finSumFinEquiv.symm)).mp
        (fun h => hc (hclean_eq.mp h))
    have hR : ¬ ∀ a : Fin (M + M - baseWidth D n),
        ((z ∘ finSumFinEquiv.symm) ∘
          writePrefixLayout (baseWidth D n) (M + M) hW_le_2M) (.inr a) = false :=
      mt (writePrefixClean_iff hW_le_2M (z ∘ finSumFinEquiv.symm)).mp hc
    rw [ite_eq_right hL, ite_eq_right hR]

/-! ## Stage D: 1-clock `S` layer on `{k < M | framePhase k % 2 = 1}` -/

def stageDLayer (D : ℕ) {n : ℕ} (p : Program (Fin n)) : Layer (Fin (baseWidth D n)) :=
  ⟨((List.finRange (bellWidth D n)).filter fun k => decide (framePhase D p k % 2 = 1)).map
      (fun k => Gate.S (bellWire D n k)), by
    rw [List.pairwise_map]
    refine ((List.nodup_finRange (bellWidth D n)).filter _).imp_of_mem fun {a b} _ _ hab => ?_
    simp only [Gate.support, Finset.disjoint_singleton]
    intro h
    have hv : (bellWire D n a).val = (bellWire D n b).val := congrArg Fin.val h
    exact hab (Fin.ext hv)⟩

def stageDProgram (D : ℕ) {n : ℕ} (p : Program (Fin n)) : Program (Fin (baseWidth D n)) :=
  [stageDLayer D p]

theorem stageDProgram_depth (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    depth (stageDProgram D p) = 1 := rfl

theorem stageDProgram_action (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (Φ : Ket (Fin (baseWidth D n))) (y : Fin (baseWidth D n) → Bool) :
    run (stageDProgram D p) Φ y =
      (∏ k : Fin (bellWidth D n),
        if bellBits D n y k && decide (framePhase D p k % 2 = 1) then Complex.I else 1) * Φ y := by
  have hsweep : ∀ (ks : List (Fin (bellWidth D n))) (φ : Ket (Fin (baseWidth D n))),
      sweep (ks.map fun k => Gate.S (bellWire D n k)) φ y =
        (ks.map fun k => if bellBits D n y k then Complex.I else 1).prod * φ y := by
    intro ks
    induction ks with
    | nil => intro φ; simp
    | cons k ks ih =>
      intro φ
      simp only [List.map_cons, sweep_cons, ih, Gate.act, List.prod_cons, bellBits]
      ring
  change sweep (((List.finRange (bellWidth D n)).filter fun k => decide (framePhase D p k % 2 = 1)).map
    fun k => Gate.S (bellWire D n k)) Φ y = _
  rw [hsweep]
  congr 1
  have hprod : (((List.finRange (bellWidth D n)).filter fun k => decide (framePhase D p k % 2 = 1)).map
      fun k => if bellBits D n y k then Complex.I else 1).prod =
      ((List.finRange (bellWidth D n)).map fun k =>
        if bellBits D n y k && decide (framePhase D p k % 2 = 1) then Complex.I else 1).prod := by
    generalize List.finRange (bellWidth D n) = ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      by_cases hp : framePhase D p k % 2 = 1
      · simp [hp, ih]
      · simp [hp, ih]
  rw [hprod, ← List.prod_toFinset _ (List.nodup_finRange _)]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext k; simp

/-! ## Stage E: 1-clock Hadamard erasure on `0 .. M - 1` -/

def stageELayer (D n : ℕ) : Layer (Fin (baseWidth D n)) :=
  ⟨(List.finRange (bellWidth D n)).map (fun k => Gate.H (bellWire D n k)), by
    rw [List.pairwise_map]
    refine (List.nodup_finRange (bellWidth D n)).imp_of_mem fun {a b} _ _ hab => ?_
    simp only [Gate.support, Finset.disjoint_singleton]
    intro h
    have hv : (bellWire D n a).val = (bellWire D n b).val := congrArg Fin.val h
    exact hab (Fin.ext hv)⟩

def stageEProgram (D n : ℕ) : Program (Fin (baseWidth D n)) :=
  [stageELayer D n]

theorem stageEProgram_depth (D n : ℕ) : depth (stageEProgram D n) = 1 := rfl

theorem stageEProgram_action (D n : ℕ) (φ : Ket (Fin n)) (y : Fin (baseWidth D n) → Bool) :
    run (stageEProgram D n) (fun x => ((1 / 2 : ℂ) ^ (D * n)) * φ (outBits D n x)) y =
      if ∀ k : Fin (bellWidth D n), bellBits D n y k = false then φ (outBits D n y) else 0 := by
  have hsweep : ∀ (ks : List (Fin (bellWidth D n))), ks.Nodup →
      ∀ (χ : Ket (Fin (baseWidth D n))),
      (∀ k ∈ ks, ∀ x b, χ (Function.update x (bellWire D n k) b) = χ x) →
      ∀ z, sweep (ks.map fun k => Gate.H (bellWire D n k)) χ z =
        if ∀ k ∈ ks, z (bellWire D n k) = false then (2 * Slots.scale) ^ ks.length * χ z else 0 := by
    intro ks hnd
    induction ks with
    | nil => intro χ _ z; simp
    | cons k ks ih =>
      rw [List.nodup_cons] at hnd
      intro χ hind z
      simp only [List.map_cons, sweep_cons, List.length_cons]
      have hfirst : (Gate.H (bellWire D n k)).act χ =
          fun x => if x (bellWire D n k) = false then (2 * Slots.scale) * χ x else 0 := by
        funext x
        simp only [Gate.act, Slots.H]
        rw [hind k List.mem_cons_self x false, hind k List.mem_cons_self x true]
        cases hxk : x (bellWire D n k)
        · simp [Slots.phase]; ring
        · simp [Slots.phase]
      rw [hfirst]
      have hind_tail : ∀ k' ∈ ks, ∀ x b,
          (if (Function.update x (bellWire D n k') b) (bellWire D n k) = false then
            (2 * Slots.scale) * χ (Function.update x (bellWire D n k') b) else 0) =
          (if x (bellWire D n k) = false then (2 * Slots.scale) * χ x else 0) := by
        intro k' hk' x b
        have hne : bellWire D n k ≠ bellWire D n k' := fun e => by
          have hv : (bellWire D n k).val = (bellWire D n k').val := congrArg Fin.val e
          have heq : k = k' := Fin.ext hv
          exact hnd.1 (heq ▸ hk')
        rw [Function.update_of_ne hne, hind k' (List.mem_cons_of_mem _ hk') x b]
      rw [ih hnd.2 _ hind_tail z]
      by_cases hks : ∀ k' ∈ ks, z (bellWire D n k') = false
      · by_cases hk : z (bellWire D n k) = false
        · have hall : ∀ k' ∈ k :: ks, z (bellWire D n k') = false := fun k' hk' =>
            (List.mem_cons.mp hk').elim (fun e => e ▸ hk) (hks k')
          rw [ite_eq_left hks, ite_eq_left hk, ite_eq_left hall, pow_succ]
          ring
        · have hnot : ¬ ∀ k' ∈ k :: ks, z (bellWire D n k') = false := fun hall =>
            hk (hall k List.mem_cons_self)
          rw [ite_eq_left hks, ite_eq_right hk, ite_eq_right hnot, mul_zero]
      · have hnot : ¬ ∀ k' ∈ k :: ks, z (bellWire D n k') = false := fun hall =>
          hks (fun k' hk' => hall k' (List.mem_cons_of_mem _ hk'))
        rw [ite_eq_right hks, ite_eq_right hnot]
  change sweep ((List.finRange (bellWidth D n)).map fun k => Gate.H (bellWire D n k)) _ y = _
  rw [hsweep _ (List.nodup_finRange _) _ (fun k _ x b => by
    congr 1; congr 1; funext q
    have hne : blockWire D n (2 * D) (by omega) q ≠ bellWire D n k := by
      intro e; have hv := congrArg Fin.val e
      change 2 * D * n + q.val = k.val at hv
      have hk := k.isLt; unfold bellWidth at hk; omega
    simp [outBits, blockBits, Function.update_of_ne hne]) y]
  have hall_iff : (∀ k ∈ List.finRange (bellWidth D n), y (bellWire D n k) = false) ↔
      ∀ k : Fin (bellWidth D n), bellBits D n y k = false := by
    simp [bellBits]
  simp only [hall_iff, List.length_finRange]
  have hscalar : (2 * Slots.scale) ^ bellWidth D n * (1 / 2 : ℂ) ^ (D * n) = 1 := by
    unfold bellWidth
    rw [show 2 * D * n = 2 * (D * n) by ring, pow_mul, ← mul_pow]
    have hsq : (2 * Slots.scale) ^ 2 * (1 / 2 : ℂ) = 1 := by
      have h := Slots.scale_sq
      linear_combination 2 * h
    rw [hsq, one_pow]
  by_cases h : ∀ k : Fin (bellWidth D n), bellBits D n y k = false
  · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, hscalar, one_mul]
  · rw [ite_eq_right h, ite_eq_right h]

/-! ## Stage F: 3-clock swap between `data` (`0..n-1`) and `out_{D-1}` (`M..M+n-1`) -/

theorem data_ne_out (D n : ℕ) (hD : 0 < D) (q : Fin n) :
    blockWire D n 0 (by omega) q ≠ blockWire D n (2 * D) (by omega) q := by
  intro h; have := (blockWire_eq_iff.mp h).1; omega

def swapFwdLayer (D n : ℕ) (hD : 0 < D) : Layer (Fin (baseWidth D n)) :=
  ⟨(List.finRange n).map fun q =>
      Gate.cnot (blockWire D n 0 (by omega) q) (blockWire D n (2 * D) (by omega) q) (data_ne_out D n hD q), by
    rw [List.pairwise_map]
    refine (List.nodup_finRange n).imp_of_mem fun {a b} _ _ hab => ?_
    simp only [Gate.support, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) (h | h)
    · exact hab (blockWire_eq_iff.mp h).2
    · have := (blockWire_eq_iff.mp h).1; omega
    · have := (blockWire_eq_iff.mp h).1; omega
    · exact hab (blockWire_eq_iff.mp h).2⟩

def swapRevLayer (D n : ℕ) (hD : 0 < D) : Layer (Fin (baseWidth D n)) :=
  ⟨(List.finRange n).map fun q =>
      Gate.cnot (blockWire D n (2 * D) (by omega) q) (blockWire D n 0 (by omega) q) (data_ne_out D n hD q).symm, by
    rw [List.pairwise_map]
    refine (List.nodup_finRange n).imp_of_mem fun {a b} _ _ hab => ?_
    simp only [Gate.support, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) (h | h)
    · exact hab (blockWire_eq_iff.mp h).2
    · have := (blockWire_eq_iff.mp h).1; omega
    · have := (blockWire_eq_iff.mp h).1; omega
    · exact hab (blockWire_eq_iff.mp h).2⟩

def stageFProgram (D n : ℕ) (hD : 0 < D) : Program (Fin (baseWidth D n)) :=
  [swapFwdLayer D n hD, swapRevLayer D n hD, swapFwdLayer D n hD]

theorem stageFProgram_depth (D n : ℕ) (hD : 0 < D) : depth (stageFProgram D n hD) = 3 := rfl

private theorem cnot_list_action {W : Type*} [DecidableEq W] {n : ℕ}
    (src dst : Fin n → W) (hne : ∀ q, src q ≠ dst q)
    (hdisj_dst : Function.Injective dst)
    (hdisj_sd : ∀ a b, src a ≠ dst b)
    (Φ : Ket W) (y : W → Bool) :
    sweep ((List.finRange n).map fun q => Gate.cnot (src q) (dst q) (hne q)) Φ y =
      Φ (fun w => if h : ∃ q, dst q = w then xor (y w) (y (src (Classical.choose h))) else y w) := by
  have hgen : ∀ (qs : List (Fin n)), qs.Nodup → ∀ (φ : Ket W) (z : W → Bool),
      sweep (qs.map fun q => Gate.cnot (src q) (dst q) (hne q)) φ z =
        φ (fun w => if h : ∃ q ∈ qs, dst q = w then xor (z w) (z (src (Classical.choose h))) else z w) := by
    intro qs hnd
    induction qs with
    | nil => intro φ z; simp
    | cons q qs ih =>
      rw [List.nodup_cons] at hnd
      intro φ z
      simp only [List.map_cons, sweep_cons, ih hnd.2, Gate.act]
      congr 1; funext w
      by_cases hq : dst q = w
      · subst hq
        have hnot : ¬ ∃ q' ∈ qs, dst q' = dst q := by
          rintro ⟨q', hq', he⟩; exact hnd.1 (hdisj_dst he ▸ hq')
        have hnot_src : ¬ ∃ q' ∈ qs, dst q' = src q := by
          rintro ⟨q', _, he⟩; exact hdisj_sd q q' he.symm
        have hex : ∃ q' ∈ q :: qs, dst q' = dst q := ⟨q, List.mem_cons_self, rfl⟩
        have hch : Classical.choose hex = q := hdisj_dst (Classical.choose_spec hex).2
        simp only [flipTargets, Finset.mem_singleton, ite_true]
        rw [dite_eq_right hnot, dite_eq_right hnot_src, dite_eq_left hex, hch]
      · simp only [flipTargets, Finset.mem_singleton, show w ≠ dst q from Ne.symm hq, ite_false]
        by_cases hqs : ∃ q' ∈ qs, dst q' = w
        · have hex : ∃ q' ∈ q :: qs, dst q' = w := by
            obtain ⟨q', hq', he⟩ := hqs; exact ⟨q', List.mem_cons_of_mem _ hq', he⟩
          have hch : Classical.choose hex = Classical.choose hqs :=
            hdisj_dst ((Classical.choose_spec hex).2.trans (Classical.choose_spec hqs).2.symm)
          rw [dite_eq_left hqs, dite_eq_left hex, hch]
        · have hnot : ¬ ∃ q' ∈ q :: qs, dst q' = w := by
            rintro ⟨q', hq', he⟩
            rcases List.mem_cons.mp hq' with rfl | hq'
            · exact hq he
            · exact hqs ⟨q', hq', he⟩
          rw [dite_eq_right hqs, dite_eq_right hnot]
  rw [hgen _ (List.nodup_finRange n) Φ y]
  congr 1; funext w
  by_cases h : ∃ q : Fin n, dst q = w
  · have h' : ∃ q ∈ List.finRange n, dst q = w := by
      obtain ⟨q, hq⟩ := h; exact ⟨q, List.mem_finRange q, hq⟩
    have hch : Classical.choose h' = Classical.choose h :=
      hdisj_dst ((Classical.choose_spec h').2.trans (Classical.choose_spec h).symm)
    rw [dite_eq_left h', dite_eq_left h, hch]
  · have h' : ¬ ∃ q ∈ List.finRange n, dst q = w := fun ⟨q, _, hq⟩ => h ⟨q, hq⟩
    rw [dite_eq_right h', dite_eq_right h]

theorem stageFProgram_action (D n : ℕ) (hD : 0 < D) (φ : Ket (Fin n)) :
    run (stageFProgram D n hD)
      (fun y => if ∀ k : Fin (bellWidth D n), bellBits D n y k = false then φ (outBits D n y) else 0) =
    cleanPrefix (data_le_base D n) φ := by
  funext y
  simp only [stageFProgram, run_cons, run_nil, swapFwdLayer, swapRevLayer]
  have h1 := cnot_list_action
    (blockWire D n 0 (by omega)) (blockWire D n (2 * D) (by omega)) (data_ne_out D n hD)
    (fun a b h => (blockWire_eq_iff.mp h).2) (fun a b h => by have := (blockWire_eq_iff.mp h).1; omega)
  have h2 := cnot_list_action
    (blockWire D n (2 * D) (by omega)) (blockWire D n 0 (by omega)) (fun q => (data_ne_out D n hD q).symm)
    (fun a b h => (blockWire_eq_iff.mp h).2) (fun a b h => by have := (blockWire_eq_iff.mp h).1; omega)
  rw [h1, h2, h1]
  -- Evaluate the 3-step swapped word `z`
  set f1 : (Fin (baseWidth D n) → Bool) → (Fin (baseWidth D n) → Bool) := fun z w =>
    if h : ∃ q, blockWire D n (2 * D) (by omega) q = w then
      xor (z w) (z (blockWire D n 0 (by omega) (Classical.choose h))) else z w
  set f2 : (Fin (baseWidth D n) → Bool) → (Fin (baseWidth D n) → Bool) := fun z w =>
    if h : ∃ q, blockWire D n 0 (by omega) q = w then
      xor (z w) (z (blockWire D n (2 * D) (by omega) (Classical.choose h))) else z w
  have hf1_0 (z : Fin (baseWidth D n) → Bool) (q : Fin n) :
      f1 z (blockWire D n 0 (by omega) q) = z (blockWire D n 0 (by omega) q) := by
    simp only [f1]
    have hnot : ¬ ∃ q', blockWire D n (2 * D) (by omega) q' = blockWire D n 0 (by omega) q := by
      rintro ⟨q', hq'⟩; have := (blockWire_eq_iff.mp hq').1; omega
    rw [dite_eq_right hnot]
  have hf1_out (z : Fin (baseWidth D n) → Bool) (q : Fin n) :
      f1 z (blockWire D n (2 * D) (by omega) q) =
        xor (z (blockWire D n (2 * D) (by omega) q)) (z (blockWire D n 0 (by omega) q)) := by
    simp only [f1]
    have hex : ∃ q', blockWire D n (2 * D) (by omega) q' = blockWire D n (2 * D) (by omega) q := ⟨q, rfl⟩
    have hch : Classical.choose hex = q := (blockWire_eq_iff.mp (Classical.choose_spec hex)).2
    rw [dite_eq_left hex, hch]
  have hf2_out (z : Fin (baseWidth D n) → Bool) (q : Fin n) :
      f2 z (blockWire D n (2 * D) (by omega) q) = z (blockWire D n (2 * D) (by omega) q) := by
    simp only [f2]
    have hnot : ¬ ∃ q', blockWire D n 0 (by omega) q' = blockWire D n (2 * D) (by omega) q := by
      rintro ⟨q', hq'⟩; have := (blockWire_eq_iff.mp hq').1; omega
    rw [dite_eq_right hnot]
  have hf2_0 (z : Fin (baseWidth D n) → Bool) (q : Fin n) :
      f2 z (blockWire D n 0 (by omega) q) =
        xor (z (blockWire D n 0 (by omega) q)) (z (blockWire D n (2 * D) (by omega) q)) := by
    simp only [f2]
    have hex : ∃ q', blockWire D n 0 (by omega) q' = blockWire D n 0 (by omega) q := ⟨q, rfl⟩
    have hch : Classical.choose hex = q := (blockWire_eq_iff.mp (Classical.choose_spec hex)).2
    rw [dite_eq_left hex, hch]
  have hmid (w : Fin (baseWidth D n)) (hlo : n ≤ w.val) (hhi : w.val < bellWidth D n) :
      f1 (f2 (f1 y)) w = y w := by
    have hnot0 : ¬ ∃ q, blockWire D n 0 (by omega) q = w := by
      rintro ⟨q, heq⟩; have hv := congrArg Fin.val heq; have hq := q.isLt; dsimp [blockWire] at hv; omega
    have hnotO : ¬ ∃ q, blockWire D n (2 * D) (by omega) q = w := by
      rintro ⟨q, heq⟩; have hv := congrArg Fin.val heq; dsimp [blockWire, bellWidth] at hv hhi; omega
    simp only [f1, f2]
    rw [dite_eq_right hnotO, dite_eq_right hnot0, dite_eq_right hnotO]
  have hswap_0 (q : Fin n) :
      f1 (f2 (f1 y)) (blockWire D n 0 (by omega) q) = y (blockWire D n (2 * D) (by omega) q) := by
    rw [hf1_0, hf2_0, hf1_0, hf1_out]
    cases y (blockWire D n 0 (by omega) q) <;> cases y (blockWire D n (2 * D) (by omega) q) <;> rfl
  have hswap_out (q : Fin n) :
      f1 (f2 (f1 y)) (blockWire D n (2 * D) (by omega) q) = y (blockWire D n 0 (by omega) q) := by
    rw [hf1_out, hf2_out, hf2_0, hf1_out, hf1_0]
    cases y (blockWire D n 0 (by omega) q) <;> cases y (blockWire D n (2 * D) (by omega) q) <;> rfl
  change (if ∀ k : Fin (bellWidth D n), bellBits D n (f1 (f2 (f1 y))) k = false then
      φ (outBits D n (f1 (f2 (f1 y)))) else 0) = cleanPrefix (data_le_base D n) φ y
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
  have hcond :
      (∀ k : Fin (bellWidth D n), bellBits D n (f1 (f2 (f1 y))) k = false) ↔
      (∀ w : Fin (baseWidth D n), n ≤ w.val → y w = false) := by
    constructor
    · intro hall w hw
      by_cases hM : w.val < bellWidth D n
      · have hkw := hall ⟨w.val, hM⟩
        have hw_eq : bellWire D n ⟨w.val, hM⟩ = w := Fin.ext rfl
        rw [bellBits, hw_eq, hmid w hw hM] at hkw
        exact hkw
      · let q : Fin n := ⟨w.val - bellWidth D n, by
          have := w.isLt; have heq := base_eq_bell_add D n; omega⟩
        have hqM : q.val < bellWidth D n := by
          have hq := q.isLt
          have hle : n ≤ bellWidth D n := by
            unfold bellWidth
            simpa using Nat.mul_le_mul_right n (show 1 ≤ 2 * D by omega)
          omega
        have hk0 := hall ⟨q.val, hqM⟩
        have hb0 : bellWire D n ⟨q.val, hqM⟩ = blockWire D n 0 (by omega) q := by
          apply Fin.ext; simp [bellWire, blockWire]
        rw [bellBits, hb0, hswap_0] at hk0
        have hw_eq : blockWire D n (2 * D) (by omega) q = w := by
          apply Fin.ext
          change (2 * D) * n + (w.val - bellWidth D n) = w.val
          unfold bellWidth at hM ⊢; omega
        rwa [hw_eq] at hk0
    · intro hall k
      by_cases hkn : k.val < n
      · let q : Fin n := ⟨k.val, hkn⟩
        have hb0 : bellWire D n k = blockWire D n 0 (by omega) q := by
          apply Fin.ext; simp [bellWire, blockWire, q]
        rw [bellBits, hb0, hswap_0]
        apply hall
        dsimp [blockWire]
        have : 1 ≤ 2 * D := by omega
        nlinarith
      · have hlo : n ≤ (bellWire D n k).val := by dsimp [bellWire]; omega
        rw [bellBits, hmid (bellWire D n k) hlo k.isLt]
        exact hall _ hlo
  by_cases hc : ∀ w : Fin (baseWidth D n), n ≤ w.val → y w = false
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left ((writePrefixClean_iff (data_le_base D n) y).mpr hc)]
    congr 1; funext q
    refine (hswap_out q).trans (congrArg y (Fin.ext ?_))
    simp [blockWire, writePrefixLayout]
  · rw [ite_eq_right (fun h => hc (hcond.mp h)),
      ite_eq_right (mt (writePrefixClean_iff (data_le_base D n) y).mp hc)]

/-! ## End-to-end 20-clock combined native program -/

def combinedProgram (D : ℕ) (hD : 0 < D) {n : ℕ} (p : Program (Fin n)) :
    Program (Fin (finalWidth D n)) :=
  (stageAProgram D p).map (Layer.rename (Fin.castLEEmb (base_le_final D n))) ++
  (stageBProgram D p).map (Layer.rename (Fin.castLEEmb (le_max_left ..))) ++
  (stageCProgram D p).map (Layer.rename (Fin.castLEEmb (le_max_right ..))) ++
  (stageDProgram D p).map (Layer.rename (Fin.castLEEmb (base_le_final D n))) ++
  (stageEProgram D n).map (Layer.rename (Fin.castLEEmb (base_le_final D n))) ++
  (stageFProgram D n hD).map (Layer.rename (Fin.castLEEmb (base_le_final D n)))

theorem combinedProgram_depth (D : ℕ) (hD : 0 < D) {n : ℕ} (p : Program (Fin n)) :
    depth (combinedProgram D hD p) = 20 := by
  simp only [combinedProgram, depth, List.length_append, List.length_map]
  change depth (stageAProgram D p) + depth (stageBProgram D p) + depth (stageCProgram D p) +
    depth (stageDProgram D p) + depth (stageEProgram D n) + depth (stageFProgram D n hD) = 20
  rw [stageAProgram_depth, stageBProgram_depth, stageCProgram_depth,
    stageDProgram_depth, stageEProgram_depth, stageFProgram_depth]

theorem combinedProgram_exact (D : ℕ) (hD : 0 < D) {n : ℕ} (p : Program (Fin n))
    (hp : p.length ≤ D) (hcl : CliffordProgram p) (ψ : Ket (Fin n)) :
    run (combinedProgram D hD p) (cleanPrefix (data_le_final D n) ψ) =
      cleanPrefix (data_le_final D n) (run p ψ) := by
  let ΦA : Ket (Fin (baseWidth D n)) := fun y =>
    ((1 / 2 : ℂ) ^ (D * n)) * teleportedKet D p (bellBits D n y) ψ (outBits D n y)
  let ΦB : Ket (Fin (baseWidth D n)) := fun y => stageBPhase D p y * ΦA y
  let ΦC : Ket (Fin (baseWidth D n)) := fun y => ΦB (xorOutFrame D p y)
  let ΦD : Ket (Fin (baseWidth D n)) := fun y =>
    ((1 / 2 : ℂ) ^ (D * n)) * run p ψ (outBits D n y)
  let ΦE : Ket (Fin (baseWidth D n)) := fun y =>
    if ∀ k : Fin (bellWidth D n), bellBits D n y k = false then run p ψ (outBits D n y) else 0
  have hA : run (stageAProgram D p) (cleanPrefix (data_le_base D n) ψ) = ΦA := by
    funext y; exact stageAProgram_action D p ψ y
  have hD_act : run (stageDProgram D p) ΦC = ΦD := by
    funext y
    rw [stageDProgram_action]
    -- Show every phase and Pauli frame cancels completely!
    let b := bellBits D n y
    let z := outBits D n y
    have hbell_xor : bellBits D n (xorOutFrame D p y) = b := by
      funext k
      simp only [bellBits, xorOutFrame, bellWire, show ¬ bellWidth D n ≤ k.val by omega, dite_false]
      rfl
    have hout_xor : outBits D n (xorOutFrame D p y) = fun q => xor (z q) (totalFrameV D p b q) := by
      funext q
      simp only [outBits, blockBits, xorOutFrame, blockWire]
      have hge : bellWidth D n ≤ 2 * D * n + q.val := Nat.le_add_right ..
      simp only [hge, dite_true]
      have hsub : (⟨2 * D * n + q.val - bellWidth D n, by
        have := q.isLt; unfold bellWidth; omega⟩ : Fin n) = q := by
        apply Fin.ext; change 2 * D * n + q.val - 2 * D * n = q.val; omega
      rw [hsub]; rfl
    change (∏ k : Fin (bellWidth D n),
      if b k && decide (framePhase D p k % 2 = 1) then Complex.I else 1) *
      (stageBPhase D p (xorOutFrame D p y) *
        (((1 / 2 : ℂ) ^ (D * n)) *
          teleportedKet D p (bellBits D n (xorOutFrame D p y)) ψ (outBits D n (xorOutFrame D p y)))) =
      ((1 / 2 : ℂ) ^ (D * n)) * run p ψ z
    rw [hbell_xor, hout_xor, teleportedKet_eq p hp hcl b ψ]
    simp only [stageBPhase, hbell_xor, hout_xor, Pi.smul_apply, smul_eq_mul, pauli,
      CliffordFixedPauli.pauliZ, CliffordFixedPauli.pauliX]
    have harg : (fun i => xor (xor (z i) (totalFrameV D p b i)) (totalFrameV D p b i)) = z := by
      funext i; cases z i <;> cases totalFrameV D p b i <;> rfl
    rw [harg]
    -- Cancel the three products:
    have hZ_cancel :
        (∏ q : Fin n, Slots.phase (totalFrameU D p b q && xor (z q) (totalFrameV D p b q))) *
        (∏ q : Fin n, Slots.phase (totalFrameU D p b q && xor (z q) (totalFrameV D p b q))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun q _ => phase_sq _
    have hComm_cancel :
        (∏ j : Fin (bellWidth D n), ∏ k : Fin (bellWidth D n),
          if j < k then Slots.phase (b j && b k && frameComm D p j k) else 1) *
        (∏ j : Fin (bellWidth D n), ∏ k : Fin (bellWidth D n),
          if j < k then Slots.phase (b j && b k && frameComm D p j k) else 1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ => ?_
      split_ifs
      · exact phase_sq _
      · simp
    have hPh_cancel :
        (∏ k : Fin (bellWidth D n),
          if b k then Slots.phase (decide (2 ≤ (4 - framePhase D p k) % 4)) else 1) *
        (∏ k : Fin (bellWidth D n),
          if b k && decide (framePhase D p k % 2 = 1) then Complex.I else 1) *
        (∏ k : Fin (bellWidth D n),
          if b k then Complex.I ^ framePhase D p k else 1) = 1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ => phase_inverse_cancel (framePhase D p k) (progPhase_lt_four ..) (b k)
    set pS := ∏ k : Fin (bellWidth D n),
      if b k && decide (framePhase D p k % 2 = 1) then Complex.I else 1
    set pE := ∏ k : Fin (bellWidth D n),
      if b k then Slots.phase (decide (2 ≤ (4 - framePhase D p k) % 4)) else 1
    set pI := ∏ k : Fin (bellWidth D n), if b k then Complex.I ^ framePhase D p k else 1
    set pC := ∏ j : Fin (bellWidth D n), ∏ k : Fin (bellWidth D n),
      if j < k then Slots.phase (b j && b k && frameComm D p j k) else 1
    set pZ := ∏ q : Fin n, Slots.phase (totalFrameU D p b q && xor (z q) (totalFrameV D p b q))
    calc
      pS * (pE * pC * pZ * ((1 / 2 : ℂ) ^ (D * n) * (pI * pC * (pZ * run p ψ z))))
        = (pE * pS * pI) * (pC * pC) * (pZ * pZ) * ((1 / 2 : ℂ) ^ (D * n) * run p ψ z) := by ring
      _ = 1 * 1 * 1 * ((1 / 2 : ℂ) ^ (D * n) * run p ψ z) := by
        rw [hPh_cancel, hComm_cancel, hZ_cancel]
      _ = (1 / 2 : ℂ) ^ (D * n) * run p ψ z := by ring
  have hE_act : run (stageEProgram D n) ΦD = ΦE := by
    funext y; exact stageEProgram_action D n (run p ψ) y
  have hF_act : run (stageFProgram D n hD) ΦE = cleanPrefix (data_le_base D n) (run p ψ) :=
    stageFProgram_action D n hD (run p ψ)
  -- Chain all 6 stages at `finalWidth D n` using `prefixCircuit_logical` and `cleanPrefix_lift`!
  unfold combinedProgram
  simp only [run_append]
  rw [← cleanPrefix_trans (data_le_base D n) (base_le_final D n) ψ]
  rw [prefixCircuit_logical (base_le_final D n), hA]
  rw [show base_le_final D n = (base_le_graph D n).trans (le_max_left ..) from rfl]
  rw [cleanPrefix_lift (base_le_graph D n) (le_max_left ..) (stageBProgram D p) ΦA ΦB (stageBProgram_action D p ΦA)]
  rw [show (base_le_graph D n).trans (le_max_left ..) =
    (base_le_write D n hD).trans (le_max_right ..) from rfl]
  rw [cleanPrefix_lift (base_le_write D n hD) (le_max_right ..) (stageCProgram D p) ΦB ΦC
    (stageCProgram_action D hD p ΦB)]
  rw [show (base_le_write D n hD).trans (le_max_right ..) = base_le_final D n from rfl]
  rw [prefixCircuit_logical (base_le_final D n), hD_act]
  rw [prefixCircuit_logical (base_le_final D n), hE_act]
  rw [prefixCircuit_logical (base_le_final D n), hF_act]
  exact cleanPrefix_trans (data_le_base D n) (base_le_final D n) (run p ψ)

end

end DepthReduction.Uniform.CliffordFixedCircuit
