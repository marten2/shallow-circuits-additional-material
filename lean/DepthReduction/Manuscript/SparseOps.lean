module

public import DepthReduction.SpreadTeleport
public import DepthReduction.Parallel

/-! # Operations on the spread of a Clifford program (`def:spread`)

The spread of a Clifford program `p` on `n` qubits is the largest Hamming
weight of a row or column of its binary symplectic matrix `M_p`
(`def:spread`). In Lean this is `Seed.Native.Spread.Sparse p ℓ` ("spread at
most `ℓ`"), stated on the tableau `Spread.tableau p` in the column-vector
convention `gateProduct (a ++ b) = gateProduct b * gateProduct a`.

This file provides the closure properties used by the source model and by the flagged source of `cor:main-from-hd`
("each Toffoli adds only constant-spread local Cliffords on disjoint blocks,
so `ℓ' = O(ℓ)`"):

* `Sparse.nil`, `Sparse.mono`;
* `Sparse.append`: spreads multiply under composition;
* `Sparse.block`: a program whose gates each stay inside one block of a
  partition into blocks of at most `k` qubits has spread at most `2k`;
* `Sparse.layer`: a single layer of gates of arity at most `k` has spread at
  most `2k` (so a layer of `{H,S,T,CNOT}` gates has spread at most `4`);
* `Sparse.embed`: renaming a program into a larger register does not
  increase its spread beyond `max ℓ 1`.
-/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit CliffordFactor Matrix
open Seed.Native.Spread (tableau support Sparse name)

namespace Sparse

variable {n : ℕ}

/-- The qubit of a tableau coordinate. -/
def qubit : Q n → Fin n := Sum.elim id id

theorem qubit_name (i : Seed.Coord n) : qubit (name.symm i) = i.1 := by
  rcases i with ⟨q, a⟩
  cases a <;> rfl

theorem tableau_append (p q : Program (Fin n)) :
    tableau (p ++ q) = tableau q * tableau p := by
  simp only [tableau, List.flatMap_append, product_append]

theorem tableau_nil : tableau ([] : Program (Fin n)) = 1 := rfl

/-- A nonzero entry of a product passes through a nonzero entry of each factor. -/
theorem mul_ne_zero_exists {ι : Type*} [Fintype ι] (A B : Matrix ι ι K) (i j : ι)
    (h : (A * B) i j ≠ 0) : ∃ k, A i k ≠ 0 ∧ B k j ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem mem_support {p : Program (Fin n)} {i j : Seed.Coord n} :
    j ∈ support p i ↔ tableau p (name.symm i) (name.symm j) ≠ 0 := by
  simp [support]

theorem mono {p : Program (Fin n)} {a b : ℕ} (hab : a ≤ b) (h : Sparse p a) : Sparse p b :=
  ⟨fun i => (h.1 i).trans hab, fun j => (h.2 j).trans hab⟩

theorem support_nil (i : Seed.Coord n) : support ([] : Program (Fin n)) i = {i} := by
  ext j
  rw [mem_support, tableau_nil, Matrix.one_apply, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hij
    have ne : name.symm i ≠ name.symm j := fun e => hij (name.symm.injective e).symm
    exact h (by simp [ne])
  · rintro rfl
    simp

/-- The empty program (identity Clifford) has spread `1`. -/
theorem nil : Sparse ([] : Program (Fin n)) 1 := by
  refine ⟨fun i => by simp [support_nil], fun j => ?_⟩
  have : (Finset.univ.filter fun i => j ∈ support ([] : Program (Fin n)) i) = {j} := by
    ext i; simp [support_nil, eq_comm]
  simp [this]

/-- Spreads multiply under composition (`p` first, then `q`). -/
theorem append {p q : Program (Fin n)} {a b : ℕ} (hp : Sparse p a) (hq : Sparse q b) :
    Sparse (p ++ q) (a * b) := by
  classical
  constructor
  · intro i
    have sub : support (p ++ q) i ⊆ (support q i).biUnion (support p) := by
      intro j hj
      rw [mem_support, tableau_append] at hj
      obtain ⟨k, hk1, hk2⟩ := mul_ne_zero_exists _ _ _ _ hj
      refine Finset.mem_biUnion.mpr ⟨name k, ?_, ?_⟩
      · rw [mem_support]; simpa using hk1
      · rw [mem_support]; simpa using hk2
    calc (support (p ++ q) i).card ≤ ((support q i).biUnion (support p)).card :=
          Finset.card_le_card sub
      _ ≤ ∑ k ∈ support q i, (support p k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ support q i, a := Finset.sum_le_sum fun k _ => hp.1 k
      _ = (support q i).card * a := by simp
      _ ≤ b * a := Nat.mul_le_mul_right _ (hq.1 i)
      _ = a * b := Nat.mul_comm _ _
  · intro j
    have sub : (Finset.univ.filter fun i => j ∈ support (p ++ q) i) ⊆
        (Finset.univ.filter fun k => j ∈ support p k).biUnion
          (fun k => Finset.univ.filter fun i => k ∈ support q i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [mem_support, tableau_append] at hi
      obtain ⟨k, hk1, hk2⟩ := mul_ne_zero_exists _ _ _ _ hi
      refine Finset.mem_biUnion.mpr ⟨name k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mem_support]; simpa using hk2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mem_support]; simpa using hk1
    calc _ ≤ _ := Finset.card_le_card sub
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ (Finset.univ.filter fun k => j ∈ support p k), b :=
          Finset.sum_le_sum fun k _ => hq.2 k
      _ = (Finset.univ.filter fun k => j ∈ support p k).card * b := by simp
      _ ≤ a * b := Nat.mul_le_mul_right _ (hp.2 j)

/-! ## Locality of gate tableaux -/

/-- A gate's tableau is the identity outside its support. -/
theorem gate_local (g : Gate (Fin n)) (i j : Q n) (h : gateTableau g i j ≠ 0) :
    i = j ∨ (qubit i ∈ g.support ∧ qubit j ∈ g.support) := by
  cases g with
  | H q =>
    rcases i with i | i <;> rcases j with j | j <;>
      simp [gateTableau, hadamard, selected, diagonal, qubit, Gate.support] at h ⊢ <;> grind
  | S q =>
    rcases i with i | i <;> rcases j with j | j <;>
      simp [gateTableau, lower, selected, diagonal, qubit, Gate.support, Matrix.one_apply] at h ⊢ <;>
      grind
  | T q => left; simpa [gateTableau, Matrix.one_apply] using h
  | cnot c t hc =>
    rcases i with i | i <;> rcases j with j | j <;>
      simp [gateTableau, fan, qubit, Gate.support, Matrix.one_apply] at h ⊢ <;> grind
  | fanout c qs hc =>
    rcases i with i | i <;> rcases j with j | j <;>
      simp [gateTableau, fan, qubit, Gate.support, Matrix.one_apply] at h ⊢ <;> grind

/-- If every gate stays inside one block of `blk`, the tableau of the gate
list is block diagonal. -/
theorem product_local {β : Type*} (blk : Fin n → β) (gs : List (Gate (Fin n)))
    (hgs : ∀ g ∈ gs, ∀ q ∈ g.support, ∀ q' ∈ g.support, blk q = blk q')
    (i j : Q n) (h : gateProduct gs i j ≠ 0) : blk (qubit i) = blk (qubit j) := by
  induction gs generalizing j with
  | nil =>
    simp only [gateProduct, Matrix.one_apply] at h
    split_ifs at h with e
    · rw [e]
    · exact absurd rfl h
  | cons g gs ih =>
    simp only [gateProduct] at h
    obtain ⟨k, hk1, hk2⟩ := mul_ne_zero_exists _ _ _ _ h
    have e1 := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) k hk1
    rcases gate_local g k j hk2 with rfl | ⟨hk, hj⟩
    · exact e1
    · exact e1.trans (hgs g List.mem_cons_self _ hk _ hj)

/-- Block-diagonal programs: if every gate of `p` stays inside one block of
`blk` and every block has at most `k` qubits, the spread of `p` is at most
`2k` (each qubit contributes its `X` and `Z` coordinates). -/
theorem block {β : Type*} [DecidableEq β] (blk : Fin n → β) (k : ℕ) (p : Program (Fin n))
    (hsize : ∀ q, (Finset.univ.filter fun q' => blk q' = blk q).card ≤ k)
    (hgates : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ q ∈ g.support, ∀ q' ∈ g.support, blk q = blk q') :
    Sparse p (2 * k) := by
  classical
  have loc : ∀ i j, j ∈ support p i → blk j.1 = blk i.1 := by
    intro i j hj
    rw [mem_support] at hj
    have := product_local blk (p.flatMap Circuit.Layer.gates) (by
      intro g hg
      obtain ⟨l, hl, hg⟩ := List.mem_flatMap.mp hg
      exact hgates l hl g hg) _ _ hj
    rw [qubit_name, qubit_name] at this
    exact this.symm
  have count : ∀ q : Fin n,
      (Finset.univ.filter fun j : Seed.Coord n => blk j.1 = blk q).card ≤ 2 * k := by
    intro q
    have e : (Finset.univ.filter fun j : Seed.Coord n => blk j.1 = blk q) =
        (Finset.univ.filter fun q' => blk q' = blk q) ×ˢ (Finset.univ : Finset Seed.Axis) := by
      ext j; simp
    rw [e, Finset.card_product]
    have : (Finset.univ : Finset Seed.Axis).card = 2 := rfl
    rw [this, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (hsize q)
  refine ⟨fun i => le_trans (Finset.card_le_card ?_) (count i.1),
    fun j => le_trans (Finset.card_le_card ?_) (count j.1)⟩
  · intro j hj
    simpa using loc i j hj
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (loc i j hi).symm

/-- The block of a qubit in a layer: the support of the gate acting on it,
or the singleton if no gate acts on it. -/
def layerBlock (l : Circuit.Layer (Fin n)) (q : Fin n) : Finset (Fin n) :=
  match l.gates.find? (fun g => decide (q ∈ g.support)) with
  | some g => g.support
  | none => {q}

theorem layerBlock_gate (l : Circuit.Layer (Fin n)) (g : Gate (Fin n)) (hg : g ∈ l.gates)
    (q : Fin n) (hq : q ∈ g.support) : layerBlock l q = g.support := by
  unfold layerBlock
  cases h : l.gates.find? (fun g => decide (q ∈ g.support)) with
  | none =>
    exact absurd (List.find?_eq_none.mp h g hg) (by simpa using hq)
  | some g' =>
    have hg' := List.mem_of_find?_eq_some h
    have hq' : q ∈ g'.support := by simpa using List.find?_some h
    by_cases e : g' = g
    · rw [e]
    · have : Std.Symm (fun g h : Gate (Fin n) => Disjoint g.support h.support) :=
        ⟨fun _ _ h => h.symm⟩
      have dis := l.disjoint.forall hg' hg e
      exact absurd (Finset.disjoint_left.mp dis hq') (by simpa using hq)

theorem mem_layerBlock (l : Circuit.Layer (Fin n)) (q : Fin n) : q ∈ layerBlock l q := by
  unfold layerBlock
  cases h : l.gates.find? (fun g => decide (q ∈ g.support)) with
  | none => simp
  | some g' => simpa using List.find?_some h

/-- A single layer of gates of arity at most `k` has spread at most `2k`. -/
theorem layer (l : Circuit.Layer (Fin n)) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ g ∈ l.gates, g.support.card ≤ k) : Sparse [l] (2 * k) := by
  classical
  apply block (layerBlock l) k [l]
  · intro q
    calc _ ≤ (layerBlock l q).card := by
          apply Finset.card_le_card
          intro q' hq'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
          rw [← hq']; exact mem_layerBlock l q'
      _ ≤ k := by
          unfold layerBlock
          cases e : l.gates.find? (fun g => decide (q ∈ g.support)) with
          | none => simpa using hk
          | some g => exact h g (List.mem_of_find?_eq_some e)
  · intro l' hl' g hg q hq q' hq'
    have hg' : g ∈ l.gates := by rw [List.mem_singleton.mp hl'] at hg; exact hg
    rw [layerBlock_gate l g hg' q hq, layerBlock_gate l g hg' q' hq']

/-! ## Renaming into a larger register -/

variable {N : ℕ}

theorem gate_diag (g : Gate (Fin n)) (a : Q n) (h : qubit a ∉ g.support) :
    gateTableau g a a = 1 := by
  cases g with
  | H q =>
    rcases a with a | a <;> simp_all [gateTableau, hadamard, selected, diagonal, qubit, Gate.support]
  | S q =>
    rcases a with a | a <;> simp_all [gateTableau, lower, selected, diagonal, qubit, Gate.support]
  | T q => simp [gateTableau]
  | cnot c t hc =>
    rcases a with a | a <;> simp_all [gateTableau, fan, qubit, Gate.support]
  | fanout c qs hc =>
    rcases a with a | a <;> simp_all [gateTableau, fan, qubit, Gate.support]

theorem gate_off (g : Gate (Fin n)) (a b : Q n) (h : qubit a ∉ g.support) :
    gateTableau g a b = (if a = b then 1 else 0) ∧ gateTableau g b a = (if b = a then 1 else 0) := by
  have z : ∀ x : K, x ≠ 0 → x = 1 := by decide
  constructor
  · split_ifs with e
    · subst e; exact gate_diag g a h
    · by_contra hne
      rcases gate_local g a b hne with e' | ⟨h1, -⟩
      · exact e e'
      · exact h h1
  · split_ifs with e
    · subst e; exact gate_diag g b h
    · by_contra hne
      rcases gate_local g b a hne with e' | ⟨-, h1⟩
      · exact e e'
      · exact h h1

/-- Tableau coordinates along an embedding of qubits. -/
def liftQ (e : Fin n ↪ Fin N) : Q n → Q N := Sum.map e e

theorem liftQ_injective (e : Fin n ↪ Fin N) : Function.Injective (liftQ e) :=
  Sum.map_injective.mpr ⟨e.injective, e.injective⟩

theorem qubit_liftQ (e : Fin n ↪ Fin N) (i : Q n) : qubit (liftQ e i) = e (qubit i) := by
  rcases i with i | i <;> rfl

theorem not_range_liftQ (e : Fin n ↪ Fin N) (a : Q N) (h : a ∉ Set.range (liftQ e)) :
    qubit a ∉ Set.range e := by
  rintro ⟨q, hq⟩
  apply h
  rcases a with a | a
  · change e q = a at hq; exact ⟨.inl q, by simp [liftQ, hq]⟩
  · change e q = a at hq; exact ⟨.inr q, by simp [liftQ, hq]⟩

theorem gate_rename (e : Fin n ↪ Fin N) (g : Gate (Fin n)) (i j : Q n) :
    gateTableau (g.rename e) (liftQ e i) (liftQ e j) = gateTableau g i j := by
  cases g with
  | H q =>
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Gate.rename, liftQ, gateTableau, hadamard, selected, diagonal]
  | S q =>
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Gate.rename, liftQ, gateTableau, lower, selected, diagonal, Matrix.one_apply]
  | T q =>
    show (1 : Tableau (Fin N)) (liftQ e i) (liftQ e j) = (1 : Tableau (Fin n)) i j
    simp only [Matrix.one_apply, (liftQ_injective e).eq_iff]
  | cnot c t hc =>
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Gate.rename, liftQ, gateTableau, fan, Matrix.one_apply, Function.swap]
  | fanout c qs hc =>
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Gate.rename, liftQ, gateTableau, fan, Matrix.one_apply, Function.swap]

theorem product_rename_off (e : Fin n ↪ Fin N) (gs : List (Gate (Fin n))) (a b : Q N)
    (ha : qubit a ∉ Set.range e) :
    gateProduct (gs.map (Gate.rename e)) a b = (if a = b then 1 else 0) ∧
      gateProduct (gs.map (Gate.rename e)) b a = (if b = a then 1 else 0) := by
  have hg : ∀ g : Gate (Fin n), qubit a ∉ (g.rename e).support := by
    intro g hm
    rw [Gate.support_rename, Finset.mem_map] at hm
    obtain ⟨q, -, hq⟩ := hm
    exact ha ⟨q, hq⟩
  induction gs generalizing b with
  | nil => simp [gateProduct, Matrix.one_apply]
  | cons g gs ih =>
    simp only [List.map_cons, gateProduct]
    constructor
    · rw [Matrix.mul_apply]
      simp_rw [(ih _).1]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact (gate_off _ a b (hg g)).1
    · rw [Matrix.mul_apply]
      simp_rw [(gate_off _ a _ (hg g)).2]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact (ih b).2

theorem product_rename (e : Fin n ↪ Fin N) (gs : List (Gate (Fin n))) (i j : Q n) :
    gateProduct (gs.map (Gate.rename e)) (liftQ e i) (liftQ e j) = gateProduct gs i j := by
  induction gs generalizing j with
  | nil =>
    simp [gateProduct, Matrix.one_apply, (liftQ_injective e).eq_iff]
  | cons g gs ih =>
    simp only [List.map_cons, gateProduct, Matrix.mul_apply]
    symm
    apply Fintype.sum_of_injective (liftQ e) (liftQ_injective e)
    · intro k hk
      have off := (gate_off (g.rename e) k (liftQ e j) (by
        intro hm
        rw [Gate.support_rename, Finset.mem_map] at hm
        obtain ⟨q, -, hq⟩ := hm
        exact not_range_liftQ e k hk ⟨q, hq⟩)).1
      have hne : ¬ k = liftQ e j := fun h => hk ⟨j, h.symm⟩
      rw [off]; simp [hne]
    · intro k
      rw [ih, gate_rename]


/-- Pauli coordinates along an embedding of qubits. -/
def liftCoord (e : Fin n ↪ Fin N) : Seed.Coord n ↪ Seed.Coord N :=
  ⟨fun i => (e i.1, i.2), by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    rw [h.1, h.2]⟩

theorem name_liftCoord (e : Fin n ↪ Fin N) (i : Seed.Coord n) :
    name.symm (liftCoord e i) = liftQ e (name.symm i) := by
  rcases i with ⟨q, a⟩
  cases a <;> rfl

theorem tableau_rename (e : Fin n ↪ Fin N) (p : Program (Fin n)) :
    tableau (p.map (Circuit.Layer.rename e)) =
      gateProduct ((p.flatMap Circuit.Layer.gates).map (Gate.rename e)) := by
  simp [tableau, Circuit.Layer.rename, List.flatMap_map, List.map_flatMap]

/-- Renaming a program along an embedding of qubits keeps its spread
(qubits outside the image are untouched, contributing identity rows). -/
theorem embed (e : Fin n ↪ Fin N) {p : Program (Fin n)} {ℓ : ℕ} (h : Sparse p ℓ) :
    Sparse (p.map (Circuit.Layer.rename e)) (max ℓ 1) := by
  classical
  set P := p.map (Circuit.Layer.rename e)
  have inr : ∀ i j, tableau P (name.symm (liftCoord e i)) (name.symm (liftCoord e j)) =
      tableau p (name.symm i) (name.symm j) := by
    intro i j
    rw [tableau_rename, name_liftCoord, name_liftCoord, product_rename]
    rfl
  have off : ∀ a b : Seed.Coord N, a.1 ∉ Set.range e →
      tableau P (name.symm a) (name.symm b) = (if a = b then 1 else 0) ∧
        tableau P (name.symm b) (name.symm a) = (if b = a then 1 else 0) := by
    intro a b ha
    rw [tableau_rename]
    have := product_rename_off e (p.flatMap Circuit.Layer.gates) (name.symm a) (name.symm b)
      (by rwa [qubit_name])
    simpa [name.symm.injective.eq_iff] using this
  have dec : ∀ a : Seed.Coord N, a.1 ∉ Set.range e ∨ ∃ i, a = liftCoord e i := by
    rintro ⟨q, x⟩
    by_cases hq : q ∈ Set.range e
    · obtain ⟨q', rfl⟩ := hq
      exact Or.inr ⟨(q', x), rfl⟩
    · exact Or.inl hq
  have one_ne : ∀ a b : Seed.Coord N, (if a = b then (1 : K) else 0) ≠ 0 → a = b := by
    intro a b hab
    by_contra hne
    exact hab (by simp [hne])
  have range_mem : ∀ i : Seed.Coord n, (liftCoord e i).1 ∈ Set.range e := fun i => ⟨i.1, rfl⟩
  constructor
  · intro a
    rcases dec a with ha | ⟨i, rfl⟩
    · have sub : support P a ⊆ {a} := by
        intro j hj
        rw [mem_support, (off a j ha).1] at hj
        rw [one_ne _ _ hj, Finset.mem_singleton]
      exact (Finset.card_le_card sub).trans (by simp)
    · have sub : support P (liftCoord e i) ⊆ (support p i).map (liftCoord e) := by
        intro j hj
        rcases dec j with hj' | ⟨j', rfl⟩
        · rw [mem_support, (off j _ hj').2] at hj
          exact absurd (one_ne _ _ hj ▸ range_mem i) hj'
        · rw [mem_support, inr] at hj
          exact Finset.mem_map_of_mem _ (mem_support.mpr hj)
      exact (Finset.card_le_card sub).trans (by rw [Finset.card_map]; exact (h.1 i).trans (le_max_left _ _))
  · intro b
    rcases dec b with hb | ⟨j, rfl⟩
    · have sub : (Finset.univ.filter fun i => b ∈ support P i) ⊆ {b} := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [mem_support, (off b i hb).2] at hi
        rw [one_ne _ _ hi, Finset.mem_singleton]
      exact (Finset.card_le_card sub).trans (by simp)
    · have sub : (Finset.univ.filter fun i => liftCoord e j ∈ support P i) ⊆
          (Finset.univ.filter fun i => j ∈ support p i).map (liftCoord e) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases dec i with hi' | ⟨i', rfl⟩
        · rw [mem_support, (off i _ hi').1] at hi
          exact absurd ((one_ne _ _ hi).symm ▸ range_mem j) hi'
        · rw [mem_support, inr] at hi
          exact Finset.mem_map_of_mem _ (by simpa using mem_support.mpr hi)
      exact (Finset.card_le_card sub).trans (by rw [Finset.card_map]; exact (h.2 j).trans (le_max_left _ _))


end Sparse

end DepthReduction.Manuscript
