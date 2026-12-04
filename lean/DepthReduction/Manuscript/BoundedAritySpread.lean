module

public import DepthReduction.Manuscript.SparseOps

/-! # Exact Pauli spread bounds from a bounded-arity circuit -/

@[expose] public section

namespace DepthReduction.Manuscript.Sparse

open Circuit CliffordFactor
open Seed.Native.Spread (tableau support Sparse name)

variable {n : ℕ}

private theorem layerBlock_card (l : Circuit.Layer (Fin n)) (k : ℕ) (hk : 1 ≤ k)
    (arity : ∀ g ∈ l.gates, g.support.card ≤ k) (q : Fin n) : (layerBlock l q).card ≤ k := by
  unfold layerBlock
  cases h : l.gates.find? (fun g => decide (q ∈ g.support)) with
  | none => simpa using hk
  | some g => exact arity g (List.mem_of_find?_eq_some h)

private theorem qubitLocal (l : Circuit.Layer (Fin n)) {i j : Seed.Coord n}
    (mem : j ∈ support [l] i) : j.1 ∈ layerBlock l i.1 ∧ i.1 ∈ layerBlock l j.1 := by
  rw [mem_support] at mem
  have eq := product_local (layerBlock l) l.gates (by
    intro g hg q hq r hr
    rw [layerBlock_gate l g hg q hq,layerBlock_gate l g hg r hr]) (name.symm i) (name.symm j)
      (by simpa [tableau] using mem)
  rw [qubit_name,qubit_name] at eq
  exact ⟨by rw [eq]; exact mem_layerBlock l j.1,
    by rw [← eq]; exact mem_layerBlock l i.1⟩

private def backward : Program (Fin n) → Fin n → Finset (Fin n)
  | [], q => {q}
  | l::p, q => (backward p q).biUnion (layerBlock l)

private def forward : Program (Fin n) → Fin n → Finset (Fin n)
  | [], q => {q}
  | l::p, q => (layerBlock l q).biUnion (forward p)

private theorem biUnion_cap {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (a b : ℕ) (ha : s.card ≤ a) (hb : ∀ i ∈ s, (f i).card ≤ b) :
    (s.biUnion f).card ≤ a*b :=
  Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hb).trans (by simpa using Nat.mul_le_mul_right b ha))

private theorem reach_card (p : Program (Fin n)) (k : ℕ) (hk : 1 ≤ k)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ k) (q : Fin n) :
    (backward p q).card ≤ k^p.length ∧ (forward p q).card ≤ k^p.length := by
  induction p generalizing q with
  | nil => simp [backward,forward]
  | cons l p ih =>
    have ih' := ih (fun l' hl' => arity l' (List.mem_cons_of_mem _ hl'))
    have one := layerBlock_card l k hk (arity l List.mem_cons_self)
    constructor
    · simpa only [backward,List.length_cons,pow_succ] using
        biUnion_cap (backward p q) (layerBlock l) (k^p.length) k (ih' q).1 (fun i _ => one i)
    · simpa only [forward,List.length_cons,pow_succ'] using
        biUnion_cap (layerBlock l q) (forward p) k (k^p.length) (one q) (fun i _ => (ih' i).2)

private theorem reach_mem (p : Program (Fin n)) {i j : Seed.Coord n}
    (hs : j ∈ support p i) : j.1 ∈ backward p i.1 ∧ i.1 ∈ forward p j.1 := by
  induction p generalizing i j with
  | nil =>
    rw [support_nil] at hs
    have e := Finset.mem_singleton.mp hs
    subst j
    simp [backward,forward]
  | cons l p ih =>
    rw [mem_support,show l::p = [l] ++ p by rfl,tableau_append] at hs
    obtain ⟨q,hq,hq'⟩ := mul_ne_zero_exists _ _ _ _ hs
    let r := name q
    have inRest : r ∈ support p i := mem_support.mpr (by simpa [r] using hq)
    have inLayer : j ∈ support [l] r := mem_support.mpr (by simpa [r] using hq')
    exact ⟨Finset.mem_biUnion.mpr ⟨r.1,(ih inRest).1,(qubitLocal l inLayer).1⟩,
      Finset.mem_biUnion.mpr ⟨r.1,(qubitLocal l inLayer).2,(ih inRest).2⟩⟩

/-- Each layer expands the forward and backward qubit sets by at most
its arity. The two Pauli coordinates are counted only at the end. -/
theorem of_arity_depth (p : Program (Fin n)) (k h : ℕ) (hk : 1 ≤ k) (hd : p.length ≤ h)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ k) : Sparse p (2*k^h) := by
  have count (s : Finset (Fin n)) (hs : s.card ≤ k^p.length) :
      (s ×ˢ (Finset.univ : Finset Seed.Axis)).card ≤ 2*k^h := by
    rw [Finset.card_product,show (Finset.univ : Finset Seed.Axis).card = 2 from rfl,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (hs.trans (Nat.pow_le_pow_right hk hd))
  constructor
  · intro i
    refine (Finset.card_le_card ?_).trans (count (backward p i.1) (reach_card p k hk arity i.1).1)
    intro j hj
    exact Finset.mem_product.mpr ⟨(reach_mem p hj).1,Finset.mem_univ _⟩
  · intro j
    refine (Finset.card_le_card ?_).trans (count (forward p j.1) (reach_card p k hk arity j.1).2)
    intro i hi
    have hj := (Finset.mem_filter.mp hi).2
    exact Finset.mem_product.mpr ⟨(reach_mem p hj).2,Finset.mem_univ _⟩

end DepthReduction.Manuscript.Sparse
