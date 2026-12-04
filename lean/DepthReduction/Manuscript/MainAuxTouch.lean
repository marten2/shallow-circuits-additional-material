module

public import DepthReduction.Manuscript.MergeCount

/-! # Occurrence counts of one wire (helper for the incidence half of `lem:count`)

Helper for `Manuscript.MainAuxIncidence` (arXiv v1,
counting.tex, `lem:count`, "a' ≤ K a^4"). The incidence of the merged chain
is bounded wire by wire: a new monomial `v` has at most `10` wires, and its
neighbours across a Hadamard layer share one of them, so
`deg v ≤ 10 · 2 · max_x hits(x)`, where `hits_b(x)` is the number of
monomials of bank `b` containing the wire `x`
(`degree_bound_live`, a variant of `OccurrenceGraph.degree_bound` that only
asks for wires read on both sides of the layer).

The occurrences of `x` are counted on the symbolic banks by a *derivative*
of the weighted count `Count.cntW`: with weights `w` (the number of
monomials a symbol expands to) and `o` (the number of those containing `x`),
`dW w o p = Σ_{t ∈ p} Σ_i o(t_i) Π_{j ≠ i} w(t_j)` bounds the number of
monomials of the expansion of `p` containing `x` (`hits_le_dW`). It obeys
the product rule (`dW_mul`), the chain rule for substitutions (`dW_subst`),
and vanishes on polynomials not reading `x` (`dW_eq_zero`).
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge.Inc

open Circuit Bank Pair PairData Width _root_.DepthReduction.Manuscript.Merge.Count

noncomputable section

/-! ## The derivative of a weighted count -/

section DW

variable {α β : Type*}

/-- The derivative of `Π w(t_i)` in the direction `o`. -/
def dT (w o : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: t => o a * (t.map w).prod + w a * dT w o t

/-- `dW w o p = Σ_{t ∈ p} Σ_i o(t_i) Π_{j ≠ i} w(t_j)`. -/
def dW (w o : α → ℕ) (p : Poly α) : ℕ := (p.map (dT w o)).sum

variable (w o : α → ℕ)

@[simp] theorem dT_nil : dT w o [] = 0 := rfl

@[simp] theorem dT_cons (a : α) (t : List α) :
    dT w o (a :: t) = o a * (t.map w).prod + w a * dT w o t := rfl

theorem dT_append (t u : List α) :
    dT w o (t ++ u) = dT w o t * (u.map w).prod + (t.map w).prod * dT w o u := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, dT_cons, ih, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons]
    ring

@[simp] theorem dW_nil : dW w o ([] : Poly α) = 0 := rfl

@[simp] theorem dW_cons (t : List α) (p : Poly α) : dW w o (t :: p) = dT w o t + dW w o p := by
  simp [dW]

@[simp] theorem dW_append (p q : Poly α) : dW w o (p ++ q) = dW w o p + dW w o q := by
  simp [dW]

@[simp] theorem dW_lit (a : α) : dW w o (lit a) = o a := by simp [dW, lit]

theorem dW_sum (ps : List (Poly α)) : dW w o (sum ps) = (ps.map (dW w o)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change dW w o (p ++ sum ps) = _
    rw [dW_append, ih]; simp

theorem dW_sum_map {ι : Type*} (l : List ι) (f : ι → Poly α) :
    dW w o (sum (l.map f)) = (l.map fun i => dW w o (f i)).sum := by
  rw [dW_sum, List.map_map]; rfl

theorem dW_map_append (t : List α) (q : Poly α) :
    dW w o (q.map (t ++ ·)) = dT w o t * cntW w q + (t.map w).prod * dW w o q := by
  induction q with
  | nil => simp
  | cons u q ih =>
    simp only [List.map_cons, dW_cons, ih, dT_append, cntW_cons]
    ring

/-- The product rule. -/
theorem dW_mul (p q : Poly α) : dW w o (mul p q) = dW w o p * cntW w q + cntW w p * dW w o q := by
  induction p with
  | nil => simp [mul]
  | cons t p ih =>
    change dW w o (q.map (t ++ ·) ++ mul p q) = _
    rw [dW_append, dW_map_append, ih, dW_cons, cntW_cons]
    ring

theorem dW_prodPoly (σ : β → Poly α) (t : List β) :
    dW w o (prodPoly (t.map σ)) = dT (fun a => cntW w (σ a)) (fun a => dW w o (σ a)) t := by
  induction t with
  | nil => simp [prodPoly, dW, dT]
  | cons a t ih =>
    simp only [List.map_cons, prodPoly, dW_mul, ih, dT_cons, cntW_prodPoly, List.map_map]
    rfl

/-- The chain rule for substitutions. -/
theorem dW_subst (σ : β → Poly α) (p : Poly β) :
    dW w o (subst σ p) = dW (fun a => cntW w (σ a)) (fun a => dW w o (σ a)) p := by
  unfold subst
  rw [dW_sum, List.map_map]
  unfold dW
  congr 1
  apply List.map_congr_left
  intro t _
  exact dW_prodPoly w o σ t

theorem dT_map (f : β → α) (t : List β) : dT w o (t.map f) = dT (w ∘ f) (o ∘ f) t := by
  induction t with
  | nil => rfl
  | cons a t ih => simp only [Function.comp_apply, List.map_cons, dT_cons, List.map_map, ih]

theorem dW_rename (f : β → α) (p : Poly β) : dW w o (rename f p) = dW (w ∘ f) (o ∘ f) p := by
  unfold rename dW
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  exact dT_map w o f t

theorem dT_eq_zero {t : List α} (h : ∀ a ∈ t, o a = 0) : dT w o t = 0 := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [dT_cons, h a (by simp), zero_mul, zero_add]
    rw [ih fun b hb => h b (by simp [hb]), mul_zero]

/-- A polynomial not reading `x` has derivative `0`. -/
theorem dW_eq_zero {p : Poly α} (h : Reads p fun a => o a = 0) : dW w o p = 0 := by
  unfold dW
  rw [List.sum_eq_zero]
  intro n hn
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
  exact dT_eq_zero w o fun a ha => h t ht a ha

theorem dT_congr {o' : α → ℕ} {t : List α} (h : ∀ a ∈ t, o a = o' a) : dT w o t = dT w o' t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [dT_cons, h a (by simp)]
    rw [ih fun b hb => h b (by simp [hb])]

theorem dW_congr {o' : α → ℕ} {p : Poly α} (h : Reads p fun a => o a = o' a) :
    dW w o p = dW w o' p := by
  unfold dW
  congr 1
  apply List.map_congr_left
  intro t ht
  exact dT_congr w o fun a ha => h t ht a ha

theorem dT_mono {o' : α → ℕ} (h : ∀ a, o a ≤ o' a) (t : List α) : dT w o t ≤ dT w o' t := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [dT_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (h a)) (Nat.mul_le_mul_left _ ih)

theorem dW_mono {o' : α → ℕ} (h : ∀ a, o a ≤ o' a) (p : Poly α) : dW w o p ≤ dW w o' p := by
  unfold dW
  exact sum_map_le _ _ _ fun t _ => dT_mono w o h t

theorem dT_le {t : List α} (h : ∀ a ∈ t, o a ≤ w a) : dT w o t ≤ t.length * (t.map w).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [dT_cons, List.length_cons, List.map_cons, List.prod_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    calc o a * (t.map w).prod + w a * dT w o t
        ≤ w a * (t.map w).prod + w a * (t.length * (t.map w).prod) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_left _ h2)
      _ = _ := by ring

/-- If `o ≤ w` on the literals, the derivative is at most `degree · count`. -/
theorem dW_le_cnt {p : Poly α} {d : ℕ} (hd : ∀ t ∈ p, t.length ≤ d)
    (h : Reads p fun a => o a ≤ w a) : dW w o p ≤ d * cntW w p := by
  unfold dW cntW
  rw [← List.sum_map_mul_left]
  refine sum_map_le _ _ _ fun t ht => ?_
  exact (dT_le w o fun a ha => h t ht a ha).trans (Nat.mul_le_mul_right _ (hd t ht))

theorem dW_edgePoly {R W : Type} [Fintype R] [DecidableEq R] (π : Finset (R × R)) (z : R → W)
    (w o : W → ℕ) :
    dW w o (edgePoly π z) = ∑ e ∈ π, (o (z e.1) * w (z e.2) + w (z e.1) * o (z e.2)) := by
  unfold edgePoly quadPoly dW
  rw [List.map_map, List.map_map, ← sum_toList_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp

/-- The edge polynomial with a uniform bound on the weights and derivatives
of the substituted wires. -/
theorem dW_edgePoly_le {R W : Type} [Fintype R] [DecidableEq R] (π : Finset (R × R)) (z : R → W)
    (w o : W → ℕ) (M D : ℕ) (hM : ∀ r, w (z r) ≤ M) (hD : ∀ r, o (z r) ≤ D) :
    dW w o (edgePoly π z) ≤ π.card * (2 * (D * M)) := by
  rw [dW_edgePoly]
  calc _ ≤ ∑ _e ∈ π, 2 * (D * M) := Finset.sum_le_sum fun e _ => by
        have := Nat.mul_le_mul (hD e.1) (hM e.2)
        have := Nat.mul_le_mul (hM e.1) (hD e.2)
        nlinarith
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- The occurrences of `x`. -/
def occ [DecidableEq α] (x : α) : α → ℕ := fun y => if y = x then 1 else 0

theorem dT_one_occ [DecidableEq α] (x : α) (t : List α) :
    (if x ∈ t then 1 else 0) ≤ dT (fun _ => 1) (occ x) t := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [dT_cons, List.map_const', List.prod_replicate, one_pow, mul_one, one_mul, occ,
      List.mem_cons]
    by_cases h : x = a
    · subst h; simp
    · simp only [h, false_or, Ne.symm h, ite_false, zero_add]; exact ih

/-- The monomials of `q` containing `x` are counted by the derivative. -/
theorem filter_length_le [DecidableEq α] (x : α) (P : List α → Bool)
    (hP : ∀ t, P t = true → x ∈ t) (q : Poly α) :
    (q.filter P).length ≤ dW (fun _ => 1) (occ x) q := by
  induction q with
  | nil => simp
  | cons t q ih =>
    rw [List.filter_cons, dW_cons]
    have := dT_one_occ x t
    by_cases h1 : P t = true
    · have h2 : x ∈ t := hP t h1
      simp only [h1, ite_true, List.length_cons, h2] at this ⊢
      omega
    · simp only [h1, Bool.false_eq_true, ite_false]
      omega

end DW

/-! ## Degree from per-wire hit counts -/

section Degree

open OccurrenceGraph

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

/-- `OccurrenceGraph.degree_bound`, asking for the hit counts only of wires
that are read on the other side of the layer. -/
theorem degree_bound_live (d b : ℕ) (arity : ∀ p ∈ ps, degreeLE p d)
    (before : ∀ j a, cut (j + 1) a = true → (∃ v : Site ps, v.1.val = j + 1 ∧ a ∈ term ps v) →
      (hits ps j a).card ≤ b)
    (after : ∀ j a, cut (j + 1) a = true → (∃ v : Site ps, v.1.val = j ∧ a ∈ term ps v) →
      (hits ps (j + 1) a).card ≤ b) :
    (graph ps cut).degree ≤ d * (2 * b) := by
  apply Finset.sup_le
  intro u _
  let prev (a : A) := if u.1.val ≠ 0 ∧ cut u.1.val a then hits ps (u.1.val - 1) a else ∅
  let next (a : A) := if cut (u.1.val + 1) a then hits ps (u.1.val + 1) a else ∅
  let vars := (term ps u).toFinset
  have cover : (graph ps cut).neighbors u ⊆ vars.biUnion (fun a => prev a ∪ next a) := by
    intro v hv
    rcases (adjacent ps cut u v).mp hv with ⟨hidx, a, hu, hc, hv⟩ | ⟨hidx, a, hv, hc, hu⟩
    · refine Finset.mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr hu, Finset.mem_union_right _ ?_⟩
      simpa only [next, hidx, hc, ite_true] using (mem_hits ps v.1.val a v).mpr ⟨rfl, hv⟩
    · refine Finset.mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr hu, Finset.mem_union_left _ ?_⟩
      have pos : u.1.val ≠ 0 := by omega
      have eq : u.1.val - 1 = v.1.val := by omega
      simpa [prev, pos, hc, eq] using (mem_hits ps v.1.val a v).mpr ⟨rfl, hv⟩
  have localCount (a : A) (ha : a ∈ vars) : (prev a ∪ next a).card ≤ 2 * b := by
    have hau : a ∈ term ps u := List.mem_toFinset.mp ha
    have pb : (prev a).card ≤ b := by
      unfold prev
      split_ifs with hc
      · have eq : u.1.val - 1 + 1 = u.1.val := by have := hc.1; omega
        exact before _ a (eq ▸ hc.2) ⟨u, eq.symm, hau⟩
      · simp
    have nb : (next a).card ≤ b := by
      unfold next
      split_ifs with hc
      · exact after _ a hc ⟨u, rfl, hau⟩
      · simp
    have := Finset.card_union_le (prev a) (next a)
    omega
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ vars, 2 * b := Finset.sum_le_sum (fun a ha => localCount a ha)
    _ = vars.card * (2 * b) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans
      (arity (ps.get u.1) (List.get_mem ..) _ (List.get_mem ..)))

end Degree

/-! ## Hits in the merged banks -/

section Hits

variable {c : ActiveChain}

/-- The number of monomials of the expansion of a symbolic name containing
the position `x`. -/
def ox (x : Pos c) (s : Sym c) : ℕ := dW (fun _ => 1) (occ x) (toPos c s)

theorem hits_le_dW (x : Pos c) (P : List (Pos c) → Bool) (hP : ∀ t, P t = true → x ∈ t)
    (p : Poly (Sym c)) : ((subst (toPos c) p).filter P).length ≤ dW wt (ox x) p := by
  refine (filter_length_le x P hP _).trans (le_of_eq ?_)
  rw [dW_subst]
  congr 1
  funext s
  exact cntW_one_eq_length _

/-- The hits of `x` in merged bank `j`, from a bound on the symbolic bank. -/
theorem hits_merge_le (x : Pos c) (j b : ℕ)
    (h : ∀ p, (symBanks c)[j]? = some p → dW wt (ox x) p ≤ b) :
    (OccurrenceGraph.hits (mergeChain c).banks j x).card ≤ b := by
  apply OccurrenceGraph.hits_bound_at
  intro q hq
  have hq' : ((symBanks c)[j]?).map (subst (toPos c)) = some q := by
    rw [← mergeBanks_getElem]; exact hq
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq'
  refine (hits_le_dW x _ ?_ p).trans (h p hp)
  intro t ht
  simp only [decide_eq_true_eq] at ht
  exact ht

/-- A position read in merged bank `j` has a positive derivative there. -/
theorem dW_pos_of_mem (x : Pos c) (j : ℕ)
    (h : ∃ v : OccurrenceGraph.Site (mergeChain c).banks, v.1.val = j ∧
      x ∈ OccurrenceGraph.term (mergeChain c).banks v) :
    ∃ p, (symBanks c)[j]? = some p ∧ 0 < dW wt (ox x) p := by
  obtain ⟨⟨⟨i, hi⟩, k⟩, hv, hx⟩ := h
  simp only at hv
  subst hv
  have hq : (mergeBanks c)[i]? = some ((mergeBanks c)[i]) := List.getElem?_eq_getElem hi
  rw [mergeBanks_getElem] at hq
  obtain ⟨p, hp, hpq⟩ := Option.map_eq_some_iff.mp hq
  refine ⟨p, hp, lt_of_lt_of_le ?_
    (hits_le_dW x (fun t => decide (x ∈ t)) (fun t ht => of_decide_eq_true ht) p)⟩
  rw [hpq]
  apply List.length_pos_of_mem (a := ((mergeBanks c)[i]).get k)
  have hx' : x ∈ ((mergeBanks c)[i]).get k := hx
  exact List.mem_filter.mpr ⟨List.get_mem _ _, decide_eq_true hx'⟩

end Hits

end

end DepthReduction.Manuscript.Merge.Inc
