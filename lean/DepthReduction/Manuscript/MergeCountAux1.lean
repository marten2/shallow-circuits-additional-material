module

public import DepthReduction.Manuscript.MergePassAuxW
public import DepthReduction.WireLayout

/-! # Monomial count of one merge pass: weights and placements (helper for `lem:count`)

Helper for `Manuscript.MergeCount` (arXiv v1, counting.tex,
`lem:count`, "Monomial count")
section 12.

* `cntW w p`: the number of monomials of `p` after every variable `a` has been
  replaced by a sum of `w a` monomials. For the merged banks, `cnt p =
  cntW wt p` with `wt s = |toPos s|` (a copied wire read as the parity of all
  its copies weighs the number of its copies) is the number of monomials of
  `subst toPos p` (`cnt_eq_length`).
* The placement weight of an old site `u`: `Gw u = A(u)^2 · Σ_{v ∈ N[u]} A(v)^2`,
  `A(u) = |N[u]|` the closed neighborhood in the old stage with self-loops;
  `Σ_u Gw u ≤ #placements` (`sum_Gw_le_card`): a placement is fixed by a
  host `u` (role 1), a neighbor `v` (role 0), two neighbors of `v`
  (roles 2, 3) and two neighbors of `u` (roles 4, 5).
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge.Count

open Circuit Bank Pair PairData

noncomputable section

/-! ## Weighted monomial counts -/

section CntW

variable {α β : Type*}

/-- The number of monomials of `p` when the variable `a` stands for `w a`
monomials. -/
def cntW (w : α → ℕ) (p : Poly α) : ℕ := (p.map fun t => (t.map w).prod).sum

variable (w : α → ℕ)

@[simp] theorem cntW_nil : cntW w ([] : Poly α) = 0 := rfl

@[simp] theorem cntW_cons (t : List α) (p : Poly α) :
    cntW w (t :: p) = (t.map w).prod + cntW w p := by simp [cntW]

@[simp] theorem cntW_append (p q : Poly α) : cntW w (p ++ q) = cntW w p + cntW w q := by
  simp [cntW]

@[simp] theorem cntW_lit (a : α) : cntW w (lit a) = w a := by simp [cntW, lit]

@[simp] theorem cntW_one : cntW w ([[]] : Poly α) = 1 := by simp [cntW]

theorem cntW_sum (ps : List (Poly α)) : cntW w (sum ps) = (ps.map (cntW w)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change cntW w (p ++ sum ps) = _
    rw [cntW_append, ih]; simp

theorem cntW_sum_map {ι : Type*} (l : List ι) (f : ι → Poly α) :
    cntW w (sum (l.map f)) = (l.map fun i => cntW w (f i)).sum := by
  rw [cntW_sum, List.map_map]; rfl

theorem cntW_map_append (t : List α) (q : Poly α) :
    cntW w (q.map (t ++ ·)) = (t.map w).prod * cntW w q := by
  induction q with
  | nil => simp
  | cons u q ih =>
    simp only [List.map_cons, cntW_cons, List.map_append, List.prod_append, ih]
    ring

theorem cntW_mul (p q : Poly α) : cntW w (mul p q) = cntW w p * cntW w q := by
  induction p with
  | nil => simp [mul]
  | cons t p ih =>
    change cntW w (q.map (t ++ ·) ++ mul p q) = _
    rw [cntW_append, cntW_map_append, ih, cntW_cons]
    ring

theorem cntW_prodPoly (ps : List (Poly α)) :
    cntW w (prodPoly ps) = (ps.map (cntW w)).prod := by
  induction ps with
  | nil => simp [prodPoly]
  | cons p ps ih => simp [prodPoly, cntW_mul, ih]

theorem cntW_subst (σ : β → Poly α) (p : Poly β) :
    cntW w (subst σ p) = cntW (fun a => cntW w (σ a)) p := by
  unfold subst
  rw [cntW_sum, List.map_map]
  unfold cntW
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply]
  rw [← cntW, cntW_prodPoly, List.map_map]
  rfl

theorem cntW_rename (f : β → α) (p : Poly β) : cntW w (rename f p) = cntW (w ∘ f) p := by
  unfold rename cntW
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [List.map_map]

theorem cntW_one_eq_length (p : Poly α) : cntW (fun _ => 1) p = p.length := by
  induction p with
  | nil => rfl
  | cons t p ih => simp [ih, Nat.add_comm]

theorem cntW_mono {w w' : α → ℕ} (h : ∀ a, w a ≤ w' a) (p : Poly α) : cntW w p ≤ cntW w' p := by
  induction p with
  | nil => exact le_rfl
  | cons t p ih =>
    simp only [cntW_cons]
    refine Nat.add_le_add ?_ ih
    induction t with
    | nil => exact le_rfl
    | cons a t iht => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_le_mul (h a) iht

/-- Weights `1` on the literals of `p`: the count is the length. -/
theorem cntW_of_reads {p : Poly α} (h : Reads p fun a => w a = 1) : cntW w p = p.length := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [cntW_cons, List.length_cons]
    have ht : (t.map w).prod = 1 := List.prod_eq_one fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact h t (by simp) a ha
    rw [ht, ih fun u hu b hb => h u (by simp [hu]) b hb]
    omega

/-- A sum of counts over a list bounded termwise. -/
theorem sum_map_le {ι : Type*} (l : List ι) (f g : ι → ℕ) (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

/-- A sum over the listed elements of a finset is the finset sum. -/
theorem sum_toList_map {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := Finset.sum_map_toList s f

end CntW

/-! ## The weight of a symbolic name -/

section Weight

variable {c : ActiveChain}

/-- The number of positions a symbolic name expands to: the number of copies
for a copied wire read before its readout, `1` otherwise. -/
def wt (s : Sym c) : ℕ := (toPos c s).length

/-- The number of monomials of `subst toPos p`. -/
abbrev cnt (p : Poly (Sym c)) : ℕ := cntW wt p

theorem cnt_eq_length (p : Poly (Sym c)) : cnt p = (subst (toPos c) p).length := by
  rw [length_subst]; rfl

@[simp] theorem wt_old (a : c.Register) : wt (Sym.old a) = 1 := rfl
@[simp] theorem wt_wire (w : PairRes c) : wt (Sym.wire w) = 1 := rfl
@[simp] theorem wt_recv (w : PairRes c) (d : Receiver c) : wt (Sym.recv w d) = 1 := rfl
@[simp] theorem wt_ret (x : RetT c) : wt (Sym.ret x) = 1 := rfl

theorem wt_all (w : PairRes c) : wt (Sym.all w) = 1 + ((receivers c w).length - 1) := by
  simp [wt, toPos, parityPoly, copyWires, Nat.add_comm]

theorem wt_all_le (w : PairRes c) : wt (Sym.all w) ≤ 1 + (receivers c w).length := by
  rw [wt_all]; omega

theorem wt_dataPosN (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J) : wt (dataPosN c J hJ a) = 1 := by
  cases J with
  | zero => rfl
  | succ J => simp only [dataPosN]; split <;> rfl

theorem wt_pairPos (K : Fin (nPairs c)) (w : PairWire (pairData c K)) : wt (pairPos c K w) = 1 := by
  unfold pairPos
  rcases (pairData c K).dataSplit w with a | r
  · exact wt_dataPosN _ _ _
  · rfl

theorem wt_recvOr (K : Fin (nPairs c)) (d : Receiver c) (w : PairWire (pairData c K)) :
    wt (recvOr c K d w) = 1 := by
  unfold recvOr; split
  · rfl
  · exact wt_pairPos _ _

theorem wt_ownSym_of (K : Fin (nPairs c)) (w : PairWire (pairData c K))
    (h : isCopied w = false) : wt (ownSym c K w) = 1 := by
  unfold ownSym; split
  · rename_i hw; rw [h] at hw; exact absurd hw.2 (by simp)
  · exact wt_pairPos _ _

end Weight

/-! ## Placements of the old stage -/

section Placements

variable (c : ActiveChain)

/-- The old stage of `lem:count`: the occurrence graph with self-loops. -/
abbrev oldSt : Stage := OccurrenceGraph.localEdges (OccurrenceGraph.graph c.banks c.cut)

/-- The closed neighborhood of an old site. -/
abbrev nbr (u : OccurrenceGraph.Site c.banks) : Finset (OccurrenceGraph.Site c.banks) :=
  (oldSt c).neighbors u

/-- `A(u) = |N[u]|`. -/
abbrev A (u : OccurrenceGraph.Site c.banks) : ℕ := (nbr c u).card

/-- `Σ_{v ∈ N[u]} A(v)^2`. -/
def S2 (u : OccurrenceGraph.Site c.banks) : ℕ := ∑ v ∈ nbr c u, A c v ^ 2

/-- The placement weight `A(u)^2 · Σ_{v ∈ N[u]} A(v)^2` of a host `u`. -/
def Gw (u : OccurrenceGraph.Site c.banks) : ℕ := A c u ^ 2 * S2 c u

variable {c}

theorem self_mem_nbr (u : OccurrenceGraph.Site c.banks) : u ∈ nbr c u :=
  Finset.mem_insert_self _ _

theorem mem_nbr_of_adj {u v : OccurrenceGraph.Site c.banks}
    (h : v ∈ (OccurrenceGraph.graph c.banks c.cut).neighbors u) : v ∈ nbr c u :=
  Finset.mem_insert_of_mem h

theorem mem_nbr_of_forward {u v : OccurrenceGraph.Site c.banks}
    (h : OccurrenceGraph.forward c.banks c.cut u v) : v ∈ nbr c u :=
  mem_nbr_of_adj ((OccurrenceGraph.adjacent _ _ _ _).mpr (Or.inl h))

theorem mem_nbr_of_forward' {u v : OccurrenceGraph.Site c.banks}
    (h : OccurrenceGraph.forward c.banks c.cut v u) : v ∈ nbr c u :=
  mem_nbr_of_adj ((OccurrenceGraph.adjacent _ _ _ _).mpr (Or.inr h))

theorem nbr_symm {u v : OccurrenceGraph.Site c.banks} (h : v ∈ nbr c u) : u ∈ nbr c v :=
  (oldSt c).symmetric _ _ h

theorem one_le_A (u : OccurrenceGraph.Site c.banks) : 1 ≤ A c u :=
  Finset.card_pos.mpr ⟨u, self_mem_nbr u⟩

theorem sq_le_S2 {u v : OccurrenceGraph.Site c.banks} (h : v ∈ nbr c u) : A c v ^ 2 ≤ S2 c u :=
  Finset.single_le_sum (f := fun v => A c v ^ 2) (fun _ _ => Nat.zero_le _) h

theorem one_le_S2 (u : OccurrenceGraph.Site c.banks) : 1 ≤ S2 c u :=
  (Nat.one_le_pow _ _ (one_le_A u)).trans (sq_le_S2 (self_mem_nbr u))

theorem S2_le_Gw (u : OccurrenceGraph.Site c.banks) : S2 c u ≤ Gw c u :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (one_le_A u))

theorem A_sq_mul_le_Gw (u : OccurrenceGraph.Site c.banks) {v : OccurrenceGraph.Site c.banks}
    (h : v ∈ nbr c u) : A c u ^ 2 * A c v ^ 2 ≤ Gw c u :=
  Nat.mul_le_mul_left _ (sq_le_S2 h)

theorem A_sq_le_Gw (u : OccurrenceGraph.Site c.banks) : A c u ^ 2 ≤ Gw c u :=
  Nat.le_mul_of_pos_right _ (one_le_S2 u)

theorem one_le_Gw (u : OccurrenceGraph.Site c.banks) : 1 ≤ Gw c u :=
  (one_le_S2 u).trans (S2_le_Gw u)

theorem A_mul_S2_le_Gw (u : OccurrenceGraph.Site c.banks) : A c u * S2 c u ≤ Gw c u := by
  unfold Gw
  exact Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (one_le_A u))

/-- The six-tuple of old sites `(v, u, w₂, w₃, w₄, w₅)`. -/
def place (u v w2 w3 w4 w5 : OccurrenceGraph.Site c.banks) : Counting.Role → OccurrenceGraph.Site c.banks :=
  ![v, u, w2, w3, w4, w5]

/-- The data of a placement: a host, a neighbor, two neighbors of each. -/
abbrev PlaceData (c : ActiveChain) :=
  Σ u : OccurrenceGraph.Site c.banks, Σ v : {v // v ∈ nbr c u},
    ({x // x ∈ nbr c v.1} × {x // x ∈ nbr c v.1}) × ({x // x ∈ nbr c u} × {x // x ∈ nbr c u})

theorem place_valid (z : PlaceData c) :
    Counting.Valid (oldSt c).neighbors
      (place z.1 z.2.1.1 z.2.2.1.1.1 z.2.2.1.2.1 z.2.2.2.1.1 z.2.2.2.2.1) := by
  intro i
  fin_cases i
  · exact nbr_symm z.2.1.2
  · exact z.2.2.1.1.2
  · exact z.2.2.1.2.2
  · exact z.2.2.2.1.2
  · exact z.2.2.2.2.2

/-- **The placement count from below**: `Σ_u A(u)^2 Σ_{v ∈ N[u]} A(v)^2 ≤
#placements`. -/
theorem sum_Gw_le_card :
    ∑ u, Gw c u ≤ Fintype.card (WireLayout.Placement (oldSt c)) := by
  let f : PlaceData c → WireLayout.Placement (oldSt c) := fun z =>
    ⟨place z.1 z.2.1.1 z.2.2.1.1.1 z.2.2.1.2.1 z.2.2.2.1.1 z.2.2.2.2.1, place_valid z⟩
  have hf : Function.Injective f := by
    rintro ⟨u, ⟨v, hv⟩, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨⟨d, hd⟩, ⟨e, he⟩⟩⟩
      ⟨u', ⟨v', hv'⟩, ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, ⟨⟨d', hd'⟩, ⟨e', he'⟩⟩⟩ h
    have h' := congrArg Subtype.val h
    simp only [f, place] at h'
    have e0 := congrFun h' 0
    have e1 := congrFun h' 1
    have e2 := congrFun h' 2
    have e3 := congrFun h' 3
    have e4 := congrFun h' 4
    have e5 := congrFun h' 5
    simp only [Matrix.cons_val] at e0 e1 e2 e3 e4 e5
    subst e0 e1 e2 e3 e4 e5
    rfl
  have := Fintype.card_le_of_injective f hf
  refine le_trans (le_of_eq ?_) this
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.card_sigma, Gw, S2, Finset.mul_sum]
  rw [← Finset.sum_coe_sort (nbr c u)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Fintype.card_prod, Fintype.card_coe]
  ring

end Placements

end

end DepthReduction.Manuscript.Merge.Count
