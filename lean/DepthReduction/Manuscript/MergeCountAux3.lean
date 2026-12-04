module

public import DepthReduction.Manuscript.MergeCountAux2

/-! # Monomial count of one merge pass: inner factors and copies (helper for `lem:count`)

Helper for `Manuscript.MergeCount` (arXiv v1, counting.tex,
`lem:count`, "Monomial count", and the copies of invariant (a))

* `litSrc`: the monomial `M_1` of a non-native inner factor; the factors
  of `h'_S` with a given source are `O_k(1)` (`sum_hPrime_le`), and their
  sources are adjacent to `M_2` (`src_mem_adjSet`).
* `length_Φ_le`: the shift `Φ` of `U_F` on a `κ_1(M_1)` wire has
  `≤ B^9 A(M_1)` monomials (the inner factors of the adjacent `M_2` reading
  that wire).
* `receivers_outer1_le`, `receivers_lab_le`: the copies of a `κ_1(M_1)`
  wire, `≤ #{M_2 adjacent} + 4k`; of a label target `t_a`,
  `≤ Σ_{M_1 ∋ a} (#{M_2 adjacent to M_1} + 4k)` (the receivers of
  `Manuscript.MergeChain`, through `Width.goodSet`).
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge.Count

open Circuit Bank Pair PairData Width

noncomputable section

/-! ## Sources of inner factors -/

section Src

variable {P : PairData}

/-- The monomial `M_1` read by a non-native inner factor. -/
def litSrc : Lit P → Option P.T1
  | .pair i1 _ _ => some i1
  | .edge i1 _ _ _ _ => some i1
  | _ => none

theorem sum_flatMap_map {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem odd_mult_mem_adjSet {i2 : P.T2} {S : CatalystSplitting.Subsets (P.k2 i2)} {i1 : P.T1}
    {T : CatalystSplitting.Subsets (P.k1 i1)} (h : Odd (P.mult i2 S i1 T)) : i1 ∈ adjSet P i2 := by
  have hne : ((S.1 ×ˢ T.1).filter fun pq => P.side (P.wire2 i2 pq.1) = .y1 ∧
      P.wire2 i2 pq.1 = P.wire1 i1 pq.2).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    simp only [mult, he, Finset.card_empty] at h; exact absurd h (by decide)
  obtain ⟨pq, hpq⟩ := hne
  have h' := (Finset.mem_filter.mp hpq).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pq.1, pq.2, h'.1, h'.2⟩

/-- The source of a factor of `h'_S` is adjacent to `M_2`. -/
theorem src_mem_adjSet {i2 : P.T2} {S : CatalystSplitting.Subsets (P.k2 i2)} {l : Lit P}
    (hl : l ∈ P.hPrime i2 S) {i1 : P.T1} (hs : litSrc l = some i1) : i1 ∈ adjSet P i2 := by
  rw [PairData.hPrime] at hl
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and] at hl
  rcases hl with (⟨a, _, hl⟩ | ⟨a, _, rfl⟩) | ⟨x, hx, hl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [litSrc] at hs
  · simp [litSrc] at hs
  · rcases hl with ⟨u, _, rfl⟩ | ⟨e, _, p, _, rfl⟩
    · simp only [litSrc, Option.some.injEq] at hs; subst hs; exact odd_mult_mem_adjSet hx
    · simp only [litSrc, Option.some.injEq] at hs; subst hs; exact odd_mult_mem_adjSet hx

/-- **Sums over `h'_S`**: native factors weigh `≤ B0`, a factor with source
`M_1` weighs `≤ h(M_1)`. -/
theorem sum_hPrime_le {k : ℕ} (hk1 : ∀ i, P.k1 i ≤ k) (i2 : P.T2) (hk2 : P.k2 i2 ≤ k)
    (S : CatalystSplitting.Subsets (P.k2 i2)) (g : Lit P → ℕ) (B0 : ℕ) (h : P.T1 → ℕ)
    (hnat : ∀ l, litSrc l = none → g l ≤ B0) (hsrc : ∀ l i1, litSrc l = some i1 → g l ≤ h i1) :
    ((P.hPrime i2 S).map g).sum ≤
      3 * k * B0 + 2 ^ k * (2 ^ k + 4 ^ k * k) * ∑ i1 ∈ adjSet P i2, h i1 := by
  rw [PairData.hPrime]
  simp only [List.map_append, List.sum_append]
  calc _ ≤ 2 * k * B0 + k * B0 + 2 ^ k * (2 ^ k + 4 ^ k * k) * ∑ i1 ∈ adjSet P i2, h i1 :=
        Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    _ = _ := by ring
  · rw [sum_flatMap_map]
    refine (sum_map_le _ _ (fun _ => 2 * B0) fun a _ => ?_).trans ?_
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have := hnat (Lit.beta1 a.1) rfl
      have := hnat (Lit.erase a) rfl
      omega
    · rw [List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_toList]
      have := (card_odd_s1_le i2 S).trans hk2
      nlinarith
  · rw [List.map_map]
    refine (sum_map_le _ _ (fun _ => B0) fun a _ => hnat (Lit.alpha2 a) rfl).trans ?_
    rw [List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_toList]
    exact Nat.mul_le_mul_right _ ((card_odd_s2_le i2 S).trans hk2)
  · rw [sum_flatMap_map, sum_toList_map]
    calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Σ i1 : P.T1, CatalystSplitting.Subsets (P.k1 i1))).filter
          (fun x => Odd (P.mult i2 S x.1 x.2)), (fun i1 => (2 ^ k + 4 ^ k * k) * h i1) x.1 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hb : ∀ l ∈ ((evens (P.k1_pos x.1)).map fun u => Lit.pair x.1 x.2 u) ++
              ((Popout.switchEdges (P.k1_pos x.1) x.2).toList.flatMap fun e =>
                x.2.1.toList.map fun p => Lit.edge x.1 x.2 e.1 e.2 p), g l ≤ h x.1 := by
            intro l hl
            apply hsrc l x.1
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList] at hl
            rcases hl with ⟨u, _, rfl⟩ | ⟨e, _, p, _, rfl⟩ <;> rfl
          refine (sum_map_le _ _ (fun _ => h x.1) hb).trans ?_
          rw [List.map_const', List.sum_replicate, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ?_
          simp only [List.length_append, List.length_map]
          have := length_evens_le (P.k1_pos x.1) (hk1 x.1)
          have := length_flatMap_le (Popout.switchEdges (P.k1_pos x.1) x.2).toList
            (fun e => x.2.1.toList.map fun p => Lit.edge x.1 x.2 e.1 e.2 p) k (fun _ _ => by
              simp only [List.length_map, Finset.length_toList]
              exact (Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans (hk1 x.1)))
          have := card_switchEdges_le (P.k1_pos x.1) (hk1 x.1) x.2
          rw [Finset.length_toList] at *
          nlinarith
      _ ≤ 2 ^ k * ∑ i1 ∈ adjSet P i2, (fun i1 => (2 ^ k + 4 ^ k * k) * h i1) i1 := by
          refine sum_sigma_fst_le (F := fun i1 : P.T1 => CatalystSplitting.Subsets (P.k1 i1)) _
            (adjSet P i2) (fun _ => Finset.univ) (fun x hx => ⟨?_, Finset.mem_univ _⟩)
            (fun i1 => (2 ^ k + 4 ^ k * k) * h i1) (2 ^ k) (fun i _ => ?_)
          · exact odd_mult_mem_adjSet (Finset.mem_filter.mp hx).2
          · rw [Finset.card_univ]
            exact (card_subsets_le _).trans (Nat.pow_le_pow_right (by norm_num) (hk1 i))
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]

end Src

/-! ## Reading the slots of a factor -/

section Slots

variable {P : PairData}

theorem labelLit1_ne_outer1 (i : P.T1) (p) (i' : P.T1) (w) : P.labelLit1 i p ≠ .outer1 i' w := by
  unfold labelLit1; split <;> simp

theorem labelLit1_eq_lab {i : P.T1} {p} {a : {a : P.Y // P.side a = .y0}}
    (h : P.labelLit1 i p = .lab a) : P.wire1 i p = a.1 := by
  unfold labelLit1 at h
  split at h
  · simp only [PairWire.lab.injEq] at h; rw [← h]
  · simp at h

theorem slot_wire_outer1 {l : Lit P} {q : Fin l.t} {i : P.T1} {w}
    (h : (l.slots q).wire = .outer1 i w) : litSrc l = some i := by
  cases l with
  | beta1 a => simp [Lit.slots, Slot.wire] at h
  | erase a => simp [Lit.slots, Slot.wire] at h
  | alpha2 a => simp [Lit.slots, Slot.wire] at h
  | pair i1 T u =>
    simp only [Lit.t] at q
    fin_cases q <;> simp [Lit.slots, Slot.wire, k1coord] at h <;> simp [litSrc, h.1]
  | edge i1 T u v p =>
    simp only [Lit.t] at q
    fin_cases q
    · simp [Lit.slots, Slot.wire, k1coord] at h; simp [litSrc, h.1]
    · simp [Lit.slots, Slot.wire, k1coord] at h; simp [litSrc, h.1]
    · simp only [Lit.slots, Slot.wire] at h
      exact absurd h (labelLit1_ne_outer1 _ _ _ _)

theorem slot_recWire_outer1 {l : Lit P} {q : Fin l.t} {i : P.T1} {w}
    (h : (l.slots q).recWire = some (.outer1 i w)) : litSrc l = some i := by
  apply slot_wire_outer1 (q := q) (w := w)
  revert h
  generalize l.slots q = s
  cases s <;> simp [Slot.recWire, Slot.wire]

theorem slot_wire_lab {l : Lit P} {q : Fin l.t} {a : {a : P.Y // P.side a = .y0}}
    (h : (l.slots q).wire = .lab a) : ∃ i1, litSrc l = some i1 ∧ ∃ p, P.wire1 i1 p = a.1 := by
  cases l with
  | beta1 a => simp [Lit.slots, Slot.wire] at h
  | erase a => simp [Lit.slots, Slot.wire] at h
  | alpha2 a => simp [Lit.slots, Slot.wire] at h
  | pair i1 T u =>
    simp only [Lit.t] at q
    fin_cases q <;> simp [Lit.slots, Slot.wire, k1coord] at h
  | edge i1 T u v p =>
    simp only [Lit.t] at q
    fin_cases q
    · simp [Lit.slots, Slot.wire, k1coord] at h
    · simp [Lit.slots, Slot.wire, k1coord] at h
    · simp only [Lit.slots, Slot.wire] at h
      exact ⟨i1, rfl, p, labelLit1_eq_lab h⟩

end Slots

/-! ## The shift `Φ` -/

section Phi

variable {c : ActiveChain}

/-- The monomials `M_2` of pair `K` adjacent to `M_1`. -/
def adjOf (K : ℕ) (i1 : (pairData c K).T1) : Finset (pairData c K).T2 :=
  Finset.univ.filter fun i2 => i1 ∈ adjSet (pairData c K) i2

theorem card_adjOf_le (K : ℕ) (i1 : (pairData c K).T1) : (adjOf K i1).card ≤ A c (site1 K i1) := by
  rw [← Finset.card_image_of_injective _ (site2_injective K)]
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hv
  exact mem_nbr_of_forward (forward_of_adj K (Finset.mem_filter.mp hi2).2)

theorem litOf_mem (P : PairData) (x : P.InnerIdx) : P.litOf x ∈ P.hPrime x.1 x.2.1 :=
  List.get_mem _ _

/-- `|Φ(w)| ≤ B^9 A(M_1)` for a wire `w` of `κ_1(M_1)`. -/
theorem length_Φ_le_gen (P : PairData) {k : ℕ} (hk1 : ∀ i, P.k1 i ≤ k) (hk2 : ∀ i, P.k2 i ≤ k)
    (i : P.T1) (w : CatalystSplitting.Reg (P.k1 i)) :
    (P.Φ (.outer1 i w)).length ≤
      B k ^ 9 * (Finset.univ.filter fun i2 => i ∈ adjSet P i2).card := by
  -- the indicator of an inner factor reading `w` as a record
  let ind : Lit P → ℕ := fun l => if ∃ q, (l.slots q).recWire = some (.outer1 i w) then 1 else 0
  have hind : ∀ i2 S, ((P.hPrime i2 S).map ind).sum ≤
      2 ^ k * (2 ^ k + 4 ^ k * k) * (if i ∈ adjSet P i2 then 1 else 0) := by
    intro i2 S
    refine (sum_hPrime_le hk1 i2 (hk2 i2) S ind 0 (fun i1 => if i1 = i then 1 else 0)
      (fun l hl => ?_) (fun l i1 hl => ?_)).trans ?_
    · simp only [ind]
      split_ifs with h
      · obtain ⟨q, hq⟩ := h; rw [slot_recWire_outer1 hq] at hl; cases hl
      · exact le_rfl
    · simp only [ind]
      split_ifs with h h'
      · exact le_rfl
      · obtain ⟨q, hq⟩ := h; rw [slot_recWire_outer1 hq] at hl; cases hl; exact absurd rfl h'
      · exact Nat.zero_le _
      · exact le_rfl
    · rw [mul_zero, zero_add, Finset.sum_ite_eq']
  unfold Φ
  rw [length_sum_map, sum_toList_map]
  have hdq : ∀ z : P.SlotIdx, (dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1)).length ≤ 1024 :=
    fun z => (length_edgePoly_le _ _).trans ((card_zmod_sq_le (K := 5) (by
      have := lit_t_le P (P.litOf z.1); simp only [tOf]; omega)).trans (by norm_num))
  calc _ ≤ ∑ z ∈ (Finset.univ : Finset P.SlotIdx).filter (fun z => z.2.2.succ.succ ∈ z.2.1.1 ∧
          ((P.litOf z.1).slots z.2.2).recWire = some (.outer1 i w)),
          (fun x : P.InnerIdx => 1024 * ind (P.litOf x)) z.1 := by
        refine Finset.sum_le_sum fun z hz => ?_
        have := (Finset.mem_filter.mp hz).2.2
        have hc : ∃ q, ((P.litOf z.1).slots q).recWire = some (.outer1 i w) := ⟨z.2.2, this⟩
        simp only [ind, hc, ↓reduceIte, mul_one]
        exact hdq z
    _ ≤ 96 * ∑ x ∈ (Finset.univ : Finset P.InnerIdx), 1024 * ind (P.litOf x) := by
        refine sum_sigma_fst_le (F := fun x : P.InnerIdx =>
          CatalystSplitting.Subsets (P.tOf x + 2) × Fin (P.tOf x))
          ((Finset.univ : Finset P.SlotIdx).filter (fun z => z.2.2.succ.succ ∈ z.2.1.1 ∧
            ((P.litOf z.1).slots z.2.2).recWire = some (.outer1 i w))) Finset.univ
          (fun _ => Finset.univ) (fun x _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          (fun x : P.InnerIdx => 1024 * ind (P.litOf x)) 96 (fun x _ => ?_)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        have ht : P.tOf x ≤ 3 := lit_t_le P _
        have := (card_subsets_le (P.tOf x + 2)).trans
          (Nat.pow_le_pow_right (by norm_num) (show P.tOf x + 2 ≤ 5 by omega))
        calc _ ≤ 2 ^ 5 * 3 := Nat.mul_le_mul this ht
          _ = 96 := by norm_num
    _ = 96 * 1024 * ∑ i2 : P.T2, ∑ S : CatalystSplitting.Subsets (P.k2 i2), ∑ _τ : P.Tau i2 S,
          ((P.hPrime i2 S).map ind).sum := by
        have hsum : ∑ x : P.InnerIdx, ind (P.litOf x) = ∑ i2 : P.T2,
            ∑ S : CatalystSplitting.Subsets (P.k2 i2), ∑ _τ : P.Tau i2 S,
            ((P.hPrime i2 S).map ind).sum := by
          simp only [InnerIdx, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun S _ =>
            Finset.sum_congr rfl fun τ _ => ?_
          simp only [litOf, List.get_eq_getElem]
          exact Fin.sum_univ_fun_getElem _ ind
        rw [← Finset.mul_sum, hsum]; ring
    _ ≤ 96 * 1024 * ∑ i2 : P.T2, ∑ S : CatalystSplitting.Subsets (P.k2 i2), ∑ _τ : P.Tau i2 S,
          2 ^ k * (2 ^ k + 4 ^ k * k) * (if i ∈ adjSet P i2 then 1 else 0) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i2 _ => Finset.sum_le_sum fun S _ =>
          Finset.sum_le_sum fun τ _ => hind i2 S)
    _ ≤ 96 * 1024 * ∑ i2 : P.T2, 2 ^ k * (2 ^ k * (2 ^ k * (2 ^ k + 4 ^ k * k))) *
          (if i ∈ adjSet P i2 then 1 else 0) := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i2 _ => ?_)
        calc _ ≤ ∑ _S : CatalystSplitting.Subsets (P.k2 i2), 2 ^ k *
              (2 ^ k * (2 ^ k + 4 ^ k * k) * (if i ∈ adjSet P i2 then 1 else 0)) :=
              Finset.sum_le_sum fun S _ => by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
                exact Nat.mul_le_mul_right _ ((card_tau_le i2 (hk2 i2) S))
          _ ≤ 2 ^ k * (2 ^ k * (2 ^ k * (2 ^ k + 4 ^ k * k) *
              (if i ∈ adjSet P i2 then 1 else 0))) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
              exact Nat.mul_le_mul_right _ ((card_subsets_le _).trans
                (Nat.pow_le_pow_right (by norm_num) (hk2 i2)))
          _ = _ := by ring
    _ = 96 * 1024 * (2 ^ k * (2 ^ k * (2 ^ k * (2 ^ k + 4 ^ k * k)))) *
          (Finset.univ.filter fun i2 => i ∈ adjSet P i2).card := by
        rw [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]; ring
    _ ≤ B k ^ 9 * (Finset.univ.filter fun i2 => i ∈ adjSet P i2).card := by
        refine Nat.mul_le_mul_right _ ?_
        have h2 := two_pow_le_B k
        have h4 := four_pow_le_B k
        have hkB := k_le_B k
        have hB := B_ge k
        have e1 : 96 * 1024 ≤ B k ^ 2 := by nlinarith
        have e2 : 2 ^ k + 4 ^ k * k ≤ B k ^ 4 := by
          have := Nat.mul_le_mul h4 hkB
          have := quad_bound (b := B k) (by omega)
          have : B k ^ 2 * B k = B k * B k ^ 2 := by ring
          nlinarith
        calc 96 * 1024 * (2 ^ k * (2 ^ k * (2 ^ k * (2 ^ k + 4 ^ k * k))))
            ≤ B k ^ 2 * (B k * (B k * (B k * B k ^ 4))) :=
              Nat.mul_le_mul e1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h2 (Nat.mul_le_mul h2 e2)))
          _ = B k ^ 9 := by ring

/-- `|Φ(w)| ≤ B^9 A(M_1)` for a wire `w` of `κ_1(M_1)`. -/
theorem length_Φ_le {k : ℕ} (hk : DegreeLE c k) (K : ℕ) (i : (pairData c K).T1) (w) :
    ((pairData c K).Φ (.outer1 i w)).length ≤ B k ^ 9 * A c (site1 K i) :=
  (length_Φ_le_gen _ (k1_le hk K) (k2_le hk K) i w).trans
    (Nat.mul_le_mul_left _ (card_adjOf_le K i))

end Phi

/-! ## The copies of a record wire -/

section Copies

variable {c : ActiveChain}

theorem length_le_of_subset {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) {F : Finset α}
    (h : ∀ d ∈ l, d ∈ F) : l.length ≤ F.card := by
  rw [← List.toFinset_card_of_nodup hl]
  exact Finset.card_le_card fun d hd => h d (List.mem_toFinset.mp hd)

theorem inRecv_of_src {J : Fin (nPairs c)} {x : (pairData c J).InnerIdx} {i1}
    (h : litSrc ((pairData c J).litOf x) = some i1) :
    inRecv c J x = .edge (mono1 c J i1) (mono2 c J x.1) := by
  unfold inRecv
  revert h
  generalize (pairData c J).litOf x = l
  cases l <;> simp [litSrc]
  all_goals (intro h; subst h; rfl)

/-- The receivers of a wire of `κ_1(M_1)`: the edges `(M_1, M_2)` of the
adjacent `M_2` and the terminal targets of the wires of `M_1`. -/
theorem receivers_outer1_le {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c))
    (i : (pairData c J).T1) (w) :
    (receivers c ⟨J, ⟨.outer1 i w, rfl⟩⟩).length ≤ (adjOf J i).card + 4 * k := by
  classical
  let F : Finset (Receiver c) := (adjOf J i).image (fun i2 => .edge (mono1 c J i) (mono2 c J i2)) ∪
    (Finset.univ : Finset (Ret × Fin ((pairData c J).k1 i))).image
      (fun z => .retM z.1 J ((pairData c J).wire1 i z.2).1 (mono1 c J i))
  refine (length_le_of_subset (receivers_nodup _) (F := F) fun d hd => ?_).trans ?_
  · have hg := mem_goodSet_of_receivers hd
    unfold goodSet goodInner goodRet2 goodLabel goodEdge goodRet1 goodRetLab at hg
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      Sigma.mk.inj_iff, Finset.mem_sigma, Finset.mem_product] at hg
    rcases hg with ((((⟨⟨K, x, q⟩, ⟨rfl, hw⟩, rfl⟩ | ⟨⟨K, i', S, j, r, p⟩, ⟨rfl, hw⟩, rfl⟩) |
      ⟨⟨K, i', S, j, p⟩, ⟨rfl, hw⟩, rfl⟩) | ⟨⟨K, i', S, j, v⟩, _, ⟨rfl, hw⟩, rfl⟩) |
      ⟨⟨K, i', T, j, r, p⟩, ⟨rfl, hw⟩, rfl⟩) | ⟨⟨K, i', q, r, p⟩, ⟨rfl, hw⟩, rfl⟩
    · have hw := eq_of_heq hw
      have hs := slot_wire_outer1 hw
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.1, ?_, (inRecv_of_src hs).symm⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        src_mem_adjSet (litOf_mem (pairData c K) x) hs⟩
    · simp at hw
    · simp at hw
    · simp at hw
    · have hw := eq_of_heq hw
      simp only [PairWire.outer1.injEq] at hw
      obtain ⟨rfl, -⟩ := hw
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r, p), Finset.mem_univ _, rfl⟩)
    · exact absurd (eq_of_heq hw) (labelLit1_ne_outer1 _ _ _ _)
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
      (Finset.card_image_le.trans ?_))
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_ret]
    exact Nat.mul_le_mul_left _ (k1_le hk J i)

/-- The receivers of a label target `t_a`: the edges `(M_1, M_2)` of the
`M_1 ∋ a` and their adjacent `M_2`, and the terminal targets of the wires of
the `M_1 ∋ a`. -/
theorem receivers_lab_le {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c))
    (a : {a : (pairData c J).Y // (pairData c J).side a = .y0}) :
    (receivers c ⟨J, ⟨.lab a, rfl⟩⟩).length ≤
      ∑ i1 ∈ has1 (pairData c J) a.1, ((adjOf J i1).card + 4 * k) := by
  classical
  let F : (pairData c J).T1 → Finset (Receiver c) := fun i =>
    (adjOf J i).image (fun i2 => .edge (mono1 c J i) (mono2 c J i2)) ∪
    (Finset.univ : Finset (Ret × Fin ((pairData c J).k1 i))).image
      (fun z => .retM z.1 J ((pairData c J).wire1 i z.2).1 (mono1 c J i))
  refine (length_le_of_subset (receivers_nodup _) (F := (has1 (pairData c J) a.1).biUnion F)
    fun d hd => ?_).trans ?_
  · have hg := mem_goodSet_of_receivers hd
    unfold goodSet goodInner goodRet2 goodLabel goodEdge goodRet1 goodRetLab at hg
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      Sigma.mk.inj_iff, Finset.mem_sigma, Finset.mem_product] at hg
    rcases hg with ((((⟨⟨K, x, q⟩, ⟨rfl, hw⟩, rfl⟩ | ⟨⟨K, i', S, j, r, p⟩, ⟨rfl, hw⟩, rfl⟩) |
      ⟨⟨K, i', S, j, p⟩, ⟨rfl, hw⟩, rfl⟩) | ⟨⟨K, i', S, j, v⟩, _, ⟨rfl, hw⟩, rfl⟩) |
      ⟨⟨K, i', T, j, r, p⟩, ⟨rfl, hw⟩, rfl⟩) | ⟨⟨K, i', q, r, p⟩, ⟨rfl, hw⟩, rfl⟩
    · have hw := eq_of_heq hw
      obtain ⟨i1, hs, p, hp⟩ := slot_wire_lab hw
      refine Finset.mem_biUnion.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp⟩, ?_⟩
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.1, ?_, (inRecv_of_src hs).symm⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        src_mem_adjSet (litOf_mem (pairData c K) x) hs⟩
    · simp at hw
    · simp at hw
    · simp at hw
    · simp at hw
    · have hq := labelLit1_eq_lab (eq_of_heq hw)
      refine Finset.mem_biUnion.mpr ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq⟩, ?_⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r, p), Finset.mem_univ _, rfl⟩)
  · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i1 _ => ?_)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
      (Finset.card_image_le.trans ?_))
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_ret]
    exact Nat.mul_le_mul_left _ (k1_le hk J i1)

end Copies

end

end DepthReduction.Manuscript.Merge.Count
