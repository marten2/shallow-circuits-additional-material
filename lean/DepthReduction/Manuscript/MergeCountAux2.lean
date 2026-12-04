module

public import DepthReduction.Manuscript.MergeCountAux1

/-! # Monomial count of one merge pass: the frame polynomials (helper for `lem:count`)

Helper for `Manuscript.MergeCount` (arXiv v1, counting.tex,
`lem:count`, "Monomial count")
section 12.

Length bounds for the frame polynomials of one pair, with the constant
`B k = 2^{max k 10}` (`k ≤ B`, `2^k ≤ B`, `4^k ≤ B^2`):

* `cnt_mInR_le`, `cnt_posShiftR_le`, `cnt_δaR_le`, `cnt_xshR_le`: the inner
  shifts, `O(|h'_S|)`;
* `hPrime_le_A`: `|h'_S| ≤ B^5 · A(M_2)` (the adjacent `M_1`, `lem:count`
  inner-catalyst budget);
* `cnt_m2R_le`: `m_S` of `κ_2(M_2)` has `≤ B^18 A(M_2)^2` monomials;
* `cnt_m2AtR_le`: `m_2^{(W)}(a)` has `≤ B^20 Σ_{M_2 ∋ a} A(M_2)^2` monomials;
* `cnt_m1AtR_le`, `cnt_m1AtRM_le`: `m_1^{(W)}(a)` has `≤ B^6 #{M_1 ∋ a}` monomials.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge.Count

open Circuit Bank Pair PairData Width

noncomputable section

/-! ## The base constant -/

section Base

/-- The base constant `B k = 2^{max k 10}` of the counts. -/
def B (k : ℕ) : ℕ := 2 ^ (max k 10)

theorem two_pow_le_B (k : ℕ) : 2 ^ k ≤ B k := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)

theorem k_le_B (k : ℕ) : k ≤ B k := (Nat.lt_two_pow_self).le.trans (two_pow_le_B k)

theorem four_pow_le_B (k : ℕ) : 4 ^ k ≤ B k ^ 2 := by
  rw [show (4 : ℕ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  exact Nat.pow_le_pow_left (two_pow_le_B k) 2

theorem le_B_of_le {n k : ℕ} (h : n ≤ 1024) : n ≤ B k :=
  h.trans (show 2 ^ 10 ≤ 2 ^ (max k 10) from Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

theorem one_le_B (k : ℕ) : 1 ≤ B k := le_B_of_le (by norm_num)

theorem B_ge (k : ℕ) : 1024 ≤ B k := le_B_of_le le_rfl

theorem B_pos (k : ℕ) : 0 < B k := one_le_B k

theorem B_pow_mono (k : ℕ) {m n : ℕ} (h : m ≤ n) : B k ^ m ≤ B k ^ n :=
  Nat.pow_le_pow_right (B_pos k) h

theorem le_mul_pow {b c : ℕ} (m : ℕ) (hc : c ≤ b) : c * b ^ m ≤ b ^ (m + 1) := by
  rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hc

theorem cube_bound {b : ℕ} (hb : 4 ≤ b) : 3 * b + b * (b + b ^ 2 * b) ≤ b ^ 5 := by
  have e : 3 * b + b * (b + b ^ 2 * b) = 3 * b ^ 1 + b ^ 2 + b ^ 4 := by ring
  have f1 : 3 * b ^ 1 ≤ b ^ 2 := le_mul_pow 1 (by omega)
  have f2 : 2 * b ^ 2 ≤ b ^ 3 := le_mul_pow 2 (by omega)
  have f3 : 1 * b ^ 3 ≤ b ^ 4 := le_mul_pow 3 (by omega)
  have f4 : 2 * b ^ 4 ≤ b ^ 5 := le_mul_pow 4 (by omega)
  omega

theorem quad_bound {b : ℕ} (hb : 2 ≤ b) : b ^ 2 + b * b ^ 2 ≤ b ^ 4 := by
  have e : b ^ 2 + b * b ^ 2 = b ^ 2 + b ^ 3 := by ring
  have f2 : 1 * b ^ 2 ≤ b ^ 3 := le_mul_pow 2 (by omega)
  have f3 : 2 * b ^ 3 ≤ b ^ 4 := le_mul_pow 3 (by omega)
  omega

end Base

/-! ## Generic length lemmas -/

section Lengths

theorem length_sum_map {α ι : Type*} (l : List ι) (f : ι → Poly α) :
    (sum (l.map f)).length = (l.map fun i => (f i).length).sum := by
  rw [← cntW_one_eq_length, cntW_sum_map]
  simp only [cntW_one_eq_length]

theorem length_edgePoly_le {R W : Type} [Fintype R] [DecidableEq R] (π : Finset (R × R))
    (z : R → W) : (edgePoly π z).length ≤ Fintype.card R * Fintype.card R := by
  simp only [edgePoly, quadPoly, List.length_map, Finset.length_toList]
  exact (Finset.card_le_univ _).trans (by rw [Fintype.card_prod])

theorem card_zmod_sq_le {k K : ℕ} (h : k ≤ K) :
    Fintype.card (ZMod (2 ^ k)) * Fintype.card (ZMod (2 ^ k)) ≤ 4 ^ K := by
  rw [ZMod.card, ← pow_two, ← pow_mul, show (4 : ℕ) ^ K = 2 ^ (2 * K) by
    rw [pow_mul]; norm_num]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A sum over a set of indexed pairs, bounded through the first index. -/
theorem sum_sigma_fst_le {ι : Type*} {F : ι → Type*} (s : Finset (Σ i, F i)) (I : Finset ι)
    (t : ∀ i, Finset (F i)) (hs : ∀ x ∈ s, x.1 ∈ I ∧ x.2 ∈ t x.1) (g : ι → ℕ) (M : ℕ)
    (hM : ∀ i ∈ I, (t i).card ≤ M) : ∑ x ∈ s, g x.1 ≤ M * ∑ i ∈ I, g i := by
  calc ∑ x ∈ s, g x.1 ≤ ∑ x ∈ I.sigma t, g x.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_sigma.mpr (hs x hx))
          (fun _ _ _ => Nat.zero_le _)
    _ = ∑ i ∈ I, (t i).card * g i := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
    _ ≤ ∑ i ∈ I, M * g i := Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hM i hi)
    _ = _ := by rw [Finset.mul_sum]

end Lengths

/-! ## One pair -/

section Pair

variable (P : PairData)

theorem length_mIn_le (x : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf x + 2)) :
    (P.mIn x Sin).length ≤ 4096 := by
  have ht : P.tOf x ≤ 3 := lit_t_le P _
  have hR : Fintype.card (ZMod (2 ^ (P.tOf x + 2))) * Fintype.card (ZMod (2 ^ (P.tOf x + 2))) ≤
      1024 := (card_zmod_sq_le (K := 5) (by omega)).trans (by norm_num)
  have h1 := (length_edgePoly_le (W := PairWire P) ((P.catIn x Sin).matchEdges (P.catIn x Sin).B)
    (P.kinCoord x Sin)).trans hR
  have h2 := (length_edgePoly_le (dqEdges (P.catIn x Sin)) (P.kinCoord x Sin)).trans hR
  have h3 : (P.litPos x Sin).length ≤ 3 := by
    unfold litPos
    rw [Finset.length_toList]
    exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact ht)
  unfold mIn
  simp only [List.length_append, length_mul, parityPoly]
  have h3' : (List.map (fun q => ((P.litOf x).slots q).wire) (P.litPos x Sin)).length ≤ 3 :=
    (List.length_map _).trans_le h3
  unfold q0R dqR at *
  have h3'' : (List.map (fun w => [w]) (List.map (fun q => ((P.litOf x).slots q).wire)
      (P.litPos x Sin))).length ≤ 3 := (List.length_map _).trans_le h3'
  have := Nat.add_le_add h1 (Nat.mul_le_mul h3'' h2)
  omega

theorem length_m1_le {k : ℕ} (i : P.T1) (hk : P.k1 i ≤ k) (T : CatalystSplitting.Subsets (P.k1 i)) :
    (P.m1 i T).length ≤ 4 ^ k + k * 4 ^ k := by
  have hR := card_zmod_sq_le hk
  have h1 := (length_edgePoly_le (W := PairWire P) ((P.catK1 i T).matchEdges (P.catK1 i T).B)
    (P.k1coord i T)).trans hR
  have h2 := (length_edgePoly_le (dqEdges (P.catK1 i T)) (P.k1coord i T)).trans hR
  have h3 : T.1.card ≤ k := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hk)
  unfold m1
  rw [List.length_append, length_mul, parityPoly, List.length_map, List.length_map,
    Finset.length_toList]
  unfold q0R dqR at *
  nlinarith

/-- The monomials of `D_1` containing `a`. -/
def has1 (a : P.Y) : Finset P.T1 := Finset.univ.filter fun i => ∃ p, P.wire1 i p = a

/-- The monomials of `D_2` containing `a`. -/
def has2 (a : P.Y) : Finset P.T2 := Finset.univ.filter fun i => ∃ p, P.wire2 i p = a

theorem length_m1At_le {k : ℕ} (hk : ∀ i, P.k1 i ≤ k) (a : P.Y) :
    (P.m1At a).length ≤ B k ^ 6 * (has1 P a).card := by
  unfold m1At
  rw [length_sum_map, sum_toList_map]
  have hc : 4 ^ k + k * 4 ^ k ≤ B k ^ 4 := by
    have h4 := four_pow_le_B k; have hk' := k_le_B k; have hb := B_ge k
    have e1 : k * 4 ^ k ≤ B k * B k ^ 2 := Nat.mul_le_mul hk' h4
    have e2 : B k ^ 2 + B k * B k ^ 2 ≤ B k ^ 4 := quad_bound (by omega)
    omega
  calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Σ i : P.T1, CatalystSplitting.Subsets (P.k1 i) ×
          Fin (P.k1 i))).filter (fun x => x.2.2 ∈ x.2.1.1 ∧ P.wire1 x.1 x.2.2 = a),
          (fun _ => B k ^ 4) x.1 :=
        Finset.sum_le_sum fun x _ => (length_m1_le P x.1 (hk x.1) x.2.1).trans hc
    _ ≤ (B k * B k) * ∑ i ∈ has1 P a, (fun _ => B k ^ 4) i := by
        refine sum_sigma_fst_le (F := fun i : P.T1 => CatalystSplitting.Subsets (P.k1 i) ×
          Fin (P.k1 i)) _ (has1 P a) (fun _ => Finset.univ) (fun x hx => ?_) (fun _ => B k ^ 4)
          (B k * B k) (fun i _ => ?_)
        · have := (Finset.mem_filter.mp hx).2
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, this.2⟩, Finset.mem_univ _⟩
        · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          exact Nat.mul_le_mul ((card_subsets_le _).trans ((Nat.pow_le_pow_right (by norm_num)
            (hk i)).trans (two_pow_le_B k))) ((hk i).trans (k_le_B k))
    _ = _ := by simp only [Finset.sum_const, smul_eq_mul]; ring

end Pair

/-! ## The frame polynomials in the pass -/

section Frames

variable {c : ActiveChain} (J : Fin (nPairs c))

theorem cnt_rename_wt1 {α : Type*} (f : α → Sym c) (hf : ∀ a, wt (f a) = 1) (p : Poly α) :
    cnt (rename f p) = p.length := by
  unfold cnt
  rw [cntW_rename, ← cntW_one_eq_length]
  congr 1; funext a; exact hf a

theorem cnt_mInR_le (x : (pairData c J).InnerIdx) (Sin) : cnt (mInR c J x Sin) ≤ 4096 := by
  unfold mInR
  rw [cnt_rename_wt1 _ (wt_recvOr J _)]
  exact length_mIn_le _ x Sin

theorem cnt_posShiftR_le (x : (pairData c J).InnerIdx) (n) {k : ℕ} :
    cnt (posShiftR c J x n) ≤ B k ^ 2 := by
  unfold posShiftR
  unfold cnt; rw [cntW_sum_map, sum_toList_map]
  have ht : (pairData c J).tOf x ≤ 3 := lit_t_le _ _
  calc _ ≤ ∑ _Sin ∈ (Finset.univ : Finset (CatalystSplitting.Subsets ((pairData c J).tOf x + 2))).filter
          (fun Sin => n ∈ Sin.1), 4096 := Finset.sum_le_sum fun Sin _ => cnt_mInR_le J x Sin
    _ ≤ 32 * 4096 := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_univ]
        exact (card_subsets_le _).trans ((Nat.pow_le_pow_right (by norm_num)
          (show (pairData c J).tOf x + 2 ≤ 5 by omega)).trans (by norm_num))
    _ ≤ B k ^ 2 := by have := B_ge k; nlinarith

theorem cnt_δaR_le (x : (pairData c J).TauIdx) {k : ℕ} :
    cnt (δaR c J x) ≤ ((pairData c J).hPrime x.1 x.2.1).length * B k ^ 2 := by
  unfold δaR
  unfold cnt; rw [cntW_sum_map, sum_toList_map]
  refine (Finset.sum_le_sum fun r _ => cnt_posShiftR_le J _ _ (k := k)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem cnt_δbR_le (x : (pairData c J).TauIdx) {k : ℕ} :
    cnt (δbR c J x) ≤ ((pairData c J).hPrime x.1 x.2.1).length * B k ^ 2 := by
  unfold δbR
  unfold cnt; rw [cntW_sum_map, sum_toList_map]
  refine (Finset.sum_le_sum fun r _ => cnt_posShiftR_le J _ _ (k := k)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem cnt_xshR_le {k : ℕ} (i : (pairData c J).T2) (hk : (pairData c J).k2 i ≤ k) (S j) :
    cnt (xshR c J i S j) ≤ B k ^ 3 * ((pairData c J).hPrime i S).length := by
  unfold xshR
  unfold cnt; rw [cntW_sum_map, sum_toList_map]
  refine (Finset.sum_le_sum fun τ _ => (cnt_δaR_le J ⟨i, S, τ⟩ (k := k) :
    _ ≤ ((pairData c J).hPrime i S).length * B k ^ 2)).trans ?_
  dsimp only
  rw [Finset.sum_const, smul_eq_mul]
  have : ((Finset.univ : Finset ((pairData c J).Tau i S)).filter
      fun τ => τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j).card ≤ B k :=
    (Finset.card_filter_le _ _).trans ((Finset.card_univ).le.trans
      ((card_tau_le i hk S).trans (two_pow_le_B k)))
  calc _ ≤ B k * (((pairData c J).hPrime i S).length * B k ^ 2) := Nat.mul_le_mul_right _ this
    _ = _ := by ring

theorem cnt_zshR_le {k : ℕ} (i : (pairData c J).T2) (hk : (pairData c J).k2 i ≤ k) (S j) :
    cnt (zshR c J i S j) ≤ B k ^ 3 * ((pairData c J).hPrime i S).length := by
  unfold zshR
  unfold cnt; rw [cntW_sum_map, sum_toList_map]
  refine (Finset.sum_le_sum fun τ _ => (cnt_δbR_le J ⟨i, S, τ⟩ (k := k) :
    _ ≤ ((pairData c J).hPrime i S).length * B k ^ 2)).trans ?_
  dsimp only
  rw [Finset.sum_const, smul_eq_mul]
  have : ((Finset.univ : Finset ((pairData c J).Tau i S)).filter
      fun τ => τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j).card ≤ B k :=
    (Finset.card_filter_le _ _).trans ((Finset.card_univ).le.trans
      ((card_tau_le i hk S).trans (two_pow_le_B k)))
  calc _ ≤ B k * (((pairData c J).hPrime i S).length * B k ^ 2) := Nat.mul_le_mul_right _ this
    _ = _ := by ring

/-- The adjacent `M_1` of `M_2` are old neighbors. -/
theorem card_adjSet_le_A (i2 : (pairData c J).T2) :
    (adjSet (pairData c J) i2).card ≤ A c (site2 J i2) := by
  rw [← Finset.card_image_of_injective _ (site1_injective J)]
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hv
  exact mem_nbr_of_forward' (forward_of_adj J hi1)

/-- `|h'_S| ≤ B^5 · A(M_2)`. -/
theorem hPrime_le_A {k : ℕ} (hk : DegreeLE c k) (i2 : (pairData c J).T2) (S) :
    ((pairData c J).hPrime i2 S).length ≤ B k ^ 5 * A c (site2 J i2) := by
  have h := hPrime_length_le (k1_le hk J) i2 (k2_le hk J i2) S
  have ha := card_adjSet_le_A J i2
  have hA := one_le_A (c := c) (site2 J i2)
  have h2 := two_pow_le_B k
  have h4 := four_pow_le_B k
  have hkB := k_le_B k
  have hB := B_ge k
  generalize (adjSet (pairData c J) i2).card = n at *
  generalize A c (site2 J i2) = a at *
  generalize B k = b at *
  have e1 : 2 ^ k + 4 ^ k * k ≤ b + b ^ 2 * b := Nat.add_le_add h2 (Nat.mul_le_mul h4 hkB)
  have e2 : n * 2 ^ k * (2 ^ k + 4 ^ k * k) ≤ a * b * (b + b ^ 2 * b) :=
    Nat.mul_le_mul (Nat.mul_le_mul ha h2) e1
  have e3 : 3 * k ≤ 3 * b * a := by
    have := Nat.mul_le_mul hkB hA; rw [mul_one] at this; nlinarith
  have e4 : 3 * b * a + a * b * (b + b ^ 2 * b) ≤ b ^ 5 * a := by
    have := Nat.mul_le_mul_right a (cube_bound (b := b) (by omega))
    have e : 3 * b * a + a * b * (b + b ^ 2 * b) = (3 * b + b * (b + b ^ 2 * b)) * a := by ring
    rw [e]; exact this
  omega

/-- `m_S` of `κ_{2,S}(M_2)` in the pass: `≤ B^18 A(M_2)^2` monomials. -/
theorem cnt_m2R_le {k : ℕ} (hk : DegreeLE c k) (d : Receiver c) (i : (pairData c J).T2) (S) :
    cnt (m2R c J d i S) ≤ B k ^ 18 * A c (site2 J i) ^ 2 := by
  have hk2 := k2_le hk J i
  have hX : ∀ j, cnt (xshR c J i S j) ≤ B k ^ 8 * A c (site2 J i) := fun j =>
    (cnt_xshR_le J i hk2 S j).trans ((Nat.mul_le_mul_left _ (hPrime_le_A J hk i S)).trans
      (le_of_eq (by ring)))
  have hZ : ∀ j, cnt (zshR c J i S j) ≤ B k ^ 8 * A c (site2 J i) := fun j =>
    (cnt_zshR_le J i hk2 S j).trans ((Nat.mul_le_mul_left _ (hPrime_le_A J hk i S)).trans
      (le_of_eq (by ring)))
  have hA := one_le_A (c := c) (site2 J i)
  have hB := B_ge k
  have hl : ∀ w, cnt (lit (recvOr c J d w)) ≤ 1 := fun w => by
    unfold cnt; rw [cntW_lit]; exact (wt_recvOr J d w).le
  have hfac : ∀ u : ZMod (2 ^ (pairData c J).k2 i),
      cnt (mul (lit (recvOr c J d ((pairData c J).k2coord i S u)) ++ zshR c J i S u ++
        zshR c J i S (((pairData c J).catK2 i S).B u))
      (lit (recvOr c J d ((pairData c J).k2coord i S (((pairData c J).catK2 i S).B u))) ++
        xshR c J i S (((pairData c J).catK2 i S).B u) ++ xshR c J i S u)) ≤
        B k ^ 17 * A c (site2 J i) ^ 2 := fun u => by
    unfold cnt; rw [cntW_mul, cntW_append, cntW_append, cntW_append, cntW_append]
    have e1 := hl ((pairData c J).k2coord i S u)
    have e2 := hl ((pairData c J).k2coord i S (((pairData c J).catK2 i S).B u))
    have e3 := hZ u
    have e4 := hZ (((pairData c J).catK2 i S).B u)
    have e5 := hX (((pairData c J).catK2 i S).B u)
    have e6 := hX u
    generalize A c (site2 J i) = a at *
    generalize B k = b at *
    have hb8 : 1 ≤ b ^ 8 := Nat.one_le_pow _ _ (by omega)
    have f1 : cnt (lit (recvOr c J d ((pairData c J).k2coord i S u))) +
        cnt (zshR c J i S u) + cnt (zshR c J i S (((pairData c J).catK2 i S).B u)) ≤
        3 * b ^ 8 * a := by nlinarith
    have f2 : cnt (lit (recvOr c J d ((pairData c J).k2coord i S (((pairData c J).catK2 i S).B u)))) +
        cnt (xshR c J i S (((pairData c J).catK2 i S).B u)) + cnt (xshR c J i S u) ≤
        3 * b ^ 8 * a := by nlinarith
    calc _ ≤ (3 * b ^ 8 * a) * (3 * b ^ 8 * a) := Nat.mul_le_mul f1 f2
      _ = 9 * b ^ 16 * a ^ 2 := by ring
      _ ≤ b * b ^ 16 * a ^ 2 := by
          have : 9 ≤ b := by omega
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ = b ^ 17 * a ^ 2 := by ring
  unfold m2R
  unfold cnt; rw [cntW_sum_map]
  refine (sum_map_le _ _ (fun _ => B k ^ 17 * A c (site2 J i) ^ 2) fun u _ => hfac u).trans ?_
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  have hev := length_evens_le ((pairData c J).k2_pos i) hk2
  calc _ ≤ B k * (B k ^ 17 * A c (site2 J i) ^ 2) :=
        Nat.mul_le_mul_right _ (hev.trans (two_pow_le_B k))
    _ = _ := by ring

/-- `m_2^{(W)}(a)` in the pass: `≤ B^20 Σ_{M_2 ∋ a} A(M_2)^2` monomials. -/
theorem cnt_m2AtR_le {k : ℕ} (hk : DegreeLE c k) (dOf : (pairData c J).T2 → Receiver c)
    (a : (pairData c J).Y) :
    cnt (m2AtR c J dOf a) ≤ B k ^ 20 * ∑ i ∈ has2 (pairData c J) a, A c (site2 J i) ^ 2 := by
  unfold m2AtR
  unfold cnt; rw [cntW_sum_map, sum_toList_map]
  calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Σ i : (pairData c J).T2,
          CatalystSplitting.Subsets ((pairData c J).k2 i) × Fin ((pairData c J).k2 i))).filter
          (fun x => x.2.2 ∈ x.2.1.1 ∧ (pairData c J).wire2 x.1 x.2.2 = a),
          (fun i => B k ^ 18 * A c (site2 J i) ^ 2) x.1 :=
        Finset.sum_le_sum fun x _ => cnt_m2R_le J hk _ x.1 x.2.1
    _ ≤ (B k * B k) * ∑ i ∈ has2 (pairData c J) a, (fun i => B k ^ 18 * A c (site2 J i) ^ 2) i := by
        refine sum_sigma_fst_le (F := fun i : (pairData c J).T2 =>
          CatalystSplitting.Subsets ((pairData c J).k2 i) × Fin ((pairData c J).k2 i))
          _ (has2 (pairData c J) a) (fun _ => Finset.univ) (fun x hx => ?_)
          (fun i => B k ^ 18 * A c (site2 J i) ^ 2) (B k * B k) (fun i _ => ?_)
        · have := (Finset.mem_filter.mp hx).2
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, this.2⟩, Finset.mem_univ _⟩
        · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          exact Nat.mul_le_mul ((card_subsets_le _).trans ((Nat.pow_le_pow_right (by norm_num)
            (k2_le hk J i)).trans (two_pow_le_B k))) ((k2_le hk J i).trans (k_le_B k))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- `m_1^{(W)}(a)` in the pass: `≤ B^6 #{M_1 ∋ a}` monomials. -/
theorem cnt_m1AtR_le {k : ℕ} (hk : DegreeLE c k) (d : Receiver c) (a : (pairData c J).Y) :
    cnt (m1AtR c J d a) ≤ B k ^ 6 * (has1 (pairData c J) a).card := by
  unfold m1AtR
  rw [cnt_rename_wt1 _ (wt_recvOr J d)]
  exact length_m1At_le _ (k1_le hk J) a

/-- `m_1^{(W)}(a)` written onto a terminal target (each summand through the
receiver of its own `M_1`): `≤ B^6 #{M_1 ∋ a}` monomials. -/
theorem cnt_m1AtRM_le {k : ℕ} (hk : DegreeLE c k) (r : Ret) (a : (pairData c J).Y) :
    cnt (m1AtRM c J r a) ≤ B k ^ 6 * (has1 (pairData c J) a).card := by
  have e : cnt (m1AtRM c J r a) = ((pairData c J).m1At a).length := by
    unfold m1AtRM PairData.m1At
    rw [cnt, cntW_sum_map, length_sum_map]
    congr 1
    apply List.map_congr_left
    intro x _
    exact cnt_rename_wt1 _ (wt_recvOr J _) _
  rw [e]
  exact length_m1At_le _ (k1_le hk J) a

end Frames

end

end DepthReduction.Manuscript.Merge.Count
