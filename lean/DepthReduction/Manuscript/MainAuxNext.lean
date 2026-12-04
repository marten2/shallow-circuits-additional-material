module

public import DepthReduction.Manuscript.MainAuxTouch

/-! # Occurrences of a record wire in the next merged block (helper for `lem:count`)

Helper for `Manuscript.MainAuxIncidence` (arXiv v1,
counting.tex, `lem:count`, "a' ≤ K a^4"). A record wire `x` of pair `K` is
read in merged block `K+1` through one receiver. Two shapes occur:

* **`m_2`-local** (`M2Loc`): `x` is read only by the inner singlet parities
  `m_{S_in}` of the inner factors of one `M_2 = i2` of pair `K` (an inner
  coordinate of such a factor, or a copy directed to an edge `(M_1, M_2)`),
  at most `N` factor-pieces per swap pair. Then `m_S` of `κ_2(M_2)` has
  `≤ B^12 N A(M_2)` monomials containing `x` (one factor pinned, the other
  free: `dD_m2R_le`), `m_2^{(W)}(a)` likewise for `a ∈ M_2`
  (`dD_m2AtR_le`), and the whole next block (`κ_1` and inner label switches
  of the `M_1^{(K+1)}` adjacent to `M_2`, label writes, retired-frame
  writers) has `≤ B^c N a^4` (`dD_next_le_of_m2Loc`);
* **`m_1`-local** (`M1Loc`): `x` is read only through the receiver
  `Receiver.retM r K a M_1` of one sending monomial, i.e. by `O(1)` monomials
  of the retired-frame writer (`dD_next_le_of_m1Loc`). This is where the
  per-(terminal target, sending monomial) receivers of `lem:count` are used.

Here `dW wt o p = dW wt o p` (`MainAuxTouch`), `a = incidence c`, `A(u) ≤ a`.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge.Inc

open Circuit Bank Pair PairData Width _root_.DepthReduction.Manuscript.Merge.Count

noncomputable section

variable {c : ActiveChain}

/-! ## Generic facts -/

section Generic

theorem one_le_wt (s : Sym c) : 1 ≤ wt s := by
  cases s <;> simp [wt, toPos, lit, parityPoly, copyWires]

theorem dD_le_cnt {o : Sym c → ℕ} (ho : ∀ s, o s ≤ 1) {p : Poly (Sym c)} {d : ℕ}
    (hd : degreeLE p d) : dW wt o p ≤ d * cnt p :=
  dW_le_cnt wt o hd fun _ _ a _ => (ho a).trans (one_le_wt a)

theorem A_le_incidence (u : OccurrenceGraph.Site c.banks) : A c u ≤ incidence c := by
  have h1 : A c u ≤ (oldStage c).degree := Finset.le_sup (f := fun v => ((oldStage c).neighbors v).card)
    (Finset.mem_univ u)
  exact h1.trans (oldStage_degree_le c)

theorem S2_le_incidence (u : OccurrenceGraph.Site c.banks) : S2 c u ≤ incidence c ^ 3 := by
  unfold S2
  calc ∑ v ∈ nbr c u, A c v ^ 2 ≤ ∑ _v ∈ nbr c u, incidence c ^ 2 :=
        Finset.sum_le_sum fun v _ => Nat.pow_le_pow_left (A_le_incidence v) 2
    _ = A c u * incidence c ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ incidence c * incidence c ^ 2 := Nat.mul_le_mul_right _ (A_le_incidence u)
    _ = _ := by ring

theorem mono1_inj {K : ℕ} {i i' : (pairData c K).T1} (h : mono1 c K i = mono1 c K i') : i = i' := by
  simp only [mono1, Prod.mk.injEq] at h
  exact Subtype.ext (Fin.ext h.2)

theorem mono2_inj {K : ℕ} {i i' : (pairData c K).T2} (h : mono2 c K i = mono2 c K i') : i = i' := by
  simp only [mono2, Prod.mk.injEq] at h
  exact Subtype.ext (Fin.ext h.2)

theorem mono1_ne_mono2 {K K' : ℕ} (i : (pairData c K).T1) (i' : (pairData c K').T2) :
    mono1 c K i ≠ mono2 c K' i' := by
  simp only [mono1, mono2, ne_eq, Prod.mk.injEq, not_and]
  intro h; omega

end Generic

/-! ## `m_2`-local occurrence functions -/

section M2

variable (K : Fin (nPairs c))

/-- `x` is read in block `K+1` only by the inner singlet parities of the
factors of `M_2 = i2`, at most `N` (in total over the factors and pieces)
per swap pair, and never as a `κ_2` coordinate. -/
structure M2Loc (o : Sym c → ℕ) (i2 : (pairData c K).T2) (N : ℕ) : Prop where
  le_one : ∀ s, o s ≤ 1
  k2 : ∀ d i S u, o (recvOr c K d ((pairData c K).k2coord i S u)) = 0
  loc : ∀ f : (pairData c K).InnerIdx, f.1 ≠ i2 → ∀ Sin, dW wt o (mInR c K f Sin) = 0
  num : ∀ S (τ : (pairData c K).Tau i2 S),
    ∑ r : Fin ((pairData c K).hPrime i2 S).length,
      ∑ Sin : CatalystSplitting.Subsets ((pairData c K).tOf ⟨i2, S, τ, r⟩ + 2),
        dW wt o (mInR c K ⟨i2, S, τ, r⟩ Sin) ≤ N

variable {K} {o : Sym c → ℕ} {i2 : (pairData c K).T2} {N : ℕ}

theorem dD_posShiftR_le (f : (pairData c K).InnerIdx) (n) :
    dW wt o (posShiftR c K f n) ≤ ∑ Sin, dW wt o (mInR c K f Sin) := by
  unfold posShiftR
  rw [dW_sum_map, sum_toList_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _

theorem dD_δaR_le (x : (pairData c K).TauIdx) :
    dW wt o (δaR c K x) ≤ ∑ r, ∑ Sin, dW wt o (mInR c K ⟨x.1, x.2.1, x.2.2, r⟩ Sin) := by
  unfold δaR
  rw [dW_sum_map, sum_toList_map]
  exact Finset.sum_le_sum fun r _ => dD_posShiftR_le _ _

theorem dD_δbR_le (x : (pairData c K).TauIdx) :
    dW wt o (δbR c K x) ≤ ∑ r, ∑ Sin, dW wt o (mInR c K ⟨x.1, x.2.1, x.2.2, r⟩ Sin) := by
  unfold δbR
  rw [dW_sum_map, sum_toList_map]
  exact Finset.sum_le_sum fun r _ => dD_posShiftR_le _ _

theorem dD_pieces_eq_zero (h : M2Loc K o i2 N) {i : (pairData c K).T2} (hi : i ≠ i2) (S τ) :
    ∑ r, ∑ Sin, dW wt o (mInR c K ⟨i, S, τ, r⟩ Sin) = 0 :=
  Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun Sin _ => h.loc ⟨i, S, τ, r⟩ hi Sin

theorem dD_xshR_le (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k) (i S j) :
    dW wt o (xshR c K i S j) ≤ if i = i2 then B k * N else 0 := by
  unfold xshR
  rw [dW_sum_map, sum_toList_map]
  split_ifs with hi
  · subst hi
    calc _ ≤ ∑ _τ ∈ (Finset.univ : Finset ((pairData c K).Tau i S)).filter
          (fun τ => τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j), N :=
          Finset.sum_le_sum fun τ _ => (dD_δaR_le _).trans (h.num S τ)
      _ ≤ Fintype.card ((pairData c K).Tau i S) * N := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
      _ ≤ B k * N := Nat.mul_le_mul_right _
          ((card_tau_le i (k2_le hk K i) S).trans (two_pow_le_B k))
  · exact le_of_eq (Finset.sum_eq_zero fun τ _ => Nat.eq_zero_of_le_zero
      ((dD_δaR_le _).trans (le_of_eq (dD_pieces_eq_zero h hi S τ))))

theorem dD_zshR_le (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k) (i S j) :
    dW wt o (zshR c K i S j) ≤ if i = i2 then B k * N else 0 := by
  unfold zshR
  rw [dW_sum_map, sum_toList_map]
  split_ifs with hi
  · subst hi
    calc _ ≤ ∑ _τ ∈ (Finset.univ : Finset ((pairData c K).Tau i S)).filter
          (fun τ => τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j), N :=
          Finset.sum_le_sum fun τ _ => (dD_δbR_le _).trans (h.num S τ)
      _ ≤ Fintype.card ((pairData c K).Tau i S) * N := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
      _ ≤ B k * N := Nat.mul_le_mul_right _
          ((card_tau_le i (k2_le hk K i) S).trans (two_pow_le_B k))
  · exact le_of_eq (Finset.sum_eq_zero fun τ _ => Nat.eq_zero_of_le_zero
      ((dD_δbR_le _).trans (le_of_eq (dD_pieces_eq_zero h hi S τ))))

/-- `m_S` of `κ_2(M_2)`: one shift factor pinned by `x`, the other free. -/
theorem dD_m2R_le (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k) (d : Receiver c) (i S) :
    dW wt o (m2R c K d i S) ≤ if i = i2 then B k ^ 12 * N * A c (site2 K i2) else 0 := by
  have hk2 := k2_le hk K i
  have hB := B_ge k
  have hX : ∀ j, cnt (xshR c K i S j) ≤ B k ^ 8 * A c (site2 K i) := fun j =>
    (cnt_xshR_le K i hk2 S j).trans ((Nat.mul_le_mul_left _ (hPrime_le_A K hk i S)).trans
      (le_of_eq (by ring)))
  have hZ : ∀ j, cnt (zshR c K i S j) ≤ B k ^ 8 * A c (site2 K i) := fun j =>
    (cnt_zshR_le K i hk2 S j).trans ((Nat.mul_le_mul_left _ (hPrime_le_A K hk i S)).trans
      (le_of_eq (by ring)))
  have hA := one_le_A (c := c) (site2 K i)
  have hl : ∀ w, cnt (lit (recvOr c K d w)) = 1 := fun w => by
    unfold cnt; rw [cntW_lit]; exact wt_recvOr K d w
  have hdl : ∀ u, dW wt o (lit (recvOr c K d ((pairData c K).k2coord i S u))) = 0 := fun u => by
    rw [dW_lit]; exact h.k2 _ _ _ _
  unfold m2R
  rw [dW_sum_map]
  split_ifs with hi
  · subst hi
    have hfac : ∀ u : ZMod (2 ^ (pairData c K).k2 i),
        dW wt o (mul (lit (recvOr c K d ((pairData c K).k2coord i S u)) ++ zshR c K i S u ++
          zshR c K i S (((pairData c K).catK2 i S).B u))
        (lit (recvOr c K d ((pairData c K).k2coord i S (((pairData c K).catK2 i S).B u))) ++
          xshR c K i S (((pairData c K).catK2 i S).B u) ++ xshR c K i S u)) ≤
          B k ^ 11 * N * A c (site2 K i) := fun u => by
      rw [dW_mul]
      unfold cnt at hX hZ hl
      simp only [dW_append, cntW_append, hdl, hl]
      have e3 := dD_zshR_le h hk i S u
      have e4 := dD_zshR_le h hk i S (((pairData c K).catK2 i S).B u)
      have e5 := dD_xshR_le h hk i S (((pairData c K).catK2 i S).B u)
      have e6 := dD_xshR_le h hk i S u
      simp only [ite_true] at e3 e4 e5 e6
      have f3 := hZ u
      have f4 := hZ (((pairData c K).catK2 i S).B u)
      have f5 := hX (((pairData c K).catK2 i S).B u)
      have f6 := hX u
      generalize A c (site2 K i) = a at *
      generalize B k = b at *
      generalize dW wt o (zshR c K i S u) = z1 at *
      generalize dW wt o (zshR c K i S (((pairData c K).catK2 i S).B u)) = z2 at *
      generalize dW wt o (xshR c K i S (((pairData c K).catK2 i S).B u)) = x1 at *
      generalize dW wt o (xshR c K i S u) = x2 at *
      generalize cntW wt (zshR c K i S u) = cz1 at *
      generalize cntW wt (zshR c K i S (((pairData c K).catK2 i S).B u)) = cz2 at *
      generalize cntW wt (xshR c K i S (((pairData c K).catK2 i S).B u)) = cx1 at *
      generalize cntW wt (xshR c K i S u) = cx2 at *
      have hb8 : 1 ≤ b ^ 8 := Nat.one_le_pow _ _ (by omega)
      have g1 : 1 + cx1 + cx2 ≤ 3 * b ^ 8 * a := by nlinarith
      have g2 : 1 + cz1 + cz2 ≤ 3 * b ^ 8 * a := by nlinarith
      have g3 : 0 + z1 + z2 ≤ 2 * (b * N) := by omega
      have g4 : 0 + x1 + x2 ≤ 2 * (b * N) := by omega
      calc (0 + z1 + z2) * (1 + cx1 + cx2) + (1 + cz1 + cz2) * (0 + x1 + x2)
          ≤ 2 * (b * N) * (3 * b ^ 8 * a) + 3 * b ^ 8 * a * (2 * (b * N)) :=
            Nat.add_le_add (Nat.mul_le_mul g3 g1) (Nat.mul_le_mul g2 g4)
        _ = 12 * b ^ 9 * N * a := by ring
        _ ≤ b * b ^ 9 * N * a := by
            have : 12 ≤ b := by omega
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
        _ ≤ b ^ 11 * N * a := by
            have : b * b ^ 9 ≤ b ^ 11 := by
              rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    refine (sum_map_le _ _ (fun _ => B k ^ 11 * N * A c (site2 K i)) fun u _ => hfac u).trans ?_
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
    have hev := length_evens_le ((pairData c K).k2_pos i) hk2
    calc _ ≤ B k * (B k ^ 11 * N * A c (site2 K i)) :=
          Nat.mul_le_mul_right _ (hev.trans (two_pow_le_B k))
      _ = _ := by ring
  · refine le_of_eq (List.sum_eq_zero fun n hn => ?_)
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hn
    rw [dW_mul]
    simp only [dW_append, hdl]
    have e3 := dD_zshR_le h hk i S u
    have e4 := dD_zshR_le h hk i S (((pairData c K).catK2 i S).B u)
    have e5 := dD_xshR_le h hk i S (((pairData c K).catK2 i S).B u)
    have e6 := dD_xshR_le h hk i S u
    simp only [hi, ite_false, Nat.le_zero] at e3 e4 e5 e6
    rw [e3, e4, e5, e6]; ring

/-- `m_2^{(W)}(a)` read through any receivers: only the summands of `M_2 = i2`
read `x`. -/
theorem dD_m2AtR_le (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k)
    (dOf : (pairData c K).T2 → Receiver c) (a : (pairData c K).Y) :
    dW wt o (m2AtR c K dOf a) ≤
      if i2 ∈ has2 (pairData c K) a then B k ^ 14 * N * A c (site2 K i2) else 0 := by
  unfold m2AtR
  rw [dW_sum_map, sum_toList_map]
  let g : (pairData c K).T2 → ℕ := fun i => if i = i2 then B k ^ 12 * N * A c (site2 K i2) else 0
  have hle : ∑ x ∈ (Finset.univ : Finset (Σ i : (pairData c K).T2,
      CatalystSplitting.Subsets ((pairData c K).k2 i) × Fin ((pairData c K).k2 i))).filter
      (fun x => x.2.2 ∈ x.2.1.1 ∧ (pairData c K).wire2 x.1 x.2.2 = a),
      dW wt o (m2R c K (dOf x.1) x.1 x.2.1) ≤
      (B k * B k) * ∑ i ∈ has2 (pairData c K) a, g i := by
    refine (Finset.sum_le_sum fun x _ => dD_m2R_le h hk _ x.1 x.2.1).trans ?_
    refine sum_sigma_fst_le (F := fun i : (pairData c K).T2 =>
      CatalystSplitting.Subsets ((pairData c K).k2 i) × Fin ((pairData c K).k2 i))
      _ (has2 (pairData c K) a) (fun _ => Finset.univ) (fun x hx => ?_) g (B k * B k)
      (fun i _ => ?_)
    · have := (Finset.mem_filter.mp hx).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, this.2⟩, Finset.mem_univ _⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul ((card_subsets_le _).trans ((Nat.pow_le_pow_right (by norm_num)
        (k2_le hk K i)).trans (two_pow_le_B k))) ((k2_le hk K i).trans (k_le_B k))
  refine hle.trans ?_
  simp only [g]
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact le_of_eq (by ring)
  · simp

end M2

/-! ## Sums over inner factors -/

section Factors

variable {P : PairData}

theorem sum_innerIdx (g : Lit P → ℕ) :
    ∑ x : P.InnerIdx, g (P.litOf x) = ∑ i2 : P.T2,
      ∑ S : CatalystSplitting.Subsets (P.k2 i2), ∑ _τ : P.Tau i2 S, ((P.hPrime i2 S).map g).sum := by
  simp only [InnerIdx, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun S _ =>
    Finset.sum_congr rfl fun τ _ => ?_
  simp only [litOf, List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem _ g

theorem hQ_le (k : ℕ) : 2 ^ k * (2 ^ k + 4 ^ k * k) ≤ B k ^ 5 := by
  have h2 := two_pow_le_B k
  have h4 := four_pow_le_B k
  have hkB := k_le_B k
  have hB := B_ge k
  have e2 : 2 ^ k + 4 ^ k * k ≤ B k ^ 4 := by
    have := Nat.mul_le_mul h4 hkB
    have := quad_bound (b := B k) (by omega)
    have : B k ^ 2 * B k = B k * B k ^ 2 := by ring
    nlinarith
  calc _ ≤ B k * B k ^ 4 := Nat.mul_le_mul h2 e2
    _ = _ := by ring

/-- The inner factors whose source lies in a set `Q` of monomials `M_1`:
`≤ B^7 Σ_{M_1 ∈ Q} #{adjacent M_2}`. -/
theorem sum_src_le {k : ℕ} (hk1 : ∀ i, P.k1 i ≤ k) (hk2 : ∀ i, P.k2 i ≤ k) (Q : P.T1 → Prop)
    [DecidablePred Q] :
    ∑ x : P.InnerIdx, (if ∃ i1, litSrc (P.litOf x) = some i1 ∧ Q i1 then 1 else 0) ≤
      B k ^ 7 * ∑ i1 : P.T1, (Finset.univ.filter fun i2 => i1 ∈ adjSet P i2).card *
        (if Q i1 then 1 else 0) := by
  rw [sum_innerIdx (fun l => if ∃ i1, litSrc l = some i1 ∧ Q i1 then 1 else 0)]
  have hone : ∀ i2 S, ((P.hPrime i2 S).map fun l =>
      if ∃ i1, litSrc l = some i1 ∧ Q i1 then 1 else 0).sum ≤
      B k ^ 5 * ∑ i1 ∈ adjSet P i2, (if Q i1 then 1 else 0) := by
    intro i2 S
    refine (sum_hPrime_le hk1 i2 (hk2 i2) S _ 0 (fun i1 => if Q i1 then 1 else 0)
      (fun l hl => ?_) (fun l i1 hl => ?_)).trans ?_
    · simp [hl]
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨i1', hs, hq⟩ := h1; rw [hl] at hs; cases hs; exact absurd hq h2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · rw [mul_zero, zero_add]; exact Nat.mul_le_mul_right _ (hQ_le k)
  calc _ ≤ ∑ i2 : P.T2, ∑ _S : CatalystSplitting.Subsets (P.k2 i2), ∑ _τ : P.Tau i2 _S,
        B k ^ 5 * ∑ i1 ∈ adjSet P i2, (if Q i1 then 1 else 0) :=
        Finset.sum_le_sum fun i2 _ => Finset.sum_le_sum fun S _ =>
          Finset.sum_le_sum fun τ _ => hone i2 S
    _ ≤ ∑ i2 : P.T2, B k ^ 7 * ∑ i1 ∈ adjSet P i2, (if Q i1 then 1 else 0) := by
        refine Finset.sum_le_sum fun i2 _ => ?_
        calc _ ≤ ∑ _S : CatalystSplitting.Subsets (P.k2 i2),
              B k * (B k ^ 5 * ∑ i1 ∈ adjSet P i2, (if Q i1 then 1 else 0)) :=
              Finset.sum_le_sum fun S _ => by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
                exact Nat.mul_le_mul_right _ ((card_tau_le i2 (hk2 i2) S).trans (two_pow_le_B k))
          _ ≤ B k * (B k * (B k ^ 5 * ∑ i1 ∈ adjSet P i2, (if Q i1 then 1 else 0))) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
              exact Nat.mul_le_mul_right _ ((card_subsets_le _).trans
                ((Nat.pow_le_pow_right (by norm_num) (hk2 i2)).trans (two_pow_le_B k)))
          _ = _ := by ring
    _ = B k ^ 7 * ∑ i2 : P.T2, ∑ i1 ∈ adjSet P i2, (if Q i1 then 1 else 0) := by
        rw [Finset.mul_sum]
    _ = _ := by
        congr 1
        classical
        have hh : ∀ i2 : P.T2, ∑ i1 ∈ adjSet P i2, (if Q i1 then 1 else 0) =
            ∑ i1 : P.T1, if i1 ∈ adjSet P i2 then (if Q i1 then 1 else 0) else 0 := fun i2 => by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        simp only [hh]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i1 _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

end Factors

/-! ## The next block for `m_2`-local occurrence functions -/

section Next

variable {K : Fin (nPairs c)} {o : Sym c → ℕ} {i2 : (pairData c K).T2} {N : ℕ}

/-- The incoming frame `a_in` of a wire of pair `K+1`: `m_2^{(W_2)}` of the
monomials `M_2 ∋ a` of pair `K`. -/
theorem dD_aInSym_next (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k)
    (hD : ∀ a, o (pairPos c K (.data a)) = 0) (hK : K.1 + 1 < nPairs c)
    (a : ActiveY c (K.1 + 1)) (ctx : LabelCtx) :
    dW wt o (aInSym c (K.1 + 1) hK a ctx) ≤
      if (isTwoSided c (K.1 + 1) a.1.1 = true ∧ ∃ q, ((pairData c K).wire2 i2 q).1 = a.1) then
        B k ^ 14 * N * A c (site2 K i2) else 0 := by
  simp only [aInSym]
  split
  · rename_i ht
    rw [dW_append, dW_lit]
    refine le_trans (Nat.add_le_add_right (le_of_eq (hD _)) _) ?_
    rw [zero_add]
    refine (dD_m2AtR_le h hk _ _).trans ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      obtain ⟨q, hq⟩ := (Finset.mem_filter.mp h1).2
      exact ⟨ht, q, by rw [hq]; rfl⟩
    · exact Nat.zero_le _
    · exact le_rfl
  · simp

/-- The monomials `M_1^{(K+1)}` adjacent to `M_2 = i2`. -/
def Nb (K : Fin (nPairs c)) (i2 : (pairData c K).T2) (_hK : K.1 + 1 < nPairs c)
    (i : (pairData c (K.1 + 1)).T1) : Prop :=
  site1 (K.1 + 1) i ∈ nbr c (site2 K i2)

instance (K : Fin (nPairs c)) (i2 : (pairData c K).T2) (hK : K.1 + 1 < nPairs c) :
    DecidablePred (Nb K i2 hK) := fun _ => by unfold Nb; infer_instance

theorem nb_of {hK : K.1 + 1 < nPairs c} {i : (pairData c (K.1 + 1)).T1}
    {p : Fin ((pairData c (K.1 + 1)).k1 i)}
    (ht : isTwoSided c (K.1 + 1) ((pairData c (K.1 + 1)).wire1 i p).1.1 = true) {q}
    (hq : ((pairData c K).wire2 i2 q).1 = ((pairData c (K.1 + 1)).wire1 i p).1) :
    Nb K i2 hK i := by
  apply mem_nbr_of_forward
  refine ⟨by simp only [site1_fst, site2_fst]; ring, ((pairData c K).wire2 i2 q).1.1,
    wire2_mem_term K i2 q, ?_, ?_⟩
  · rw [hq]; simpa only [site1_fst] using cut_of_twoSided ht
  · rw [hq]; exact wire1_mem_term _ i p

theorem dD_labelSym_next (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k)
    (hD : ∀ a, o (pairPos c K (.data a)) = 0) (hK : K.1 + 1 < nPairs c)
    (hP1 : ∀ w, o (pairPos c ⟨K.1 + 1, hK⟩ w) = 0) (i : (pairData c (K.1 + 1)).T1) (p) :
    dW wt o (labelSym c ⟨K.1 + 1, hK⟩ i p) ≤
      if Nb K i2 hK i then B k ^ 14 * N * A c (site2 K i2) else 0 := by
  unfold labelSym
  split
  · rw [v0Sym, dW_append, dW_lit, hP1, zero_add]
    refine (dD_aInSym_next h hk hD hK _ _).trans ?_
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨ht, q, hq⟩ := h1; exact absurd (nb_of ht hq) h2
    · exact Nat.zero_le _
    · exact le_rfl
  · rw [dW_lit, hP1]; exact Nat.zero_le _

theorem reads_all {α : Type*} {P : α → Prop} (h : ∀ a, P a) (p : Poly α) : Reads p P :=
  fun _ _ a _ => h a

/-- The `κ_1` label switches of pair `K+1`. -/
theorem dD_κ1SwSym_next (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k)
    (hD : ∀ a, o (pairPos c K (.data a)) = 0) (hK : K.1 + 1 < nPairs c)
    (hP1 : ∀ w, o (pairPos c ⟨K.1 + 1, hK⟩ w) = 0) (hO1 : ∀ w, o (ownSym c ⟨K.1 + 1, hK⟩ w) = 0) :
    dW wt o (κ1SwSym c ⟨K.1 + 1, hK⟩) ≤
      B k ^ 38 * N * A c (site2 K i2) * S2 c (site2 K i2) := by
  set J : Fin (nPairs c) := ⟨K.1 + 1, hK⟩
  unfold κ1SwSym
  rw [dW_sum_map, sum_toList_map]
  let g : (pairData c J).T1 → ℕ := fun i =>
    if Nb K i2 hK i then B k ^ 14 * N * A c (site2 K i2) * (B k ^ 22 * A c (site1 J i) ^ 2) else 0
  have hterm : ∀ x : (Σ i : (pairData c J).T1,
      CatalystSplitting.Subsets ((pairData c J).k1 i) × Fin ((pairData c J).k1 i)),
      dW wt o (mul (labelSym c J x.1 x.2.2) (rename (ownSym c J) ((pairData c J).G x.1 x.2.1))) ≤
        g x.1 := by
    intro x
    rw [dW_mul]
    have e0 : dW wt o (rename (ownSym c J) ((pairData c J).G x.1 x.2.1)) = 0 := by
      rw [dW_rename]; exact dW_eq_zero _ _ (reads_all (fun w => hO1 w) _)
    rw [e0, mul_zero, add_zero]
    have e1 := dD_labelSym_next h hk hD hK hP1 x.1 x.2.2
    have e2 := cnt_G_le hk J x.1 x.2.1
    unfold cnt at e2
    simp only [g]
    split_ifs at e1 ⊢ with hn
    · exact Nat.mul_le_mul e1 e2
    · rw [Nat.le_zero.mp e1, zero_mul]
  calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Σ i : (pairData c J).T1,
        CatalystSplitting.Subsets ((pairData c J).k1 i) × Fin ((pairData c J).k1 i))).filter
        (fun x => x.2.2 ∈ x.2.1.1), g x.1 := Finset.sum_le_sum fun x _ => hterm x
    _ ≤ (B k * B k) * ∑ i : (pairData c J).T1, g i := by
        refine sum_sigma_fst_le (F := fun i : (pairData c J).T1 =>
          CatalystSplitting.Subsets ((pairData c J).k1 i) × Fin ((pairData c J).k1 i)) _
          Finset.univ (fun _ => Finset.univ) (fun x _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          g (B k * B k) (fun i _ => ?_)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_le_mul ((card_subsets_le _).trans ((Nat.pow_le_pow_right (by norm_num)
          (k1_le hk J i)).trans (two_pow_le_B k))) ((k1_le hk J i).trans (k_le_B k))
    _ = (B k * B k) * (B k ^ 14 * N * A c (site2 K i2) * B k ^ 22) *
          ∑ i ∈ Finset.univ.filter (Nb K i2 hK), A c (site1 J i) ^ 2 := by
        simp only [g]
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (B k * B k) * (B k ^ 14 * N * A c (site2 K i2) * B k ^ 22) * S2 c (site2 K i2) := by
        refine Nat.mul_le_mul_left _ (sum_A2_le_S2 (site1 J) (site1_injective _) _ _ ?_)
        intro i hi
        exact (Finset.mem_filter.mp hi).2
    _ = _ := by ring

theorem dD_switchSymL_next (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k)
    (hD : ∀ a, o (pairPos c K (.data a)) = 0) (hK : K.1 + 1 < nPairs c)
    (hP1 : ∀ w, o (pairPos c ⟨K.1 + 1, hK⟩ w) = 0) (l : Lit (pairData c (K.1 + 1))) (q : Fin l.t) :
    dW wt o (switchSymL c ⟨K.1 + 1, hK⟩ l q) ≤
      if ∃ i1, litSrc l = some i1 ∧ Nb K i2 hK i1 then B k ^ 14 * N * A c (site2 K i2) else 0 := by
  cases l with
  | beta1 a => simp only [switchSymL, dW_lit, hP1]; exact Nat.zero_le _
  | erase a => simp [switchSymL]
  | alpha2 a => simp only [switchSymL, dW_lit, hP1]; exact Nat.zero_le _
  | pair i1 T u => simp [switchSymL]
  | edge i1 T u v p =>
    simp only [switchSymL]
    split
    · refine (dD_labelSym_next h hk hD hK hP1 i1 p).trans ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨i1, rfl, h1⟩ h2
      · exact Nat.zero_le _
      · exact le_rfl
    · simp

/-- The inner label switches of pair `K+1` whose label `ℓ_3` reads `x`. -/
theorem dD_innerSwSym_next (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k)
    (hD : ∀ a, o (pairPos c K (.data a)) = 0) (hK : K.1 + 1 < nPairs c)
    (hP1 : ∀ w, o (pairPos c ⟨K.1 + 1, hK⟩ w) = 0) :
    dW wt o (innerSwSym c ⟨K.1 + 1, hK⟩) ≤
      B k ^ 23 * N * A c (site2 K i2) * S2 c (site2 K i2) := by
  set J : Fin (nPairs c) := ⟨K.1 + 1, hK⟩
  set P := pairData c J with hP
  set V := B k ^ 14 * N * A c (site2 K i2) with hV
  have hB := B_ge k
  let G : P.InnerIdx → ℕ := fun x =>
    if ∃ i1, litSrc (P.litOf x) = some i1 ∧ Nb K i2 hK i1 then V else 0
  unfold innerSwSym
  rw [dW_sum_map, sum_toList_map]
  have hterm : ∀ z : P.SlotIdx, dW wt o (mul (switchSym c J z.1 z.2.2)
      (rename (pairPos c J) (dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1)))) ≤ 1024 * G z.1 := by
    intro z
    rw [dW_mul]
    have e0 : dW wt o (rename (pairPos c J) (dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1))) = 0 := by
      rw [dW_rename]; exact dW_eq_zero _ _ (reads_all (fun w => hP1 w) _)
    rw [e0, mul_zero, add_zero, mul_comm]
    have e1 : cntW wt (rename (pairPos c J) (dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1))) ≤ 1024 := by
      rw [← cnt, cnt_rename_wt1 _ (wt_pairPos J)]
      exact (length_edgePoly_le _ _).trans ((card_zmod_sq_le (K := 5) (by
        have := lit_t_le P (P.litOf z.1); simp only [tOf]; omega)).trans (by norm_num))
    exact Nat.mul_le_mul e1 (dD_switchSymL_next h hk hD hK hP1 _ _)
  calc _ ≤ ∑ z ∈ (Finset.univ : Finset P.SlotIdx).filter (fun z => z.2.2.succ.succ ∈ z.2.1.1),
        1024 * G z.1 := Finset.sum_le_sum fun z _ => hterm z
    _ ≤ ∑ z : P.SlotIdx, 1024 * G z.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ ≤ 32 * ∑ x : P.InnerIdx, ∑ _q : Fin (P.tOf x), 1024 * G x :=
        sum_slotIdx_le P (fun x _ => 1024 * G x)
    _ ≤ 32 * ∑ x : P.InnerIdx, 3 * (1024 * G x) := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun x _ => ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (lit_t_le P _)
    _ = 32 * 3 * 1024 * V *
          ∑ x : P.InnerIdx, (if ∃ i1, litSrc (P.litOf x) = some i1 ∧ Nb K i2 hK i1 then 1 else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [G]; split_ifs <;> ring
    _ ≤ 32 * 3 * 1024 * V * (B k ^ 7 * ∑ i1 : P.T1,
          (Finset.univ.filter fun i2' => i1 ∈ adjSet P i2').card * (if Nb K i2 hK i1 then 1 else 0)) :=
        Nat.mul_le_mul_left _ (sum_src_le (k1_le hk J) (k2_le hk J) (Nb K i2 hK))
    _ ≤ 32 * 3 * 1024 * V * (B k ^ 7 * S2 c (site2 K i2)) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        calc _ = ∑ i1 ∈ Finset.univ.filter (Nb K i2 hK),
              (Finset.univ.filter fun i2' => i1 ∈ adjSet P i2').card := by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i1 _ => by split_ifs <;> simp
          _ ≤ ∑ i1 ∈ Finset.univ.filter (Nb K i2 hK), A c (site1 J i1) ^ 2 :=
              Finset.sum_le_sum fun i1 _ => (card_adjOf_le J i1).trans
                (Nat.le_self_pow (by norm_num) _)
          _ ≤ _ := sum_A2_le_S2 (site1 J) (site1_injective _) _ _
              fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ B k ^ 2 * V * (B k ^ 7 * S2 c (site2 K i2)) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
        nlinarith
    _ = _ := by rw [hV]; ring

/-- The label writes of pair `K+1`: `v_0(a) t_a^{(c)}` with `a ∈ M_2`. -/
theorem dD_labWriteSym_next (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k)
    (hD : ∀ a, o (pairPos c K (.data a)) = 0) (hK : K.1 + 1 < nPairs c)
    (hP1 : ∀ w, o (pairPos c ⟨K.1 + 1, hK⟩ w) = 0) (hO1 : ∀ w, o (ownSym c ⟨K.1 + 1, hK⟩ w) = 0) :
    dW wt o (labWriteSym c ⟨K.1 + 1, hK⟩) ≤
      B k ^ 17 * N * A c (site2 K i2) * S2 c (site2 K i2) := by
  set J : Fin (nPairs c) := ⟨K.1 + 1, hK⟩
  set P := pairData c J with hP
  set V := B k ^ 14 * N * A c (site2 K i2) with hV
  have hB := B_ge k
  have hkB := k_le_B k
  have hS := one_le_S2 (c := c) (site2 K i2)
  let Q : {a : P.Y // P.side a = .y0} → Prop := fun a =>
    isTwoSided c (K.1 + 1) a.1.1.1 = true ∧ ∃ q, ((pairData c K).wire2 i2 q).1 = a.1.1
  have hterm : ∀ a : {a : P.Y // P.side a = .y0},
      dW wt o (mul (v0Sym c J a.1 .write) (lit (ownSym c J (.lab a)))) ≤
        if Q a then V * (B k ^ 2 * S2 c (site2 K i2)) else 0 := by
    intro a
    rw [dW_mul, dW_lit, hO1, mul_zero, add_zero, cntW_lit, v0Sym, dW_append, dW_lit, hP1, zero_add]
    have e1 := dD_aInSym_next h hk hD hK a.1 .write
    split_ifs at e1 ⊢ with hq
    · refine Nat.mul_le_mul e1 ?_
      rw [ownSym_lab]
      refine (wt_all_le _).trans ((Nat.add_le_add_left (receivers_lab_le hk J a) 1).trans ?_)
      have hsub : ∀ i1 ∈ has1 P a.1, Nb K i2 hK i1 := by
        intro i1 hi
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨ht, q, hq'⟩ := hq
        refine nb_of (p := p) ?_ (q := q) ?_
        · rw [hp]; exact ht
        · rw [hp]; exact hq'
      calc 1 + ∑ i1 ∈ has1 P a.1, ((adjOf J i1).card + 4 * k)
          ≤ 1 + ∑ i1 ∈ Finset.univ.filter (Nb K i2 hK), (1 + 4 * k) * A c (site1 J i1) ^ 2 := by
            refine Nat.add_le_add_left ?_ _
            refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.filter (Nb K i2 hK))
              (fun i1 hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub i1 hi⟩)
              (fun _ _ _ => Nat.zero_le _)).trans (Finset.sum_le_sum fun i1 _ => ?_)
            have e2 := card_adjOf_le J i1
            have hA := one_le_A (c := c) (site1 J i1)
            have : A c (site1 J i1) ≤ A c (site1 J i1) ^ 2 := Nat.le_self_pow (by norm_num) _
            have : 1 ≤ A c (site1 J i1) ^ 2 := Nat.one_le_pow _ _ hA
            nlinarith
        _ ≤ 1 + (1 + 4 * k) * S2 c (site2 K i2) := by
            refine Nat.add_le_add_left ?_ _
            rw [← Finset.mul_sum]
            exact Nat.mul_le_mul_left _ (sum_A2_le_S2 (site1 J) (site1_injective _) _ _
              fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ B k ^ 2 * S2 c (site2 K i2) := by
            have e3 : 2 + 4 * k ≤ B k ^ 2 := by
              have : B k ^ 2 = B k * B k := sq _
              nlinarith
            calc 1 + (1 + 4 * k) * S2 c (site2 K i2)
                ≤ S2 c (site2 K i2) + (1 + 4 * k) * S2 c (site2 K i2) := by omega
              _ = (2 + 4 * k) * S2 c (site2 K i2) := by ring
              _ ≤ _ := Nat.mul_le_mul_right _ e3
    · rw [Nat.le_zero.mp e1, zero_mul]
  unfold labWriteSym
  rw [dW_sum_map, sum_toList_map]
  calc _ ≤ ∑ a : {a : P.Y // P.side a = .y0},
        (if Q a then V * (B k ^ 2 * S2 c (site2 K i2)) else 0) := Finset.sum_le_sum fun a _ => hterm a
    _ = (Finset.univ.filter Q).card * (V * (B k ^ 2 * S2 c (site2 K i2))) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ B k * (V * (B k ^ 2 * S2 c (site2 K i2))) := by
        refine Nat.mul_le_mul_right _ ?_
        have hinj : Function.Injective fun a : {a : P.Y // P.side a = .y0} => a.1.1 :=
          fun a b e => Subtype.ext (Subtype.ext e)
        rw [← Finset.card_map ⟨_, hinj⟩]
        refine (Finset.card_le_card (t := Finset.univ.image fun q => ((pairData c K).wire2 i2 q).1)
          ?_).trans (Finset.card_image_le.trans ?_)
        · intro y hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
          obtain ⟨_, q, hq⟩ := (Finset.mem_filter.mp ha).2
          exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq⟩
        · rw [Finset.card_univ, Fintype.card_fin]; exact (k2_le hk K i2).trans hkB
    _ = _ := by rw [hV]; ring

/-- The retired-frame writer of pair `K` (in block `K+1`): `m_2^{(W)}(a)` for
the wires `a ∈ M_2`. -/
theorem dD_retWriter_next (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k)
    (hR : ∀ r a m i (w : PairWire (pairData c K)),
      ((∃ T j, w = .outer1 i (T, j)) ∨ ∃ q, w = (pairData c K).labelLit1 i q) →
        o (recvOr c K (.retM r K.1 a m) w) = 0) (hRet : ∀ y, o (.ret y) = 0) :
    dW wt o (retWriter c K) ≤ B k ^ 17 * N * A c (site2 K i2) * S2 c (site2 K i2) := by
  have hB := B_ge k
  have hkB := k_le_B k
  have hS := one_le_S2 (c := c) (site2 K i2)
  set V := B k ^ 14 * N * A c (site2 K i2) with hV
  have hterm : ∀ y : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true},
      dW wt o (mul (retFrame c K y) (lit (.ret ⟨K, y⟩))) ≤
        if i2 ∈ has2 (pairData c K) y.1.2 then V else 0 := by
    intro y
    rw [dW_mul, dW_lit, hRet, mul_zero, add_zero, cntW_lit]
    simp only [wt, toPos, lit, List.length_singleton, mul_one]
    unfold retFrame
    split
    · rw [m1AtRM, dW_sum_map]
      refine le_of_eq_of_le (List.sum_eq_zero fun n hn => ?_) (Nat.zero_le _)
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
      rw [dW_rename]
      exact dW_eq_zero _ _ (reads_mono (reads_m1 _ x.1 x.2.1) fun w hw => hR _ _ _ x.1 w hw)
    · rw [m1AtRM, dW_sum_map]
      refine le_of_eq_of_le (List.sum_eq_zero fun n hn => ?_) (Nat.zero_le _)
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
      rw [dW_rename]
      exact dW_eq_zero _ _ (reads_mono (reads_m1 _ x.1 x.2.1) fun w hw => hR _ _ _ x.1 w hw)
    · exact dD_m2AtR_le h hk _ _
    · exact dD_m2AtR_le h hk _ _
  unfold retWriter
  rw [dW_sum_map, sum_toList_map]
  calc _ ≤ ∑ y : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true},
        (if i2 ∈ has2 (pairData c K) y.1.2 then V else 0) := Finset.sum_le_sum fun y _ => hterm y
    _ ≤ ∑ x : Ret × ActiveY c K, (if i2 ∈ has2 (pairData c K) x.2 then V else 0) := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun x : Ret × ActiveY c K =>
          retActive c K x.1 x.2 = true) (by simp) (fun x => if i2 ∈ has2 (pairData c K) x.2 then V else 0)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Nat.zero_le _
    _ = 4 * ((Finset.univ.filter fun a : (pairData c K).Y => i2 ∈ has2 (pairData c K) a).card * V) := by
        rw [Fintype.sum_prod_type]
        have e : (∑ y : ActiveY c K, if i2 ∈ has2 (pairData c K) y then V else 0) =
            (Finset.univ.filter fun a : (pairData c K).Y => i2 ∈ has2 (pairData c K) a).card * V := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        simp only [e, Finset.sum_const, Finset.card_univ, card_ret, smul_eq_mul]
    _ ≤ 4 * (k * V) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_has2_le hk K i2))
    _ ≤ B k ^ 3 * V * S2 c (site2 K i2) := by
        have : 4 * k ≤ B k ^ 3 := by
          have e4 : 4 ≤ B k * B k := by nlinarith
          have : 4 * B k ≤ B k ^ 3 := by
            calc 4 * B k ≤ (B k * B k) * B k := Nat.mul_le_mul_right _ e4
              _ = B k ^ 3 := by ring
          omega
        calc 4 * (k * V) = (4 * k) * V * 1 := by ring
          _ ≤ B k ^ 3 * V * S2 c (site2 K i2) := Nat.mul_le_mul (Nat.mul_le_mul_right _ this) hS
    _ = _ := by rw [hV]; ring

end Next

/-! ## What a merged block reads (generic) -/

section Reads

variable (c)

/-- Every literal of `G_{i,T}` is a `κ_1(M_1 = i)` coordinate or an inner
coordinate (`Φ`). -/
theorem reads_G {P : PairData} (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) :
    Reads (P.G i T) fun w => (∃ T' j, w = PairWire.outer1 i (T', j)) ∨
      ∃ f Sin j, w = P.kinCoord f Sin j := by
  unfold PairData.G
  refine reads_subst (reads_edgePoly _ _) fun j _ => reads_add (reads_lit (Or.inl ⟨T, j, rfl⟩)) ?_
  unfold PairData.Φ
  refine reads_sum_map fun z _ => reads_mono (reads_edgePoly _ _) fun w ⟨j', hj⟩ => Or.inr ⟨_, _, _, hj⟩

/-- The symbols of the incoming frame of a wire of pair `K'+1`. -/
structure PrevOK (P : Sym c → Prop) (K' : Fin (nPairs c)) : Prop where
  data : ∀ a, P (pairPos c K' (.data a))
  k2 : ∀ (a : c.Register) (ctx : LabelCtx) (i2 : (pairData c K').T2) i S u,
    P (recvOr c K' (ctxRecv c K' a ctx i2) ((pairData c K').k2coord i S u))
  inner : ∀ f Sin, Reads (mInR c K' f Sin) P

theorem reads_m2AtR_gen {P : Sym c → Prop} (K' : Fin (nPairs c)) (dOf a)
    (hk2 : ∀ i S u, P (recvOr c K' (dOf i) ((pairData c K').k2coord i S u)))
    (hin : ∀ f Sin, Reads (mInR c K' f Sin) P) : Reads (m2AtR c K' dOf a) P := by
  have hx : ∀ i S j, Reads (xshR c K' i S j) P := fun i S j =>
    reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ => hin _ _
  have hz : ∀ i S j, Reads (zshR c K' i S j) P := fun i S j =>
    reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ => hin _ _
  exact reads_sum_map fun x _ => reads_sum_map fun u _ =>
    reads_mul (reads_add (reads_add (reads_lit (hk2 _ _ _)) (hz _ _ _)) (hz _ _ _))
      (reads_add (reads_add (reads_lit (hk2 _ _ _)) (hx _ _ _)) (hx _ _ _))

/-- The symbols read by `D_combined^{(J)}`: the Bell ports and measured inputs
of pair `J`, its `κ_1` coordinates and label targets (through all copies),
its inner coordinates, and the incoming frame of pair `J-1`. -/
structure LabOK (P : Sym c → Prop) (J : Fin (nPairs c)) : Prop where
  port : ∀ a, P (pairPos c J (.port a))
  data : ∀ a, P (pairPos c J (.data a))
  prev : ∀ (K' : Fin (nPairs c)), K'.1 + 1 = J.1 → PrevOK c P K'

/-- See `LabOK`; in addition the `κ_1` coordinates, label targets and inner
coordinates of pair `J`. -/
structure DCombOK (P : Sym c → Prop) (J : Fin (nPairs c)) : Prop extends LabOK c P J where
  out1 : ∀ i T j, P (ownSym c J (.outer1 i (T, j)))
  lab : ∀ a, P (ownSym c J (.lab a))
  inOwn : ∀ f Sin j, P (ownSym c J ((pairData c J).kinCoord f Sin j))
  inPos : ∀ f Sin j, P (pairPos c J ((pairData c J).kinCoord f Sin j))

variable {c}

theorem reads_aInSym_gen {P : Sym c → Prop} (J : Fin (nPairs c)) (h : LabOK c P J) (a ctx) :
    Reads (aInSym c J.1 J.2 a ctx) P := by
  obtain ⟨J, hJ⟩ := J
  cases J with
  | zero => exact reads_nil _
  | succ J =>
    simp only [aInSym]
    split
    · have hp := h.prev ⟨J, by omega⟩ rfl
      exact reads_add (reads_lit (hp.data _)) (reads_m2AtR_gen c _ _ _ (fun i S u => hp.k2 _ _ _ _ _ _)
        hp.inner)
    · exact reads_nil _

theorem reads_v0Sym_gen {P : Sym c → Prop} (J : Fin (nPairs c)) (h : LabOK c P J) (a ctx) :
    Reads (v0Sym c J a ctx) P :=
  reads_add (reads_lit (h.port _)) (reads_aInSym_gen J h a ctx)

theorem reads_labelSym_gen {P : Sym c → Prop} (J : Fin (nPairs c)) (h : LabOK c P J) (i p) :
    Reads (labelSym c J i p) P := by
  unfold labelSym
  split
  · exact reads_v0Sym_gen J h _ _
  · exact reads_lit (h.port _)

theorem reads_switchSymL_gen {P : Sym c → Prop} (J : Fin (nPairs c)) (h : LabOK c P J)
    (l : Lit (pairData c J)) (q : Fin l.t) : Reads (switchSymL c J l q) P := by
  cases l with
  | beta1 a => exact reads_lit (h.data _)
  | erase a => exact reads_nil _
  | alpha2 a => exact reads_lit (h.port _)
  | pair i1 T u => exact reads_nil _
  | edge i1 T u v p =>
    simp only [switchSymL]
    split
    · exact reads_labelSym_gen J h _ _
    · exact reads_nil _

theorem reads_dCombSym_gen {P : Sym c → Prop} (J : Fin (nPairs c)) (h : DCombOK c P J) :
    Reads (dCombSym c J) P := by
  have hl := h.toLabOK
  apply reads_sum
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine reads_sum_map fun x _ => reads_mul (reads_labelSym_gen J hl _ _) ?_
    refine reads_rename' (reads_G _ _) fun w hw => ?_
    rcases hw with ⟨T, j, rfl⟩ | ⟨f, Sin, j, rfl⟩
    · exact h.out1 _ _ _
    · exact h.inOwn _ _ _
  · refine reads_sum_map fun z _ => reads_mul (reads_switchSymL_gen J hl _ _) ?_
    refine reads_rename' (reads_edgePoly _ _) fun w ⟨j, hj⟩ => ?_
    rw [hj]; exact h.inPos _ _ _
  · exact reads_sum_map fun a _ =>
      reads_mul (reads_v0Sym_gen J hl _ _) (reads_lit (h.lab _))

/-- The symbols read by the retired-frame writer of pair `K`. -/
structure RetOK (P : Sym c → Prop) (K : Fin (nPairs c)) : Prop where
  m1 : ∀ r a m w, P (recvOr c K (.retM r K.1 a m) w)
  k2 : ∀ r a i S u, P (recvOr c K (.ret r K.1 a) ((pairData c K).k2coord i S u))
  inner : ∀ f Sin, Reads (mInR c K f Sin) P
  ret : ∀ x : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true}, P (.ret ⟨K, x⟩)

theorem reads_retWriter_gen {P : Sym c → Prop} (K : Fin (nPairs c)) (h : RetOK P K) :
    Reads (retWriter c K) P := by
  refine reads_sum_map fun y _ => reads_mul ?_ (reads_lit (h.ret _))
  unfold retFrame
  split
  · exact reads_sum_map fun _ _ => reads_rename _ fun w => h.m1 _ _ _ w
  · exact reads_sum_map fun _ _ => reads_rename _ fun w => h.m1 _ _ _ w
  · exact reads_m2AtR_gen c _ _ _ (fun i S u => h.k2 _ _ _ _ _) h.inner
  · exact reads_m2AtR_gen c _ _ _ (fun i S u => h.k2 _ _ _ _ _) h.inner

/-! ### Symbols that are not read through a terminal write of `m_1` -/

/-- `s` is not read through a receiver `retM`. -/
def NoRetM (s : Sym c) : Prop := ∀ w r J a m, s ≠ .recv w (.retM r J a m)

theorem pairPos_ne_recv (K : Fin (nPairs c)) (w : PairWire (pairData c K)) (w' d) :
    pairPos c K w ≠ .recv w' d := by
  unfold pairPos
  rcases (pairData c K).dataSplit w with a | r
  · exact dataPosN_ne_recv _ _ _ _ _
  · simp

theorem noRetM_pairPos (K : Fin (nPairs c)) (w) : NoRetM (pairPos c K w) :=
  fun _ _ _ _ _ => pairPos_ne_recv _ _ _ _

theorem noRetM_ownSym (K : Fin (nPairs c)) (w) : NoRetM (ownSym c K w) := by
  intro w' r J a m
  unfold ownSym
  split
  · simp
  · exact pairPos_ne_recv _ _ _ _

theorem noRetM_recvOr (K : Fin (nPairs c)) {d : Receiver c} (hd : ∀ r J a m, d ≠ .retM r J a m) (w) :
    NoRetM (recvOr c K d w) := by
  intro w' r J a m
  unfold recvOr
  split
  · intro e; simp only [Sym.recv.injEq] at e; exact hd _ _ _ _ e.2
  · exact pairPos_ne_recv _ _ _ _

theorem inRecv_ne_retM (K : Fin (nPairs c)) (f) (r J a m) : inRecv c K f ≠ .retM r J a m := by
  unfold inRecv; split <;> simp

theorem noRetM_mInR (K : Fin (nPairs c)) (f Sin) : Reads (mInR c K f Sin) NoRetM :=
  reads_rename _ fun w => noRetM_recvOr K (inRecv_ne_retM K f) w

theorem ctxRecv_ne_retM (K : ℕ) (a : c.Register) (ctx : LabelCtx) (i2) (r J a' m) :
    ctxRecv c K a ctx i2 ≠ .retM r J a' m := by
  unfold ctxRecv; split <;> simp

theorem dCombOK_noRetM (J : Fin (nPairs c)) : DCombOK c NoRetM J where
  port _ := noRetM_pairPos _ _
  data _ := noRetM_pairPos _ _
  out1 _ _ _ := noRetM_ownSym _ _
  lab _ := noRetM_ownSym _ _
  inOwn _ _ _ := noRetM_ownSym _ _
  inPos _ _ _ := noRetM_pairPos _ _
  prev K' _ := ⟨fun _ => noRetM_pairPos _ _,
    fun _ _ _ _ _ _ => noRetM_recvOr K' (ctxRecv_ne_retM _ _ _ _) _, noRetM_mInR K'⟩

theorem dW_eq_zero_of_reads {o : Sym c → ℕ} {P : Sym c → Prop} {p : Poly (Sym c)} (hp : Reads p P)
    (ho : ∀ s, P s → o s = 0) : dW wt o p = 0 :=
  dW_eq_zero _ _ (reads_mono hp ho)

end Reads

/-! ## The next block for `m_1`-local occurrence functions -/

section M1

variable {K : Fin (nPairs c)}

/-- `x` is read only through the receiver `retM r0 K a0 m0` (a copy directed
to the terminal write of `m_1^{(W)}(a0)` sent by the monomial `m0`). -/
structure M1Loc (o : Sym c → ℕ) (K : Fin (nPairs c)) (r0 : Ret) (a0 : c.Register) (m0 : Mono) :
    Prop where
  le_one : ∀ s, o s ≤ 1
  supp : ∀ s, o s ≠ 0 → ∃ w, s = .recv w (.retM r0 K.1 a0 m0)

variable {o : Sym c → ℕ} {r0 : Ret} {a0 : c.Register} {m0 : Mono}

theorem M1Loc.zero_of_noRetM (h : M1Loc o K r0 a0 m0) (s : Sym c) (hs : NoRetM s) : o s = 0 := by
  by_contra hn
  obtain ⟨w, rfl⟩ := h.supp s hn
  exact hs w _ _ _ _ rfl

theorem dD_dCombSym_of_m1Loc (h : M1Loc o K r0 a0 m0) (J : Fin (nPairs c)) :
    dW wt o (dCombSym c J) = 0 :=
  dW_eq_zero_of_reads (reads_dCombSym_gen J (dCombOK_noRetM J)) h.zero_of_noRetM

theorem dD_retWriter_of_m1Loc (h : M1Loc o K r0 a0 m0) {k : ℕ} (hk : DegreeLE c k) :
    dW wt o (retWriter c K) ≤ B k ^ 7 := by
  have hB := B_ge k
  have hk1 := k1_le hk K
  -- the summands of the `m_1` frames
  have hm1 : ∀ (r : Ret) (a : (pairData c K).Y), dW wt o (m1AtRM c K r a) ≤
      if r = r0 ∧ a.1 = a0 then B k ^ 7 else 0 := by
    intro r a
    unfold m1AtRM
    rw [dW_sum_map, sum_toList_map]
    have hx : ∀ x : (Σ i : (pairData c K).T1,
        CatalystSplitting.Subsets ((pairData c K).k1 i) × Fin ((pairData c K).k1 i)),
        dW wt o (rename (recvOr c K (.retM r K.1 a.1 (mono1 c K x.1))) ((pairData c K).m1 x.1 x.2.1)) ≤
          if r = r0 ∧ a.1 = a0 ∧ mono1 c K x.1 = m0 then 3 * B k ^ 4 else 0 := by
      intro x
      split_ifs with hc
      · refine (dD_le_cnt h.le_one (degree_rename ((pairData c K).m1_deg _ _))).trans ?_
        refine Nat.mul_le_mul_left _ ?_
        rw [cnt_rename_wt1 _ (wt_recvOr K _)]
        have := length_m1_le (pairData c K) x.1 (hk1 x.1) x.2.1
        have h4 := four_pow_le_B k; have hk' := k_le_B k
        have e1 : k * 4 ^ k ≤ B k * B k ^ 2 := Nat.mul_le_mul hk' h4
        have e2 : B k ^ 2 + B k * B k ^ 2 ≤ B k ^ 4 := quad_bound (by omega)
        omega
      · refine le_of_eq (dW_eq_zero _ _ (reads_rename _ (fun w => ?_)))
        by_contra hn
        obtain ⟨w', hw'⟩ := h.supp _ hn
        unfold recvOr at hw'
        split at hw'
        · simp only [Sym.recv.injEq, Receiver.retM.injEq] at hw'
          exact hc ⟨hw'.2.1, hw'.2.2.2.1, hw'.2.2.2.2⟩
        · exact pairPos_ne_recv _ _ _ _ hw'
    calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Σ i : (pairData c K).T1,
          CatalystSplitting.Subsets ((pairData c K).k1 i) × Fin ((pairData c K).k1 i))).filter
          (fun x => x.2.2 ∈ x.2.1.1 ∧ (pairData c K).wire1 x.1 x.2.2 = a),
          (fun i => if r = r0 ∧ a.1 = a0 ∧ mono1 c K i = m0 then 3 * B k ^ 4 else 0) x.1 :=
          Finset.sum_le_sum fun x _ => hx x
      _ ≤ (B k * B k) * ∑ i : (pairData c K).T1,
          (if r = r0 ∧ a.1 = a0 ∧ mono1 c K i = m0 then 3 * B k ^ 4 else 0) := by
          refine sum_sigma_fst_le (F := fun i : (pairData c K).T1 =>
            CatalystSplitting.Subsets ((pairData c K).k1 i) × Fin ((pairData c K).k1 i)) _
            Finset.univ (fun _ => Finset.univ) (fun x _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
            (fun i => if r = r0 ∧ a.1 = a0 ∧ mono1 c K i = m0 then 3 * B k ^ 4 else 0)
            (B k * B k) (fun i _ => ?_)
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          exact Nat.mul_le_mul ((card_subsets_le _).trans ((Nat.pow_le_pow_right (by norm_num)
            (hk1 i)).trans (two_pow_le_B k))) ((hk1 i).trans (k_le_B k))
      _ ≤ (B k * B k) * (if r = r0 ∧ a.1 = a0 then 3 * B k ^ 4 else 0) := by
          refine Nat.mul_le_mul_left _ ?_
          split_ifs with hra
          · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            · refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_one.mpr fun i hi i' hi' => ?_))
                (by rw [one_mul])
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
              exact mono1_inj (hi.2.2.trans hi'.2.2.symm)
          · exact le_of_eq (Finset.sum_eq_zero fun i _ => by
              rw [ite_eq_right_iff]; exact fun hh => absurd ⟨hh.1, hh.2.1⟩ hra)
      _ ≤ _ := by
          split_ifs
          · have : B k * B k * (3 * B k ^ 4) ≤ B k ^ 7 := by
              have : 3 * B k ^ 6 ≤ B k * B k ^ 6 := Nat.mul_le_mul_right _ (by omega)
              calc B k * B k * (3 * B k ^ 4) = 3 * B k ^ 6 := by ring
                _ ≤ B k * B k ^ 6 := this
                _ = B k ^ 7 := by ring
            exact this
          · simp
  have hterm : ∀ y : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true},
      dW wt o (mul (retFrame c K y) (lit (.ret ⟨K, y⟩))) ≤
        if y.1.1 = r0 ∧ y.1.2.1 = a0 then B k ^ 7 else 0 := by
    intro y
    rw [dW_mul, dW_lit, h.zero_of_noRetM _ (fun _ _ _ _ _ => by simp), mul_zero, add_zero, cntW_lit]
    simp only [wt, toPos, lit, List.length_singleton, mul_one]
    unfold retFrame
    split
    · rename_i hr; rw [← hr]; exact hm1 _ _
    · rename_i hr; rw [← hr]; exact hm1 _ _
    · exact le_of_eq_of_le (dW_eq_zero_of_reads (reads_m2AtR_gen c _ _ _
        (fun i S u => noRetM_recvOr K (fun _ _ _ _ => by simp) _) (noRetM_mInR K)) h.zero_of_noRetM)
        (Nat.zero_le _)
    · exact le_of_eq_of_le (dW_eq_zero_of_reads (reads_m2AtR_gen c _ _ _
        (fun i S u => noRetM_recvOr K (fun _ _ _ _ => by simp) _) (noRetM_mInR K)) h.zero_of_noRetM)
        (Nat.zero_le _)
  unfold retWriter
  rw [dW_sum_map, sum_toList_map]
  calc _ ≤ ∑ y : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true},
        (if y.1.1 = r0 ∧ y.1.2.1 = a0 then B k ^ 7 else 0) := Finset.sum_le_sum fun y _ => hterm y
    _ = (Finset.univ.filter fun y : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true} =>
          y.1.1 = r0 ∧ y.1.2.1 = a0).card * B k ^ 7 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ 1 * B k ^ 7 := by
        refine Nat.mul_le_mul_right _ (Finset.card_le_one.mpr fun y hy y' hy' => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
        exact Subtype.ext (Prod.ext (hy.1.trans hy'.1.symm) (Subtype.ext (hy.2.trans hy'.2.symm)))
    _ = _ := one_mul _

end M1

/-! ## The next merged bank -/

section NextBank

/-- Merged bank `K+1` is `D_combined^{(K+1)}` (if pair `K+1` exists) followed
by the retired-frame writer of pair `K`. -/
theorem symBanks_next (K : Fin (nPairs c)) {p : Poly (Sym c)}
    (hp : (symBanks c)[K.1 + 1]? = some p) :
    p = (if h : K.1 + 1 < nPairs c then dCombSym c ⟨K.1 + 1, h⟩ else []) ++ retWriter c K := by
  rcases Nat.lt_or_ge (K.1 + 1) (nPairs c) with hj | hj
  · rw [symBanks_getElem_lt c hj] at hp
    cases hp
    rw [dif_pos hj]
    unfold symBank
    rw [dif_neg (by simp)]
    have e : (⟨K.1 + 1 - 1, by omega⟩ : Fin (nPairs c)) = K := Fin.ext (by simp)
    rw [e]
  · have hK := K.2
    have : K.1 + 1 = nPairs c := by omega
    rw [this, symBanks_getElem_last] at hp
    cases hp
    rw [dif_neg (by omega), List.nil_append]
    unfold symLast
    rw [dif_pos (by omega)]
    have e : (⟨nPairs c - 1, by omega⟩ : Fin (nPairs c)) = K := Fin.ext (by simp; omega)
    rw [e]

theorem dD_next_of_m1Loc {K : Fin (nPairs c)} {o : Sym c → ℕ} {r0 : Ret} {a0 : c.Register}
    {m0 : Mono} (h : M1Loc o K r0 a0 m0) {k : ℕ} (hk : DegreeLE c k) {p : Poly (Sym c)}
    (hp : (symBanks c)[K.1 + 1]? = some p) : dW wt o p ≤ B k ^ 7 := by
  rw [symBanks_next K hp, dW_append]
  have e : dW wt o (if h : K.1 + 1 < nPairs c then dCombSym c ⟨K.1 + 1, h⟩ else []) = 0 := by
    split_ifs
    · exact dD_dCombSym_of_m1Loc h _
    · rfl
  rw [e, zero_add]
  exact dD_retWriter_of_m1Loc h hk

theorem dD_next_of_m2Loc {K : Fin (nPairs c)} {o : Sym c → ℕ} {i2 : (pairData c K).T2} {N : ℕ}
    (h : M2Loc K o i2 N) {k : ℕ} (hk : DegreeLE c k)
    (hD : ∀ a, o (pairPos c K (.data a)) = 0)
    (hP1 : ∀ (hK : K.1 + 1 < nPairs c) w, o (pairPos c ⟨K.1 + 1, hK⟩ w) = 0)
    (hO1 : ∀ (hK : K.1 + 1 < nPairs c) w, o (ownSym c ⟨K.1 + 1, hK⟩ w) = 0)
    (hR : ∀ r a m i (w : PairWire (pairData c K)),
      ((∃ T j, w = .outer1 i (T, j)) ∨ ∃ q, w = (pairData c K).labelLit1 i q) →
        o (recvOr c K (.retM r K.1 a m) w) = 0) (hRet : ∀ y, o (.ret y) = 0)
    {p : Poly (Sym c)} (hp : (symBanks c)[K.1 + 1]? = some p) :
    dW wt o p ≤ B k ^ 40 * N * A c (site2 K i2) * S2 c (site2 K i2) := by
  have hB := B_ge k
  rw [symBanks_next K hp, dW_append]
  have h2 := dD_retWriter_next h hk hR hRet
  set X := N * A c (site2 K i2) * S2 c (site2 K i2) with hX
  have e : ∀ n, B k ^ n * N * A c (site2 K i2) * S2 c (site2 K i2) = B k ^ n * X := fun n => by
    rw [hX]; ring
  rw [e] at h2 ⊢
  have hb : ∀ n, n ≤ 38 → B k ^ n ≤ B k ^ 38 := fun n hn => B_pow_mono k hn
  split_ifs with hK
  · unfold dCombSym
    rw [dW_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have e1 := dD_κ1SwSym_next h hk hD hK (hP1 hK) (hO1 hK)
    have e2 := dD_innerSwSym_next h hk hD hK (hP1 hK)
    have e3 := dD_labWriteSym_next h hk hD hK (hP1 hK) (hO1 hK)
    rw [e] at e1 e2 e3
    have f1 := Nat.mul_le_mul_right X (hb 23 (by norm_num))
    have f2 := Nat.mul_le_mul_right X (hb 17 (by norm_num))
    have f3 : 4 * (B k ^ 38 * X) ≤ B k ^ 40 * X := by
      have : 4 * B k ^ 38 ≤ B k ^ 40 := by
        have : 4 ≤ B k ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hB 2)
        calc 4 * B k ^ 38 ≤ B k ^ 2 * B k ^ 38 := Nat.mul_le_mul_right _ this
          _ = B k ^ 40 := by ring
      calc 4 * (B k ^ 38 * X) = (4 * B k ^ 38) * X := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ this
    omega
  · rw [dW_nil, zero_add]
    exact h2.trans (Nat.mul_le_mul_right _ (B_pow_mono k (by norm_num)))

end NextBank

end

end DepthReduction.Manuscript.Merge.Inc
