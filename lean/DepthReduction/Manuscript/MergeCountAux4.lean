module

public import DepthReduction.Manuscript.MergeCountAux3

/-! # Monomial count of one merge pass: the label switches (helper for `lem:count`)

Helper for `Manuscript.MergeCount` (arXiv v1, counting.tex,
`lem:count`, "Monomial count")
section 12.

* `cnt_labelSym_le`: the label `v_p` of a position of `M_1^{(J)}` has
  `≤ B^21 Σ_{v ∈ N[M_1]} A(v)^2` monomials (`a_in` reads the `M_2^{(J-1)}`
  containing the wire, which are neighbors of `M_1^{(J)}`);
* `cnt_κ1SwSym_le`: the `κ_1` label switches `Σ v_p G_{i,T}` of block `J`
  have `≤ B^45 Σ_{M_1} Gw(M_1)` monomials (`G` reads two `κ_1` wires through
  their copies or their shifts `Φ`, each `O(A(M_1))`);
* `cnt_innerSwSym_le`: the inner label switches have
  `≤ B^31 (Σ_{M_1} Gw(M_1) + Σ_{M_2} Gw(M_2))` monomials.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge.Count

open Circuit Bank Pair PairData Width

noncomputable section

section Labels

variable {c : ActiveChain}

theorem sum_A2_le_S2 {T : Type*} (f : T → OccurrenceGraph.Site c.banks) (hf : Function.Injective f)
    (s : Finset T) (u : OccurrenceGraph.Site c.banks) (h : ∀ x ∈ s, f x ∈ nbr c u) :
    ∑ x ∈ s, A c (f x) ^ 2 ≤ S2 c u := by
  classical
  unfold S2
  rw [← Finset.sum_image (f := fun v => A c v ^ 2) (s := s) (g := f) (fun x _ y _ e => hf e)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv; exact h x hx) (fun _ _ _ => Nat.zero_le _)

/-- Every `M_2` of the previous pair containing the register wire `a` is a
neighbor of `u`. -/
def PrevNbr (J : ℕ) (a : c.Register) (u : OccurrenceGraph.Site c.banks) : Prop :=
  ∀ J' : ℕ, J' + 1 = J → ∀ (i2 : (pairData c J').T2) (q), ((pairData c J').wire2 i2 q).1 = a →
    site2 J' i2 ∈ nbr c u

theorem prevNbr_of_cut {J : ℕ} {i1 : (pairData c J).T1} {p : Fin ((pairData c J).k1 i1)}
    (hc : c.cut (2 * J) ((pairData c J).wire1 i1 p).1.1 = true) :
    PrevNbr J ((pairData c J).wire1 i1 p).1 (site1 J i1) := by
  intro J' hJ' i2 q hq
  subst hJ'
  apply mem_nbr_of_forward'
  refine ⟨by simp only [site1_fst, site2_fst]; ring, ((pairData c J').wire2 i2 q).1.1,
    wire2_mem_term J' i2 q, ?_, ?_⟩
  · rw [hq]; simpa only [site1_fst] using hc
  · rw [hq]; exact wire1_mem_term _ i1 p

theorem cnt_aInSym_le {k : ℕ} (hk : DegreeLE c k) (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J)
    (ctx : LabelCtx) (u : OccurrenceGraph.Site c.banks) (hu : PrevNbr J a.1 u) :
    cnt (aInSym c J hJ a ctx) ≤ 1 + B k ^ 20 * S2 c u := by
  cases J with
  | zero => simp [aInSym]
  | succ J' =>
    simp only [aInSym]
    split
    · rename_i h
      unfold cnt
      rw [cntW_append, cntW_lit, wt_pairPos]
      refine Nat.add_le_add_left ((cnt_m2AtR_le ⟨J', by omega⟩ hk _ _).trans
        (Nat.mul_le_mul_left _ ?_)) 1
      apply sum_A2_le_S2 (site2 J') (site2_injective J')
      intro i2 hi2
      obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hi2).2
      exact hu J' rfl i2 q (by rw [hq]; rfl)
    · simp

theorem cnt_v0Sym_le {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c)) (a : (pairData c J).Y)
    (ctx : LabelCtx) (u : OccurrenceGraph.Site c.banks) (hu : PrevNbr J a.1 u) :
    cnt (v0Sym c J a ctx) ≤ 2 + B k ^ 20 * S2 c u := by
  unfold v0Sym cnt
  rw [cntW_append, cntW_lit, wt_pairPos]
  have := cnt_aInSym_le hk J J.2 a ctx u hu
  unfold cnt at this
  omega

theorem two_add_le {k s : ℕ} (hs : 1 ≤ s) : 2 + B k ^ 20 * s ≤ B k ^ 21 * s := by
  have hB := B_ge k
  have : 2 * B k ^ 20 ≤ B k ^ 21 := le_mul_pow 20 (by omega)
  have h1 : 1 ≤ B k ^ 20 := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- The label `v_p` of a position of `M_1^{(J)}`. -/
theorem cnt_labelSym_le {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c)) (i : (pairData c J).T1)
    (p : Fin ((pairData c J).k1 i)) :
    cnt (labelSym c J i p) ≤ B k ^ 21 * S2 c (site1 J i) := by
  refine le_trans ?_ (two_add_le (one_le_S2 _))
  unfold labelSym
  split
  · rename_i h
    exact cnt_v0Sym_le hk J _ _ _ (prevNbr_of_cut (ySide_y0.mp h))
  · unfold cnt; rw [cntW_lit, wt_pairPos]; omega

end Labels

/-! ## The `κ_1` label switches -/

section Kappa1

variable {c : ActiveChain}

theorem cntW_edgePoly_le {R W : Type} [Fintype R] [DecidableEq R] (π : Finset (R × R)) (z : R → W)
    (v : W → ℕ) (M : ℕ) (h : ∀ r, v (z r) ≤ M) : cntW v (edgePoly π z) ≤ π.card * (M * M) := by
  unfold edgePoly quadPoly cntW
  rw [List.map_map, List.map_map]
  refine (sum_map_le _ _ (fun _ => M * M) fun e _ => ?_).trans ?_
  · simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    exact Nat.mul_le_mul (h _) (h _)
  · rw [List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_toList]

theorem ownSym_outer1 (J : Fin (nPairs c)) (i : (pairData c J).T1) (w) :
    ownSym c J (.outer1 i w) = .all ⟨J, ⟨.outer1 i w, rfl⟩⟩ := by
  simp [ownSym, isCopied, PairWire.isData, PairWire.dataY]

theorem ownSym_lab (J : Fin (nPairs c)) (a) :
    ownSym c J (.lab a) = .all ⟨J, ⟨.lab a, rfl⟩⟩ := by
  simp [ownSym, isCopied, PairWire.isData, PairWire.dataY]

theorem reads_Φ_inner (P : PairData) (w : PairWire P) :
    Reads (P.Φ w) fun w' => isCopied w' = false := by
  unfold Φ
  refine reads_sum_map fun z _ => reads_mono (reads_edgePoly _ _) fun w' ⟨j, hj⟩ => ?_
  rw [hj]; rfl

/-- `G_{i,T}` read in block `J` (its `κ_1` wires as the parity of their copies). -/
theorem cnt_G_le {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c)) (i : (pairData c J).T1) (T) :
    cnt (rename (ownSym c J) ((pairData c J).G i T)) ≤ B k ^ 22 * A c (site1 J i) ^ 2 := by
  unfold cnt G
  rw [cntW_rename, cntW_subst]
  have hA := one_le_A (c := c) (site1 J i)
  have hB := B_ge k
  have hM : ∀ j, cntW (wt ∘ ownSym c J) (lit ((pairData c J).k1coord i T j) ++
      (pairData c J).Φ ((pairData c J).k1coord i T j)) ≤ B k ^ 10 * A c (site1 J i) := by
    intro j
    rw [cntW_append, cntW_lit, cntW_of_reads (wt ∘ ownSym c J) (reads_mono (reads_Φ_inner _ _)
      fun w' h => wt_ownSym_of J w' h)]
    simp only [Function.comp_apply, k1coord, ownSym_outer1]
    have e1 := wt_all_le (c := c) ⟨J, ⟨.outer1 i (T, j), rfl⟩⟩
    have e2 := receivers_outer1_le hk J i (T, j)
    have e3 := length_Φ_le hk J i (T, j)
    have e4 := card_adjOf_le J i
    have hkB := k_le_B k
    generalize A c (site1 J i) = a at *
    generalize B k = b at *
    have f : 2 + 4 * b + b ^ 9 ≤ b ^ 10 := by
      have : 4 * b ^ 1 ≤ b ^ 2 := le_mul_pow 1 (by omega)
      have : 2 * b ^ 2 ≤ b ^ 3 := le_mul_pow 2 (by omega)
      have : 1 * b ^ 3 ≤ b ^ 9 := by
        simp only [one_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * b ^ 9 ≤ b ^ 10 := le_mul_pow 9 (by omega)
      simp only [pow_one, one_mul] at *
      omega
    have : (2 + 4 * b + b ^ 9) * a ≤ b ^ 10 * a := Nat.mul_le_mul_right _ f
    nlinarith
  refine (cntW_edgePoly_le _ id _ _ hM).trans ?_
  have hπ : (dqEdges ((pairData c J).catK1 i T)).card ≤ B k ^ 2 :=
    (Finset.card_le_univ _).trans (by
      rw [Fintype.card_prod]
      exact (card_zmod_sq_le (k1_le hk J i)).trans (four_pow_le_B k))
  calc _ ≤ B k ^ 2 * (B k ^ 10 * A c (site1 J i) * (B k ^ 10 * A c (site1 J i))) :=
        Nat.mul_le_mul_right _ hπ
    _ = _ := by ring

/-- **The `κ_1` label switches** of block `J`. -/
theorem cnt_κ1SwSym_le {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c)) :
    cnt (κ1SwSym c J) ≤ B k ^ 45 * ∑ i : (pairData c J).T1, Gw c (site1 J i) := by
  unfold κ1SwSym
  unfold cnt
  rw [cntW_sum_map, sum_toList_map]
  calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Σ i : (pairData c J).T1,
          CatalystSplitting.Subsets ((pairData c J).k1 i) × Fin ((pairData c J).k1 i))).filter
          (fun x => x.2.2 ∈ x.2.1.1), (fun i => B k ^ 43 * Gw c (site1 J i)) x.1 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [cntW_mul]
        have e1 := cnt_labelSym_le hk J x.1 x.2.2
        have e2 := cnt_G_le hk J x.1 x.2.1
        unfold cnt at e1 e2
        calc _ ≤ B k ^ 21 * S2 c (site1 J x.1) * (B k ^ 22 * A c (site1 J x.1) ^ 2) :=
              Nat.mul_le_mul e1 e2
          _ = B k ^ 43 * Gw c (site1 J x.1) := by unfold Gw; ring
    _ ≤ (B k * B k) * ∑ i : (pairData c J).T1, (fun i => B k ^ 43 * Gw c (site1 J i)) i := by
        refine sum_sigma_fst_le (F := fun i : (pairData c J).T1 =>
          CatalystSplitting.Subsets ((pairData c J).k1 i) × Fin ((pairData c J).k1 i)) _
          Finset.univ (fun _ => Finset.univ) (fun x _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          (fun i => B k ^ 43 * Gw c (site1 J i)) (B k * B k) (fun i _ => ?_)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_le_mul ((card_subsets_le _).trans ((Nat.pow_le_pow_right (by norm_num)
          (k1_le hk J i)).trans (two_pow_le_B k))) ((k1_le hk J i).trans (k_le_B k))
    _ = _ := by rw [← Finset.mul_sum]; ring

end Kappa1

/-! ## The inner label switches -/

section Inner

variable {c : ActiveChain}

/-- `Σ_{M_2} Σ_{M_1 ∈ adj M_2} f(M_1) = Σ_{M_1} #{adjacent M_2} f(M_1)`. -/
theorem sum_adjSet_comm (K : ℕ) (f : (pairData c K).T1 → ℕ) :
    ∑ i2 : (pairData c K).T2, ∑ i1 ∈ adjSet (pairData c K) i2, f i1 =
      ∑ i1 : (pairData c K).T1, (adjOf K i1).card * f i1 := by
  classical
  have h : ∀ i2 : (pairData c K).T2, ∑ i1 ∈ adjSet (pairData c K) i2, f i1 =
      ∑ i1 : (pairData c K).T1, if i1 ∈ adjSet (pairData c K) i2 then f i1 else 0 := fun i2 => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i1 _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rfl

/-- The switches of the literal slots of a factor. -/
def gSw (J : Fin (nPairs c)) (l : Lit (pairData c J)) : ℕ := ∑ q : Fin l.t, cnt (switchSymL c J l q)

theorem gSw_native (J : Fin (nPairs c)) (l : Lit (pairData c J)) (h : litSrc l = none) :
    gSw J l ≤ 3 := by
  cases l with
  | beta1 a =>
    show ∑ q : Fin 1, cnt (switchSymL c J (.beta1 a) q) ≤ 3
    simp [switchSymL, cnt, wt_pairPos]
  | erase a => simp [gSw, switchSymL, Lit.t, cnt]
  | alpha2 a =>
    show ∑ q : Fin 1, cnt (switchSymL c J (.alpha2 a) q) ≤ 3
    simp [switchSymL, cnt, wt_pairPos]
  | pair => simp [litSrc] at h
  | edge => simp [litSrc] at h

theorem gSw_src {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c)) (l : Lit (pairData c J)) (i1)
    (h : litSrc l = some i1) : gSw J l ≤ B k ^ 21 * S2 c (site1 J i1) := by
  cases l with
  | beta1 a => simp [litSrc] at h
  | erase a => simp [litSrc] at h
  | alpha2 a => simp [litSrc] at h
  | pair i1' T u =>
    simp only [gSw, switchSymL]
    simp [cnt]
  | edge i1' T u v p =>
    simp only [litSrc, Option.some.injEq] at h
    subst h
    show ∑ q : Fin 3, cnt (switchSymL c J (.edge i1' T u v p) q) ≤ _
    rw [Fin.sum_univ_three]
    have := cnt_labelSym_le hk J i1' p
    simpa [switchSymL, cnt] using this

theorem sum_slotIdx_le (P : PairData) (F : (x : P.InnerIdx) → Fin (P.tOf x) → ℕ) :
    ∑ z : P.SlotIdx, F z.1 z.2.2 ≤ 32 * ∑ x : P.InnerIdx, ∑ q, F x q := by
  rw [show (∑ z : P.SlotIdx, F z.1 z.2.2) = ∑ x : P.InnerIdx,
      ∑ y : CatalystSplitting.Subsets (P.tOf x + 2) × Fin (P.tOf x), F x y.2 from
    Fintype.sum_sigma _, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
  refine Nat.mul_le_mul ?_ le_rfl
  have ht : P.tOf x ≤ 3 := lit_t_le P _
  exact (card_subsets_le _).trans ((Nat.pow_le_pow_right (by norm_num)
    (show P.tOf x + 2 ≤ 5 by omega)).trans (by norm_num))

/-- **The inner label switches** of block `J`. -/
theorem cnt_innerSwSym_le {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c)) :
    cnt (innerSwSym c J) ≤ B k ^ 31 * (∑ i : (pairData c J).T1, Gw c (site1 J i) +
      ∑ i : (pairData c J).T2, Gw c (site2 J i)) := by
  set P := pairData c J with hP
  have hk1 := k1_le hk J
  have hk2 := k2_le hk J
  have hB := B_ge k
  have h2 := two_pow_le_B k
  have h4 := four_pow_le_B k
  have hkB := k_le_B k
  unfold innerSwSym
  unfold cnt
  rw [cntW_sum_map, sum_toList_map]
  -- each term: switch × Δq
  have hterm : ∀ z : P.SlotIdx, cntW wt (mul (switchSym c J z.1 z.2.2)
      (rename (pairPos c J) (dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1)))) ≤
      1024 * cnt (switchSym c J z.1 z.2.2) := by
    intro z
    rw [cntW_mul, mul_comm]
    refine Nat.mul_le_mul_right _ ?_
    rw [← cnt, cnt_rename_wt1 _ (wt_pairPos J)]
    exact (length_edgePoly_le _ _).trans ((card_zmod_sq_le (K := 5) (by
      have := lit_t_le P (P.litOf z.1); simp only [tOf]; omega)).trans (by norm_num))
  have hsum : ∑ z ∈ (Finset.univ : Finset P.SlotIdx).filter (fun z => z.2.2.succ.succ ∈ z.2.1.1),
      cntW wt (mul (switchSym c J z.1 z.2.2)
        (rename (pairPos c J) (dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1)))) ≤
      1024 * (32 * ∑ x : P.InnerIdx, gSw J (P.litOf x)) := by
    refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)).trans ?_
    exact sum_slotIdx_le P (fun x q => cnt (switchSym c J x q))
  refine hsum.trans ?_
  -- the factors of `h'`
  have hx : ∑ x : P.InnerIdx, gSw J (P.litOf x) = ∑ i2 : P.T2,
      ∑ S : CatalystSplitting.Subsets (P.k2 i2), ∑ _τ : P.Tau i2 S,
      ((P.hPrime i2 S).map (gSw J)).sum := by
    simp only [InnerIdx, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun S _ =>
      Finset.sum_congr rfl fun τ _ => ?_
    simp only [litOf, List.get_eq_getElem]
    exact Fin.sum_univ_fun_getElem _ (gSw J)
  rw [hx]
  have hQ : 2 ^ k * (2 ^ k + 4 ^ k * k) ≤ B k ^ 5 := by
    have e2 : 2 ^ k + 4 ^ k * k ≤ B k ^ 4 := by
      have := Nat.mul_le_mul h4 hkB
      have := quad_bound (b := B k) (by omega)
      have : B k ^ 2 * B k = B k * B k ^ 2 := by ring
      nlinarith
    calc _ ≤ B k * B k ^ 4 := Nat.mul_le_mul h2 e2
      _ = _ := by ring
  have hper : ∀ i2 : P.T2, ∑ S : CatalystSplitting.Subsets (P.k2 i2), ∑ _τ : P.Tau i2 S,
      ((P.hPrime i2 S).map (gSw J)).sum ≤
      B k ^ 2 * (B k ^ 2 + B k ^ 26 * ∑ i1 ∈ adjSet P i2, S2 c (site1 J i1)) := by
    intro i2
    have hone : ∀ S : CatalystSplitting.Subsets (P.k2 i2), ((P.hPrime i2 S).map (gSw J)).sum ≤
        B k ^ 2 + B k ^ 26 * ∑ i1 ∈ adjSet P i2, S2 c (site1 J i1) := by
      intro S
      refine (sum_hPrime_le hk1 i2 (hk2 i2) S (gSw J) 3 (fun i1 => B k ^ 21 * S2 c (site1 J i1))
        (fun l hl => gSw_native J l hl) (fun l i1 hl => gSw_src hk J l i1 hl)).trans ?_
      have e1 : 3 * k * 3 ≤ B k ^ 2 := by nlinarith
      calc 3 * k * 3 + 2 ^ k * (2 ^ k + 4 ^ k * k) *
            ∑ i1 ∈ adjSet P i2, B k ^ 21 * S2 c (site1 J i1)
          ≤ B k ^ 2 + B k ^ 5 * ∑ i1 ∈ adjSet P i2, B k ^ 21 * S2 c (site1 J i1) :=
            Nat.add_le_add e1 (Nat.mul_le_mul_right _ hQ)
        _ = _ := by rw [← Finset.mul_sum]; ring
    calc _ ≤ ∑ S : CatalystSplitting.Subsets (P.k2 i2), ∑ _τ : P.Tau i2 S,
          (B k ^ 2 + B k ^ 26 * ∑ i1 ∈ adjSet P i2, S2 c (site1 J i1)) :=
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun _ _ => hone S
      _ ≤ ∑ _S : CatalystSplitting.Subsets (P.k2 i2),
          B k * (B k ^ 2 + B k ^ 26 * ∑ i1 ∈ adjSet P i2, S2 c (site1 J i1)) :=
          Finset.sum_le_sum fun S _ => by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            exact Nat.mul_le_mul_right _ ((card_tau_le i2 (hk2 i2) S).trans h2)
      _ ≤ B k * (B k * (B k ^ 2 + B k ^ 26 * ∑ i1 ∈ adjSet P i2, S2 c (site1 J i1))) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((card_subsets_le _).trans
            ((Nat.pow_le_pow_right (by norm_num) (hk2 i2)).trans h2))
      _ = _ := by ring
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i2 _ => hper i2))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_adjSet_comm]
  have g1 : ∑ i1 : P.T1, (adjOf (c := c) J i1).card * S2 c (site1 J i1) ≤
      ∑ i : P.T1, Gw c (site1 J i) := Finset.sum_le_sum fun i1 _ =>
    (Nat.mul_le_mul_right _ (card_adjOf_le J i1)).trans (A_mul_S2_le_Gw _)
  have g2 : ∑ _i2 : P.T2, B k ^ 2 ≤ B k ^ 2 * ∑ i : P.T2, Gw c (site2 J i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (one_le_Gw _)
  generalize ∑ i : P.T1, Gw c (site1 J i) = X at *
  generalize ∑ i : P.T2, Gw c (site2 J i) = Y at *
  generalize ∑ i1 : P.T1, (adjOf (c := c) J i1).card * S2 c (site1 J i1) = Z at *
  generalize ∑ _i2 : P.T2, B k ^ 2 = W at *
  have hb : 1024 * 32 ≤ B k ^ 2 := by nlinarith
  calc 1024 * (32 * (B k ^ 2 * (W + B k ^ 26 * Z)))
      ≤ B k ^ 2 * (B k ^ 2 * (B k ^ 2 * Y + B k ^ 26 * X)) := by
        have := Nat.mul_le_mul_right (B k ^ 2 * (W + B k ^ 26 * Z)) hb
        have h' : B k ^ 2 * (W + B k ^ 26 * Z) ≤ B k ^ 2 * (B k ^ 2 * Y + B k ^ 26 * X) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add g2 (Nat.mul_le_mul_left _ g1))
        calc _ = 1024 * 32 * (B k ^ 2 * (W + B k ^ 26 * Z)) := by ring
          _ ≤ B k ^ 2 * (B k ^ 2 * (W + B k ^ 26 * Z)) := this
          _ ≤ _ := Nat.mul_le_mul_left _ h'
    _ ≤ B k ^ 2 * (B k ^ 2 * (B k ^ 27 * Y + B k ^ 27 * X)) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_))
        · exact Nat.mul_le_mul_right _ (B_pow_mono k (by norm_num))
        · exact Nat.mul_le_mul_right _ (B_pow_mono k (by norm_num))
    _ = B k ^ 31 * (X + Y) := by ring

end Inner

end

end DepthReduction.Manuscript.Merge.Count
