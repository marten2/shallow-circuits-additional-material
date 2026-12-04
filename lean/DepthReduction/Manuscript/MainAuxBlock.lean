module

public import DepthReduction.Manuscript.MainAuxNext

/-! # Occurrences of a record wire in its own merged block (helper for `lem:count`)

Helper for `Manuscript.MainAuxIncidence` (arXiv v1,
counting.tex, `lem:count`, "a' ≤ K a^4"). A record wire `w0` of pair `K`
(`κ_1`, `κ_2`, `κ_in`, `W_1^{pre}`, `W_lab`) and its copies are read in merged
block `K` only by `D_combined^{(K)}`:

* a `κ_1(M_1)` coordinate (through all its copies) by the switches
  `v_p G_{M_1,T}`: `≤ B^36 S2(M_1) A(M_1) ≤ B^36 a^4` monomials
  (`dD_own_outer1`);
* an inner coordinate of a factor with source `M_1` by the shift `Φ` inside
  `G_{M_1,T}` and by the inner switch of its own factor (`dD_own_inner`);
* a label target `t_a` by its label write `v_0(a) t_a` (`dD_own_lab`);
* `κ_2` and `W_1^{pre}` not at all (`dD_own_zero`).

`Men v s` says that the symbol `s` mentions the pair wire `v` (as itself,
through all its copies, or through one copy).
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge.Inc

open Circuit Bank Pair PairData Width _root_.DepthReduction.Manuscript.Merge.Count

noncomputable section

variable {c : ActiveChain}

/-! ## Symbols mentioning a pair wire -/

section Men

/-- The symbol `s` mentions the pair wire `v`. -/
def Men (v : PairRes c) (s : Sym c) : Prop := s = .wire v ∨ s = .all v ∨ ∃ d, s = .recv v d

theorem men_dataPosN {v : PairRes c} (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J)
    (h : Men v (dataPosN c J hJ a)) : v.2.1.readSet = false := by
  cases J with
  | zero => simp [dataPosN, Men] at h
  | succ J =>
    simp only [dataPosN] at h
    split at h
    · rcases h with h | h | ⟨d, h⟩
      · simp only [Sym.wire.injEq] at h; subst h; rfl
      · simp at h
      · simp at h
    · simp [Men] at h

/-- `pairPos` mentions a wire of the same pair, or a never-read work wire. -/
theorem men_pairPos {v : PairRes c} {K : Fin (nPairs c)} {w : PairWire (pairData c K)}
    (h : Men v (pairPos c K w)) :
    v.2.1.readSet = false ∨ ∃ hw : w.isData = false, v = ⟨K, ⟨w, hw⟩⟩ := by
  by_cases hd : w.isData = false
  · rw [pairPos_of_isData_false K hd] at h
    rcases h with h | h | ⟨d, h⟩
    · simp only [Sym.wire.injEq] at h; exact Or.inr ⟨hd, h.symm⟩
    · simp at h
    · simp at h
  · cases w with
    | data a => exact Or.inl (men_dataPosN _ _ _ h)
    | _ => simp [PairWire.isData, PairWire.dataY] at hd

/-- The wires mentioned by a symbol of pair `K`. -/
def PairAt (K : Fin (nPairs c)) (s : Sym c) : Prop :=
  ∀ v : PairRes c, Men v s → v.1 = K ∨ v.2.1.readSet = false

theorem pairAt_pairPos (K : Fin (nPairs c)) (w) : PairAt K (pairPos c K w) := by
  intro v hv
  rcases men_pairPos hv with h | ⟨_, rfl⟩
  · exact Or.inr h
  · exact Or.inl rfl

theorem pairAt_recvOr (K : Fin (nPairs c)) (d) (w) : PairAt K (recvOr c K d w) := by
  intro v hv
  unfold recvOr at hv
  split at hv
  · rcases hv with h | h | ⟨d', h⟩
    · simp at h
    · simp at h
    · simp only [Sym.recv.injEq] at h; rw [← h.1]; exact Or.inl rfl
  · exact pairAt_pairPos K w v hv

theorem pairAt_ownSym (K : Fin (nPairs c)) (w) : PairAt K (ownSym c K w) := by
  intro v hv
  unfold ownSym at hv
  split at hv
  · rcases hv with h | h | ⟨d', h⟩
    · simp at h
    · simp only [Sym.all.injEq] at h; rw [← h]; exact Or.inl rfl
    · simp at h
  · exact pairAt_pairPos K w v hv

theorem pairAt_mInR (K : Fin (nPairs c)) (f Sin) : Reads (mInR c K f Sin) (PairAt K) :=
  reads_rename _ fun w => pairAt_recvOr K _ w

theorem not_men_of_pairAt {K K' : Fin (nPairs c)} {v : PairRes c} (hv : v.1 = K)
    (hr : v.2.1.readSet = true) (hK : K' ≠ K) {s : Sym c} (h : PairAt K' s) : ¬ Men v s := by
  intro hm
  rcases h v hm with h | h
  · exact hK (h.symm.trans hv)
  · rw [hr] at h; cases h

theorem prevOK_of {K K' : Fin (nPairs c)} {v : PairRes c} (hv : v.1 = K) (hr : v.2.1.readSet = true)
    (hK : K' ≠ K) : PrevOK c (fun s => ¬ Men v s) K' where
  data _ := not_men_of_pairAt hv hr hK (pairAt_pairPos _ _)
  k2 _ _ _ _ _ _ := not_men_of_pairAt hv hr hK (pairAt_recvOr _ _ _)
  inner f Sin := reads_mono (pairAt_mInR K' f Sin) fun _ h => not_men_of_pairAt hv hr hK h

/-- The labels of pair `K` mention no record wire of pair `K`. -/
theorem labOK_of {K : Fin (nPairs c)} {v : PairRes c} (hv : v.1 = K) (hr : v.2.1.readSet = true) :
    LabOK c (fun s => ¬ Men v s) K where
  port a hm := by
    rcases men_pairPos hm with h | ⟨_, rfl⟩
    · rw [hr] at h; cases h
    · simp [PairWire.readSet] at hr
  data a hm := by
    rcases men_pairPos hm with h | ⟨hw, _⟩
    · rw [hr] at h; cases h
    · simp [PairWire.isData, PairWire.dataY] at hw
  prev K' hK' := prevOK_of hv hr (fun e => by rw [e] at hK'; omega)

/-- The retired-frame writer of another pair mentions no record wire of
pair `K`. -/
theorem retOK_of {K K' : Fin (nPairs c)} {v : PairRes c} (hv : v.1 = K)
    (hr : v.2.1.readSet = true) (hK : K' ≠ K) : RetOK (fun s => ¬ Men v s) K' where
  m1 _ _ _ _ := not_men_of_pairAt hv hr hK (pairAt_recvOr _ _ _)
  k2 _ _ _ _ _ := not_men_of_pairAt hv hr hK (pairAt_recvOr _ _ _)
  inner f Sin := reads_mono (pairAt_mInR K' f Sin) fun _ h => not_men_of_pairAt hv hr hK h
  ret _ hm := by rcases hm with h | h | ⟨_, h⟩ <;> simp at h

theorem LabOK.mono {P Q : Sym c → Prop} {K : Fin (nPairs c)} (h : LabOK c P K)
    (hPQ : ∀ s, P s → Q s) : LabOK c Q K where
  port a := hPQ _ (h.port a)
  data a := hPQ _ (h.data a)
  prev K' hK' := ⟨fun a => hPQ _ ((h.prev K' hK').data a),
    fun a ctx i2 i S u => hPQ _ ((h.prev K' hK').k2 a ctx i2 i S u),
    fun f Sin => reads_mono ((h.prev K' hK').inner f Sin) hPQ⟩

theorem RetOK.mono {P Q : Sym c → Prop} {K : Fin (nPairs c)} (h : RetOK P K)
    (hPQ : ∀ s, P s → Q s) : RetOK Q K where
  m1 r a m w := hPQ _ (h.m1 r a m w)
  k2 r a i S u := hPQ _ (h.k2 r a i S u)
  inner f Sin := reads_mono (h.inner f Sin) hPQ
  ret x := hPQ _ (h.ret x)

theorem zero_of_men {o : Sym c → ℕ} {v : PairRes c} (hs : ∀ s, o s ≠ 0 → Men v s) (s : Sym c)
    (h : ¬ Men v s) : o s = 0 := by
  by_contra hn; exact h (hs s hn)

end Men

/-! ## The families of `D_combined^{(K)}` -/

section Own

variable {K : Fin (nPairs c)} {o : Sym c → ℕ}

/-- The weight of a shifted `κ_1` coordinate `z + Φ(z)` read in block `K`. -/
theorem cnt_F_le {k : ℕ} (hk : DegreeLE c k) (i : (pairData c K).T1) (T j) :
    cntW (wt ∘ ownSym c K) (lit ((pairData c K).k1coord i T j) ++
      (pairData c K).Φ ((pairData c K).k1coord i T j)) ≤ B k ^ 10 * A c (site1 K i) := by
  have hA := one_le_A (c := c) (site1 K i)
  have hB := B_ge k
  rw [cntW_append, cntW_lit, cntW_of_reads (wt ∘ ownSym c K) (reads_mono (reads_Φ_inner _ _)
    fun w' h => wt_ownSym_of K w' h)]
  simp only [Function.comp_apply, k1coord, ownSym_outer1]
  have e1 := wt_all_le (c := c) ⟨K, ⟨.outer1 i (T, j), rfl⟩⟩
  have e2 := receivers_outer1_le hk K i (T, j)
  have e3 := length_Φ_le hk K i (T, j)
  have e4 := card_adjOf_le K i
  have hkB := k_le_B k
  generalize A c (site1 K i) = a at *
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

/-- `G_{i,T}` read in block `K`: `≤ B^13 D A(M_1)` monomials contain `x`, when
each shifted coordinate `z + Φ(z)` contains it at most `D` times. -/
theorem dD_G_le {k : ℕ} (hk : DegreeLE c k) (i : (pairData c K).T1) (T) (D : ℕ)
    (hD : ∀ j, dW (wt ∘ ownSym c K) (o ∘ ownSym c K) (lit ((pairData c K).k1coord i T j) ++
      (pairData c K).Φ ((pairData c K).k1coord i T j)) ≤ D) :
    dW wt o (rename (ownSym c K) ((pairData c K).G i T)) ≤ B k ^ 13 * (D * A c (site1 K i)) := by
  have hB := B_ge k
  rw [dW_rename]
  unfold PairData.G
  rw [dW_subst]
  refine (dW_edgePoly_le _ id _ _ (B k ^ 10 * A c (site1 K i)) D (fun j => cnt_F_le hk i T j)
    hD).trans ?_
  have hπ : (dqEdges ((pairData c K).catK1 i T)).card ≤ B k ^ 2 :=
    (Finset.card_le_univ _).trans (by
      rw [Fintype.card_prod]
      exact (card_zmod_sq_le (k1_le hk K i)).trans (four_pow_le_B k))
  calc _ ≤ B k ^ 2 * (2 * (D * (B k ^ 10 * A c (site1 K i)))) := Nat.mul_le_mul_right _ hπ
    _ = 2 * B k ^ 12 * (D * A c (site1 K i)) := by ring
    _ ≤ B k * B k ^ 12 * (D * A c (site1 K i)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

/-- The `κ_1` label switches of block `K`. -/
theorem dD_κ1SwSym_own (hlab : LabOK c (fun s => o s = 0) K) {k : ℕ} (hk : DegreeLE c k)
    (D : (pairData c K).T1 → ℕ)
    (hD : ∀ i T j, dW (wt ∘ ownSym c K) (o ∘ ownSym c K) (lit ((pairData c K).k1coord i T j) ++
      (pairData c K).Φ ((pairData c K).k1coord i T j)) ≤ D i) :
    dW wt o (κ1SwSym c K) ≤
      ∑ i : (pairData c K).T1, B k ^ 36 * (S2 c (site1 K i) * A c (site1 K i) * D i) := by
  unfold κ1SwSym
  rw [dW_sum_map, sum_toList_map]
  let g : (pairData c K).T1 → ℕ := fun i => B k ^ 34 * (S2 c (site1 K i) * A c (site1 K i) * D i)
  calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Σ i : (pairData c K).T1,
        CatalystSplitting.Subsets ((pairData c K).k1 i) × Fin ((pairData c K).k1 i))).filter
        (fun x => x.2.2 ∈ x.2.1.1), g x.1 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [dW_mul, dW_eq_zero_of_reads (reads_labelSym_gen K hlab _ _) (fun s h => h), zero_mul,
          zero_add]
        have e1 := cnt_labelSym_le hk K x.1 x.2.2
        have e2 := dD_G_le hk x.1 x.2.1 (D x.1) (fun j => hD x.1 x.2.1 j)
        unfold cnt at e1
        calc _ ≤ B k ^ 21 * S2 c (site1 K x.1) * (B k ^ 13 * (D x.1 * A c (site1 K x.1))) :=
              Nat.mul_le_mul e1 e2
          _ = g x.1 := by simp only [g]; ring
    _ ≤ (B k * B k) * ∑ i : (pairData c K).T1, g i := by
        refine sum_sigma_fst_le (F := fun i : (pairData c K).T1 =>
          CatalystSplitting.Subsets ((pairData c K).k1 i) × Fin ((pairData c K).k1 i)) _
          Finset.univ (fun _ => Finset.univ) (fun x _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          g (B k * B k) (fun i _ => ?_)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_le_mul ((card_subsets_le _).trans ((Nat.pow_le_pow_right (by norm_num)
          (k1_le hk K i)).trans (two_pow_le_B k))) ((k1_le hk K i).trans (k_le_B k))
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [g]; ring

/-- The inner label switches of block `K`. -/
theorem dD_innerSwSym_own (hlab : LabOK c (fun s => o s = 0) K) (E : (pairData c K).InnerIdx → ℕ)
    (hE : ∀ f Sin, dW wt o (rename (pairPos c K)
      (dqR ((pairData c K).catIn f Sin) ((pairData c K).kinCoord f Sin))) ≤ E f) :
    dW wt o (innerSwSym c K) ≤ 32 * ∑ f : (pairData c K).InnerIdx, gSw K ((pairData c K).litOf f) * E f := by
  unfold innerSwSym
  rw [dW_sum_map, sum_toList_map]
  calc _ ≤ ∑ z ∈ (Finset.univ : Finset (pairData c K).SlotIdx).filter
        (fun z => z.2.2.succ.succ ∈ z.2.1.1), cnt (switchSym c K z.1 z.2.2) * E z.1 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [dW_mul, show dW wt o (switchSym c K z.1 z.2.2) = 0 from
          dW_eq_zero_of_reads (reads_switchSymL_gen K hlab _ _) (fun s h => h), zero_mul, zero_add]
        exact Nat.mul_le_mul_left _ (hE _ _)
    _ ≤ ∑ z : (pairData c K).SlotIdx, cnt (switchSym c K z.1 z.2.2) * E z.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ ≤ 32 * ∑ f : (pairData c K).InnerIdx, ∑ q, cnt (switchSym c K f q) * E f :=
        sum_slotIdx_le _ (fun f q => cnt (switchSym c K f q) * E f)
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.sum_mul]
        rfl

/-- The label write of block `K`. -/
theorem dD_labWriteSym_own (hlab : LabOK c (fun s => o s = 0) K) :
    dW wt o (labWriteSym c K) = ∑ a : {a : (pairData c K).Y // (pairData c K).side a = .y0},
      cnt (v0Sym c K a.1 .write) * o (ownSym c K (.lab a)) := by
  unfold labWriteSym
  rw [dW_sum_map, sum_toList_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dW_mul, dW_lit, dW_eq_zero_of_reads (reads_v0Sym_gen K hlab _ _) (fun s h => h), zero_mul,
    zero_add]

end Own

end

end DepthReduction.Manuscript.Merge.Inc
