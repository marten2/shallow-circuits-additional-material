module

public import DepthReduction.Manuscript.Main
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Sqrt

/-! # Exact Clifford+T consequences of the arXiv v1 manuscript -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Assembly
open Paper.Composition (Register)
open scoped Nat

noncomputable section

/-- The row and column weights of a symplectic tableau on `n` qubits are
each at most the ambient dimension `2*n`. -/
theorem Source.sparse_full {n : ℕ} (S : Source n) : S.Sparse (2 * n) := by
  have card : Fintype.card (Seed.Coord n) = 2 * n := by
    rw [← Fintype.card_congr (Seed.Native.Spread.name (n := n))]
    simp only [CliffordFactor.Q, Fintype.card_sum, Fintype.card_fin]
    omega
  have sparse (p : Program (Fin n)) : Seed.Native.Spread.Sparse p (2 * n) := by
    constructor <;> intro i <;> rw [← card] <;> exact Finset.card_le_univ _
  exact ⟨fun st _ => sparse st.clifford, sparse S.last⟩

/-- Fanout part of `cor:const-t`, with an explicit polynomial for
any fixed upper bound `d` on the input T-depth. -/
theorem const_t_fanout {n d : ℕ} (S : Source n) (hd : S.tDepth ≤ d) :
    Paper.implementsWithin S.program depthBound
      (mainPolynomial n d * (2 * n + 2) ^ (mainExponent * (d + 1) ^ 2)) := by
  obtain ⟨a, c, hc, hdepth, hw⟩ := source_reduction S (2 * n) S.sparse_full
  refine ⟨a, c, hc, hdepth, hw.trans ?_⟩
  unfold mainPolynomial
  gcongr

private theorem ordinary_width_polynomial {n K D : ℕ} (shallow : (D + 1) ^ 2 ≤ K * (n + 2).log2) :
    ordinaryPolynomial n D * 2 ^ (ordinaryExponent * (D + 1) ^ 2) ≤
      widthConstant * K ^ 8 * (n + 2) ^ (16 + ordinaryExponent * K) := by
  generalize ordinaryExponent = exponent
  have hlength : D + 1 ≤ K * (n + 2) :=
    (by nlinarith : D + 1 ≤ (D + 1) ^ 2) |>.trans
      (shallow.trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))
  have hpoly : ordinaryPolynomial n D ≤ widthConstant * K ^ 8 * (n + 2) ^ 16 := by
    unfold ordinaryPolynomial mainPolynomial
    calc
      _ ≤ widthConstant * ((n + 2) * (K * (n + 2))) ^ 8 := by gcongr; omega
      _ = _ := by ring
  have hexp : 2 ^ (exponent * (D + 1) ^ 2) ≤ (n + 2) ^ (exponent * K) := by
    calc
      _ ≤ 2 ^ (exponent * (K * (n + 2).log2)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ shallow)
      _ = (2 ^ (n + 2).log2) ^ (exponent * K) := by
        rw [← pow_mul]
        have h : exponent * (K * (n + 2).log2) =
            (n + 2).log2 * (exponent * K) := by ac_rfl
        rw [h]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  rw [pow_add, ← mul_assoc]
  exact Nat.mul_le_mul hpoly hexp

/-- `cor:shallow(i)` with a natural-number depth hypothesis. The factor
`K^8` and the exponent of `n+2` depend only on the fixed threshold `K`. -/
theorem shallow_ordinary {n K : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (shallow : (p.length + 1) ^ 2 ≤ K * (n + 2).log2) :
    Paper.implementsWithin p depthBound
      (widthConstant * K ^ 8 * (n + 2) ^ (16 + ordinaryExponent * K)) := by
  obtain ⟨a, c, hc, hdepth, hw⟩ := main.1 n p ordinary
  exact ⟨a, c, hc, hdepth, hw.trans (ordinary_width_polynomial shallow)⟩

/-- The real-parameter form of `cor:shallow(i)`. An integer ceiling of
the depth constant yields an explicit degree in the input width. -/
theorem shallow_ordinary_of_real {n : ℕ} (p : Program (Fin n)) (C : ℝ)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (shallow : (p.length : ℝ) ≤ C * Real.sqrt (Real.logb 2 ((n : ℝ) + 2))) :
    let K := 2 * (⌈C⌉₊ + 1) ^ 2
    Paper.implementsWithin p depthBound
      (widthConstant * K ^ 8 * (n + 2) ^ (16 + ordinaryExponent * K)) := by
  apply shallow_ordinary p ordinary
  let L := (n + 2).log2
  let x := Real.logb 2 ((n : ℝ) + 2)
  let a : ℝ := (⌈C⌉₊ : ℕ)
  have hL : 1 ≤ L := (Nat.le_log2 (by omega)).2 (by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hx : 1 ≤ x := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h : Real.logb 2 2 ≤ Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    simpa only [x, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hxupper : x ≤ (L : ℝ) + 1 := by
    dsimp only [x]
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).2
    have ht : (n : ℝ) + 2 ≤ (2 : ℝ) ^ (L + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_log2_self (n := n + 2)).le
    rw [← Real.rpow_natCast] at ht
    push_cast at ht
    exact ht
  have hsqrt : 1 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by simpa using hx)
  have hdepth : (p.length : ℝ) + 1 ≤ (a + 1) * Real.sqrt x := by
    calc
      _ ≤ a * Real.sqrt x + Real.sqrt x :=
        add_le_add (shallow.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Real.sqrt_nonneg _))) hsqrt
      _ = _ := by ring
  have hsquare : ((p.length : ℝ) + 1) ^ 2 ≤ (2 * (a + 1) ^ 2) * (L : ℝ) := by
    calc
      _ ≤ ((a + 1) * Real.sqrt x) ^ 2 := pow_le_pow_left₀ (by positivity) hdepth _
      _ = (a + 1) ^ 2 * x := by rw [mul_pow, Real.sq_sqrt (by linarith)]
      _ ≤ (a + 1) ^ 2 * (2 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = _ := by ring
  dsimp only [a, L] at hsquare
  exact_mod_cast hsquare

theorem clean_append {L A : Type} [DecidableEq L] [DecidableEq A] [Fintype A]
    {p q : Program (L ⊕ A)} {a b : Program L}
    (hp : Clean p (run a)) (hq : Clean q (run b)) : Clean (p ++ q) (run (a ++ b)) := by
  obtain ⟨z, hz, hp⟩ := hp
  obtain ⟨w, hw, hq⟩ := hq
  refine ⟨z * w, by rw [norm_mul, hz, hw, mul_one], fun ψ => ?_⟩
  rw [run_append, run_append, hp, run_smul, hq, smul_smul]

private theorem clean_appendWork {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] {p : Program (L ⊕ A)} {U : Ket L → Ket L}
    (h : Clean p U) : Clean (appendWork (B := B) p) U := by
  obtain ⟨z, hz, h⟩ := h
  refine ⟨z, hz, fun ψ => ?_⟩
  calc
    _ = relabel (Equiv.sumAssoc L A B) (cleanInput (A := B) (run p (cleanInput ψ))) := by
      rw [← nested_input (A := A) (B := B) ψ, appendWork, rename_run,
        clean_tensor (A := B), parallel_run, run_nil, ← clean_tensor (A := B)]
    _ = _ := by rw [h, ← cleanInput_smul, nested_input, cleanInput_smul]

private theorem clean_relabel_work {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] {p : Program (L ⊕ A)} {U : Ket L → Ket L} (e : A ≃ B)
    (h : Clean p U) :
    Clean (p.map (Layer.rename (Equiv.sumCongr (Equiv.refl L) e).toEmbedding)) U := by
  let f := Equiv.sumCongr (Equiv.refl L) e
  have clean_eq (ψ : Ket L) : relabel f (cleanInput (A := A) ψ) = cleanInput (A := B) ψ := by
    funext x
    have zeros : (∀ i : A, x (.inr (e i)) = false) ↔ ∀ i : B, x (.inr i) = false :=
      ⟨fun h j => by simpa using h (e.symm j), fun h j => h (e j)⟩
    simp [relabel, cleanInput, Function.comp_def, f, zeros]
  obtain ⟨z, hz, h⟩ := h
  refine ⟨z, hz, fun ψ => ?_⟩
  change run (p.map (Layer.rename f.toEmbedding)) (cleanInput ψ) = _
  rw [← clean_eq ψ, rename_run, h, ← cleanInput_smul, clean_eq, cleanInput_smul]

theorem fixed_workspace {n W : ℕ} {p : Program (Fin n)} {H : ℕ}
    (a : Register) (c : Program (Fin n ⊕ a.Wire)) (hc : Clean c (run p))
    (hd : depth c ≤ H) (hw : Fintype.card (Fin n ⊕ a.Wire) ≤ W) :
    ∃ out : Program (Fin n ⊕ Fin (W - n)), Clean out (run p) ∧ depth out ≤ H := by
  rw [Fintype.card_sum, Fintype.card_fin] at hw
  let spare := W - n - Fintype.card a.Wire
  let e : a.Wire ⊕ Fin spare ≃ Fin (W - n) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin, spare]; omega)
  let out := (appendWork (B := Fin spare) c).map
    (Layer.rename (Equiv.sumCongr (Equiv.refl (Fin n)) e).toEmbedding)
  refine ⟨out, clean_relabel_work e (clean_appendWork hc), ?_⟩
  have hpad : depth (parallel c ([] : Program (Fin spare))) = depth c := by
    rw [parallel_depth]; simp [depth]
  simpa only [out, appendWork, depth, List.length_map] using
    (hpad.symm ▸ hd : depth (parallel c ([] : Program (Fin spare))) ≤ H)


theorem serial_compile {n t r : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (fits : p.length ≤ r * t) :
    Paper.implementsWithin p (r * depthBound)
      (ordinaryPolynomial n t * 2 ^ (ordinaryExponent * (t + 1) ^ 2)) := by
  let W := ordinaryPolynomial n t * 2 ^ (ordinaryExponent * (t + 1) ^ 2)
  have compile (chunk : Program (Fin n)) (ord : ∀ l ∈ chunk, ∀ g ∈ l.gates, Seed.ordinary g)
      (small : chunk.length ≤ t) :
      ∃ out : Program (Fin n ⊕ Fin (W - n)), Clean out (run chunk) ∧ depth out ≤ depthBound := by
    obtain ⟨a, c, hc, hd, hw⟩ := main.1 n chunk ord
    apply fixed_workspace a c hc hd (hw.trans ?_)
    unfold W ordinaryPolynomial mainPolynomial
    gcongr
  have width : n ≤ W := by
    obtain ⟨a, _, _, _, ha⟩ := main.1 n [] (by simp)
    rw [Fintype.card_sum, Fintype.card_fin] at ha
    apply (Nat.le_add_right ..).trans (ha.trans ?_)
    unfold W ordinaryPolynomial mainPolynomial
    gcongr <;> simp
  have build (count : ℕ) (p : Program (Fin n))
      (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (fits : p.length ≤ count * t) :
      ∃ out : Program (Fin n ⊕ Fin (W - n)), Clean out (run p) ∧ depth out ≤ count * depthBound := by
    induction count generalizing p with
    | zero =>
      have hp : p = [] := List.length_eq_zero_iff.mp (by simpa using fits)
      subst p
      exact ⟨[], ⟨1, by simp, fun ψ => by simp [run_nil]⟩, by simp [depth]⟩
    | succ count ih =>
      have hTake : (p.take t).length ≤ t := by simp
      have hDrop : (p.drop t).length ≤ count * t := by
        rw [List.length_drop]
        rw [Nat.succ_mul] at fits
        omega
      obtain ⟨front, hf, df⟩ := compile (p.take t) (fun l hl => ordinary l (List.mem_of_mem_take hl)) hTake
      obtain ⟨back, hb, db⟩ := ih (p.drop t) (fun l hl => ordinary l (List.mem_of_mem_drop hl)) hDrop
      refine ⟨front ++ back, ?_, ?_⟩
      · simpa only [List.take_append_drop] using clean_append hf hb
      · unfold depth at *
        rw [List.length_append, Nat.succ_mul]
        omega
  obtain ⟨out, hc, hd⟩ := build r p ordinary fits
  let a : Register := ⟨Fin (W - n), inferInstance, inferInstance⟩
  refine ⟨a, out, hc, hd, ?_⟩
  change Fintype.card (Fin n ⊕ Fin (W - n)) ≤ W
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- `prop:chunks`: split into at most `r` consecutive chunks, compile
each, and run all of them on the same zeroed workspace. -/
theorem serial_chunking {n r : ℕ} (p : Program (Fin n)) (hr : 0 < r)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := p.length ⌈/⌉ r
    Paper.implementsWithin p (r * depthBound)
      (ordinaryPolynomial n t * 2 ^ (ordinaryExponent * (t + 1) ^ 2)) :=
  serial_compile p ordinary (le_smul_ceilDiv hr)

/-- The polynomial-width specialization of `prop:chunks`. Each chunk
contains at most the integer square root of the binary logarithm of `n+2`. -/
theorem serial_chunking_polynomial {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := (n + 2).log2.sqrt
    Paper.implementsWithin p ((p.length ⌈/⌉ t) * depthBound)
      (widthConstant * 4 ^ 8 * (n + 2) ^ (16 + ordinaryExponent * 4)) := by
  let t := (n + 2).log2.sqrt
  have hlog : 0 < (n + 2).log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have ht : 0 < t := Nat.sqrt_pos.2 hlog
  have fits : p.length ≤ (p.length ⌈/⌉ t) * t := by
    simpa only [smul_eq_mul, mul_comm] using le_smul_ceilDiv (b := p.length) ht
  obtain ⟨a, c, hc, hd, hw⟩ := serial_compile p ordinary fits
  refine ⟨a, c, hc, hd, hw.trans (ordinary_width_polynomial ?_)⟩
  have hs : t ^ 2 ≤ (n + 2).log2 := Nat.sqrt_le' _
  have hsquare : (t + 1) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact hsquare.trans (by nlinarith only [hs])

private theorem polylog_width {n C k D : ℕ} (hk : 1 ≤ k)
    (hD : D ≤ C * ((n + 2).log2 + 1) ^ k) :
    ordinaryPolynomial n D * 2 ^ (ordinaryExponent * (D + 1) ^ 2) ≤
      widthConstant * 2 ^
        ((8 * (C + k + 2) + ordinaryExponent * (C + 1) ^ 2) * ((n + 2).log2 + 1) ^ (2 * k)) := by
  unfold ordinaryPolynomial mainPolynomial
  generalize ordinaryExponent = E
  generalize widthConstant = W
  let L := (n + 2).log2 + 1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hn : n + 1 ≤ 2 ^ L := by
    have h := Nat.lt_log2_self (n := n + 2)
    change n + 2 < 2 ^ L at h
    omega
  change D ≤ C * L ^ k at hD
  have hD' : D + 1 ≤ (C + 1) * L ^ k := by
    rw [Nat.add_mul, Nat.one_mul]
    have h := Nat.one_le_pow k L (by omega)
    omega
  have hDpow : D + 1 ≤ 2 ^ (C + 1 + k * L) := by
    calc
      _ ≤ (C + 1) * L ^ k := hD'
      _ ≤ 2 ^ (C + 1) * (2 ^ L) ^ k :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ac_rfl
  have hSize : ((n + 1) * (D + 1)) ^ 8 ≤ 2 ^ (8 * (C + 1 + (k + 1) * L)) := by
    calc
      _ ≤ (2 ^ L * 2 ^ (C + 1 + k * L)) ^ 8 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul hn hDpow) 8
      _ = _ := by
        rw [← pow_add, ← pow_mul, mul_comm 8]
        congr 1
        ring
  have hR : L ≤ L ^ (2 * k) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hL (show 1 ≤ 2 * k by omega)
  have hP : C + 1 + (k + 1) * L ≤ (C + k + 2) * L ^ (2 * k) := by
    have h₁ : 1 ≤ L ^ (2 * k) := hL.trans hR
    calc
      _ ≤ (C + 1) * L ^ (2 * k) + (k + 1) * L ^ (2 * k) :=
        Nat.add_le_add (by simpa using Nat.mul_le_mul_left (C + 1) h₁) (Nat.mul_le_mul_left _ hR)
      _ = _ := by rw [← Nat.add_mul]; congr 1; omega
  have hE : E * (D + 1) ^ 2 ≤ E * (C + 1) ^ 2 * L ^ (2 * k) := by
    calc
      _ ≤ E * ((C + 1) * L ^ k) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD' _)
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_assoc, mul_comm k]
  have hSum : 8 * (C + 1 + (k + 1) * L) + E * (D + 1) ^ 2 ≤
      (8 * (C + k + 2) + E * (C + 1) ^ 2) * L ^ (2 * k) := by
    rw [Nat.add_mul (8 * (C + k + 2))]
    have hp := Nat.mul_le_mul_left 8 hP
    rw [← Nat.mul_assoc] at hp
    exact Nat.add_le_add hp hE
  calc
    _ ≤ W * (2 ^ (8 * (C + 1 + (k + 1) * L)) * 2 ^ (E * (D + 1) ^ 2)) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSize)
    _ = W * 2 ^ (8 * (C + 1 + (k + 1) * L) + E * (D + 1) ^ 2) := by rw [pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hSum)

/-- Quantum Clifford+T part of `cor:nc1`, with a concrete polynomial-width
chunk schedule and a concrete constant-depth quasipolynomial-width envelope. -/
theorem qnc_ordinary {n C k : ℕ} (p : Program (Fin n)) (hk : 1 ≤ k)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (hD : p.length ≤ C * ((n + 2).log2 + 1) ^ k) :
    (Paper.implementsWithin p ((p.length ⌈/⌉ (n + 2).log2.sqrt) * depthBound)
      (widthConstant * 4 ^ 8 * (n + 2) ^ (16 + ordinaryExponent * 4))) ∧
    (Paper.implementsWithin p depthBound
      (widthConstant * 2 ^
        ((8 * (C + k + 2) + ordinaryExponent * (C + 1) ^ 2) * ((n + 2).log2 + 1) ^ (2 * k)))) := by
  refine ⟨serial_chunking_polynomial p ordinary, ?_⟩
  obtain ⟨a, c, hc, hd, hw⟩ := main.1 n p ordinary
  exact ⟨a, c, hc, hd, hw.trans (polylog_width hk hD)⟩

end
end DepthReduction.Manuscript
