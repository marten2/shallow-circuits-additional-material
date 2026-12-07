module

public import DepthReduction.Efficient.Direct138Envelopes
public import DepthReduction.Manuscript.DepthCompiler

/-! # Two-stage depth-reduction compiler bridge

Any Stage-2 compiler reducing arbitrary `h₁`-layer native circuits on `W` wires
to `h₂` layers with width `polyConst * (W + 1) ^ polyExp` (or equivalently
reducing any `Seed.Native.Spread.Source W (2 * W)` of T-depth `≤ h₁`) composes
with Stage 1 (`direct_138_envelopes` / `direct_138_manuscript`) to inherit
closed-form ordinary, bounded-spread, and manuscript width envelopes
automatically.
-/

@[expose] public section

namespace DepthReduction.Efficient.TwoStage

open Circuit NativeBank Paper Paper.Composition
open GeneralClifford (IsClifford)

noncomputable section

/-! ## 1. Native circuit to bounded-spread source conversion -/

section SpreadConversion

/-- Decide whether a native gate is a `T` gate. -/
def isTGate {W : Type*} [DecidableEq W] : Gate W → Bool
  | .T _ => true
  | _ => false

/-- Extract the `T` gates from a disjoint native layer. -/
def tLayer {n : ℕ} (l : Layer (Fin n)) : Layer (Fin n) :=
  ⟨l.gates.filter isTGate, l.disjoint.sublist List.filter_sublist⟩

/-- Extract the Clifford (non-`T`) gates from a disjoint native layer. -/
def cliffLayer {n : ℕ} (l : Layer (Fin n)) : Layer (Fin n) :=
  ⟨l.gates.filter (fun g => !isTGate g), l.disjoint.sublist List.filter_sublist⟩

theorem tLayer_onlyT {n : ℕ} (l : Layer (Fin n)) :
    Seed.Native.Spread.OnlyT (tLayer l) := by
  intro g hg
  have hT : isTGate g = true := (List.mem_filter.mp hg).2
  cases g with
  | T i => exact ⟨i, rfl⟩
  | H _ | S _ | cnot _ _ _ | fanout _ _ _ => cases hT

theorem cliffLayer_clifford {n : ℕ} (l : Layer (Fin n)) :
    IsClifford [cliffLayer l] := by
  intro r hr g hg i heq
  obtain rfl := List.mem_singleton.mp hr
  subst g
  have hnotT : (!isTGate (Gate.T i)) = true := (List.mem_filter.mp hg).2
  cases hnotT

private theorem t_commutes_disjoint {W : Type*} [DecidableEq W] (q : W) {g : Gate W}
    (h : Disjoint (Gate.T q).support g.support) (ψ : Ket W) :
    g.act ((Gate.T q).act ψ) = (Gate.T q).act (g.act ψ) := by
  have hnot : q ∉ g.support := Finset.disjoint_left.mp h (by simp [Gate.support])
  funext x
  cases g with
  | H a =>
    have hqa : q ≠ a := by simpa [Gate.support] using hnot
    simp only [Gate.act, Slots.H, Function.update_of_ne hqa]
    ring
  | S a =>
    simp only [Gate.act]
    ring
  | T a =>
    simp only [Gate.act]
    ring
  | cnot c t ne =>
    have hqt : q ≠ t := by
      intro hEq
      exact hnot (by simp [Gate.support, hEq])
    simp only [Gate.act, flipTargets, Finset.mem_singleton, hqt, ite_false]
  | fanout c qs hc =>
    have hqs : q ∉ qs := fun hm => hnot (by simp [Gate.support, hm])
    simp only [Gate.act, flipTargets, hqs, ite_false]

private theorem t_commutes_sweep {W : Type*} [DecidableEq W] (q : W) (gs : List (Gate W))
    (h : ∀ g ∈ gs, Disjoint (Gate.T q).support g.support) (ψ : Ket W) :
    sweep gs ((Gate.T q).act ψ) = (Gate.T q).act (sweep gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [sweep_cons, sweep_cons, t_commutes_disjoint q (h g (by simp)) ψ,
      ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]

private theorem sweep_split_t {W : Type*} [DecidableEq W] (gs : List (Gate W))
    (h : gs.Pairwise (fun f g => Disjoint f.support g.support)) (ψ : Ket W) :
    sweep gs ψ = sweep (gs.filter isTGate) (sweep (gs.filter fun g => !isTGate g) ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    rw [sweep_cons, ih htail]
    cases hg : isTGate g with
    | false =>
      simp [hg, sweep_cons]
    | true =>
      cases g with
      | T q =>
        simp only [List.filter_cons, hg, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
          sweep_cons]
        rw [t_commutes_sweep q (gs.filter fun f => !isTGate f)
          (fun f hf => hhead f (List.mem_filter.mp hf).1)]
      | H _ | S _ | cnot _ _ _ | fanout _ _ _ => cases hg

/-- Every disjoint layer factors cleanly into its Clifford gates followed by its `T` gates. -/
theorem layer_split_exact {n : ℕ} (l : Layer (Fin n)) (ψ : Ket (Fin n)) :
    run [l] ψ = run [cliffLayer l, tLayer l] ψ := by
  simpa only [run_cons, run_nil, cliffLayer, tLayer] using sweep_split_t l.gates l.disjoint ψ

/-- Every native program on `Fin n` trivially has symplectic spread `≤ 2 * n`. -/
theorem sparse_all {n : ℕ} (p : Program (Fin n)) :
    Seed.Native.Spread.Sparse p (2 * n) := by
  have card_coord : Fintype.card (Seed.Coord n) = 2 * n := by
    rw [Fintype.card_congr Seed.Native.Spread.name.symm]
    change Fintype.card (Fin n ⊕ Fin n) = 2 * n
    simp [two_mul]
  constructor
  · intro i
    exact (Finset.card_le_univ _).trans_eq card_coord
  · intro j
    exact (Finset.card_le_univ _).trans_eq card_coord

/-- Convert any native circuit on `Fin n` into a `Seed.Native.Spread.Source n (2 * n)`
with the same unitary action and `tDepth = c.length`. -/
def ofProgram {n : ℕ} : Program (Fin n) → Seed.Native.Spread.Source n (2 * n)
  | [] => .finish [] (by simp [IsClifford]) (sparse_all [])
  | l :: rest =>
    .step [cliffLayer l] (cliffLayer_clifford l) (sparse_all [cliffLayer l])
      (tLayer l) (tLayer_onlyT l) (ofProgram rest)

theorem ofProgram_run {n : ℕ} (c : Program (Fin n)) :
    run (ofProgram c).flatten = run c := by
  funext ψ
  induction c generalizing ψ with
  | nil => rfl
  | cons l rest ih =>
    change run (cliffLayer l :: tLayer l :: (ofProgram rest).flatten) ψ =
      run rest (run [l] ψ)
    rw [layer_split_exact l ψ]
    exact ih (run [cliffLayer l, tLayer l] ψ)

theorem ofProgram_tDepth {n : ℕ} (c : Program (Fin n)) :
    (ofProgram c).tDepth = c.length := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    simp only [ofProgram, Seed.Native.Spread.Source.tDepth, ih, List.length_cons]

/-- Every native circuit on `Fin n` can be presented as a
`Seed.Native.Spread.Source n (2 * n)` with the same semantic action and
T-depth at most its layer depth. -/
theorem native_to_spread_source {n : ℕ} (c : Program (Fin n)) :
    ∃ s : Seed.Native.Spread.Source n (2 * n),
      Circuit.run s.flatten = Circuit.run c ∧ s.tDepth ≤ c.length :=
  ⟨ofProgram c, ofProgram_run c, (ofProgram_tDepth c).le⟩

end SpreadConversion

/-! ## 2. Clean implementation composition -/

section Composition

theorem implementsWithin_mono {n D₁ D₂ W₁ W₂ : ℕ} {p : Program (Fin n)}
    (h : Paper.implementsWithin p D₁ W₁) (hD : D₁ ≤ D₂) (hW : W₁ ≤ W₂) :
    Paper.implementsWithin p D₂ W₂ := by
  obtain ⟨a, c, hc, hd, hw⟩ := h
  exact ⟨a, c, hc, hd.trans hD, hw.trans hW⟩

private theorem nested_relabel_clean {L A₁ A₂ W : Type} [Fintype A₁] [Fintype A₂]
    (e : L ⊕ A₁ ≃ W) (ψ : Ket L) :
    let f : W ⊕ A₂ ≃ L ⊕ (A₁ ⊕ A₂) :=
      (Equiv.sumCongr e.symm (Equiv.refl A₂)).trans (Equiv.sumAssoc L A₁ A₂)
    relabel f (cleanInput (A := A₂) (relabel e (cleanInput (A := A₁) ψ))) =
      cleanInput (A := A₁ ⊕ A₂) ψ := by
  intro f
  funext x
  have h_all :
      (∀ b : A₂, x (.inr (.inr b)) = false) ∧ (∀ a : A₁, x (.inr (.inl a)) = false) ↔
        ∀ k : A₁ ⊕ A₂, x (.inr k) = false := by
    constructor
    · rintro ⟨h₂, h₁⟩ (a | b)
      · exact h₁ a
      · exact h₂ b
    · intro h
      exact ⟨fun b => h (.inr b), fun a => h (.inl a)⟩
  have h_inr (b : A₂) : (x ∘ f) (.inr b) = x (.inr (.inr b)) := rfl
  have h_inl_inr (a : A₁) : ((x ∘ f) ∘ Sum.inl ∘ e) (.inr a) = x (.inr (.inl a)) := by
    simp [f, Function.comp_apply]
  have h_inl_inl : (((x ∘ f) ∘ Sum.inl) ∘ e) ∘ Sum.inl = x ∘ Sum.inl := by
    funext i
    simp [f, Function.comp_apply]
  change (if ∀ b : A₂, (x ∘ f) (.inr b) = false then
      if ∀ a : A₁, ((x ∘ f) ∘ Sum.inl ∘ e) (.inr a) = false then
        ψ ((((x ∘ f) ∘ Sum.inl) ∘ e) ∘ Sum.inl)
      else 0
    else 0) = if ∀ k : A₁ ⊕ A₂, x (.inr k) = false then ψ (x ∘ Sum.inl) else 0
  simp only [h_inr, h_inl_inr, h_inl_inl]
  by_cases h₂ : ∀ b : A₂, x (.inr (.inr b)) = false
  · by_cases h₁ : ∀ a : A₁, x (.inr (.inl a)) = false
    · have hall : ∀ k : A₁ ⊕ A₂, x (.inr k) = false := h_all.mp ⟨h₂, h₁⟩
      simp [h₂, h₁, hall]
    · simp [h₂, h₁]
  · simp [h₂]

private theorem clean_smul {L A : Type} [Fintype A] (c : ℂ) (ψ : Ket L) :
    cleanInput (A := A) (c • ψ) = c • cleanInput (A := A) ψ := by
  funext x
  simp [cleanInput, Pi.smul_apply, smul_eq_mul, mul_ite]

private theorem relabel_smul {A B : Type} (e : A ≃ B) (c : ℂ) (ψ : Ket A) :
    relabel e (c • ψ) = c • relabel e ψ := rfl

/-- Compose two `Paper.implementsWithin` stages cleanly: if Stage 1 implements `p`
in depth `≤ D₁` on `≤ W₁` wires, and Stage 2 implements every `W`-wire circuit
(`W ≤ W₁`) of depth `≤ D₁` in depth `≤ D₂` on `≤ W₂` wires, then `p` is cleanly
implemented in depth `≤ D₂` on `≤ W₂` wires. -/
theorem implementsWithin_comp {n D₁ W₁ D₂ W₂ : ℕ} {p : Program (Fin n)}
    (h₁ : Paper.implementsWithin p D₁ W₁)
    (h₂ : ∀ {W : ℕ} (q : Program (Fin W)), W ≤ W₁ → depth q ≤ D₁ →
      Paper.implementsWithin q D₂ W₂) :
    Paper.implementsWithin p D₂ W₂ := by
  obtain ⟨a₁, c₁, ⟨ζ₁, hζ₁, hact₁⟩, hd₁, hw₁⟩ := h₁
  let W := Fintype.card (Fin n ⊕ a₁.Wire)
  let e : Fin n ⊕ a₁.Wire ≃ Fin W := Fintype.equivFin (Fin n ⊕ a₁.Wire)
  let c₁' : Program (Fin W) := c₁.map (Layer.rename e.toEmbedding)
  have hd₁' : depth c₁' ≤ D₁ := by simpa [c₁', depth] using hd₁
  obtain ⟨a₂, c₂, ⟨ζ₂, hζ₂, hact₂⟩, hd₂, hw₂⟩ := h₂ c₁' hw₁ hd₁'
  let a : Register := ⟨a₁.Wire ⊕ a₂.Wire, inferInstance, inferInstance⟩
  let f : Fin W ⊕ a₂.Wire ≃ Fin n ⊕ a.Wire :=
    (Equiv.sumCongr e.symm (Equiv.refl a₂.Wire)).trans (Equiv.sumAssoc (Fin n) a₁.Wire a₂.Wire)
  let c : Program (Fin n ⊕ a.Wire) := c₂.map (Layer.rename f.toEmbedding)
  refine ⟨a, c, ⟨ζ₂ * ζ₁, by rw [norm_mul, hζ₂, hζ₁, one_mul], fun ψ => ?_⟩, ?_, ?_⟩
  · rw [← nested_relabel_clean (A₁ := a₁.Wire) (A₂ := a₂.Wire) e ψ]
    dsimp only [c]
    rw [rename_run, hact₂, relabel_smul]
    dsimp only [c₁']
    rw [rename_run, hact₁, relabel_smul, clean_smul, relabel_smul, smul_smul,
      nested_relabel_clean (A₁ := a₁.Wire) (A₂ := a₂.Wire) e (run p ψ)]
  · simpa [c, depth] using hd₂
  · rw [Fintype.card_congr f.symm]
    exact hw₂

end Composition

/-! ## 3. Stage-2 compiler interface and two-stage master envelopes -/

/-- A Stage-2 compiler that reduces any native circuit of depth `≤ h₁` on `W`
wires to depth `≤ h₂` using at most `polyConst * (W + 1) ^ polyExp` total wires. -/
structure Stage2Compiler (h₁ h₂ : ℕ) where
  polyConst : ℕ
  polyExp : ℕ
  compile : ∀ (W : ℕ) (c : Program (Fin W)), c.length ≤ h₁ →
    Paper.implementsWithin c h₂ (polyConst * (W + 1) ^ polyExp)

/-- Build a `Stage2Compiler h₁ h₂` from a compiler accepting any
`Seed.Native.Spread.Source W (2 * W)` of T-depth `≤ h₁`. -/
def Stage2Compiler.ofSpread {h₁ h₂ : ℕ} (C e : ℕ)
    (compileSpread : ∀ (W : ℕ) (s : Seed.Native.Spread.Source W (2 * W)), s.tDepth ≤ h₁ →
      Paper.implementsWithin s.flatten h₂ (C * (W + 1) ^ e)) :
    Stage2Compiler h₁ h₂ where
  polyConst := C
  polyExp := e
  compile W c hc := by
    obtain ⟨s, hrun, ht⟩ := native_to_spread_source c
    obtain ⟨a, out, ⟨ζ, hζ, hact⟩, hd, hw⟩ := compileSpread W s (ht.trans hc)
    exact ⟨a, out, ⟨ζ, hζ, fun ψ => by simpa only [hrun] using hact ψ⟩, hd, hw⟩

/-- The trivial identity Stage-2 compiler (`h₁ = h₂`, `polyConst = 1`, `polyExp = 1`). -/
def Stage2Compiler.id (h : ℕ) : Stage2Compiler h h where
  polyConst := 1
  polyExp := 1
  compile W c hc := by
    let directSource := SourceSelection.direct c
    refine ⟨directSource.scratch, directSource.program, directSource.clean, ?_, ?_⟩
    · change depth (parallel c ([] : Program Empty)) ≤ h
      exact (parallel_depth c ([] : Program Empty)).le.trans (by simpa [depth] using hc)
    · change Fintype.card (Fin W ⊕ Empty) ≤ 1 * (W + 1) ^ 1
      simp

/-- Apply a `Stage2Compiler h₁ h₂` after any Stage-1 `implementsWithin` bound. -/
theorem Stage2Compiler.compose {h₁ h₂ n W₁ : ℕ} {p : Program (Fin n)}
    (S : Stage2Compiler h₁ h₂) (h : Paper.implementsWithin p h₁ W₁) :
    Paper.implementsWithin p h₂ (S.polyConst * (W₁ + 1) ^ S.polyExp) :=
  implementsWithin_comp h fun q hW hd =>
    implementsWithin_mono (S.compile _ q hd) le_rfl
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hW 1) _))

/-- Polynomial constant factor for two-stage ordinary and legacy-spread envelopes. -/
def twoStagePolyConst {h₂ : ℕ} (S : Stage2Compiler 138 h₂) : ℕ :=
  S.polyConst * (5000000 * poly144Scale ^ 4 + 1) ^ S.polyExp

/-- Quadratic exponent constant for two-stage ordinary envelopes. -/
def twoStageOrdExp {h₂ : ℕ} (S : Stage2Compiler 138 h₂) : ℕ :=
  exp144 * S.polyExp

/-- Quadratic exponent constant for two-stage legacy-spread envelopes. -/
def twoStageSpreadExp {h₂ : ℕ} (S : Stage2Compiler 138 h₂) : ℕ :=
  spreadExp144 * S.polyExp

/-- Polynomial constant factor for two-stage manuscript envelopes. -/
def twoStageManuscriptPolyConst {h₂ : ℕ} (S : Stage2Compiler 138 h₂) : ℕ :=
  twoStagePolyConst S * 7 ^ (8 * S.polyExp)

/-- Quadratic exponent constant for two-stage manuscript envelopes. -/
def twoStageManuscriptExp {h₂ : ℕ} (S : Stage2Compiler 138 h₂) : ℕ :=
  98 * spreadExp144 * S.polyExp

private theorem poly144_eq (n d : ℕ) :
    poly144 n d = (5000000 * poly144Scale ^ 4) * ((n + 1) * (d + 1)) ^ 8 := by
  unfold poly144
  rw [← Nat.mul_assoc 5000000]

private theorem lift_poly_bound (C e A P B E : ℕ) (hP : 1 ≤ P) (hB : 1 ≤ B) :
    C * (A * P ^ 8 * B ^ E + 1) ^ e ≤
      (C * (A + 1) ^ e) * P ^ (8 * e) * B ^ (E * e) := by
  have hPB : 1 ≤ P ^ 8 * B ^ E :=
    Nat.mul_le_mul (Nat.one_le_pow 8 P hP) (Nat.one_le_pow E B hB)
  have hplus : A * P ^ 8 * B ^ E + 1 ≤ (A + 1) * P ^ 8 * B ^ E := by
    calc
      A * P ^ 8 * B ^ E + 1
          ≤ A * P ^ 8 * B ^ E + P ^ 8 * B ^ E := Nat.add_le_add_left hPB _
      _ = (A + 1) * P ^ 8 * B ^ E := by ring
  calc
    C * (A * P ^ 8 * B ^ E + 1) ^ e
        ≤ C * ((A + 1) * P ^ 8 * B ^ E) ^ e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hplus _)
    _ = (C * (A + 1) ^ e) * (P ^ 8) ^ e * (B ^ E) ^ e := by
          rw [mul_pow, mul_pow]; ring
    _ = (C * (A + 1) ^ e) * P ^ (8 * e) * B ^ (E * e) := by
          rw [← pow_mul, ← pow_mul]

private theorem lift_stage1_width {h₂ : ℕ} (S : Stage2Compiler 138 h₂) (n d B E : ℕ)
    (hB : 1 ≤ B) :
    S.polyConst * (poly144 n d * B ^ (E * (d + 1) ^ 2) + 1) ^ S.polyExp ≤
      twoStagePolyConst S * ((n + 1) * (d + 1)) ^ (8 * S.polyExp) *
        B ^ ((E * S.polyExp) * (d + 1) ^ 2) := by
  rw [poly144_eq]
  have h := lift_poly_bound S.polyConst S.polyExp (5000000 * poly144Scale ^ 4)
    ((n + 1) * (d + 1)) B (E * (d + 1) ^ 2)
    (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos d)) hB
  refine h.trans_eq ?_
  unfold twoStagePolyConst
  congr 2
  exact Nat.mul_right_comm E ((d + 1) ^ 2) S.polyExp

/-- Two-stage closed-form ordinary and bounded-spread envelopes from any
`Stage2Compiler 138 h₂`, using `direct_138_envelopes` as Stage 1. -/
theorem two_stage_envelopes {h₂ : ℕ} (S : Stage2Compiler 138 h₂) :
    (∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
      Paper.implementsWithin p (min p.length h₂)
        (twoStagePolyConst S * ((n + 1) * (p.length + 1)) ^ (8 * S.polyExp) *
          2 ^ (twoStageOrdExp S * (p.length + 1) ^ 2))) ∧
    (∀ (n b : ℕ) (s : Seed.Native.Spread.Source n b),
      Paper.implementsWithin s.flatten (min s.flatten.length h₂)
        (twoStagePolyConst S * ((n + 1) * (s.tDepth + 1)) ^ (8 * S.polyExp) *
          (b + 2) ^ (twoStageSpreadExp S * (s.tDepth + 1) ^ 2))) := by
  constructor
  · intro n p ho
    have h1 := implementsWithin_mono (direct_138_envelopes.1 n p ho) (min_le_right ..) le_rfl
    have h2 := S.compose h1
    exact keep_shorter_source p (implementsWithin_mono h2 le_rfl
      (lift_stage1_width S n p.length 2 exp144 (Nat.succ_le_succ (Nat.zero_le _))))
  · intro n b s
    have h1 := implementsWithin_mono (direct_138_envelopes.2 n b s) (min_le_right ..) le_rfl
    have h2 := S.compose h1
    exact keep_shorter_source s.flatten (implementsWithin_mono h2 le_rfl
      (lift_stage1_width S n s.tDepth (b + 2) spreadExp144 (Nat.succ_le_succ (Nat.zero_le _))))

/-- Two-stage closed-form envelope for manuscript sources (including inverse T
rotations), using `direct_138_manuscript` as Stage 1. -/
theorem two_stage_manuscript {h₂ : ℕ} (S : Stage2Compiler 138 h₂)
    {n b : ℕ} (s : Manuscript.Source n) (sparse : s.Sparse b) :
    Paper.implementsWithin s.program (min s.program.length h₂)
      (twoStageManuscriptPolyConst S * ((n + 1) * (s.tDepth + 1)) ^ (8 * S.polyExp) *
        (b + 2) ^ (twoStageManuscriptExp S * (s.tDepth + 1) ^ 2)) := by
  have h1 := implementsWithin_mono (direct_138_manuscript s sparse) (min_le_right ..) le_rfl
  have h2 := S.compose h1
  apply keep_shorter_source s.program
  apply implementsWithin_mono h2 le_rfl
  rw [poly144_eq]
  have hbase := lift_poly_bound S.polyConst S.polyExp (5000000 * poly144Scale ^ 4)
    ((n + 1) * (7 * s.tDepth + 1)) (b + 2) ((98 * spreadExp144) * (s.tDepth + 1) ^ 2)
    (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos _))
    (Nat.succ_le_succ (Nat.zero_le _))
  have hscale : (n + 1) * (7 * s.tDepth + 1) ≤ 7 * ((n + 1) * (s.tDepth + 1)) := by
    rw [Nat.mul_left_comm 7]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpow8 : ((n + 1) * (7 * s.tDepth + 1)) ^ (8 * S.polyExp) ≤
      7 ^ (8 * S.polyExp) * ((n + 1) * (s.tDepth + 1)) ^ (8 * S.polyExp) := by
    calc
      ((n + 1) * (7 * s.tDepth + 1)) ^ (8 * S.polyExp)
          ≤ (7 * ((n + 1) * (s.tDepth + 1))) ^ (8 * S.polyExp) := Nat.pow_le_pow_left hscale _
      _ = 7 ^ (8 * S.polyExp) * ((n + 1) * (s.tDepth + 1)) ^ (8 * S.polyExp) := mul_pow ..
  refine hbase.trans ?_
  calc
    (S.polyConst * (5000000 * poly144Scale ^ 4 + 1) ^ S.polyExp) *
        ((n + 1) * (7 * s.tDepth + 1)) ^ (8 * S.polyExp) *
        (b + 2) ^ ((98 * spreadExp144) * (s.tDepth + 1) ^ 2 * S.polyExp)
        ≤ twoStagePolyConst S *
            (7 ^ (8 * S.polyExp) * ((n + 1) * (s.tDepth + 1)) ^ (8 * S.polyExp)) *
            (b + 2) ^ (twoStageManuscriptExp S * (s.tDepth + 1) ^ 2) := by
          have hexp : (98 * spreadExp144) * (s.tDepth + 1) ^ 2 * S.polyExp =
              twoStageManuscriptExp S * (s.tDepth + 1) ^ 2 := by
            unfold twoStageManuscriptExp
            exact Nat.mul_right_comm (98 * spreadExp144) ((s.tDepth + 1) ^ 2) S.polyExp
          rw [hexp]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow8)
    _ = twoStageManuscriptPolyConst S * ((n + 1) * (s.tDepth + 1)) ^ (8 * S.polyExp) *
          (b + 2) ^ (twoStageManuscriptExp S * (s.tDepth + 1) ^ 2) := by
          unfold twoStageManuscriptPolyConst
          rw [← Nat.mul_assoc (twoStagePolyConst S)]

/-- Generalized depth-compiler interface allowing an arbitrary polynomial degree
`polyDegree` on `(n + 1) * (d + 1)` (extending `Manuscript.DepthCompiler`, which
fixes `polyDegree = 8`). -/
structure PolyDepthCompiler where
  hStar : ℕ
  polyDegree : ℕ
  widthFactor : ℕ
  ordinaryExponent : ℕ
  spreadExponent : ℕ
  ordinary : ∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
    Paper.implementsWithin p hStar
      (widthFactor * ((n + 1) * (p.length + 1)) ^ polyDegree *
        2 ^ (ordinaryExponent * (p.length + 1) ^ 2))
  spread : ∀ (n b : ℕ) (s : Manuscript.Source n), s.Sparse b →
    Paper.implementsWithin s.program hStar
      (widthFactor * ((n + 1) * (s.tDepth + 1)) ^ polyDegree *
        (b + 2) ^ (spreadExponent * (s.tDepth + 1) ^ 2))

/-- Embed any `Manuscript.DepthCompiler` into `PolyDepthCompiler` at `polyDegree = 8`. -/
def PolyDepthCompiler.ofDepthCompiler (C : Manuscript.DepthCompiler) : PolyDepthCompiler where
  hStar := C.hStar
  polyDegree := 8
  widthFactor := C.widthFactor
  ordinaryExponent := C.ordinaryExponent
  spreadExponent := C.spreadExponent
  ordinary := C.ordinary
  spread := C.spread

/-- Any `Stage2Compiler 138 h₂` yields a `PolyDepthCompiler` with `hStar = h₂`
and `polyDegree = 8 * S.polyExp`. -/
def two_stage_polyDepthCompiler {h₂ : ℕ} (S : Stage2Compiler 138 h₂) : PolyDepthCompiler where
  hStar := h₂
  polyDegree := 8 * S.polyExp
  widthFactor := twoStageManuscriptPolyConst S
  ordinaryExponent := twoStageOrdExp S
  spreadExponent := twoStageManuscriptExp S
  ordinary n p ho := by
    have h := (two_stage_envelopes S).1 n p ho
    refine implementsWithin_mono h (min_le_right ..) ?_
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    unfold twoStageManuscriptPolyConst
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos 6))
  spread n b s hs :=
    implementsWithin_mono (two_stage_manuscript S s hs) (min_le_right ..) le_rfl

/-- Any `Stage2Compiler 138 h₂` with linear width (`S.polyExp ≤ 1`) immediately
yields a `Manuscript.DepthCompiler` with `hStar = h₂` (matching the fixed
degree-8 polynomial envelope of `Manuscript.DepthCompiler`). -/
def two_stage_depthCompiler {h₂ : ℕ} (S : Stage2Compiler 138 h₂) (he : S.polyExp ≤ 1) :
    Manuscript.DepthCompiler where
  hStar := h₂
  widthFactor := twoStageManuscriptPolyConst S
  ordinaryExponent := twoStageOrdExp S
  spreadExponent := twoStageManuscriptExp S
  ordinary n p ho := by
    have h := (two_stage_polyDepthCompiler S).ordinary n p ho
    refine implementsWithin_mono h le_rfl ?_
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos p.length))
      (by change 8 * S.polyExp ≤ 8; simpa only [Nat.mul_one] using Nat.mul_le_mul_left 8 he)
  spread n b s hs := by
    have h := (two_stage_polyDepthCompiler S).spread n b s hs
    refine implementsWithin_mono h le_rfl ?_
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos s.tDepth))
      (by change 8 * S.polyExp ≤ 8; simpa only [Nat.mul_one] using Nat.mul_le_mul_left 8 he)

end
end DepthReduction.Efficient.TwoStage
