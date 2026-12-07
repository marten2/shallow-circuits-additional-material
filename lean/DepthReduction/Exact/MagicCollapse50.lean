module

public import DepthReduction.Exact.TightMagicNormalization
public import DepthReduction.Efficient.SplitClean99
public import DepthReduction.Exact.FastCollapse
public import DepthReduction.Exact.CollapsePresentation
public import DepthReduction.Exact.SelectContinuous
public import DepthReduction.Exact.QSVTSignal
public import DepthReduction.Exact.ApproxGeneralized

/-! # Exact Magic-Level 50 and Pure-Native Magic-Level 22 Collapse

Combines tight magic normalization and structured phase hoisting
(`TightMagicNormalization`), exact 23-layer factory T-clock slot tracking
(`FactoryTSlots23`), and split-clean depth-99 compilation (`SplitClean99`) to
establish:

1. **Hoisted-factory phase-one amplification (`amplify_structured_50`)**:
   compresses oblivious amplitude amplification of any structured hoisted half
   block to physical depth `≤ 313`, native `T`-depth `≤ 46`, non-Clifford clocks
   `≤ 50`, mixed clocks `≤ 46`, and literal phase-one action.
2. **Exact continuous/generalized magic hierarchy collapse (`MagicLevel 50`)**:
   upgrades native/phase, generalized-gate, bounded-magic-level, bounded-block,
   serial (`313 * f`, `50 * f`), generalized SELECT, and certified QSVT collapse
   to depth `≤ 313`, native `T`-depth `≤ 46`, and separated `MagicLevel 50`
   (depth `≤ 359`).
3. **Pure native `{H, S, T, CNOT, FO}` magic hierarchy collapse (`MagicLevel 22`)**:
   upgrades exact native magic families, approximate magic families, and
   approximate QAC families to native depth `≤ 99`, native `T`-depth `≤ 22`, and
   separated `MagicLevel 22` (depth `≤ 121`).
-/

@[expose] public section

namespace DepthReduction.Exact.MagicCollapse50

open Circuit NativeBank LocalParallel GeneralizedParallel PhaseHoist Manuscript
open ObliviousAA (RegisterKet cleanEmbedding cleanEmbedding_apply)
open Paper.Composition (Register)
open AbsoluteCollapse (PolynomialWidth)
open DepthReduction.Efficient

noncomputable section

/-! ## Section 1: Bridge lemmas between `FactoryTSlots23` and `TightMagic` / `MagicNormalization` -/

section Bridges

variable {W : Type} [DecidableEq W]

private theorem clockT_ofNative (l : Layer W) :
    MagicNormalization.clockT (CLayer.ofNative l) = FactoryTSlots23.hasT l := by
  unfold MagicNormalization.clockT CLayer.ofNative FactoryTSlots23.hasT
  rw [List.any_map]
  apply List.any_congr rfl
  intro g
  cases g <;> rfl

private theorem hasNonClifford_ofNative (l : Layer W) :
    TightMagic.hasNonClifford (CLayer.ofNative l) = FactoryTSlots23.hasT l := by
  unfold TightMagic.hasNonClifford CLayer.ofNative FactoryTSlots23.hasT
  rw [List.any_map]
  apply List.any_congr rfl
  intro g
  cases g <;> rfl

theorem nativeTDepth_ofNative_eq_tClocks (p : Program W) :
    MagicNormalization.nativeTDepth (ofNative p) = FactoryTSlots23.tClocks p := by
  unfold MagicNormalization.nativeTDepth ofNative FactoryTSlots23.tClocks
  rw [List.filter_map, List.length_map]
  have h : MagicNormalization.clockT ∘ CLayer.ofNative = FactoryTSlots23.hasT (W := W) := by
    funext l
    exact clockT_ofNative l
  rw [h]

theorem nonCliffordClocks_ofNative_eq_tClocks (p : Program W) :
    TightMagic.nonCliffordClocks (ofNative p) = FactoryTSlots23.tClocks p := by
  unfold TightMagic.nonCliffordClocks ofNative FactoryTSlots23.tClocks
  rw [List.filter_map, List.length_map]
  have h : TightMagic.hasNonClifford ∘ CLayer.ofNative = FactoryTSlots23.hasT (W := W) := by
    funext l
    exact hasNonClifford_ofNative l
  rw [h]

theorem mixedClocks_ofNative_le_tClocks (p : Program W) :
    TightMagic.mixedClocks (ofNative p) ≤ FactoryTSlots23.tClocks p := by
  rw [← nonCliffordClocks_ofNative_eq_tClocks]
  exact TightMagic.mixedClocks_le_nonCliffordClocks (ofNative p)

theorem CSlots_ofNative_of_TSlots {S : Finset ℕ} {p : Program W}
    (h : FactoryTSlots23.TSlots S p) : TightMagic.CSlots S (ofNative p) := by
  intro i hi
  have hget : (ofNative p).getD i TightMagic.cidle = CLayer.ofNative (p.getD i Circuit.idle) := by
    simp only [List.getD, ofNative, List.getElem?_map]
    cases p[i]? <;> rfl
  rw [hget, hasNonClifford_ofNative] at hi
  exact h i hi

theorem mixedClocks_le_nonCliffordClocks (p : CProgram W) :
    TightMagic.mixedClocks p ≤ TightMagic.nonCliffordClocks p :=
  TightMagic.mixedClocks_le_nonCliffordClocks p

end Bridges

/-! ## Section 2: Polynomial-width `SplitClean` and native-99/22 compilers -/

section SplitAndNative99

private theorem poly_const_pow (C E : ℕ) {f : ℕ → ℕ} (hf : PolynomialWidth f) :
    PolynomialWidth (fun n => C * (f n + 1) ^ E) :=
  (PolynomialWidth.constant C).mul ((hf.add (PolynomialWidth.constant 1)).pow E)

/-- Compile any depth-≤-`D` native program to a polynomial-width `SplitClean`
instance (`prep` depth 42 in `prepSlots8`, `mid` depth 45 with `≤ 6` T-clocks,
`unprep` depth `≤ 42` in `unprepSlots8`). -/
theorem compile_middle_split99 (D : ℕ) :
    ∃ B E : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : Program W),
      depth p ≤ D → ∃ sc : SplitClean99.SplitClean (run p),
        Fintype.card (W ⊕ sc.work.Wire) ≤ B * (Fintype.card W + 4) ^ E := by
  obtain ⟨B₁, E₁, compile1⟩ := FastCollapse.compile_middle SplitClean99.direct138 D
  let w₁ (n : ℕ) := B₁ * (n + 4) ^ E₁
  have pw₁ : PolynomialWidth w₁ := ⟨B₁, E₁, fun _ => le_rfl⟩
  obtain ⟨B, E, hBE⟩ := poly_const_pow SplitClean99.splitClean99Const SplitClean99.splitClean99Exp pw₁
  refine ⟨B, E, fun {W} _ _ p dp => ?_⟩
  obtain ⟨R₁, q₁, hq₁, dq₁, wq₁⟩ := compile1 p dp
  obtain ⟨sc, wsc⟩ := SplitClean99.SplitClean.ofClean138 hq₁ dq₁ wq₁
  exact ⟨sc, wsc.trans (hBE (Fintype.card W))⟩

/-- Compile `run [h] ∘ zeroReflection ∘ run [h]` on `L ⊕ A` into a
polynomial-width `SplitClean` instance, for any single-clock layer `h`. -/
theorem zeroReflection_conj_split99 :
    ∃ B E : ℕ, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
      (h : Layer (L ⊕ A)),
      ∃ sc : SplitClean99.SplitClean (fun ψ => run [h] (zeroReflection (run [h] ψ))),
        Fintype.card ((L ⊕ A) ⊕ sc.work.Wire) ≤ B * (Fintype.card (L ⊕ A) + 4) ^ E := by
  obtain ⟨C₀, E₀, Hzero⟩ := zeroReflection_native
  let D := 70 * Manuscript.depthBound + 258
  obtain ⟨B₁, E₁, width1⟩ := native_spread_width_polynomial SplitClean99.direct138 D
  let M (n : ℕ) := n + C₀ * (n + 5) ^ E₀
  let w₁ (n : ℕ) := B₁ * (M n + 4) ^ E₁
  have pw₁ : PolynomialWidth w₁ := by unfold w₁ M; crt_poly
  obtain ⟨B, E, hBE⟩ := poly_const_pow SplitClean99.splitClean99Const SplitClean99.splitClean99Exp pw₁
  refine ⟨B, E, fun {L A} _ _ _ _ h => ?_⟩
  let n := Fintype.card (L ⊕ A)
  obtain ⟨W₀, q₀, dq₀, wq₀, hact₀⟩ := Hzero (L := L) (A := A)
  let hL : Program ((L ⊕ A) ⊕ W₀.Wire) := parallel [h] ([] : Program W₀.Wire)
  let body : Program ((L ⊕ A) ⊕ W₀.Wire) := hL ++ q₀ ++ hL
  have dhL : depth hL = 1 := by
    change depth (parallel [h] ([] : Program W₀.Wire)) = 1
    rw [parallel_depth]
    rfl
  have dbody : depth body ≤ D := by
    have heq : depth body = depth hL + depth q₀ + depth hL := by
      simp only [body, depth, List.length_append]
    rw [heq, dhL]
    dsimp only [D]
    omega
  have size : Fintype.card ((L ⊕ A) ⊕ W₀.Wire) ≤ M n := by
    apply wq₀.trans
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have ha : Fintype.card A ≤ n := by
      dsimp only [n]
      rw [Fintype.card_sum]
      exact Nat.le_add_left _ _
    omega
  have hact : ∀ ψ, run body (cleanInput ψ) = cleanInput (run [h] (zeroReflection (run [h] ψ))) := by
    intro ψ
    simp only [body, run_append]
    rw [logical_action [h], hact₀, logical_action [h]]
  obtain ⟨R₁, q₁, hq₁, dq₁, wq₁⟩ :=
    CompilerCompression.native SplitClean99.direct138 W₀ body
      (fun ψ => run [h] (zeroReflection (run [h] ψ))) (M n) D size dbody hact
  have wq₁' : Fintype.card ((L ⊕ A) ⊕ R₁.Wire) ≤ w₁ n := wq₁.trans (width1 (M n))
  obtain ⟨sc, wsc⟩ := SplitClean99.SplitClean.ofClean138 hq₁ dq₁ wq₁'
  exact ⟨sc, wsc.trans (hBE n)⟩

/-- Compile any depth-≤-`D` native program to native depth `≤ 99` and at most `22`
T-bearing clocks, with polynomial total width. -/
theorem compile_native_99_22 (D : ℕ) :
    ∃ B E : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : Program W),
      depth p ≤ D → ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Clean q (run p) ∧ depth q ≤ 99 ∧ FactoryTSlots23.tClocks q ≤ 22 ∧
        Fintype.card (W ⊕ R.Wire) ≤ B * (Fintype.card W + 4) ^ E := by
  obtain ⟨B₁, E₁, compile1⟩ := FastCollapse.compile_middle SplitClean99.direct138 D
  let w₁ (n : ℕ) := B₁ * (n + 4) ^ E₁
  have pw₁ : PolynomialWidth w₁ := ⟨B₁, E₁, fun _ => le_rfl⟩
  obtain ⟨B, E, hBE⟩ :=
    poly_const_pow Efficient.stage2Compiler99.polyConst Efficient.stage2Compiler99.polyExp pw₁
  refine ⟨B, E, fun {W} _ _ p dp => ?_⟩
  obtain ⟨R₁, q₁, ⟨ζ₁, hζ₁, hact₁⟩, dq₁, wq₁⟩ := compile1 p dp
  let N := Fintype.card (W ⊕ R₁.Wire)
  let e : W ⊕ R₁.Wire ≃ Fin N := Fintype.equivFin (W ⊕ R₁.Wire)
  let q₁' : Program (Fin N) := q₁.map (Layer.rename e.toEmbedding)
  have dq₁' : q₁'.length ≤ 138 := by simpa [q₁', depth, SplitClean99.direct138] using dq₁
  obtain ⟨R₂, q₂, ⟨ζ₂, hζ₂, hact₂⟩, dq₂, tq₂, wq₂⟩ :=
    SplitClean99.direct_99_stage2_tClocks_22 N q₁' dq₁'
  let f : Fin N ⊕ R₂.Wire ≃ W ⊕ (R₁.Wire ⊕ R₂.Wire) :=
    (Equiv.sumCongr e.symm (Equiv.refl R₂.Wire)).trans (Equiv.sumAssoc W R₁.Wire R₂.Wire)
  let q : Program (W ⊕ (R₁.Wire ⊕ R₂.Wire)) := q₂.map (Layer.rename f.toEmbedding)
  have hf_clean (χ : Ket W) :
      relabel f (cleanInput (A := R₂.Wire) (relabel e (cleanInput (A := R₁.Wire) χ))) =
        cleanInput (A := R₁.Wire ⊕ R₂.Wire) χ := by
    have h1 : relabel (Equiv.sumCongr e.symm (Equiv.refl R₂.Wire))
        (cleanInput (A := R₂.Wire) (relabel e (cleanInput (A := R₁.Wire) χ))) =
        cleanInput (A := R₂.Wire) (cleanInput (A := R₁.Wire) χ) := by
      funext x
      have hinv : (fun i : W ⊕ R₁.Wire => x (.inl (e.symm (e i)))) = fun i => x (.inl i) := by
        funext i; simp
      change (if ∀ a : R₂.Wire, x (.inr a) = false then
          cleanInput (A := R₁.Wire) χ (fun i => x (.inl (e.symm (e i)))) else 0) = _
      rw [hinv]
      rfl
    change relabel (Equiv.sumAssoc W R₁.Wire R₂.Wire)
      (relabel (Equiv.sumCongr e.symm (Equiv.refl R₂.Wire))
        (cleanInput (A := R₂.Wire) (relabel e (cleanInput (A := R₁.Wire) χ)))) = _
    rw [h1, nested_input]
  refine ⟨R₁.sum R₂, q, ⟨ζ₂ * ζ₁, by rw [norm_mul, hζ₂, hζ₁, mul_one], fun ψ => ?_⟩,
    ?_, ?_, ?_⟩
  · change run (q₂.map (Layer.rename f.toEmbedding)) (cleanInput (A := R₁.Wire ⊕ R₂.Wire) ψ) = _
    rw [← hf_clean ψ, rename_run, hact₂]
    have hstep : run q₁' (relabel e (cleanInput (A := R₁.Wire) ψ)) =
        ζ₁ • relabel e (cleanInput (A := R₁.Wire) (run p ψ)) := by
      dsimp only [q₁']
      rw [rename_run, hact₁ ψ]
      rfl
    rw [hstep, Manuscript.cleanInput_smul, smul_smul]
    change relabel f ((ζ₂ * ζ₁) • cleanInput (relabel e (cleanInput (run p ψ)))) = _
    change (ζ₂ * ζ₁) • relabel f (cleanInput (relabel e (cleanInput (run p ψ)))) = _
    rw [hf_clean]
  · simpa only [q, depth, List.length_map] using dq₂
  · simpa only [q, FactoryTSlots23.tClocks_rename] using tq₂
  · change Fintype.card (W ⊕ (R₁.Wire ⊕ R₂.Wire)) ≤ _
    rw [← Fintype.card_congr f]
    have hpow : N ≤ w₁ (Fintype.card W) := wq₁
    exact wq₂.trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hpow 1) _)).trans
        (hBE (Fintype.card W)))

end SplitAndNative99

/-! ## Section 3: Hoisted-factory phase-one amplification (`amplify_structured_50`) -/

section AmplifyStructured50

private theorem crun_place_inl_tensor {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (p : CProgram A) (ok : NativePhase p) (ψ : Ket A) (φ : Ket B) :
    crun (cplace (Function.Embedding.inl : A ↪ A ⊕ B) p) (tensor ψ φ) =
      tensor (crun p ψ) φ := by
  funext x
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have act := congrFun (crun_place_slice p ok (tensor ψ φ) b) a
  change crun _ _ (Sum.elim a b) = crun p _ a at act
  have he : Sum.elim a b = x := by funext i; cases i <;> rfl
  rw [he] at act
  rw [act]
  have slice : Spectator.slice (tensor ψ φ) b = φ b • ψ := by
    funext y
    change ψ y * φ b = φ b * ψ y
    exact mul_comm _ _
  rw [slice, ← crunLinear_apply, map_smul, crunLinear_apply]
  change φ b * crun p ψ a = crun p ψ a * φ b
  exact mul_comm _ _

private theorem crun_place_equiv_tensor {A B V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq V]
    [Fintype B] (e : A ⊕ B ≃ V) (p : CProgram A) (ok : NativePhase p) (ψ : Ket A) (φ : Ket B) :
    crun (cplace ((Function.Embedding.inl : A ↪ A ⊕ B).trans e.toEmbedding) p)
      (relabel e (tensor ψ φ)) =
        relabel e (tensor (crun p ψ) φ) := by
  rw [← cplace_comp, crun_place_equiv e _ (nativePhase_place _ ok),
    crun_place_inl_tensor p ok ψ φ]

private theorem nativeTDepth_cparallel_of_noT_left {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : CProgram A) (q : CProgram B)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, MagicNormalization.nativeT g = false) :
    MagicNormalization.nativeTDepth (cparallel p q) = MagicNormalization.nativeTDepth q := by
  have noT_clock : ∀ l ∈ p, MagicNormalization.clockT l = false := by
    intro l hl
    unfold MagicNormalization.clockT
    apply List.any_eq_false.mpr
    intro g hg
    rw [hp l hl g hg]
    decide
  have hlayer : ∀ (a : CLayer A) (b : CLayer B),
      MagicNormalization.clockT (cparallelLayer a b) =
        (MagicNormalization.clockT a || MagicNormalization.clockT b) := by
    intro a b
    unfold MagicNormalization.clockT cparallelLayer
    rw [List.any_append]
    change (MagicNormalization.clockT (a.rename (Function.Embedding.inl : A ↪ A ⊕ B)) ||
        MagicNormalization.clockT (b.rename (Function.Embedding.inr : B ↪ A ⊕ B))) = _
    rw [TightMagic.clockT_rename, TightMagic.clockT_rename]
    rfl
  induction p generalizing q with
  | nil =>
    unfold MagicNormalization.nativeTDepth cparallel
    rw [List.filter_map, List.length_map]
    have hfn : MagicNormalization.clockT ∘
        (fun l : CLayer B => cparallelLayer (Exact.cidle : CLayer A) l) =
        MagicNormalization.clockT := by
      funext l
      change MagicNormalization.clockT (cparallelLayer (TightMagic.cidle : CLayer A) l) = _
      rw [hlayer, TightMagic.clockT_cidle, Bool.false_or]
    rw [hfn]
  | cons a ps ih =>
    have hp' : ∀ l ∈ ps, ∀ g ∈ l.gates, MagicNormalization.nativeT g = false :=
      fun l hl => hp l (List.mem_cons_of_mem _ hl)
    have hnt' : ∀ l ∈ ps, MagicNormalization.clockT l = false :=
      fun l hl => noT_clock l (List.mem_cons_of_mem _ hl)
    have ha : MagicNormalization.clockT a = false := noT_clock a List.mem_cons_self
    cases q with
    | nil =>
      change MagicNormalization.nativeTDepth
        ((a :: ps).map (fun l : CLayer A => cparallelLayer l (Exact.cidle : CLayer B))) = 0
      unfold MagicNormalization.nativeTDepth
      rw [List.filter_map, List.length_map]
      have hnil : (a :: ps).filter (MagicNormalization.clockT ∘
          (fun l : CLayer A => cparallelLayer l (Exact.cidle : CLayer B))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro l hl
        change ¬ MagicNormalization.clockT (cparallelLayer l (TightMagic.cidle : CLayer B)) = true
        rw [hlayer, noT_clock l hl, TightMagic.clockT_cidle]
        decide
      rw [hnil]
      rfl
    | cons b qs =>
      have htail := ih qs hp' hnt'
      unfold MagicNormalization.nativeTDepth at htail ⊢
      change ((cparallelLayer a b :: cparallel ps qs).filter MagicNormalization.clockT).length = _
      rw [List.filter_cons, List.filter_cons, hlayer, ha, Bool.false_or]
      cases MagicNormalization.clockT b <;> simp [htail]

private theorem crun_replicate_cidle {W : Type} [DecidableEq W] (k : ℕ) (ψ : Ket W) :
    crun (List.replicate k TightMagic.cidle) ψ = ψ := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    exact ih ψ

private theorem vacuum_tensor {A B : Type} [Fintype A] [Fintype B] :
    tensor (Relay.vacuum A) (Relay.vacuum B) = Relay.vacuum (A ⊕ B) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← NativeBank.tensor_basis]
  congr 1
  funext i
  cases i <;> rfl

private theorem crun_smul {X : Type} [DecidableEq X] (p : CProgram X) (z : ℂ) (ψ : Ket X) :
    crun p (z • ψ) = z • crun p ψ := by
  rw [← crunLinear_apply, map_smul, crunLinear_apply]

private theorem tensor_smul_left {A B : Type} (z : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor (z • ψ) φ = z • tensor ψ φ := by
  funext x; simp [tensor, mul_assoc]

private theorem tensor_smul_right {A B : Type} (z : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor ψ (z • φ) = z • tensor ψ φ := by
  funext x; simp [tensor]; ring

private theorem relabel_smul {A B : Type} (e : A ≃ B) (z : ℂ) (ψ : Ket A) :
    relabel e (z • ψ) = z • relabel e ψ := rfl

section SlotEquivs

variable (X W1 W2 W3 W4 W5 : Type)

private abbrev WorkAll := (W1 ⊕ W2) ⊕ (W3 ⊕ (W4 ⊕ W5))

private def state5 (χ : Ket X) (η₁ : Ket W1) (η₂ : Ket W2) (η₃ : Ket W3)
    (η₄ : Ket W4) (η₅ : Ket W5) (u : Ket Unit) :
    Ket ((X ⊕ WorkAll W1 W2 W3 W4 W5) ⊕ Unit) :=
  tensor (tensor χ (tensor (tensor η₁ η₂) (tensor η₃ (tensor η₄ η₅)))) u

private def slotEquiv1 :
    (X ⊕ W1) ⊕ ((W2 ⊕ (W3 ⊕ (W4 ⊕ W5))) ⊕ Unit) ≃ (X ⊕ WorkAll W1 W2 W3 W4 W5) ⊕ Unit where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr w1) => .inl (.inr (.inl (.inl w1)))
    | .inr (.inl (.inl w2)) => .inl (.inr (.inl (.inr w2)))
    | .inr (.inl (.inr w345)) => .inl (.inr (.inr w345))
    | .inr (.inr u) => .inr u
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr (.inl (.inl w1))) => .inl (.inr w1)
    | .inl (.inr (.inl (.inr w2))) => .inr (.inl (.inl w2))
    | .inl (.inr (.inr w345)) => .inr (.inl (.inr w345))
    | .inr u => .inr (.inr u)
  left_inv := by rintro ((x | w1) | ((w2 | w345) | u)) <;> rfl
  right_inv := by rintro ((x | ((w1 | w2) | w345)) | u) <;> rfl

private def slotEquiv2 :
    (X ⊕ W2) ⊕ ((W1 ⊕ (W3 ⊕ (W4 ⊕ W5))) ⊕ Unit) ≃ (X ⊕ WorkAll W1 W2 W3 W4 W5) ⊕ Unit where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr w2) => .inl (.inr (.inl (.inr w2)))
    | .inr (.inl (.inl w1)) => .inl (.inr (.inl (.inl w1)))
    | .inr (.inl (.inr w345)) => .inl (.inr (.inr w345))
    | .inr (.inr u) => .inr u
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr (.inl (.inr w2))) => .inl (.inr w2)
    | .inl (.inr (.inl (.inl w1))) => .inr (.inl (.inl w1))
    | .inl (.inr (.inr w345)) => .inr (.inl (.inr w345))
    | .inr u => .inr (.inr u)
  left_inv := by rintro ((x | w2) | ((w1 | w345) | u)) <;> rfl
  right_inv := by rintro ((x | ((w1 | w2) | w345)) | u) <;> rfl

private def slotEquiv3 :
    (X ⊕ W3) ⊕ (((W1 ⊕ W2) ⊕ (W4 ⊕ W5)) ⊕ Unit) ≃ (X ⊕ WorkAll W1 W2 W3 W4 W5) ⊕ Unit where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr w3) => .inl (.inr (.inr (.inl w3)))
    | .inr (.inl (.inl w12)) => .inl (.inr (.inl w12))
    | .inr (.inl (.inr w45)) => .inl (.inr (.inr (.inr w45)))
    | .inr (.inr u) => .inr u
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr (.inr (.inl w3))) => .inl (.inr w3)
    | .inl (.inr (.inl w12)) => .inr (.inl (.inl w12))
    | .inl (.inr (.inr (.inr w45))) => .inr (.inl (.inr w45))
    | .inr u => .inr (.inr u)
  left_inv := by rintro ((x | w3) | ((w12 | w45) | u)) <;> rfl
  right_inv := by rintro ((x | (w12 | (w3 | w45))) | u) <;> rfl

private def slotEquiv4 :
    (X ⊕ W4) ⊕ (((W1 ⊕ W2) ⊕ (W3 ⊕ W5)) ⊕ Unit) ≃ (X ⊕ WorkAll W1 W2 W3 W4 W5) ⊕ Unit where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr w4) => .inl (.inr (.inr (.inr (.inl w4))))
    | .inr (.inl (.inl w12)) => .inl (.inr (.inl w12))
    | .inr (.inl (.inr (.inl w3))) => .inl (.inr (.inr (.inl w3)))
    | .inr (.inl (.inr (.inr w5))) => .inl (.inr (.inr (.inr (.inr w5))))
    | .inr (.inr u) => .inr u
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr (.inr (.inr (.inl w4)))) => .inl (.inr w4)
    | .inl (.inr (.inl w12)) => .inr (.inl (.inl w12))
    | .inl (.inr (.inr (.inl w3))) => .inr (.inl (.inr (.inl w3)))
    | .inl (.inr (.inr (.inr (.inr w5)))) => .inr (.inl (.inr (.inr w5)))
    | .inr u => .inr (.inr u)
  left_inv := by rintro ((x | w4) | ((w12 | (w3 | w5)) | u)) <;> rfl
  right_inv := by rintro ((x | (w12 | (w3 | (w4 | w5)))) | u) <;> rfl

private def slotEquiv5 :
    (X ⊕ W5) ⊕ (((W1 ⊕ W2) ⊕ (W3 ⊕ W4)) ⊕ Unit) ≃ (X ⊕ WorkAll W1 W2 W3 W4 W5) ⊕ Unit where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr w5) => .inl (.inr (.inr (.inr (.inr w5))))
    | .inr (.inl (.inl w12)) => .inl (.inr (.inl w12))
    | .inr (.inl (.inr (.inl w3))) => .inl (.inr (.inr (.inl w3)))
    | .inr (.inl (.inr (.inr w4))) => .inl (.inr (.inr (.inr (.inl w4))))
    | .inr (.inr u) => .inr u
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr (.inr (.inr (.inr w5)))) => .inl (.inr w5)
    | .inl (.inr (.inl w12)) => .inr (.inl (.inl w12))
    | .inl (.inr (.inr (.inl w3))) => .inr (.inl (.inr (.inl w3)))
    | .inl (.inr (.inr (.inr (.inl w4)))) => .inr (.inl (.inr (.inr w4)))
    | .inr u => .inr (.inr u)
  left_inv := by rintro ((x | w5) | ((w12 | (w3 | w4)) | u)) <;> rfl
  right_inv := by rintro ((x | (w12 | (w3 | (w4 | w5)))) | u) <;> rfl

private def slotEquivX :
    X ⊕ (WorkAll W1 W2 W3 W4 W5 ⊕ Unit) ≃ (X ⊕ WorkAll W1 W2 W3 W4 W5) ⊕ Unit :=
  (Equiv.sumAssoc X (WorkAll W1 W2 W3 W4 W5) Unit).symm

private theorem relabel_slotEquiv1 (χ : Ket X) (η₁ : Ket W1) (η₂ : Ket W2) (η₃ : Ket W3)
    (η₄ : Ket W4) (η₅ : Ket W5) (u : Ket Unit) :
    relabel (slotEquiv1 X W1 W2 W3 W4 W5)
      (tensor (tensor χ η₁) (tensor (tensor η₂ (tensor η₃ (tensor η₄ η₅))) u)) =
      state5 X W1 W2 W3 W4 W5 χ η₁ η₂ η₃ η₄ η₅ u := by
  funext v
  simp only [relabel, tensor, state5, slotEquiv1, Function.comp_def, Equiv.coe_fn_mk]
  ring

private theorem relabel_slotEquiv2 (χ : Ket X) (η₁ : Ket W1) (η₂ : Ket W2) (η₃ : Ket W3)
    (η₄ : Ket W4) (η₅ : Ket W5) (u : Ket Unit) :
    relabel (slotEquiv2 X W1 W2 W3 W4 W5)
      (tensor (tensor χ η₂) (tensor (tensor η₁ (tensor η₃ (tensor η₄ η₅))) u)) =
      state5 X W1 W2 W3 W4 W5 χ η₁ η₂ η₃ η₄ η₅ u := by
  funext v
  simp only [relabel, tensor, state5, slotEquiv2, Function.comp_def, Equiv.coe_fn_mk]
  ring

private theorem relabel_slotEquiv3 (χ : Ket X) (η₁ : Ket W1) (η₂ : Ket W2) (η₃ : Ket W3)
    (η₄ : Ket W4) (η₅ : Ket W5) (u : Ket Unit) :
    relabel (slotEquiv3 X W1 W2 W3 W4 W5)
      (tensor (tensor χ η₃) (tensor (tensor (tensor η₁ η₂) (tensor η₄ η₅)) u)) =
      state5 X W1 W2 W3 W4 W5 χ η₁ η₂ η₃ η₄ η₅ u := by
  funext v
  simp only [relabel, tensor, state5, slotEquiv3, Function.comp_def, Equiv.coe_fn_mk]
  ring

private theorem relabel_slotEquiv4 (χ : Ket X) (η₁ : Ket W1) (η₂ : Ket W2) (η₃ : Ket W3)
    (η₄ : Ket W4) (η₅ : Ket W5) (u : Ket Unit) :
    relabel (slotEquiv4 X W1 W2 W3 W4 W5)
      (tensor (tensor χ η₄) (tensor (tensor (tensor η₁ η₂) (tensor η₃ η₅)) u)) =
      state5 X W1 W2 W3 W4 W5 χ η₁ η₂ η₃ η₄ η₅ u := by
  funext v
  simp only [relabel, tensor, state5, slotEquiv4, Function.comp_def, Equiv.coe_fn_mk]
  ring

private theorem relabel_slotEquiv5 (χ : Ket X) (η₁ : Ket W1) (η₂ : Ket W2) (η₃ : Ket W3)
    (η₄ : Ket W4) (η₅ : Ket W5) (u : Ket Unit) :
    relabel (slotEquiv5 X W1 W2 W3 W4 W5)
      (tensor (tensor χ η₅) (tensor (tensor (tensor η₁ η₂) (tensor η₃ η₄)) u)) =
      state5 X W1 W2 W3 W4 W5 χ η₁ η₂ η₃ η₄ η₅ u := by
  funext v
  simp only [relabel, tensor, state5, slotEquiv5, Function.comp_def, Equiv.coe_fn_mk]
  ring

private theorem relabel_slotEquivX (χ : Ket X) (η₁ : Ket W1) (η₂ : Ket W2) (η₃ : Ket W3)
    (η₄ : Ket W4) (η₅ : Ket W5) (u : Ket Unit) :
    relabel (slotEquivX X W1 W2 W3 W4 W5)
      (tensor χ (tensor (tensor (tensor η₁ η₂) (tensor η₃ (tensor η₄ η₅))) u)) =
      state5 X W1 W2 W3 W4 W5 χ η₁ η₂ η₃ η₄ η₅ u := by
  funext v
  simp only [relabel, tensor, state5, slotEquivX, Function.comp_def, Equiv.sumAssoc,
    Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
  ring

end SlotEquivs

/-- Hoisted-factory phase-one amplification of a structured half-block with an
optional unit phase `ζ` absorbed directly into the private scalar-phase gadget
during the unpreparation block (zero extra clocks). -/
theorem amplify_structured_50_phase (D : ℕ) :
    ∃ B E : ℕ, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
      (preH postH : Layer (L ⊕ A)) (prePh postPh : CLayer (L ⊕ A)) (mid : Program (L ⊕ A)),
      TightMagic.IsHadamardLayer preH → TightMagic.IsPhaseLayer prePh →
      TightMagic.IsPhaseLayer postPh → TightMagic.IsHadamardLayer postH →
      depth mid ≤ D →
      ∀ (U : RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L) (ζ : ℂ), ‖ζ‖ = 1 →
      (∀ ψ : RegisterKet L,
        FreshBlocks.block (crun ([CLayer.ofNative preH, prePh] ++ ofNative mid ++
          [postPh, CLayer.ofNative postH])) ψ.ofLp =
          (2⁻¹ * ζ) • (U ψ).ofLp) →
      ∃ (R : Register) (q : CProgram (L ⊕ R.Wire)),
        NativePhase q ∧
        cdepth q ≤ 313 ∧
        MagicNormalization.nativeTDepth q ≤ 46 ∧
        TightMagic.nonCliffordClocks q ≤ 50 ∧
        TightMagic.mixedClocks q ≤ 46 ∧
        Fintype.card (L ⊕ R.Wire) ≤ B * (Fintype.card (L ⊕ A) + 4) ^ E ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (U (WithLp.toLp 2 ψ)).ofLp := by
  obtain ⟨Bm, Em, compMid⟩ := compile_middle_split99 (4 * D)
  obtain ⟨Bz, Ez, compZero⟩ := zeroReflection_conj_split99
  let totalW (n : ℕ) := n + 3 * (Bm * (n + 4) ^ Em) + 2 * (Bz * (n + 4) ^ Ez) + 1
  have poly : PolynomialWidth totalW := by unfold totalW; crt_poly
  obtain ⟨B, E, hBE⟩ := poly
  refine ⟨B, E, fun {L A} _ _ _ _ preH postH prePh postPh mid
      hpreH hprePh hpostPh hpostH hmd U ζ hζ hblock => ?_⟩
  let X := L ⊕ A
  have mcap : depth mid ≤ 4 * D := hmd.trans (by omega)
  have invCap : depth (Inverse.program mid) ≤ 4 * D := by
    rw [Inverse.depth_program]
    exact Nat.mul_le_mul_left _ hmd
  obtain ⟨sf1, wsf1⟩ := compMid mid mcap
  obtain ⟨sz1, wsz1⟩ := compZero postH
  obtain ⟨sg, wsg⟩ := compMid (Inverse.program mid) invCap
  obtain ⟨sz2, wsz2⟩ := compZero preH
  obtain ⟨sf2, wsf2⟩ := compMid mid mcap
  let W1 := sf1.work.Wire
  let W2 := sz1.work.Wire
  let W3 := sg.work.Wire
  let W4 := sz2.work.Wire
  let W5 := sf2.work.Wire
  let WA := WorkAll W1 W2 W3 W4 W5
  let : DecidableEq (W1 ⊕ W2) := inferInstance
  let : DecidableEq (W4 ⊕ W5) := inferInstance
  let : DecidableEq (W3 ⊕ (W4 ⊕ W5)) := inferInstance
  let : DecidableEq WA := inferInstance
  let : DecidableEq (X ⊕ WA) := inferInstance
  let : DecidableEq ((X ⊕ WA) ⊕ Unit) := inferInstance
  let : DecidableEq (WA ⊕ Unit) := inferInstance
  let : DecidableEq (A ⊕ (WA ⊕ Unit)) := inferInstance
  let : DecidableEq (L ⊕ (A ⊕ (WA ⊕ Unit))) := inferInstance
  let : Fintype (W1 ⊕ W2) := inferInstance
  let : Fintype (W4 ⊕ W5) := inferInstance
  let : Fintype (W3 ⊕ (W4 ⊕ W5)) := inferInstance
  let : Fintype WA := inferInstance
  let : Fintype (X ⊕ WA) := inferInstance
  let : Fintype ((X ⊕ WA) ⊕ Unit) := inferInstance
  let : Fintype (WA ⊕ Unit) := inferInstance
  let : Fintype (A ⊕ (WA ⊕ Unit)) := inferInstance
  let : Fintype (L ⊕ (A ⊕ (WA ⊕ Unit))) := inferInstance
  let totalPhase : ℂ := sf1.phase * sz1.phase * sg.phase * sz2.phase * sf2.phase * ((-1 : ℂ) * ζ)
  have htp : ‖totalPhase‖ = 1 := by
    simp [totalPhase, sf1.unit, sz1.unit, sg.unit, sz2.unit, sf2.unit, hζ]
  -- 1. Hoisted preparation block (depth 42, CSlots prepSlots8, nativeTDepth ≤ 8)
  let paddedPre : CProgram X := List.replicate 3 TightMagic.cidle ++ [CLayer.ofNative preH, prePh]
  let prepAll : Program WA :=
    parallel (parallel sf1.prep sz1.prep) (parallel sg.prep (parallel sz2.prep sf2.prep))
  let prepBlock : CProgram ((X ⊕ WA) ⊕ Unit) :=
    cparallel (cparallel paddedPre (ofNative prepAll)) ([] : CProgram Unit)
  have hpre_ok : NativePhase paddedPre := by
    unfold paddedPre
    refine nativePhase_append ?_ (nativePhase_append (nativePhase_ofNative [preH]) hprePh.nativePhase)
    intro l hl g hg
    rw [List.eq_of_mem_replicate hl] at hg
    cases hg
  have hpre_noT : ∀ l ∈ paddedPre, ∀ g ∈ l.gates, MagicNormalization.nativeT g = false := by
    intro l hl g hg
    unfold paddedPre at hl
    rcases List.mem_append.mp hl with hl | hl
    · rw [List.eq_of_mem_replicate hl] at hg; cases hg
    · rcases List.mem_cons.mp hl with rfl | hl
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
        obtain ⟨w, rfl⟩ := hpreH u hu
        rfl
      · obtain rfl := List.mem_singleton.mp hl
        have hp := hprePh g hg
        cases g with
        | phase _ _ => rfl
        | native _ | «local» _ _ _ | mcx _ _ _ | cnz _ _ _ => exact False.elim hp
  have hpre_slots : TightMagic.CSlots FactoryTSlots23.prepSlots8 paddedPre := by
    unfold paddedPre
    have h1 : TightMagic.CSlots ({0} : Finset ℕ) [prePh] :=
      TightMagic.CSlots.singleton_phase hprePh
    have h2 : TightMagic.CSlots (({0} : Finset ℕ).image (· + [preH].length))
        (ofNative [preH] ++ [prePh]) :=
      TightMagic.CSlots.append_clifford_left hpreH.clifford h1
    have h3 := TightMagic.CSlots.padLeft 3 h2
    have hsub : (({0} : Finset ℕ).image (· + [preH].length)).image (· + 3) ⊆
        FactoryTSlots23.prepSlots8 := by
      have hlen : ([preH] : Program X).length = 1 := rfl
      rw [hlen]
      decide
    exact TightMagic.CSlots.mono hsub h3
  have hprepAll_slots : FactoryTSlots23.TSlots FactoryTSlots23.prepSlots8 prepAll :=
    (sf1.prep_tslots.parallel sz1.prep_tslots).parallel
      (sg.prep_tslots.parallel (sz2.prep_tslots.parallel sf2.prep_tslots))
  have hprepAll_depth : depth prepAll = 42 := by
    change depth (parallel (parallel sf1.prep sz1.prep)
      (parallel sg.prep (parallel sz2.prep sf2.prep))) = 42
    rw [parallel_depth, parallel_depth, parallel_depth, parallel_depth,
      sf1.prep_depth, sz1.prep_depth, sg.prep_depth, sz2.prep_depth, sf2.prep_depth]
    decide
  have hprepBlock_ok : NativePhase prepBlock :=
    cparallel_supported _ _ (cparallel_supported _ _ hpre_ok (nativePhase_ofNative _))
      (nativePhase_ofNative [])
  have hprepBlock_depth : cdepth prepBlock = 42 := by
    simp only [prepBlock, cparallel_depth, cdepth_ofNative, hprepAll_depth]
    have hp : cdepth paddedPre = 5 := rfl
    have he : cdepth ([] : CProgram Unit) = 0 := rfl
    rw [hp, he]
    decide
  have hprepBlock_slots : TightMagic.CSlots FactoryTSlots23.prepSlots8 prepBlock :=
    TightMagic.CSlots.parallel
      (TightMagic.CSlots.parallel hpre_slots (CSlots_ofNative_of_TSlots hprepAll_slots))
      (TightMagic.CSlots.of_native_clifford (p := ([] : Program Unit))
        (by simp [GeneralClifford.IsClifford]))
  have hprepBlock_nc : TightMagic.nonCliffordClocks prepBlock ≤ 8 :=
    (TightMagic.CSlots.nonCliffordClocks_le hprepBlock_slots).trans_eq
      FactoryTSlots23.prepSlots8_card
  have hprepBlock_mix : TightMagic.mixedClocks prepBlock ≤ 8 :=
    (TightMagic.mixedClocks_le_nonCliffordClocks prepBlock).trans hprepBlock_nc
  have hprepBlock_t : MagicNormalization.nativeTDepth prepBlock ≤ 8 := by
    unfold prepBlock
    rw [TightMagic.nativeTDepth_cparallel_of_noT _ _ (by simp),
      nativeTDepth_cparallel_of_noT_left _ _ hpre_noT,
      nativeTDepth_ofNative_eq_tClocks]
    exact (FactoryTSlots23.tClocks_le_card hprepAll_slots).trans_eq FactoryTSlots23.prepSlots8_card
  -- 2. Online 9-step sequence (depth 229, nativeTDepth ≤ 30, nonClifford ≤ 34, mixed ≤ 30)
  let e1 : X ⊕ W1 ↪ (X ⊕ WA) ⊕ Unit :=
    Function.Embedding.inl.trans (slotEquiv1 X W1 W2 W3 W4 W5).toEmbedding
  let e2 : X ⊕ W2 ↪ (X ⊕ WA) ⊕ Unit :=
    Function.Embedding.inl.trans (slotEquiv2 X W1 W2 W3 W4 W5).toEmbedding
  let e3 : X ⊕ W3 ↪ (X ⊕ WA) ⊕ Unit :=
    Function.Embedding.inl.trans (slotEquiv3 X W1 W2 W3 W4 W5).toEmbedding
  let e4 : X ⊕ W4 ↪ (X ⊕ WA) ⊕ Unit :=
    Function.Embedding.inl.trans (slotEquiv4 X W1 W2 W3 W4 W5).toEmbedding
  let e5 : X ⊕ W5 ↪ (X ⊕ WA) ⊕ Unit :=
    Function.Embedding.inl.trans (slotEquiv5 X W1 W2 W3 W4 W5).toEmbedding
  let eX : X ↪ (X ⊕ WA) ⊕ Unit :=
    Function.Embedding.inl.trans (slotEquivX X W1 W2 W3 W4 W5).toEmbedding
  let s1 := cplace e1 (ofNative sf1.mid)
  let p1 := cplace eX [postPh]
  let s2 := cplace e2 (ofNative sz1.mid)
  let p2 := cplace eX [TightMagic.invPhaseLayer postPh]
  let s3 := cplace e3 (ofNative sg.mid)
  let p3 := cplace eX [TightMagic.invPhaseLayer prePh]
  let s4 := cplace e4 (ofNative sz2.mid)
  let p4 := cplace eX [prePh]
  let s5 := cplace e5 (ofNative sf2.mid)
  let onlineBlock : CProgram ((X ⊕ WA) ⊕ Unit) :=
    s1 ++ p1 ++ s2 ++ p2 ++ s3 ++ p3 ++ s4 ++ p4 ++ s5
  have hinvPost : TightMagic.IsPhaseLayer (TightMagic.invPhaseLayer postPh) :=
    TightMagic.invPhaseLayer_isPhaseLayer hpostPh
  have hinvPre : TightMagic.IsPhaseLayer (TightMagic.invPhaseLayer prePh) :=
    TightMagic.invPhaseLayer_isPhaseLayer hprePh
  have honline_ok : NativePhase onlineBlock :=
    nativePhase_append (nativePhase_append (nativePhase_append (nativePhase_append
      (nativePhase_append (nativePhase_append (nativePhase_append (nativePhase_append
        (nativePhase_place _ (nativePhase_ofNative _))
        (nativePhase_place _ hpostPh.nativePhase))
        (nativePhase_place _ (nativePhase_ofNative _)))
        (nativePhase_place _ hinvPost.nativePhase))
        (nativePhase_place _ (nativePhase_ofNative _)))
        (nativePhase_place _ hinvPre.nativePhase))
        (nativePhase_place _ (nativePhase_ofNative _)))
        (nativePhase_place _ hprePh.nativePhase))
        (nativePhase_place _ (nativePhase_ofNative _))
  have cdepth_app {I : Type} [DecidableEq I] (a b : CProgram I) :
      cdepth (a ++ b) = cdepth a + cdepth b := List.length_append
  have honline_depth : cdepth onlineBlock = 229 := by
    simp only [onlineBlock, s1, s2, s3, s4, s5, p1, p2, p3, p4,
      cdepth_app, cplace_depth, cdepth_ofNative,
      sf1.mid_depth, sz1.mid_depth, sg.mid_depth, sz2.mid_depth, sf2.mid_depth]
    rfl
  have honline_t : MagicNormalization.nativeTDepth onlineBlock ≤ 30 := by
    simp only [onlineBlock, s1, s2, s3, s4, s5, p1, p2, p3, p4,
      MagicNormalization.nativeTDepth_append, TightMagic.nativeTDepth_cplace,
      nativeTDepth_ofNative_eq_tClocks,
      hpostPh.nativeTDepth, hinvPost.nativeTDepth, hinvPre.nativeTDepth, hprePh.nativeTDepth]
    have h1 := sf1.mid_tClocks
    have h2 := sz1.mid_tClocks
    have h3 := sg.mid_tClocks
    have h4 := sz2.mid_tClocks
    have h5 := sf2.mid_tClocks
    omega
  have honline_nc : TightMagic.nonCliffordClocks onlineBlock ≤ 34 := by
    simp only [onlineBlock, s1, s2, s3, s4, s5, p1, p2, p3, p4,
      TightMagic.nonCliffordClocks_append, TightMagic.nonCliffordClocks_place,
      nonCliffordClocks_ofNative_eq_tClocks]
    have h1 := sf1.mid_tClocks
    have h2 := sz1.mid_tClocks
    have h3 := sg.mid_tClocks
    have h4 := sz2.mid_tClocks
    have h5 := sf2.mid_tClocks
    have hp1 := hpostPh.nonCliffordClocks_le
    have hp2 := hinvPost.nonCliffordClocks_le
    have hp3 := hinvPre.nonCliffordClocks_le
    have hp4 := hprePh.nonCliffordClocks_le
    omega
  have honline_mix : TightMagic.mixedClocks onlineBlock ≤ 30 := by
    simp only [onlineBlock, s1, s2, s3, s4, s5, p1, p2, p3, p4,
      TightMagic.mixedClocks_append, TightMagic.mixedClocks_place,
      hpostPh.mixedClocks, hinvPost.mixedClocks, hinvPre.mixedClocks, hprePh.mixedClocks]
    have h1 := (mixedClocks_ofNative_le_tClocks sf1.mid).trans sf1.mid_tClocks
    have h2 := (mixedClocks_ofNative_le_tClocks sz1.mid).trans sz1.mid_tClocks
    have h3 := (mixedClocks_ofNative_le_tClocks sg.mid).trans sg.mid_tClocks
    have h4 := (mixedClocks_ofNative_le_tClocks sz2.mid).trans sz2.mid_tClocks
    have h5 := (mixedClocks_ofNative_le_tClocks sf2.mid).trans sf2.mid_tClocks
    omega
  -- 3. Hoisted unpreparation + private phase correction block (depth ≤ 42, CSlots unprepSlots8, nativeTDepth ≤ 8)
  let paddedPost : CProgram X := List.replicate 7 TightMagic.cidle ++ [postPh, CLayer.ofNative postH]
  let unprepAll : Program WA :=
    parallel (parallel sf1.unprep sz1.unprep) (parallel sg.unprep (parallel sz2.unprep sf2.unprep))
  let θ_corr : ℝ := -Complex.arg totalPhase
  let unprepBlock : CProgram ((X ⊕ WA) ⊕ Unit) :=
    cparallel (cparallel paddedPost (ofNative unprepAll)) (TightMagic.paddedPrivatePhase θ_corr)
  have hpost_ok : NativePhase paddedPost := by
    unfold paddedPost
    refine nativePhase_append ?_ (nativePhase_append hpostPh.nativePhase (nativePhase_ofNative [postH]))
    intro l hl g hg
    rw [List.eq_of_mem_replicate hl] at hg
    cases hg
  have hpost_noT : ∀ l ∈ paddedPost, ∀ g ∈ l.gates, MagicNormalization.nativeT g = false := by
    intro l hl g hg
    unfold paddedPost at hl
    rcases List.mem_append.mp hl with hl | hl
    · rw [List.eq_of_mem_replicate hl] at hg; cases hg
    · rcases List.mem_cons.mp hl with rfl | hl
      · have hp := hpostPh g hg
        cases g with
        | phase _ _ => rfl
        | native _ | «local» _ _ _ | mcx _ _ _ | cnz _ _ _ => exact False.elim hp
      · obtain rfl := List.mem_singleton.mp hl
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
        obtain ⟨w, rfl⟩ := hpostH u hu
        rfl
  have hpost_slots : TightMagic.CSlots FactoryTSlots23.unprepSlots8 paddedPost := by
    unfold paddedPost
    have h1 : TightMagic.CSlots ({0} : Finset ℕ) [postPh] :=
      TightMagic.CSlots.singleton_phase hpostPh
    have h2 : TightMagic.CSlots ({0} : Finset ℕ) ([postPh] ++ ofNative [postH]) :=
      TightMagic.CSlots.append_clifford_right hpostH.clifford h1
    have h3 := TightMagic.CSlots.padLeft 7 h2
    have hsub : ({0} : Finset ℕ).image (· + 7) ⊆ FactoryTSlots23.unprepSlots8 := by decide
    exact TightMagic.CSlots.mono hsub h3
  have hunprepAll_slots : FactoryTSlots23.TSlots FactoryTSlots23.unprepSlots8 unprepAll :=
    (sf1.unprep_tslots.parallel sz1.unprep_tslots).parallel
      (sg.unprep_tslots.parallel (sz2.unprep_tslots.parallel sf2.unprep_tslots))
  have hunprepAll_depth : depth unprepAll ≤ 42 := by
    change depth (parallel (parallel sf1.unprep sz1.unprep)
      (parallel sg.unprep (parallel sz2.unprep sf2.unprep))) ≤ 42
    rw [parallel_depth, parallel_depth, parallel_depth, parallel_depth]
    exact max_le (max_le sf1.unprep_depth sz1.unprep_depth)
      (max_le sg.unprep_depth (max_le sz2.unprep_depth sf2.unprep_depth))
  have hunprepBlock_ok : NativePhase unprepBlock :=
    cparallel_supported _ _ (cparallel_supported _ _ hpost_ok (nativePhase_ofNative _))
      (TightMagic.paddedPrivatePhase_nativePhase θ_corr)
  have hunprepBlock_depth : cdepth unprepBlock ≤ 42 := by
    simp only [unprepBlock, cparallel_depth, cdepth_ofNative, TightMagic.paddedPrivatePhase_depth]
    have hp : cdepth paddedPost = 9 := rfl
    rw [hp]
    omega
  have hunprepBlock_slots : TightMagic.CSlots FactoryTSlots23.unprepSlots8 unprepBlock :=
    TightMagic.CSlots.parallel
      (TightMagic.CSlots.parallel hpost_slots (CSlots_ofNative_of_TSlots hunprepAll_slots))
      (TightMagic.CSlots.mono (by decide : ({7} : Finset ℕ) ⊆ FactoryTSlots23.unprepSlots8)
        (TightMagic.paddedPrivatePhase_slots θ_corr))
  have hunprepBlock_nc : TightMagic.nonCliffordClocks unprepBlock ≤ 8 :=
    (TightMagic.CSlots.nonCliffordClocks_le hunprepBlock_slots).trans_eq
      FactoryTSlots23.unprepSlots8_card
  have hunprepBlock_mix : TightMagic.mixedClocks unprepBlock ≤ 8 :=
    (TightMagic.mixedClocks_le_nonCliffordClocks unprepBlock).trans hunprepBlock_nc
  have hunprepBlock_t : MagicNormalization.nativeTDepth unprepBlock ≤ 8 := by
    unfold unprepBlock
    rw [TightMagic.nativeTDepth_cparallel_of_noT _ _ (TightMagic.paddedPrivatePhase_noT θ_corr),
      nativeTDepth_cparallel_of_noT_left _ _ hpost_noT,
      nativeTDepth_ofNative_eq_tClocks]
    exact (FactoryTSlots23.tClocks_le_card hunprepAll_slots).trans_eq
      FactoryTSlots23.unprepSlots8_card
  -- 4. Full circuit on `(X ⊕ WA) ⊕ Unit`, then reindex to `L ⊕ (A ⊕ (WA ⊕ Unit))`
  let core : CProgram ((X ⊕ WA) ⊕ Unit) := prepBlock ++ onlineBlock ++ unprepBlock
  have hcore_ok : NativePhase core :=
    nativePhase_append (nativePhase_append hprepBlock_ok honline_ok) hunprepBlock_ok
  let finalEquiv : ((L ⊕ A) ⊕ WA) ⊕ Unit ≃ L ⊕ (A ⊕ (WA ⊕ Unit)) :=
    (Equiv.sumAssoc (L ⊕ A) WA Unit).trans (Equiv.sumAssoc L A (WA ⊕ Unit))
  let out : CProgram (L ⊕ (A ⊕ (WA ⊕ Unit))) := cplace finalEquiv.toEmbedding core
  let R : Register := ⟨A ⊕ (WA ⊕ Unit), inferInstance, inferInstance⟩
  refine ⟨R, out, nativePhase_place _ hcore_ok, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cdepth ≤ 313
    simp only [out, core, cplace_depth, cdepth_app, hprepBlock_depth, honline_depth]
    omega
  · -- nativeTDepth ≤ 46
    simp only [out, core, TightMagic.nativeTDepth_cplace, MagicNormalization.nativeTDepth_append]
    omega
  · -- nonCliffordClocks ≤ 50
    simp only [out, core, TightMagic.nonCliffordClocks_place, TightMagic.nonCliffordClocks_append]
    omega
  · -- mixedClocks ≤ 46
    simp only [out, core, TightMagic.mixedClocks_place, TightMagic.mixedClocks_append]
    omega
  · -- Polynomial width
    change Fintype.card (L ⊕ (A ⊕ (WA ⊕ Unit))) ≤ _
    have hcard : Fintype.card (L ⊕ (A ⊕ (WA ⊕ Unit))) =
        Fintype.card X + (Fintype.card W1 + Fintype.card W2 + Fintype.card W3 +
          Fintype.card W4 + Fintype.card W5) + 1 := by
      simp only [X, WA, WorkAll, Fintype.card_sum, Fintype.card_unit]
      omega
    rw [hcard]
    have h1 : Fintype.card W1 ≤ Bm * (Fintype.card X + 4) ^ Em := by
      rw [Fintype.card_sum] at wsf1; exact (Nat.le_add_left _ _).trans wsf1
    have h2 : Fintype.card W2 ≤ Bz * (Fintype.card X + 4) ^ Ez := by
      rw [Fintype.card_sum] at wsz1; exact (Nat.le_add_left _ _).trans wsz1
    have h3 : Fintype.card W3 ≤ Bm * (Fintype.card X + 4) ^ Em := by
      rw [Fintype.card_sum] at wsg; exact (Nat.le_add_left _ _).trans wsg
    have h4 : Fintype.card W4 ≤ Bz * (Fintype.card X + 4) ^ Ez := by
      rw [Fintype.card_sum] at wsz2; exact (Nat.le_add_left _ _).trans wsz2
    have h5 : Fintype.card W5 ≤ Bm * (Fintype.card X + 4) ^ Em := by
      rw [Fintype.card_sum] at wsf2; exact (Nat.le_add_left _ _).trans wsf2
    have htot : Fintype.card X + (Fintype.card W1 + Fintype.card W2 + Fintype.card W3 +
        Fintype.card W4 + Fintype.card W5) + 1 ≤ totalW (Fintype.card X) := by
      dsimp only [totalW]
      omega
    exact htot.trans (hBE (Fintype.card X))
  · -- Exact phase-1 action on cleanInput ψ
    intro ψ
    let base : CProgram X := [CLayer.ofNative preH, prePh] ++ ofNative mid ++ [postPh, CLayer.ofNative postH]
    let inv : CProgram X :=
      [CLayer.ofNative postH, TightMagic.invPhaseLayer postPh] ++
        ofNative (Inverse.program mid) ++
        [TightMagic.invPhaseLayer prePh, CLayer.ofNative preH]
    have hbase_ok : NativePhase base :=
      nativePhase_append
        (nativePhase_append (nativePhase_append (nativePhase_ofNative [preH]) hprePh.nativePhase)
          (nativePhase_ofNative mid))
        (nativePhase_append hpostPh.nativePhase (nativePhase_ofNative [postH]))
    have hcancel : ∀ χ : Ket X, crun inv (crun base χ) = χ := by
      intro χ
      simp only [inv, base, crun_append]
      change crun [CLayer.ofNative preH]
        (crun [TightMagic.invPhaseLayer prePh]
          (crun (ofNative (Inverse.program mid))
            (crun [TightMagic.invPhaseLayer postPh]
              (crun [CLayer.ofNative postH]
                (crun [CLayer.ofNative postH]
                  (crun [postPh]
                    (crun (ofNative mid)
                      (crun [prePh] (crun [CLayer.ofNative preH] χ))))))))) = χ
      rw [hpostH.crun_twice, TightMagic.invPhaseLayer_cancel_left hpostPh,
        crun_ofNative, crun_ofNative, Inverse.cancel,
        TightMagic.invPhaseLayer_cancel_left hprePh, hpreH.crun_twice]
    let U' : RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L := U.trans (AbsoluteCollapse.phaseIsometry ζ hζ)
    have hU'_apply (ξ : RegisterKet L) : (U' ξ).ofLp = ζ • (U ξ).ofLp := rfl
    have hblock' (ξ : RegisterKet L) :
        FreshBlocks.block (crun base) ξ.ofLp = (2⁻¹ : ℂ) • (U' ξ).ofLp := by
      rw [hU'_apply, smul_smul]
      exact hblock ξ
    have hamp : crun base (zeroReflection (crun inv (zeroReflection (crun base (cleanInput ψ))))) =
        ((-1 : ℂ) * ζ) • cleanInput (U (WithLp.toLp 2 ψ)).ofLp := by
      have h := amplify_ket base inv hbase_ok hcancel U' hblock' ψ
      rw [h, hU'_apply, Manuscript.cleanInput_smul, smul_smul]
    -- Helper: relabeling `finalEquiv` converts `state5` with all vacua into `cleanInput`
    have hpack (ξ : Ket L) :
        relabel finalEquiv
          (state5 X W1 W2 W3 W4 W5 (cleanInput (A := A) ξ)
            (Relay.vacuum W1) (Relay.vacuum W2) (Relay.vacuum W3)
            (Relay.vacuum W4) (Relay.vacuum W5) (Relay.vacuum Unit)) =
          cleanInput (A := A ⊕ (WA ⊕ Unit)) ξ := by
      have hvacAll : tensor (tensor (Relay.vacuum W1) (Relay.vacuum W2))
          (tensor (Relay.vacuum W3) (tensor (Relay.vacuum W4) (Relay.vacuum W5))) =
          Relay.vacuum WA := by
        simp only [WA, WorkAll, vacuum_tensor]
      have hst : state5 X W1 W2 W3 W4 W5 (cleanInput (A := A) ξ)
            (Relay.vacuum W1) (Relay.vacuum W2) (Relay.vacuum W3)
            (Relay.vacuum W4) (Relay.vacuum W5) (Relay.vacuum Unit) =
          cleanInput (A := Unit) (cleanInput (A := WA) (cleanInput (A := A) ξ)) := by
        unfold state5
        rw [hvacAll, Relay.vacuum, Relay.vacuum, ← clean_tensor, ← clean_tensor]
      rw [hst]
      change relabel ((Equiv.sumAssoc (L ⊕ A) WA Unit).trans (Equiv.sumAssoc L A (WA ⊕ Unit)))
        (cleanInput (A := Unit) (cleanInput (A := WA) (cleanInput (A := A) ξ))) = _
      have htrans : ∀ (χ : Ket (((L ⊕ A) ⊕ WA) ⊕ Unit)),
          relabel ((Equiv.sumAssoc (L ⊕ A) WA Unit).trans (Equiv.sumAssoc L A (WA ⊕ Unit))) χ =
            relabel (Equiv.sumAssoc L A (WA ⊕ Unit)) (relabel (Equiv.sumAssoc (L ⊕ A) WA Unit) χ) :=
        fun _ => rfl
      rw [htrans, nested_input, nested_input]
    -- Trace the 3 blocks on `state5`
    let p1s := run sf1.prep (Relay.vacuum W1)
    let p2s := run sz1.prep (Relay.vacuum W2)
    let p3s := run sg.prep (Relay.vacuum W3)
    let p4s := run sz2.prep (Relay.vacuum W4)
    let p5s := run sf2.prep (Relay.vacuum W5)
    let χ0 := crun [CLayer.ofNative preH, prePh] (cleanInput (A := A) ψ)
    have hstep_prep :
        crun prepBlock
          (state5 X W1 W2 W3 W4 W5 (cleanInput (A := A) ψ)
            (Relay.vacuum W1) (Relay.vacuum W2) (Relay.vacuum W3)
            (Relay.vacuum W4) (Relay.vacuum W5) (Relay.vacuum Unit)) =
          state5 X W1 W2 W3 W4 W5 χ0 p1s p2s p3s p4s p5s (Relay.vacuum Unit) := by
      unfold prepBlock state5
      rw [cparallel_tensor _ _ (cparallel_supported _ _ hpre_ok (nativePhase_ofNative _))
        (by intro l hl; cases hl),
        cparallel_tensor _ _ hpre_ok (nativePhase_ofNative _)]
      have hpre_act : crun paddedPre (cleanInput (A := A) ψ) = χ0 := by
        unfold paddedPre χ0
        rw [crun_append, crun_replicate_cidle]
      have hprep_act :
          run prepAll (tensor (tensor (Relay.vacuum W1) (Relay.vacuum W2))
            (tensor (Relay.vacuum W3) (tensor (Relay.vacuum W4) (Relay.vacuum W5)))) =
          tensor (tensor p1s p2s) (tensor p3s (tensor p4s p5s)) := by
        change run (parallel (parallel sf1.prep sz1.prep)
          (parallel sg.prep (parallel sz2.prep sf2.prep))) _ = _
        rw [parallel_run, parallel_run, parallel_run, parallel_run]
      rw [hpre_act, crun_ofNative, hprep_act]
      rfl
    -- Trace the 9 steps of `onlineBlock`
    let χ1 := run mid χ0
    let χ2 := crun [postPh] χ1
    let χ3 := run [postH] (zeroReflection (run [postH] χ2))
    let χ4 := crun [TightMagic.invPhaseLayer postPh] χ3
    let χ5 := run (Inverse.program mid) χ4
    let χ6 := crun [TightMagic.invPhaseLayer prePh] χ5
    let χ7 := run [preH] (zeroReflection (run [preH] χ6))
    let χ8 := crun [prePh] χ7
    let χ9 := run mid χ8
    have hstep_s1 :
        crun s1 (state5 X W1 W2 W3 W4 W5 χ0 p1s p2s p3s p4s p5s (Relay.vacuum Unit)) =
          sf1.phase • state5 X W1 W2 W3 W4 W5 χ1 sf1.residual p2s p3s p4s p5s (Relay.vacuum Unit) := by
      rw [← relabel_slotEquiv1]
      dsimp only [s1, e1]
      rw [crun_place_equiv_tensor _ _ (nativePhase_ofNative _), crun_ofNative, sf1.mid_exact,
        tensor_smul_left, relabel_smul, relabel_slotEquiv1]
    have hstep_p1 :
        crun p1 (state5 X W1 W2 W3 W4 W5 χ1 sf1.residual p2s p3s p4s p5s (Relay.vacuum Unit)) =
          state5 X W1 W2 W3 W4 W5 χ2 sf1.residual p2s p3s p4s p5s (Relay.vacuum Unit) := by
      rw [← relabel_slotEquivX]
      dsimp only [p1, eX]
      rw [crun_place_equiv_tensor _ _ hpostPh.nativePhase, relabel_slotEquivX]
    have hstep_s2 :
        crun s2 (state5 X W1 W2 W3 W4 W5 χ2 sf1.residual p2s p3s p4s p5s (Relay.vacuum Unit)) =
          sz1.phase • state5 X W1 W2 W3 W4 W5 χ3 sf1.residual sz1.residual p3s p4s p5s (Relay.vacuum Unit) := by
      rw [← relabel_slotEquiv2]
      dsimp only [s2, e2]
      rw [crun_place_equiv_tensor _ _ (nativePhase_ofNative _), crun_ofNative, sz1.mid_exact,
        tensor_smul_left, relabel_smul, relabel_slotEquiv2]
    have hstep_p2 :
        crun p2 (state5 X W1 W2 W3 W4 W5 χ3 sf1.residual sz1.residual p3s p4s p5s (Relay.vacuum Unit)) =
          state5 X W1 W2 W3 W4 W5 χ4 sf1.residual sz1.residual p3s p4s p5s (Relay.vacuum Unit) := by
      rw [← relabel_slotEquivX]
      dsimp only [p2, eX]
      rw [crun_place_equiv_tensor _ _ hinvPost.nativePhase, relabel_slotEquivX]
    have hstep_s3 :
        crun s3 (state5 X W1 W2 W3 W4 W5 χ4 sf1.residual sz1.residual p3s p4s p5s (Relay.vacuum Unit)) =
          sg.phase • state5 X W1 W2 W3 W4 W5 χ5 sf1.residual sz1.residual sg.residual p4s p5s (Relay.vacuum Unit) := by
      rw [← relabel_slotEquiv3]
      dsimp only [s3, e3]
      rw [crun_place_equiv_tensor _ _ (nativePhase_ofNative _), crun_ofNative, sg.mid_exact,
        tensor_smul_left, relabel_smul, relabel_slotEquiv3]
    have hstep_p3 :
        crun p3 (state5 X W1 W2 W3 W4 W5 χ5 sf1.residual sz1.residual sg.residual p4s p5s (Relay.vacuum Unit)) =
          state5 X W1 W2 W3 W4 W5 χ6 sf1.residual sz1.residual sg.residual p4s p5s (Relay.vacuum Unit) := by
      rw [← relabel_slotEquivX]
      dsimp only [p3, eX]
      rw [crun_place_equiv_tensor _ _ hinvPre.nativePhase, relabel_slotEquivX]
    have hstep_s4 :
        crun s4 (state5 X W1 W2 W3 W4 W5 χ6 sf1.residual sz1.residual sg.residual p4s p5s (Relay.vacuum Unit)) =
          sz2.phase • state5 X W1 W2 W3 W4 W5 χ7 sf1.residual sz1.residual sg.residual sz2.residual p5s (Relay.vacuum Unit) := by
      rw [← relabel_slotEquiv4]
      dsimp only [s4, e4]
      rw [crun_place_equiv_tensor _ _ (nativePhase_ofNative _), crun_ofNative, sz2.mid_exact,
        tensor_smul_left, relabel_smul, relabel_slotEquiv4]
    have hstep_p4 :
        crun p4 (state5 X W1 W2 W3 W4 W5 χ7 sf1.residual sz1.residual sg.residual sz2.residual p5s (Relay.vacuum Unit)) =
          state5 X W1 W2 W3 W4 W5 χ8 sf1.residual sz1.residual sg.residual sz2.residual p5s (Relay.vacuum Unit) := by
      rw [← relabel_slotEquivX]
      dsimp only [p4, eX]
      rw [crun_place_equiv_tensor _ _ hprePh.nativePhase, relabel_slotEquivX]
    have hstep_s5 :
        crun s5 (state5 X W1 W2 W3 W4 W5 χ8 sf1.residual sz1.residual sg.residual sz2.residual p5s (Relay.vacuum Unit)) =
          sf2.phase • state5 X W1 W2 W3 W4 W5 χ9 sf1.residual sz1.residual sg.residual sz2.residual sf2.residual (Relay.vacuum Unit) := by
      rw [← relabel_slotEquiv5]
      dsimp only [s5, e5]
      rw [crun_place_equiv_tensor _ _ (nativePhase_ofNative _), crun_ofNative, sf2.mid_exact,
        tensor_smul_left, relabel_smul, relabel_slotEquiv5]
    have hstep_online :
        crun onlineBlock (state5 X W1 W2 W3 W4 W5 χ0 p1s p2s p3s p4s p5s (Relay.vacuum Unit)) =
          (sf1.phase * sz1.phase * sg.phase * sz2.phase * sf2.phase) •
            state5 X W1 W2 W3 W4 W5 χ9 sf1.residual sz1.residual sg.residual sz2.residual sf2.residual (Relay.vacuum Unit) := by
      unfold onlineBlock
      simp only [crun_append, hstep_s1, crun_smul, hstep_p1, hstep_s2, hstep_p2,
        hstep_s3, hstep_p3, hstep_s4, hstep_p4, hstep_s5, smul_smul]
    -- Final post-exterior + unprep + phase cancel
    have hpost_eq : crun [postPh, CLayer.ofNative postH] χ9 =
        crun base (zeroReflection (crun inv (zeroReflection (crun base (cleanInput (A := A) ψ))))) := by
      have h2 (a b : CLayer X) (χ : Ket X) : crun [a, b] χ = crun [b] (crun [a] χ) := rfl
      have h1 (l : Layer X) (χ : Ket X) : crun [CLayer.ofNative l] χ = run [l] χ := crun_ofNative [l] χ
      simp only [base, inv, χ9, χ8, χ7, χ6, χ5, χ4, χ3, χ2, χ1, χ0, crun_append, crun_ofNative, h2, h1]
    have hphase_cancel : Complex.exp (Complex.I * (θ_corr : ℂ)) * totalPhase = 1 := by
      have hexp : Complex.exp ((Complex.arg totalPhase : ℂ) * Complex.I) = totalPhase := by
        simpa [htp] using Complex.norm_mul_exp_arg_mul_I totalPhase
      dsimp only [θ_corr]
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm Complex.I, hexp]
      exact inv_mul_cancel₀ (fun h0 => by simp [h0] at htp)
    have hstep_unprep :
        crun unprepBlock
          (state5 X W1 W2 W3 W4 W5 χ9 sf1.residual sz1.residual sg.residual sz2.residual sf2.residual (Relay.vacuum Unit)) =
          (Complex.exp (Complex.I * (θ_corr : ℂ)) * ((-1 : ℂ) * ζ)) •
            state5 X W1 W2 W3 W4 W5 (cleanInput (A := A) (U (WithLp.toLp 2 ψ)).ofLp)
              (Relay.vacuum W1) (Relay.vacuum W2) (Relay.vacuum W3)
              (Relay.vacuum W4) (Relay.vacuum W5) (Relay.vacuum Unit) := by
      unfold unprepBlock state5
      rw [cparallel_tensor _ _ (cparallel_supported _ _ hpost_ok (nativePhase_ofNative _))
        (TightMagic.paddedPrivatePhase_nativePhase θ_corr),
        cparallel_tensor _ _ hpost_ok (nativePhase_ofNative _)]
      have hpost_act : crun paddedPost χ9 =
          ((-1 : ℂ) * ζ) • cleanInput (A := A) (U (WithLp.toLp 2 ψ)).ofLp := by
        unfold paddedPost
        rw [crun_append, crun_replicate_cidle, hpost_eq, hamp]
      have hunprep_act :
          run unprepAll (tensor (tensor sf1.residual sz1.residual)
            (tensor sg.residual (tensor sz2.residual sf2.residual))) =
          tensor (tensor (Relay.vacuum W1) (Relay.vacuum W2))
            (tensor (Relay.vacuum W3) (tensor (Relay.vacuum W4) (Relay.vacuum W5))) := by
        change run (parallel (parallel sf1.unprep sz1.unprep)
          (parallel sg.unprep (parallel sz2.unprep sf2.unprep))) _ = _
        rw [parallel_run, parallel_run, parallel_run, parallel_run,
          sf1.unprep_exact, sz1.unprep_exact, sg.unprep_exact,
          sz2.unprep_exact, sf2.unprep_exact]
      have hphase_act : crun (TightMagic.paddedPrivatePhase θ_corr) (Relay.vacuum Unit) =
          Complex.exp (Complex.I * (θ_corr : ℂ)) • Relay.vacuum Unit :=
        TightMagic.paddedPrivatePhase_action θ_corr
      rw [hpost_act, crun_ofNative, hunprep_act, hphase_act]
      simp only [tensor_smul_left, tensor_smul_right, smul_smul]
    -- Combine all three blocks and relabel via `finalEquiv`
    rw [← hpack ψ]
    dsimp only [out, core]
    rw [crun_place_equiv finalEquiv _ hcore_ok, crun_append, crun_append,
      hstep_prep, hstep_online, crun_smul, hstep_unprep, smul_smul]
    have htot1 : (sf1.phase * sz1.phase * sg.phase * sz2.phase * sf2.phase) *
        (Complex.exp (Complex.I * (θ_corr : ℂ)) * ((-1 : ℂ) * ζ)) = 1 := by
      calc
        _ = Complex.exp (Complex.I * (θ_corr : ℂ)) * totalPhase := by
          dsimp only [totalPhase]; ring
        _ = 1 := hphase_cancel
    rw [htot1, one_smul, hpack]

/-- Hoisted-factory phase-one amplification of a structured half-block:
physical depth `≤ 313`, native `T`-depth `≤ 46`, non-Clifford clocks `≤ 50`,
mixed clocks `≤ 46`, polynomial width, and literal phase-one action. -/
theorem amplify_structured_50 (D : ℕ) :
    ∃ B E : ℕ, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
      (preH postH : Layer (L ⊕ A)) (prePh postPh : CLayer (L ⊕ A)) (mid : Program (L ⊕ A)),
      TightMagic.IsHadamardLayer preH → TightMagic.IsPhaseLayer prePh →
      TightMagic.IsPhaseLayer postPh → TightMagic.IsHadamardLayer postH →
      depth mid ≤ D →
      ∀ (U : RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L),
      (∀ ψ : RegisterKet L,
        FreshBlocks.block (crun ([CLayer.ofNative preH, prePh] ++ ofNative mid ++
          [postPh, CLayer.ofNative postH])) ψ.ofLp =
          (2⁻¹ : ℂ) • (U ψ).ofLp) →
      ∃ (R : Register) (q : CProgram (L ⊕ R.Wire)),
        NativePhase q ∧
        cdepth q ≤ 313 ∧
        MagicNormalization.nativeTDepth q ≤ 46 ∧
        TightMagic.nonCliffordClocks q ≤ 50 ∧
        TightMagic.mixedClocks q ≤ 46 ∧
        Fintype.card (L ⊕ R.Wire) ≤ B * (Fintype.card (L ⊕ A) + 4) ^ E ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (U (WithLp.toLp 2 ψ)).ofLp := by
  obtain ⟨B, E, H⟩ := amplify_structured_50_phase D
  refine ⟨B, E, fun preH postH prePh postPh mid h1 h2 h3 h4 hd U hblock => ?_⟩
  exact H preH postH prePh postPh mid h1 h2 h3 h4 hd U 1 norm_one
    (fun ψ => by simpa only [mul_one] using hblock ψ)

/-- Convert any circuit meeting the `(313, 46, 50, 46)` resource profile into an
action-identical separated `MagicLevel 50` presentation of depth `≤ 359`. -/
theorem present_50 {W : Type} [DecidableEq W]
    (q : CProgram W) (qo : NativePhase q)
    (hd : cdepth q ≤ 313) (ht : MagicNormalization.nativeTDepth q ≤ 46)
    (hnc : TightMagic.nonCliffordClocks q ≤ 50) (hmix : TightMagic.mixedClocks q ≤ 46) :
    ∃ r : CProgram W, NativePhase r ∧ MagicLevel r 50 ∧ cdepth r ≤ 359 ∧
      MagicNormalization.nativeTDepth r ≤ 46 ∧ crun r = crun q := by
  obtain ⟨r, ro, rm, rd, rt, ract⟩ :=
    TightMagic.magic_of_nativePhase_tight_le q qo hnc (by omega : cdepth q + TightMagic.mixedClocks q ≤ 359)
  exact ⟨r, ro, rm, rd, rt.le.trans ht, funext ract⟩

end AmplifyStructured50

/-! ## Section 4: Top-level exact magic hierarchy & downstream collapse (`MagicLevel 50`) -/

section Magic50Collapse

/-- Core native/phase collapse at literal phase 1 with the full
`(cdepth ≤ 313, nativeTDepth ≤ 46, nonCliffordClocks ≤ 50, mixedClocks ≤ 46)` profile. -/
theorem native_phase_50_core (d : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W), NativePhase p → cdepth p ≤ d →
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 313 ∧
        MagicNormalization.nativeTDepth q ≤ 46 ∧
        TightMagic.nonCliffordClocks q ≤ 50 ∧
        TightMagic.mixedClocks q ≤ 46 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P * (Fintype.card W + 4) ^ Q ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ) := by
  obtain ⟨A, B, S, T, hoist⟩ := TightMagic.hoist_program_structured
  obtain ⟨F, G, amp⟩ := amplify_structured_50_phase (max 1 (PhaseHoist.middleDepth * d))
  let work (n : ℕ) := n + d * n * AbsoluteCollapse.gadgetWidth A B S T (d * n + 1) + 1
  let dim := PolynomialWidth.identity
  let const := PolynomialWidth.constant
  have prod : PolynomialWidth (fun n => d * n) := (const d).mul dim
  have workPol : PolynomialWidth work :=
    (dim.add (prod.mul ((AbsoluteCollapse.gadgetWidth_polynomial A B S T).comp
      (prod.add (const 1))))).add (const 1)
  have finalPol : PolynomialWidth (fun n => F * (n + 4) ^ G) := ⟨F, G, fun _ => le_rfl⟩
  obtain ⟨P, Q, hPQ⟩ := finalPol.comp workPol
  refine ⟨P, Q, fun {W} _ _ p ok hd => ?_⟩
  let n := Fintype.card W
  let k := d * n + 1
  let s := PhaseHoist.circuitPhases p
  have hs : s ≤ d * n := (PhaseHoist.circuitPhases_le p ok).trans (Nat.mul_le_mul_right _ hd)
  have hk : 2 * s ≤ 2 ^ k := by
    change 2 * s ≤ 2 ^ (d * n + 1)
    rw [pow_succ, Nat.mul_comm (2 ^ (d * n))]
    exact Nat.mul_le_mul_left _ (hs.trans Nat.lt_two_pow_self.le)
  let prob : ℝ := (1 - ((2 : ℝ) ^ k)⁻¹) ^ s
  have half : (1 / 2 : ℝ) ≤ prob := by
    have hh := PhaseGradientBlock.success_amplitude_ge_half (M := 2 ^ k) (by positivity) hk
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have aEq : (prob : ℂ) = PhaseHoist.amplitude k ^ PhaseHoist.circuitPhases p := by
    simp only [prob, s, PhaseHoist.amplitude, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_ofNat]
  obtain ⟨b, bw, bd⟩ := hoist k p ok
  obtain ⟨z, hz, t, tw, td⟩ := TightMagic.attenuation_block_structured (W := W) prob half
  obtain ⟨r, rw', rd⟩ := b.combine t true (by simp)
  let U := continuousUnitary p ok
  have rSize : Fintype.card (W ⊕ r.work.Wire) ≤ work n := by
    rw [Fintype.card_sum, rw', tw]
    unfold work
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (bw.trans (Nat.mul_le_mul_right _ hs)) _) 1
  have rdepth : depth r.parts.mid ≤ max 1 (PhaseHoist.middleDepth * d) := by
    apply rd.trans
    simp only [ite_true]
    rw [td]
    exact (max_le_max_right 1 (bd.trans (Nat.mul_le_mul_left _ hd))).trans_eq (max_comm ..)
  have hblock (ψ : RegisterKet W) :
      FreshBlocks.block (crun ([CLayer.ofNative r.parts.preH, r.parts.prePh] ++
        ofNative r.parts.mid ++ [r.parts.postPh, CLayer.ofNative r.parts.postH])) ψ.ofLp =
        (2⁻¹ * z) • (U ψ).ofLp := by
    change FreshBlocks.block (crun r.parts.program) ψ.ofLp = _
    rw [r.zero, LinearMap.comp_apply, LinearMap.id_apply, ← aEq, crunLinear_apply,
      continuousUnitary_apply]
    congr 1
    have neq : (prob : ℂ) ≠ 0 := by exact_mod_cast (by linarith : prob ≠ 0)
    push_cast
    field_simp
  obtain ⟨R, q, qo, qd, qt, qnc, qmix, qw, qact⟩ :=
    amp r.parts.preH r.parts.postH r.parts.prePh r.parts.postPh r.parts.mid
      r.parts.preH_had r.parts.prePh_phase r.parts.postPh_phase r.parts.postH_had
      rdepth U z hz hblock
  refine ⟨R, q, qo, qd, qt, qnc, qmix, ?_, fun ψ => ?_⟩
  · exact qw.trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right rSize 4) _)).trans
        (hPQ n))
  · simpa only [U, continuousUnitary_apply, WithLp.ofLp_toLp] using qact ψ

/-- Native/phase collapse at literal phase 1: depth `≤ 313`, native `T`-depth `≤ 46`,
and separated `MagicLevel 50` presentation of depth `≤ 359`. -/
theorem native_phase_phase_one_magic_50 (d : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W), NativePhase p → cdepth p ≤ d →
      ∃ (R : Register) (q r : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 313 ∧ MagicNormalization.nativeTDepth q ≤ 46 ∧
        NativePhase r ∧ MagicLevel r 50 ∧ cdepth r ≤ 359 ∧
        MagicNormalization.nativeTDepth r ≤ 46 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P * (Fintype.card W + 4) ^ Q ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ)) ∧ crun r = crun q := by
  obtain ⟨P, Q, core⟩ := native_phase_50_core d
  refine ⟨P, Q, fun p ok hd => ?_⟩
  obtain ⟨R, q, qo, qd, qt, qnc, qmix, qw, qact⟩ := core p ok hd
  obtain ⟨r, ro, rm, rd, rt, req⟩ := present_50 q qo qd qt qnc qmix
  exact ⟨R, q, r, qo, qd, qt, ro, rm, rd, rt, qw, qact, req⟩

private theorem nested_phase_one {W A B : Type} [Fintype A] [Fintype B]
    [DecidableEq W] [DecidableEq A] [DecidableEq B]
    (m : CProgram (W ⊕ A)) (q : CProgram ((W ⊕ A) ⊕ B)) (qo : NativePhase q)
    (f : Ket W → Ket W)
    (hm : ∀ ψ, crun m (cleanInput ψ) = cleanInput (f ψ))
    (hq : ∀ χ, crun q (cleanInput χ) = cleanInput (crun m χ)) :
    ∀ ψ, crun (cplace (Equiv.sumAssoc W A B).toEmbedding q) (cleanInput ψ) =
      cleanInput (f ψ) := by
  intro ψ
  rw [← nested_input (A := A) (B := B) ψ, crun_place_equiv _ _ qo, hq, hm, nested_input]

/-- Core generalized-gate collapse at literal phase 1 with the full
`(313, 46, 50, 46)` resource profile. -/
theorem generalized_50_core (d : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W), Generalized p → cdepth p ≤ d →
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 313 ∧
        MagicNormalization.nativeTDepth q ≤ 46 ∧
        TightMagic.nonCliffordClocks q ≤ 50 ∧
        TightMagic.mixedClocks q ≤ 46 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P * (Fintype.card W + 4) ^ Q ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ) := by
  obtain ⟨C₀, E₀, normalize⟩ := Select.generalized_branch_phase_exact
  obtain ⟨P', Q', core⟩ := native_phase_50_core (generalizedDepth * d + 9)
  let width (n : ℕ) := n + (n * (C₀ * (n + 4) ^ E₀) + 1)
  let totalW (n : ℕ) := P' * (width n + 4) ^ Q'
  have poly : PolynomialWidth totalW := by unfold totalW width; crt_poly
  obtain ⟨P, Q, cap⟩ := poly
  refine ⟨P, Q, fun {W} _ _ p ok hd => ?_⟩
  let A := Fin (Fintype.card W * (C₀ * (Fintype.card W + 4) ^ E₀)) ⊕ Unit
  let S : Register := ⟨A, inferInstance, inferInstance⟩
  obtain ⟨m, mo, md, ma⟩ := normalize p ok
  have md' : cdepth m ≤ generalizedDepth * d + 9 :=
    md.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)
  obtain ⟨R, q, qo, qd, qt, qnc, qmix, qw, qa⟩ := core m mo md'
  let e := Equiv.sumAssoc W S.Wire R.Wire
  let out := cplace e.toEmbedding q
  refine ⟨S.sum R, out, nativePhase_place _ qo,
    (cplace_depth _ _).le.trans qd,
    (TightMagic.nativeTDepth_cplace _ _).le.trans qt,
    (TightMagic.nonCliffordClocks_place _ _).le.trans qnc,
    (TightMagic.mixedClocks_place _ _).le.trans qmix,
    ?_, nested_phase_one m q qo (crun p) ma qa⟩
  change Fintype.card (W ⊕ (S.Wire ⊕ R.Wire)) ≤ _
  rw [← Fintype.card_congr e]
  have hS : Fintype.card (W ⊕ S.Wire) = width (Fintype.card W) := by
    simp [S, A, width, Fintype.card_sum, Fintype.card_fin]
  rw [hS] at qw
  exact qw.trans (cap (Fintype.card W))

/-- Fixed-depth generalized-gate collapse at literal phase 1: depth `≤ 313`,
native `T`-depth `≤ 46`, and separated `MagicLevel 50` presentation of depth `≤ 359`. -/
theorem generalized_phase_one_magic_50 (d : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W), Generalized p → cdepth p ≤ d →
      ∃ (R : Register) (q r : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 313 ∧ MagicNormalization.nativeTDepth q ≤ 46 ∧
        NativePhase r ∧ MagicLevel r 50 ∧ cdepth r ≤ 359 ∧
        MagicNormalization.nativeTDepth r ≤ 46 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P * (Fintype.card W + 4) ^ Q ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ)) ∧ crun r = crun q := by
  obtain ⟨P, Q, core⟩ := generalized_50_core d
  refine ⟨P, Q, fun p ok hd => ?_⟩
  obtain ⟨R, q, qo, qd, qt, qnc, qmix, qw, qa⟩ := core p ok hd
  obtain ⟨r, ro, rm, rd, rt, req⟩ := present_50 q qo qd qt qnc qmix
  exact ⟨R, q, r, qo, qd, qt, ro, rm, rd, rt, qw, qa, req⟩

/-- Fixed input magic-level collapse (with arbitrarily long Clifford separators)
to depth `≤ 313`, native `T`-depth `≤ 46`, and `MagicLevel 50` (depth `≤ 359`)
at literal phase 1. -/
theorem magic_phase_one_magic_50 (k : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W), MagicLevel p k →
      ∃ (R : Register) (q r : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 313 ∧ MagicNormalization.nativeTDepth q ≤ 46 ∧
        NativePhase r ∧ MagicLevel r 50 ∧ cdepth r ≤ 359 ∧
        MagicNormalization.nativeTDepth r ≤ 46 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P * (Fintype.card W + 4) ^ Q ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ)) ∧ crun r = crun q := by
  obtain ⟨P', Q', core⟩ := native_phase_50_core (max (2 * MagicExactCollapse.depthEnvelope k) 9)
  let width (n : ℕ) := n + (k + 1) * (69 * n + 86 * n ^ 2) + 1
  let totalW (n : ℕ) := P' * (width n + 4) ^ Q'
  have poly : PolynomialWidth totalW := by unfold totalW width; crt_poly
  obtain ⟨P, Q, cap⟩ := poly
  refine ⟨P, Q, fun {W} _ _ p h => ?_⟩
  obtain ⟨S, m, mo, mc, _, md, _, mw⟩ := MagicExactCollapse.exact_magic_collapse p k h
  obtain ⟨m', mo', md', ma'⟩ := Select.remove_common_phase m mo (crun p) mc
  have md'' : cdepth m' ≤ max (2 * MagicExactCollapse.depthEnvelope k) 9 :=
    md'.trans (max_le_max_right 9 md)
  let SU : Register := ⟨S.Wire ⊕ Unit, inferInstance, inferInstance⟩
  obtain ⟨R, q, qo, qd, qt, qnc, qmix, qw, qa⟩ := core m' mo' md''
  let e := Equiv.sumAssoc W SU.Wire R.Wire
  let out := cplace e.toEmbedding q
  have out_ok : NativePhase out := nativePhase_place _ qo
  have out_d : cdepth out ≤ 313 := (cplace_depth _ _).le.trans qd
  have out_t : MagicNormalization.nativeTDepth out ≤ 46 :=
    (TightMagic.nativeTDepth_cplace _ _).le.trans qt
  have out_nc : TightMagic.nonCliffordClocks out ≤ 50 :=
    (TightMagic.nonCliffordClocks_place _ _).le.trans qnc
  have out_mix : TightMagic.mixedClocks out ≤ 46 :=
    (TightMagic.mixedClocks_place _ _).le.trans qmix
  obtain ⟨r, ro, rm, rd, rt, req⟩ := present_50 out out_ok out_d out_t out_nc out_mix
  refine ⟨SU.sum R, out, r, out_ok, out_d, out_t, ro, rm, rd, rt, ?_,
    nested_phase_one m' q qo (crun p) ma' qa, req⟩
  change Fintype.card (W ⊕ (SU.Wire ⊕ R.Wire)) ≤ _
  rw [← Fintype.card_congr e]
  have hSU : Fintype.card (W ⊕ SU.Wire) ≤ width (Fintype.card W) := by
    simp only [SU, Fintype.card_sum, Fintype.card_unit, width]
    have hmw : Fintype.card W + Fintype.card S.Wire ≤
        Fintype.card W + (k + 1) * (69 * Fintype.card W + 86 * Fintype.card W ^ 2) := by
      simpa only [Fintype.card_sum, MagicExactCollapse.cliffordWidth] using mw
    omega
  exact qw.trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hSU 4) _)).trans
      (cap (Fintype.card W)))

/-- Bounded-depth local blocks separated by arbitrary Clifford circuits collapse
to depth `≤ 313`, native `T`-depth `≤ 46`, and `MagicLevel 50` (depth `≤ 359`)
at literal phase 1. -/
theorem magic_blocks_phase_one_50 (k d : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (ss : List (Program W × CProgram W)) (tail : Program W), ss.length ≤ k →
      (∀ s ∈ ss, GeneralClifford.IsClifford s.1) →
      (∀ s ∈ ss, ∀ l ∈ s.2, l.Local 2) →
      (∀ s ∈ ss, cdepth s.2 ≤ d) → GeneralClifford.IsClifford tail →
      ∃ (R : Register) (q r : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 313 ∧ MagicNormalization.nativeTDepth q ≤ 46 ∧
        NativePhase r ∧ MagicLevel r 50 ∧ cdepth r ≤ 359 ∧
        MagicNormalization.nativeTDepth r ≤ 46 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P * (Fintype.card W + 4) ^ Q ∧
        (∀ ψ, crun q (cleanInput ψ) =
          cleanInput (crun (ss.flatMap (fun s => ofNative s.1 ++ s.2) ++ ofNative tail) ψ)) ∧
        crun r = crun q := by
  obtain ⟨P, Q, build⟩ := magic_phase_one_magic_50 ((d + 1) * k)
  refine ⟨P, Q, fun ss tail hk hc hl hd ht => ?_⟩
  obtain ⟨p, ⟨m, hm, eq⟩, action⟩ :=
    FastCollapse.magicLevel_of_bounded_blocks ss tail d hc hl hd ht
  have magic : MagicLevel p ((d + 1) * k) :=
    ⟨m, hm.trans (Nat.mul_le_mul_left (d + 1) hk), eq⟩
  obtain ⟨R, q, r, qo, qd, qt, ro, rm, rd, rt, w, act, same⟩ := build p magic
  exact ⟨R, q, r, qo, qd, qt, ro, rm, rd, rt, w, fun ψ => by rw [act, action], same⟩

private theorem fixed_workspace_phase_one {W A : Type} [DecidableEq W] [DecidableEq A]
    [Fintype W] [Fintype A] (p : CProgram (W ⊕ A)) (ok : NativePhase p)
    (u : Ket W → Ket W) (h : ∀ ψ, crun p (cleanInput ψ) = cleanInput (u ψ))
    (M : ℕ) (fits : Fintype.card A ≤ M) :
    ∃ r : CProgram (W ⊕ Fin M),
      NativePhase r ∧
      cdepth r = cdepth p ∧
      MagicNormalization.nativeTDepth r = MagicNormalization.nativeTDepth p ∧
      TightMagic.nonCliffordClocks r = TightMagic.nonCliffordClocks p ∧
      TightMagic.mixedClocks r = TightMagic.mixedClocks p ∧
      ∀ ψ, crun r (cleanInput ψ) = cleanInput (u ψ) := by
  let S := Fin (M - Fintype.card A)
  let e : A ⊕ S ≃ Fin M := Fintype.equivOfCardEq (by
    simp only [S, Fintype.card_sum, Fintype.card_fin]; omega)
  let q : CProgram (W ⊕ (A ⊕ S)) :=
    cplace (Equiv.sumAssoc W A S).toEmbedding (cplace Function.Embedding.inl p)
  have qo : NativePhase q := nativePhase_place _ (nativePhase_place _ ok)
  let r : CProgram (W ⊕ Fin M) :=
    cplace (Equiv.sumCongr (Equiv.refl W) e).toEmbedding q
  have hren (ψ : Ket W) :
      relabel (Equiv.sumCongr (Equiv.refl W) e) (cleanInput (A := A ⊕ S) ψ) =
        cleanInput (A := Fin M) ψ := by
    funext x
    have heq : (∀ a : A ⊕ S, x (.inr (e a)) = false) ↔ ∀ b : Fin M, x (.inr b) = false :=
      ⟨fun ht b => by simpa using ht (e.symm b), fun ht a => ht (e a)⟩
    simp only [relabel, cleanInput, Function.comp_def, Equiv.sumCongr_apply,
      Equiv.refl_apply, Sum.map_inl, Sum.map_inr, heq]
  have hq_act (ψ : Ket W) : crun q (cleanInput (A := A ⊕ S) ψ) = cleanInput (A := A ⊕ S) (u ψ) := by
    rw [← nested_input (A := A) (B := S) ψ]
    dsimp only [q]
    rw [crun_place_equiv _ _ (nativePhase_place _ ok), crun_idle_clean p ok, h, nested_input]
  refine ⟨r, nativePhase_place _ qo, ?_, ?_, ?_, ?_, fun ψ => ?_⟩
  · simp only [r, q, cplace_depth]
  · simp only [r, q, TightMagic.nativeTDepth_cplace]
  · simp only [r, q, TightMagic.nonCliffordClocks_place]
  · simp only [r, q, TightMagic.mixedClocks_place]
  · rw [← hren ψ]
    dsimp only [r]
    rw [crun_place_equiv _ _ qo, hq_act, hren]

/-- Serial generalized-gate collapse with a single reusable polynomial workspace
independent of `f`: depth `≤ 313 * f`, native `T`-depth `≤ 46 * f`, and
separated `MagicLevel (50 * f)` presentation of depth `≤ 359 * f` at literal
phase 1. -/
theorem serial_phase_one_313 (c : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : CProgram W),
      Generalized p → ∀ f : ℕ, cdepth p ≤ c * f →
      ∃ q r : CProgram (W ⊕ Fin (P * (Fintype.card W + 4) ^ Q)),
        NativePhase q ∧ cdepth q ≤ 313 * f ∧ MagicNormalization.nativeTDepth q ≤ 46 * f ∧
        NativePhase r ∧ MagicLevel r (50 * f) ∧ cdepth r ≤ 359 * f ∧
        MagicNormalization.nativeTDepth r ≤ 46 * f ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ)) ∧ crun r = crun q := by
  obtain ⟨P, Q, build⟩ := generalized_50_core c
  refine ⟨P, Q, fun {W} _ _ p ok f len => ?_⟩
  let w := P * (Fintype.card W + 4) ^ Q
  have hcore : ∀ (f : ℕ) (p : CProgram W), Generalized p → cdepth p ≤ c * f →
      ∃ q : CProgram (W ⊕ Fin w),
        NativePhase q ∧ cdepth q ≤ 313 * f ∧
        MagicNormalization.nativeTDepth q ≤ 46 * f ∧
        TightMagic.nonCliffordClocks q ≤ 50 * f ∧
        TightMagic.mixedClocks q ≤ 46 * f ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ) := by
    intro f
    induction f with
    | zero =>
      intro p _ len0
      have eq : p = [] := List.length_eq_zero_iff.mp (by simpa [cdepth] using len0)
      subst p
      exact ⟨[], nativePhase_ofNative [], Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, fun _ => rfl⟩
    | succ f ih =>
      intro p ok lenS
      have takeOk : Generalized (p.take c) := fun l hl => ok l (List.mem_of_mem_take hl)
      have dropOk : Generalized (p.drop c) := fun l hl => ok l (List.mem_of_mem_drop hl)
      have takeD : cdepth (p.take c) ≤ c := by simp [cdepth]
      have dropD : cdepth (p.drop c) ≤ c * f := by
        simp only [cdepth, List.length_drop] at *
        rw [Nat.mul_succ] at lenS
        omega
      obtain ⟨R, a, ao, ad, at', anc, amix, aw, aa⟩ := build (p.take c) takeOk takeD
      have fit : Fintype.card R.Wire ≤ w := by
        rw [Fintype.card_sum] at aw
        exact (Nat.le_add_left ..).trans aw
      obtain ⟨q₁, q₁o, q₁d, q₁t, q₁nc, q₁mix, q₁a⟩ :=
        fixed_workspace_phase_one a ao (crun (p.take c)) aa w fit
      obtain ⟨q₂, q₂o, q₂d, q₂t, q₂nc, q₂mix, q₂a⟩ := ih (p.drop c) dropOk dropD
      refine ⟨q₁ ++ q₂, nativePhase_append q₁o q₂o, ?_, ?_, ?_, ?_, fun ψ => ?_⟩
      · rw [show cdepth (q₁ ++ q₂) = cdepth q₁ + cdepth q₂ from List.length_append,
          q₁d, Nat.mul_succ]
        omega
      · rw [MagicNormalization.nativeTDepth_append, q₁t, Nat.mul_succ]
        omega
      · rw [TightMagic.nonCliffordClocks_append, q₁nc, Nat.mul_succ]
        omega
      · rw [TightMagic.mixedClocks_append, q₁mix, Nat.mul_succ]
        omega
      · rw [crun_append, q₁a, q₂a, ← crun_append, List.take_append_drop]
  obtain ⟨q, qo, qd, qt, qnc, qmix, qa⟩ := hcore f p ok len
  obtain ⟨r, ro, rm, rd, rt, req⟩ :=
    TightMagic.magic_of_nativePhase_tight_le q qo qnc
      (by omega : cdepth q + TightMagic.mixedClocks q ≤ 359 * f)
  exact ⟨q, r, qo, qd, qt, ro, rm, rd, rt.le.trans qt, qa, funext req⟩

private theorem release_branchWork_phase_one {W A R : Type} [Fintype A] [Fintype R]
    [DecidableEq W] [DecidableEq A] [DecidableEq R] {m : ℕ}
    (F : (Fin m → Bool) → Ket W →ₗ[ℂ] Ket W)
    (G : (Fin m → Bool) → Ket (W ⊕ A) →ₗ[ℂ] Ket (W ⊕ A))
    (h : ∀ a ψ, G a (cleanInput ψ) = cleanInput (F a ψ))
    (p : CProgram (((W ⊕ A) ⊕ Fin m) ⊕ R)) (po : NativePhase p)
    (act : ∀ χ, crun p (cleanInput χ) = cleanInput (SmallRegister.IntervalSelect.dispatch G χ)) :
    ∀ ψ, crun (cplace ((Equiv.sumCongr (Select.branchWorkLayout W A (Fin m)) (Equiv.refl R)).trans
      (Equiv.sumAssoc (W ⊕ Fin m) A R)).toEmbedding p) (cleanInput ψ) =
      cleanInput (SmallRegister.IntervalSelect.dispatch F ψ) := by
  let Z := Fin m
  let e := (Equiv.sumCongr (Select.branchWorkLayout W A Z) (Equiv.refl R)).trans
    (Equiv.sumAssoc (W ⊕ Z) A R)
  have pack (φ : Ket ((W ⊕ A) ⊕ Z)) :
      relabel e (cleanInput (A := R) φ) = relabel (Equiv.sumAssoc (W ⊕ Z) A R)
        (cleanInput (A := R) (relabel (Select.branchWorkLayout W A Z) φ)) := by
    funext x; rfl
  intro ψ
  let χ := relabel (Select.branchWorkLayout W A Z).symm (cleanInput (A := A) ψ)
  have unwrap : relabel (Select.branchWorkLayout W A Z) χ = cleanInput (A := A) ψ := by
    funext x
    change cleanInput (A := A) ψ
      (x ∘ (Select.branchWorkLayout W A Z) ∘ (Select.branchWorkLayout W A Z).symm) = _
    apply congrArg (cleanInput (A := A) ψ)
    funext i
    exact congrArg x ((Select.branchWorkLayout W A Z).apply_symm_apply i)
  have initial : relabel e (cleanInput (A := R) χ) = cleanInput (A := A ⊕ R) ψ := by
    rw [pack, unwrap, nested_input]
  change crun (cplace e.toEmbedding p) (cleanInput (A := A ⊕ R) ψ) = _
  rw [← initial, crun_place_equiv _ _ po, act, pack,
    Select.dispatch_branchWork F G h ψ, nested_input]

/-- Generalized-gate SELECT for arbitrary positive branch count at literal
phase 1: depth `≤ 313`, native `T`-depth `≤ 46`, and separated `MagicLevel 50`
presentation of depth `≤ 359`. -/
theorem exact_select_generalized_magic_50 (d : ℕ) :
    ∃ C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      {M : ℕ} (p : Fin M → CProgram I), 0 < M →
      (∀ j, Generalized (p j)) → (∀ j, cdepth (p j) ≤ d) →
      let m := Nat.clog 2 M
      let U (a : Fin m → Bool) :=
        crunLinear (Select.padContinuous p (SmallRegister.IntervalFlags.addressEquiv m a))
      ∃ (R : Register) (q r : CProgram ((I ⊕ Fin m) ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 313 ∧ MagicNormalization.nativeTDepth q ≤ 46 ∧
        NativePhase r ∧ MagicLevel r 50 ∧ cdepth r ≤ 359 ∧
        MagicNormalization.nativeTDepth r ≤ 46 ∧
        Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ C * (Fintype.card I + M + 4) ^ E ∧
        (∀ ψ, crun q (cleanInput ψ) =
          cleanInput (SmallRegister.IntervalSelect.dispatch U ψ)) ∧
        crun r = crun q := by
  obtain ⟨C₀, E₀, normalize⟩ := Select.generalized_branch_phase_exact
  let D := generalizedDepth * d + 9
  obtain ⟨K, D₀, C₁, B₁, A₁, X₁, F₁, selBuild⟩ := Select.nativePhase_select_clean
  obtain ⟨P, Q, core⟩ := native_phase_50_core (K * D + D₀)
  let sA (s : ℕ) := s + s * (C₀ * (s + 4) ^ E₀) + 1
  let selW (s : ℕ) :=
    (sA s + s) +
      (2 * s + (2 * s) * sA s + 2 * (B₁ * ((2 * s) * sA s)) +
        (2 * s) * (D * sA s * (sA s * C₁ + 2)) +
        2 * (2 * s + 2 * s * A₁ + ((2 * s) * (2 * (s + 1))) * (X₁ * (s + 6) ^ F₁)))
  let totalW (s : ℕ) := P * (selW s + 4) ^ Q
  have poly : PolynomialWidth totalW := by unfold totalW selW sA; crt_poly
  obtain ⟨C, E, cap⟩ := poly
  refine ⟨C, E, fun {I} _ _ {M} p pos po pd => ?_⟩
  let n := Fintype.card I
  let m := Nat.clog 2 M
  let A := Fin (n * (C₀ * (n + 4) ^ E₀)) ⊕ Unit
  let B : Register := ⟨A, inferInstance, inferInstance⟩
  have arm (j : Fin (2 ^ m)) : ∃ q : CProgram (I ⊕ A), NativePhase q ∧ cdepth q ≤ D ∧
      ∀ ψ, crun q (cleanInput ψ) = cleanInput (crun (Select.padContinuous p j) ψ) := by
    unfold Select.padContinuous
    split
    · obtain ⟨q, qo, qd, qa⟩ := normalize _ (po _)
      exact ⟨q, qo, qd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (pd _)) _), qa⟩
    · exact ⟨[], nativePhase_ofNative [], Nat.zero_le _, fun _ => rfl⟩
  choose qs qo qd qa using arm
  obtain ⟨R, r₀, r₀o, r₀d, r₀w, r₀a⟩ := selBuild m qs D qo qd
  obtain ⟨T, q₀, q₀o, q₀d, q₀t, q₀nc, q₀mix, q₀w, q₀a⟩ := core r₀ r₀o r₀d
  let e1 := Equiv.sumAssoc ((I ⊕ A) ⊕ Fin m) R.Wire T.Wire
  let q₁ := cplace e1.toEmbedding q₀
  have q₁o : NativePhase q₁ := nativePhase_place _ q₀o
  let F_u (a : Fin m → Bool) :=
    crunLinear (Select.padContinuous p (SmallRegister.IntervalFlags.addressEquiv m a))
  let G_u (a : Fin m → Bool) :=
    crunLinear (qs (SmallRegister.IntervalFlags.addressEquiv m a))
  have hact (a : Fin m → Bool) (ψ : Ket I) : G_u a (cleanInput ψ) = cleanInput (F_u a ψ) := by
    simpa only [F_u, G_u, crunLinear_apply] using
      qa (SmallRegister.IntervalFlags.addressEquiv m a) ψ
  have q₁a : ∀ χ, crun q₁ (cleanInput χ) =
      cleanInput (SmallRegister.IntervalSelect.dispatch G_u χ) :=
    nested_phase_one r₀ q₀ q₀o (SmallRegister.IntervalSelect.dispatch G_u) r₀a q₀a
  let e2 := (Equiv.sumCongr (Select.branchWorkLayout I A (Fin m)) (Equiv.refl (R.Wire ⊕ T.Wire))).trans
    (Equiv.sumAssoc (I ⊕ Fin m) A (R.Wire ⊕ T.Wire))
  let q := cplace e2.toEmbedding q₁
  have q_ok : NativePhase q := nativePhase_place _ q₁o
  have q_d : cdepth q ≤ 313 := by
    simpa only [q, q₁, cplace_depth] using q₀d
  have q_t : MagicNormalization.nativeTDepth q ≤ 46 := by
    simpa only [q, q₁, TightMagic.nativeTDepth_cplace] using q₀t
  have q_nc : TightMagic.nonCliffordClocks q ≤ 50 := by
    simpa only [q, q₁, TightMagic.nonCliffordClocks_place] using q₀nc
  have q_mix : TightMagic.mixedClocks q ≤ 46 := by
    simpa only [q, q₁, TightMagic.mixedClocks_place] using q₀mix
  obtain ⟨r, ro, rm, rd, rt, req⟩ := present_50 q q_ok q_d q_t q_nc q_mix
  refine ⟨B.sum (R.sum T), q, r, q_ok, q_d, q_t, ro, rm, rd, rt, ?_,
    release_branchWork_phase_one F_u G_u hact q₁ q₁o q₁a, req⟩
  change Fintype.card ((I ⊕ Fin m) ⊕ (A ⊕ (R.Wire ⊕ T.Wire))) ≤ _
  rw [← Fintype.card_congr e2, ← Fintype.card_congr e1]
  let s := n + M
  have hn : n ≤ s := Nat.le_add_right ..
  have hm : m ≤ s :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := M)).le).trans (Nat.le_add_left ..)
  have hp : 2 ^ m ≤ 2 * M := by
    by_cases hM : M ≤ 1
    · rw [show m = 0 from Nat.clog_of_right_le_one hM 2]
      simp only [pow_zero]
      omega
    · have mp : 0 < m := Nat.clog_pos (by decide) (by omega)
      calc
        2 ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, show m - 1 + 1 = m by omega]
        _ ≤ M * 2 := Nat.mul_le_mul_right _ (Nat.pow_pred_clog_lt_self 2 (by omega : 1 < M)).le
        _ = 2 * M := Nat.mul_comm _ _
  have hp' : 2 ^ m ≤ 2 * s := hp.trans (Nat.mul_le_mul_left 2 (Nat.le_add_left ..))
  have hIA : Fintype.card (I ⊕ A) ≤ sA s := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, A, sA]
    have hmul : n * (C₀ * (n + 4) ^ E₀) ≤ s * (C₀ * (s + 4) ^ E₀) := by gcongr
    omega
  have hsel : Fintype.card (((I ⊕ A) ⊕ Fin m) ⊕ R.Wire) ≤ selW s := by
    have hR : Fintype.card R.Wire ≤
        2 * s + (2 * s) * sA s + 2 * (B₁ * ((2 * s) * sA s)) +
        (2 * s) * (D * sA s * (sA s * C₁ + 2)) +
        2 * (2 * s + 2 * s * A₁ + ((2 * s) * (2 * (s + 1))) * (X₁ * (s + 6) ^ F₁)) := by
      apply r₀w.trans
      gcongr
    have hIA' : Fintype.card I + Fintype.card A ≤ sA s := by
      simpa only [Fintype.card_sum] using hIA
    simp only [Fintype.card_sum, Fintype.card_fin]
    dsimp only [selW]
    omega
  exact q₀w.trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hsel 4) _)).trans
      (cap s))

private theorem project_retained_50 {V R S : Type} [Fintype R] [Fintype S]
    [DecidableEq V] [DecidableEq R] [DecidableEq S]
    (q : CProgram ((V ⊕ R) ⊕ S)) (qo : NativePhase q) (f : Ket (V ⊕ R) → Ket (V ⊕ R))
    (qa : ∀ ψ, crun q (cleanInput ψ) = cleanInput (f ψ)) (ψ : Ket V) :
    FreshBlocks.block (crun (cplace (Equiv.sumAssoc V R S).toEmbedding q)) ψ =
      FreshBlocks.block f ψ := by
  funext x
  change crun (cplace (Equiv.sumAssoc V R S).toEmbedding q) (cleanInput ψ)
    (Sum.elim x (fun _ => false)) = _
  rw [← nested_input (A := R) (B := S) ψ, crun_place_equiv _ _ qo, qa]
  change cleanInput (A := S) (f (cleanInput ψ))
    (Sum.elim x (fun _ : R ⊕ S => false) ∘ Equiv.sumAssoc V R S) = _
  have chart : Sum.elim x (fun _ : R ⊕ S => false) ∘ Equiv.sumAssoc V R S =
      Sum.elim (Sum.elim x (fun _ : R => false)) (fun _ : S => false) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  rw [chart]
  simp [cleanInput, FreshBlocks.block, FreshBlocks.projectZero]

/-- Certified QSVT collapse at literal phase 1: depth `≤ 313`, native `T`-depth `≤ 46`,
and separated `MagicLevel 50` presentation of depth `≤ 359`. -/
theorem certified_qsvt_magic_50 (k D : ℕ) :
    ∃ B F : ℕ, ∀ {V R : Type} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
      (u v : CProgram (V ⊕ R)) (target : Ket V → Ket V),
      NativePhase u → NativePhase v → cdepth u ≤ D → cdepth v ≤ D →
      (∀ ψ, crun v (crun u ψ) = ψ) → ∀ cert : Select.AdmissibleSignalSequence u v k D target,
      ∃ (S : Register) (q r : CProgram ((V ⊕ R) ⊕ S.Wire)),
        NativePhase q ∧ cdepth q ≤ 313 ∧ MagicNormalization.nativeTDepth q ≤ 46 ∧
        NativePhase r ∧ MagicLevel r 50 ∧ cdepth r ≤ 359 ∧
        MagicNormalization.nativeTDepth r ≤ 46 ∧
        Fintype.card ((V ⊕ R) ⊕ S.Wire) ≤ B * (Fintype.card (V ⊕ R) + 4) ^ F ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (Select.signalAction u v cert.steps ψ)) ∧
        crun r = crun q ∧
        ∀ ψ, FreshBlocks.block (crun (cplace (Equiv.sumAssoc V R S.Wire).toEmbedding q)) ψ =
          target ψ := by
  obtain ⟨C, E, build⟩ := Select.compile_signal_sequence
  obtain ⟨P, Q, core⟩ := native_phase_50_core (max D 736 * (6 * k + 2))
  let width (n : ℕ) := P * (n + (6 * k + 2) * (C * (n + 4) ^ E) + 4) ^ Q
  have poly : PolynomialWidth width := by unfold width; crt_poly
  obtain ⟨B, F, cap⟩ := poly
  refine ⟨B, F, fun {V R} _ _ _ _ u v target uo vo du dv _ cert => ?_⟩
  let W := V ⊕ R
  obtain ⟨A, p, po, pd, pw, pa⟩ := build D u v uo vo du dv cert.steps cert.localDepth
  obtain ⟨T, q₀, q₀o, q₀d, q₀t, q₀nc, q₀mix, q₀w, q₀a⟩ :=
    core p po (pd.trans (Nat.mul_le_mul_left _ cert.length_le))
  let e := Equiv.sumAssoc W A.Wire T.Wire
  let q := cplace e.toEmbedding q₀
  have q_ok : NativePhase q := nativePhase_place _ q₀o
  have q_d : cdepth q ≤ 313 := (cplace_depth _ _).le.trans q₀d
  have q_t : MagicNormalization.nativeTDepth q ≤ 46 :=
    (TightMagic.nativeTDepth_cplace _ _).le.trans q₀t
  have q_nc : TightMagic.nonCliffordClocks q ≤ 50 :=
    (TightMagic.nonCliffordClocks_place _ _).le.trans q₀nc
  have q_mix : TightMagic.mixedClocks q ≤ 46 :=
    (TightMagic.mixedClocks_place _ _).le.trans q₀mix
  obtain ⟨r, ro, rm, rd, rt, req⟩ := present_50 q q_ok q_d q_t q_nc q_mix
  have qa : ∀ ψ, crun q (cleanInput ψ) = cleanInput (Select.signalAction u v cert.steps ψ) :=
    nested_phase_one p q₀ q₀o (Select.signalAction u v cert.steps) pa q₀a
  refine ⟨A.sum T, q, r, q_ok, q_d, q_t, ro, rm, rd, rt, ?_, qa, req, fun ψ => ?_⟩
  · change Fintype.card (W ⊕ (A.Wire ⊕ T.Wire)) ≤ _
    rw [← Fintype.card_congr e]
    have w := pw.trans (Nat.mul_le_mul_right _ cert.length_le)
    have sizeA : Fintype.card (W ⊕ A.Wire) ≤
        Fintype.card W + (6 * k + 2) * (C * (Fintype.card W + 4) ^ E) := by
      rw [Fintype.card_sum]
      exact Nat.add_le_add_left w _
    exact q₀w.trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right sizeA 4) _)).trans
        (cap (Fintype.card W)))
  · exact (project_retained_50 q q_ok _ qa ψ).trans (cert.block ψ)

end Magic50Collapse

/-! ## Section 5: Pure native `{H, S, T, CNOT, FO}` magic hierarchy collapse (`depth ≤ 99`, `MagicLevel 22`) -/

section NativeMagic22

private theorem present_native_22 {W : Type} [DecidableEq W]
    (q : Program W) (hd : depth q ≤ 99) (ht : FactoryTSlots23.tClocks q ≤ 22) :
    ∃ r : CProgram W, NativePhase r ∧ MagicLevel r 22 ∧ cdepth r ≤ 121 ∧
      MagicNormalization.nativeTDepth r ≤ 22 ∧ crun r = crun (ofNative q) := by
  have hnc : TightMagic.nonCliffordClocks (ofNative q) ≤ 22 := by
    rw [nonCliffordClocks_ofNative_eq_tClocks]
    exact ht
  have hmix : TightMagic.mixedClocks (ofNative q) ≤ 22 :=
    (mixedClocks_ofNative_le_tClocks q).trans ht
  have hcd : cdepth (ofNative q) ≤ 99 := (cdepth_ofNative q).le.trans hd
  have hnt : MagicNormalization.nativeTDepth (ofNative q) ≤ 22 := by
    rw [nativeTDepth_ofNative_eq_tClocks]
    exact ht
  obtain ⟨r, ro, rm, rd, rt, req⟩ :=
    TightMagic.magic_of_nativePhase_tight_le (ofNative q) (nativePhase_ofNative q) hnc
      (by omega : cdepth (ofNative q) + TightMagic.mixedClocks (ofNative q) ≤ 121)
  exact ⟨r, ro, rm, rd, rt.le.trans hnt, funext req⟩

private theorem clean_compose_assoc {W A B : Type} [Fintype A] [Fintype B]
    [DecidableEq W] [DecidableEq A] [DecidableEq B]
    (q₁ : Program (W ⊕ A)) (q₂ : Program ((W ⊕ A) ⊕ B)) (f : Ket W → Ket W)
    (h₁ : Clean q₁ f) (h₂ : Clean q₂ (run q₁)) :
    Clean (q₂.map (Layer.rename (Equiv.sumAssoc W A B).toEmbedding)) f := by
  obtain ⟨z₁, hz₁, a₁⟩ := h₁
  obtain ⟨z₂, hz₂, a₂⟩ := h₂
  refine ⟨z₂ * z₁, by rw [norm_mul, hz₂, hz₁, mul_one], fun ψ => ?_⟩
  rw [← nested_input (A := A) (B := B) ψ, rename_run, a₂, a₁, Manuscript.cleanInput_smul,
    smul_smul]
  change (z₂ * z₁) • relabel (Equiv.sumAssoc W A B) (cleanInput (cleanInput (f ψ))) = _
  rw [nested_input]

private theorem cleanApprox_compose_clean {W A B : Type} [Fintype W] [Fintype A] [Fintype B]
    [DecidableEq W] [DecidableEq A] [DecidableEq B]
    (q₁ : Program (W ⊕ A)) (q₂ : Program ((W ⊕ A) ⊕ B))
    (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W) {η : ℝ} (hη : 0 ≤ η)
    (happrox : CleanApprox q₁ U.toContinuousLinearMap η)
    (hclean : Clean q₂ (run q₁)) :
    CleanApprox (q₂.map (Layer.rename (Equiv.sumAssoc W A B).toEmbedding))
      U.toContinuousLinearMap η := by
  obtain ⟨φ₁, hφ₁, herr⟩ := happrox.pointwise
  obtain ⟨φ₂, hφ₂, hact₂⟩ := hclean
  let e := Equiv.sumAssoc W A B
  let q := q₂.map (Layer.rename e.toEmbedding)
  let J_A := cleanEmbedding W A
  let J_B := cleanEmbedding (W ⊕ A) B
  let J_AB := cleanEmbedding W (A ⊕ B)
  let I : RegisterKet (W ⊕ A) →ₗᵢ[ℂ] RegisterKet (W ⊕ (A ⊕ B)) :=
    (wireIsometry e).comp J_B
  have hI_clean (x : RegisterKet W) : I (J_A x) = J_AB x := by
    apply WithLp.ofLp_injective
    funext v
    have h1 : (J_A x).ofLp = cleanInput (A := A) x.ofLp := funext (cleanEmbedding_apply x)
    have h2 : (J_B (J_A x)).ofLp = cleanInput (A := B) (J_A x).ofLp :=
      funext (cleanEmbedding_apply (J_A x))
    have h3 : (J_AB x).ofLp = cleanInput (A := A ⊕ B) x.ofLp := funext (cleanEmbedding_apply x)
    change relabel e (J_B (J_A x)).ofLp v = (J_AB x).ofLp v
    rw [h2, h1, h3, nested_input]
  have hq_act (x : RegisterKet W) :
      nativeIsometry q (J_AB x) = φ₂ • I (nativeIsometry q₁ (J_A x)) := by
    apply WithLp.ofLp_injective
    have h1 : (J_A x).ofLp = cleanInput (A := A) x.ofLp := funext (cleanEmbedding_apply x)
    have h3 : (J_AB x).ofLp = cleanInput (A := A ⊕ B) x.ofLp := funext (cleanEmbedding_apply x)
    have h4 : (nativeIsometry q₁ (J_A x)).ofLp = run q₁ (J_A x).ofLp := linearRun_apply q₁ _
    have h5 : (nativeIsometry q (J_AB x)).ofLp = run q (J_AB x).ofLp := linearRun_apply q _
    have h6 : (I (nativeIsometry q₁ (J_A x))).ofLp =
        relabel e (cleanInput (A := B) (nativeIsometry q₁ (J_A x)).ofLp) := by
      funext v
      change relabel e (J_B (nativeIsometry q₁ (J_A x))).ofLp v = _
      rw [funext (cleanEmbedding_apply _)]
    change (nativeIsometry q (J_AB x)).ofLp = φ₂ • (I (nativeIsometry q₁ (J_A x))).ofLp
    rw [h5, h3, h6, h4, h1, ← nested_input (A := A) (B := B) x.ofLp]
    dsimp only [q]
    rw [rename_run, hact₂]
    rfl
  refine ⟨φ₂ * φ₁, by rw [norm_mul, hφ₂, hφ₁, mul_one], ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hη
  intro x
  change ‖nativeIsometry q (J_AB x) - (φ₂ * φ₁) • J_AB (U x)‖ ≤ η * ‖x‖
  rw [hq_act x, ← hI_clean (U x), mul_smul, ← map_smul I φ₁, ← smul_sub, ← map_sub I,
    norm_smul, hφ₂, one_mul, I.norm_map]
  exact herr x

/-- Pure native exact magic-hierarchy collapse: depth `≤ 99`, native `T`-depth `≤ 22`,
and separated `MagicLevel 22` presentation of depth `≤ 121` with polynomial width. -/
theorem exact_native_magic_family_22 (k d : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ (bs : List (Source.MagicBlock n)) (last : Program (Fin n)),
      GeneralClifford.IsClifford last → bs.length ≤ k →
      (∀ b ∈ bs, depth b.localProgram ≤ d) →
      ∃ (R : Register) (q : Program (Fin n ⊕ R.Wire)) (r : CProgram (Fin n ⊕ R.Wire)),
        Clean q (run (Source.MagicBlock.join bs last)) ∧
        depth q ≤ 99 ∧
        MagicNormalization.nativeTDepth (ofNative q) ≤ 22 ∧
        NativePhase r ∧ MagicLevel r 22 ∧ cdepth r ≤ 121 ∧
        MagicNormalization.nativeTDepth r ≤ 22 ∧
        crun r = crun (ofNative q) ∧
        Fintype.card (Fin n ⊕ R.Wire) ≤ C * (n + 4) ^ E := by
  obtain ⟨C₁, E₁, h1⟩ := ApproxGeneralized.exact_native_magic_family k d
  obtain ⟨B₂, E₂, comp⟩ := compile_native_99_22 Assembly.depthBound
  let totalW (n : ℕ) := B₂ * (C₁ * (n + 4) ^ E₁ + 4) ^ E₂
  have poly : PolynomialWidth totalW := by unfold totalW; crt_poly
  obtain ⟨C, E, cap⟩ := poly
  refine ⟨C, E, fun n bs last ok len localDepth => ?_⟩
  obtain ⟨R₁, q₁, hq₁, dq₁, _, wq₁⟩ := h1 n bs last ok len localDepth
  obtain ⟨R₂, q₂, hq₂, dq₂, tq₂, wq₂⟩ := comp q₁ dq₁
  let e := Equiv.sumAssoc (Fin n) R₁.Wire R₂.Wire
  let q : Program (Fin n ⊕ (R₁.Wire ⊕ R₂.Wire)) := q₂.map (Layer.rename e.toEmbedding)
  have hqd : depth q ≤ 99 := by simpa only [q, depth, List.length_map] using dq₂
  have hqt : FactoryTSlots23.tClocks q ≤ 22 := by
    simpa only [q, FactoryTSlots23.tClocks_rename] using tq₂
  obtain ⟨r, ro, rm, rd, rt, req⟩ := present_native_22 q hqd hqt
  refine ⟨R₁.sum R₂, q, r, clean_compose_assoc q₁ q₂ _ hq₁ hq₂, hqd,
    by rw [nativeTDepth_ofNative_eq_tClocks]; exact hqt, ro, rm, rd, rt, req, ?_⟩
  change Fintype.card (Fin n ⊕ (R₁.Wire ⊕ R₂.Wire)) ≤ _
  rw [← Fintype.card_congr e]
  exact wq₂.trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right wq₁ 4) _)).trans (cap n))

/-- Pure native approximate magic-hierarchy collapse: depth `≤ 99`, native `T`-depth `≤ 22`,
and separated `MagicLevel 22` presentation of depth `≤ 121` with polynomial width. -/
theorem approximate_magic_family_22 (vas : VasconcelosBounded) (a w k : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), MagicLevel p k →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ) + 2) ^ a → Fintype.card W ≤ (n + 2) ^ w →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)) (r : CProgram (W ⊕ R.Wire))
        (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
        (∀ x, (U x).ofLp = crun p x.ofLp) ∧
        CleanApprox q U.toContinuousLinearMap (ε / 2) ∧
        ApproxFamilies.CleanChannelApprox q U ε ∧
        depth q ≤ 99 ∧
        MagicNormalization.nativeTDepth (ofNative q) ≤ 22 ∧
        NativePhase r ∧ MagicLevel r 22 ∧ cdepth r ≤ 121 ∧
        MagicNormalization.nativeTDepth r ≤ 22 ∧
        crun r = crun (ofNative q) ∧
        Fintype.card (W ⊕ R.Wire) ≤ C * (n + 4) ^ E := by
  obtain ⟨C₁, E₁, h1⟩ := ApproxGeneralized.approximate_magic_family vas a w k
  obtain ⟨B₂, E₂, comp⟩ := compile_native_99_22 Assembly.depthBound
  let totalW (n : ℕ) := B₂ * (C₁ * (n + 4) ^ E₁ + 4) ^ E₂
  have poly : PolynomialWidth totalW := by unfold totalW; crt_poly
  obtain ⟨C, E, cap⟩ := poly
  refine ⟨C, E, fun n {W} _ _ p ε hp ep es inv hw => ?_⟩
  obtain ⟨R₁, q₁, U, hU, happrox₁, _, dq₁, _, wq₁⟩ := h1 n p ε hp ep es inv hw
  obtain ⟨R₂, q₂, hq₂, dq₂, tq₂, wq₂⟩ := comp q₁ dq₁
  let e := Equiv.sumAssoc W R₁.Wire R₂.Wire
  let q : Program (W ⊕ (R₁.Wire ⊕ R₂.Wire)) := q₂.map (Layer.rename e.toEmbedding)
  have hqd : depth q ≤ 99 := by simpa only [q, depth, List.length_map] using dq₂
  have hqt : FactoryTSlots23.tClocks q ≤ 22 := by
    simpa only [q, FactoryTSlots23.tClocks_rename] using tq₂
  have happrox : CleanApprox q U.toContinuousLinearMap (ε / 2) :=
    cleanApprox_compose_clean q₁ q₂ U (by linarith) happrox₁ hq₂
  have hchan : ApproxFamilies.CleanChannelApprox q U ε :=
    ApproxFamilies.cleanApprox_channels q U (ε / 2) ε happrox (by linarith)
  obtain ⟨r, ro, rm, rd, rt, req⟩ := present_native_22 q hqd hqt
  refine ⟨R₁.sum R₂, q, r, U, hU, happrox, hchan, hqd,
    by rw [nativeTDepth_ofNative_eq_tClocks]; exact hqt, ro, rm, rd, rt, req, ?_⟩
  change Fintype.card (W ⊕ (R₁.Wire ⊕ R₂.Wire)) ≤ _
  rw [← Fintype.card_congr e]
  exact wq₂.trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right wq₁ 4) _)).trans (cap n))

/-- Pure native approximate constant-depth generalized-gate (QAC) collapse:
depth `≤ 99`, native `T`-depth `≤ 22`, and separated `MagicLevel 22` presentation
of depth `≤ 121` with polynomial width. -/
theorem approximate_qac_family_22 (vas : VasconcelosBounded) (a w c : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), Generalized p → cdepth p ≤ c →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ) + 2) ^ a → Fintype.card W ≤ (n + 2) ^ w →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)) (r : CProgram (W ⊕ R.Wire))
        (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
        (∀ x, (U x).ofLp = crun p x.ofLp) ∧
        CleanApprox q U.toContinuousLinearMap (ε / 2) ∧
        ApproxFamilies.CleanChannelApprox q U ε ∧
        depth q ≤ 99 ∧
        MagicNormalization.nativeTDepth (ofNative q) ≤ 22 ∧
        NativePhase r ∧ MagicLevel r 22 ∧ cdepth r ≤ 121 ∧
        MagicNormalization.nativeTDepth r ≤ 22 ∧
        crun r = crun (ofNative q) ∧
        Fintype.card (W ⊕ R.Wire) ≤ C * (n + 4) ^ E := by
  obtain ⟨C₁, E₁, h1⟩ := ApproxGeneralized.approximate_qac_family vas a w c
  obtain ⟨B₂, E₂, comp⟩ := compile_native_99_22 Assembly.depthBound
  let totalW (n : ℕ) := B₂ * (C₁ * (n + 4) ^ E₁ + 4) ^ E₂
  have poly : PolynomialWidth totalW := by unfold totalW; crt_poly
  obtain ⟨C, E, cap⟩ := poly
  refine ⟨C, E, fun n {W} _ _ p ε hp hd ep es inv hw => ?_⟩
  obtain ⟨R₁, q₁, U, hU, happrox₁, _, dq₁, wq₁⟩ := h1 n p ε hp hd ep es inv hw
  obtain ⟨R₂, q₂, hq₂, dq₂, tq₂, wq₂⟩ := comp q₁ dq₁
  let e := Equiv.sumAssoc W R₁.Wire R₂.Wire
  let q : Program (W ⊕ (R₁.Wire ⊕ R₂.Wire)) := q₂.map (Layer.rename e.toEmbedding)
  have hqd : depth q ≤ 99 := by simpa only [q, depth, List.length_map] using dq₂
  have hqt : FactoryTSlots23.tClocks q ≤ 22 := by
    simpa only [q, FactoryTSlots23.tClocks_rename] using tq₂
  have happrox : CleanApprox q U.toContinuousLinearMap (ε / 2) :=
    cleanApprox_compose_clean q₁ q₂ U (by linarith) happrox₁ hq₂
  have hchan : ApproxFamilies.CleanChannelApprox q U ε :=
    ApproxFamilies.cleanApprox_channels q U (ε / 2) ε happrox (by linarith)
  obtain ⟨r, ro, rm, rd, rt, req⟩ := present_native_22 q hqd hqt
  refine ⟨R₁.sum R₂, q, r, U, hU, happrox, hchan, hqd,
    by rw [nativeTDepth_ofNative_eq_tClocks]; exact hqt, ro, rm, rd, rt, req, ?_⟩
  change Fintype.card (W ⊕ (R₁.Wire ⊕ R₂.Wire)) ≤ _
  rw [← Fintype.card_congr e]
  exact wq₂.trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right wq₁ 4) _)).trans (cap n))

end NativeMagic22

end
end DepthReduction.Exact.MagicCollapse50
