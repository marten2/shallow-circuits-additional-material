module

public import DepthReduction.Efficient.FactorySharedTail23
public import DepthReduction.Efficient.TerminalFactoryClocks
public import DepthReduction.Efficient.TerminalFactoryWidth
public import DepthReduction.Efficient.FoldedCliffordTurn
public import DepthReduction.Efficient.RelayEntrancePrefill

/-! # 23-layer terminal bank factories and 6-clock folded Clifford turn (`degreeLE p 8`)

Wraps the 23-layer arity-8 terminal hot factories (`SharedTail23.{hotPrefix23, hotTail23,
reverseHotExterior23, reverseHotSuffix23}`) into:
1. Per-monomial and polynomial-level 23-layer terminal catalyst preparation and cleanup
   (`stagePrefix23`, `stageTail23`, `stageInverseExterior23`, `stageInverseSuffix23`)
   on `StageWork23 p`, sharing the same `HotScratch23` across prep and cleanup, with
   `depth ≤ 23`, `ExitClocks`, `EntranceClocks 23`, and linear width
   `Fintype.card (StageWork23 p) ≤ terminal23WidthFactor * p.length`.
2. `Pivots.terminalBankStage23` and `Pivots.terminal_bank_stage_23`: a `FactoryStage A 2`
   realization of `NativeBank.action p` for any `Bank.degreeLE p 8` with
   `s.Within 23 ∧ ExitClocks s.suffix ∧ EntranceClocks 23 s.prep` and explicit linear width.
3. `CliffordTurn.folded_clifford_stage_six_23` and `CliffordTurn.folded_clifford_pair_stage_six_23`:
   direct 6-clock `FactoryStage A 6 U` realization of any `CliffordStep` chain of length `≤ 2`
   (e.g. `[B'_0 (deg ≤ 5), B'_1 (deg ≤ 9)]`) at `budget = 23` with BOTH `ExitClocks s.suffix`
   and `EntranceClocks 23 s.prep` plus linear-in-monomials work width.
-/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit NativeBank FamilyPreparation GeneralClifford Pivots SiteCompiler
open Catalyst.SignResource (Rows)
open Factory.Schedule.Rows.CodedPlacement.WithPhases.SharedTail23
  (HotScratch23 hotPrefix23 hotTail23 reverseHotExterior23 reverseHotSuffix23
   hot_prefix23_depth reverse_hot_suffix23_depth hot_tail23_depth reverse_hot_exterior23_depth
   hot_tail23_clifford reverse_hot_exterior23_clifford
   exit_clocks_reverseHotSuffix23 entrance_clocks_hotPrefix23
   hot23_exact clear_hot23_exact)
open Factory.Schedule.TreeClock (ExitClocks)
open Relay.EntrancePrefill (EntranceClocks)

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-! ## 1. Per-monomial 23-layer terminal hot factory on `MonomialWire t ⊕ CatalystExtra23` -/

abbrev CatalystExtra23 (k : ℕ) := HotScratch23 k

def localFactoryLayout23 (k : ℕ) :
    (HotWires k ⊕ CatalystExtra23 k) ⊕ (Rows k ⊕ Scratch k) ≃ Physical k ⊕ CatalystExtra23 k where
  toFun
    | .inl (.inl h) => .inl (.inl (.inr h))
    | .inl (.inr e) => .inr e
    | .inr (.inl m) => .inl (.inl (.inl m))
    | .inr (.inr s) => .inl (.inr s)
  invFun
    | .inl (.inl (.inr h)) => .inl (.inl h)
    | .inl (.inl (.inl m)) => .inr (.inl m)
    | .inl (.inr s) => .inr (.inr s)
    | .inr e => .inl (.inr e)
  left_inv := by rintro ((h | e) | (m | s)) <;> rfl
  right_inv := by rintro (((m | h) | s) | e) <;> rfl

def localFactoryPlace23 (k : ℕ) (p : Program (HotWires k ⊕ CatalystExtra23 k)) :
    Program (Physical k ⊕ CatalystExtra23 k) :=
  (parallel p ([] : Program (Rows k ⊕ Scratch k))).map
    (Layer.rename (localFactoryLayout23 k).toEmbedding)

private theorem local_factory23_depth (k : ℕ) (p : Program (HotWires k ⊕ CatalystExtra23 k)) :
    depth (localFactoryPlace23 k p) = depth p := by
  simp only [localFactoryPlace23, depth, List.length_map]
  change depth (parallel p ([] : Program (Rows k ⊕ Scratch k))) = depth p
  rw [parallel_depth, show depth ([] : Program (Rows k ⊕ Scratch k)) = 0 from rfl, Nat.max_zero]

private theorem local_factory23_append (k : ℕ)
    (p q : Program (HotWires k ⊕ CatalystExtra23 k)) :
    localFactoryPlace23 k (p ++ q) = localFactoryPlace23 k p ++ localFactoryPlace23 k q := by
  have pad (r : Program (HotWires k ⊕ CatalystExtra23 k)) :
      parallel r ([] : Program (Rows k ⊕ Scratch k)) = r.map (parallelLayer · idle) := by
    cases r <;> rfl
  simp only [localFactoryPlace23, pad, List.map_append]

private theorem local_factory23_clifford (k : ℕ)
    (p : Program (HotWires k ⊕ CatalystExtra23 k)) (h : IsClifford p) :
    IsClifford (localFactoryPlace23 k p) :=
  CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ h (by simp [IsClifford]))

private theorem local_factory23_exit (k : ℕ)
    (p : Program (HotWires k ⊕ CatalystExtra23 k)) (h : ExitClocks p) :
    ExitClocks (localFactoryPlace23 k p) :=
  (h.parallel ExitClocks.nil).rename _

private theorem local_factory23_entrance (k : ℕ)
    (p : Program (HotWires k ⊕ CatalystExtra23 k)) {b : ℕ} (hb : 1 ≤ b) (h : EntranceClocks b p) :
    EntranceClocks b (localFactoryPlace23 k p) :=
  (h.parallel (EntranceClocks.nil hb)).rename _

private theorem local_factory23_state (k : ℕ) (state : Ket (HotWires k)) :
    relabel (localFactoryLayout23 k)
      (tensor (cleanInput (A := CatalystExtra23 k) state) (basis (fun _ : Rows k ⊕ Scratch k => false))) =
    tensor (cleanInput (A := Scratch k) (tensor (basis (fun _ : Rows k => false)) state))
      (basis (fun _ : CatalystExtra23 k => false)) := by
  classical
  rw [clean_tensor, clean_tensor]
  funext x
  have zeros : (fun w : Rows k ⊕ Scratch k => x ((localFactoryLayout23 k) (.inr w))) = (fun _ => false) ↔
      (fun w : Rows k => x (.inl (.inl (.inl w)))) = (fun _ => false) ∧
      (fun w : Scratch k => x (.inl (.inr w))) = (fun _ => false) := by
    constructor
    · intro h
      exact ⟨funext fun w => congrFun h (.inl w), funext fun w => congrFun h (.inr w)⟩
    · rintro ⟨hm, hs⟩
      funext w
      cases w with
      | inl m => exact congrFun hm m
      | inr s => exact congrFun hs s
  change state (fun w => x (.inl (.inl (.inr w)))) *
      basis (fun _ => false) (fun w : CatalystExtra23 k => x (.inr w)) *
      basis (fun _ => false) (fun w : Rows k ⊕ Scratch k => x (localFactoryLayout23 k (.inr w))) =
    basis (fun _ => false) (fun w : Rows k => x (.inl (.inl (.inl w)))) *
      state (fun w => x (.inl (.inl (.inr w)))) *
      basis (fun _ => false) (fun w : Scratch k => x (.inl (.inr w))) *
      basis (fun _ => false) (fun w : CatalystExtra23 k => x (.inr w))
  by_cases hm : (fun w : Rows k => x (.inl (.inl (.inl w)))) = fun _ => false <;>
    by_cases hs : (fun w : Scratch k => x (.inl (.inr w))) = fun _ => false <;>
    simp [basis, zeros, hm, hs]

private theorem local_factory23_run (k : ℕ) (p : Program (HotWires k ⊕ CatalystExtra23 k))
    (ψ : Ket (HotWires k ⊕ CatalystExtra23 k)) :
    run (localFactoryPlace23 k p) (relabel (localFactoryLayout23 k)
      (tensor ψ (basis fun _ : Rows k ⊕ Scratch k => false))) =
    relabel (localFactoryLayout23 k)
      (tensor (run p ψ) (basis fun _ : Rows k ⊕ Scratch k => false)) := by
  rw [localFactoryPlace23, rename_run, parallel_run, run_nil]

private theorem tensor_zero_23 {U V : Type} :
    tensor (basis (fun _ : U => false)) (basis (fun _ : V => false)) = basis (fun _ => false) := by
  rw [← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem relabel_zero_23 {U V : Type} (e : U ≃ V) :
    relabel e (basis (fun _ => false)) = basis (fun _ => false) := by
  classical
  funext x
  have h : x ∘ e = (fun _ => false) ↔ x = fun _ => false :=
    ⟨fun eq => funext fun w => by simpa using congrFun eq (e.symm w), fun eq => by subst x; rfl⟩
  simp only [relabel, basis, h]

section Monomial23

variable {A : Type}

abbrev LocalFactoryWire23 (t : Monomial A) := MonomialWire t ⊕ CatalystExtra23 t.2.length

def localPrefix23 (t : Monomial A) : Program (LocalFactoryWire23 t) :=
  localFactoryPlace23 t.2.length (hotPrefix23 t.2.length)

def localTail23 (t : Monomial A) : Program (LocalFactoryWire23 t) :=
  localFactoryPlace23 t.2.length (hotTail23 t.2.length)

def localInverseExterior23 (t : Monomial A) : Program (LocalFactoryWire23 t) :=
  localFactoryPlace23 t.2.length (reverseHotExterior23 t.2.length)

def localInverseSuffix23 (t : Monomial A) : Program (LocalFactoryWire23 t) :=
  localFactoryPlace23 t.2.length (reverseHotSuffix23 t.2.length)

def localReady23 (t : Monomial A) : Ket (LocalFactoryWire23 t) :=
  tensor (monomialCatalyst t) (basis fun _ => false)

theorem local_prepare23_exact (t : Monomial A) (lo : 3 ≤ t.2.length + 1) :
    run (localPrefix23 t ++ localTail23 t) (basis fun _ => false) = localReady23 t := by
  rw [localPrefix23, localTail23, ← local_factory23_append,
    ← relabel_zero_23 (localFactoryLayout23 t.2.length), ← tensor_zero_23,
    local_factory23_run, hot23_exact t.2.length lo, local_factory23_state]
  rfl

theorem local_clear23_exact (t : Monomial A) (lo : 3 ≤ t.2.length + 1) :
    run (localInverseExterior23 t ++ localInverseSuffix23 t) (localReady23 t) =
      basis (fun _ => false) := by
  rw [localInverseExterior23, localInverseSuffix23, ← local_factory23_append]
  conv_lhs => arg 2; rw [show localReady23 t = _ from (local_factory23_state t.2.length _).symm]
  rw [local_factory23_run, clear_hot23_exact t.2.length lo, tensor_zero_23, relabel_zero_23]

theorem local_prefix23_depth (t : Monomial A) (lo : 3 ≤ t.2.length + 1) (hi : t.2.length + 1 ≤ 8) :
    depth (localPrefix23 t) ≤ 23 := by
  rw [localPrefix23, local_factory23_depth]
  exact hot_prefix23_depth _ lo hi

theorem local_inverse_suffix23_depth (t : Monomial A) (lo : 3 ≤ t.2.length + 1)
    (hi : t.2.length + 1 ≤ 8) : depth (localInverseSuffix23 t) ≤ 23 := by
  rw [localInverseSuffix23, local_factory23_depth]
  exact reverse_hot_suffix23_depth _ lo hi

theorem local_tail23_clifford (t : Monomial A) (lo : 3 ≤ t.2.length + 1)
    (hi : t.2.length + 1 ≤ 8) : IsClifford (localTail23 t) :=
  local_factory23_clifford _ _ (hot_tail23_clifford _ lo hi)

theorem local_inverse_exterior23_clifford (t : Monomial A) (lo : 3 ≤ t.2.length + 1)
    (hi : t.2.length + 1 ≤ 8) : IsClifford (localInverseExterior23 t) :=
  local_factory23_clifford _ _ (reverse_hot_exterior23_clifford _ lo hi)

theorem local_prefix23_entrance (t : Monomial A) (lo : 3 ≤ t.2.length + 1)
    (hi : t.2.length + 1 ≤ 8) : EntranceClocks 23 (localPrefix23 t) :=
  local_factory23_entrance _ _ (by decide) (entrance_clocks_hotPrefix23 _ lo hi)

theorem local_inverse_suffix23_exit (t : Monomial A) :
    ExitClocks (localInverseSuffix23 t) :=
  local_factory23_exit _ _ (exit_clocks_reverseHotSuffix23 _)

end Monomial23

/-! ## 2. Polynomial-level batching and `StageWork23` -/

private theorem split_bundle_tensor_23 {I : Type} (U V : I → Type)
    (ψ : (t : I) → Ket (U t)) (φ : (t : I) → Ket (V t)) (ts : List I) :
    relabel (splitBundle U V ts) (product (fun t => U t ⊕ V t) (fun t => tensor (ψ t) (φ t)) ts) =
      tensor (product U ψ ts) (product V φ ts) := by
  induction ts with
  | nil => funext x; simp [product, tensor, relabel]
  | cons t ts ih =>
    have step : relabel (Equiv.sumCongr (Equiv.refl (U t ⊕ V t)) (splitBundle U V ts))
        (tensor (tensor (ψ t) (φ t)) (product (fun i => U i ⊕ V i) (fun i => tensor (ψ i) (φ i)) ts)) =
        tensor (tensor (ψ t) (φ t)) (tensor (product U ψ ts) (product V φ ts)) := by
      rw [← ih]; rfl
    change relabel (exchangeMiddle _ _ _ _)
      (relabel (Equiv.sumCongr (Equiv.refl _) (splitBundle U V ts)) _) = _
    rw [step]
    funext x
    simp only [relabel, tensor, product, exchangeMiddle, Equiv.coe_fn_mk]
    change ψ t (fun j => x (.inl (.inl j))) * φ t (fun j => x (.inr (.inl j))) *
        (product U ψ ts (fun j => x (.inl (.inr j))) * product V φ ts (fun j => x (.inr (.inr j)))) =
      ψ t (fun j => x (.inl (.inl j))) * product U ψ ts (fun j => x (.inl (.inr j))) *
        (φ t (fun j => x (.inr (.inl j))) * product V φ ts (fun j => x (.inr (.inr j))))
    ring

private theorem product_congr_23 {I : Type} (U : I → Type)
    (ψ φ : (t : I) → Ket (U t)) (ts : List I) (h : ∀ t ∈ ts, ψ t = φ t) :
    product U ψ ts = product U φ ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change tensor (ψ t) (product U ψ ts) = tensor (φ t) (product U φ ts)
    rw [h t (by simp), ih fun s hs => h s (by simp [hs])]

section Polynomial23

variable {A : Type}

abbrev HighExtra23 (t : Monomial A) := CatalystExtra23 t.2.length
abbrev FactoryExtra23 (p : Bank.Poly A) := Bundle HighExtra23 (splitTerms p).2
abbrev FactoryWire23 (p : Bank.Poly A) := PolynomialWire p ⊕ FactoryExtra23 p
abbrev StageWork23 (p : Bank.Poly A) := FactoryWire23 p ⊕ LinearWriteFast.Ports (inputRows p)

instance factoryExtra23Finite : (ts : List (Monomial A)) → Fintype (Bundle HighExtra23 ts)
  | [] => inferInstanceAs (Fintype Empty)
  | t :: ts =>
    letI := factoryExtra23Finite ts
    inferInstanceAs (Fintype (HighExtra23 t ⊕ Bundle HighExtra23 ts))

def factoryLayout23 (p : Bank.Poly A) :
    LowWire (splitTerms p).1 ⊕ Bundle LocalFactoryWire23 (splitTerms p).2 ≃ FactoryWire23 p :=
  (Equiv.sumCongr (Equiv.refl _) (splitBundle MonomialWire HighExtra23 (splitTerms p).2)).trans
    (Equiv.sumAssoc _ _ _).symm

def batchFactory23 (p : Bank.Poly A) (f : (t : Monomial A) → Program (LocalFactoryWire23 t)) :
    Program (FactoryWire23 p) :=
  (parallel [] (runTogether LocalFactoryWire23 f (splitTerms p).2)).map
    (Layer.rename (factoryLayout23 p).toEmbedding)

def factoryPrefix23 (p : Bank.Poly A) := batchFactory23 p localPrefix23
def factoryTail23 (p : Bank.Poly A) := batchFactory23 p localTail23
def factoryInverseExterior23 (p : Bank.Poly A) := batchFactory23 p localInverseExterior23
def factoryInverseSuffix23 (p : Bank.Poly A) := batchFactory23 p localInverseSuffix23

def factoryReady23 (p : Bank.Poly A) : Ket (FactoryWire23 p) :=
  tensor (suppliedCatalysts p) (basis (fun _ => false))

private theorem product_zero_23 {I : Type} (U : I → Type) (ts : List I) :
    product U (fun _ => basis (fun _ => false)) ts = basis (fun _ => false) :=
  product_basis U (fun _ => false) ts

private theorem factory23_ready (p : Bank.Poly A) :
    relabel (factoryLayout23 p)
      (tensor (basis fun _ => false) (product LocalFactoryWire23 localReady23 (splitTerms p).2)) =
      factoryReady23 p := by
  have split := split_bundle_tensor_23 MonomialWire HighExtra23 monomialCatalyst
    (fun t => basis (fun _ : HighExtra23 t => false)) (splitTerms p).2
  change relabel (Equiv.sumAssoc _ _ _).symm
      (tensor (basis fun _ => false) (relabel (splitBundle MonomialWire HighExtra23 (splitTerms p).2)
        (product LocalFactoryWire23 localReady23 (splitTerms p).2))) = _
  change relabel (splitBundle MonomialWire HighExtra23 (splitTerms p).2)
    (product LocalFactoryWire23 localReady23 (splitTerms p).2) = _ at split
  rw [split, product_zero_23]
  funext x
  exact (mul_assoc ..).symm

private theorem factory23_run (p : Bank.Poly A)
    (f : (t : Monomial A) → Program (LocalFactoryWire23 t))
    (ψ : (t : Monomial A) → Ket (LocalFactoryWire23 t)) :
    run (batchFactory23 p f) (relabel (factoryLayout23 p)
      (tensor (basis fun _ => false) (product LocalFactoryWire23 ψ (splitTerms p).2))) =
    relabel (factoryLayout23 p) (tensor (basis fun _ => false)
      (product LocalFactoryWire23 (fun t => run (f t) (ψ t)) (splitTerms p).2)) := by
  rw [batchFactory23, rename_run, parallel_run, runTogether_exact, run_nil]

private theorem factory23_zero (p : Bank.Poly A) :
    relabel (factoryLayout23 p) (tensor (basis fun _ => false)
      (product LocalFactoryWire23 (fun _ => basis fun _ => false) (splitTerms p).2)) =
      basis (fun _ => false) := by
  rw [product_zero_23, tensor_zero_23, relabel_zero_23]

theorem factory_prepare23_exact (p : Bank.Poly A) :
    run (factoryPrefix23 p ++ factoryTail23 p) (basis fun _ => false) = factoryReady23 p := by
  rw [factoryPrefix23, factoryTail23, ← factory23_zero p, run_append, factory23_run, factory23_run,
    ← factory23_ready p]
  apply congrArg (fun σ => relabel (factoryLayout23 p) (tensor (basis fun _ => false) σ))
  apply product_congr_23
  intro t ht
  exact (run_append (localPrefix23 t) (localTail23 t) _).symm.trans
    (local_prepare23_exact t (split_high_arity p t ht))

theorem factory_clear23_exact (p : Bank.Poly A) :
    run (factoryInverseExterior23 p ++ factoryInverseSuffix23 p) (factoryReady23 p) =
      basis (fun _ => false) := by
  rw [factoryInverseExterior23, factoryInverseSuffix23, ← factory23_ready p, run_append,
    factory23_run, factory23_run, ← factory23_zero p]
  apply congrArg (fun σ => relabel (factoryLayout23 p) (tensor (basis fun _ => false) σ))
  apply product_congr_23
  intro t ht
  exact (run_append (localInverseExterior23 t) (localInverseSuffix23 t) _).symm.trans
    (local_clear23_exact t (split_high_arity p t ht))

private theorem batch_factory23_depth (p : Bank.Poly A)
    (f : (t : Monomial A) → Program (LocalFactoryWire23 t)) (d : ℕ)
    (h : ∀ t ∈ (splitTerms p).2, depth (f t) ≤ d) : depth (batchFactory23 p f) ≤ d := by
  simp only [batchFactory23, depth, List.length_map]
  change depth (parallel ([] : Program (LowWire (splitTerms p).1))
    (runTogether LocalFactoryWire23 f (splitTerms p).2)) ≤ d
  rw [parallel_depth, show depth ([] : Program (LowWire (splitTerms p).1)) = 0 from rfl,
    Nat.zero_max]
  exact runTogether_depth _ _ _ _ h

private theorem together_clifford_23 (ts : List (Monomial A))
    (f : (t : Monomial A) → Program (LocalFactoryWire23 t)) (h : ∀ t ∈ ts, IsClifford (f t)) :
    IsClifford (runTogether LocalFactoryWire23 f ts) := by
  induction ts with
  | nil => simp [IsClifford, runTogether]
  | cons t ts ih =>
    exact CubicStage.clifford_parallel _ _ (h t (by simp)) (ih fun u hu => h u (by simp [hu]))

theorem factory_prefix23_depth (p : Bank.Poly A) (h : Bank.degreeLE p 8) :
    depth (factoryPrefix23 p) ≤ 23 :=
  batch_factory23_depth p localPrefix23 23 fun t ht =>
    local_prefix23_depth t (split_high_arity p t ht) (split_high_degree p h t ht)

theorem factory_inverse_suffix23_depth (p : Bank.Poly A) (h : Bank.degreeLE p 8) :
    depth (factoryInverseSuffix23 p) ≤ 23 :=
  batch_factory23_depth p localInverseSuffix23 23 fun t ht =>
    local_inverse_suffix23_depth t (split_high_arity p t ht) (split_high_degree p h t ht)

theorem factory_tail23_clifford (p : Bank.Poly A) (h : Bank.degreeLE p 8) :
    IsClifford (factoryTail23 p) :=
  CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ (by simp [IsClifford])
    (together_clifford_23 _ _ fun t ht =>
      local_tail23_clifford t (split_high_arity p t ht) (split_high_degree p h t ht)))

theorem factory_inverse_exterior23_clifford (p : Bank.Poly A) (h : Bank.degreeLE p 8) :
    IsClifford (factoryInverseExterior23 p) :=
  CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ (by simp [IsClifford])
    (together_clifford_23 _ _ fun t ht =>
      local_inverse_exterior23_clifford t (split_high_arity p t ht) (split_high_degree p h t ht)))

theorem factory_prefix23_entrance (p : Bank.Poly A) (h : Bank.degreeLE p 8) :
    EntranceClocks 23 (factoryPrefix23 p) := by
  unfold factoryPrefix23 batchFactory23
  exact ((EntranceClocks.nil (by decide)).parallel
    (EntranceClocks.together _ _ _ (by decide) fun t ht =>
      local_prefix23_entrance t (split_high_arity p t ht) (split_high_degree p h t ht))).rename _

theorem factory_inverse_suffix23_exit (p : Bank.Poly A) :
    ExitClocks (factoryInverseSuffix23 p) := by
  unfold factoryInverseSuffix23 batchFactory23
  exact (ExitClocks.nil.parallel
    (ExitClocks.together _ _ _ fun t _ => local_inverse_suffix23_exit t)).rename _

/-! ### Stage layout, live clocks, and width bound -/

def stageLayout23 (p : Bank.Poly A) : InputWire p ⊕ FactoryExtra23 p ≃ A ⊕ StageWork23 p where
  toFun
    | .inl (.inl (.inl a)) => .inl a
    | .inl (.inl (.inr c)) => .inr (.inl (.inl c))
    | .inl (.inr w) => .inr (.inr w)
    | .inr e => .inr (.inl (.inr e))
  invFun
    | .inl a => .inl (.inl (.inl a))
    | .inr (.inl (.inl c)) => .inl (.inl (.inr c))
    | .inr (.inl (.inr e)) => .inr e
    | .inr (.inr w) => .inl (.inr w)
  left_inv := by rintro (((a | c) | w) | e) <;> rfl
  right_inv := by rintro (a | ((c | e) | w)) <;> rfl

def stageReady23 (p : Bank.Poly A) : Ket (StageWork23 p) :=
  tensor (factoryReady23 p) (basis fun _ => false)

private theorem stage23_input (p : Bank.Poly A) (ψ : Ket A) :
    relabel (stageLayout23 p) (tensor (cleanInput (tensor ψ (suppliedCatalysts p)))
      (basis (fun _ : FactoryExtra23 p => false))) = tensor ψ (stageReady23 p) := by
  rw [clean_tensor]
  funext x
  let a := ψ (fun w => x (.inl w))
  let c := suppliedCatalysts p (fun w => x (.inr (.inl (.inl w))))
  let e := basis (fun _ => false) (fun w : FactoryExtra23 p => x (.inr (.inl (.inr w))))
  let b := basis (fun _ => false) (fun w : LinearWriteFast.Ports (inputRows p) => x (.inr (.inr w)))
  change ((a * c) * b) * e = a * ((c * e) * b)
  ring

instance stageWork23Eq (p : Bank.Poly A) : DecidableEq (StageWork23 p) :=
  @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (FactoryWire23 p)))
    (inferInstanceAs (DecidableEq (LinearWriteFast.Ports (inputRows p))))

def liveStageClocks23 [Fintype A] [DecidableEq A] (p : Bank.Poly A) : NamedClocks (A ⊕ StageWork23 p) 2 :=
  ((liveClocks p).parallel (NamedClocks.idleClocks (FactoryExtra23 p) 2)).rename
    (stageLayout23 p).toEmbedding

theorem live_stage23_exact [Fintype A] [DecidableEq A] (p : Bank.Poly A) (ψ : Ket A) :
    run (liveStageClocks23 p).program (tensor ψ (stageReady23 p)) =
      tensor (NativeBank.action p ψ) (stageReady23 p) := by
  rw [liveStageClocks23, ← stage23_input p ψ, NamedClocks.rename_exact, NamedClocks.parallel_exact,
    NamedClocks.idleClocks_exact, live_exact, stage23_input]

def stagePrefix23 (p : Bank.Poly A) : Program (StageWork23 p) :=
  parallel (factoryPrefix23 p) []

def stageTail23 (p : Bank.Poly A) : Program (StageWork23 p) :=
  parallel (factoryTail23 p) []

def stageInverseExterior23 (p : Bank.Poly A) : Program (StageWork23 p) :=
  parallel (factoryInverseExterior23 p) []

def stageInverseSuffix23 (p : Bank.Poly A) : Program (StageWork23 p) :=
  parallel (factoryInverseSuffix23 p) []

theorem stage_prepare23_exact (p : Bank.Poly A) :
    run (stageTail23 p) (run (stagePrefix23 p) (basis fun _ => false)) = stageReady23 p := by
  rw [stagePrefix23, stageTail23, ← tensor_zero_23, parallel_run, parallel_run, run_nil,
    ← run_append, factory_prepare23_exact]
  rfl

theorem stage_clear23_exact (p : Bank.Poly A) :
    run (stageInverseSuffix23 p) (run (stageInverseExterior23 p) (stageReady23 p)) =
      basis (fun _ => false) := by
  rw [stageReady23, stageInverseExterior23, stageInverseSuffix23, parallel_run, parallel_run,
    run_nil, ← run_append, factory_clear23_exact, run_nil, tensor_zero_23]

theorem stage_prefix23_depth (p : Bank.Poly A) (h : Bank.degreeLE p 8) :
    depth (stagePrefix23 p) ≤ 23 := by
  rw [stagePrefix23, parallel_depth,
    show depth ([] : Program (LinearWriteFast.Ports (inputRows p))) = 0 from rfl, Nat.max_zero]
  exact factory_prefix23_depth p h

theorem stage_inverse_suffix23_depth (p : Bank.Poly A) (h : Bank.degreeLE p 8) :
    depth (stageInverseSuffix23 p) ≤ 23 := by
  rw [stageInverseSuffix23, parallel_depth,
    show depth ([] : Program (LinearWriteFast.Ports (inputRows p))) = 0 from rfl, Nat.max_zero]
  exact factory_inverse_suffix23_depth p h

theorem stage_tail23_clifford (p : Bank.Poly A) (h : Bank.degreeLE p 8) :
    IsClifford (stageTail23 p) :=
  CubicStage.clifford_parallel _ _ (factory_tail23_clifford p h) (by simp [IsClifford])

theorem stage_inverse_exterior23_clifford (p : Bank.Poly A) (h : Bank.degreeLE p 8) :
    IsClifford (stageInverseExterior23 p) :=
  CubicStage.clifford_parallel _ _ (factory_inverse_exterior23_clifford p h) (by simp [IsClifford])

theorem stage_prefix23_entrance (p : Bank.Poly A) (h : Bank.degreeLE p 8) :
    EntranceClocks 23 (stagePrefix23 p) :=
  (factory_prefix23_entrance p h).parallel (EntranceClocks.nil (by decide))

theorem stage_inverse_suffix23_exit (p : Bank.Poly A) :
    ExitClocks (stageInverseSuffix23 p) :=
  (factory_inverse_suffix23_exit p).parallel ExitClocks.nil

/-! ### Explicit linear width bound for `StageWork23` (`degreeLE p 8`) -/

private theorem bundle_card_bound_23 {I : Type} (W : I → Type) [∀ i, Fintype (W i)]
    (f : (ts : List I) → Fintype (Bundle W ts)) (ts : List I) (c : ℕ)
    (h : ∀ i ∈ ts, Fintype.card (W i) ≤ c) :
    @Fintype.card _ (f ts) ≤ c * ts.length := by
  induction ts with
  | nil =>
    have zero := @Fintype.card_congr (Bundle W []) Empty (f []) inferInstance (Equiv.refl Empty)
    simpa using zero.le
  | cons t ts ih =>
    let _ : Fintype (Bundle W ts) := f ts
    have sum := @Fintype.card_congr (Bundle W (t :: ts)) (W t ⊕ Bundle W ts) (f (t :: ts))
      (inferInstanceAs (Fintype (W t ⊕ Bundle W ts))) (Equiv.refl _)
    rw [sum, Fintype.card_sum, List.length_cons, Nat.mul_succ]
    exact (Nat.add_le_add (h t (by simp)) (ih fun i hi => h i (by simp [hi]))).trans_eq
      (Nat.add_comm ..)

private theorem split_lengths_23 (p : Bank.Poly A) :
    (splitTerms p).1.length + (splitTerms p).2.length = p.length := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [splitTerms] <;> omega

private theorem input_rows_length_8 (p : Bank.Poly A) (arity : Bank.degreeLE p 8)
    (w : PolynomialWire p) : (inputRows p w).length ≤ 8 := by
  rcases w with w | w
  · change ((lowOrigin (splitTerms p).1 w).toList).length ≤ _
    cases lowOrigin (splitTerms p).1 w <;> simp
  · let ts := (splitTerms p).2
    rcases h : index MonomialWire ts w with ⟨t, port⟩
    have mem : t ∈ ts := by simpa only [h] using index_mem MonomialWire ts w
    have hi := split_high_degree p arity t mem
    change (monomialRows (index MonomialWire ts w).1 (index MonomialWire ts w).2).length ≤ _
    rw [h]
    rcases port with (m | h') | s
    · change ((maskPositions (t.2.length + 1) m.val).map (literals t).get).length ≤ _
      simp only [literals, List.length_map]
      exact ((mask_sublist _ m.val).length_le.trans_eq List.length_finRange).trans hi
    · exact Nat.zero_le _
    · exact Nat.zero_le _

/-- Fixed per-monomial catalyst width unit covering every arity `k + 1 ≤ 8`. -/
def factoryWidthUnit23 : ℕ :=
  2 + Finset.univ.sum (fun k : Fin 8 => Fintype.card (Physical k.val) + Fintype.card (CatalystExtra23 k.val))

private theorem local_width_23 (k : ℕ) (hi : k < 8) :
    Fintype.card (Physical k) + Fintype.card (CatalystExtra23 k) ≤ factoryWidthUnit23 := by
  let j : Fin 8 := ⟨k, hi⟩
  let rating := fun i : Fin 8 => Fintype.card (Physical i.val) + Fintype.card (CatalystExtra23 i.val)
  let bound := Finset.univ.sum rating
  change _ ≤ 2 + bound
  have h : rating j ≤ bound :=
    Finset.single_le_sum (f := rating) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact Nat.le_trans h (Nat.le_add_left bound 2)

private theorem low_width_unit_23 : 2 ≤ factoryWidthUnit23 := by
  unfold factoryWidthUnit23
  exact Nat.le_add_right 2 _

/-- Explicit linear width multiplier for one 23-layer terminal bank stage (`degreeLE p 8`). -/
def terminal23WidthFactor : ℕ := 10 * factoryWidthUnit23

theorem stage_work23_width (p : Bank.Poly A) (arity : Bank.degreeLE p 8) :
    Fintype.card (StageWork23 p) ≤ terminal23WidthFactor * p.length := by
  let ls := (splitTerms p).1
  let ts := (splitTerms p).2
  let cap := factoryWidthUnit23
  have low : Fintype.card (LowWire ls) ≤ cap * ls.length :=
    bundle_card_bound_23 LowTerm.Wires lowFinite ls cap fun t _ =>
      (LowTerm.wires_le t).trans low_width_unit_23
  have high (t : Monomial A) (ht : t ∈ ts) :
      Fintype.card (MonomialWire t) + Fintype.card (HighExtra23 t) ≤ cap :=
    local_width_23 t.2.length (by have hi := split_high_degree p arity t ht; omega)
  have mon : Fintype.card (Bundle MonomialWire ts) ≤ cap * ts.length :=
    bundle_card_bound_23 MonomialWire bankFinite ts cap fun t ht =>
      (Nat.le_add_right _ _).trans (high t ht)
  have aux : Fintype.card (Bundle HighExtra23 ts) ≤ cap * ts.length :=
    bundle_card_bound_23 HighExtra23 factoryExtra23Finite ts cap fun t ht =>
      (Nat.le_add_left _ _).trans (high t ht)
  have pol : Fintype.card (PolynomialWire p) ≤ cap * p.length := by
    change Fintype.card (LowWire ls ⊕ Bundle MonomialWire ts) ≤ _
    rw [Fintype.card_sum, ← split_lengths_23 p, Nat.mul_add]
    exact Nat.add_le_add low mon
  have extra : Fintype.card (FactoryExtra23 p) ≤ cap * p.length := by
    apply aux.trans
    apply Nat.mul_le_mul_left
    rw [← split_lengths_23 p]
    exact Nat.le_add_left _ _
  have ports : Fintype.card (LinearWriteFast.Ports (inputRows p)) ≤ 8 * Fintype.card (PolynomialWire p) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : PolynomialWire p, 8 := by
        apply Finset.sum_le_sum
        intro w _
        simpa using input_rows_length_8 p arity w
      _ = _ := by simp [Nat.mul_comm]
  change Fintype.card ((PolynomialWire p ⊕ FactoryExtra23 p) ⊕ LinearWriteFast.Ports (inputRows p)) ≤ _
  rw [Fintype.card_sum, Fintype.card_sum]
  have portCap := ports.trans (Nat.mul_le_mul_left 8 pol)
  unfold terminal23WidthFactor
  change Fintype.card (PolynomialWire p) + Fintype.card (FactoryExtra23 p) +
      Fintype.card (LinearWriteFast.Ports (inputRows p)) ≤ (10 * cap) * p.length
  calc
    Fintype.card (PolynomialWire p) + Fintype.card (FactoryExtra23 p) +
        Fintype.card (LinearWriteFast.Ports (inputRows p))
        ≤ cap * p.length + cap * p.length + 8 * (cap * p.length) :=
      Nat.add_le_add (Nat.add_le_add pol extra) portCap
    _ = (10 * cap) * p.length := by ring

end Polynomial23

end
end DepthReduction.Efficient.TerminalBellBank

/-! ## 3. `Pivots.FactoryStage A 2` wrapper for arity-8 terminal banks at budget 23 -/

namespace DepthReduction.Efficient.Pivots

open Circuit NativeBank GeneralClifford
open Factory.Schedule.TreeClock (ExitClocks)
open Relay.EntrancePrefill (EntranceClocks)

noncomputable section

set_option synthInstance.maxSize 4096

abbrev terminal23WidthFactor : ℕ := TerminalBellBank.terminal23WidthFactor

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Concrete 23-layer `FactoryStage A 2` implementing `NativeBank.action p` for `Bank.degreeLE p 8`. -/
def terminalBankStage23 (p : Bank.Poly A) (hd : Bank.degreeLE p 8) :
    FactoryStage A 2 (NativeBank.action p) where
  Work := TerminalBellBank.StageWork23 p
  finite := inferInstance
  eq := inferInstance
  prep := TerminalBellBank.stagePrefix23 p
  activate := TerminalBellBank.stageTail23 p
  deactivate := TerminalBellBank.stageInverseExterior23 p
  suffix := TerminalBellBank.stageInverseSuffix23 p
  clocks := TerminalBellBank.liveStageClocks23 p
  ready := TerminalBellBank.stageReady23 p
  prep_depth := (TerminalBellBank.stage_prefix23_depth p hd).trans (by decide)
  suffix_depth := (TerminalBellBank.stage_inverse_suffix23_depth p hd).trans (by decide)
  activate_clifford := TerminalBellBank.stage_tail23_clifford p hd
  deactivate_clifford := TerminalBellBank.stage_inverse_exterior23_clifford p hd
  prepared := TerminalBellBank.stage_prepare23_exact p
  exact_action := TerminalBellBank.live_stage23_exact p
  clear := TerminalBellBank.stage_clear23_exact p

theorem terminal_bank_23 (p : Bank.Poly A) (hd : Bank.degreeLE p 8) :
    (terminalBankStage23 p hd).Within 23 ∧
    ExitClocks (terminalBankStage23 p hd).suffix ∧
    EntranceClocks 23 (terminalBankStage23 p hd).prep ∧
    Fintype.card (terminalBankStage23 p hd).Work ≤ terminal23WidthFactor * p.length :=
  ⟨⟨TerminalBellBank.stage_prefix23_depth p hd,
    TerminalBellBank.stage_inverse_suffix23_depth p hd⟩,
   TerminalBellBank.stage_inverse_suffix23_exit p,
   TerminalBellBank.stage_prefix23_entrance p hd,
   TerminalBellBank.stage_work23_width p hd⟩

theorem terminal_bank_stage_23 (p : Bank.Poly A) (hd : Bank.degreeLE p 8) :
    ∃ s : FactoryStage A 2 (NativeBank.action p),
      s.Within 23 ∧
      ExitClocks s.suffix ∧
      EntranceClocks 23 s.prep ∧
      Fintype.card s.Work ≤ terminal23WidthFactor * p.length :=
  ⟨terminalBankStage23 p hd, terminal_bank_23 p hd⟩

end
end DepthReduction.Efficient.Pivots

/-! ## 4. Direct 6-clock folded `CliffordStep` stage at `budget = 23` with exit & entrance clocks -/

namespace DepthReduction.Efficient.CliffordTurn

open Bank Circuit NativeBank GeneralClifford
open Pivots (FactoryStage terminal23WidthFactor terminal_bank_stage_23)
open Factory.Schedule.TreeClock (ExitClocks)
open Relay.EntrancePrefill (EntranceClocks)

noncomputable section

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
private theorem run_scalar_23 (p : Program A) (z : ℂ) (ψ : Ket A) :
    Circuit.run p (z • ψ) = z • Circuit.run p ψ := by
  rw [← linearRun_apply, map_smul, linearRun_apply]

omit [Fintype A] [DecidableEq A] in
private theorem bank_scalar_23 (p : Bank.Poly A) (z : ℂ) (ψ : Ket A) :
    NativeBank.action p (z • ψ) = z • NativeBank.action p ψ := by
  funext x
  simp only [NativeBank.action, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype A] in
private theorem append_within_23 {m n budget : ℕ} {U V : Ket A → Ket A}
    (s : FactoryStage A m U) (t : FactoryStage A n V)
    (hs : s.Within budget) (ht : t.Within budget) : (s.append t).Within budget := by
  unfold FactoryStage.Within
  change depth (parallel s.prep t.prep) ≤ budget ∧ depth (parallel s.suffix t.suffix) ≤ budget
  rw [parallel_depth, parallel_depth]
  exact ⟨max_le hs.1 ht.1, max_le hs.2 ht.2⟩

omit [Fintype A] in
private theorem append_exit_23 {m n : ℕ} {U V : Ket A → Ket A}
    (s : FactoryStage A m U) (t : FactoryStage A n V)
    (hs : ExitClocks s.suffix) (ht : ExitClocks t.suffix) :
    ExitClocks (s.append t).suffix :=
  hs.parallel ht

omit [Fintype A] in
private theorem append_entrance_23 {m n budget : ℕ} {U V : Ket A → Ket A}
    (s : FactoryStage A m U) (t : FactoryStage A n V)
    (hs : EntranceClocks budget s.prep) (ht : EntranceClocks budget t.prep) :
    EntranceClocks budget (s.append t).prep :=
  hs.parallel ht

omit [Fintype A] in
private theorem cast_within_23 {m n budget : ℕ} {V : Ket A → Ket A}
    (t : FactoryStage A m V) (eq : m = n) (hw : t.Within budget) :
    (show FactoryStage A n V from eq ▸ t).Within budget := by
  subst n; exact hw

omit [Fintype A] in
private theorem cast_exit_23 {m n : ℕ} {V : Ket A → Ket A}
    (t : FactoryStage A m V) (eq : m = n) (hex : ExitClocks t.suffix) :
    ExitClocks (show FactoryStage A n V from eq ▸ t).suffix := by
  subst n; exact hex

omit [Fintype A] in
private theorem cast_entrance_23 {m n budget : ℕ} {V : Ket A → Ket A}
    (t : FactoryStage A m V) (eq : m = n) (hen : EntranceClocks budget t.prep) :
    EntranceClocks budget (show FactoryStage A n V from eq ▸ t).prep := by
  subst n; exact hen

/-- Clock-preserving folded-turn stage builder for an arbitrary `CliffordStep` chain:
propagates `Within budget`, `ExitClocks s.suffix`, and `EntranceClocks budget s.prep`
through `ofClifford`, `append`, and `cast`. -/
theorem folded_clifford_stages_clocks (p : Turn.SignedPauli A) (outerClocks centerClocks : ℕ)
    (ss : List (CliffordStep A)) (budget totalWidthFactor : ℕ) (hb : 1 ≤ budget)
    (outer : ∀ st ∈ ss.dropLast,
      ∃ s : FactoryStage A outerClocks (NativeBank.action st.bank),
        s.Within budget ∧ ExitClocks s.suffix ∧ EntranceClocks budget s.prep ∧
        Fintype.card s.Work + Fintype.card s.Work ≤ totalWidthFactor * st.bank.length)
    (center : ∀ st, ss.getLast? = some st →
      ∃ s : FactoryStage A centerClocks (NativeBank.action (midpoint p.mask st.bank)),
        s.Within budget ∧ ExitClocks s.suffix ∧ EntranceClocks budget s.prep ∧
        Fintype.card s.Work ≤ totalWidthFactor * st.bank.length) :
    ∃ (U : Ket A → Ket A) (s : FactoryStage A (foldedClocks outerClocks centerClocks ss.length) U),
      s.Within budget ∧ ExitClocks s.suffix ∧ EntranceClocks budget s.prep ∧
      Fintype.card s.Work ≤ totalWidthFactor * (ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, p.scalar • U ψ = Turn.run (Turn.schedule (cliffordCut ss) p.mask p.weight true 0
        (ss.map CliffordStep.bank)) ψ := by
  induction ss with
  | nil =>
    refine ⟨Circuit.run p.program, FactoryStage.ofClifford p.program p.program_clifford,
      ⟨Nat.zero_le _, Nat.zero_le _⟩, ExitClocks.nil, EntranceClocks.nil hb, ?_, ?_⟩
    · rw [FactoryStage.ofClifford_width]; exact Nat.zero_le _
    · intro ψ; exact p.program_action ψ
  | cons st ss ih =>
    cases ss with
    | nil =>
      let m := midpoint p.mask st.bank
      obtain ⟨b, bTime, bEx, bEn, bWidth⟩ := center st rfl
      let z := FactoryStage.ofClifford p.program p.program_clifford
      refine ⟨_, z.append b,
        append_within_23 z b ⟨Nat.zero_le _, Nat.zero_le _⟩ bTime,
        append_exit_23 z b ExitClocks.nil bEx,
        append_entrance_23 z b (EntranceClocks.nil hb) bEn, ?_, ?_⟩
      · rw [FactoryStage.append_width z b, FactoryStage.ofClifford_width, Nat.zero_add]
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using bWidth
      · intro ψ
        change p.scalar • NativeBank.action m (Circuit.run p.program ψ) =
          NativeBank.action m (Turn.pauli p.mask p.weight ψ)
        rw [← bank_scalar_23, p.program_action]
    | cons next ss =>
      obtain ⟨U, s, sTime, sEx, sEn, sWidth, exactInner⟩ := ih
        (fun t ht => outer t (by
          change t ∈ st :: (next :: ss).dropLast
          exact List.mem_cons_of_mem st ht))
        (fun t ht => center t (List.getLast?_cons_cons.trans ht))
      obtain ⟨b, bTime, bEx, bEn, bWidth⟩ := outer st (by simp)
      let f := FactoryStage.ofClifford st.boundary st.boundary_clifford
      let r := FactoryStage.ofClifford (Inverse.program st.boundary) st.boundary_inverse_clifford
      let chain := ((((b.append f).append s).append r).append b)
      have clockEq : outerClocks + 0 + foldedClocks outerClocks centerClocks (next :: ss).length +
          0 + outerClocks =
          foldedClocks outerClocks centerClocks (st :: next :: ss).length := by
        simp only [List.length_cons, foldedClocks]
        ring
      have hW : chain.Within budget :=
        append_within_23 _ b
          (append_within_23 _ r
            (append_within_23 _ s
              (append_within_23 b f bTime ⟨Nat.zero_le _, Nat.zero_le _⟩) sTime)
            ⟨Nat.zero_le _, Nat.zero_le _⟩) bTime
      have hEx : ExitClocks chain.suffix :=
        append_exit_23 _ b (append_exit_23 _ r
          (append_exit_23 _ s (append_exit_23 b f bEx ExitClocks.nil) sEx) ExitClocks.nil) bEx
      have hEn : EntranceClocks budget chain.prep :=
        append_entrance_23 _ b (append_entrance_23 _ r
          (append_entrance_23 _ s (append_entrance_23 b f bEn (EntranceClocks.nil hb)) sEn)
          (EntranceClocks.nil hb)) bEn
      refine ⟨_, clockEq ▸ chain,
        cast_within_23 chain clockEq hW,
        cast_exit_23 chain clockEq hEx,
        cast_entrance_23 chain clockEq hEn, ?_, ?_⟩
      · rw [FactoryStage.cast_width chain clockEq]
        simp only [chain, FactoryStage.append_width, Nat.add_zero]
        change (Fintype.card b.Work + Fintype.card s.Work) + Fintype.card b.Work ≤ _
        simp only [List.map_cons, List.sum_cons, Nat.mul_add] at sWidth ⊢
        omega
      · intro ψ
        have hsched : ∀ (c1 c2 : ℕ → Turn.Boundary A) (j1 j2 : ℕ) (ps : List (Poly A)),
            (∀ i, c1 (j1 + i) = c2 (j2 + i)) →
            Turn.schedule c1 p.mask p.weight true j1 ps =
              Turn.schedule c2 p.mask p.weight true j2 ps := by
          intro c1 c2 j1 j2 ps
          induction ps generalizing j1 j2 with
          | nil => intro _; rfl
          | cons q qs ihs =>
            cases qs with
            | nil => intro _; rfl
            | cons r rs =>
              intro hEq
              simp only [Turn.schedule]
              rw [show c1 j1 = c2 j2 from by simpa using hEq 0,
                ihs (j1 + 1) (j2 + 1) fun i => by
                  simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hEq (i + 1)]
        have hshift :
            Turn.schedule (cliffordCut (st :: next :: ss)) p.mask p.weight true 1
              ((next :: ss).map CliffordStep.bank) =
            Turn.schedule (cliffordCut (next :: ss)) p.mask p.weight true 0
              ((next :: ss).map CliffordStep.bank) :=
          hsched _ _ 1 0 _ fun i => by rw [Nat.zero_add, Nat.add_comm]; rfl
        change p.scalar • NativeBank.action st.bank (Circuit.run (Inverse.program st.boundary)
          (U (Circuit.run st.boundary (NativeBank.action st.bank ψ)))) =
          Turn.run ([Turn.Step.bank st.bank, Turn.Step.other (cliffordCut (st :: next :: ss) 0).forward] ++
            Turn.schedule (cliffordCut (st :: next :: ss)) p.mask p.weight true 1
              ((next :: ss).map CliffordStep.bank) ++
            [Turn.Step.other (cliffordCut (st :: next :: ss) 0).backward, Turn.Step.bank st.bank]) ψ
        rw [hshift]
        simp only [Turn.run, List.foldl_append, List.foldl_cons, List.foldl_nil,
          cliffordCut, cliffordBoundary]
        rw [← bank_scalar_23, ← run_scalar_23, exactInner]
        rfl

/-- Direct 6-clock folded `CliffordStep` stage at `budget = 23` using `terminal_bank_stage_23`,
preserving `ExitClocks s.suffix`, `EntranceClocks 23 s.prep`, and linear work width. -/
theorem folded_clifford_stage_six_23 (p : Turn.SignedPauli A) (ss : List (CliffordStep A))
    (small : ss.length ≤ 2)
    (allDeg : ∀ st ∈ ss, degreeLE st.bank 9)
    (outerDeg : ∀ st ∈ ss.dropLast, degreeLE st.bank 8) :
    ∃ (U : Ket A → Ket A) (s : FactoryStage A 6 U),
      s.Within 23 ∧
      ExitClocks s.suffix ∧
      EntranceClocks 23 s.prep ∧
      Fintype.card s.Work ≤
        terminal23WidthFactor * (2 + 2 ^ 9) * (ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, p.scalar • U ψ = Turn.run (Turn.schedule (cliffordCut ss) p.mask p.weight true 0
        (ss.map CliffordStep.bank)) ψ := by
  have count : foldedClocks 2 2 ss.length ≤ 6 := by
    cases ss <;> simp [foldedClocks] at small ⊢
    omega
  obtain ⟨U, s, time, ex, en, width, exactTurn⟩ := folded_clifford_stages_clocks p 2 2 ss 23
    (terminal23WidthFactor * (2 + 2 ^ 9)) (by decide)
    (fun st hst => by
      obtain ⟨b, hbTime, hbEx, hbEn, hbWidth⟩ := terminal_bank_stage_23 st.bank (outerDeg st hst)
      refine ⟨b, hbTime, hbEx, hbEn, ?_⟩
      calc
        Fintype.card b.Work + Fintype.card b.Work
            ≤ terminal23WidthFactor * st.bank.length + terminal23WidthFactor * st.bank.length :=
          Nat.add_le_add hbWidth hbWidth
        _ = (terminal23WidthFactor * 2) * st.bank.length := by ring
        _ ≤ (terminal23WidthFactor * (2 + 2 ^ 9)) * st.bank.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    (fun st hlast => by
      have hdeg9 : degreeLE st.bank 9 := allDeg st (List.mem_of_getLast? hlast)
      let m := midpoint p.mask st.bank
      have hm8 : degreeLE m 8 := midpoint_degree p.mask st.bank hdeg9
      obtain ⟨b, hbTime, hbEx, hbEn, hbWidth⟩ := terminal_bank_stage_23 m hm8
      refine ⟨b, hbTime, hbEx, hbEn, ?_⟩
      calc
        Fintype.card b.Work ≤ terminal23WidthFactor * m.length := hbWidth
        _ ≤ terminal23WidthFactor * (2 ^ 9 * st.bank.length) :=
          Nat.mul_le_mul_left _ (Turn.midpoint_length p.mask st.bank 9 hdeg9)
        _ = (terminal23WidthFactor * 2 ^ 9) * st.bank.length := by ring
        _ ≤ (terminal23WidthFactor * (2 + 2 ^ 9)) * st.bank.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
  refine ⟨U, s.pad count, time, ex, en, ?_, exactTurn⟩
  rwa [FactoryStage.pad_width]

/-- Concrete two-bank specialization `[st0, st1]` (e.g. `deg st0 ≤ 5 ≤ 8`, `deg st1 ≤ 9`):
6 T clocks, `prep_depth ≤ 23`, `suffix_depth ≤ 23`, `ExitClocks`, `EntranceClocks 23`,
and explicit linear work width. -/
theorem folded_clifford_pair_stage_six_23 (p : Turn.SignedPauli A) (st0 st1 : CliffordStep A)
    (h0 : degreeLE st0.bank 8) (h1 : degreeLE st1.bank 9) :
    ∃ (U : Ket A → Ket A) (s : FactoryStage A 6 U),
      s.Within 23 ∧
      ExitClocks s.suffix ∧
      EntranceClocks 23 s.prep ∧
      Fintype.card s.Work ≤
        terminal23WidthFactor * (2 + 2 ^ 9) * (st0.bank.length + st1.bank.length) ∧
      ∀ ψ, p.scalar • U ψ = Turn.run (Turn.schedule (cliffordCut [st0, st1]) p.mask p.weight true 0
        [st0.bank, st1.bank]) ψ := by
  have allDeg : ∀ st ∈ [st0, st1], degreeLE st.bank 9 := by
    intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact degree_mono h0 (by decide)
    · exact h1
  have outerDeg : ∀ st ∈ [st0, st1].dropLast, degreeLE st.bank 8 := by
    intro st hst
    simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hst
    exact hst ▸ h0
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using
    folded_clifford_stage_six_23 p [st0, st1] le_rfl allDeg outerDeg

end
end DepthReduction.Efficient.CliffordTurn
