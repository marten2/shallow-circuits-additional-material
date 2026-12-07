module

public import DepthReduction.GeneralClifford
public import DepthReduction.Efficient.TerminalCubicStage
public import DepthReduction.Efficient.FactoryTurnSchedule
public import DepthReduction.Efficient.RelayEntrancePrefill

/-! # Clifford 3-party link, local Pauli conjugation, 4-qubit probe, and cubic switch

Self-contained quantum-circuit kernel lemmas for unswitched passes:
1. Generalized Clifford 2-party Choi teleportation (`clifford_teleport_exact`) and
   3-party link hop (`clifford_hop_exact`) on any finite register `Y`.
2. Local Pauli conjugation past any Clifford (`PauliTable`, `pauli_conj_clifford`)
   with explicit degree-≤-2 sign polynomial, closed under `[]`, `allH`, `parallel`,
   `++`, and wire relabeling.
3. Exact 4-qubit probe physical circuit identity (`probe4_circuit_exact`) and its
   parallel bank lift (`probeBank_circuit_exact`).
4. Self-inverse 1-T-clock cubic switch stage (`cubic_switch_stage`) wrapping
   `TerminalCubicStage.cubicBankStage` with zero prepare/cleanup depth.
-/

@[expose] public section

namespace DepthReduction.Efficient.CliffordLink

open Circuit NativeBank
open GeneralClifford (IsClifford)
open CubicStage (clifford_append clifford_parallel map_clifford scatter_clifford)
open Factory.Schedule.TreeClock (ExitClocks)
open Pairing.PreparationUndo (reverse)

noncomputable section

/-! ## 0. Characters, Pauli operators, and Hadamard layer on any finite register -/

section PauliBasics

variable {Y : Type} [Fintype Y]

/-- Binary inner product over `Y`. -/
def bitDot (a b : Y → Bool) : Bool :=
  Finset.univ.toList.foldr (fun y acc => xor (a y && b y) acc) false

/-- Multiplicative character `(-1)^(a · b)` on `Y`. -/
def charY (a b : Y → Bool) : ℂ :=
  ∏ y : Y, Slots.phase (a y && b y)

private theorem phase_inj {u v : Bool} (h : Slots.phase u = Slots.phase v) : u = v := by
  cases u <;> cases v <;> first | rfl | (simp [Slots.phase] at h; norm_num at h)

private theorem phase_xor (u v : Bool) :
    Slots.phase (xor u v) = Slots.phase u * Slots.phase v := by
  cases u <;> cases v <;> norm_num [Slots.phase]

private theorem phase_foldr_xor {α : Type*} (ls : List α) (f : α → Bool) :
    Slots.phase (ls.foldr (fun x acc => xor (f x) acc) false) =
      (ls.map fun x => Slots.phase (f x)).prod := by
  induction ls with
  | nil => simp [Slots.phase]
  | cons a ls ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, phase_xor, ih]

theorem phase_bitDot (a b : Y → Bool) : Slots.phase (bitDot a b) = charY a b := by
  unfold bitDot charY
  rw [phase_foldr_xor, Finset.prod_map_toList]

theorem charY_comm (a b : Y → Bool) : charY a b = charY b a := by
  unfold charY
  apply Finset.prod_congr rfl
  intro y _
  rw [Bool.and_comm]

theorem charY_xor_left (a b c : Y → Bool) :
    charY (fun y => xor (a y) (b y)) c = charY a c * charY b c := by
  simp only [charY, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro y _
  cases a y <;> cases b y <;> cases c y <;> norm_num [Slots.phase]

theorem charY_xor_right (a b c : Y → Bool) :
    charY a (fun y => xor (b y) (c y)) = charY a b * charY a c := by
  rw [charY_comm, charY_xor_left, charY_comm b a, charY_comm c a]

theorem charY_zero_left (b : Y → Bool) : charY (fun _ => false) b = 1 := by
  simp [charY, Slots.phase]

theorem charY_zero_right (a : Y → Bool) : charY a (fun _ => false) = 1 := by
  simp [charY, Slots.phase]

theorem charY_self_mul (a b : Y → Bool) : charY a b * charY a b = 1 := by
  rw [← charY_xor_left]
  simp [charY_zero_left]

theorem bitDot_comm (a b : Y → Bool) : bitDot a b = bitDot b a :=
  phase_inj <| (phase_bitDot a b).trans ((charY_comm a b).trans (phase_bitDot b a).symm)

theorem bitDot_xor_left (a b c : Y → Bool) :
    bitDot (fun y => xor (a y) (b y)) c = xor (bitDot a c) (bitDot b c) :=
  phase_inj <| by rw [phase_bitDot, phase_xor, phase_bitDot, phase_bitDot, charY_xor_left]

theorem bitDot_xor_right (a b c : Y → Bool) :
    bitDot a (fun y => xor (b y) (c y)) = xor (bitDot a b) (bitDot a c) := by
  rw [bitDot_comm, bitDot_xor_left, bitDot_comm b a, bitDot_comm c a]

theorem bitDot_zero_left (b : Y → Bool) : bitDot (fun _ => false) b = false :=
  phase_inj <| by rw [phase_bitDot, charY_zero_left]; rfl

theorem bitDot_zero_right (a : Y → Bool) : bitDot a (fun _ => false) = false := by
  rw [bitDot_comm, bitDot_zero_left]

/-- Pauli `X^a` on `Y`. -/
def pauliX (a : Y → Bool) (ψ : Ket Y) : Ket Y :=
  fun x => ψ (fun y => xor (x y) (a y))

/-- Pauli `Z^b` on `Y`. -/
def pauliZ (b : Y → Bool) (ψ : Ket Y) : Ket Y :=
  fun x => charY b x * ψ x

/-- Pauli `Z^b X^a` on `Y`: `pauliXZ a b ψ x = (-1)^(b · x) ψ(x ⊕ a)`. -/
def pauliXZ (a b : Y → Bool) (ψ : Ket Y) : Ket Y :=
  fun x => charY b x * ψ (fun y => xor (x y) (a y))

theorem pauliXZ_eq_ZX (a b : Y → Bool) (ψ : Ket Y) :
    pauliXZ a b ψ = pauliZ b (pauliX a ψ) := rfl

theorem pauliX_pauliZ (a b : Y → Bool) (ψ : Ket Y) :
    pauliX a (pauliZ b ψ) = charY b a • pauliXZ a b ψ := by
  funext x
  simp only [pauliX, pauliZ, pauliXZ, Pi.smul_apply, smul_eq_mul, charY_xor_right]
  ring

theorem pauliXZ_comp (a₁ b₁ a₂ b₂ : Y → Bool) (ψ : Ket Y) :
    pauliXZ a₁ b₁ (pauliXZ a₂ b₂ ψ) =
      charY b₂ a₁ • pauliXZ (fun y => xor (a₁ y) (a₂ y)) (fun y => xor (b₁ y) (b₂ y)) ψ := by
  funext x
  simp only [pauliXZ, Pi.smul_apply, smul_eq_mul, charY_xor_right, charY_xor_left]
  have hx : (fun y => xor (xor (x y) (a₁ y)) (a₂ y)) = (fun y => xor (x y) (xor (a₁ y) (a₂ y))) := by
    funext y; exact Bool.xor_assoc (x y) (a₁ y) (a₂ y)
  rw [hx]
  ring

theorem pauliXZ_zero (ψ : Ket Y) : pauliXZ (fun _ => false) (fun _ => false) ψ = ψ := by
  funext x
  simp [pauliXZ, charY_zero_left]

variable [DecidableEq Y]

/-- Parallel Hadamard layer on every wire of `Y`. -/
def allHLayer (Y : Type) [Fintype Y] [DecidableEq Y] : Layer Y :=
  ⟨Finset.univ.toList.map Gate.H, by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h
    simpa [Gate.support] using h⟩

theorem allHLayer_clifford : IsClifford [allHLayer Y] := by
  intro l hl g hg i
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hg
  intro h; cases h

private theorem gateH_product (q : Y) (f : Y → Bool → ℂ) :
    (Gate.H q).act (fun x => ∏ y : Y, f y (x y)) =
      fun x => ∏ y : Y, Function.update f q (Slots.H (f q)) y (x y) := by
  funext x
  let rest := ∏ j ∈ Finset.univ.erase q, f j (x j)
  have rhs : (∏ y : Y, Function.update f q (Slots.H (f q)) y (x y)) =
      Slots.H (f q) (x q) * rest := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have atBit (v : Bool) : (∏ y : Y, f y (Function.update x q v y)) = f q v * rest := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [rhs]
  simp only [Gate.act, Slots.H, atBit]
  ring

private theorem sweep_H_product (qs : List Y) (nd : qs.Nodup) (f : Y → Bool → ℂ) :
    sweep (qs.map Gate.H) (fun x => ∏ y : Y, f y (x y)) =
      fun x => ∏ y : Y, (if y ∈ qs then Slots.H (f y) else f y) (x y) := by
  induction qs generalizing f with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons, sweep_cons, gateH_product, ih nd.of_cons]
    funext x
    apply Finset.prod_congr rfl
    intro y _
    by_cases hy : y = q
    · subst hy
      simp [(List.nodup_cons.mp nd).1]
    · simp [hy, Function.update_of_ne]

theorem allHLayer_basis (b y : Y → Bool) :
    sweep (allHLayer Y).gates (basis b) y = Slots.scale ^ Fintype.card Y * charY b y := by
  have basis_prod : basis b = fun x : Y → Bool => ∏ i : Y, (if x i = b i then (1 : ℂ) else 0) := by
    funext x
    by_cases h : x = b
    · simp [h, basis]
    · obtain ⟨j, hj⟩ : ∃ i, x i ≠ b i := by simpa [funext_iff] using h
      rw [basis, ite_eq_right h]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  rw [basis_prod]
  rw [show (allHLayer Y).gates = (Finset.univ : Finset Y).toList.map Gate.H from rfl]
  rw [congrFun (sweep_H_product (Finset.univ : Finset Y).toList (Finset.nodup_toList _)
    (fun i v => if v = b i then (1 : ℂ) else 0)) y]
  have single (i : Y) : Slots.H (fun v => if v = b i then (1 : ℂ) else 0) (y i) =
      Slots.scale * Slots.phase (b i && y i) := by
    cases b i <;> cases y i <;> simp [Slots.H, Slots.phase]
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, single, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, charY]

theorem allHLayer_action (ψ : Ket Y) (y : Y → Bool) :
    run [allHLayer Y] ψ y = Slots.scale ^ Fintype.card Y * ∑ x : Y → Bool, charY y x * ψ x := by
  have span : ψ = ∑ x : Y → Bool, ψ x • basis x := by
    funext z; simp [basis, Finset.sum_apply, mul_ite]
  conv_lhs => rw [← linearRun_apply, span, map_sum]
  simp only [Finset.sum_apply, map_smul, linearRun_apply, run_singleton, Pi.smul_apply,
    smul_eq_mul, allHLayer_basis, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [charY_comm]
  ring

theorem allHLayer_vacuum (y : Y → Bool) :
    run [allHLayer Y] (Relay.vacuum Y) y = Slots.scale ^ Fintype.card Y := by
  rw [Relay.vacuum, run_singleton, allHLayer_basis, charY_zero_left, mul_one]

theorem scale_sq_pow (k : ℕ) : Slots.scale ^ (2 * k) = (1 / 2 : ℂ) ^ k := by
  rw [pow_mul, pow_two, Slots.scale_sq]

end PauliBasics

/-! ## 1. Generalized Clifford 2-party Choi teleportation and 3-party link hop -/

section CliffordHop

variable {Y : Type} [Fintype Y] [DecidableEq Y]

private theorem vacuum_sum {A B : Type} [Fintype A] [Fintype B] :
    Relay.vacuum (A ⊕ B) = tensor (Relay.vacuum A) (Relay.vacuum B) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1; funext j; cases j <;> rfl

private theorem relabel_sumAssoc_tensor {A B C : Type} (ψ : Ket A) (φ : Ket (B ⊕ C))
    (a : A → Bool) (b : B → Bool) (c : C → Bool) :
    relabel (Equiv.sumAssoc A B C).symm (tensor ψ φ) (Sum.elim (Sum.elim a b) c) =
      ψ a * φ (Sum.elim b c) := by
  simp only [relabel, tensor]
  congr 1
  apply congrArg φ
  funext j; cases j <;> rfl

/-- Parallel CNOTs from `.inl y` to `.inr y` for every `y : Y`. -/
def cnotCopyLayer (Y : Type) [Fintype Y] [DecidableEq Y] : Layer (Y ⊕ Y) :=
  ⟨Finset.univ.toList.map fun y => Gate.cnot (.inl y) (.inr y) (by simp), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h
    simp [Gate.support, h.symm]⟩

theorem cnotCopyLayer_clifford : IsClifford [cnotCopyLayer Y] := by
  intro l hl g hg i
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hg
  intro h; cases h

theorem cnotCopyLayer_action (ψ : Ket (Y ⊕ Y)) (x : Y ⊕ Y → Bool) :
    sweep (cnotCopyLayer Y).gates ψ x =
      ψ (Sum.elim (x ∘ Sum.inl) (fun y => xor (x (.inr y)) (x (.inl y)))) := by
  have go (ls : List Y) (nd : ls.Nodup) (φ : Ket (Y ⊕ Y)) (u : Y ⊕ Y → Bool) :
      sweep (ls.map fun y => Gate.cnot (.inl y) (.inr y) (by simp)) φ u =
        φ (Sum.elim (u ∘ Sum.inl) (fun y => if y ∈ ls then xor (u (.inr y)) (u (.inl y)) else u (.inr y))) := by
    induction ls generalizing φ u with
    | nil =>
      simp only [List.map_nil, sweep_nil, List.not_mem_nil, ite_false]
      apply congrArg φ
      funext j; cases j <;> rfl
    | cons a ls ih =>
      rw [List.map_cons, sweep_cons, ih nd.of_cons]
      change φ (flipTargets (.inl a) {.inr a} _) = _
      apply congrArg φ
      funext j
      rcases j with y | y
      · simp [flipTargets]
      · by_cases hy : y = a
        · subst hy
          simp [flipTargets, (List.nodup_cons.mp nd).1]
        · simp [flipTargets, hy]
  have h := go Finset.univ.toList (Finset.nodup_toList _) ψ x
  simpa only [cnotCopyLayer, Finset.mem_toList, Finset.mem_univ, ite_true] using h

/-- Pure-Clifford 2-party Choi preparation of `K` on `Y ⊕ Y` (`port ⊕ post`). -/
def prepChoi (K : Program Y) : Program (Y ⊕ Y) :=
  parallel [allHLayer Y] ([] : Program Y) ++ [cnotCopyLayer Y] ++ parallel ([] : Program Y) K

theorem prepChoi_clifford {K : Program Y} (hK : IsClifford K) : IsClifford (prepChoi K) := by
  have nil : IsClifford ([] : Program Y) := by simp [IsClifford]
  exact clifford_append
    (clifford_append (clifford_parallel _ _ allHLayer_clifford nil) cnotCopyLayer_clifford)
    (clifford_parallel _ _ nil hK)

theorem prepChoi_state (K : Program Y) (p r : Y → Bool) :
    run (prepChoi K) (Relay.vacuum (Y ⊕ Y)) (Sum.elim p r) =
      Slots.scale ^ Fintype.card Y * run K (basis p) r := by
  have bell_eq :
      run (parallel [allHLayer Y] ([] : Program Y) ++ [cnotCopyLayer Y]) (Relay.vacuum (Y ⊕ Y)) =
        Slots.scale ^ Fintype.card Y • ∑ z : Y → Bool, tensor (basis z) (basis z) := by
    rw [run_append, vacuum_sum, parallel_run, run_nil, run_singleton]
    funext x
    rw [cnotCopyLayer_action, tensor, Sum.elim_comp_inl, Sum.elim_comp_inr, allHLayer_vacuum]
    simp only [tensor, Relay.vacuum, basis, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have test : (fun y => xor (x (.inr y)) (x (.inl y))) = (fun _ => false) ↔
        x ∘ Sum.inr = x ∘ Sum.inl := by
      simp [funext_iff]
    simp only [test]
    congr 1
    symm
    rw [Finset.sum_eq_single (x ∘ Sum.inl)]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  rw [prepChoi, run_append, bell_eq, ← linearRun_apply, map_smul, map_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, linearRun_apply, parallel_run,
    run_nil, tensor, Sum.elim_comp_inl, Sum.elim_comp_inr, basis]
  rw [Finset.sum_eq_single p]
  · simp
  · intro z _ hz; simp [Ne.symm hz]
  · simp

/-- Coherent Bell measurement on `data ⊕ port`: CNOT(`data → port`) followed by `H` on `data`. -/
def bellMeasure (Y : Type) [Fintype Y] [DecidableEq Y] : Program (Y ⊕ Y) :=
  [cnotCopyLayer Y] ++ parallel [allHLayer Y] ([] : Program Y)

theorem bellMeasure_clifford : IsClifford (bellMeasure Y) := by
  have nil : IsClifford ([] : Program Y) := by simp [IsClifford]
  exact clifford_append cnotCopyLayer_clifford (clifford_parallel _ _ allHLayer_clifford nil)

theorem bellMeasure_action {R : Type} [Fintype R] [DecidableEq R]
    (φ : Ket ((Y ⊕ Y) ⊕ R)) (β α : Y → Bool) (r : R → Bool) :
    run (parallel (bellMeasure Y) ([] : Program R)) φ (Sum.elim (Sum.elim β α) r) =
      Slots.scale ^ Fintype.card Y *
        ∑ d : Y → Bool, charY β d * φ (Sum.elim (Sum.elim d (fun y => xor (α y) (d y))) r) := by
  have span : φ = ∑ z : R → Bool, tensor (Spectator.slice φ z) (basis z) := by
    funext v
    have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext j; cases j <;> rfl
    simp [Finset.sum_apply, tensor, basis, Spectator.slice, mul_ite, hrec]
  conv_lhs => rw [← linearRun_apply, span, map_sum]
  simp only [Finset.sum_apply, linearRun_apply, parallel_run, run_nil, tensor,
    Sum.elim_comp_inl, Sum.elim_comp_inr, basis]
  rw [Finset.sum_eq_single r]
  · simp only [ite_true, mul_one]
    let χ : Ket (Y ⊕ Y) := Spectator.slice φ r
    change run (bellMeasure Y) χ (Sum.elim β α) = _
    rw [bellMeasure, run_append]
    let χ₁ := run [cnotCopyLayer Y] χ
    have span₁ : χ₁ = ∑ p : Y → Bool, tensor (Spectator.slice χ₁ p) (basis p) := by
      funext v
      have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext j; cases j <;> rfl
      simp [Finset.sum_apply, tensor, basis, Spectator.slice, mul_ite, hrec]
    change run (parallel [allHLayer Y] ([] : Program Y)) χ₁ (Sum.elim β α) = _
    conv_lhs => rw [← linearRun_apply, span₁, map_sum]
    simp only [Finset.sum_apply, linearRun_apply, parallel_run, run_nil, tensor,
      Sum.elim_comp_inl, Sum.elim_comp_inr, basis]
    rw [Finset.sum_eq_single α]
    · simp only [ite_true, mul_one, allHLayer_action]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      congr 1
      simp only [Spectator.slice, χ₁, run_singleton, cnotCopyLayer_action, χ]
      rfl
    · intro p _ hp; simp [Ne.symm hp]
    · simp
  · intro z _ hz; simp [Ne.symm hz]
  · simp

/-- Exact 2-party Choi-teleportation identity on any finite register `Y` and program `K`.
On Bell outcome `(data = β, port = α)`, the remaining ket on `post` is
`scale ^ (2 * card Y) * charY β α • run K (pauliXZ α β ψ)`. -/
theorem clifford_teleport_exact (K : Program Y) (ψ : Ket Y) (α β r : Y → Bool) :
    run (parallel (bellMeasure Y) ([] : Program Y))
        (relabel (Equiv.sumAssoc Y Y Y).symm (tensor ψ (run (prepChoi K) (Relay.vacuum (Y ⊕ Y)))))
        (Sum.elim (Sum.elim β α) r) =
      Slots.scale ^ (2 * Fintype.card Y) * charY β α * run K (pauliXZ α β ψ) r := by
  rw [bellMeasure_action]
  have expand : pauliXZ α β ψ = ∑ q : Y → Bool, (pauliXZ α β ψ q) • basis q := by
    funext z; simp [basis, Finset.sum_apply, mul_ite]
  conv_rhs =>
    rw [← linearRun_apply, expand, map_sum]
    simp only [Finset.sum_apply, map_smul, linearRun_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  let shift_equiv : (Y → Bool) ≃ (Y → Bool) :=
    ⟨fun q y => xor (q y) (α y), fun d y => xor (d y) (α y),
      fun q => by funext y; simp, fun d => by funext y; simp⟩
  rw [← Equiv.sum_comp shift_equiv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hrel : relabel (Equiv.sumAssoc Y Y Y).symm
      (tensor ψ (run (prepChoi K) (Relay.vacuum (Y ⊕ Y))))
      (Sum.elim (Sum.elim (shift_equiv q) (fun y => xor (α y) (shift_equiv q y))) r) =
      ψ (fun y => xor (q y) (α y)) * (Slots.scale ^ Fintype.card Y * run K (basis q) r) := by
    rw [relabel_sumAssoc_tensor]
    have hq : (fun y => xor (α y) (shift_equiv q y)) = q := by
      funext y; simp only [shift_equiv, Equiv.coe_fn_mk]; cases α y <;> cases q y <;> rfl
    rw [hq, prepChoi_state]
    rfl
  rw [hrel]
  have hchar : charY β (shift_equiv q) = charY β q * charY β α := by
    simpa [shift_equiv] using charY_xor_right β q α
  rw [hchar, two_mul, pow_add, pauliXZ]
  ring

theorem clifford_teleport_exact_XZ (K : Program Y) (ψ : Ket Y) (α β r : Y → Bool) :
    run (parallel (bellMeasure Y) ([] : Program Y))
        (relabel (Equiv.sumAssoc Y Y Y).symm (tensor ψ (run (prepChoi K) (Relay.vacuum (Y ⊕ Y)))))
        (Sum.elim (Sum.elim β α) r) =
      Slots.scale ^ (2 * Fintype.card Y) * run K (pauliX α (pauliZ β ψ)) r := by
  rw [clifford_teleport_exact, pauliX_pauliZ]
  conv_rhs => rw [← linearRun_apply, map_smul, linearRun_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Fanout each `port y` (`.inl y`) to `{pre y, post y}` (`{.inr (.inl y), .inr (.inr y)}`). -/
def fanoutLinkLayer (Y : Type) [Fintype Y] [DecidableEq Y] : Layer (Y ⊕ (Y ⊕ Y)) :=
  ⟨Finset.univ.toList.map fun y =>
      Gate.fanout (.inl y) {.inr (.inl y), .inr (.inr y)} (by simp), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h
    simp [Gate.support, h.symm]⟩

theorem fanoutLinkLayer_clifford : IsClifford [fanoutLinkLayer Y] := by
  intro l hl g hg i
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hg
  intro h; cases h

theorem fanoutLinkLayer_action (ψ : Ket (Y ⊕ (Y ⊕ Y))) (p q r : Y → Bool) :
    sweep (fanoutLinkLayer Y).gates ψ (Sum.elim p (Sum.elim q r)) =
      ψ (Sum.elim p (Sum.elim (fun y => xor (q y) (p y)) (fun y => xor (r y) (p y)))) := by
  have go (ls : List Y) (nd : ls.Nodup) (φ : Ket (Y ⊕ (Y ⊕ Y))) (p' q' r' : Y → Bool) :
      sweep (ls.map fun y => Gate.fanout (.inl y) {.inr (.inl y), .inr (.inr y)} (by simp))
          φ (Sum.elim p' (Sum.elim q' r')) =
        φ (Sum.elim p' (Sum.elim
          (fun y => if y ∈ ls then xor (q' y) (p' y) else q' y)
          (fun y => if y ∈ ls then xor (r' y) (p' y) else r' y))) := by
    induction ls generalizing φ q' r' with
    | nil =>
      simp only [List.map_nil, sweep_nil, List.not_mem_nil, ite_false]
    | cons a ls ih =>
      rw [List.map_cons, sweep_cons, ih nd.of_cons]
      change φ (flipTargets (.inl a) {.inr (.inl a), .inr (.inr a)} _) = _
      apply congrArg φ
      funext j
      rcases j with y | (y | y)
      · simp [flipTargets]
      · by_cases hy : y = a
        · subst hy; simp [flipTargets, (List.nodup_cons.mp nd).1]
        · simp [flipTargets, hy]
      · by_cases hy : y = a
        · subst hy; simp [flipTargets, (List.nodup_cons.mp nd).1]
        · simp [flipTargets, hy]
  simpa [fanoutLinkLayer] using go Finset.univ.toList (Finset.nodup_toList _) ψ p q r

/-- Pure-Clifford 3-party link preparation of `K` on `Y ⊕ (Y ⊕ Y)` (`port ⊕ (pre ⊕ post)`):
`H` on `port`, fanout `port → {pre, post}`, then `K` on `post`. -/
def prepLink (K : Program Y) : Program (Y ⊕ (Y ⊕ Y)) :=
  parallel [allHLayer Y] ([] : Program (Y ⊕ Y)) ++
    [fanoutLinkLayer Y] ++
    parallel ([] : Program Y) (parallel ([] : Program Y) K)

theorem prepLink_clifford {K : Program Y} (hK : IsClifford K) : IsClifford (prepLink K) := by
  have nilY : IsClifford ([] : Program Y) := by simp [IsClifford]
  have nilYY : IsClifford ([] : Program (Y ⊕ Y)) := by simp [IsClifford]
  exact clifford_append
    (clifford_append (clifford_parallel _ _ allHLayer_clifford nilYY) fanoutLinkLayer_clifford)
    (clifford_parallel _ _ nilY (clifford_parallel _ _ nilY hK))

theorem prepLink_state (K : Program Y) (p q r : Y → Bool) :
    run (prepLink K) (Relay.vacuum (Y ⊕ (Y ⊕ Y))) (Sum.elim p (Sum.elim q r)) =
      if q = p then Slots.scale ^ Fintype.card Y * run K (basis p) r else 0 := by
  have ghz_eq :
      run (parallel [allHLayer Y] ([] : Program (Y ⊕ Y)) ++ [fanoutLinkLayer Y])
          (Relay.vacuum (Y ⊕ (Y ⊕ Y))) =
        Slots.scale ^ Fintype.card Y •
          ∑ z : Y → Bool, tensor (basis z) (tensor (basis z) (basis z)) := by
    rw [run_append, vacuum_sum, parallel_run, run_nil, run_singleton]
    funext x
    have xsplit : x = Sum.elim (x ∘ Sum.inl) (Sum.elim (fun y => x (.inr (.inl y)))
        (fun y => x (.inr (.inr y)))) := by
      funext j; rcases j with y | (y | y) <;> rfl
    conv_lhs => rw [xsplit, fanoutLinkLayer_action]
    rw [tensor, Sum.elim_comp_inl, Sum.elim_comp_inr, allHLayer_vacuum, vacuum_sum]
    simp only [tensor, Sum.elim_comp_inl, Sum.elim_comp_inr, Relay.vacuum, basis, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, Function.comp_apply]
    have t1 : (fun y => xor (x (.inr (.inl y))) (x (.inl y))) = (fun _ => false) ↔
        (fun y => x (.inr (.inl y))) = x ∘ Sum.inl := by simp [funext_iff]
    have t2 : (fun y => xor (x (.inr (.inr y))) (x (.inl y))) = (fun _ => false) ↔
        (fun y => x (.inr (.inr y))) = x ∘ Sum.inl := by simp [funext_iff]
    simp only [t1, t2]
    congr 1
    symm
    rw [Finset.sum_eq_single (x ∘ Sum.inl)]
    · simp [Function.comp_def]
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  rw [prepLink, run_append, ghz_eq, ← linearRun_apply, map_smul, map_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, linearRun_apply, parallel_run,
    run_nil, tensor, Sum.elim_comp_inl, Sum.elim_comp_inr, basis]
  rw [Finset.sum_eq_single p]
  · by_cases hqp : q = p <;> simp [hqp]
  · intro z _ hz; simp [Ne.symm hz]
  · simp

/-- Arbitrary diagonal sign unitary `|x⟩ ↦ (-1)^(f x) |x⟩`. -/
def diagOp {W : Type} (f : (W → Bool) → Bool) (φ : Ket W) : Ket W :=
  fun x => Slots.phase (f x) * φ x

/-- Apply a diagonal sign unitary on the `pre` component of `(data ⊕ port) ⊕ (pre ⊕ post)`. -/
def diagOnPre (f : (Y → Bool) → Bool) (φ : Ket ((Y ⊕ Y) ⊕ (Y ⊕ Y))) :
    Ket ((Y ⊕ Y) ⊕ (Y ⊕ Y)) :=
  fun u => Slots.phase (f (fun y => u (.inr (.inl y)))) * φ u

/-- Exact 3-party Clifford link-hop identity:
starting from `tensor ψ (run (prepLink K) vacuum)` on `data ⊕ (port ⊕ (pre ⊕ post))`,
running Bell measurement on `data ⊕ port`, an arbitrary diagonal unitary `diagOp f` on `pre`,
and `H` on `pre`, on branch `(data = β, port = α, pre = e)` the remaining ket on `post` is
`(scale ^ (3 * card Y) * charY β α) • run K (diagOp f (pauliXZ α (β ⊕ e) ψ))`. -/
theorem clifford_hop_exact (K : Program Y) (f : (Y → Bool) → Bool) (ψ : Ket Y)
    (α β e r : Y → Bool) :
    let init := relabel (Equiv.sumAssoc Y Y (Y ⊕ Y)).symm
      (tensor ψ (run (prepLink K) (Relay.vacuum (Y ⊕ (Y ⊕ Y)))))
    let afterBell := run (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y))) init
    let afterDiag := diagOnPre f afterBell
    let afterErase := run (parallel ([] : Program (Y ⊕ Y))
      (parallel [allHLayer Y] ([] : Program Y))) afterDiag
    afterErase (Sum.elim (Sum.elim β α) (Sum.elim e r)) =
      Slots.scale ^ (3 * Fintype.card Y) * charY β α *
        run K (diagOp f (pauliXZ α (fun y => xor (β y) (e y)) ψ)) r := by
  intro init afterBell afterDiag afterErase
  have erase_eval :
      afterErase (Sum.elim (Sum.elim β α) (Sum.elim e r)) =
        Slots.scale ^ Fintype.card Y *
          ∑ q : Y → Bool, charY e q * afterDiag (Sum.elim (Sum.elim β α) (Sum.elim q r)) := by
    have span : afterDiag = ∑ u : Y ⊕ Y → Bool, tensor (basis u)
        (fun w => afterDiag (Sum.elim u w)) := by
      funext v
      have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext j; cases j <;> rfl
      simp [Finset.sum_apply, tensor, basis, ite_mul, hrec]
    dsimp only [afterErase]
    conv_lhs => rw [← linearRun_apply, span, map_sum]
    simp only [Finset.sum_apply, linearRun_apply, parallel_run, run_nil, tensor,
      Sum.elim_comp_inl, Sum.elim_comp_inr, basis]
    rw [Finset.sum_eq_single (Sum.elim β α)]
    · simp only [ite_true, one_mul]
      let slice : Ket (Y ⊕ Y) := fun w => afterDiag (Sum.elim (Sum.elim β α) w)
      have span₂ : slice = ∑ z : Y → Bool, tensor (Spectator.slice slice z) (basis z) := by
        funext v
        have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext j; cases j <;> rfl
        simp [Finset.sum_apply, tensor, basis, Spectator.slice, mul_ite, hrec]
      change run (parallel [allHLayer Y] ([] : Program Y)) slice (Sum.elim e r) = _
      conv_lhs => rw [← linearRun_apply, span₂, map_sum]
      simp only [Finset.sum_apply, linearRun_apply, parallel_run, run_nil, tensor,
        Sum.elim_comp_inl, Sum.elim_comp_inr, basis]
      rw [Finset.sum_eq_single r]
      · simp only [ite_true, mul_one, allHLayer_action]
        rfl
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  rw [erase_eval]
  have bell_eval (q : Y → Bool) :
      afterDiag (Sum.elim (Sum.elim β α) (Sum.elim q r)) =
        Slots.phase (f q) * (Slots.scale ^ (2 * Fintype.card Y) *
          charY β (fun y => xor (q y) (α y)) *
          ψ (fun y => xor (q y) (α y)) * run K (basis q) r) := by
    dsimp only [afterDiag, diagOnPre, afterBell]
    congr 1
    rw [bellMeasure_action]
    have hsum : (∑ d : Y → Bool, charY β d *
        init (Sum.elim (Sum.elim d (fun y => xor (α y) (d y))) (Sum.elim q r))) =
        charY β (fun y => xor (q y) (α y)) *
          (ψ (fun y => xor (q y) (α y)) * (Slots.scale ^ Fintype.card Y * run K (basis q) r)) := by
      rw [Finset.sum_eq_single (fun y => xor (q y) (α y))]
      · have hcancel : (fun y => xor (α y) (xor (q y) (α y))) = q := by
          funext y; cases α y <;> cases q y <;> rfl
        dsimp only [init]
        rw [relabel_sumAssoc_tensor, hcancel, prepLink_state, ite_eq_left rfl]
      · intro d _ hd
        have hne : q ≠ (fun y => xor (α y) (d y)) := by
          intro heq
          apply hd
          funext y
          have hy := congrFun heq y
          rw [hy]; cases α y <;> cases d y <;> rfl
        dsimp only [init]
        rw [relabel_sumAssoc_tensor, prepLink_state, ite_eq_right hne, mul_zero, mul_zero]
      · simp
    rw [hsum, two_mul, pow_add]
    ring
  have expand : diagOp f (pauliXZ α (fun y => xor (β y) (e y)) ψ) =
      ∑ q : Y → Bool, (diagOp f (pauliXZ α (fun y => xor (β y) (e y)) ψ) q) • basis q := by
    funext z; simp [basis, Finset.sum_apply, mul_ite]
  conv_rhs =>
    rw [← linearRun_apply, expand, map_sum]
    simp only [Finset.sum_apply, map_smul, linearRun_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [bell_eval q, charY_xor_right β q α, diagOp, pauliXZ, charY_xor_left β e q]
  rw [show 3 * Fintype.card Y = Fintype.card Y + 2 * Fintype.card Y by omega, pow_add]
  ring

/-- Corollary: commuting `diagOp f` across `pauliXZ α (β ⊕ e)` shifts `f` by `α`. -/
theorem clifford_hop_exact_shifted (K : Program Y) (f : (Y → Bool) → Bool) (ψ : Ket Y)
    (α β e r : Y → Bool) :
    let init := relabel (Equiv.sumAssoc Y Y (Y ⊕ Y)).symm
      (tensor ψ (run (prepLink K) (Relay.vacuum (Y ⊕ (Y ⊕ Y)))))
    let afterBell := run (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y))) init
    let afterDiag := diagOnPre f afterBell
    let afterErase := run (parallel ([] : Program (Y ⊕ Y))
      (parallel [allHLayer Y] ([] : Program Y))) afterDiag
    afterErase (Sum.elim (Sum.elim β α) (Sum.elim e r)) =
      Slots.scale ^ (3 * Fintype.card Y) * charY β α *
        run K (pauliXZ α (fun y => xor (β y) (e y))
          (diagOp (fun x => f (fun y => xor (x y) (α y))) ψ)) r := by
  intro init afterBell afterDiag afterErase
  have heq : diagOp f (pauliXZ α (fun y => xor (β y) (e y)) ψ) =
      pauliXZ α (fun y => xor (β y) (e y)) (diagOp (fun x => f (fun y => xor (x y) (α y))) ψ) := by
    funext q
    have hq : (fun y => xor (xor (q y) (α y)) (α y)) = q := by funext y; simp
    simp only [diagOp, pauliXZ, hq]
    ring
  rw [← heq]
  exact clifford_hop_exact K f ψ α β e r

/-- Corollary when the diagonal unitary `D₁` acts on `data` before Bell measurement
(with `f = fun _ => false` on `pre`). -/
theorem clifford_hop_data_diag (K : Program Y) (f : (Y → Bool) → Bool) (ψ : Ket Y)
    (α β e r : Y → Bool) :
    let init := relabel (Equiv.sumAssoc Y Y (Y ⊕ Y)).symm
      (tensor (diagOp f ψ) (run (prepLink K) (Relay.vacuum (Y ⊕ (Y ⊕ Y)))))
    let afterBell := run (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y))) init
    let afterErase := run (parallel ([] : Program (Y ⊕ Y))
      (parallel [allHLayer Y] ([] : Program Y))) afterBell
    afterErase (Sum.elim (Sum.elim β α) (Sum.elim e r)) =
      Slots.scale ^ (3 * Fintype.card Y) * charY β α *
        run K (pauliXZ α (fun y => xor (β y) (e y)) (diagOp f ψ)) r := by
  have h := clifford_hop_exact K (fun _ => false) (diagOp f ψ) α β e r
  have hpre : diagOnPre (fun _ : Y → Bool => false) = id := by
    funext φ u; simp [diagOnPre, Slots.phase]
  have hid : diagOp (fun _ : Y → Bool => false) = id := by
    funext φ u; simp [diagOp, Slots.phase]
  simpa [hpre, hid] using h

end CliffordHop

/-! ## 2. Local Pauli conjugation past any Clifford (`PauliTable`) -/

section PauliTableSection

/-- Single-bit indicator vector on `Y`. -/
def singleBit {Y : Type} [DecidableEq Y] (y : Y) : Y → Bool :=
  fun z => decide (z = y)

/-- Binary matrix-vector multiplication `(M * v) y = M y · v`. -/
def lin {Y : Type} [Fintype Y] [DecidableEq Y] (M : Y → Y → Bool) (a : Y → Bool) : Y → Bool :=
  fun y => bitDot (M y) a

theorem lin_xor {Y : Type} [Fintype Y] [DecidableEq Y] (M : Y → Y → Bool) (a b : Y → Bool) :
    lin M (fun y => xor (a y) (b y)) = fun y => xor (lin M a y) (lin M b y) := by
  funext y
  exact bitDot_xor_right (M y) a b

theorem lin_zero {Y : Type} [Fintype Y] [DecidableEq Y] (M : Y → Y → Bool) :
    lin M (fun _ => false) = fun _ => false := by
  funext y
  exact bitDot_zero_right (M y)

theorem bitDot_single_right {Y : Type} [Fintype Y] [DecidableEq Y] (a : Y → Bool) (y : Y) :
    bitDot a (singleBit y) = a y :=
  phase_inj <| by
    rw [phase_bitDot, charY, Finset.prod_eq_single y]
    · simp [singleBit]
    · intro z _ hz; simp [singleBit, hz, Slots.phase]
    · simp

theorem bitDot_single_left {Y : Type} [Fintype Y] [DecidableEq Y] (y : Y) (b : Y → Bool) :
    bitDot (singleBit y) b = b y := by
  rw [bitDot_comm, bitDot_single_right]

/-- Binary matrix multiplication over `Y`. -/
def matMul {Y : Type} [Fintype Y] [DecidableEq Y] (M₂ M₁ : Y → Y → Bool) : Y → Y → Bool :=
  fun y z => bitDot (M₂ y) (fun w => M₁ w z)

/-- Binary identity matrix on `Y`. -/
def matId {Y : Type} [DecidableEq Y] : Y → Y → Bool :=
  fun y z => decide (y = z)

/-- Binary zero matrix on `Y`. -/
def matZero {Y : Type} : Y → Y → Bool :=
  fun _ _ => false

theorem lin_id {Y : Type} [Fintype Y] [DecidableEq Y] (a : Y → Bool) :
    lin (matId (Y := Y)) a = a := by
  funext y
  have heq : matId y = singleBit y := by funext z; simp [matId, singleBit, eq_comm]
  rw [lin, heq, bitDot_single_left]

theorem lin_zeroMat {Y : Type} [Fintype Y] [DecidableEq Y] (a : Y → Bool) :
    lin (matZero (Y := Y)) a = fun _ => false := by
  funext y
  exact bitDot_zero_left a

private theorem bitDot_lin {Y : Type} [Fintype Y] [DecidableEq Y]
    (u : Y → Bool) (M : Y → Y → Bool) (a : Y → Bool) :
    bitDot u (lin M a) = bitDot (fun z => bitDot u (fun w => M w z)) a :=
  phase_inj <| by
    rw [phase_bitDot, phase_bitDot, charY, charY]
    have lhs_expand (w : Y) : Slots.phase (u w && lin M a w) =
        ∏ z : Y, Slots.phase (u w && M w z && a z) := by
      cases hu : u w
      · simp [Slots.phase]
      · simp only [Bool.true_and, lin, phase_bitDot, charY]
    have rhs_expand (z : Y) : Slots.phase (bitDot u (fun w => M w z) && a z) =
        ∏ w : Y, Slots.phase (u w && M w z && a z) := by
      cases ha : a z
      · simp [Slots.phase]
      · simp only [Bool.and_true, phase_bitDot, charY]
    simp_rw [lhs_expand, rhs_expand]
    exact Finset.prod_comm

theorem lin_matMul {Y : Type} [Fintype Y] [DecidableEq Y]
    (M₂ M₁ : Y → Y → Bool) (a : Y → Bool) :
    lin M₂ (lin M₁ a) = lin (matMul M₂ M₁) a := by
  funext y
  exact bitDot_lin (M₂ y) M₁ a

def quadHalfList {Y : Type} [Fintype Y] [DecidableEq Y]
    (M₁ M₂ : Y → Y → Bool) (a : Y → Bool) : List Y → Bool
  | [] => false
  | y :: ys =>
    xor (quadHalfList M₁ M₂ a ys)
      (ys.foldr (fun z acc => xor (a y && a z && bitDot (lin M₂ (singleBit z)) (lin M₁ (singleBit y))) acc) false)

/-- Explicit strictly upper-triangular quadratic form `∑_{i < j} a_i a_j (M₂ e_j · M₁ e_i)`. -/
def quadHalf {Y : Type} [Fintype Y] [DecidableEq Y]
    (M₁ M₂ : Y → Y → Bool) (a : Y → Bool) : Bool :=
  quadHalfList M₁ M₂ a Finset.univ.toList

/-- Explicit quadratic sign function (degree ≤ 2 in `(a, b)`) determined solely by
`(A, B, U, V, sZ, sX)`. -/
def signFn {Y : Type} [Fintype Y] [DecidableEq Y]
    (A B U V : Y → Y → Bool) (sZ sX : Y → Bool) (a b : Y → Bool) : Bool :=
  xor (xor (bitDot sX a) (quadHalf U V a))
    (xor (xor (bitDot sZ b) (quadHalf A B b))
      (xor (bitDot (lin B b) (lin U a)) (bitDot b a)))

def quadHalfPolyList {Y : Type} [Fintype Y] [DecidableEq Y]
    (emb : Y → Y ⊕ Y) (M₁ M₂ : Y → Y → Bool) : List Y → Bank.Poly (Y ⊕ Y)
  | [] => []
  | y :: ys =>
    quadHalfPolyList emb M₁ M₂ ys ++
      ys.flatMap fun z =>
        if bitDot (lin M₂ (singleBit z)) (lin M₁ (singleBit y)) then [[emb y, emb z]] else []

private theorem quadHalfPolyList_degree {Y : Type} [Fintype Y] [DecidableEq Y]
    (emb : Y → Y ⊕ Y) (M₁ M₂ : Y → Y → Bool) (ls : List Y) :
    Bank.degreeLE (quadHalfPolyList emb M₁ M₂ ls) 2 := by
  induction ls with
  | nil => simp [quadHalfPolyList, Bank.degreeLE]
  | cons y ys ih =>
    apply Bank.degree_add ih
    intro t ht
    obtain ⟨z, _, hz⟩ := List.mem_flatMap.mp ht
    split at hz
    · obtain rfl := List.mem_singleton.mp hz; simp
    · cases hz

private theorem quadHalfPolyList_eval {Y : Type} [Fintype Y] [DecidableEq Y]
    (emb : Y → Y ⊕ Y) (M₁ M₂ : Y → Y → Bool) (v : Y ⊕ Y → Bool) (ls : List Y) :
    Bank.eval (quadHalfPolyList emb M₁ M₂ ls) v = quadHalfList M₁ M₂ (v ∘ emb) ls := by
  induction ls with
  | nil => rfl
  | cons y ys ih =>
    rw [quadHalfPolyList, Bank.eval_add, ih, quadHalfList]
    congr 1
    clear ih
    induction ys with
    | nil => rfl
    | cons z zs ihz =>
      rw [List.flatMap_cons, Bank.eval_add, List.foldr_cons, ihz]
      congr 1
      cases hc : bitDot (lin M₂ (singleBit z)) (lin M₁ (singleBit y)) <;>
        simp [Bank.eval, Function.comp_apply]

def linPoly {Y : Type} [Fintype Y] [DecidableEq Y]
    (emb : Y → Y ⊕ Y) (s : Y → Bool) : Bank.Poly (Y ⊕ Y) :=
  Finset.univ.toList.flatMap fun y => if s y then [[emb y]] else []

private theorem linPoly_degree {Y : Type} [Fintype Y] [DecidableEq Y]
    (emb : Y → Y ⊕ Y) (s : Y → Bool) : Bank.degreeLE (linPoly emb s) 2 := by
  intro t ht
  obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp ht
  split at hy
  · obtain rfl := List.mem_singleton.mp hy; simp
  · cases hy

private theorem linPoly_eval {Y : Type} [Fintype Y] [DecidableEq Y]
    (emb : Y → Y ⊕ Y) (s : Y → Bool) (v : Y ⊕ Y → Bool) :
    Bank.eval (linPoly emb s) v = bitDot s (v ∘ emb) := by
  have go (ls : List Y) :
      Bank.eval (ls.flatMap fun y => if s y then [[emb y]] else []) v =
        ls.foldr (fun y acc => xor (s y && v (emb y)) acc) false := by
    induction ls with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons, Bank.eval_add, List.foldr_cons, ih]
      cases hs : s y <;> simp [Bank.eval]
  exact go Finset.univ.toList

def bilPoly {Y : Type} [Fintype Y] [DecidableEq Y]
    (B U : Y → Y → Bool) : Bank.Poly (Y ⊕ Y) :=
  Finset.univ.toList.flatMap fun y =>
    Finset.univ.toList.flatMap fun z =>
      if bitDot (fun w => B w y) (fun w => U w z) then [[.inr y, .inl z]] else []

private theorem bilPoly_degree {Y : Type} [Fintype Y] [DecidableEq Y]
    (B U : Y → Y → Bool) : Bank.degreeLE (bilPoly B U) 2 := by
  intro t ht
  obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp ht
  obtain ⟨z, _, hz⟩ := List.mem_flatMap.mp hy
  split at hz
  · obtain rfl := List.mem_singleton.mp hz; simp
  · cases hz

private theorem bilPoly_eval {Y : Type} [Fintype Y] [DecidableEq Y]
    (B U : Y → Y → Bool) (a b : Y → Bool) :
    Bank.eval (bilPoly B U) (Sum.elim a b) = bitDot (lin B b) (lin U a) := by
  have inner (y : Y) (ls : List Y) :
      Bank.eval (ls.flatMap fun z =>
          if bitDot (fun w => B w y) (fun w => U w z) then [[.inr y, .inl z]] else [])
          (Sum.elim a b) =
        (b y && ls.foldr (fun z acc => xor (bitDot (fun w => B w y) (fun w => U w z) && a z) acc) false) := by
    induction ls with
    | nil => simp [Bank.eval]
    | cons z zs ih =>
      rw [List.flatMap_cons, Bank.eval_add, List.foldr_cons, ih]
      cases hc : bitDot (fun w => B w y) (fun w => U w z) <;>
        cases hb : b y <;> cases ha : a z <;> simp [Bank.eval, hb, ha]
  have outer (ls : List Y) :
      Bank.eval (ls.flatMap fun y =>
          Finset.univ.toList.flatMap fun z =>
            if bitDot (fun w => B w y) (fun w => U w z) then [[.inr y, .inl z]] else [])
          (Sum.elim a b) =
        ls.foldr (fun y acc => xor (b y && bitDot (fun z => bitDot (fun w => B w y) (fun w => U w z)) a) acc) false := by
    induction ls with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons, Bank.eval_add, List.foldr_cons, ih, inner]
      rfl
  rw [bilPoly, outer]
  change bitDot b (fun y => bitDot (fun z => bitDot (fun w => B w y) (fun w => U w z)) a) =
    bitDot (lin B b) (lin U a)
  rw [bitDot_comm (lin B b) (lin U a), bitDot_lin (lin U a) B b, bitDot_comm]
  congr 1
  funext y
  rw [bitDot_comm (lin U a) (fun w => B w y), bitDot_lin (fun w => B w y) U a]

def dotPoly (Y : Type) [Fintype Y] [DecidableEq Y] : Bank.Poly (Y ⊕ Y) :=
  Finset.univ.toList.map fun y => [.inr y, .inl y]

private theorem dotPoly_degree (Y : Type) [Fintype Y] [DecidableEq Y] :
    Bank.degreeLE (dotPoly Y) 2 := by
  intro t ht
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp ht
  simp

private theorem dotPoly_eval {Y : Type} [Fintype Y] [DecidableEq Y] (a b : Y → Bool) :
    Bank.eval (dotPoly Y) (Sum.elim a b) = bitDot b a := by
  have go (ls : List Y) :
      Bank.eval (ls.map fun y => [.inr y, .inl y]) (Sum.elim a b) =
        ls.foldr (fun y acc => xor (b y && a y) acc) false := by
    induction ls with
    | nil => rfl
    | cons y ys ih =>
      change xor (List.all [.inr y, .inl y] (Sum.elim a b))
        (Bank.eval (ys.map fun z => [.inr z, .inl z]) (Sum.elim a b)) = _
      rw [ih]
      simp
  exact go Finset.univ.toList

/-- Explicit degree-≤-2 Boolean polynomial on `Y ⊕ Y` realizing `signFn`. -/
def signPoly {Y : Type} [Fintype Y] [DecidableEq Y]
    (A B U V : Y → Y → Bool) (sZ sX : Y → Bool) : Bank.Poly (Y ⊕ Y) :=
  (linPoly Sum.inl sX ++ quadHalfPolyList Sum.inl U V Finset.univ.toList) ++
    ((linPoly Sum.inr sZ ++ quadHalfPolyList Sum.inr A B Finset.univ.toList) ++
      (bilPoly B U ++ dotPoly Y))

theorem signPoly_degree {Y : Type} [Fintype Y] [DecidableEq Y]
    (A B U V : Y → Y → Bool) (sZ sX : Y → Bool) :
    Bank.degreeLE (signPoly A B U V sZ sX) 2 :=
  Bank.degree_add
    (Bank.degree_add (linPoly_degree Sum.inl sX) (quadHalfPolyList_degree Sum.inl U V _))
    (Bank.degree_add
      (Bank.degree_add (linPoly_degree Sum.inr sZ) (quadHalfPolyList_degree Sum.inr A B _))
      (Bank.degree_add (bilPoly_degree B U) (dotPoly_degree Y)))

theorem signPoly_eval {Y : Type} [Fintype Y] [DecidableEq Y]
    (A B U V : Y → Y → Bool) (sZ sX : Y → Bool) (a b : Y → Bool) :
    Bank.eval (signPoly A B U V sZ sX) (Sum.elim a b) = signFn A B U V sZ sX a b := by
  simp only [signPoly, Bank.eval_add, linPoly_eval, quadHalfPolyList_eval, bilPoly_eval,
    dotPoly_eval, signFn, quadHalf]
  rfl

/-- Local Pauli conjugation table for a Clifford program `K` on `Y`.
The sign function `signFn A B U V sZ sX` is an explicit degree-≤-2 polynomial
determined solely by the matrices `A, B, U, V` and generator sign vectors `sZ, sX`. -/
structure PauliTable (Y : Type) [Fintype Y] [DecidableEq Y] (K : Program Y) where
  A : Y → Y → Bool
  B : Y → Y → Bool
  U : Y → Y → Bool
  V : Y → Y → Bool
  sZ : Y → Bool
  sX : Y → Bool
  conj : ∀ (a b : Y → Bool) (ψ : Ket Y),
    run K (pauliXZ a b ψ) =
      Slots.phase (signFn A B U V sZ sX a b) •
        pauliXZ (fun y => xor (lin U a y) (lin A b y))
          (fun y => xor (lin V a y) (lin B b y)) (run K ψ)

/-- Exposed Pauli conjugation theorem for any `PauliTable`. -/
theorem pauli_conj_clifford {Y : Type} [Fintype Y] [DecidableEq Y] {K : Program Y}
    (t : PauliTable Y K) (a b : Y → Bool) (ψ : Ket Y) :
    run K (pauliXZ a b ψ) =
      Slots.phase (signFn t.A t.B t.U t.V t.sZ t.sX a b) •
        pauliXZ (fun y => xor (lin t.U a y) (lin t.A b y))
          (fun y => xor (lin t.V a y) (lin t.B b y)) (run K ψ) :=
  t.conj a b ψ

private theorem exists_nonzero_of_pauliXZ {Y : Type} [Fintype Y] [DecidableEq Y]
    (K : Program Y) (a b : Y → Bool) :
    ∃ x : Y → Bool, pauliXZ a b (run K (Relay.vacuum Y)) x ≠ 0 := by
  have hm : mass (run K (Relay.vacuum Y)) = 1 := by
    rw [mass_run, Relay.vacuum, mass_basis]
  have hne : ∃ z : Y → Bool, run K (Relay.vacuum Y) z ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : mass (run K (Relay.vacuum Y)) = 0 := by
      unfold mass
      exact Finset.sum_eq_zero fun z _ => by simp [hall z]
    linarith
  obtain ⟨z, hz⟩ := hne
  refine ⟨fun y => xor (z y) (a y), ?_⟩
  have hcancel : (fun y => xor (xor (z y) (a y)) (a y)) = z := by funext y; simp
  simp only [pauliXZ, hcancel]
  have hchar_ne : charY b (fun y => xor (z y) (a y)) ≠ 0 := by
    intro h0
    have h1 := charY_self_mul b (fun y => xor (z y) (a y))
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_ne_zero hchar_ne hz

/-- Any real Clifford conjugation law with an arbitrary Boolean sign function `g`
automatically satisfies `g = signFn A B U V sZ sX` for `sX y = g (singleBit y) 0`
and `sZ y = g 0 (singleBit y)`. -/
def PauliTable.ofConj {Y : Type} [Fintype Y] [DecidableEq Y] {K : Program Y}
    (A B U V : Y → Y → Bool) (g : (Y → Bool) → (Y → Bool) → Bool)
    (hg : ∀ (a b : Y → Bool) (ψ : Ket Y),
      run K (pauliXZ a b ψ) =
        Slots.phase (g a b) •
          pauliXZ (fun y => xor (lin U a y) (lin A b y))
            (fun y => xor (lin V a y) (lin B b y)) (run K ψ)) :
    PauliTable Y K where
  A := A
  B := B
  U := U
  V := V
  sZ y := g (fun _ => false) (singleBit y)
  sX y := g (singleBit y) (fun _ => false)
  conj a b ψ := by
    have cocycle (a₁ b₁ a₂ b₂ : Y → Bool) :
        g (fun y => xor (a₁ y) (a₂ y)) (fun y => xor (b₁ y) (b₂ y)) =
          xor (xor (g a₁ b₁) (g a₂ b₂))
            (xor (bitDot (fun y => xor (lin V a₂ y) (lin B b₂ y))
                (fun y => xor (lin U a₁ y) (lin A b₁ y)))
              (bitDot b₂ a₁)) := by
      let φ := Relay.vacuum Y
      have h1 := congrArg (run K) (pauliXZ_comp a₁ b₁ a₂ b₂ φ)
      conv at h1 => rhs; rw [← linearRun_apply, map_smul, linearRun_apply]
      rw [hg a₁ b₁ (pauliXZ a₂ b₂ φ), hg a₂ b₂ φ] at h1
      have hpauli_smul (u v : Y → Bool) (c : ℂ) (χ : Ket Y) :
          pauliXZ u v (c • χ) = c • pauliXZ u v χ := by
        funext x; simp [pauliXZ, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      rw [hpauli_smul, smul_smul, pauliXZ_comp, smul_smul] at h1
      rw [hg (fun y => xor (a₁ y) (a₂ y)) (fun y => xor (b₁ y) (b₂ y)) φ, smul_smul] at h1
      have hu : (fun y => xor (xor (lin U a₁ y) (lin A b₁ y)) (xor (lin U a₂ y) (lin A b₂ y))) =
          (fun y => xor (lin U (fun z => xor (a₁ z) (a₂ z)) y)
            (lin A (fun z => xor (b₁ z) (b₂ z)) y)) := by
        funext y
        simp only [lin_xor, Bool.xor_assoc, Bool.xor_left_comm]
      have hv : (fun y => xor (xor (lin V a₁ y) (lin B b₁ y)) (xor (lin V a₂ y) (lin B b₂ y))) =
          (fun y => xor (lin V (fun z => xor (a₁ z) (a₂ z)) y)
            (lin B (fun z => xor (b₁ z) (b₂ z)) y)) := by
        funext y
        simp only [lin_xor, Bool.xor_assoc, Bool.xor_left_comm]
      rw [hu, hv] at h1
      obtain ⟨x, hx⟩ := exists_nonzero_of_pauliXZ K
        (fun y => xor (lin U (fun z => xor (a₁ z) (a₂ z)) y) (lin A (fun z => xor (b₁ z) (b₂ z)) y))
        (fun y => xor (lin V (fun z => xor (a₁ z) (a₂ z)) y) (lin B (fun z => xor (b₁ z) (b₂ z)) y))
      have hev := congrFun h1 x
      simp only [Pi.smul_apply, smul_eq_mul] at hev
      have hscalar := mul_right_cancel₀ hx hev
      have hphase : Slots.phase (g (fun y => xor (a₁ y) (a₂ y)) (fun y => xor (b₁ y) (b₂ y))) =
          Slots.phase (xor (xor (g a₁ b₁) (g a₂ b₂))
            (xor (bitDot (fun y => xor (lin V a₂ y) (lin B b₂ y))
                (fun y => xor (lin U a₁ y) (lin A b₁ y)))
              (bitDot b₂ a₁))) := by
        have hmul := congrArg (charY b₂ a₁ * ·) hscalar.symm
        rw [← mul_assoc, charY_self_mul, one_mul] at hmul
        rw [hmul, phase_xor, phase_xor, phase_xor, phase_bitDot, phase_bitDot]
        ring
      exact phase_inj hphase
    have g_zero : g (fun _ => false) (fun _ => false) = false := by
      have h0 := cocycle (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
      simp only [Bool.xor_false, lin_zero, bitDot_zero_left] at h0
      cases hval : g (fun _ => false) (fun _ => false) <;> simp_all
    let restrict (ls : List Y) (w : Y → Bool) : Y → Bool := fun y => decide (y ∈ ls) && w y
    have bitDot_restrict (M₁ M₂ : Y → Y → Bool) (w : Y → Bool) (y : Y) (ls : List Y) (nd : ls.Nodup) :
        bitDot (lin M₂ (restrict ls w)) (lin M₁ (singleBit y)) =
          ls.foldr (fun z acc => xor (w z && bitDot (lin M₂ (singleBit z)) (lin M₁ (singleBit y))) acc) false := by
      induction ls with
      | nil =>
        have hr : restrict [] w = fun _ => false := by funext z; simp [restrict]
        rw [hr, lin_zero, bitDot_zero_left]; rfl
      | cons z zs ih =>
        have hsplit : restrict (z :: zs) w =
            fun u => xor (if w z then singleBit z u else false) (restrict zs w u) := by
          funext u
          by_cases hu : u = z
          · subst hu
            simp [restrict, singleBit, (List.nodup_cons.mp nd).1]
          · simp [restrict, singleBit, hu]
        rw [hsplit, lin_xor, bitDot_xor_left, ih nd.of_cons, List.foldr_cons]
        congr 1
        cases hw : w z
        · simp [lin_zero, bitDot_zero_left]
        · simp
    have eval_X (ls : List Y) (nd : ls.Nodup) (w : Y → Bool) :
        g (restrict ls w) (fun _ => false) =
          xor (ls.foldr (fun y acc => xor (g (singleBit y) (fun _ => false) && w y) acc) false)
            (quadHalfList U V w ls) := by
      induction ls with
      | nil =>
        have hr : restrict [] w = fun _ => false := by funext z; simp [restrict]
        rw [hr, g_zero]; rfl
      | cons y ys ih =>
        have hsplit : restrict (y :: ys) w =
            fun u => xor ((if w y then singleBit y else fun _ => false) u) (restrict ys w u) := by
          funext u
          by_cases hu : u = y
          · subst hu
            cases hw : w u <;> simp [restrict, singleBit, hw, (List.nodup_cons.mp nd).1]
          · cases w y <;> simp [restrict, singleBit, hu]
        have hstep := cocycle (if w y then singleBit y else fun _ => false) (fun _ => false)
          (restrict ys w) (fun _ => false)
        have hstep' : g (restrict (y :: ys) w) (fun _ => false) =
            xor (xor (g (if w y then singleBit y else fun _ => false) (fun _ => false))
                (g (restrict ys w) (fun _ => false)))
              (bitDot (lin V (restrict ys w))
                (lin U (if w y then singleBit y else fun _ => false))) := by
          simpa only [← hsplit, Bool.xor_false, lin_zero, bitDot_zero_left] using hstep
        rw [hstep', ih nd.of_cons, List.foldr_cons, quadHalfList]
        cases hw : w y
        · simp [g_zero, lin_zero, bitDot_zero_right]
        · simp only [ite_true, Bool.and_true, Bool.true_and,
            bitDot_restrict U V w y ys nd.of_cons]
          simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
    have eval_Z (ls : List Y) (nd : ls.Nodup) (w : Y → Bool) :
        g (fun _ => false) (restrict ls w) =
          xor (ls.foldr (fun y acc => xor (g (fun _ => false) (singleBit y) && w y) acc) false)
            (quadHalfList A B w ls) := by
      induction ls with
      | nil =>
        have hr : restrict [] w = fun _ => false := by funext z; simp [restrict]
        rw [hr, g_zero]; rfl
      | cons y ys ih =>
        have hsplit : restrict (y :: ys) w =
            fun u => xor ((if w y then singleBit y else fun _ => false) u) (restrict ys w u) := by
          funext u
          by_cases hu : u = y
          · subst hu
            cases hw : w u <;> simp [restrict, singleBit, hw, (List.nodup_cons.mp nd).1]
          · cases w y <;> simp [restrict, singleBit, hu]
        have hstep := cocycle (fun _ => false) (if w y then singleBit y else fun _ => false)
          (fun _ => false) (restrict ys w)
        have hstep' : g (fun _ => false) (restrict (y :: ys) w) =
            xor (xor (g (fun _ => false) (if w y then singleBit y else fun _ => false))
                (g (fun _ => false) (restrict ys w)))
              (bitDot (lin B (restrict ys w))
                (lin A (if w y then singleBit y else fun _ => false))) := by
          simpa only [← hsplit, Bool.xor_false, Bool.false_xor, lin_zero, bitDot_zero_right] using hstep
        rw [hstep', ih nd.of_cons, List.foldr_cons, quadHalfList]
        cases hw : w y
        · simp [g_zero, lin_zero, bitDot_zero_right]
        · simp only [ite_true, Bool.and_true, Bool.true_and,
            bitDot_restrict A B w y ys nd.of_cons]
          simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
    have hfull (w : Y → Bool) : restrict Finset.univ.toList w = w := by
      funext y; simp [restrict]
    have hg_eq : g a b = signFn A B U V
        (fun y => g (fun _ => false) (singleBit y)) (fun y => g (singleBit y) (fun _ => false)) a b := by
      have hsplit := cocycle a (fun _ => false) (fun _ => false) b
      simp only [Bool.xor_false, Bool.false_xor, lin_zero] at hsplit
      rw [hsplit]
      have hX := eval_X Finset.univ.toList (Finset.nodup_toList _) a
      have hZ := eval_Z Finset.univ.toList (Finset.nodup_toList _) b
      rw [hfull] at hX hZ
      rw [hX, hZ]
      unfold signFn quadHalf bitDot
      simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
    rw [← hg_eq]
    exact hg a b ψ

/-- `PauliTable` for the empty (identity) program `[]`. -/
def PauliTable.nil (Y : Type) [Fintype Y] [DecidableEq Y] : PauliTable Y [] :=
  PauliTable.ofConj matZero matId matId matZero (fun _ _ => false) fun a b ψ => by
    simp [Slots.phase, lin_id, lin_zeroMat]

/-- `PauliTable` for the parallel Hadamard layer `[allHLayer Y]`. -/
def PauliTable.allH (Y : Type) [Fintype Y] [DecidableEq Y] : PauliTable Y [allHLayer Y] :=
  PauliTable.ofConj matId matZero matZero matId (fun a b => bitDot a b) fun a b ψ => by
    simp only [lin_id, lin_zeroMat, Bool.xor_false, Bool.false_xor, phase_bitDot]
    funext y
    simp only [allHLayer_action, pauliXZ, Pi.smul_apply, smul_eq_mul]
    let shift_equiv : (Y → Bool) ≃ (Y → Bool) :=
      ⟨fun x z => xor (x z) (a z), fun x z => xor (x z) (a z),
        fun x => by funext z; simp, fun x => by funext z; simp⟩
    rw [← Equiv.sum_comp shift_equiv]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hx : (fun z => xor (shift_equiv x z) (a z)) = x := by
      funext z; simp [shift_equiv]
    rw [hx]
    have h1 : charY y (shift_equiv x) = charY y x * charY y a := charY_xor_right y x a
    have h2 : charY b (shift_equiv x) = charY b x * charY b a := charY_xor_right b x a
    have h3 : charY (fun z => xor (y z) (b z)) x = charY y x * charY b x := charY_xor_left y b x
    rw [h1, h2, h3, charY_comm a b, charY_comm y a]
    ring

/-- `PauliTable` for sequential composition `K₁ ++ K₂`. -/
def PauliTable.append {Y : Type} [Fintype Y] [DecidableEq Y] {K₁ K₂ : Program Y}
    (t₁ : PauliTable Y K₁) (t₂ : PauliTable Y K₂) : PauliTable Y (K₁ ++ K₂) :=
  let A := fun y z => xor (matMul t₂.U t₁.A y z) (matMul t₂.A t₁.B y z)
  let B := fun y z => xor (matMul t₂.V t₁.A y z) (matMul t₂.B t₁.B y z)
  let U := fun y z => xor (matMul t₂.U t₁.U y z) (matMul t₂.A t₁.V y z)
  let V := fun y z => xor (matMul t₂.V t₁.U y z) (matMul t₂.B t₁.V y z)
  let g (a b : Y → Bool) : Bool :=
    xor (signFn t₁.A t₁.B t₁.U t₁.V t₁.sZ t₁.sX a b)
      (signFn t₂.A t₂.B t₂.U t₂.V t₂.sZ t₂.sX
        (fun y => xor (lin t₁.U a y) (lin t₁.A b y))
        (fun y => xor (lin t₁.V a y) (lin t₁.B b y)))
  PauliTable.ofConj A B U V g fun a b ψ => by
    rw [run_append, t₁.conj a b ψ, ← linearRun_apply, map_smul, linearRun_apply, t₂.conj,
      smul_smul, ← phase_xor, run_append]
    congr 1
    have lin_add (M₁ M₂ : Y → Y → Bool) (w : Y → Bool) (y : Y) :
        lin (fun u v => xor (M₁ u v) (M₂ u v)) w y = xor (lin M₁ w y) (lin M₂ w y) :=
      bitDot_xor_left (M₁ y) (M₂ y) w
    have hX : (fun y => xor (lin t₂.U (fun z => xor (lin t₁.U a z) (lin t₁.A b z)) y)
        (lin t₂.A (fun z => xor (lin t₁.V a z) (lin t₁.B b z)) y)) =
        (fun y => xor (lin U a y) (lin A b y)) := by
      funext y
      simp only [U, A, lin_add, lin_xor, ← lin_matMul, Bool.xor_assoc, Bool.xor_left_comm]
    have hZ : (fun y => xor (lin t₂.V (fun z => xor (lin t₁.U a z) (lin t₁.A b z)) y)
        (lin t₂.B (fun z => xor (lin t₁.V a z) (lin t₁.B b z)) y)) =
        (fun y => xor (lin V a y) (lin B b y)) := by
      funext y
      simp only [V, B, lin_add, lin_xor, ← lin_matMul, Bool.xor_assoc, Bool.xor_left_comm]
    rw [hX, hZ]

def blockMat {Y₁ Y₂ : Type} (M₁ : Y₁ → Y₁ → Bool) (M₂ : Y₂ → Y₂ → Bool) :
    (Y₁ ⊕ Y₂) → (Y₁ ⊕ Y₂) → Bool
  | .inl y, .inl z => M₁ y z
  | .inr y, .inr z => M₂ y z
  | _, _ => false

private theorem lin_blockMat {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁]
    [Fintype Y₂] [DecidableEq Y₂]
    (M₁ : Y₁ → Y₁ → Bool) (M₂ : Y₂ → Y₂ → Bool) (a : Y₁ ⊕ Y₂ → Bool) :
    lin (blockMat M₁ M₂) a = Sum.elim (lin M₁ (a ∘ Sum.inl)) (lin M₂ (a ∘ Sum.inr)) := by
  funext y
  cases y with
  | inl y₁ =>
    have h : Slots.phase (lin (blockMat M₁ M₂) a (.inl y₁)) =
        Slots.phase (lin M₁ (a ∘ Sum.inl) y₁) := by
      rw [lin, lin, phase_bitDot, phase_bitDot, charY, charY, Fintype.prod_sum_type]
      simp [blockMat, Slots.phase, Function.comp_apply]
    exact phase_inj h
  | inr y₂ =>
    have h : Slots.phase (lin (blockMat M₁ M₂) a (.inr y₂)) =
        Slots.phase (lin M₂ (a ∘ Sum.inr) y₂) := by
      rw [lin, lin, phase_bitDot, phase_bitDot, charY, charY, Fintype.prod_sum_type]
      simp [blockMat, Slots.phase, Function.comp_apply]
    exact phase_inj h

private theorem pauliXZ_tensor {Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂]
    (a b : Y₁ ⊕ Y₂ → Bool) (ψ : Ket Y₁) (φ : Ket Y₂) :
    pauliXZ a b (tensor ψ φ) =
      tensor (pauliXZ (a ∘ Sum.inl) (b ∘ Sum.inl) ψ) (pauliXZ (a ∘ Sum.inr) (b ∘ Sum.inr) φ) := by
  funext x
  simp only [pauliXZ, tensor, charY, Fintype.prod_sum_type, Function.comp_apply]
  have h1 : (fun y => xor (x (.inl y)) (a (.inl y))) = (fun z => xor (x z) (a z)) ∘ Sum.inl := rfl
  have h2 : (fun y => xor (x (.inr y)) (a (.inr y))) = (fun z => xor (x z) (a z)) ∘ Sum.inr := rfl
  rw [← h1, ← h2]
  ring

/-- `PauliTable` for parallel tensor product `Circuit.parallel K₁ K₂`. -/
def PauliTable.parallel {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁]
    [Fintype Y₂] [DecidableEq Y₂] {K₁ : Program Y₁} {K₂ : Program Y₂}
    (t₁ : PauliTable Y₁ K₁) (t₂ : PauliTable Y₂ K₂) :
    PauliTable (Y₁ ⊕ Y₂) (Circuit.parallel K₁ K₂) :=
  let g (a b : Y₁ ⊕ Y₂ → Bool) : Bool :=
    xor (signFn t₁.A t₁.B t₁.U t₁.V t₁.sZ t₁.sX (a ∘ Sum.inl) (b ∘ Sum.inl))
      (signFn t₂.A t₂.B t₂.U t₂.V t₂.sZ t₂.sX (a ∘ Sum.inr) (b ∘ Sum.inr))
  PauliTable.ofConj (blockMat t₁.A t₂.A) (blockMat t₁.B t₂.B)
    (blockMat t₁.U t₂.U) (blockMat t₁.V t₂.V) g fun a b ψ => by
    have span : ψ = ∑ z : Y₂ → Bool, tensor (Spectator.slice ψ z) (basis z) := by
      funext v
      have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext j; cases j <;> rfl
      simp [Finset.sum_apply, tensor, basis, Spectator.slice, mul_ite, hrec]
    have pauli_linear (u v : Y₁ ⊕ Y₂ → Bool) (χ : Ket (Y₁ ⊕ Y₂)) :
        pauliXZ u v (∑ z : Y₂ → Bool, tensor (Spectator.slice χ z) (basis z)) =
          ∑ z : Y₂ → Bool, pauliXZ u v (tensor (Spectator.slice χ z) (basis z)) := by
      funext x; simp [pauliXZ, Finset.sum_apply, Finset.mul_sum]
    have pauli_run_linear (u v : Y₁ ⊕ Y₂ → Bool) (f : (Y₂ → Bool) → Ket (Y₁ ⊕ Y₂)) :
        pauliXZ u v (∑ z : Y₂ → Bool, f z) = ∑ z : Y₂ → Bool, pauliXZ u v (f z) := by
      funext x; simp [pauliXZ, Finset.sum_apply, Finset.mul_sum]
    conv_lhs => rw [span, pauli_linear, ← linearRun_apply, map_sum]
    conv_rhs => rw [span, ← linearRun_apply, map_sum, pauli_run_linear, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [linearRun_apply, pauliXZ_tensor, parallel_run, t₁.conj, t₂.conj]
    have smul_tensor (c d : ℂ) (φ₁ : Ket Y₁) (φ₂ : Ket Y₂) :
        tensor (c • φ₁) (d • φ₂) = (c * d) • tensor φ₁ φ₂ := by
      funext x; simp [tensor, Pi.smul_apply, smul_eq_mul]; ring
    rw [smul_tensor, ← phase_xor]
    congr 1
    simp only [lin_blockMat]
    have hX : (fun y : Y₁ ⊕ Y₂ => xor (Sum.elim (lin t₁.U (a ∘ Sum.inl)) (lin t₂.U (a ∘ Sum.inr)) y)
        (Sum.elim (lin t₁.A (b ∘ Sum.inl)) (lin t₂.A (b ∘ Sum.inr)) y)) =
        Sum.elim (fun y => xor (lin t₁.U (a ∘ Sum.inl) y) (lin t₁.A (b ∘ Sum.inl) y))
          (fun y => xor (lin t₂.U (a ∘ Sum.inr) y) (lin t₂.A (b ∘ Sum.inr) y)) := by
      funext y; cases y <;> rfl
    have hZ : (fun y : Y₁ ⊕ Y₂ => xor (Sum.elim (lin t₁.V (a ∘ Sum.inl)) (lin t₂.V (a ∘ Sum.inr)) y)
        (Sum.elim (lin t₁.B (b ∘ Sum.inl)) (lin t₂.B (b ∘ Sum.inr)) y)) =
        Sum.elim (fun y => xor (lin t₁.V (a ∘ Sum.inl) y) (lin t₁.B (b ∘ Sum.inl) y))
          (fun y => xor (lin t₂.V (a ∘ Sum.inr) y) (lin t₂.B (b ∘ Sum.inr) y)) := by
      funext y; cases y <;> rfl
    rw [hX, hZ]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- `PauliTable` transported along a wire equivalence `e : Y ≃ Z`. -/
def PauliTable.rename {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {K : Program Y} (t : PauliTable Y K) (e : Y ≃ Z) :
    PauliTable Z (K.map (Layer.rename e.toEmbedding)) :=
  let conjMat (M : Y → Y → Bool) : Z → Z → Bool := fun z₁ z₂ => M (e.symm z₁) (e.symm z₂)
  let g (a b : Z → Bool) : Bool := signFn t.A t.B t.U t.V t.sZ t.sX (a ∘ e) (b ∘ e)
  PauliTable.ofConj (conjMat t.A) (conjMat t.B) (conjMat t.U) (conjMat t.V) g fun a b ψ => by
    have hlin (M : Y → Y → Bool) (w : Z → Bool) (z : Z) :
        lin (conjMat M) w z = lin M (w ∘ e) (e.symm z) :=
      phase_inj <| by
        rw [lin, lin, phase_bitDot, phase_bitDot, charY, charY]
        have hcomp := Equiv.prod_comp e fun z' : Z => Slots.phase (conjMat M z z' && w z')
        rw [← hcomp]
        apply Finset.prod_congr rfl
        intro y _
        simp [conjMat, Function.comp_apply]
    have hpauli (u v : Z → Bool) (φ : Ket Z) :
        pauliXZ u v φ = relabel e (pauliXZ (u ∘ e) (v ∘ e) (relabel e.symm φ)) := by
      funext x
      have hchar : charY (v ∘ e) (x ∘ e) = charY v x :=
        Equiv.prod_comp e fun z => Slots.phase (v z && x z)
      simp only [pauliXZ, relabel, Function.comp_apply, hchar]
      congr 1
      apply congrArg φ
      funext z; simp [Function.comp_apply]
    have hrel_back (φ : Ket Z) : relabel e (relabel e.symm φ) = φ := by
      funext x; simp [relabel, Function.comp_def]
    rw [hpauli a b ψ, rename_run, t.conj]
    have hrel_smul (c : ℂ) (χ : Ket Y) : relabel e (c • χ) = c • relabel e χ := rfl
    rw [hrel_smul]
    congr 1
    rw [hpauli _ _ (run (K.map (Layer.rename e.toEmbedding)) ψ)]
    congr 1
    have hrun : relabel e.symm (run (K.map (Layer.rename e.toEmbedding)) ψ) =
        run K (relabel e.symm ψ) := by
      conv_lhs => rw [← hrel_back ψ, rename_run]
      funext x; simp [relabel, Function.comp_def]
    rw [hrun]
    have hX : (fun y => xor (lin t.U (a ∘ e) y) (lin t.A (b ∘ e) y)) =
        (fun z => xor (lin (conjMat t.U) a z) (lin (conjMat t.A) b z)) ∘ e := by
      funext y; simp [Function.comp_apply, hlin]
    have hZ : (fun y => xor (lin t.V (a ∘ e) y) (lin t.B (b ∘ e) y)) =
        (fun z => xor (lin (conjMat t.V) a z) (lin (conjMat t.B) b z)) ∘ e := by
      funext y; simp [Function.comp_apply, hlin]
    rw [hX, hZ]

end PauliTableSection

/-! ## 3. 4-qubit probe physical circuit identity and parallel probe bank -/

section Probe4

/-- Target phase exponent of the 4-qubit probe on data `(a, b)`, controls `(c₀, c₁)`,
and X-readout branch `(e₀, f₀, f₁, e₁)`. -/
def probe4Exponent (a b c₀ c₁ e₀ f₀ f₁ e₁ : Bool) : Bool :=
  xor (c₀ && c₁ && a && b)
    (xor (xor e₀ (c₀ && f₁) && a)
      (xor (xor e₁ (c₁ && f₀) && b) (f₀ && f₁)))

private theorem probe4_rearr (y₀ y₁ u f₀ p₁ p₂ p₃ p₄ : Bool) :
    xor (y₀ && y₁) (xor (u && y₀) (xor p₁ (xor p₂ (xor (f₀ && y₀) (xor p₃ p₄))))) =
      xor (y₀ && xor y₁ (xor u f₀)) (xor p₁ (xor p₂ (xor p₃ p₄))) := by
  revert y₀ y₁ u f₀ p₁ p₂ p₃ p₄
  decide

private theorem probe4Exponent_eq (a b c₀ c₁ e₀ f₀ f₁ e₁ : Bool) :
    xor (c₁ && xor (c₀ && a) f₀ && b)
        (xor (e₀ && a) (xor (f₁ && xor (c₀ && a) f₀) (e₁ && b))) =
      probe4Exponent a b c₀ c₁ e₀ f₀ f₁ e₁ := by
  revert a b c₀ c₁ e₀ f₀ f₁ e₁
  decide

/-- Single-probe 16-term sum identity over the internal probe bits `(y₀, y₁)`. -/
private theorem probe4_sum_exact (a b c₀ c₁ e₀ f₀ f₁ e₁ : Bool) :
    Slots.scale ^ 6 *
      ∑ y₀ : Bool, ∑ y₁ : Bool,
        Slots.phase (xor (y₀ && y₁)
          (xor (c₀ && a && y₀)
            (xor (c₁ && y₁ && b)
              (xor (e₀ && a) (xor (f₀ && y₀) (xor (f₁ && y₁) (e₁ && b))))))) =
      (1 / 4 : ℂ) * Slots.phase (probe4Exponent a b c₀ c₁ e₀ f₀ f₁ e₁) := by
  have hscale6 : Slots.scale ^ 6 = (1 / 8 : ℂ) := by
    calc
      Slots.scale ^ 6 = Slots.scale ^ (2 * 3) := rfl
      _ = (1 / 2 : ℂ) ^ 3 := scale_sq_pow 3
      _ = (1 / 8 : ℂ) := by norm_num
  rw [hscale6]
  have hsum :
      (∑ y₀ : Bool, ∑ y₁ : Bool,
        Slots.phase (xor (y₀ && y₁)
          (xor (c₀ && a && y₀)
            (xor (c₁ && y₁ && b)
              (xor (e₀ && a) (xor (f₀ && y₀) (xor (f₁ && y₁) (e₁ && b)))))))) =
        2 * Slots.phase (probe4Exponent a b c₀ c₁ e₀ f₀ f₁ e₁) := by
    have hsum_y0 (k r : Bool) :
        (∑ y₀ : Bool, Slots.phase (xor (y₀ && k) r)) =
          if k = false then 2 * Slots.phase r else 0 := by
      cases k <;> cases r <;> norm_num [Slots.phase]
    have hinner (y₁ : Bool) :
        (∑ y₀ : Bool, Slots.phase (xor (y₀ && y₁)
          (xor (c₀ && a && y₀)
            (xor (c₁ && y₁ && b)
              (xor (e₀ && a) (xor (f₀ && y₀) (xor (f₁ && y₁) (e₁ && b)))))))) =
          if xor y₁ (xor (c₀ && a) f₀) = false then
            2 * Slots.phase (xor (c₁ && y₁ && b) (xor (e₀ && a) (xor (f₁ && y₁) (e₁ && b))))
          else 0 := by
      simp_rw [probe4_rearr]
      exact hsum_y0 (xor y₁ (xor (c₀ && a) f₀))
        (xor (c₁ && y₁ && b) (xor (e₀ && a) (xor (f₁ && y₁) (e₁ && b))))
    rw [Finset.sum_comm]
    simp_rw [hinner]
    have hpick (k : Bool) (g : Bool → ℂ) :
        (∑ y₁ : Bool, if xor y₁ k = false then g y₁ else 0) = g k := by
      cases k <;> simp
    rw [hpick (xor (c₀ && a) f₀)]
    congr 1
    rw [probe4Exponent_eq]
  rw [hsum]
  ring

/-- Native Clifford `CZ` gate on two distinct wires (`H v; CNOT u v; H v`). -/
def czProgram {W : Type} [DecidableEq W] (u v : W) (h : u ≠ v) : Program W :=
  [⟨[Gate.H v], by simp⟩, ⟨[Gate.cnot u v h], by simp⟩, ⟨[Gate.H v], by simp⟩]

theorem czProgram_clifford {W : Type} [DecidableEq W] (u v : W) (h : u ≠ v) :
    IsClifford (czProgram u v h) := by
  intro l hl g hg i
  simp only [czProgram, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;>
    (obtain rfl := List.mem_singleton.mp hg; intro bad; cases bad)

def probeBankH12 (I : Type) [Fintype I] [DecidableEq I] : Layer (I × Fin 4) :=
  ⟨(Finset.univ : Finset I).toList.flatMap
      (fun i : I => [Gate.H (i, (1 : Fin 4)), Gate.H (i, (2 : Fin 4))]), by
    have hnd := Finset.nodup_toList (Finset.univ : Finset I)
    generalize (Finset.univ : Finset I).toList = ls at hnd ⊢
    induction ls with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons]
      obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
      refine List.pairwise_append.mpr ⟨by simp [Gate.support], ih htail, ?_⟩
      intro f hf g hg
      obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.mp hg
      have hne : i ≠ j := fun heq => hnot (heq ▸ hj)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hgj
      rcases hf with rfl | rfl <;> rcases hgj with rfl | rfl <;> simp [Gate.support, hne]⟩

def probeBankH2 (I : Type) [Fintype I] [DecidableEq I] : Layer (I × Fin 4) :=
  ⟨(Finset.univ : Finset I).toList.map (fun i : I => Gate.H (i, (2 : Fin 4))), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro i j hij; simp [Gate.support, hij]⟩

def probeBankCX12 (I : Type) [Fintype I] [DecidableEq I] : Layer (I × Fin 4) :=
  ⟨(Finset.univ : Finset I).toList.map (fun i : I =>
      Gate.cnot (i, (1 : Fin 4)) (i, (2 : Fin 4)) (by simp)), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro i j hij; simp [Gate.support, hij.symm]⟩

/-- Parallel fixed `H` on `(i, 1), (i, 2)` followed by fixed `CZ((i, 1), (i, 2))`
on every probe `i : I` (pure Clifford, depth 4). -/
def probeBankPrep (I : Type) [Fintype I] [DecidableEq I] : Program (I × Fin 4) :=
  [probeBankH12 I, probeBankH2 I, probeBankCX12 I, probeBankH2 I]

theorem probeBankPrep_clifford (I : Type) [Fintype I] [DecidableEq I] :
    IsClifford (probeBankPrep I) := by
  intro l hl g hg i
  simp only [probeBankPrep, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · simp only [probeBankH12] at hg
    obtain ⟨j, _, hgj⟩ := List.mem_flatMap.mp hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
    rcases hgj with rfl | rfl <;> (intro h; cases h)
  · simp only [probeBankH2] at hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; intro h; cases h
  · simp only [probeBankCX12] at hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; intro h; cases h
  · simp only [probeBankH2] at hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; intro h; cases h

private theorem probeBankPrep_state {I : Type} [Fintype I] [DecidableEq I]
    (u : I × Fin 4 → Bool) :
    run (probeBankPrep I) (Relay.vacuum (I × Fin 4)) u =
      if ∀ i : I, u (i, 0) = false ∧ u (i, 3) = false then
        Slots.scale ^ (2 * Fintype.card I) *
          ∏ i : I, Slots.phase (u (i, 1) && u (i, 2))
      else 0 := by
  have h12_eq :
      sweep (probeBankH12 I).gates (Relay.vacuum (I × Fin 4)) =
        fun x => if ∀ i : I, x (i, 0) = false ∧ x (i, 3) = false then
          Slots.scale ^ (2 * Fintype.card I) else 0 := by
    have vac_prod : Relay.vacuum (I × Fin 4) =
        fun x => ∏ w : I × Fin 4, (if x w = false then (1 : ℂ) else 0) := by
      funext x
      by_cases h : x = fun _ => false
      · simp [h, Relay.vacuum, basis]
      · obtain ⟨j, hj⟩ : ∃ w, x w ≠ false := by simpa [funext_iff] using h
        rw [Relay.vacuum, basis, ite_eq_right h]
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
    let qs : List (I × Fin 4) :=
      (Finset.univ : Finset I).toList.flatMap fun i : I => [(i, (1 : Fin 4)), (i, (2 : Fin 4))]
    have hnd : qs.Nodup := by
      have h0 := Finset.nodup_toList (Finset.univ : Finset I)
      dsimp only [qs]
      generalize (Finset.univ : Finset I).toList = ls at h0 ⊢
      induction ls with
      | nil => simp
      | cons i is ih =>
        obtain ⟨hnot, htail⟩ := List.nodup_cons.mp h0
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨by simp, ih htail, ?_⟩
        intro a ha b hb heq
        subst heq
        obtain ⟨j, hj, hbj⟩ := List.mem_flatMap.mp hb
        have hne : i ≠ j := fun h => hnot (h ▸ hj)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hbj
        rcases ha with rfl | rfl <;> rcases hbj with h1 | h1 <;> simp_all
    have hmap : (probeBankH12 I).gates = qs.map Gate.H := by
      simp [probeBankH12, qs, List.map_flatMap]
    rw [hmap, vac_prod]
    rw [sweep_H_product qs hnd (fun _ b => if b = false then (1 : ℂ) else 0)]
    funext x
    have hmem (w : I × Fin 4) : w ∈ qs ↔ w.2 = 1 ∨ w.2 = 2 := by
      rcases w with ⟨i, k⟩
      simp [qs, ← and_or_left]
    have hsplit : (∏ w : I × Fin 4, (if w ∈ qs then
        Slots.H (fun b => if b = false then (1 : ℂ) else 0) else fun b => if b = false then 1 else 0) (x w)) =
        ∏ i : I, (if x (i, 0) = false then (1 : ℂ) else 0) *
          Slots.scale * Slots.scale * (if x (i, 3) = false then 1 else 0) := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fin.prod_univ_four]
      have hH (b : Bool) : Slots.H (fun v => if v = false then (1 : ℂ) else 0) b = Slots.scale := by
        cases b <;> simp [Slots.H, Slots.phase]
      simp [hmem, hH]
    rw [hsplit]
    by_cases h : ∀ i : I, x (i, 0) = false ∧ x (i, 3) = false
    · rw [ite_eq_left h]
      calc
        ∏ i : I, (if x (i, 0) = false then (1 : ℂ) else 0) * Slots.scale * Slots.scale *
            (if x (i, 3) = false then 1 else 0)
            = ∏ _i : I, (Slots.scale ^ 2) := by
              apply Finset.prod_congr rfl
              intro i _; simp [(h i).1, (h i).2, pow_two]
        _ = Slots.scale ^ (2 * Fintype.card I) := by
              rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      by_cases h0 : x (i, 0) = false
      · simp [h0, hi h0]
      · simp [h0]
  have h2_act (φ : Ket (I × Fin 4)) (x : I × Fin 4 → Bool) :
      sweep (probeBankH2 I).gates
        (sweep (probeBankCX12 I).gates (sweep (probeBankH2 I).gates φ)) x =
        (∏ i : I, Slots.phase (x (i, 1) && x (i, 2))) * φ x := by
    have oneCZ (i : I) (χ : Ket (I × Fin 4)) (v : I × Fin 4 → Bool) :
        (Gate.H (i, (2 : Fin 4))).act
          ((Gate.cnot (i, (1 : Fin 4)) (i, (2 : Fin 4)) (by simp)).act
            ((Gate.H (i, (2 : Fin 4))).act χ)) v =
          Slots.phase (v (i, 1) && v (i, 2)) * χ v := by
      have hne : (i, (1 : Fin 4)) ≠ (i, (2 : Fin 4)) := by simp
      have hf (b : Bool) : flipTargets (i, (1 : Fin 4)) {(i, (2 : Fin 4))}
          (Function.update v (i, (2 : Fin 4)) b) =
          Function.update v (i, (2 : Fin 4)) (xor b (v (i, 1))) := by
        funext w
        by_cases hw : w = (i, (2 : Fin 4))
        · subst hw; simp [flipTargets, hne]
        · simp [flipTargets, hw]
      simp only [Gate.act, hf, Function.update_idem]
      have hself : Function.update v (i, (2 : Fin 4)) (v (i, 2)) = v :=
        Function.update_eq_self _ _
      have hH2 := congrFun (Slots.H_twice (fun b => χ (Function.update v (i, (2 : Fin 4)) b)))
      cases hv1 : v (i, 1) <;> cases hv2 : v (i, 2)
      · rw [hv2] at hself
        have := hH2 false
        simpa [Slots.H, Slots.phase, hv1, hv2, hself] using this
      · rw [hv2] at hself
        have := hH2 true
        simpa [Slots.H, Slots.phase, hv1, hv2, hself] using this
      · rw [hv2] at hself
        have h0 : Slots.H (fun b => Slots.H (fun c => χ (Function.update v (i, 2) c)) (!b)) false =
            χ (Function.update v (i, 2) false) := by
          simp only [Slots.H, Slots.phase, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ite_true, ite_false]
          linear_combination (2 * χ (Function.update v (i, 2) false)) * Slots.scale_sq
        simpa [Slots.phase, hv1, hv2, hself] using h0
      · rw [hv2] at hself
        have h1 : Slots.H (fun b => Slots.H (fun c => χ (Function.update v (i, 2) c)) (!b)) true =
            -(χ (Function.update v (i, 2) true)) := by
          simp only [Slots.H, Slots.phase, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ite_true, ite_false]
          linear_combination (-2 * χ (Function.update v (i, 2) true)) * Slots.scale_sq
        simpa [Slots.phase, hv1, hv2, hself] using h1
    have comm_H_cnot (i j : I) (hij : i ≠ j) (χ : Ket (I × Fin 4)) :
        (Gate.H (i, (2 : Fin 4))).act ((Gate.cnot (j, (1 : Fin 4)) (j, (2 : Fin 4)) (by simp)).act χ) =
          (Gate.cnot (j, (1 : Fin 4)) (j, (2 : Fin 4)) (by simp)).act ((Gate.H (i, (2 : Fin 4))).act χ) := by
      funext v
      have hupd (b : Bool) : flipTargets (j, (1 : Fin 4)) {(j, (2 : Fin 4))} (Function.update v (i, (2 : Fin 4)) b) =
          Function.update (flipTargets (j, (1 : Fin 4)) {(j, (2 : Fin 4))} v) (i, (2 : Fin 4)) b := by
        funext w
        by_cases hwi : w = (i, (2 : Fin 4))
        · subst hwi; simp [flipTargets, hij]
        · by_cases hwj : w = (j, (2 : Fin 4))
          · subst hwj; simp [flipTargets, hij.symm]
          · simp [flipTargets, hwi, hwj]
      have hval : flipTargets (j, (1 : Fin 4)) {(j, (2 : Fin 4))} v (i, (2 : Fin 4)) = v (i, (2 : Fin 4)) := by
        simp [flipTargets, hij]
      simp [Gate.act, hupd, hval]
    have comm_cnot_cnot (i j : I) (hij : i ≠ j) (χ : Ket (I × Fin 4)) :
        (Gate.cnot (i, (1 : Fin 4)) (i, (2 : Fin 4)) (by simp)).act
            ((Gate.cnot (j, (1 : Fin 4)) (j, (2 : Fin 4)) (by simp)).act χ) =
          (Gate.cnot (j, (1 : Fin 4)) (j, (2 : Fin 4)) (by simp)).act
            ((Gate.cnot (i, (1 : Fin 4)) (i, (2 : Fin 4)) (by simp)).act χ) := by
      funext v
      simp only [Gate.act]
      apply congrArg χ
      funext w
      by_cases hwi : w = (i, (2 : Fin 4))
      · subst hwi; simp [flipTargets, hij]
      · by_cases hwj : w = (j, (2 : Fin 4))
        · subst hwj; simp [flipTargets, hij.symm]
        · simp [flipTargets, hwi, hwj]
    have comm_H_H (i j : I) (hij : i ≠ j) (χ : Ket (I × Fin 4)) :
        (Gate.H (i, (2 : Fin 4))).act ((Gate.H (j, (2 : Fin 4))).act χ) =
          (Gate.H (j, (2 : Fin 4))).act ((Gate.H (i, (2 : Fin 4))).act χ) := by
      funext v
      have hne : (i, (2 : Fin 4)) ≠ (j, (2 : Fin 4)) := by simp [hij]
      have hcomm (a b : Bool) : Function.update (Function.update v (i, (2 : Fin 4)) a) (j, (2 : Fin 4)) b =
          Function.update (Function.update v (j, (2 : Fin 4)) b) (i, (2 : Fin 4)) a :=
        Function.update_comm hne a b v
      simp only [Gate.act, Slots.H, Function.update_of_ne hne, Function.update_of_ne hne.symm, hcomm]
      ring
    have comm_H_sweep (i : I) (ls : List I) (hi : i ∉ ls) (χ : Ket (I × Fin 4)) :
        sweep (ls.map fun j => Gate.H (j, (2 : Fin 4))) ((Gate.H (i, (2 : Fin 4))).act χ) =
          (Gate.H (i, (2 : Fin 4))).act (sweep (ls.map fun j => Gate.H (j, (2 : Fin 4))) χ) := by
      induction ls generalizing χ with
      | nil => rfl
      | cons j ls ih =>
        have hij : i ≠ j := fun h => hi (by simp [h])
        have hils : i ∉ ls := fun h => hi (List.mem_cons_of_mem _ h)
        rw [List.map_cons, sweep_cons, sweep_cons, comm_H_H j i hij.symm, ih hils]
    have comm_cnot_sweep (i : I) (ls : List I) (hi : i ∉ ls) (χ : Ket (I × Fin 4)) :
        sweep (ls.map fun j => Gate.cnot (j, (1 : Fin 4)) (j, (2 : Fin 4)) (by simp))
            ((Gate.H (i, (2 : Fin 4))).act χ) =
          (Gate.H (i, (2 : Fin 4))).act
            (sweep (ls.map fun j => Gate.cnot (j, (1 : Fin 4)) (j, (2 : Fin 4)) (by simp)) χ) := by
      induction ls generalizing χ with
      | nil => rfl
      | cons j ls ih =>
        have hij : i ≠ j := fun h => hi (by simp [h])
        have hils : i ∉ ls := fun h => hi (List.mem_cons_of_mem _ h)
        rw [List.map_cons, sweep_cons, sweep_cons, ← comm_H_cnot i j hij, ih hils]
    have comm_cnot_H_ls (i : I) (ls : List I) (hi : i ∉ ls) (χ : Ket (I × Fin 4)) :
        sweep (ls.map fun j => Gate.H (j, (2 : Fin 4)))
            ((Gate.cnot (i, (1 : Fin 4)) (i, (2 : Fin 4)) (by simp)).act χ) =
          (Gate.cnot (i, (1 : Fin 4)) (i, (2 : Fin 4)) (by simp)).act
            (sweep (ls.map fun j => Gate.H (j, (2 : Fin 4))) χ) := by
      induction ls generalizing χ with
      | nil => rfl
      | cons j ls ih =>
        have hij : i ≠ j := fun h => hi (by simp [h])
        have hils : i ∉ ls := fun h => hi (List.mem_cons_of_mem _ h)
        rw [List.map_cons, sweep_cons, sweep_cons, comm_H_cnot j i hij.symm, ih hils]
    have comm_cnot_cnot_ls (i : I) (ls : List I) (hi : i ∉ ls) (χ : Ket (I × Fin 4)) :
        sweep (ls.map fun j => Gate.cnot (j, (1 : Fin 4)) (j, (2 : Fin 4)) (by simp))
            ((Gate.cnot (i, (1 : Fin 4)) (i, (2 : Fin 4)) (by simp)).act χ) =
          (Gate.cnot (i, (1 : Fin 4)) (i, (2 : Fin 4)) (by simp)).act
            (sweep (ls.map fun j => Gate.cnot (j, (1 : Fin 4)) (j, (2 : Fin 4)) (by simp)) χ) := by
      induction ls generalizing χ with
      | nil => rfl
      | cons j ls ih =>
        have hij : i ≠ j := fun h => hi (by simp [h])
        have hils : i ∉ ls := fun h => hi (List.mem_cons_of_mem _ h)
        rw [List.map_cons, sweep_cons, sweep_cons, comm_cnot_cnot j i hij.symm, ih hils]
    have go (ls : List I) (nd : ls.Nodup) (χ : Ket (I × Fin 4)) (v : I × Fin 4 → Bool) :
        sweep (ls.map fun j => Gate.H (j, (2 : Fin 4)))
          (sweep (ls.map fun j => Gate.cnot (j, (1 : Fin 4)) (j, (2 : Fin 4)) (by simp))
            (sweep (ls.map fun j => Gate.H (j, (2 : Fin 4))) χ)) v =
          (ls.map fun j => Slots.phase (v (j, 1) && v (j, 2))).prod * χ v := by
      induction ls generalizing χ v with
      | nil => simp
      | cons i ls ih =>
        obtain ⟨hi, htail⟩ := List.nodup_cons.mp nd
        simp only [List.map_cons, sweep_cons]
        rw [comm_H_sweep i ls hi, comm_cnot_cnot_ls i ls hi, comm_cnot_H_ls i ls hi,
          comm_H_sweep i ls hi, comm_cnot_sweep i ls hi, comm_H_sweep i ls hi]
        rw [oneCZ i _ v, ih htail χ v]
        simp only [List.prod_cons]
        ring
    have hres := go Finset.univ.toList (Finset.nodup_toList _) φ x
    rw [Finset.prod_map_toList] at hres
    exact hres
  change sweep (probeBankH2 I).gates (sweep (probeBankCX12 I).gates
    (sweep (probeBankH2 I).gates (sweep (probeBankH12 I).gates (Relay.vacuum (I × Fin 4))))) u = _
  rw [h2_act, h12_eq]
  by_cases h : ∀ i : I, u (i, 0) = false ∧ u (i, 3) = false <;> simp [h, mul_comm]

/-- Copy map loading `a i → (i, 0)` and `b i → (i, 3)` in one `Scatter.layer`. -/
def probeBankSource {S I : Type} (a b : I → S) : I × Fin 4 → Option S
  | (i, k) => if k = 0 then some (a i) else if k = 3 then some (b i) else none

/-- Degree-3 polynomial encoding `CCZ(c₀ i, (i, 0), (i, 1))` and `CCZ(c₁ i, (i, 2), (i, 3))`
for all `i : I` simultaneously. -/
def probeBankCCZPoly {S I : Type} [Fintype I] (c₀ c₁ : I → S) : Bank.Poly (S ⊕ (I × Fin 4)) :=
  Finset.univ.toList.flatMap fun i : I =>
    [[.inl (c₀ i), .inr (i, 0), .inr (i, 1)], [.inl (c₁ i), .inr (i, 2), .inr (i, 3)]]

theorem probeBankCCZPoly_degree {S I : Type} [Fintype I] (c₀ c₁ : I → S) :
    Bank.degreeLE (probeBankCCZPoly c₀ c₁) 3 := by
  intro t ht
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> simp

private theorem probeBankCCZPoly_phase {S I : Type} [Fintype I]
    (c₀ c₁ : I → S) (x : S → Bool) (u : I × Fin 4 → Bool) :
    Slots.phase (Bank.eval (probeBankCCZPoly c₀ c₁) (Sum.elim x u)) =
      ∏ i : I, Slots.phase (x (c₀ i) && u (i, 0) && u (i, 1)) *
        Slots.phase (x (c₁ i) && u (i, 2) && u (i, 3)) := by
  have go (ls : List I) :
      Slots.phase (Bank.eval (ls.flatMap fun i : I =>
        [[.inl (c₀ i), .inr (i, 0), .inr (i, 1)], [.inl (c₁ i), .inr (i, 2), .inr (i, 3)]]) (Sum.elim x u)) =
        (ls.map fun i : I => Slots.phase (x (c₀ i) && u (i, 0) && u (i, 1)) *
          Slots.phase (x (c₁ i) && u (i, 2) && u (i, 3))).prod := by
    induction ls with
    | nil => simp [Bank.eval, Slots.phase]
    | cons i ls ih =>
      rw [List.flatMap_cons, Bank.eval_add, phase_xor, ih, List.map_cons, List.prod_cons]
      congr 1
      simp only [Bank.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
        Sum.elim_inl, Sum.elim_inr, Bool.and_true, Bool.xor_false, phase_xor, Bool.and_assoc]
  rw [probeBankCCZPoly, go, Finset.prod_map_toList]

/-- Parallel bank of `Fintype.card I` 4-qubit probes acting on arbitrary ambient register `S`:
1. Prepare `probeBankPrep I` (`|0⟩, |+⟩, |+⟩, |0⟩` with fixed `CZ(f₀, f₁)` on each probe).
2. Load `a i → e₀ i` and `b i → e₁ i` in one `Scatter.layer`.
3. Apply `CCZ(c₀ i, e₀ i, f₀ i)` and `CCZ(c₁ i, f₁ i, e₁ i)` via `NativeBank.action`.
4. Read out all `4 * card I` probe wires with `H`.

On every readout branch `r : I → Fin 4 → Bool`, the amplitude on `ψ x` is multiplied by
`(1 / 4) ^ card I * ∏ i, Slots.phase (probe4Exponent (x (a i)) (x (b i)) (x (c₀ i)) (x (c₁ i)) (r i 0) (r i 1) (r i 2) (r i 3))`. -/
theorem probeBank_circuit_exact {S I : Type} [Fintype S] [DecidableEq S]
    [Fintype I] [DecidableEq I]
    (a b c₀ c₁ : I → S) (ψ : Ket S) (x : S → Bool) (r : I → Fin 4 → Bool) :
    run (parallel ([] : Program S) [allHLayer (I × Fin 4)])
        (NativeBank.action (probeBankCCZPoly c₀ c₁)
          (run [Scatter.layer (probeBankSource a b)]
            (tensor ψ (run (probeBankPrep I) (Relay.vacuum (I × Fin 4))))))
        (Sum.elim x (Function.uncurry r)) =
      ((1 / 4 : ℂ) ^ Fintype.card I *
        ∏ i : I, Slots.phase (probe4Exponent (x (a i)) (x (b i)) (x (c₀ i)) (x (c₁ i))
          (r i 0) (r i 1) (r i 2) (r i 3))) * ψ x := by
  let afterCCZ : Ket (S ⊕ (I × Fin 4)) :=
    NativeBank.action (probeBankCCZPoly c₀ c₁)
      (run [Scatter.layer (probeBankSource a b)]
        (tensor ψ (run (probeBankPrep I) (Relay.vacuum (I × Fin 4)))))
  have read_eval :
      run (parallel ([] : Program S) [allHLayer (I × Fin 4)]) afterCCZ
          (Sum.elim x (Function.uncurry r)) =
        Slots.scale ^ Fintype.card (I × Fin 4) *
          ∑ u : I × Fin 4 → Bool, charY (Function.uncurry r) u * afterCCZ (Sum.elim x u) := by
    have span : afterCCZ = ∑ s : S → Bool, tensor (basis s) (fun u => afterCCZ (Sum.elim s u)) := by
      funext v
      have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext j; cases j <;> rfl
      simp [Finset.sum_apply, tensor, basis, ite_mul, hrec]
    conv_lhs => rw [← linearRun_apply, span, map_sum]
    simp only [Finset.sum_apply, linearRun_apply, parallel_run, run_nil, tensor,
      Sum.elim_comp_inl, Sum.elim_comp_inr, basis]
    rw [Finset.sum_eq_single x]
    · simp only [ite_true, one_mul, allHLayer_action]
    · intro s _ hs; simp [Ne.symm hs]
    · simp
  rw [read_eval]
  have ccz_eval (u : I × Fin 4 → Bool) :
      afterCCZ (Sum.elim x u) =
        if ∀ i : I, u (i, 0) = x (a i) ∧ u (i, 3) = x (b i) then
          (Slots.scale ^ (2 * Fintype.card I) *
            ∏ i : I,
              Slots.phase (u (i, 1) && u (i, 2)) *
                Slots.phase (x (c₀ i) && u (i, 0) && u (i, 1)) *
                Slots.phase (x (c₁ i) && u (i, 2) && u (i, 3))) * ψ x
        else 0 := by
    dsimp only [afterCCZ, NativeBank.action]
    rw [run_singleton, Scatter.layer_act, probeBankCCZPoly_phase]
    have hcopy : Scatter.copyWord (probeBankSource a b) (Sum.elim x u) =
        Sum.elim x (fun w => if w.2 = 0 then xor (u (w.1, 0)) (x (a w.1))
          else if w.2 = 3 then xor (u (w.1, 3)) (x (b w.1)) else u w) := by
      funext j
      rcases j with s | ⟨i, k⟩
      · rfl
      · fin_cases k <;> simp [Scatter.copyWord, probeBankSource]
    rw [hcopy, tensor]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, probeBankPrep_state]
    have hcond : (∀ i : I, xor (u (i, 0)) (x (a i)) = false ∧ xor (u (i, 3)) (x (b i)) = false) ↔
        (∀ i : I, u (i, 0) = x (a i) ∧ u (i, 3) = x (b i)) := by
      simp
    have h10 : ((1 : Fin 4) = 0) = False := by decide
    have h13 : ((1 : Fin 4) = 3) = False := by decide
    have h20 : ((2 : Fin 4) = 0) = False := by decide
    have h23 : ((2 : Fin 4) = 3) = False := by decide
    have h30 : ((3 : Fin 4) = 0) = False := by decide
    simp only [h10, h13, h20, h23, h30, ite_true, ite_false, hcond]
    by_cases h : ∀ i : I, u (i, 0) = x (a i) ∧ u (i, 3) = x (b i)
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [Finset.prod_mul_distrib]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  let curryEquiv : (I × Fin 4 → Bool) ≃ (I → Fin 4 → Bool) := Equiv.curry I (Fin 4) Bool
  rw [← Equiv.sum_comp curryEquiv.symm]
  have hcard : Fintype.card (I × Fin 4) = 4 * Fintype.card I := by
    rw [Fintype.card_prod, Fintype.card_fin]; ring
  rw [hcard]
  have hterm (u : I → Fin 4 → Bool) :
      Slots.scale ^ (4 * Fintype.card I) *
        (charY (Function.uncurry r) (curryEquiv.symm u) * afterCCZ (Sum.elim x (curryEquiv.symm u))) =
        (∏ i : I,
          if u i 0 = x (a i) ∧ u i 3 = x (b i) then
            Slots.scale ^ 6 *
              Slots.phase (xor (u i 1 && u i 2)
                (xor (x (c₀ i) && u i 0 && u i 1)
                  (xor (x (c₁ i) && u i 2 && u i 3)
                    (xor (r i 0 && u i 0)
                      (xor (r i 1 && u i 1) (xor (r i 2 && u i 2) (r i 3 && u i 3)))))))
          else 0) * ψ x := by
    rw [ccz_eval]
    have hchar : charY (Function.uncurry r) (curryEquiv.symm u) =
        ∏ i : I, Slots.phase (r i 0 && u i 0) * Slots.phase (r i 1 && u i 1) *
          Slots.phase (r i 2 && u i 2) * Slots.phase (r i 3 && u i 3) := by
      unfold charY
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fin.prod_univ_four]
      simp [curryEquiv, mul_assoc]
    by_cases h : ∀ i : I, u i 0 = x (a i) ∧ u i 3 = x (b i)
    · have h' : ∀ i : I, curryEquiv.symm u (i, 0) = x (a i) ∧ curryEquiv.symm u (i, 3) = x (b i) := h
      rw [ite_eq_left h', hchar]
      have hprod_ite : (∏ i : I, if u i 0 = x (a i) ∧ u i 3 = x (b i) then
          Slots.scale ^ 6 * Slots.phase (xor (u i 1 && u i 2)
            (xor (x (c₀ i) && u i 0 && u i 1)
              (xor (x (c₁ i) && u i 2 && u i 3)
                (xor (r i 0 && u i 0) (xor (r i 1 && u i 1) (xor (r i 2 && u i 2) (r i 3 && u i 3))))))) else 0) =
          Slots.scale ^ (6 * Fintype.card I) *
            ∏ i : I, Slots.phase (xor (u i 1 && u i 2)
              (xor (x (c₀ i) && u i 0 && u i 1)
                (xor (x (c₁ i) && u i 2 && u i 3)
                  (xor (r i 0 && u i 0) (xor (r i 1 && u i 1) (xor (r i 2 && u i 2) (r i 3 && u i 3))))))) := by
        calc
          _ = ∏ i : I, (Slots.scale ^ 6 * Slots.phase (xor (u i 1 && u i 2)
                (xor (x (c₀ i) && u i 0 && u i 1)
                  (xor (x (c₁ i) && u i 2 && u i 3)
                    (xor (r i 0 && u i 0) (xor (r i 1 && u i 1) (xor (r i 2 && u i 2) (r i 3 && u i 3)))))))) := by
                apply Finset.prod_congr rfl; intro i _; simp [h i]
          _ = (∏ _i : I, Slots.scale ^ 6) * _ := Finset.prod_mul_distrib
          _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
      rw [hprod_ite]
      have hexpand (i : I) :
          Slots.phase (xor (u i 1 && u i 2)
            (xor (x (c₀ i) && u i 0 && u i 1)
              (xor (x (c₁ i) && u i 2 && u i 3)
                (xor (r i 0 && u i 0) (xor (r i 1 && u i 1) (xor (r i 2 && u i 2) (r i 3 && u i 3))))))) =
          (Slots.phase (r i 0 && u i 0) * Slots.phase (r i 1 && u i 1) *
            Slots.phase (r i 2 && u i 2) * Slots.phase (r i 3 && u i 3)) *
          (Slots.phase (u i 1 && u i 2) * Slots.phase (x (c₀ i) && u i 0 && u i 1) *
            Slots.phase (x (c₁ i) && u i 2 && u i 3)) := by
        simp only [phase_xor]; ring
      simp_rw [hexpand, Finset.prod_mul_distrib]
      have hpow6 : Slots.scale ^ (6 * Fintype.card I) =
          Slots.scale ^ (4 * Fintype.card I) * Slots.scale ^ (2 * Fintype.card I) := by
        rw [← pow_add, show 4 * Fintype.card I + 2 * Fintype.card I = 6 * Fintype.card I by omega]
      rw [hpow6]
      simp only [curryEquiv, Equiv.curry_symm_apply, Function.uncurry_apply_pair]
      ring
    · have h' : ¬ ∀ i : I, curryEquiv.symm u (i, 0) = x (a i) ∧ curryEquiv.symm u (i, 3) = x (b i) := h
      rw [ite_eq_right h', mul_zero, mul_zero]
      push Not at h
      obtain ⟨i, hi⟩ := h
      have hz : (∏ j : I, if u j 0 = x (a j) ∧ u j 3 = x (b j) then
          Slots.scale ^ 6 * Slots.phase (xor (u j 1 && u j 2)
            (xor (x (c₀ j) && u j 0 && u j 1)
              (xor (x (c₁ j) && u j 2 && u j 3)
                (xor (r j 0 && u j 0) (xor (r j 1 && u j 1) (xor (r j 2 && u j 2) (r j 3 && u j 3))))))) else 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        by_cases h0 : u i 0 = x (a i)
        · simp [h0, hi h0]
        · simp [h0]
      rw [hz, zero_mul]
  rw [Finset.mul_sum]
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  let factor (i : I) (v : Fin 4 → Bool) : ℂ :=
    if v 0 = x (a i) ∧ v 3 = x (b i) then
      Slots.scale ^ 6 * Slots.phase (xor (v 1 && v 2)
        (xor (x (c₀ i) && v 0 && v 1)
          (xor (x (c₁ i) && v 2 && v 3)
            (xor (r i 0 && v 0) (xor (r i 1 && v 1) (xor (r i 2 && v 2) (r i 3 && v 3)))))))
    else 0
  have hps : (∑ u : I → Fin 4 → Bool, ∏ i : I, factor i (u i)) =
      ∏ i : I, ∑ v : Fin 4 → Bool, factor i v :=
    (Fintype.prod_sum factor).symm
  change (∑ u : I → Fin 4 → Bool, ∏ i : I, factor i (u i)) = _
  rw [hps, ← Finset.card_univ, ← Finset.prod_const (1 / 4 : ℂ), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [factor]
  let e4 : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
    ⟨fun v => (v 0, v 1, v 2, v 3),
      fun ⟨v0, v1, v2, v3⟩ k => match k with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3,
      fun v => by funext k; fin_cases k <;> rfl,
      fun ⟨v0, v1, v2, v3⟩ => rfl⟩
  rw [← Equiv.sum_comp e4.symm]
  simp only [Fintype.sum_prod_type]
  have collapse :
      (∑ v0 : Bool, ∑ v1 : Bool, ∑ v2 : Bool, ∑ v3 : Bool,
        if v0 = x (a i) ∧ v3 = x (b i) then
          Slots.scale ^ 6 * Slots.phase (xor (v1 && v2)
            (xor (x (c₀ i) && v0 && v1)
              (xor (x (c₁ i) && v2 && v3)
                (xor (r i 0 && v0) (xor (r i 1 && v1) (xor (r i 2 && v2) (r i 3 && v3)))))))
        else 0) =
      Slots.scale ^ 6 * ∑ v1 : Bool, ∑ v2 : Bool,
        Slots.phase (xor (v1 && v2)
          (xor (x (c₀ i) && x (a i) && v1)
            (xor (x (c₁ i) && v2 && x (b i))
              (xor (r i 0 && x (a i)) (xor (r i 1 && v1) (xor (r i 2 && v2) (r i 3 && x (b i)))))))) := by
    rw [Finset.sum_eq_single (x (a i))]
    · simp only [true_and, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v1 _
      apply Finset.sum_congr rfl; intro v2 _
      rw [Finset.sum_eq_single (x (b i))]
      · simp
      · intro v3 _ hv3; simp [hv3]
      · simp
    · intro v0 _ hv0
      apply Finset.sum_eq_zero; intro v1 _
      apply Finset.sum_eq_zero; intro v2 _
      apply Finset.sum_eq_zero; intro v3 _
      simp [hv0]
    · simp
  simp only [e4, Equiv.coe_fn_symm_mk]
  rw [collapse]
  exact probe4_sum_exact (x (a i)) (x (b i)) (x (c₀ i)) (x (c₁ i)) (r i 0) (r i 1) (r i 2) (r i 3)

/-- Single 4-qubit probe physical circuit identity (specializing `probeBank_circuit_exact`
to `I = Unit`). -/
theorem probe4_circuit_exact {S : Type} [Fintype S] [DecidableEq S]
    (a b c₀ c₁ : S) (ψ : Ket S) (x : S → Bool) (r : Fin 4 → Bool) :
    run (parallel ([] : Program S) [allHLayer (Unit × Fin 4)])
        (NativeBank.action (probeBankCCZPoly (fun _ : Unit => c₀) (fun _ : Unit => c₁))
          (run [Scatter.layer (probeBankSource (fun _ : Unit => a) (fun _ : Unit => b))]
            (tensor ψ (run (probeBankPrep Unit) (Relay.vacuum (Unit × Fin 4))))))
        (Sum.elim x (Function.uncurry fun _ : Unit => r)) =
      ((1 / 4 : ℂ) * Slots.phase (probe4Exponent (x a) (x b) (x c₀) (x c₁)
        (r 0) (r 1) (r 2) (r 3))) * ψ x := by
  simpa using probeBank_circuit_exact (I := Unit)
    (fun _ => a) (fun _ => b) (fun _ => c₀) (fun _ => c₁) ψ x (fun _ => r)

end Probe4

/-! ## 4. Self-inverse 1-T-clock cubic switch stage -/

section CubicSwitch

variable {W : Type} [Fintype W] [DecidableEq W]

theorem cubic_switch_action (sw : Bank.Poly W) (hdeg : Bank.degreeLE sw 3) (ψ : Ket W) :
    run (Pivots.cubicBankClocks sw).program (cleanInput ψ) =
      cleanInput (NativeBank.action sw ψ) := by
  rw [Pivots.cubic_bank_clocks_program]
  exact CubicStage.exact_action sw hdeg ψ

theorem cubic_switch_self_inverse (sw : Bank.Poly W) (hdeg : Bank.degreeLE sw 3) (ψ : Ket W) :
    run (Pivots.cubicBankClocks sw).program
        (run (Pivots.cubicBankClocks sw).program (cleanInput ψ)) =
      cleanInput ψ := by
  rw [cubic_switch_action sw hdeg, cubic_switch_action sw hdeg]
  congr 1
  funext x
  simp only [NativeBank.action, ← mul_assoc]
  cases Bank.eval sw x <;> norm_num [Slots.phase]

/-- A self-inverse 1-T-clock `NamedClocks` pair `(start, stop)` realizing a cubic
Boolean sign bank on clean scratch, with `start = stop` and width `≤ 784 * sw.length`. -/
structure CubicSwitchPair (W : Type) [Fintype W] [DecidableEq W] (sw : Bank.Poly W) where
  Work : Type
  [finite : Fintype Work]
  [eq : DecidableEq Work]
  start : Pivots.NamedClocks (W ⊕ Work) 1
  stop : Pivots.NamedClocks (W ⊕ Work) 1
  same : start = stop
  action : ∀ ψ : Ket W, run start.program (cleanInput ψ) = cleanInput (NativeBank.action sw ψ)
  cancel : ∀ ψ : Ket W, run stop.program (run start.program (cleanInput ψ)) = cleanInput ψ
  width_bound : Fintype.card Work ≤ 784 * sw.length

attribute [instance] CubicSwitchPair.finite CubicSwitchPair.eq

/-- Wrap `TerminalCubicStage.cubicBankStage` into a self-inverse 1-T-clock pair. -/
def cubic_switch_pair (sw : Bank.Poly W) (hdeg : Bank.degreeLE sw 3) : CubicSwitchPair W sw where
  Work := CubicStage.Work sw
  start := Pivots.cubicBankClocks sw
  stop := Pivots.cubicBankClocks sw
  same := rfl
  action := cubic_switch_action sw hdeg
  cancel := cubic_switch_self_inverse sw hdeg
  width_bound := Pivots.cubic_bank_stage_width sw hdeg

/-- Self-inverse 1-T-clock cubic switch as a `FactorySplit` at any `budget : ℕ`:
`prepare = []`, `cleanup = []`, `finish = startCleanup = Pivots.cubicBankClocks sw`. -/
def cubic_switch_stage (sw : Bank.Poly W) (hdeg : Bank.degreeLE sw 3) (budget : ℕ) :
    FactorySplit (cleanInput (A := CubicStage.Work sw) (NativeBank.action sw (Relay.vacuum W)))
      budget true where
  prepare := []
  finish := Pivots.cubicBankClocks sw
  startCleanup := Pivots.cubicBankClocks sw
  cleanup := []
  prep_depth := Nat.zero_le _
  cleanup_depth := Nat.zero_le _
  cleanup_clocks _ := ExitClocks.nil
  prepared := by
    have hvac : Relay.vacuum (W ⊕ CubicStage.Work sw) = cleanInput (Relay.vacuum W) := by
      rw [Relay.vacuum, Relay.vacuum, clean_tensor, ← tensor_basis]
      congr 1; funext j; cases j <;> rfl
    rw [run_nil, hvac, cubic_switch_action sw hdeg]
  restored := by
    have hvac : Relay.vacuum (W ⊕ CubicStage.Work sw) = cleanInput (Relay.vacuum W) := by
      rw [Relay.vacuum, Relay.vacuum, clean_tensor, ← tensor_basis]
      congr 1; funext j; cases j <;> rfl
    rw [run_nil, ← cubic_switch_action sw hdeg, cubic_switch_self_inverse sw hdeg, hvac]

theorem cubic_switch_stage_same_clocks (sw : Bank.Poly W) (hdeg : Bank.degreeLE sw 3) (budget : ℕ) :
    (cubic_switch_stage sw hdeg budget).finish = (cubic_switch_stage sw hdeg budget).startCleanup :=
  rfl

theorem cubic_switch_stage_reverse_exit (sw : Bank.Poly W) (hdeg : Bank.degreeLE sw 3) (budget : ℕ) :
    ExitClocks (reverse (cubic_switch_stage sw hdeg budget).prepare) :=
  ExitClocks.nil

theorem cubic_switch_stage_entrance_clocks (sw : Bank.Poly W) (hdeg : Bank.degreeLE sw 3)
    {budget : ℕ} (hb : 1 ≤ budget) :
    Relay.EntrancePrefill.EntranceClocks budget (cubic_switch_stage sw hdeg budget).prepare :=
  Relay.EntrancePrefill.EntranceClocks.nil hb

theorem cubic_switch_stage_width (sw : Bank.Poly W) (hdeg : Bank.degreeLE sw 3) :
    Fintype.card (CubicStage.Work sw) ≤ 784 * sw.length :=
  Pivots.cubic_bank_stage_width sw hdeg

end CubicSwitch

end
end DepthReduction.Efficient.CliffordLink
