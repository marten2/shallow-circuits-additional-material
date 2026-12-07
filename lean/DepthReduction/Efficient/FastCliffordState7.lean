module

public import DepthReduction.Efficient.FastCliffordState
public import DepthReduction.NativeChoi

/-! # A 7-layer preparation of any Clifford state

Conjugating `CliffordFactor.decompose` by `J * ·ᵀ * J` places a Hadamard-free
factor first, followed by all-H, a second Hadamard-free factor, and a final
selected Hadamard mask. On `|0⟩`, the first Hadamard-free factor maps a Pauli
basis state to a single basis state `|y₀⟩` up to a unit phase; all-H turns
`|y₀⟩` into the uniform superposition with linear signs `character y₀`; and the
second Hadamard-free factor's linear permutation pulls `character y₀` back into
additional diagonal `S`-pair words appended to `ExteriorClifford.words b`.
The whole state preparation therefore takes `1 + 5 + 1 = 7` native layers.
-/

@[expose] public section

namespace DepthReduction.Efficient.FastCliffordState7

open Matrix Circuit LinearNetwork CliffordFactor GeneralClifford PauliRigidity

noncomputable section

section Factorization

variable {n : ℕ}

private def J (n : ℕ) : Tableau (Fin n) := hadamard (fun _ : Fin n => true)

private theorem J_eq : J n = fromBlocks (0 : Block (Fin n)) 1 1 0 := by
  unfold J hadamard
  rw [fromBlocks_inj]
  repeat' apply And.intro
  all_goals ext i j; by_cases h : i = j <;> simp [selected, h, Matrix.one_apply]

private theorem J_transpose : (J n)ᵀ = J n := by
  rw [J_eq, fromBlocks_transpose]
  simp

private theorem J_mul_J : J n * J n = 1 :=
  hadamard_twice (fun _ : Fin n => true)

private theorem J_symplectic : J n ∈ symplecticGroup (Fin n) CliffordFactor.K :=
  hadamard_symplectic (fun _ : Fin n => true)

private theorem J_conj_blocks (A B C D : Block (Fin n)) :
    J n * (fromBlocks A B C D)ᵀ * J n = fromBlocks Dᵀ Bᵀ Cᵀ Aᵀ := by
  rw [J_eq, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp

private theorem J_conj_mul (X Y : Tableau (Fin n)) :
    J n * (X * Y)ᵀ * J n = (J n * Yᵀ * J n) * (J n * Xᵀ * J n) := by
  rw [transpose_mul]
  calc
    J n * (Yᵀ * Xᵀ) * J n = J n * Yᵀ * 1 * Xᵀ * J n := by simp [Matrix.mul_assoc]
    _ = J n * Yᵀ * (J n * J n) * Xᵀ * J n := by rw [J_mul_J]
    _ = (J n * Yᵀ * J n) * (J n * Xᵀ * J n) := by simp [Matrix.mul_assoc]

private theorem J_conj_lower (L : Block (Fin n)) (hL : L.IsSymm) :
    J n * (lower L)ᵀ * J n = lower L := by
  unfold lower
  rw [J_conj_blocks]
  simpa using hL.eq

private theorem J_conj_upper (U : Block (Fin n)) (hU : U.IsSymm) :
    J n * (upper U)ᵀ * J n = upper U := by
  unfold upper
  rw [J_conj_blocks]
  simpa using hU.eq

private theorem J_conj_hadamard (m : Fin n → Bool) :
    J n * (hadamard m)ᵀ * J n = hadamard m := by
  unfold hadamard
  rw [J_conj_blocks]
  simp [selected]

private theorem inv_det_ne_zero (G : Block (Fin n)) (hG : G.det ≠ 0) : (G⁻¹).det ≠ 0 := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  intro h0
  have h1 : (G * G⁻¹).det = 1 := by rw [mul_nonsing_inv G hu, det_one]
  rw [det_mul, h0, mul_zero] at h1
  exact zero_ne_one h1

private theorem J_conj_linear (G : Block (Fin n)) (hG : G.det ≠ 0) :
    J n * (linear G)ᵀ * J n = linear G⁻¹ := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hut : IsUnit Gᵀ.det := by simpa using hu
  have inv_eq : Gᵀ⁻¹⁻¹ = Gᵀ := Matrix.inv_eq_right_inv (nonsing_inv_mul Gᵀ hut)
  unfold linear
  rw [J_conj_blocks]
  simp only [transpose_zero, transpose_nonsing_inv, transpose_transpose]
  rw [inv_eq]

private theorem hadamard_mul_self (a b : Fin n → Bool) :
    hadamard a * hadamard b = hadamard (fun i => xor (a i) (b i)) := by
  change fromBlocks _ _ _ _ * hadamard b = fromBlocks _ _ _ _
  rw [apply_hadamard, fromBlocks_inj]
  repeat' apply And.intro
  all_goals ext i j; by_cases h : i = j <;> cases ha : a i <;> cases hb : b i <;>
    simp_all [chooseCols, selected]

private theorem upper_eq_J_lower_J (U : Block (Fin n)) :
    upper U = J n * lower U * J n := by
  rw [J_eq, upper, lower, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- A state-preparation factorization `a ++ H_all ++ b ++ H_mask` with
Hadamard-free `a` and `b`, an all-H layer in between, and a selected final
Hadamard mask. -/
structure StateFactors (n : ℕ) where
  a : List (Gate (Fin n))
  b : List (Gate (Fin n))
  mask : Fin n → Bool
  aOK : ∀ g ∈ a, ExteriorClifford.allowed g
  bOK : ∀ g ∈ b, ExteriorClifford.allowed g

def StateFactors.gates (F : StateFactors n) : List (Gate (Fin n)) :=
  F.a ++ (hadamardLayer (fun _ : Fin n => true)).gates ++ F.b ++ (hadamardLayer F.mask).gates

theorem StateFactors.clifford_fixed (F : StateFactors n) :
    Seed.cliffordGates F.gates = F.gates := by
  apply cliffordGates_fixed
  intro g hg q eq
  subst g
  simp only [StateFactors.gates, List.mem_append] at hg
  have H_only (m : Fin n → Bool) : Gate.T q ∉ (hadamardLayer m).gates := by simp [hadamardLayer]
  rcases hg with ((h | h) | h) | h
  · exact F.aOK _ h
  · exact H_only _ h
  · exact F.bOK _ h
  · exact H_only _ h

/-- Every binary symplectic tableau factors as `a ++ H_all ++ b ++ H_mask`
with `a` and `b` Hadamard-free Clifford gate lists. -/
theorem state_factorization (T : Tableau (Fin n)) (ok : T ∈ symplecticGroup (Fin n) CliffordFactor.K) :
    ∃ F : StateFactors n, gateProduct F.gates = T := by
  let T' : Tableau (Fin n) := J n * Tᵀ * J n
  have ok' : T' ∈ symplecticGroup (Fin n) CliffordFactor.K :=
    (symplecticGroup (Fin n) CliffordFactor.K).mul_mem
      ((symplecticGroup (Fin n) CliffordFactor.K).mul_mem J_symplectic (SymplecticGroup.transpose_mem ok))
      J_symplectic
  obtain ⟨m, G, L, U, hG, hL, hU, hdec⟩ := decompose T' ok'
  have recover : J n * T'ᵀ * J n = T := by
    calc
      J n * T'ᵀ * J n = J n * (J n * Tᵀ * J n)ᵀ * J n := rfl
      _ = (J n * (J n)ᵀ) * T * ((J n)ᵀ * J n) := by
        simp [transpose_mul, Matrix.mul_assoc]
      _ = T := by rw [J_transpose, J_mul_J, one_mul, mul_one]
  have factored : T = hadamard (fun i => xor (m i) true) * lower U * J n * (linear G⁻¹ * lower L) := by
    rw [← recover, hdec]
    rw [J_conj_mul, J_conj_mul, J_conj_mul]
    rw [J_conj_hadamard, J_conj_upper U hU, J_conj_linear G hG, J_conj_lower L hL]
    rw [upper_eq_J_lower_J U, ← hadamard_mul_self m (fun _ => true)]
    simp [J, Matrix.mul_assoc]
  obtain ⟨a₁, ha₁, ea₁⟩ := realizes_linear G⁻¹ (inv_det_ne_zero G hG)
  obtain ⟨a₂, ha₂, ea₂⟩ := realizes_lower L hL
  obtain ⟨b, hb, eb⟩ := realizes_lower U hU
  let a := a₂ ++ a₁
  have ha : ∀ g ∈ a, ExteriorClifford.allowed g := fun g hg =>
    (List.mem_append.mp hg).elim (ha₂ g) (ha₁ g)
  have ea : gateProduct a = linear G⁻¹ * lower L := by
    rw [product_append, ea₁, ea₂]
  refine ⟨⟨a, b, fun i => xor (m i) true, ha, hb⟩, ?_⟩
  rw [StateFactors.gates, product_append, product_append, product_append,
    hadamard_product, hadamard_product]
  dsimp only
  rw [ea, eb, factored]
  simp [J, Matrix.mul_assoc]

theorem choose_state_factors (gs : List (Gate (Fin n))) :
    ∃ F : StateFactors n, gateProduct F.gates = gateProduct gs := by
  apply state_factorization
  rw [← product_eq_rows]
  apply folded_symplectic
  have id_rows : matrix (fun i : Seed.Coord n => [i]) = 1 := by
    ext i j
    cases i <;> cases j <;> simp [matrix, entry, coord, Matrix.one_apply]
  rw [id_rows]
  exact Submonoid.one_mem _

end Factorization

section CharacterPullback

variable {n : ℕ}

private def phaseOfBit (k : LinearNetwork.K) : ℂ :=
  Slots.phase (decide (k = 1))

private theorem phaseOfBit_add (u v : LinearNetwork.K) :
    phaseOfBit (u + v) = phaseOfBit u * phaseOfBit v := by
  have h (t : LinearNetwork.K) : t = 0 ∨ t = 1 := by decide +revert
  have h11 : (1 : LinearNetwork.K) + 1 = 0 := by decide
  rcases h u with rfl | rfl <;> rcases h v with rfl | rfl <;>
    simp [h11, phaseOfBit, Slots.phase]

private theorem phaseOfBit_prod {ι : Type*} (s : Finset ι) (f : ι → LinearNetwork.K) :
    (∏ i ∈ s, phaseOfBit (f i)) = phaseOfBit (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [phaseOfBit, Slots.phase]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, phaseOfBit_add]

private theorem phase_and_eq_phaseOfBit (a b : Bool) :
    Slots.phase (a && b) = phaseOfBit ((if a then (1 : LinearNetwork.K) else 0) *
      (if b then 1 else 0)) := by
  cases a <;> cases b <;> rfl

/-- Pull back a linear character `x ↦ character y₀ (backward F x)` along the
binary linear equivalence `F`. -/
def pullBackChar (F : LinearNetwork.Map (Fin n)) (y₀ : Bits n) : Bits n :=
  fun j => decide ((∑ i : Fin n, encode y₀ i * F (Pi.single j 1) i) = 1)

theorem encode_pullBackChar (F : LinearNetwork.Map (Fin n)) (y₀ : Bits n) (j : Fin n) :
    encode (pullBackChar F y₀) j = ∑ i : Fin n, encode y₀ i * F (Pi.single j 1) i := by
  have h (a : LinearNetwork.K) : (if decide (a = 1) then (1 : LinearNetwork.K) else 0) = a := by
    decide +revert
  exact h _

theorem character_backward (F : LinearNetwork.Map (Fin n)) (y₀ x : Bits n) :
    Seed.Native.character y₀ (backward F x) = Seed.Native.character (pullBackChar F y₀) x := by
  have to_phase (a b : Bits n) :
      Seed.Native.character a b = phaseOfBit (∑ i : Fin n, encode a i * encode b i) := by
    rw [← phaseOfBit_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact phase_and_eq_phaseOfBit (a i) (b i)
  rw [to_phase, to_phase]
  congr 1
  have expand : encode x = ∑ j : Fin n, (encode x j) • Pi.single j (1 : LinearNetwork.K) := by
    rw [← Finset.univ_sum_single (encode x)]
    apply Finset.sum_congr rfl
    intro j _
    funext a
    by_cases h : a = j <;> simp [Pi.single_apply, h]
  have back_eval (i : Fin n) :
      encode (backward F x) i = ∑ j : Fin n, encode x j * F (Pi.single j 1) i := by
    rw [encode_backward]
    conv_lhs => rw [expand, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ i : Fin n, encode y₀ i * encode (backward F x) i
        = ∑ i : Fin n, ∑ j : Fin n, encode y₀ i * (encode x j * F (Pi.single j 1) i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [back_eval i, Finset.mul_sum]
    _ = ∑ j : Fin n, ∑ i : Fin n, encode y₀ i * (encode x j * F (Pi.single j 1) i) :=
          Finset.sum_comm
    _ = ∑ j : Fin n, (∑ i : Fin n, encode y₀ i * F (Pi.single j 1) i) * encode x j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = ∑ j : Fin n, encode (pullBackChar F y₀) j * encode x j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [encode_pullBackChar]

/-- Realize `Z`-signs `character c` as duplicate single-wire `S` words. -/
def zWords (c : Bits n) : List (ExteriorClifford.Word (Fin n)) :=
  ((List.finRange n).filter c).flatMap fun j => [.inl j, .inl j]

private theorem value_append {A : Type*} (u v : List (ExteriorClifford.Word A)) (x : A → Bool) :
    ExteriorClifford.value (u ++ v) x = ExteriorClifford.value u x * ExteriorClifford.value v x := by
  simp [ExteriorClifford.value]

theorem value_zWords (c x : Bits n) :
    ExteriorClifford.value (zWords c) x = Seed.Native.character c x := by
  have single (j : Fin n) :
      ExteriorClifford.value ([.inl j, .inl j] : List (ExteriorClifford.Word (Fin n))) x =
        Slots.phase (x j) := by
    cases h : x j <;> norm_num [ExteriorClifford.value, ExteriorClifford.bits, ExteriorClifford.s,
      Slots.phase, h, Complex.I_mul_I]
  have go (ls : List (Fin n)) :
      ExteriorClifford.value ((ls.filter c).flatMap fun j => [.inl j, .inl j]) x =
        (ls.map fun j => Slots.phase (c j && x j)).prod := by
    induction ls with
    | nil => rfl
    | cons j ls ih =>
      cases hc : c j with
      | false =>
        simp [hc, Slots.phase, ih]
      | true =>
        rw [List.filter_cons_of_pos hc, List.flatMap_cons, value_append, single, ih,
          List.map_cons, List.prod_cons, hc, Bool.true_and]
  rw [zWords, go]
  change ((List.finRange n).map (fun j => Slots.phase (c j && x j))).prod =
    ∏ j : Fin n, Slots.phase (c j && x j)
  rw [← Finset.prod_map_toList]
  have hperm : (List.finRange n).Perm Finset.univ.toList := by
    apply List.perm_ext_iff_of_nodup (List.nodup_finRange n) (Finset.nodup_toList _) |>.mpr
    intro i
    simp
  exact (hperm.map (fun j => Slots.phase (c j && x j))).prod_eq

end CharacterPullback

section Compile7

variable {n : ℕ}

structure StateSynthesis (p : Program (Fin n)) where
  factors : StateFactors n
  x : Bits n
  z : Bits n
  phase : ℂ
  unit_phase : ‖phase‖ = 1
  corrected : ∀ ψ, sweep factors.gates (pauli x z ψ) = phase • run p ψ

theorem state_synthesis_exists (p : Program (Fin n)) (hp : IsClifford p) :
    Nonempty (StateSynthesis p) := by
  let gs := p.flatMap Layer.gates
  obtain ⟨F, eq⟩ := choose_state_factors gs
  have gfix := clifford_flatten p hp
  obtain ⟨a, b, c, norm, correct⟩ := PhaseLift.compare (serial gs) (serial F.gates)
    (common_x gs F.gates gfix F.clifford_fixed eq.symm)
    (common_z gs F.gates gfix F.clifford_fixed eq.symm)
  exact ⟨⟨F, a, b, c, norm, fun ψ => by
    rw [HadamardFree.flatten_run]
    simpa only [run_serial, gs] using correct ψ⟩⟩

def synthesize7 (p : Program (Fin n)) (hp : IsClifford p) : StateSynthesis p :=
  Classical.choice (state_synthesis_exists p hp)

/-- The diagonal phase words for the 7-layer Clifford state preparation:
the compressed phases of `b` plus the pulled-back linear character from `a` and `H_all`. -/
def stateWords (p : Program (Fin n)) (hp : IsClifford p) : List (ExteriorClifford.Word (Fin n)) :=
  let s := synthesize7 p hp
  let y₀ := backward (layerMap s.factors.a).symm s.x
  ExteriorClifford.words s.factors.b ++ zWords (pullBackChar (layerMap s.factors.b) y₀)

/-- Prepare any `n`-qubit Clifford state from `|0⟩` in 7 native layers using
only `FastCliffordPhase.Work (Fin n)` clean workspace qubits. -/
def compile7 (p : Program (Fin n)) (hp : IsClifford p) :
    Program (Fin n ⊕ FastCliffordPhase.Work (Fin n)) :=
  let s := synthesize7 p hp
  parallel [hadamardLayer (fun _ : Fin n => true)] [] ++
    FastCliffordPhase.compile (stateWords p hp) ++
    parallel [hadamardLayer s.factors.mask] []

theorem compile7_depth (p : Program (Fin n)) (hp : IsClifford p) :
    depth (compile7 p hp) = 7 := by
  unfold compile7
  simp only [depth, List.length_append]
  change depth (parallel [hadamardLayer (fun _ : Fin n => true)] ([] : Program (FastCliffordPhase.Work (Fin n)))) +
    depth (FastCliffordPhase.compile (stateWords p hp)) +
    depth (parallel [hadamardLayer (synthesize7 p hp).factors.mask] ([] : Program (FastCliffordPhase.Work (Fin n)))) = 7
  rw [parallel_depth, parallel_depth, FastCliffordPhase.compile_depth]
  rfl

private theorem serial_flatMap {A : Type*} [DecidableEq A] (gs : List (Gate A)) :
    (serial gs).flatMap Layer.gates = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [serial, List.map_cons, List.flatMap_cons, List.singleton_append]
    exact congrArg (g :: ·) ih

private theorem serial_allowed {gs : List (Gate (Fin n))} (h : ∀ g ∈ gs, ExteriorClifford.allowed g) :
    ∀ l ∈ serial gs, ∀ g ∈ l.gates, ExteriorClifford.allowed g := by
  intro l hl g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  exact List.mem_singleton.mp hg ▸ h q hq

private theorem exterior_to_hadamardFree {g : Gate (Fin n)} (h : ExteriorClifford.allowed g) :
    HadamardFree.allowed g := by
  cases g <;> simp_all [ExteriorClifford.allowed, HadamardFree.allowed]

private theorem hadamardLayer_all_basis (b y : Bits n) :
    sweep (hadamardLayer (fun _ : Fin n => true)).gates (NativeBank.basis b) y =
      Slots.scale ^ n * Seed.Native.character b y := by
  have eq_allH :
      sweep (hadamardLayer (fun _ : Fin n => true)).gates (NativeBank.basis b) =
        sweep (Seed.Native.allH n).gates (NativeBank.basis b) := by
    rw [NativePauli.basis_product, Seed.Native.allH, NativePauli.layer_product]
    let qs := (Finset.univ.filter (fun _ : Fin n => true)).toList
    have h1 := NativePauli.sweep_product .H qs (Finset.nodup_toList _)
      (fun i => NativePauli.localBasis (b i))
    change sweep (qs.map Gate.H) _ = _
    rw [show qs.map Gate.H = qs.map NativePauli.Kind.H.gate from rfl, h1]
    apply congrArg NativePauli.product
    funext i
    have hi : i ∈ qs := by simp [qs]
    simp [hi]
  rw [eq_allH, Seed.Native.hadamard_basis]

private theorem hadamardLayer_all_zero (y : Bits n) :
    sweep (hadamardLayer (fun _ : Fin n => true)).gates (NativeBank.basis (fun _ : Fin n => false)) y =
      Slots.scale ^ n := by
  rw [hadamardLayer_all_basis]
  have hc : Seed.Native.character (fun _ : Fin n => false) y = 1 := by
    simp [Seed.Native.character, Slots.phase]
  rw [hc, mul_one]

private theorem pauli_basis_zero (x₀ z₀ : Bits n) :
    pauli x₀ z₀ (NativeBank.basis (fun _ : Fin n => false)) =
      weight z₀ x₀ • NativeBank.basis x₀ := by
  classical
  funext y
  have test : shift x₀ y = (fun _ => false) ↔ y = x₀ := by
    simp [shift, funext_iff]
  simp only [pauli, NativeBank.basis, test, Pi.smul_apply, smul_eq_mul]
  by_cases h : y = x₀
  · simp [h]
  · simp [h]

private theorem norm_weight (z₀ x₀ : Bits n) : ‖weight z₀ x₀‖ = 1 := by
  rw [weight, norm_prod]
  apply Finset.prod_eq_one
  intro i _
  cases z₀ i <;> cases x₀ i <;> simp [Slots.phase]

private theorem norm_hadamardFree_weight (gs : List (Gate (Fin n)))
    (h : ∀ g ∈ gs, ExteriorClifford.allowed g) (x : Bits n) :
    ‖HadamardFree.weight (HadamardFree.events gs) x‖ = 1 := by
  have es_s : ∀ e ∈ HadamardFree.events gs, e.kind = .S := by
    induction gs with
    | nil => simp [HadamardFree.events]
    | cons g gs ih =>
      have ht := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
      cases g with
      | H a => exact False.elim (h (.H a) (by simp))
      | T a => exact False.elim (h (.T a) (by simp))
      | S a => simpa [HadamardFree.events] using ht
      | cnot a b ne | fanout a b ne => exact ht
  have prod_norm (es : List (HadamardFree.Event (Fin n))) (hs : ∀ e ∈ es, e.kind = .S) :
      ‖HadamardFree.weight es x‖ = 1 := by
    induction es with
    | nil => simp [HadamardFree.weight]
    | cons e es ih =>
      have he := hs e (by simp)
      have htail := ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))
      change ‖e.kind.factor (backward e.linear x e.wire) * HadamardFree.weight es x‖ = 1
      rw [norm_mul, he, htail, mul_one]
      cases backward e.linear x e.wire <;>
        simp [PhaseLayer.Kind.factor, PhaseLayer.Kind.root]
  exact prod_norm _ es_s

private theorem backward_eq_iff (F : LinearNetwork.Map (Fin n)) (x y : Bits n) :
    backward F y = x ↔ y = backward F.symm x := by
  constructor <;> intro h <;> apply encode_inj
  · have := congrArg (fun u => F.symm (encode u)) h
    simpa [encode_backward] using this
  · have := congrArg (fun u => F (encode u)) h
    simpa [encode_backward] using this

private theorem sweep_a_basis (gs : List (Gate (Fin n)))
    (h : ∀ g ∈ gs, ExteriorClifford.allowed g) (x₀ : Bits n) :
    let y₀ := backward (layerMap gs).symm x₀
    sweep gs (NativeBank.basis x₀) =
      HadamardFree.weight (HadamardFree.events gs) y₀ • NativeBank.basis y₀ := by
  classical
  intro y₀
  funext y
  rw [HadamardFree.normal_form gs (fun g hg => exterior_to_hadamardFree (h g hg))]
  simp only [NativeBank.basis, backward_eq_iff, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = y₀
  · simp [hy, y₀]
  · simp [hy, y₀]

private theorem clean_smul {Q W : Type} [Fintype W] (c : ℂ) (ψ : Ket Q) :
    cleanInput (A := W) (c • ψ) = c • cleanInput ψ := by
  funext x
  simp [cleanInput, Pi.smul_apply, smul_eq_mul, mul_ite]

theorem compile7_exact (p : Program (Fin n)) (hp : IsClifford p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      run (compile7 p hp) (cleanInput (NativeBank.basis (fun _ : Fin n => false))) =
        c • cleanInput (run p (NativeBank.basis (fun _ : Fin n => false))) := by
  let s := synthesize7 p hp
  let F := s.factors
  let zero := NativeBank.basis (fun _ : Fin n => false)
  let y₀ := backward (layerMap F.a).symm s.x
  let α : ℂ := weight s.z s.x * HadamardFree.weight (HadamardFree.events F.a) y₀
  have hα : ‖α‖ = 1 := by
    rw [norm_mul, norm_weight, norm_hadamardFree_weight F.a F.aOK y₀, mul_one]
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hα; exact zero_ne_one hα
  let c : ℂ := α⁻¹ * s.phase
  have hc : ‖c‖ = 1 := by
    rw [norm_mul, norm_inv, hα, inv_one, one_mul, s.unit_phase]
  refine ⟨c, hc, ?_⟩
  have step1 :
      run (parallel [hadamardLayer (fun _ : Fin n => true)] ([] : Program (FastCliffordPhase.Work (Fin n))))
        (cleanInput zero) = cleanInput (fun _ : Bits n => Slots.scale ^ n) := by
    rw [logical_action]
    apply congrArg cleanInput
    funext x
    exact hadamardLayer_all_zero x
  have step2 :
      (fun x : Bits n => ExteriorClifford.value (stateWords p hp) x * Slots.scale ^ n) =
        sweep F.b (sweep (hadamardLayer (fun _ : Fin n => true)).gates (NativeBank.basis y₀)) := by
    have norm_b := FastCliffordState.normalized (serial F.b) (serial_allowed F.bOK)
      (sweep (hadamardLayer (fun _ : Fin n => true)).gates (NativeBank.basis y₀))
    rw [serial_flatMap, run_serial] at norm_b
    rw [← norm_b]
    funext x
    rw [hadamardLayer_all_basis, stateWords]
    dsimp only [s, F, y₀]
    rw [value_append, value_zWords, ← character_backward]
    ring
  have sweep_smul (gs : List (Gate (Fin n))) (z : ℂ) (φ : Ket (Fin n)) :
      sweep gs (z • φ) = z • sweep gs φ := by
    rw [← linearSweep_apply, map_smul, linearSweep_apply]
  have core :
      sweep (hadamardLayer F.mask).gates
          (sweep F.b (sweep (hadamardLayer (fun _ : Fin n => true)).gates (NativeBank.basis y₀))) =
        c • run p zero := by
    have total := s.corrected zero
    rw [StateFactors.gates, sweep_append, sweep_append, sweep_append] at total
    rw [pauli_basis_zero, sweep_smul, sweep_a_basis F.a F.aOK s.x, smul_smul,
      sweep_smul, sweep_smul, sweep_smul] at total
    change α • sweep (hadamardLayer F.mask).gates
      (sweep F.b (sweep (hadamardLayer (fun _ : Fin n => true)).gates (NativeBank.basis y₀))) =
      s.phase • run p zero at total
    have := congrArg (α⁻¹ • ·) total
    simpa only [smul_smul, inv_mul_cancel₀ hα_ne, one_smul, c] using this
  unfold compile7
  rw [run_append, run_append, step1, FastCliffordPhase.exact_action, step2,
    logical_action, run_singleton, core, clean_smul]

end Compile7

section OriginalWork

variable {n : ℕ}

/-- The remaining workspace summands of `FastCliffordState.Work p hp` unused by `compile7`. -/
abbrev UnusedWork (p : Program (Fin n)) (hp : IsClifford p) :=
  Fin n ⊕
    (FastLinearTransport.Work (layerMap ((serial (synthesize p hp).factors.a).flatMap Layer.gates)) ⊕
      FastCliffordState.FactorWork (serial (synthesize p hp).factors.b))

instance unusedWorkEq (p : Program (Fin n)) (hp : IsClifford p) :
    DecidableEq (UnusedWork p hp) := by
  unfold UnusedWork
  infer_instance

instance unusedWorkFinite (p : Program (Fin n)) (hp : IsClifford p) :
    Fintype (UnusedWork p hp) := by
  unfold UnusedWork
  infer_instance

/-- Explicit equivalence splitting `FastCliffordState.Work p hp` into the
`FastCliffordPhase.Work (Fin n)` used by `compile7` and the unused remainder. -/
def embedWorkLayout (p : Program (Fin n)) (hp : IsClifford p) :
    FastCliffordPhase.Work (Fin n) ⊕ UnusedWork p hp ≃ FastCliffordState.Work p hp where
  toFun
    | .inl w => .inr (.inl (.inr w))
    | .inr (.inl i) => .inl i
    | .inr (.inr (.inl l)) => .inr (.inl (.inl l))
    | .inr (.inr (.inr r)) => .inr (.inr r)
  invFun
    | .inl i => .inr (.inl i)
    | .inr (.inl (.inl l)) => .inr (.inr (.inl l))
    | .inr (.inl (.inr w)) => .inl w
    | .inr (.inr r) => .inr (.inr (.inr r))
  left_inv x := by rcases x with w | i | (l | r) <;> rfl
  right_inv x := by rcases x with i | ((l | w) | r) <;> rfl

/-- Embed `compile7` into the workspace of `FastCliffordState.compile`, padding
all unused workspace wires with idle `[]`. -/
def compile7OriginalWork (p : Program (Fin n)) (hp : IsClifford p) :
    Program (Fin n ⊕ FastCliffordState.Work p hp) :=
  let e := (Equiv.sumAssoc (Fin n) (FastCliffordPhase.Work (Fin n)) (UnusedWork p hp)).trans
    (Equiv.sumCongr (Equiv.refl (Fin n)) (embedWorkLayout p hp))
  (parallel (compile7 p hp) ([] : Program (UnusedWork p hp))).map (Layer.rename e.toEmbedding)

theorem compile7_original_work_depth (p : Program (Fin n)) (hp : IsClifford p) :
    depth (compile7OriginalWork p hp) = 7 := by
  unfold compile7OriginalWork
  change (List.map _ _).length = 7
  rw [List.length_map]
  change depth (parallel (compile7 p hp) ([] : Program (UnusedWork p hp))) = 7
  rw [parallel_depth, compile7_depth]
  rfl

private theorem relabel_work {A X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (ψ : Ket A) :
    relabel (Equiv.sumCongr (Equiv.refl A) e) (cleanInput ψ) = cleanInput ψ := by
  funext x
  have h : (∀ a, x (.inr (e a)) = false) ↔ ∀ b, x (.inr b) = false :=
    ⟨fun h b => by simpa using h (e.symm b), fun h a => h (e a)⟩
  change (if ∀ a, x (.inr (e a)) = false then ψ (x ∘ Sum.inl) else 0) = _
  simp only [cleanInput, h]

private theorem embed_clean {A U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (e : U ⊕ V ≃ W) (ψ : Ket A) :
    relabel ((Equiv.sumAssoc A U V).trans (Equiv.sumCongr (Equiv.refl A) e))
      (tensor (cleanInput (A := U) ψ) (NativeBank.basis (fun _ : V => false))) =
      cleanInput (A := W) ψ := by
  rw [← clean_tensor (A := V) (cleanInput (A := U) ψ)]
  have step : relabel ((Equiv.sumAssoc A U V).trans (Equiv.sumCongr (Equiv.refl A) e))
      (cleanInput (A := V) (cleanInput (A := U) ψ)) =
      relabel (Equiv.sumCongr (Equiv.refl A) e)
        (relabel (Equiv.sumAssoc A U V) (cleanInput (A := V) (cleanInput (A := U) ψ))) := by
    funext x
    simp [relabel, Function.comp_def]
  rw [step, nested_input, relabel_work]

private theorem compile7_original_work_clean_exact (p : Program (Fin n)) (hp : IsClifford p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      run (compile7OriginalWork p hp) (cleanInput (NativeBank.basis (fun _ : Fin n => false))) =
        c • cleanInput (run p (NativeBank.basis (fun _ : Fin n => false))) := by
  let zero := NativeBank.basis (fun _ : Fin n => false)
  let e := (Equiv.sumAssoc (Fin n) (FastCliffordPhase.Work (Fin n)) (UnusedWork p hp)).trans
    (Equiv.sumCongr (Equiv.refl (Fin n)) (embedWorkLayout p hp))
  obtain ⟨c, cn, act⟩ := compile7_exact p hp
  refine ⟨c, cn, ?_⟩
  rw [compile7OriginalWork, ← embed_clean (embedWorkLayout p hp) zero, rename_run,
    parallel_run, act, run_nil]
  have smul_tensor : tensor (c • cleanInput (A := FastCliffordPhase.Work (Fin n)) (run p zero))
      (NativeBank.basis (fun _ : UnusedWork p hp => false)) =
      c • tensor (cleanInput (A := FastCliffordPhase.Work (Fin n)) (run p zero))
        (NativeBank.basis (fun _ : UnusedWork p hp => false)) := by
    funext x
    simp [tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [smul_tensor]
  change relabel e (c • _) = _
  have relabel_smul : relabel e (c • tensor (cleanInput (A := FastCliffordPhase.Work (Fin n)) (run p zero))
      (NativeBank.basis (fun _ : UnusedWork p hp => false))) =
      c • relabel e (tensor (cleanInput (A := FastCliffordPhase.Work (Fin n)) (run p zero))
        (NativeBank.basis (fun _ : UnusedWork p hp => false))) := rfl
  rw [relabel_smul, embed_clean]

theorem compile7_original_work_exact (p : Program (Fin n)) (hp : IsClifford p) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      run (compile7OriginalWork p hp) (cleanInput (NativeBank.basis (fun _ : Fin n => false))) =
        ζ • run (FastCliffordState.compile p hp) (cleanInput (NativeBank.basis (fun _ : Fin n => false))) := by
  obtain ⟨c, hc, h7⟩ := compile7_original_work_clean_exact p hp
  obtain ⟨c₀, hc₀, h36⟩ := FastCliffordState.compile_exact p hp
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc₀; exact zero_ne_one hc₀
  refine ⟨c * c₀⁻¹, by rw [norm_mul, norm_inv, hc, hc₀, inv_one, mul_one], ?_⟩
  rw [h7, h36, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]

variable {Q : Type} [DecidableEq Q] [Fintype Q]

/-- Prepare a Clifford state on an arbitrary finite register in 7 layers on the
original `FastCliffordState.WorkW` workspace. -/
def compileW7OriginalWork (p : Program Q) (hp : IsClifford p) :
    Program (Q ⊕ FastCliffordState.WorkW p hp) :=
  let e := Equiv.sumCongr (Fintype.equivFin Q).symm (Equiv.refl (FastCliffordState.WorkW p hp))
  (compile7OriginalWork (numbered p) (numbered_clifford hp)).map (Layer.rename e.toEmbedding)

theorem compileW7_original_work_depth (p : Program Q) (hp : IsClifford p) :
    depth (compileW7OriginalWork p hp) = 7 := by
  simpa [compileW7OriginalWork, depth] using
    compile7_original_work_depth (numbered p) (numbered_clifford hp)

theorem compileW7_clean_exact (p : Program Q) (hp : IsClifford p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      run (compileW7OriginalWork p hp) (cleanInput (NativeBank.basis (fun _ : Q => false))) =
        c • cleanInput (run p (NativeBank.basis (fun _ : Q => false))) := by
  let e := Fintype.equivFin Q
  let layout := Equiv.sumCongr e.symm (Equiv.refl (FastCliffordState.WorkW p hp))
  let zero := NativeBank.basis (fun _ : Q => false)
  have back (ψ : Ket Q) : relabel layout (cleanInput (relabel e ψ)) = cleanInput ψ := by
    funext x
    simp [layout, relabel, cleanInput, Function.comp_def]
  have basis_eq : relabel e zero = NativeBank.basis (fun _ => false) := by
    classical
    funext x
    have test : x ∘ e = (fun _ : Q => false) ↔ x = fun _ => false := by
      constructor
      · intro h
        funext j
        obtain ⟨i, rfl⟩ := e.surjective j
        exact congrFun h i
      · rintro rfl
        rfl
    simp only [relabel, zero, NativeBank.basis, test]
    split <;> rfl
  have ren : run (numbered p) (relabel e zero) = relabel e (run p zero) := rename_run ..
  obtain ⟨c, cn, act⟩ := compile7_original_work_clean_exact (numbered p) (numbered_clifford hp)
  refine ⟨c, cn, ?_⟩
  change run (List.map (Layer.rename layout.toEmbedding) _) (cleanInput zero) = _
  rw [← back zero, rename_run, basis_eq, act, ← basis_eq, ren]
  funext x
  exact congrArg (c * ·) (congrFun (back (run p zero)) x)

theorem compileW7_original_work_exact (p : Program Q) (hp : IsClifford p) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      run (compileW7OriginalWork p hp) (cleanInput (NativeBank.basis (fun _ : Q => false))) =
        ζ • run (FastCliffordState.compileW p hp) (cleanInput (NativeBank.basis (fun _ : Q => false))) := by
  obtain ⟨c, hc, h7⟩ := compileW7_clean_exact p hp
  obtain ⟨c₀, hc₀, h36⟩ := FastCliffordState.compileW_exact p hp
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc₀; exact zero_ne_one hc₀
  refine ⟨c * c₀⁻¹, by rw [norm_mul, norm_inv, hc, hc₀, inv_one, mul_one], ?_⟩
  rw [h7, h36, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]

end OriginalWork

end
end DepthReduction.Efficient.FastCliffordState7
