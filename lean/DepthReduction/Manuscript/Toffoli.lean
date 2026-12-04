module

public import DepthReduction.Manuscript.Basic
public import DepthReduction.SeedBranch
public import DepthReduction.GeneralClifford

/-! # Selinger's `T`-depth-one Toffoli (`cor:main-from-hd`)

`cor:main-from-hd` replaces every `T^{±1}` gate on a data wire `q` of the
source by a Toffoli `s ← f ∧ q` on a flag `f` and a fresh scratch `s`,
followed by `T^{±1}` on `s` and an uncomputing Toffoli. Each Toffoli is
Selinger's `T`-depth-one circuit with four clean auxiliary qubits
(`[selinger13]`, cited in `cor:main-from-hd` and `rem:explicit-depth`); the
parity identity it rests on is the `k = 3` case of the identity in the proof
of `lem:catalyst`:

`f + q + s - (f⊕q) - (f⊕s) - (q⊕s) + (f⊕q⊕s) = 4 f q s`.

A Selinger block (`Block`) consists of seven distinct wires
`(f, q, s, a₀, a₁, a₂, a₃)`. The encoder `enc` writes the four parities
`a = (f⊕q, f⊕s, q⊕s, f⊕q⊕s)` onto clean auxiliaries with three fanout layers
`f → {a₀,a₁,a₃}`, `q → {a₀,a₂,a₃}`, `s → {a₁,a₂,a₃}`; the decoder `dec` is the
same program (the three fanouts commute and are involutions). The `T`-layer
in between is the rotation `pattern`: `T` on `f, q, s, a₃` and `T†` on
`a₀, a₁, a₂`; by `selinger_phase` it multiplies a basis state by
`(-1)^{f q s}` (`ccz_exact`). Conjugating by `H` on the target gives the
Toffoli (`toffoli_exact`, from `hadamard_phase_hadamard` in `Basic`).

Everything is stated for a `Family` of pairwise disjoint blocks acting in
parallel, as in `cor:main-from-hd` ("their replacements run in parallel on
disjoint triples `(f,q,s)`, each paired with its own four clean Toffoli
auxiliaries"). Since the native gate set has no `T†`, the `T`-layer is a
rotation map `W → Seed.Rotation` applied semantically by `rotateOn`, exactly
as in `Source.rotate`.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Toffoli

open Circuit Slots

/-! ## The parity identity -/

/-- The seven bits seen by the `T`-layer: `(f, q, s, f⊕q, f⊕s, q⊕s, f⊕q⊕s)`. -/
def encBits (f q s : Bool) : Fin 7 → Bool :=
  ![f, q, s, xor f q, xor f s, xor q s, xor (xor f q) s]

/-- Selinger's rotation pattern: `T` on `f, q, s, a₃` and `T†` on `a₀, a₁, a₂`. -/
def pattern : Fin 7 → Seed.Rotation :=
  ![.T, .T, .T, .invT, .invT, .invT, .T]

/-- `f + q + s - (f⊕q) - (f⊕s) - (q⊕s) + (f⊕q⊕s) ≡ 4 f q s (mod 8)`. -/
theorem selinger_exponent (f q s : Bool) :
    let g := fun i => Seed.angle (pattern i) * Teleportation.bit (encBits f q s i)
    g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 = 4 * Teleportation.bit (f && q && s) := by
  revert f q s
  decide

private theorem rootPhase_sum (g : Fin 7 → Teleportation.Exponent) :
    ∏ i : Fin 7, Seed.rootPhase (g i) =
      Seed.rootPhase (g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6) := by
  simp only [Fin.prod_univ_seven, Seed.root_add]

/-- The `T`-layer of Selinger's circuit applies `(-1)^{f q s}`. -/
theorem selinger_phase (f q s : Bool) :
    ∏ i : Fin 7, Seed.rotWeight (pattern i) (encBits f q s i) = phase (f && q && s) := by
  unfold Seed.rotWeight
  rw [rootPhase_sum]
  exact (congrArg Seed.rootPhase (selinger_exponent f q s)).trans (Seed.root_sign _)

/-! ## Blocks and families -/

/-- A Selinger block: seven distinct wires, `0 = f` (flag), `1 = q` (data),
`2 = s` (target), `3, 4, 5, 6 = a₀, a₁, a₂, a₃` (clean auxiliaries). -/
structure Block (W : Type*) where
  wire : Fin 7 ↪ W

/-- Targets of the `k`-th encoding fanout (`k = 0, 1, 2` controlled by `f, q, s`). -/
def encTargets : Fin 3 → Finset (Fin 7) :=
  ![{3, 4, 6}, {3, 5, 6}, {4, 5, 6}]

/-- The control of the `k`-th encoding fanout. -/
def encControl (k : Fin 3) : Fin 7 := Fin.castLE (by decide) k

theorem encControl_not_mem (k : Fin 3) : encControl k ∉ encTargets k := by
  revert k; decide

variable {W : Type*} [DecidableEq W]

/-- The `k`-th encoding fanout of a block. -/
def encGate (B : Block W) (k : Fin 3) : Gate W :=
  .fanout (B.wire (encControl k)) ((encTargets k).map B.wire)
    (by rw [Finset.mem_map' B.wire]; exact encControl_not_mem k)

theorem encGate_support (B : Block W) (k : Fin 3) (w : W) (hw : w ∈ (encGate B k).support) :
    ∃ i, B.wire i = w := by
  simp only [encGate, Gate.support, Finset.mem_insert, Finset.mem_map] at hw
  rcases hw with rfl | ⟨i, -, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨i, rfl⟩

/-- Pairwise disjoint Selinger blocks indexed by a finite type, acting in parallel. -/
structure Family (ι W : Type*) [Fintype ι] [DecidableEq ι] where
  block : ι → Block W
  disjoint : ∀ i j, i ≠ j → ∀ a b, (block i).wire a ≠ (block j).wire b

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Family ι W)

/-- The flag, data and target wires of block `i`. -/
def flagW (i : ι) : W := (F.block i).wire 0
def dataW (i : ι) : W := (F.block i).wire 1
def targetW (i : ι) : W := (F.block i).wire 2

/-- The `k`-th encoding layer: the `k`-th fanout of every block. -/
noncomputable def encLayer (k : Fin 3) : Layer W :=
  ⟨(Finset.univ : Finset ι).toList.map fun i => encGate (F.block i) k, by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hi hj
    obtain ⟨a, rfl⟩ := encGate_support _ k w hi
    obtain ⟨b, hb⟩ := encGate_support _ k _ hj
    exact F.disjoint i j hij a b hb.symm⟩

/-- The parity encoder: three fanout layers writing `a ⊕= (f⊕q, f⊕s, q⊕s, f⊕q⊕s)`. -/
noncomputable def enc : Program W := [encLayer F 0, encLayer F 1, encLayer F 2]

/-- The decoder (the same three commuting involutive fanout layers). -/
noncomputable def dec : Program W := enc F

/-- Indicator of the target wires `s` of the family. -/
def targetSet (w : W) : Bool := decide (∃ i, targetW F i = w)

/-- One layer of Hadamards on all target wires. -/
noncomputable def hs [Fintype W] : Layer W := TerminalChain.boundary (targetSet F)

/-- The rotation map `r` is Selinger's pattern on every block and the identity
off the blocks. -/
def IsPattern (r : W → Seed.Rotation) : Prop :=
  (∀ i k, r ((F.block i).wire k) = pattern k) ∧
    ∀ w, (∀ i k, (F.block i).wire k ≠ w) → r w = .identity

/-- A ket whose auxiliary wires (indices `3, …, 6` of every block) are `0`. -/
def AuxClean (ψ : Ket W) : Prop :=
  ∀ x : W → Bool, (∃ i, ∃ k : Fin 7, 3 ≤ k.val ∧ x ((F.block i).wire k) = true) → ψ x = 0

/-- A rotation layer `x ↦ ∏_w ω^{± x_w}` on an arbitrary finite register
(`Source.rotate` for `W = Fin N`). -/
noncomputable def rotateOn [Fintype W] (r : W → Seed.Rotation) (ψ : Ket W) : Ket W :=
  fun x => (∏ w, Seed.rotWeight (r w) (x w)) * ψ x

/-- The basis map of the Toffoli layer: every target `s_i ⊕= f_i ∧ q_i`. -/
def andMap (x : W → Bool) : W → Bool := fun w =>
  xor (x w) (decide (∃ i, targetW F i = w ∧ x (flagW F i) = true ∧ x (dataW F i) = true))

/-! ## Semantics -/

theorem enc_clifford : GeneralClifford.IsClifford (enc F) := by
  intro l hl g hg i
  simp only [enc, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;>
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    simp [encGate]

theorem hs_clifford [Fintype W] : GeneralClifford.IsClifford [hs F] := by
  intro l hl g hg i
  rw [List.mem_singleton] at hl
  subst hl
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hg
  simp

/-! ### Parallel fanouts -/

/-- A list of fanouts with pairwise disjoint supports acts by one basis map:
every target is XORed with its control. -/
theorem sweep_fanouts {κ : Type*} (l : List κ) (nd : l.Nodup) (c : κ → W) (T : κ → Finset W)
    (h : ∀ i, c i ∉ T i)
    (dis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (insert (c i) (T i)) (insert (c j) (T j)))
    (ψ : Ket W) :
    sweep (l.map fun i => Gate.fanout (c i) (T i) (h i)) ψ =
      fun x => ψ (fun w => xor (x w) (decide (∃ i ∈ l, w ∈ T i ∧ x (c i) = true))) := by
  induction l generalizing ψ with
  | nil => funext x; simp
  | cons i l ih =>
    have hi : i ∉ l := (List.nodup_cons.mp nd).1
    rw [List.map_cons, sweep_cons, ih (List.nodup_cons.mp nd).2
      (fun a ha b hb hab => dis a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab)]
    funext x
    simp only [Gate.act]
    congr 1
    funext w
    have off : ∀ v ∈ insert (c i) (T i), ∀ j ∈ l, v ∉ T j := by
      intro v hv j hj hvj
      have hij : i ≠ j := fun e => hi (e ▸ hj)
      exact Finset.disjoint_left.mp (dis i List.mem_cons_self j (List.mem_cons_of_mem _ hj) hij)
        hv (Finset.mem_insert_of_mem hvj)
    have hc : decide (∃ j ∈ l, c i ∈ T j ∧ x (c j) = true) = false := by
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro j hj hcj
      exact absurd hcj (off (c i) (Finset.mem_insert_self _ _) j hj)
    unfold flipTargets
    dsimp only
    by_cases hw : w ∈ T i
    · have hw' : decide (∃ j ∈ l, w ∈ T j ∧ x (c j) = true) = false := by
        simp only [decide_eq_false_iff_not, not_exists, not_and]
        intro j hj hwj
        exact absurd hwj (off w (Finset.mem_insert_of_mem hw) j hj)
      have e : decide (∃ j ∈ i :: l, w ∈ T j ∧ x (c j) = true) = x (c i) := by
        cases hx : x (c i)
        · simp only [decide_eq_false_iff_not, not_exists, not_and, List.mem_cons]
          rintro j (rfl | hj) hwj
          · simp [hx]
          · exact absurd hwj (off w (Finset.mem_insert_of_mem hw) j hj)
        · simp only [decide_eq_true_eq]
          exact ⟨i, List.mem_cons_self, hw, hx⟩
      simp only [hw, ↓reduceIte, hw', hc, e]
      simp
    · simp only [hw, ↓reduceIte]
      congr 1
      rw [decide_eq_decide]
      constructor
      · rintro ⟨j, hj, h'⟩; exact ⟨j, List.mem_cons_of_mem _ hj, h'⟩
      · rintro ⟨j, hj, h'⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact absurd h'.1 hw
        · exact ⟨j, hj, h'⟩

/-! ### Block wires -/

omit [DecidableEq W] in
theorem wire_eq_iff {i j : ι} {a b : Fin 7} :
    (F.block i).wire a = (F.block j).wire b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    by_cases hij : i = j
    · subst hij; exact ⟨rfl, (F.block i).wire.injective h⟩
    · exact absurd h (F.disjoint i j hij a b)
  · rintro ⟨rfl, rfl⟩; rfl

/-- The XOR written by the encoder onto position `t` of a block from its
`f, q, s` bits. -/
def parity (t : Fin 7) (f q s : Bool) : Bool :=
  xor (xor (decide (t ∈ encTargets 0) && f) (decide (t ∈ encTargets 1) && q))
    (decide (t ∈ encTargets 2) && s)

theorem parity_low (t : Fin 7) (ht : t.val < 3) (f q s : Bool) : parity t f q s = false := by
  revert t f q s; decide

theorem parity_clean : ∀ (t : Fin 7) (f q s v : Bool), (3 ≤ t.val → v = false) →
    (t = 0 → v = f) → (t = 1 → v = q) → (t = 2 → v = s) → xor v (parity t f q s) = encBits f q s t := by
  decide

/-- The basis map of the `k`-th encoding layer. -/
def layerMap (k : Fin 3) (x : W → Bool) : W → Bool := fun w =>
  xor (x w) (decide (∃ i, w ∈ (encTargets k).map (F.block i).wire ∧
    x ((F.block i).wire (encControl k)) = true))

theorem sweep_encLayer (k : Fin 3) (ψ : Ket W) :
    sweep (encLayer F k).gates ψ = fun x => ψ (layerMap F k x) := by
  have dis : ∀ i ∈ (Finset.univ : Finset ι).toList, ∀ j ∈ (Finset.univ : Finset ι).toList, i ≠ j →
      Disjoint (insert ((F.block i).wire (encControl k)) ((encTargets k).map (F.block i).wire))
        (insert ((F.block j).wire (encControl k)) ((encTargets k).map (F.block j).wire)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro w hi hj
    simp only [Finset.mem_insert, Finset.mem_map] at hi hj
    have ha : ∃ a, (F.block i).wire a = w := by
      rcases hi with rfl | ⟨a, -, rfl⟩ <;> exact ⟨_, rfl⟩
    have hb : ∃ b, (F.block j).wire b = w := by
      rcases hj with rfl | ⟨b, -, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact F.disjoint i j hij a b hb.symm
  have key := sweep_fanouts (Finset.univ : Finset ι).toList (Finset.nodup_toList _)
    (fun i => (F.block i).wire (encControl k)) (fun i => (encTargets k).map (F.block i).wire)
    (fun i => by rw [Finset.mem_map' (F.block i).wire]; exact encControl_not_mem k) dis ψ
  refine Eq.trans key ?_
  funext x
  congr 1
  funext w
  simp [layerMap]

theorem layerMap_wire (k : Fin 3) (x : W → Bool) (i : ι) (t : Fin 7) :
    layerMap F k x ((F.block i).wire t) =
      xor (x ((F.block i).wire t)) (decide (t ∈ encTargets k) && x ((F.block i).wire (encControl k))) := by
  unfold layerMap
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff]
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨j, ⟨a, ha, he⟩, hx⟩
    obtain ⟨rfl, rfl⟩ := (wire_eq_iff F).mp he
    exact ⟨ha, hx⟩
  · rintro ⟨ha, hx⟩
    exact ⟨i, ⟨t, ha, rfl⟩, hx⟩

theorem layerMap_off (k : Fin 3) (x : W → Bool) (w : W) (hw : ∀ i a, (F.block i).wire a ≠ w) :
    layerMap F k x w = x w := by
  unfold layerMap
  rw [decide_eq_false]
  · simp
  · rintro ⟨i, h, -⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp h
    exact hw i a ha

theorem layerMap_low (k : Fin 3) (x : W → Bool) (i : ι) (t : Fin 7) (ht : t.val < 3) :
    layerMap F k x ((F.block i).wire t) = x ((F.block i).wire t) := by
  rw [layerMap_wire]
  have : decide (t ∈ encTargets k) = false := by revert k t; decide
  simp [this]

/-- The basis map of the encoder. -/
def encMap (x : W → Bool) : W → Bool := layerMap F 0 (layerMap F 1 (layerMap F 2 x))

theorem run_enc (ψ : Ket W) : run (enc F) ψ = fun x => ψ (encMap F x) := by
  simp only [enc, run_cons, run_nil, sweep_encLayer, encMap]

theorem encMap_wire (x : W → Bool) (i : ι) (t : Fin 7) :
    encMap F x ((F.block i).wire t) = xor (x ((F.block i).wire t))
      (parity t (x ((F.block i).wire 0)) (x ((F.block i).wire 1)) (x ((F.block i).wire 2))) := by
  have h0 : encControl 0 = 0 := rfl
  have h1 : encControl 1 = 1 := rfl
  have h2 : encControl 2 = 2 := rfl
  simp only [encMap, layerMap_wire, h0, h1, h2, layerMap_low F _ _ i 0 (by decide),
    layerMap_low F _ _ i 1 (by decide), parity]
  cases x ((F.block i).wire t) <;> cases x ((F.block i).wire 0) <;> cases x ((F.block i).wire 1) <;>
    cases x ((F.block i).wire 2) <;> cases decide (t ∈ encTargets 0) <;>
    cases decide (t ∈ encTargets 1) <;> cases decide (t ∈ encTargets 2) <;> rfl

theorem encMap_off (x : W → Bool) (w : W) (hw : ∀ i a, (F.block i).wire a ≠ w) :
    encMap F x w = x w := by
  simp only [encMap, layerMap_off F _ _ w hw]

theorem encMap_involutive : Function.Involutive (encMap F) := by
  intro x
  funext w
  by_cases hw : ∃ i a, (F.block i).wire a = w
  · obtain ⟨i, t, rfl⟩ := hw
    rw [encMap_wire, encMap_wire, encMap_wire F x i 0, encMap_wire F x i 1, encMap_wire F x i 2,
      parity_low 0 (by decide), parity_low 1 (by decide), parity_low 2 (by decide)]
    simp
  · push Not at hw
    rw [encMap_off F _ w hw, encMap_off F _ w hw]

/-- The decoder undoes the encoder. -/
theorem dec_enc (ψ : Ket W) : run (dec F) (run (enc F) ψ) = ψ := by
  rw [dec, run_enc, run_enc]
  funext x
  exact congrArg ψ (encMap_involutive F x)

theorem rotWeight_identity' (b : Bool) : Seed.rotWeight .identity b = 1 := by
  cases b <;> rfl

/-- The embedding `(i, k) ↦ wire k of block i`. -/
def blockEmb : ι × Fin 7 ↪ W :=
  ⟨fun p => (F.block p.1).wire p.2, fun p p' h => by
    obtain ⟨h1, h2⟩ := (wire_eq_iff F).mp h
    exact Prod.ext h1 h2⟩

omit [DecidableEq W] in
theorem prod_blocks [Fintype W] (g : W → ℂ) (hg : ∀ w, (∀ i k, (F.block i).wire k ≠ w) → g w = 1) :
    ∏ w, g w = ∏ i, ∏ k, g ((F.block i).wire k) := by
  rw [← Finset.prod_subset (Finset.subset_univ ((Finset.univ : Finset (ι × Fin 7)).map (blockEmb F)))]
  · rw [Finset.prod_map, ← Finset.univ_product_univ, Finset.prod_product]
    rfl
  · intro w _ hw
    apply hg
    intro i k hik
    exact hw (Finset.mem_map.mpr ⟨(i, k), Finset.mem_univ _, hik⟩)

theorem encMap_clean (x : W → Bool) (i : ι)
    (hx : ∀ k : Fin 7, 3 ≤ k.val → x ((F.block i).wire k) = false) (t : Fin 7) :
    encMap F x ((F.block i).wire t) =
      encBits (x ((F.block i).wire 0)) (x ((F.block i).wire 1)) (x ((F.block i).wire 2)) t := by
  rw [encMap_wire]
  exact parity_clean t _ _ _ _ (hx t) (by rintro rfl; rfl) (by rintro rfl; rfl) (by rintro rfl; rfl)

/-- `ccz_exact`: on clean auxiliaries, `dec ∘ T-layer ∘ enc` is the product of
the `CCZ` gates `(-1)^{f_i q_i s_i}` of all blocks, and leaves the auxiliaries
clean. -/
theorem ccz_exact [Fintype W] (r : W → Seed.Rotation) (hr : IsPattern F r) (ψ : Ket W)
    (hψ : AuxClean F ψ) :
    run (dec F) (rotateOn r (run (enc F) ψ)) =
      diagOp (fun x => ∏ i, phase (x (flagW F i) && x (dataW F i) && x (targetW F i))) ψ := by
  rw [dec, run_enc, run_enc]
  funext x
  simp only [rotateOn, diagOp, encMap_involutive F x]
  by_cases hx : ∃ i, ∃ k : Fin 7, 3 ≤ k.val ∧ x ((F.block i).wire k) = true
  · rw [hψ x hx, mul_zero, mul_zero]
  · push Not at hx
    congr 1
    rw [prod_blocks F]
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hc : ∀ k : Fin 7, 3 ≤ k.val → x ((F.block i).wire k) = false := fun k hk => by
        simpa using hx i k hk
      simp only [encMap_clean F x i hc, hr.1]
      exact selinger_phase _ _ _
    · intro w hw
      rw [hr.2 w hw]
      exact rotWeight_identity' _

/-- Hadamards on the targets keep the auxiliaries clean. -/
theorem auxClean_hs [Fintype W] (ψ : Ket W) (hψ : AuxClean F ψ) :
    AuxClean F (run [hs F] ψ) := by
  rintro x ⟨i, k, hk, hx⟩
  rw [hs, boundary_apply]
  rw [Finset.sum_eq_zero, mul_zero]
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  have ht : targetSet F ((F.block i).wire k) = false := by
    simp only [targetSet, targetW]
    apply decide_eq_false
    rintro ⟨j, hj⟩
    have := ((wire_eq_iff F).mp hj).2
    rw [← this] at hk
    exact absurd hk (by decide)
  rw [hψ y ⟨i, k, hk, (hy _ ht).trans hx⟩, mul_zero]

/-- The Toffoli control function: `v w x = 1` iff `w = s_i` with `f_i = q_i = 1`. -/
def andCtl (w : W) (x : W → Bool) : Bool :=
  decide (∃ i, targetW F i = w ∧ x (flagW F i) = true ∧ x (dataW F i) = true)

theorem targetSet_low (i : ι) (k : Fin 7) (hk : k ≠ 2) : targetSet F ((F.block i).wire k) = false := by
  simp only [targetSet, targetW]
  apply decide_eq_false
  rintro ⟨j, hj⟩
  exact hk ((wire_eq_iff F).mp hj).2.symm

theorem andCtl_reads [Fintype W] (w : W) : ReadsOutside (targetSet F) (andCtl F w) := by
  intro x x' hx
  unfold andCtl
  rw [decide_eq_decide]
  apply exists_congr
  intro i
  rw [flagW, dataW, hx _ (targetSet_low F _ 0 (by decide)), hx _ (targetSet_low F _ 1 (by decide))]

omit [DecidableEq W] in
theorem targetW_injective : Function.Injective (targetW F) := fun _ _ h =>
  ((wire_eq_iff F).mp h).1

theorem filter_targetSet [Fintype W] :
    Finset.univ.filter (fun w => targetSet F w) =
      (Finset.univ : Finset ι).map ⟨targetW F, targetW_injective F⟩ := by
  ext w
  simp [targetSet]

theorem andCtl_target (i : ι) (x : W → Bool) :
    andCtl F (targetW F i) x = (x (flagW F i) && x (dataW F i)) := by
  unfold andCtl
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    obtain rfl := targetW_injective F hj
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨i, rfl, h1, h2⟩

/-- `toffoli_exact`: `H_s · CCZ · H_s` (with Selinger's `CCZ`) is the Toffoli
layer `s_i ⊕= f_i ∧ q_i` on clean auxiliaries. -/
theorem toffoli_exact [Fintype W] (r : W → Seed.Rotation) (hr : IsPattern F r) (ψ : Ket W)
    (hψ : AuxClean F ψ) :
    run [hs F] (run (dec F) (rotateOn r (run (enc F) (run [hs F] ψ)))) =
      permuteKet (andMap F) ψ := by
  rw [ccz_exact F r hr _ (auxClean_hs F ψ hψ)]
  have hD : (fun x => ∏ i, phase (x (flagW F i) && x (dataW F i) && x (targetW F i))) =
      fun x => ∏ w ∈ Finset.univ.filter (fun w => targetSet F w), phase (x w && andCtl F w x) := by
    funext x
    rw [filter_targetSet, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Function.Embedding.coeFn_mk, andCtl_target]
    congr 1
    cases x (flagW F i) <;> cases x (dataW F i) <;> cases x (targetW F i) <;> rfl
  rw [hD]
  refine Eq.trans (hadamard_phase_hadamard (targetSet F) (andCtl F) (andCtl_reads F) ψ) ?_
  funext x
  simp only [permuteKet]
  congr 1
  funext w
  simp only [shiftMap, andMap]
  congr 1
  change (targetSet F w && andCtl F w x) = andCtl F w x
  cases h : andCtl F w x
  · rw [Bool.and_false]
  · rw [Bool.and_true]
    obtain ⟨i, hi, -⟩ := of_decide_eq_true h
    exact decide_eq_true (⟨i, hi⟩ : ∃ i, targetW F i = w)

/-! ### The Toffoli layer on basis states -/

theorem andMap_apply (x : W → Bool) (w : W) : andMap F x w = xor (x w) (andCtl F w x) := rfl

theorem targetSet_of_andCtl {w : W} {x : W → Bool} (h : andCtl F w x = true) :
    targetSet F w = true := by
  obtain ⟨i, hi, -⟩ := of_decide_eq_true h
  exact decide_eq_true (⟨i, hi⟩ : ∃ i, targetW F i = w)

theorem andMap_off (x : W → Bool) (w : W) (hw : targetSet F w = false) : andMap F x w = x w := by
  rw [andMap_apply]
  cases h : andCtl F w x
  · exact Bool.xor_false _
  · rw [targetSet_of_andCtl F h] at hw; exact absurd hw (by decide)

theorem andMap_involutive [Fintype W] : Function.Involutive (andMap F) := by
  intro x
  funext w
  rw [andMap_apply, andMap_apply, andCtl_reads F w (andMap F x) x (fun w' hw' => andMap_off F x w' hw')]
  simp

theorem auxClean_permute (ψ : Ket W) (hψ : AuxClean F ψ) : AuxClean F (permuteKet (andMap F) ψ) := by
  rintro x ⟨i, k, hk, hx⟩
  apply hψ
  refine ⟨i, k, hk, ?_⟩
  rw [andMap_off F x _ (targetSet_low F i k (by rintro rfl; exact absurd hk (by decide))), hx]

omit [DecidableEq W] in
theorem auxClean_rotateOn [Fintype W] (r : W → Seed.Rotation) (ψ : Ket W) (hψ : AuxClean F ψ) :
    AuxClean F (rotateOn r ψ) := by
  intro x hx
  simp only [rotateOn, hψ x hx, mul_zero]

end DepthReduction.Manuscript.Toffoli
