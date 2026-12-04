module

public import DepthReduction.Manuscript.PairProgramsAux
public import DepthReduction.Efficient.ControlledSwap
public import DepthReduction.CoherentWrite
public import DepthReduction.GraphPhase
public import DepthReduction.FamilyPreparation

/-! # One pair of the general merge: the compiled preparation `P_res`

The native programs realizing the preparation
`P_res = U_F C_{Q_0} U_sw U_tel` of one pair of `lem:general-merge`
(counting.tex, `sec:stage2`, "The order of the preparation in Stage 2",
`lem:general-merge`(a))
The operators they realize (`PairData.resState`, `uSwOp`, `cQ0Op`, `uFOp`,
`prepared`) are those of `Manuscript.PairData`.

All programs act on the fresh wires `P.Res` of the pair plus a private clean
scratch register `P.Scratch` (`lem:general-merge`(a): "`P_res` never touches
`Y_0`, `Y_1`, `Y_2`"); this is the shape of `Gadget.prepare`. Lean programs
run head first, so `prepProg = uTelProg ++ uSwProg ++ cQ0Prog ++ uFProg`.

* **`U_tel`** (`uTelProg`, one parallel family,
  `FamilyPreparation.program`): `Teleport.bellPrep` on `(B_j, W_j)` for
  `Y_0`, `Y_2`; `Teleport.omegaPrep` on `(B_1, W_1^{post}, W_1^{pre})`
  (`|+⟩|+⟩|0⟩`, the copy `B_1 → W_1^{pre}`, the hop `CZ(B_1, W_1^{post})`);
  `H` on every label target `W_lab`; the catalyst preparation of
  `lem:catalyst` (`CatalystSplitting.catalyst_preparation`, packaged as
  `KappaPrep`) on every outer (`κ_1`, `κ_2`) and inner (`κ_in`) catalyst
  register, with private ancillas.
* **`U_sw`** (`uSwProg`): all outer swaps `A_{1,T}^{p_{1,T}}` (controls
  `W_0`, `W_1^{pre}`) and `A_{2,S}^{p_{2,S}}` (controls `W_1^{post}`,
  `W_2`) in one `Efficient.ControlledSwap.compile` call (depth 13); all
  `U_{Bell,τ}` in parallel (depth 2); all inner swaps `A_{S_in}^{p(a_τ,b_τ)}`
  in one `ControlledSwap.compile` call; all `U_{Bell,τ}^†` in parallel.
* **`C_{Q_0}`** (`cQ0Prog`): one layer of `H` on the odd wires of every
  catalyst register, then all `CZ` edges `(-1)^{q_{0,S}}` of every register
  by `GraphPhase.compile` (5 layers, one scratch port per edge).
* **`U_F`** (`uFProg`): `CoherentWrite.compile` of the shifts `Φ` (quadratic
  in `κ_in`) onto the targets `W_1^{pre}` and `κ_1` (depth `≤ 13`).

**Results.** `prep_exact`: the program maps `|0⟩` to
`P_res |0⟩_R = PairData.prepared` with clean scratch;
`prep_depth`: depth `≤ prepBound (maxArity P)`, a function of the maximal
monomial arity `k_max` only (`lem:general-merge`(a));
`scratch_card`: the scratch is at most `scratchConst (max k_max 5)` times the
number of fresh wires.

Proof structure: each layer is a clean program placed on part of the fresh
wires and of the scratch (`PairProgramsAux.placeProg_clean`); the compiled
permutations move the wires as `outerSwMap`, `innerSwMap`, `uFMap`
(`outerSw_key`, `innerSw_key`, `uF_key`); `U_Bell` runs as its members in
sequence (`family_seq`); the `CZ` phase is `(-1)^{q_0}` (`graph_phase_eq`,
`q0All_phase`); `U_tel` is evaluated member by member (`tel_port`, `tel_lab`,
`tel_cat`).

Deviations (constants only): the catalyst states come from the
truth-table loader of `catalyst_preparation`; the parity-controlled swaps are
`ControlledSwap` (two CNOT layers around a quadratic coherent write) instead
of fanned-out controlled swaps; `U_F` is a `CoherentWrite` (`H`-conjugated
quadratic sign bank) instead of explicitly parallelized `C_3Z` gates; the
`CZ` layers are `GraphPhase`.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

noncomputable section

/-! ## Parity-controlled swap embeddings -/

section SwapEmb

variable {C D X : Type}

/-- The wires of a `ControlledSwap` call: controls, first endpoints, second
endpoints. -/
def swapRaw (ctl : C → X) (lo hi : D → X) : Efficient.ControlledSwap.Raw C D → X
  | .inl (.inl c) => ctl c
  | .inl (.inr d) => lo d
  | .inr d => hi d

theorem swapRaw_injective {ctl : C → X} {lo hi : D → X} (hc : Function.Injective ctl)
    (hl : Function.Injective lo) (hh : Function.Injective hi)
    (h1 : ∀ c d, ctl c ≠ lo d) (h2 : ∀ c d, ctl c ≠ hi d) (h3 : ∀ d d', lo d ≠ hi d') :
    Function.Injective (swapRaw ctl lo hi) := by
  rintro ((c | d) | d) ((c' | d') | d') h <;> simp only [swapRaw] at h
  · rw [hc h]
  · exact absurd h (h1 _ _)
  · exact absurd h (h2 _ _)
  · exact absurd h.symm (h1 _ _)
  · rw [hl h]
  · exact absurd h (h3 _ _)
  · exact absurd h.symm (h2 _ _)
  · exact absurd h.symm (h3 _ _)
  · rw [hh h]

/-- The swap pairs `(j, A j)`, `j < A j`, of the swap layer of a catalyst
register (the transpositions of the involution `A`). -/
abbrev SwapPairs {k : ℕ} (K : Register (ZMod (2 ^ k))) :=
  {j : ZMod (2 ^ k) // j.val < (K.A j).val}

/-- Distinct swap pairs of one register are disjoint. -/
theorem swapPairs_lo_ne_hi {k : ℕ} (K : Register (ZMod (2 ^ k))) (j j' : SwapPairs K) :
    j.1 ≠ K.A j'.1 := by
  intro h
  have h' : K.A j.1 = j'.1 := by rw [h, K.A_invol]
  have a := j.2
  have b := j'.2
  rw [h'] at a
  rw [← h'] at b
  rw [K.A_invol] at b
  omega

end SwapEmb

/-! ## Constants -/

/-- The depth bound `6 + 2 (74 (prepWires k + 1) + 14)` of the catalyst
preparation of `lem:catalyst` (`CatalystSplitting.catalyst_preparation`). -/
def catDepth (k : ℕ) : ℕ := 6 + 2 * (74 * (CatalystSplitting.prepWires k + 1) + 14)

/-- The width bound of the catalyst preparation (catalyst plus ancillas). -/
def catWidth (k : ℕ) : ℕ :=
  2 * CatalystSplitting.prepWires k +
    2 * (CatalystSplitting.prepWires k * 3 ^ CatalystSplitting.prepWires k *
      (2 * (CatalystSplitting.prepWires k + 1) + 1))

theorem prepWires_mono : Monotone CatalystSplitting.prepWires := by
  intro a b hab
  unfold CatalystSplitting.prepWires
  have hp : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have h1 : (2 ^ a - 2) * a ≤ (2 ^ b - 2) * b := Nat.mul_le_mul (by omega) hab
  have h2 : (2 ^ a - 1) * 2 ^ a ≤ (2 ^ b - 1) * 2 ^ b := Nat.mul_le_mul (by omega) hp
  omega

theorem catDepth_mono : Monotone catDepth := by
  intro a b hab
  have := prepWires_mono hab
  unfold catDepth
  omega

theorem catWidth_mono : Monotone catWidth := by
  intro a b hab
  have h := prepWires_mono hab
  unfold catWidth
  have h3 : 3 ^ CatalystSplitting.prepWires a ≤ 3 ^ CatalystSplitting.prepWires b :=
    Nat.pow_le_pow_right (by norm_num) h
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul h h3) (show 2 * (CatalystSplitting.prepWires a + 1) + 1 ≤
    2 * (CatalystSplitting.prepWires b + 1) + 1 by omega)
  omega

/-- **The depth bound of `P_res`** (`lem:general-merge`(a)) in terms of the
maximal arity `k` of the monomials of the pair: `U_tel` (`max` of the
`Ω`-preparation, 5, and the catalyst preparation for arity `≤ max k 5`),
`U_sw` (`13 + 2 + 13 + 2`), `C_{Q_0}` (`1 + 5`), `U_F` (`13`). -/
def prepBound (k : ℕ) : ℕ := max 5 (catDepth (max k 5)) + (13 + 2 + 13 + 2) + (1 + 5) + 13

/-- The scratch per fresh wire: catalyst-preparation ancillas, the work of
the outer (`196 k` per swap pair) and inner (`196 · 2`) controlled swaps, the
work of `U_F` (`7` per monomial of `Φ`, at most `1024` per literal slot), and
one `GraphPhase` port per `CZ` edge. -/
def scratchConst (k : ℕ) : ℕ := catWidth k + 196 * k + 392 + 7 * 1024 + 1

/-! ## The catalyst preparation of `lem:catalyst` -/

/-- An exact clean preparation of `|κ⟩` on `Reg k` with private ancillas
(`lem:catalyst`), with its depth and width bounds. -/
structure KappaPrep (k : ℕ) where
  /-- The ancillas. -/
  Anc : Type
  [fin : Fintype Anc]
  [dec : DecidableEq Anc]
  /-- The program. -/
  prog : Program (CatalystSplitting.Reg k ⊕ Anc)
  exact : run prog (cleanInput (NativeBank.basis fun _ : CatalystSplitting.Reg k => false)) =
    cleanInput (CatalystSplitting.kappa k)
  depth_le : depth prog ≤ catDepth k
  width_le : Fintype.card (CatalystSplitting.Reg k ⊕ Anc) ≤ catWidth k

attribute [instance] KappaPrep.fin KappaPrep.dec

/-- The catalyst preparation of `CatalystSplitting.catalyst_preparation`
(chosen). -/
noncomputable def kappaPrep {k : ℕ} (hk : 1 ≤ k) : KappaPrep k :=
  let h := CatalystSplitting.catalyst_preparation hk
  let h1 := h.choose_spec
  let h2 := h1.choose_spec
  let h3 := h2.choose_spec
  let h4 := h3.choose_spec
  @KappaPrep.mk k h.choose h1.choose h2.choose h3.choose h4.1 h4.2.1 h4.2.2

namespace PairData

variable (P : PairData)

/-! ## Arities -/

/-- The maximal arity `k_max` of the monomials of `D_1` and `D_2`. -/
def maxArity : ℕ := ((P.D1 ++ P.D2).map List.length).foldr max 0

omit P in
theorem le_foldr_max {l : List ℕ} {n : ℕ} (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem k1_le_maxArity (i : P.T1) : P.k1 i ≤ P.maxArity :=
  le_foldr_max (List.mem_map.mpr ⟨P.D1.get i.1, List.mem_append_left _ (List.get_mem _ _), rfl⟩)

theorem k2_le_maxArity (i : P.T2) : P.k2 i ≤ P.maxArity :=
  le_foldr_max (List.mem_map.mpr ⟨P.D2.get i.1, List.mem_append_right _ (List.get_mem _ _), rfl⟩)

theorem tOf_le (x : P.InnerIdx) : P.tOf x ≤ 3 := by
  unfold tOf
  cases P.litOf x <;> simp [Lit.t]

/-! ## Catalyst registers -/

/-- All catalyst registers of the pair: `κ_1` (per nonconstant monomial of
`D_1`), `κ_2` (per nonconstant monomial of `D_2`), `κ_in` (per inner
factor). -/
abbrev CatIdx := P.T1 ⊕ P.T2 ⊕ P.InnerIdx

instance catIdxDec : DecidableEq P.CatIdx :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance inferInstance)


/-- The arity of a catalyst register. -/
def catArity : P.CatIdx → ℕ
  | .inl i => P.k1 i
  | .inr (.inl i) => P.k2 i
  | .inr (.inr x) => P.tOf x + 2

theorem catArity_pos (ρ : P.CatIdx) : 1 ≤ P.catArity ρ := by
  rcases ρ with i | i | x
  · exact P.k1_pos i
  · exact P.k2_pos i
  · exact Kernels.inner_hk _

theorem catArity_le (ρ : P.CatIdx) : P.catArity ρ ≤ max P.maxArity 5 := by
  rcases ρ with i | i | x
  · exact le_trans (P.k1_le_maxArity i) (le_max_left _ _)
  · exact le_trans (P.k2_le_maxArity i) (le_max_left _ _)
  · have := P.tOf_le x
    change P.tOf x + 2 ≤ _
    omega

/-- The wires of a catalyst register. -/
def catWire : (ρ : P.CatIdx) → CatalystSplitting.Reg (P.catArity ρ) → PairWire P
  | .inl i, w => .outer1 i w
  | .inr (.inl i), w => .outer2 i w
  | .inr (.inr x), w => P.kinWire x w

theorem catWire_isData (ρ : P.CatIdx) (w : CatalystSplitting.Reg (P.catArity ρ)) :
    (P.catWire ρ w).isData = false := by
  rcases ρ with i | i | x <;> rfl

/-- The fresh wire of a catalyst coordinate. -/
def catRes (ρ : P.CatIdx) (w : CatalystSplitting.Reg (P.catArity ρ)) : P.Res :=
  ⟨P.catWire ρ w, P.catWire_isData ρ w⟩

theorem catWire_injective : Function.Injective fun z : Σ ρ : P.CatIdx,
    CatalystSplitting.Reg (P.catArity ρ) => P.catWire z.1 z.2 := by
  rintro ⟨ρ, w⟩ ⟨ρ', w'⟩ h
  rcases ρ with i | i | ⟨i, S, τ, r⟩ <;> rcases ρ' with i' | i' | ⟨i', S', τ', r'⟩ <;>
    simp only [catWire, kinWire, reduceCtorEq] at h
  all_goals (cases h; rfl)

/-- The catalyst preparation of register `ρ`. -/
noncomputable abbrev kp (ρ : P.CatIdx) : KappaPrep (P.catArity ρ) := kappaPrep (P.catArity_pos ρ)

/-- The ancillas of all catalyst preparations. -/
abbrev KappaAnc := Σ ρ : P.CatIdx, (P.kp ρ).Anc

/-! ## `U_sw`: swap pairs and controls -/

/-- The swap pairs of the outer swap layers `A_{1,T}` (on `κ_{1,T}`) and
`A_{2,S}` (on `κ_{2,S}`). -/
abbrev OuterPair :=
  (Σ i : P.T1, Σ T : CatalystSplitting.Subsets (P.k1 i), SwapPairs (P.catK1 i T)) ⊕
    (Σ i : P.T2, Σ S : CatalystSplitting.Subsets (P.k2 i), SwapPairs (P.catK2 i S))

instance outerPairDec : DecidableEq P.OuterPair :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The control wires of the outer swaps: the work wires `W_0`,
`W_1^{post}`, `W_2` and `W_1^{pre}`. -/
abbrev OuterCtl := P.Y ⊕ {a : P.Y // P.side a = .y1}

/-- The fresh wire of an outer control. -/
def outerCtlRes : P.OuterCtl → P.Res
  | .inl a => ⟨.work a, rfl⟩
  | .inr a => ⟨.pre a, rfl⟩

/-- The control of position `p` of a monomial of `D_1`
(`PairData.prepWire1`). -/
def ctl1 (i : P.T1) (p : Fin (P.k1 i)) : P.OuterCtl :=
  match h : P.side (P.wire1 i p) with
  | .y1 => .inr ⟨_, h⟩
  | _ => .inl (P.wire1 i p)

theorem outerCtlRes_ctl1 (i : P.T1) (p : Fin (P.k1 i)) :
    (P.outerCtlRes (P.ctl1 i p)).1 = P.prepWire1 i p := by
  unfold ctl1 prepWire1
  split <;> split <;> simp_all [outerCtlRes]

/-- The controls of an outer swap pair: the prepared wires of the piece
(`p_{1,T}` reads `(W_0, W_1^{pre})`, `p_{2,S}` reads `(W_1^{post}, W_2)`). -/
def outerControls : P.OuterPair → List P.OuterCtl
  | .inl ⟨i, T, _⟩ => T.1.toList.map (P.ctl1 i)
  | .inr ⟨i, S, _⟩ => S.1.toList.map fun p => .inl (P.wire2 i p)

/-- The first endpoint `j` of an outer swap pair. -/
def outerLo : P.OuterPair → P.Res
  | .inl ⟨i, T, j⟩ => ⟨.outer1 i (T, j.1), rfl⟩
  | .inr ⟨i, S, j⟩ => ⟨.outer2 i (S, j.1), rfl⟩

/-- The second endpoint `A j` of an outer swap pair. -/
def outerHi : P.OuterPair → P.Res
  | .inl ⟨i, T, j⟩ => ⟨.outer1 i (T, (P.catK1 i T).A j.1), rfl⟩
  | .inr ⟨i, S, j⟩ => ⟨.outer2 i (S, (P.catK2 i S).A j.1), rfl⟩

/-- The swap pairs of the inner swap layers `A_{S_in}` (on `κ_{in,S_in}`). -/
abbrev InnerPair :=
  Σ x : P.InnerIdx, Σ Sin : CatalystSplitting.Subsets (P.tOf x + 2), SwapPairs (P.catIn x Sin)

/-- The control wires of the inner swaps: the Bell-basis wires `(a_τ, b_τ)`
of the swap pairs `τ` of `κ_2` (`false`: `j_1`, `true`: `j_2`). -/
abbrev InnerCtl := P.TauIdx × Bool

/-- The wire of an inner control. -/
def innerCtlWire : P.InnerCtl → PairWire P
  | (x, false) => P.tauJ1 x
  | (x, true) => P.tauJ2 x

/-- The fresh wire of an inner control. -/
def innerCtlRes (c : P.InnerCtl) : P.Res :=
  ⟨P.innerCtlWire c, by rcases c with ⟨x, _ | _⟩ <;> rfl⟩

/-- The controls of an inner swap pair: `a_τ` if position `0 ∈ S_in`, `b_τ`
if position `1 ∈ S_in` (`PairData.innerCtrl`). -/
def innerControls : P.InnerPair → List P.InnerCtl
  | ⟨x, Sin, _⟩ =>
    (if (0 : Fin (P.tOf x + 2)) ∈ Sin.1 then [(P.tauOf x, false)] else []) ++
      (if (1 : Fin (P.tOf x + 2)) ∈ Sin.1 then [(P.tauOf x, true)] else [])

/-- The first endpoint of an inner swap pair. -/
def innerLo : P.InnerPair → P.Res
  | ⟨x, Sin, j⟩ => ⟨P.kinWire x (Sin, j.1), rfl⟩

/-- The second endpoint of an inner swap pair. -/
def innerHi : P.InnerPair → P.Res
  | ⟨x, Sin, j⟩ => ⟨P.kinWire x (Sin, (P.catIn x Sin).A j.1), rfl⟩

/-! ## `C_{Q_0}`: the `CZ` edges -/

/-- The `CZ` edges `(u, B u)` (`u` even) of `(-1)^{q_{0,S}}` on every catalyst
register. -/
abbrev QEdge :=
  Σ ρ : P.CatIdx, Σ S : CatalystSplitting.Subsets (P.catArity ρ),
    {e : ZMod (2 ^ P.catArity ρ) × ZMod (2 ^ P.catArity ρ) //
      e ∈ (Popout.catReg (P.catArity_pos ρ) S).matchEdges (Popout.catReg (P.catArity_pos ρ) S).B}

/-- The first endpoint of a `CZ` edge. -/
def qU (e : P.QEdge) : P.Res := P.catRes e.1 (e.2.1, e.2.2.1.1)

/-- The second endpoint of a `CZ` edge. -/
def qV (e : P.QEdge) : P.Res := P.catRes e.1 (e.2.1, e.2.2.1.2)

/-! ## `U_F`: the shifts `Φ` on the wires of `κ_in` -/

/-- The wires of the inner catalysts. -/
abbrev KinW := Σ x : P.InnerIdx, CatalystSplitting.Reg (P.tOf x + 2)

/-- The wire of an inner catalyst coordinate. -/
def kinW (q : P.KinW) : PairWire P := P.kinWire q.1 q.2

/-- The targets of `U_F`: `W_1^{pre}` and the wires of `κ_1`. -/
abbrev RecT := {a : P.Y // P.side a = .y1} ⊕ (Σ i : P.T1, CatalystSplitting.Reg (P.k1 i))

/-- The wire of a target of `U_F`. -/
def recTWire : P.RecT → PairWire P
  | .inl a => .pre a
  | .inr ⟨i, w⟩ => .outer1 i w

/-- `Φ_w` (`PairData.Φ`) as a polynomial on the wires of `κ_in`. -/
noncomputable def ΦIn (w : PairWire P) : Poly P.KinW :=
  sum (((Finset.univ : Finset P.SlotIdx).filter fun z =>
      z.2.2.succ.succ ∈ z.2.1.1 ∧ ((P.litOf z.1).slots z.2.2).recWire = some w).toList.map
    fun z => dqR (P.catIn z.1 z.2.1) fun j => (⟨z.1, (z.2.1, j)⟩ : P.KinW))

theorem rename_ΦIn (w : PairWire P) : rename P.kinW (P.ΦIn w) = P.Φ w := by
  simp [ΦIn, Φ, rename, sum, dqR, edgePoly, quadPoly, List.map_flatten, List.map_map,
    Function.comp_def, kinW, kinWire, kinCoord]

theorem ΦIn_deg (w : PairWire P) : degreeLE (P.ΦIn w) 2 :=
  degree_sum_map _ _ fun _ _ => degree_edgePoly _ _

/-- The rows of the coherent write `U_F`: `Φ` of every target. -/
noncomputable def uFRows (b : P.RecT) : Poly P.KinW := P.ΦIn (P.recTWire b)

/-! ## The scratch register -/

/-- The work of the outer controlled swaps. -/
abbrev OuterWork := Efficient.ControlledSwap.Work P.outerControls

/-- The work of the inner controlled swaps. -/
abbrev InnerWork := Efficient.ControlledSwap.Work P.innerControls

/-- The work of the coherent write `U_F`. -/
abbrev WriteWork := NativeBank.Work (CoherentWrite.polynomial P.uFRows CoherentWrite.controls)

/-- **The private scratch of `P_res`**: catalyst-preparation ancillas, the
work of the two controlled-swap calls and of `U_F`, and one `GraphPhase` port
per `CZ` edge of `C_{Q_0}`. All of it starts and ends in `|0⟩`. -/
abbrev Scratch := P.KappaAnc ⊕ P.OuterWork ⊕ P.InnerWork ⊕ P.WriteWork ⊕ P.QEdge

/-- The wires of the compiled preparation: the fresh wires of the pair and
the scratch. -/
abbrev PWire := P.Res ⊕ P.Scratch

instance scratchDec : DecidableEq P.Scratch :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance inferInstance)))

instance pWireDec : DecidableEq P.PWire := @instDecidableEqSum _ _ inferInstance inferInstance

instance innerRawDec :
    DecidableEq (Efficient.ControlledSwap.Raw P.InnerCtl P.InnerPair ⊕ P.InnerWork) :=
  @instDecidableEqSum _ _ (@instDecidableEqSum _ _
    (@instDecidableEqSum _ _ inferInstance inferInstance) inferInstance) inferInstance

instance outerRawDec :
    DecidableEq (Efficient.ControlledSwap.Raw P.OuterCtl P.OuterPair ⊕ P.OuterWork) :=
  @instDecidableEqSum _ _ (@instDecidableEqSum _ _
    (@instDecidableEqSum _ _ inferInstance inferInstance) inferInstance) inferInstance

instance innerRawOnlyDec : DecidableEq (Efficient.ControlledSwap.Raw P.InnerCtl P.InnerPair) :=
  @instDecidableEqSum _ _ (@instDecidableEqSum _ _ inferInstance inferInstance) inferInstance

instance outerRawOnlyDec : DecidableEq (Efficient.ControlledSwap.Raw P.OuterCtl P.OuterPair) :=
  @instDecidableEqSum _ _ (@instDecidableEqSum _ _ inferInstance inferInstance) inferInstance

instance kinRecDec : DecidableEq (P.KinW ⊕ P.RecT) := @instDecidableEqSum _ _ inferInstance inferInstance

instance resQEdgeDec : DecidableEq (P.Res ⊕ P.QEdge) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

instance recTDec : DecidableEq P.RecT := @instDecidableEqSum _ _ inferInstance inferInstance

instance uFWireDec : DecidableEq ((P.KinW ⊕ P.RecT) ⊕ P.WriteWork) :=
  @instDecidableEqSum _ _ (@instDecidableEqSum _ _ inferInstance inferInstance) inferInstance


/-! ## `U_tel` -/

/-- The members of the parallel family `U_tel`: the teleportation port of
each wire, the label target of each wire of `Y_0`, and each catalyst
register. -/
abbrev TelIdx := P.Y ⊕ {a : P.Y // P.side a = .y0} ⊕ P.CatIdx

/-- The local wires of the port of `a`: `inl false` = `B`, `inl true` = `W`
(`W_1^{post}` on `Y_1`), `inr` = `W_1^{pre}` (only on `Y_1`). -/
abbrev PortW (a : P.Y) := Bool ⊕ {_u : Unit // P.side a = .y1}

/-- The local wires of a member of `U_tel`. -/
def TelW : P.TelIdx → Type
  | .inl a => P.PortW a
  | .inr (.inl _) => Unit
  | .inr (.inr ρ) => CatalystSplitting.Reg (P.catArity ρ) ⊕ (P.kp ρ).Anc

instance portWDec (a : P.Y) : DecidableEq (P.PortW a) := instDecidableEqSum

instance telWDec : ∀ i, DecidableEq (P.TelW i)
  | .inl a => P.portWDec a
  | .inr (.inl _) => inferInstanceAs (DecidableEq Unit)
  | .inr (.inr ρ) => inferInstanceAs
      (DecidableEq (CatalystSplitting.Reg (P.catArity ρ) ⊕ (P.kp ρ).Anc))

/-- The placement of the members of `U_tel` on the wires. -/
def telPlaceFun : (Σ i, P.TelW i) → P.PWire
  | ⟨.inl a, .inl false⟩ => .inl ⟨.port a, rfl⟩
  | ⟨.inl a, .inl true⟩ => .inl ⟨.work a, rfl⟩
  | ⟨.inl a, .inr ⟨_, h⟩⟩ => .inl ⟨.pre ⟨a, h⟩, rfl⟩
  | ⟨.inr (.inl a), _⟩ => .inl ⟨.lab a, rfl⟩
  | ⟨.inr (.inr ρ), .inl w⟩ => .inl (P.catRes ρ w)
  | ⟨.inr (.inr ρ), .inr c⟩ => .inr (.inl ⟨ρ, c⟩)

theorem catRes_ne_port (ρ : P.CatIdx) (w) (b : P.Y) : (P.catRes ρ w).1 ≠ .port b := by
  rcases ρ with _ | _ | _ <;> simp [catRes, catWire, kinWire]
theorem catRes_ne_work (ρ : P.CatIdx) (w) (b : P.Y) : (P.catRes ρ w).1 ≠ .work b := by
  rcases ρ with _ | _ | _ <;> simp [catRes, catWire, kinWire]
theorem catRes_ne_pre (ρ : P.CatIdx) (w) (b) : (P.catRes ρ w).1 ≠ .pre b := by
  rcases ρ with _ | _ | _ <;> simp [catRes, catWire, kinWire]
theorem catRes_ne_lab (ρ : P.CatIdx) (w) (b) : (P.catRes ρ w).1 ≠ .lab b := by
  rcases ρ with _ | _ | _ <;> simp [catRes, catWire, kinWire]

theorem telPlaceFun_injective : Function.Injective P.telPlaceFun := by
  rintro ⟨a | a | ρ, w⟩ ⟨b | b | ρ', v⟩ h
  · rcases w with (_ | _) | ⟨⟨⟩, hw⟩ <;> rcases v with (_ | _) | ⟨⟨⟩, hv⟩ <;>
      simp only [telPlaceFun, Sum.inl.injEq] at h <;> have h := congrArg Subtype.val h <;>
      simp at h <;> subst h <;> rfl
  · rcases w with (_ | _) | ⟨⟨⟩, hw⟩ <;>
      simp only [telPlaceFun, Sum.inl.injEq] at h <;> have h := congrArg Subtype.val h <;> simp at h
  · rcases w with (_ | _) | ⟨⟨⟩, hw⟩ <;> rcases v with v | v <;>
      simp only [telPlaceFun, Sum.inl.injEq, reduceCtorEq] at h
    · exact (P.catRes_ne_port _ _ _ (congrArg Subtype.val h).symm).elim
    · exact (P.catRes_ne_work _ _ _ (congrArg Subtype.val h).symm).elim
    · exact (P.catRes_ne_pre _ _ _ (congrArg Subtype.val h).symm).elim
  · rcases v with (_ | _) | ⟨⟨⟩, hv⟩ <;>
      simp only [telPlaceFun, Sum.inl.injEq] at h <;> have h := congrArg Subtype.val h <;> simp at h
  · simp only [telPlaceFun, Sum.inl.injEq] at h
    have h := congrArg Subtype.val h
    simp at h; subst h; rfl
  · rcases v with v | v <;> simp only [telPlaceFun, Sum.inl.injEq, reduceCtorEq] at h
    exact (P.catRes_ne_lab _ _ _ (congrArg Subtype.val h).symm).elim
  · rcases w with w | w <;> rcases v with (_ | _) | ⟨⟨⟩, hv⟩ <;>
      simp only [telPlaceFun, Sum.inl.injEq, reduceCtorEq] at h
    · exact (P.catRes_ne_port _ _ _ (congrArg Subtype.val h)).elim
    · exact (P.catRes_ne_work _ _ _ (congrArg Subtype.val h)).elim
    · exact (P.catRes_ne_pre _ _ _ (congrArg Subtype.val h)).elim
  · rcases w with w | w <;> simp only [telPlaceFun, Sum.inl.injEq, reduceCtorEq] at h
    exact (P.catRes_ne_lab _ _ _ (congrArg Subtype.val h)).elim
  · rcases w with w | w <;> rcases v with v | v <;>
      simp only [telPlaceFun, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · have := P.catWire_injective (a₁ := ⟨ρ, w⟩) (a₂ := ⟨ρ', v⟩) (congrArg Subtype.val h)
      cases this; rfl
    · cases h; rfl

/-- The placement of `U_tel`. -/
def telPlace : (Σ i, P.TelW i) ↪ P.PWire := ⟨P.telPlaceFun, P.telPlaceFun_injective⟩

/-- The teleportation port of `a`: `|Φ⟩` on `(B, W)` for `Y_0`, `Y_2`; `|Ω⟩`
on `(B_1, W_1^{post}, W_1^{pre})` for `Y_1` (`lem:shared-port`). -/
def portProg (a : P.Y) : Program (P.PortW a) :=
  match h : P.side a with
  | .y1 => Teleport.omegaPrep (.inl false) (.inl true) (.inr ⟨(), h⟩) (by simp) (by simp)
  | _ => Teleport.bellPrep (.inl false) (.inl true) (by simp)

/-- The member programs of `U_tel`. -/
noncomputable def telProg : (i : P.TelIdx) → Program (P.TelW i)
  | .inl a => P.portProg a
  | .inr (.inl _) => [⟨[.H ()], by simp⟩]
  | .inr (.inr ρ) => (P.kp ρ).prog

/-- **`U_tel`**: all teleportation resources, `|+⟩` label targets and
catalyst states, in parallel. -/
noncomputable def uTelProg : Program P.PWire :=
  FamilyPreparation.program P.TelW P.telPlace (Finset.univ : Finset P.TelIdx).toList
    (Finset.nodup_toList _) P.telProg

/-! ## `U_sw` -/

/-- The placement of the outer controlled swaps. -/
def outerEmbFun : Efficient.ControlledSwap.Raw P.OuterCtl P.OuterPair ⊕ P.OuterWork → P.PWire :=
  Sum.map (swapRaw P.outerCtlRes P.outerLo P.outerHi) fun w => .inr (.inl w)

theorem outerRaw_injective : Function.Injective (swapRaw P.outerCtlRes P.outerLo P.outerHi) := by
  refine swapRaw_injective ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (a | a) (b | b) h <;> have h := congrArg Subtype.val h <;> simp [outerCtlRes] at h ⊢ <;>
      exact h
  · rintro (⟨i, T, j⟩ | ⟨i, T, j⟩) (⟨i', T', j'⟩ | ⟨i', T', j'⟩) h <;> have h := congrArg Subtype.val h <;>
      simp only [outerLo, reduceCtorEq, PairWire.outer1.injEq, PairWire.outer2.injEq] at h <;>
      obtain ⟨rfl, h⟩ := h <;> simp only [heq_eq_eq, Prod.mk.injEq] at h <;> obtain ⟨rfl, h⟩ := h <;>
      rw [Subtype.ext h]
  · rintro (⟨i, T, j⟩ | ⟨i, T, j⟩) (⟨i', T', j'⟩ | ⟨i', T', j'⟩) h <;> have h := congrArg Subtype.val h <;>
      simp only [outerHi, reduceCtorEq, PairWire.outer1.injEq, PairWire.outer2.injEq] at h <;>
      obtain ⟨rfl, h⟩ := h <;> simp only [heq_eq_eq, Prod.mk.injEq] at h <;> obtain ⟨rfl, h⟩ := h
    · rw [Subtype.ext ((P.catK1 i T).A.injective h)]
    · rw [Subtype.ext ((P.catK2 i T).A.injective h)]
  · rintro (a | a) (⟨i, T, j⟩ | ⟨i, T, j⟩) h <;> have h := congrArg Subtype.val h <;>
      simp [outerCtlRes, outerLo] at h
  · rintro (a | a) (⟨i, T, j⟩ | ⟨i, T, j⟩) h <;> have h := congrArg Subtype.val h <;>
      simp [outerCtlRes, outerHi] at h
  · rintro (⟨i, T, j⟩ | ⟨i, T, j⟩) (⟨i', T', j'⟩ | ⟨i', T', j'⟩) h <;> have h := congrArg Subtype.val h <;>
      simp only [outerLo, outerHi, reduceCtorEq, PairWire.outer1.injEq, PairWire.outer2.injEq] at h <;>
      obtain ⟨rfl, h⟩ := h <;> simp only [heq_eq_eq, Prod.mk.injEq] at h <;> obtain ⟨rfl, h⟩ := h
    · exact swapPairs_lo_ne_hi _ j j' h
    · exact swapPairs_lo_ne_hi _ j j' h

/-- The logical wires of the outer controlled swaps. -/
def outerEa : Efficient.ControlledSwap.Raw P.OuterCtl P.OuterPair ↪ P.Res :=
  ⟨swapRaw P.outerCtlRes P.outerLo P.outerHi, P.outerRaw_injective⟩

/-- The work of the outer controlled swaps in the scratch. -/
def outerEw : P.OuterWork ↪ P.Scratch := ⟨fun w => .inr (.inl w), fun w w' h => by simpa using h⟩

theorem outerEmbFun_injective : Function.Injective P.outerEmbFun :=
  Function.Injective.sumMap P.outerEa.injective P.outerEw.injective

/-- The placement of the outer controlled swaps. -/
def outerEmb : Efficient.ControlledSwap.Raw P.OuterCtl P.OuterPair ⊕ P.OuterWork ↪ P.PWire :=
  ⟨P.outerEmbFun, P.outerEmbFun_injective⟩

/-- All outer swaps `A_{1,T}^{p_{1,T}}`, `A_{2,S}^{p_{2,S}}` in one call. -/
noncomputable def outerSwProg : Program P.PWire :=
  placeProg P.outerEmb (Efficient.ControlledSwap.compile P.outerControls)

theorem innerCtlRes_injective : Function.Injective P.innerCtlRes := by
  rintro ⟨⟨i, S, τ⟩, b⟩ ⟨⟨i', S', τ'⟩, b'⟩ h
  have h := congrArg Subtype.val h
  cases b <;> cases b' <;>
    simp only [innerCtlRes, innerCtlWire, tauJ1, tauJ2, k2coord, PairWire.outer2.injEq] at h <;>
    obtain ⟨rfl, h⟩ := h <;> simp only [heq_eq_eq, Prod.mk.injEq] at h <;> obtain ⟨rfl, h⟩ := h
  · rw [Subtype.ext h]
  · exact absurd h (swapPairs_lo_ne_hi (P.catK2 i S) τ τ')
  · exact absurd h.symm (swapPairs_lo_ne_hi (P.catK2 i S) τ' τ)
  · rw [Subtype.ext ((P.catK2 i S).A.injective h)]

/-- The placement of the Bell-basis rotations: `(τ, false) ↦ j_1`,
`(τ, true) ↦ j_2`. -/
def bellPlace : (Σ _ : P.TauIdx, Bool) ↪ P.PWire :=
  ⟨fun z => .inl (P.innerCtlRes (z.1, z.2)), fun z z' h => by
    have := P.innerCtlRes_injective (Sum.inl_injective h)
    simp only [Prod.mk.injEq] at this
    exact Sigma.ext this.1 (heq_of_eq this.2)⟩

/-- All `U_{Bell,τ}` in parallel. -/
noncomputable def uBellProg : Program P.PWire :=
  FamilyPreparation.program (fun _ : P.TauIdx => Bool) P.bellPlace
    (Finset.univ : Finset P.TauIdx).toList (Finset.nodup_toList _)
    fun _ => Kernels.uBell false true (by decide)

/-- All `U_{Bell,τ}^†` in parallel. -/
noncomputable def uBellInvProg : Program P.PWire :=
  FamilyPreparation.program (fun _ : P.TauIdx => Bool) P.bellPlace
    (Finset.univ : Finset P.TauIdx).toList (Finset.nodup_toList _)
    fun _ => Kernels.uBellInv false true (by decide)

/-- The placement of the inner controlled swaps. -/
def innerEmbFun : Efficient.ControlledSwap.Raw P.InnerCtl P.InnerPair ⊕ P.InnerWork → P.PWire :=
  Sum.map (swapRaw P.innerCtlRes P.innerLo P.innerHi) fun w => .inr (.inr (.inl w))

theorem innerRaw_injective : Function.Injective (swapRaw P.innerCtlRes P.innerLo P.innerHi) := by
  refine swapRaw_injective P.innerCtlRes_injective ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, S, τ, r⟩, Sin, j⟩ ⟨⟨i', S', τ', r'⟩, Sin', j'⟩ h
    have h := congrArg Subtype.val h
    simp only [innerLo, kinWire] at h
    obtain ⟨rfl, h1, h2, h3, h4⟩ := PairWire.inner.inj h
    cases h1; cases h2; cases h3
    obtain ⟨rfl, h⟩ := Prod.mk.inj (eq_of_heq h4)
    rw [Subtype.ext h]
  · rintro ⟨⟨i, S, τ, r⟩, Sin, j⟩ ⟨⟨i', S', τ', r'⟩, Sin', j'⟩ h
    have h := congrArg Subtype.val h
    simp only [innerHi, kinWire] at h
    obtain ⟨rfl, h1, h2, h3, h4⟩ := PairWire.inner.inj h
    cases h1; cases h2; cases h3
    obtain ⟨rfl, h⟩ := Prod.mk.inj (eq_of_heq h4)
    rw [Subtype.ext ((P.catIn _ Sin).A.injective h)]
  · rintro ⟨x, b⟩ ⟨_, _, _⟩ h
    have h := congrArg Subtype.val h
    cases b <;> simp [innerCtlRes, innerCtlWire, innerLo, tauJ1, tauJ2, k2coord, kinWire] at h
  · rintro ⟨x, b⟩ ⟨_, _, _⟩ h
    have h := congrArg Subtype.val h
    cases b <;> simp [innerCtlRes, innerCtlWire, innerHi, tauJ1, tauJ2, k2coord, kinWire] at h
  · rintro ⟨⟨i, S, τ, r⟩, Sin, j⟩ ⟨⟨i', S', τ', r'⟩, Sin', j'⟩ h
    have h := congrArg Subtype.val h
    simp only [innerLo, innerHi, kinWire] at h
    obtain ⟨rfl, h1, h2, h3, h4⟩ := PairWire.inner.inj h
    cases h1; cases h2; cases h3
    obtain ⟨rfl, h⟩ := Prod.mk.inj (eq_of_heq h4)
    exact swapPairs_lo_ne_hi _ j j' h

/-- The logical wires of the inner controlled swaps. -/
def innerEa : Efficient.ControlledSwap.Raw P.InnerCtl P.InnerPair ↪ P.Res :=
  ⟨swapRaw P.innerCtlRes P.innerLo P.innerHi, P.innerRaw_injective⟩

/-- The work of the inner controlled swaps in the scratch. -/
def innerEw : P.InnerWork ↪ P.Scratch :=
  ⟨fun w => .inr (.inr (.inl w)), fun w w' h => by simpa using h⟩

theorem innerEmbFun_injective : Function.Injective P.innerEmbFun :=
  Function.Injective.sumMap P.innerEa.injective P.innerEw.injective

/-- The placement of the inner controlled swaps. -/
def innerEmb : Efficient.ControlledSwap.Raw P.InnerCtl P.InnerPair ⊕ P.InnerWork ↪ P.PWire :=
  ⟨P.innerEmbFun, P.innerEmbFun_injective⟩

/-- All inner swaps `A_{S_in}^{p_{S_in}(a_τ, b_τ)}` in one call. -/
noncomputable def innerSwProg : Program P.PWire :=
  placeProg P.innerEmb (Efficient.ControlledSwap.compile P.innerControls)

/-- **`U_sw`**: outer swaps, `U_Bell`, inner swaps, `U_Bell^†` (time order). -/
noncomputable def uSwProg : Program P.PWire :=
  P.outerSwProg ++ P.uBellProg ++ P.innerSwProg ++ P.uBellInvProg

/-! ## `C_{Q_0}` -/

/-- `H_odd`: one layer of Hadamards on the odd wires of all catalysts. -/
noncomputable def hOddProg : Program P.PWire :=
  [TerminalChain.boundary (Sum.elim (fun r : P.Res => P.oddCat r.1) fun _ => false)]

/-- The `GraphPhase` ports in the scratch. -/
def graphEw : P.QEdge ↪ P.Scratch := ⟨fun e => .inr (.inr (.inr (.inr e))), fun e e' h => by
  simpa using h⟩

/-- The placement of the `CZ` layer (one scratch port per edge). -/
def graphEmb : P.Res ⊕ P.QEdge ↪ P.PWire :=
  ⟨Sum.map id P.graphEw, Function.Injective.sumMap Function.injective_id P.graphEw.injective⟩

/-- `(-1)^{q_{0,S}}` on every catalyst register: all `CZ` edges. -/
noncomputable def graphProg : Program P.PWire :=
  placeProg P.graphEmb (GraphPhase.compile P.qU P.qV)

/-- **`C_{Q_0}`**: `H_odd`, then `(-1)^{q_0}`. -/
noncomputable def cQ0Prog : Program P.PWire := P.hOddProg ++ P.graphProg

/-! ## `U_F` -/

/-- The logical wires of the coherent write `U_F`: the wires of `κ_in`
(controls) and the targets `W_1^{pre}`, `κ_1`. -/
def uFResFun : P.KinW ⊕ P.RecT → P.Res
  | .inl q => ⟨P.kinW q, rfl⟩
  | .inr (.inl a) => ⟨.pre a, rfl⟩
  | .inr (.inr ⟨i, w⟩) => ⟨.outer1 i w, rfl⟩

theorem uFResFun_injective : Function.Injective P.uFResFun := by
  rintro (⟨⟨i, S, τ, r⟩, w⟩ | a | ⟨i, w⟩) (⟨⟨i', S', τ', r'⟩, w'⟩ | a' | ⟨i', w'⟩) h <;>
    have h := congrArg Subtype.val h <;> simp only [uFResFun, kinW, kinWire, reduceCtorEq] at h <;>
    first | (cases h; rfl)

/-- The logical wires of `U_F`. -/
def uFEa : P.KinW ⊕ P.RecT ↪ P.Res := ⟨P.uFResFun, P.uFResFun_injective⟩

/-- The work of `U_F` in the scratch. -/
def uFEw : P.WriteWork ↪ P.Scratch :=
  ⟨fun w => .inr (.inr (.inr (.inl w))), fun w w' h => by simpa using h⟩

/-- The placement of the coherent write `U_F`. -/
def uFEmbFun : (P.KinW ⊕ P.RecT) ⊕ P.WriteWork → P.PWire := Sum.map P.uFEa P.uFEw

theorem uFEmbFun_injective : Function.Injective P.uFEmbFun :=
  Function.Injective.sumMap P.uFEa.injective P.uFEw.injective

/-- The placement of `U_F`. -/
def uFEmb : (P.KinW ⊕ P.RecT) ⊕ P.WriteWork ↪ P.PWire := ⟨P.uFEmbFun, P.uFEmbFun_injective⟩

/-- **`U_F`**: `W_1^{pre} += Φ(κ_in)`, `κ_1 += Φ(κ_in)` (one coherent
write). -/
noncomputable def uFProg : Program P.PWire := placeProg P.uFEmb (CoherentWrite.compile P.uFRows)

/-! ## `P_res` -/

/-- **`P_res = U_F C_{Q_0} U_sw U_tel`** (time order `U_tel`, `U_sw`,
`C_{Q_0}`, `U_F`), on the fresh wires and the scratch. -/
noncomputable def prepProg : Program P.PWire := P.uTelProg ++ P.uSwProg ++ P.cQ0Prog ++ P.uFProg

/-! ## Operators restricted to the fresh wires -/

/-- A fresh-wire state extended by `|0⟩` on the measured inputs. -/
def extRes (φ : Ket P.Res) : Ket (PairWire P) := fun y =>
  if ∀ a, y (.data a) = false then φ fun r => y r.1 else 0

theorem onRes_eq (O : Ket (PairWire P) → Ket (PairWire P)) (φ : Ket P.Res) :
    P.onRes O φ = fun r => O (P.extRes φ) (P.withZeroData r) := rfl

/-- `O` keeps states supported on `|0⟩` inputs supported there (it never
touches the measured inputs). -/
def KeepsData (O : Ket (PairWire P) → Ket (PairWire P)) : Prop :=
  ∀ φ, P.extRes (P.onRes O φ) = O (P.extRes φ)

theorem onRes_comp (O₁ O₂ : Ket (PairWire P) → Ket (PairWire P)) (h : P.KeepsData O₁)
    (φ : Ket P.Res) : P.onRes (O₂ ∘ O₁) φ = P.onRes O₂ (P.onRes O₁ φ) := by
  funext r
  change O₂ (O₁ (P.extRes φ)) _ = O₂ (P.extRes (P.onRes O₁ φ)) _
  rw [h]

theorem keepsData_comp {O₁ O₂ : Ket (PairWire P) → Ket (PairWire P)} (h₁ : P.KeepsData O₁)
    (h₂ : P.KeepsData O₂) : P.KeepsData (O₂ ∘ O₁) := by
  intro φ
  rw [P.onRes_comp _ _ h₁, h₂, h₁]
  rfl

theorem withZeroData_restrict (y : PairWire P → Bool) (h : ∀ a, y (.data a) = false) :
    P.withZeroData (fun r => y r.1) = y := by
  funext w
  cases w <;> simp_all [withZeroData, PairWire.isData, PairWire.dataY]

/-- A basis permutation that fixes the measured inputs keeps data. -/
theorem keepsData_perm (F : (PairWire P → Bool) → PairWire P → Bool)
    (hF : ∀ y a, F y (.data a) = y (.data a)) : P.KeepsData (fun ψ y => ψ (F y)) := by
  intro φ
  funext y
  by_cases h : ∀ a, y (.data a) = false
  · simp only [extRes, onRes, h, implies_true, ite_true, P.withZeroData_restrict y h]
  · have h' : ¬ ∀ a, F y (.data a) = false := by simpa [hF] using h
    simp only [extRes, h, h', ite_false]

theorem keepsData_outerSwOp : P.KeepsData P.outerSwOp := P.keepsData_perm _ fun _ _ => rfl

/-! ### Programs on the fresh wires -/

/-- The fresh wires as wires of the pair. -/
def resEmb : P.Res ↪ PairWire P := Function.Embedding.subtype _

theorem notMem_range_resEmb {w : PairWire P} (h : w ∉ Set.range P.resEmb) :
    ∃ a, w = .data a := by
  cases w with
  | data a => exact ⟨a, rfl⟩
  | _ => exact absurd ⟨⟨_, rfl⟩, rfl⟩ h

theorem data_notMem_range (a : P.Y) : (PairWire.data a : PairWire P) ∉ Set.range P.resEmb := by
  rintro ⟨r, hr⟩
  have := r.2
  simp only [resEmb, Function.Embedding.subtype_apply] at hr
  rw [hr] at this
  simp [PairWire.isData, PairWire.dataY] at this

theorem extRes_eq (φ : Ket P.Res) :
    P.extRes φ = relabel (placeEquiv P.resEmb) (tensor φ (NativeBank.basis fun _ => false)) := by
  classical
  funext y
  have hz : (∀ a, y (.data a) = false) ↔
      (fun o : PlaceOut P.resEmb => y o.1) = fun _ => false := by
    constructor
    · intro h
      funext o
      obtain ⟨a, ha⟩ := P.notMem_range_resEmb o.2
      rw [ha]; exact h a
    · intro h a
      exact congrFun h ⟨.data a, P.data_notMem_range a⟩
  simp only [extRes, relabel, tensor, NativeBank.basis, Function.comp_def, placeEquiv_inl,
    placeEquiv_inr]
  by_cases h : ∀ a, y (.data a) = false
  · rw [ite_eq_left h, ite_eq_left (hz.mp h), mul_one]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hz.mpr h')), mul_zero]

/-- A program on the fresh wires, run on the pair, never touches the
measured inputs. -/
theorem run_res (q : Program P.Res) (φ : Ket P.Res) :
    run (q.map (Layer.rename P.resEmb)) (P.extRes φ) = P.extRes (run q φ) := by
  rw [← placeProg_eq, extRes_eq, placeProg_run, extRes_eq]

theorem onRes_extRes (O : Ket (PairWire P) → Ket (PairWire P)) (φ : Ket P.Res) :
    P.onRes O φ = fun r => O (P.extRes φ) (P.withZeroData r) := rfl

theorem extRes_withZeroData (φ : Ket P.Res) (r : P.Res → Bool) :
    P.extRes φ (P.withZeroData r) = φ r := by
  have h1 : ∀ a, P.withZeroData r (.data a) = false := fun a => by
    simp [withZeroData, PairWire.isData, PairWire.dataY]
  have h2 : (fun r' : P.Res => P.withZeroData r r'.1) = r := by
    funext r'
    simp [withZeroData, r'.2]
  simp only [extRes, h1, implies_true, ite_true, h2]

theorem onRes_of_ext {O : Ket (PairWire P) → Ket (PairWire P)} {Q : Ket P.Res → Ket P.Res}
    (h : ∀ φ, O (P.extRes φ) = P.extRes (Q φ)) (φ : Ket P.Res) : P.onRes O φ = Q φ := by
  funext r
  rw [onRes_extRes, h]
  exact P.extRes_withZeroData _ r

theorem keepsData_of_ext {O : Ket (PairWire P) → Ket (PairWire P)} {Q : Ket P.Res → Ket P.Res}
    (h : ∀ φ, O (P.extRes φ) = P.extRes (Q φ)) : P.KeepsData O := by
  intro φ
  rw [P.onRes_of_ext h, h]

/-- A basis permutation fixing the measured inputs, restricted to the fresh
wires. -/
theorem onRes_perm (F : (PairWire P → Bool) → PairWire P → Bool)
    (hF : ∀ y a, F y (.data a) = y (.data a)) (φ : Ket P.Res) :
    P.onRes (fun ψ y => ψ (F y)) φ = fun r => φ (fun r' => F (P.withZeroData r) r'.1) := by
  funext r
  have h1 : ∀ a, F (P.withZeroData r) (.data a) = false := fun a => by
    rw [hF]; simp [withZeroData, PairWire.isData, PairWire.dataY]
  simp only [onRes_extRes, extRes, h1, implies_true, ite_true]

/-- `∏_τ U_{Bell,τ}` as a program on the fresh wires. -/
noncomputable def bellRes : Program P.Res :=
  (Finset.univ : Finset P.TauIdx).toList.flatMap fun x =>
    Kernels.uBell (P.innerCtlRes (x, false)) (P.innerCtlRes (x, true))
      (fun h => P.tauJ1_ne_tauJ2 x (congrArg Subtype.val h))

/-- `∏_τ U_{Bell,τ}^†` as a program on the fresh wires. -/
noncomputable def bellInvRes : Program P.Res :=
  (Finset.univ : Finset P.TauIdx).toList.flatMap fun x =>
    Kernels.uBellInv (P.innerCtlRes (x, false)) (P.innerCtlRes (x, true))
      (fun h => P.tauJ1_ne_tauJ2 x (congrArg Subtype.val h))

theorem bellConjProg_eq : P.bellConjProg = P.bellRes.map (Layer.rename P.resEmb) := by
  rw [bellConjProg, bellRes, List.map_flatMap]
  rfl

theorem bellConjInvProg_eq : P.bellConjInvProg = P.bellInvRes.map (Layer.rename P.resEmb) := by
  rw [bellConjInvProg, bellInvRes, List.map_flatMap]
  rfl

theorem bellConj_ext (φ : Ket P.Res) :
    run P.bellConjProg (P.extRes φ) = P.extRes (run P.bellRes φ) := by
  rw [bellConjProg_eq, run_res]

theorem bellConjInv_ext (φ : Ket P.Res) :
    run P.bellConjInvProg (P.extRes φ) = P.extRes (run P.bellInvRes φ) := by
  rw [bellConjInvProg_eq, run_res]

theorem keepsData_bellConj : P.KeepsData (run P.bellConjProg) := P.keepsData_of_ext P.bellConj_ext

theorem keepsData_innerSwOp : P.KeepsData P.innerSwOp := P.keepsData_perm _ fun _ _ => rfl

theorem keepsData_bellConjInv : P.KeepsData (run P.bellConjInvProg) :=
  P.keepsData_of_ext P.bellConjInv_ext

theorem keepsData_uSwOp : P.KeepsData P.uSwOp :=
  P.keepsData_comp (P.keepsData_comp (P.keepsData_comp P.keepsData_outerSwOp P.keepsData_bellConj)
    P.keepsData_innerSwOp) P.keepsData_bellConjInv

theorem wzd_val (x : P.Res → Bool) (r : P.Res) : P.withZeroData x r.1 = x r := by
  simp [withZeroData, r.2]

/-! ### `C_{Q_0}` on the fresh wires -/

/-- The odd catalyst wires among the fresh wires. -/
noncomputable def oddRes (r : P.Res) : Bool := P.oddCat r.1

omit P in
theorem phase_parity (l : List Bool) : phase (Junction.parity l) = (l.map phase).prod := by
  induction l with
  | nil => simp [Junction.parity, phase]
  | cons b l ih =>
    simp only [Junction.parity, List.foldr_cons, List.map_cons, List.prod_cons] at *
    rw [phase_xor, ih]

omit P in
theorem phase_qEdges {R : Type} (π : Finset (R × R)) (z : R → Bool) :
    phase (qEdges π z) = ∏ e ∈ π, phase (z e.1 && z e.2) := by
  classical
  unfold qEdges
  induction π using Finset.induction_on with
  | empty => simp [phase]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Nat.bodd_add, phase_xor, ih, Finset.prod_insert ha]
    cases z a.1 && z a.2 <;> rfl

/-- The `C_{Q_0}` phase of the catalyst register `ρ`. -/
noncomputable def q0Reg (y : PairWire P → Bool) (ρ : P.CatIdx) : ℂ :=
  ∏ S : CatalystSplitting.Subsets (P.catArity ρ),
    phase (qEdges ((Popout.catReg (P.catArity_pos ρ) S).matchEdges
      (Popout.catReg (P.catArity_pos ρ) S).B) (fun j => y (P.catWire ρ (S, j))))

/-- The phase of the `CZ` layer is the product of the register phases. -/
theorem graph_phase_eq (x : P.Res → Bool) :
    GraphPhase.phase P.qU P.qV x = ∏ ρ, P.q0Reg (P.withZeroData x) ρ := by
  unfold GraphPhase.phase q0Reg
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [phase_qEdges]
  refine Eq.trans ?_ (Finset.prod_coe_sort _ _)
  refine Finset.prod_congr rfl fun e _ => ?_
  change phase (x (P.catRes ρ (S, e.1.2)) && x (P.catRes ρ (S, e.1.1))) =
    phase (P.withZeroData x (P.catRes ρ (S, e.1.1)).1 &&
      P.withZeroData x (P.catRes ρ (S, e.1.2)).1)
  rw [P.wzd_val, P.wzd_val, Bool.and_comm]

/-- `(-1)^{q_0}` is the product of the register phases. -/
theorem q0All_phase (y : PairWire P → Bool) : phase (eval P.q0All y) = ∏ ρ, P.q0Reg y ρ := by
  rw [q0All, Junction.eval_sum, phase_parity, List.map_map, List.map_append, List.map_append,
    List.prod_append, List.prod_append, List.map_map, List.map_map, List.map_map,
    Finset.prod_map_toList, Finset.prod_map_toList, Finset.prod_map_toList,
    Fintype.prod_sum_type, Fintype.prod_sum_type, mul_assoc, Fintype.prod_sigma,
    Fintype.prod_sigma, Fintype.prod_sigma]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun S _ => ?_
    simp only [Function.comp_apply, eval_q0R]
    rfl
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun S _ => ?_
    simp only [Function.comp_apply, eval_q0R]
    rfl
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun S _ => ?_
    simp only [Function.comp_apply, eval_q0R]
    rfl

/-- `C_{Q_0}` on the fresh wires. -/
noncomputable def cQ0Res (φ : Ket P.Res) : Ket P.Res :=
  phaseOp (fun r => eval P.q0All (P.withZeroData r)) (run [TerminalChain.boundary P.oddRes] φ)

theorem oddCat_placeEquiv : P.oddCat ∘ placeEquiv P.resEmb = Sum.elim P.oddRes fun _ => false := by
  funext w
  rcases w with r | o
  · rw [Function.comp_apply, placeEquiv_inl]
    rfl
  · obtain ⟨a, ha⟩ := P.notMem_range_resEmb o.2
    simp [ha, oddCat]

theorem boundary_ext (φ : Ket P.Res) :
    run [TerminalChain.boundary P.oddCat] (P.extRes φ) =
      P.extRes (run [TerminalChain.boundary P.oddRes] φ) := by
  rw [extRes_eq, boundary_relabel_equiv, oddCat_placeEquiv, Popout.boundary_tensor, extRes_eq]

theorem phaseOp_ext (c : (PairWire P → Bool) → Bool) (φ : Ket P.Res) :
    phaseOp c (P.extRes φ) = P.extRes (phaseOp (fun r => c (P.withZeroData r)) φ) := by
  funext y
  simp only [phaseOp, extRes]
  by_cases h : ∀ a, y (.data a) = false
  · rw [ite_eq_left h, ite_eq_left h, P.withZeroData_restrict y h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem cQ0_ext (φ : Ket P.Res) : P.cQ0Op (P.extRes φ) = P.extRes (P.cQ0Res φ) := by
  rw [cQ0Op, boundary_ext, phaseOp_ext]
  rfl

theorem keepsData_cQ0Op : P.KeepsData P.cQ0Op := P.keepsData_of_ext P.cQ0_ext

/-! ### The basis maps of the compiled permutations -/

omit P in
theorem perm_pow_toNat {R : Type} (A : Equiv.Perm R) (b : Bool) (j : R) :
    (A ^ b.toNat) j = if b then A j else j := by
  cases b <;> simp

theorem outer_fire1 (x : P.Res → Bool) (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i))
    (j : SwapPairs (P.catK1 i T)) :
    Efficient.ControlledSwap.fire P.outerControls (x ∘ P.outerEa) (.inl ⟨i, T, j⟩) =
      CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire1 i p)) T.1 := by
  rw [← parity_toList]
  simp only [Efficient.ControlledSwap.fire, outerControls, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply]
  rw [← P.outerCtlRes_ctl1, P.wzd_val]
  rfl

theorem outer_fire2 (x : P.Res → Bool) (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i))
    (j : SwapPairs (P.catK2 i S)) :
    Efficient.ControlledSwap.fire P.outerControls (x ∘ P.outerEa) (.inr ⟨i, S, j⟩) =
      CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire2 i p)) S.1 := by
  rw [← parity_toList]
  simp only [Efficient.ControlledSwap.fire, outerControls, List.map_map]
  congr 1

/-- The compiled outer swaps move the wires as `outerSwMap`. -/
theorem outerSw_key (x : P.Res → Bool) (r : P.Res) :
    glue P.outerEa (Efficient.ControlledSwap.moved P.outerControls (x ∘ P.outerEa)) x r =
      P.outerSwMap (P.withZeroData x) r.1 := by
  by_cases hr : r ∈ Set.range P.outerEa
  · obtain ⟨z, rfl⟩ := hr
    rw [glue_e]
    rcases z with ((c | d) | d)
    · rcases c with a | a
      · exact (P.wzd_val x ⟨.work a, rfl⟩).symm
      · exact (P.wzd_val x ⟨.pre a, rfl⟩).symm
    · rcases d with ⟨i, T, j⟩ | ⟨i, S, j⟩
      · simp only [Efficient.ControlledSwap.moved, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
        rw [P.outer_fire1]
        change _ = P.withZeroData x (.outer1 i (T, ((P.catK1 i T).A ^
          (CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire1 i p)) T.1).toNat) j.1))
        rw [perm_pow_toNat]
        cases CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire1 i p)) T.1
        · exact (P.wzd_val x ⟨.outer1 i (T, j.1), rfl⟩).symm
        · exact (P.wzd_val x ⟨.outer1 i (T, (P.catK1 i T).A j.1), rfl⟩).symm
      · simp only [Efficient.ControlledSwap.moved, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
        rw [P.outer_fire2]
        change _ = P.withZeroData x (.outer2 i (S, ((P.catK2 i S).A ^
          (CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire2 i p)) S.1).toNat) j.1))
        rw [perm_pow_toNat]
        cases CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire2 i p)) S.1
        · exact (P.wzd_val x ⟨.outer2 i (S, j.1), rfl⟩).symm
        · exact (P.wzd_val x ⟨.outer2 i (S, (P.catK2 i S).A j.1), rfl⟩).symm
    · rcases d with ⟨i, T, j⟩ | ⟨i, S, j⟩
      · simp only [Efficient.ControlledSwap.moved, Sum.elim_inr, Function.comp_apply]
        rw [P.outer_fire1]
        change _ = P.withZeroData x (.outer1 i (T, ((P.catK1 i T).A ^
          (CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire1 i p)) T.1).toNat)
            ((P.catK1 i T).A j.1)))
        rw [perm_pow_toNat]
        cases CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire1 i p)) T.1
        · exact (P.wzd_val x ⟨.outer1 i (T, (P.catK1 i T).A j.1), rfl⟩).symm
        · simp only [ite_true, (P.catK1 i T).A_invol]
          exact (P.wzd_val x ⟨.outer1 i (T, j.1), rfl⟩).symm
      · simp only [Efficient.ControlledSwap.moved, Sum.elim_inr, Function.comp_apply]
        rw [P.outer_fire2]
        change _ = P.withZeroData x (.outer2 i (S, ((P.catK2 i S).A ^
          (CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire2 i p)) S.1).toNat)
            ((P.catK2 i S).A j.1)))
        rw [perm_pow_toNat]
        cases CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire2 i p)) S.1
        · exact (P.wzd_val x ⟨.outer2 i (S, (P.catK2 i S).A j.1), rfl⟩).symm
        · simp only [ite_true, (P.catK2 i S).A_invol]
          exact (P.wzd_val x ⟨.outer2 i (S, j.1), rfl⟩).symm
  · rw [glue_out _ _ _ _ hr]
    obtain ⟨w, hw⟩ := r
    cases w with
    | work a => exact absurd ⟨.inl (.inl (.inl a)), rfl⟩ hr
    | pre a => exact absurd ⟨.inl (.inl (.inr a)), rfl⟩ hr
    | outer1 i w =>
      obtain ⟨T, j⟩ := w
      have hfix : (P.catK1 i T).A j = j := by
        by_contra hne
        rcases lt_trichotomy j.val ((P.catK1 i T).A j).val with hlt | heq | hgt
        · exact hr ⟨.inl (.inr (.inl ⟨i, T, ⟨j, hlt⟩⟩)), rfl⟩
        · exact hne (ZMod.val_injective _ heq).symm
        · refine hr ⟨.inr (.inl ⟨i, T, ⟨(P.catK1 i T).A j, by rwa [(P.catK1 i T).A_invol]⟩⟩), ?_⟩
          apply Subtype.ext
          change PairWire.outer1 i (T, (P.catK1 i T).A ((P.catK1 i T).A j)) = _
          rw [(P.catK1 i T).A_invol]
      change _ = P.withZeroData x (.outer1 i (T, ((P.catK1 i T).A ^
          (CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire1 i p)) T.1).toNat) j))
      rw [perm_pow_toNat, hfix, ite_self]
      exact (P.wzd_val x ⟨_, hw⟩).symm
    | outer2 i w =>
      obtain ⟨S, j⟩ := w
      have hfix : (P.catK2 i S).A j = j := by
        by_contra hne
        rcases lt_trichotomy j.val ((P.catK2 i S).A j).val with hlt | heq | hgt
        · exact hr ⟨.inl (.inr (.inr ⟨i, S, ⟨j, hlt⟩⟩)), rfl⟩
        · exact hne (ZMod.val_injective _ heq).symm
        · refine hr ⟨.inr (.inr ⟨i, S, ⟨(P.catK2 i S).A j, by rwa [(P.catK2 i S).A_invol]⟩⟩), ?_⟩
          apply Subtype.ext
          change PairWire.outer2 i (S, (P.catK2 i S).A ((P.catK2 i S).A j)) = _
          rw [(P.catK2 i S).A_invol]
      change _ = P.withZeroData x (.outer2 i (S, ((P.catK2 i S).A ^
          (CatalystSplitting.parity (fun p => P.withZeroData x (P.prepWire2 i p)) S.1).toNat) j))
      rw [perm_pow_toNat, hfix, ite_self]
      exact (P.wzd_val x ⟨_, hw⟩).symm
    | _ => exact (P.wzd_val x ⟨_, hw⟩).symm

theorem inner_fire (x : P.Res → Bool) (xi : P.InnerIdx)
    (Sin : CatalystSplitting.Subsets (P.tOf xi + 2)) (j : SwapPairs (P.catIn xi Sin)) :
    Efficient.ControlledSwap.fire P.innerControls (x ∘ P.innerEa) ⟨xi, Sin, j⟩ =
      P.innerCtrl (P.tauOf xi) Sin (P.withZeroData x) := by
  have h1 : P.withZeroData x (P.tauJ1 (P.tauOf xi)) = x (P.innerCtlRes (P.tauOf xi, false)) :=
    P.wzd_val x (P.innerCtlRes (P.tauOf xi, false))
  have h2 : P.withZeroData x (P.tauJ2 (P.tauOf xi)) = x (P.innerCtlRes (P.tauOf xi, true)) :=
    P.wzd_val x (P.innerCtlRes (P.tauOf xi, true))
  simp only [Efficient.ControlledSwap.fire, innerControls, innerCtrl, h1, h2]
  by_cases h0 : (0 : Fin (P.tOf xi + 2)) ∈ Sin.1 <;> by_cases h1' : (1 : Fin (P.tOf xi + 2)) ∈ Sin.1 <;>
    simp [h0, h1', Junction.parity] <;> rfl

theorem inner_fix (xi : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf xi + 2))
    (j : ZMod (2 ^ (P.tOf xi + 2))) (hw : (P.kinWire xi (Sin, j)).isData = false)
    (hr : (⟨P.kinWire xi (Sin, j), hw⟩ : P.Res) ∉ Set.range P.innerEa) :
    (P.catIn xi Sin).A j = j := by
  by_contra hne
  rcases lt_trichotomy j.val ((P.catIn xi Sin).A j).val with hlt | heq | hgt
  · exact hr ⟨.inl (.inr ⟨xi, Sin, ⟨j, hlt⟩⟩), rfl⟩
  · exact hne (ZMod.val_injective _ heq).symm
  · refine hr ⟨.inr ⟨xi, Sin, ⟨(P.catIn xi Sin).A j, by rwa [(P.catIn xi Sin).A_invol]⟩⟩, ?_⟩
    apply Subtype.ext
    change P.kinWire xi (Sin, (P.catIn xi Sin).A ((P.catIn xi Sin).A j)) = _
    rw [(P.catIn xi Sin).A_invol]

theorem inner_fixed_val (x : P.Res → Bool) (xi : P.InnerIdx)
    (Sin : CatalystSplitting.Subsets (P.tOf xi + 2)) (j : ZMod (2 ^ (P.tOf xi + 2)))
    (hfix : (P.catIn xi Sin).A j = j) (b : Bool) :
    P.withZeroData x (P.kinWire xi (Sin, ((P.catIn xi Sin).A ^ b.toNat) j)) =
      x ⟨P.kinWire xi (Sin, j), rfl⟩ := by
  rw [perm_pow_toNat, hfix, ite_self]
  exact P.wzd_val x ⟨_, rfl⟩

/-- The compiled inner swaps move the wires as `innerSwMap`. -/
theorem innerSw_key (x : P.Res → Bool) (r : P.Res) :
    glue P.innerEa (Efficient.ControlledSwap.moved P.innerControls (x ∘ P.innerEa)) x r =
      P.innerSwMap (P.withZeroData x) r.1 := by
  by_cases hr : r ∈ Set.range P.innerEa
  · obtain ⟨z, rfl⟩ := hr
    rw [glue_e]
    rcases z with ((c | d) | d)
    · rcases c with ⟨xt, _ | _⟩
      · exact (P.wzd_val x (P.innerCtlRes (xt, false))).symm
      · exact (P.wzd_val x (P.innerCtlRes (xt, true))).symm
    · obtain ⟨⟨i, S, τ, r0⟩, Sin, j⟩ := d
      simp only [Efficient.ControlledSwap.moved, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      rw [P.inner_fire]
      change _ = P.withZeroData x (.inner i S τ r0 (Sin, ((Popout.catReg (Kernels.inner_hk _) Sin).A ^
        (P.innerCtrl (P.tauOf ⟨i, S, τ, r0⟩) Sin (P.withZeroData x)).toNat) j.1))
      rw [perm_pow_toNat]
      cases P.innerCtrl (P.tauOf ⟨i, S, τ, r0⟩) Sin (P.withZeroData x)
      · exact (P.wzd_val x ⟨.inner i S τ r0 (Sin, j.1), rfl⟩).symm
      · exact (P.wzd_val x ⟨.inner i S τ r0 (Sin, (P.catIn ⟨i, S, τ, r0⟩ Sin).A j.1), rfl⟩).symm
    · obtain ⟨⟨i, S, τ, r0⟩, Sin, j⟩ := d
      simp only [Efficient.ControlledSwap.moved, Sum.elim_inr, Function.comp_apply]
      rw [P.inner_fire]
      change _ = P.withZeroData x (.inner i S τ r0 (Sin, ((Popout.catReg (Kernels.inner_hk _) Sin).A ^
        (P.innerCtrl (P.tauOf ⟨i, S, τ, r0⟩) Sin (P.withZeroData x)).toNat)
          ((Popout.catReg (Kernels.inner_hk _) Sin).A j.1)))
      rw [perm_pow_toNat]
      cases P.innerCtrl (P.tauOf ⟨i, S, τ, r0⟩) Sin (P.withZeroData x)
      · exact (P.wzd_val x ⟨.inner i S τ r0 (Sin, (P.catIn ⟨i, S, τ, r0⟩ Sin).A j.1), rfl⟩).symm
      · simp only [ite_true, (P.catIn ⟨i, S, τ, r0⟩ Sin).A_invol]
        exact (P.wzd_val x ⟨.inner i S τ r0 (Sin, j.1), rfl⟩).symm
  · rw [glue_out _ _ _ _ hr]
    obtain ⟨w, hw⟩ := r
    cases w with
    | inner i S τ r0 w =>
      obtain ⟨Sin, j⟩ := w
      exact (P.inner_fixed_val x ⟨i, S, τ, r0⟩ Sin j (P.inner_fix ⟨i, S, τ, r0⟩ Sin j hw hr) _).symm
    | _ => exact (P.wzd_val x ⟨_, hw⟩).symm

/-- The compiled `U_F` moves the wires as `uFMap`. -/
theorem uF_key (x : P.Res → Bool) (r : P.Res) :
    glue P.uFEa (CoherentWrite.move (CoherentWrite.values P.uFRows) CoherentWrite.controls
      (x ∘ P.uFEa)) x r = P.uFMap (P.withZeroData x) r.1 := by
  have hΦ : ∀ w, eval (P.ΦIn w) ((x ∘ P.uFEa) ∘ Sum.inl) = eval (P.Φ w) (P.withZeroData x) := by
    intro w
    rw [← P.rename_ΦIn, eval_rename]
    congr 1
  by_cases hr : r ∈ Set.range P.uFEa
  · obtain ⟨z, rfl⟩ := hr
    rw [glue_e]
    rcases z with q | b
    · obtain ⟨⟨i, S, τ, r0⟩, w⟩ := q
      simp only [CoherentWrite.move, Sum.elim_inl, Function.comp_apply]
      change _ = xor (P.withZeroData x (.inner i S τ r0 w)) (false && _)
      rw [Bool.false_and, Bool.xor_false]
      exact (P.wzd_val x ⟨.inner i S τ r0 w, rfl⟩).symm
    · have hb : b ∈ (CoherentWrite.controls : List P.RecT) :=
        Finset.mem_toList.mpr (Finset.mem_univ _)
      simp only [CoherentWrite.move, Sum.elim_inr, Function.comp_apply, hb, ite_true,
        CoherentWrite.values, uFRows, hΦ]
      rcases b with a | ⟨i, w⟩
      · change _ = xor (P.withZeroData x (.pre a)) (true && eval (P.Φ (.pre a)) (P.withZeroData x))
        rw [Bool.true_and, P.wzd_val x ⟨.pre a, rfl⟩]
        rfl
      · change _ = xor (P.withZeroData x (.outer1 i w))
          (true && eval (P.Φ (.outer1 i w)) (P.withZeroData x))
        rw [Bool.true_and, P.wzd_val x ⟨.outer1 i w, rfl⟩]
        rfl
  · rw [glue_out _ _ _ _ hr]
    obtain ⟨w, hw⟩ := r
    cases w with
    | pre a => exact absurd ⟨.inr (.inl a), rfl⟩ hr
    | outer1 i w => exact absurd ⟨.inr (.inr ⟨i, w⟩), rfl⟩ hr
    | inner i S τ r0 w => exact absurd ⟨.inl ⟨⟨i, S, τ, r0⟩, w⟩, rfl⟩ hr
    | data a => simp [PairWire.isData, PairWire.dataY] at hw
    | _ =>
      change _ = xor _ (false && _)
      rw [Bool.false_and, Bool.xor_false]
      exact (P.wzd_val x ⟨_, hw⟩).symm

/-! ### The members of `U_tel` -/

omit P in
theorem fresh_basis {W : Type} [DecidableEq W] (q : W) :
    Teleport.Fresh (NativeBank.basis fun _ : W => false) q := by
  intro z hz
  simp only [NativeBank.basis]
  rw [ite_eq_right]
  intro h
  rw [h] at hz
  exact Bool.noConfusion hz

theorem port_run_y1 (a : P.Y) (h : P.side a = .y1) (z : P.PortW a → Bool) :
    run (P.portProg a) (NativeBank.basis fun _ => false) z =
      Teleport.omega (z (.inl false)) (z (.inl true)) (z (.inr ⟨(), h⟩)) := by
  unfold portProg
  split
  · next h' =>
    rw [Teleport.omegaPrep_act (Sum.inl false : P.PortW a) (Sum.inl true)
      (Sum.inr ⟨(), h'⟩) _ _ (by simp) _ (fresh_basis _) (fresh_basis _) (fresh_basis _)]
    have hz : Teleport.zero3 (Sum.inl false : P.PortW a) (Sum.inl true) (Sum.inr ⟨(), h'⟩) z =
        fun _ => false := by
      funext q
      rcases q with (_ | _) | ⟨⟨⟩, _⟩ <;> simp [Teleport.zero3, Function.update]
    simp only [hz, NativeBank.basis, ite_true, mul_one]
  · next hne => exact absurd h hne

theorem port_run_ne (a : P.Y) (h : P.side a ≠ .y1) (z : P.PortW a → Bool) :
    run (P.portProg a) (NativeBank.basis fun _ => false) z =
      Teleport.bellPair (z (.inl false)) (z (.inl true)) := by
  unfold portProg
  split
  · next h' => exact absurd h' h
  · rw [Teleport.bellPrep_act _ _ _ _ (fresh_basis _) (fresh_basis _)]
    have hz : Function.update (Function.update z (Sum.inl false) false) (Sum.inl true) false =
        fun _ => false := by
      funext q
      rcases q with (_ | _) | ⟨⟨⟩, hq⟩
      · simp [Function.update]
      · simp [Function.update]
      · exact absurd hq h
    simp only [hz, NativeBank.basis, ite_true, mul_one]

theorem portAmp_y1 (a : P.Y) (h : P.side a = .y1) (y : PairWire P → Bool) :
    P.portAmp a y = Teleport.omega (y (.port a)) (y (.work a)) (y (.pre ⟨a, h⟩)) := by
  unfold portAmp
  split
  · rfl
  · next hne => exact absurd h hne

theorem portAmp_ne (a : P.Y) (h : P.side a ≠ .y1) (y : PairWire P → Bool) :
    P.portAmp a y = Teleport.bellPair (y (.port a)) (y (.work a)) := by
  unfold portAmp
  split
  · next h' => exact absurd h' h
  · rfl

theorem tel_port (a : P.Y) (y : P.PWire → Bool) :
    run (P.telProg (.inl a)) (NativeBank.basis fun _ => false)
        (fun w => y (P.telPlace ⟨.inl a, w⟩)) =
      P.portAmp a (P.withZeroData (y ∘ Sum.inl)) := by
  by_cases h : P.side a = .y1
  · rw [P.portAmp_y1 a h]
    exact (P.port_run_y1 a h _).trans (by
      rw [P.wzd_val (y ∘ Sum.inl) ⟨.port a, rfl⟩, P.wzd_val (y ∘ Sum.inl) ⟨.work a, rfl⟩,
        P.wzd_val (y ∘ Sum.inl) ⟨.pre ⟨a, h⟩, rfl⟩]
      rfl)
  · rw [P.portAmp_ne a h]
    exact (P.port_run_ne a h _).trans (by
      rw [P.wzd_val (y ∘ Sum.inl) ⟨.port a, rfl⟩, P.wzd_val (y ∘ Sum.inl) ⟨.work a, rfl⟩]
      rfl)

omit P in
theorem plus_run (z : Unit → Bool) :
    run ([⟨[Gate.H ()], by simp⟩] : Program Unit) (NativeBank.basis fun _ => false) z = scale := by
  rw [run_singleton]
  simp only [sweep_cons, sweep_nil, Gate.act, Slots.H, NativeBank.basis]
  have h0 : Function.update z () false = fun _ => false := by
    funext u; simp [Function.update]
  have h1 : Function.update z () true ≠ fun _ => false := fun h => by
    have := congrFun h (); simp at this
  rw [h0, ite_eq_left rfl, ite_eq_right h1]
  ring

theorem tel_lab (a : {a : P.Y // P.side a = .y0}) (y : P.PWire → Bool) :
    run (P.telProg (.inr (.inl a))) (NativeBank.basis fun _ => false)
        (fun w => y (P.telPlace ⟨.inr (.inl a), w⟩)) = scale :=
  plus_run _

theorem basis_zero_sum {A B : Type} [Fintype B] :
    (NativeBank.basis fun _ : A ⊕ B => false) = cleanInput (NativeBank.basis fun _ : A => false) := by
  rw [cleanInput_eq_tensor, ← NativeBank.tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

theorem tel_cat (ρ : P.CatIdx) (y : P.PWire → Bool) :
    run (P.telProg (.inr (.inr ρ))) (NativeBank.basis fun _ => false)
        (fun w => y (P.telPlace ⟨.inr (.inr ρ), w⟩)) =
      if ∀ c, y (.inr (.inl ⟨ρ, c⟩)) = false then
        CatalystSplitting.kappa (P.catArity ρ) (fun w => y (.inl (P.catRes ρ w))) else 0 := by
  change run (P.kp ρ).prog
    (NativeBank.basis fun _ : CatalystSplitting.Reg (P.catArity ρ) ⊕ (P.kp ρ).Anc => false) _ = _
  rw [basis_zero_sum, (P.kp ρ).exact]
  rfl

theorem telPlace_res (r : P.Res) : Sum.inl r ∈ Set.range P.telPlace := by
  obtain ⟨w, hw⟩ := r
  cases w with
  | data a => simp [PairWire.isData, PairWire.dataY] at hw
  | port a => exact ⟨⟨.inl a, .inl false⟩, rfl⟩
  | work a => exact ⟨⟨.inl a, .inl true⟩, rfl⟩
  | pre a => exact ⟨⟨.inl a.1, .inr ⟨(), a.2⟩⟩, rfl⟩
  | lab a => exact ⟨⟨.inr (.inl a), ()⟩, rfl⟩
  | outer1 i w => exact ⟨⟨.inr (.inr (.inl i)), .inl w⟩, rfl⟩
  | outer2 i w => exact ⟨⟨.inr (.inr (.inr (.inl i))), .inl w⟩, rfl⟩
  | inner i S τ r w => exact ⟨⟨.inr (.inr (.inr (.inr ⟨i, S, τ, r⟩))), .inl w⟩, rfl⟩

theorem telPlace_ne_scr (z : Σ i, P.TelW i)
    (t : P.OuterWork ⊕ P.InnerWork ⊕ P.WriteWork ⊕ P.QEdge) :
    P.telPlace z ≠ .inr (.inr t) := by
  rintro h
  obtain ⟨a | a | ρ, w⟩ := z
  · rcases w with (_ | _) | ⟨⟨⟩, hw⟩ <;> simp [telPlace, telPlaceFun] at h
  · simp [telPlace, telPlaceFun] at h
  · rcases w with w | w <;> simp [telPlace, telPlaceFun] at h

/-- The kappa factors of `resAmp` read the catalyst wires. -/
theorem kappa_wzd (y : P.PWire → Bool) (ρ : P.CatIdx) :
    CatalystSplitting.kappa (P.catArity ρ)
        (fun w => P.withZeroData (y ∘ Sum.inl) (P.catWire ρ w)) =
      CatalystSplitting.kappa (P.catArity ρ) (fun w => y (.inl (P.catRes ρ w))) :=
  congrArg _ (funext fun w => P.wzd_val (y ∘ Sum.inl) (P.catRes ρ w))

/-! ## Exactness -/

/-- **`U_tel |0⟩ = |res⟩`**, with clean scratch. -/
theorem uTel_exact :
    run P.uTelProg (NativeBank.basis fun _ : P.PWire => false) = cleanInput P.resState := by
  classical
  rw [uTelProg, FamilyPreparation.program_basis]
  funext y
  simp only [relabel, tensor]
  rw [product_apply P.TelW _ P.telPlace y _ _ (fun q => by
    simp only [Function.comp_apply, layout_inl]), Finset.prod_map_toList,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [P.tel_port, P.tel_lab, P.tel_cat, Finset.prod_const, Finset.card_univ,
    Fintype.prod_ite_zero]
  simp only [NativeBank.basis, funext_iff, Function.comp_apply, layout_inr, cleanInput, resState,
    resAmp]
  by_cases S0 : ∀ s, y (Sum.inr s) = false
  · have hA : ∀ (i : P.CatIdx) (c : (P.kp i).Anc), y (Sum.inr (Sum.inl ⟨i, c⟩)) = false :=
      fun i c => S0 _
    have hU : ∀ u : FamilyPreparation.Unused P.TelW P.telPlace (Finset.univ : Finset P.TelIdx).toList
        (Finset.nodup_toList _), y u.1 = false := by
      rintro ⟨w, hw⟩
      rcases w with r | s
      · exfalso
        obtain ⟨⟨i, w⟩, hiw⟩ := P.telPlace_res r
        obtain ⟨q, hq⟩ := index_surj P.TelW _ i (Finset.mem_toList.mpr (Finset.mem_univ i)) w
        refine hw ⟨q, ?_⟩
        change P.telPlace (FamilyPreparation.index P.TelW _ q) = _
        rw [hq, hiw]
      · exact S0 s
    rw [ite_eq_left hA, ite_eq_left hU, ite_eq_left S0, Fintype.prod_sum_type,
      Fintype.prod_sum_type, mul_one]
    simp only [mul_assoc]
    congr 1
  · rw [ite_eq_right S0]
    push Not at S0
    obtain ⟨s, hs⟩ := S0
    rcases s with ⟨ρ, c⟩ | t
    · rw [ite_eq_right (fun h => hs (h ρ c)), mul_zero, mul_zero, zero_mul]
    · have hu : (Sum.inr (Sum.inr t) : P.PWire) ∉ Set.range (FamilyPreparation.embedding P.TelW
          P.telPlace (Finset.univ : Finset P.TelIdx).toList (Finset.nodup_toList _)) := by
        rintro ⟨q, hq⟩
        exact P.telPlace_ne_scr _ t hq
      have hU' : ¬ ∀ u : FamilyPreparation.Unused P.TelW P.telPlace
          (Finset.univ : Finset P.TelIdx).toList (Finset.nodup_toList _), y u.1 = false :=
        fun h => hs (h ⟨_, hu⟩)
      rw [ite_eq_right hU', mul_zero]

theorem outerSw_exact (ψ : Ket P.Res) :
    run P.outerSwProg (cleanInput ψ) = cleanInput (P.onRes P.outerSwOp ψ) := by
  rw [outerSwProg, placeProg_clean P.outerEmb P.outerEa P.outerEw (fun _ => rfl) _
    (fun χ a => χ (Efficient.ControlledSwap.moved P.outerControls a))
    (Efficient.ControlledSwap.exact_action P.outerControls)]
  change _ = cleanInput (P.onRes (fun ψ y => ψ (P.outerSwMap y)) ψ)
  rw [P.onRes_perm P.outerSwMap (fun _ _ => rfl)]
  congr 1
  funext x
  exact congrArg ψ (funext fun r => P.outerSw_key x r)

theorem uBell_exact (ψ : Ket P.Res) :
    run P.uBellProg (cleanInput ψ) = cleanInput (P.onRes (run P.bellConjProg) ψ) := by
  rw [P.onRes_of_ext P.bellConj_ext, uBellProg, family_seq]
  have : ((Finset.univ : Finset P.TauIdx).toList.flatMap fun x =>
      (Kernels.uBell false true (by decide)).map (Layer.rename (member _ P.bellPlace x))) =
      P.bellRes.map (Layer.rename Function.Embedding.inl) := by
    rw [bellRes, List.map_flatMap]
    rfl
  rw [this, run_inl_clean]

theorem innerSw_exact (ψ : Ket P.Res) :
    run P.innerSwProg (cleanInput ψ) = cleanInput (P.onRes P.innerSwOp ψ) := by
  rw [innerSwProg, placeProg_clean P.innerEmb P.innerEa P.innerEw (fun _ => rfl) _
    (fun χ a => χ (Efficient.ControlledSwap.moved P.innerControls a))
    (Efficient.ControlledSwap.exact_action P.innerControls)]
  change _ = cleanInput (P.onRes (fun ψ y => ψ (P.innerSwMap y)) ψ)
  rw [P.onRes_perm P.innerSwMap (fun _ _ => rfl)]
  congr 1
  funext x
  exact congrArg ψ (funext fun r => P.innerSw_key x r)

theorem uBellInv_exact (ψ : Ket P.Res) :
    run P.uBellInvProg (cleanInput ψ) = cleanInput (P.onRes (run P.bellConjInvProg) ψ) := by
  rw [P.onRes_of_ext P.bellConjInv_ext, uBellInvProg, family_seq]
  have : ((Finset.univ : Finset P.TauIdx).toList.flatMap fun x =>
      (Kernels.uBellInv false true (by decide)).map (Layer.rename (member _ P.bellPlace x))) =
      P.bellInvRes.map (Layer.rename Function.Embedding.inl) := by
    rw [bellInvRes, List.map_flatMap]
    rfl
  rw [this, run_inl_clean]

/-- **`U_sw`** realizes `PairData.uSwOp`. -/
theorem uSw_exact (ψ : Ket P.Res) :
    run P.uSwProg (cleanInput ψ) = cleanInput (P.onRes P.uSwOp ψ) := by
  have e1 : P.onRes P.uSwOp ψ = P.onRes (run P.bellConjInvProg)
      (P.onRes P.innerSwOp (P.onRes (run P.bellConjProg) (P.onRes P.outerSwOp ψ))) := by
    have : P.uSwOp = run P.bellConjInvProg ∘ (P.innerSwOp ∘ (run P.bellConjProg ∘ P.outerSwOp)) :=
      rfl
    rw [this, P.onRes_comp _ _ (P.keepsData_comp (P.keepsData_comp P.keepsData_outerSwOp
      P.keepsData_bellConj) P.keepsData_innerSwOp),
      P.onRes_comp _ _ (P.keepsData_comp P.keepsData_outerSwOp P.keepsData_bellConj),
      P.onRes_comp _ _ P.keepsData_outerSwOp]
  rw [e1, uSwProg, run_append, run_append, run_append, outerSw_exact, uBell_exact,
    innerSw_exact, uBellInv_exact]

/-- **`C_{Q_0}`** realizes `PairData.cQ0Op`. -/
theorem cQ0_exact (ψ : Ket P.Res) :
    run P.cQ0Prog (cleanInput ψ) = cleanInput (P.onRes P.cQ0Op ψ) := by
  rw [P.onRes_of_ext P.cQ0_ext, cQ0Prog, run_append, hOddProg, cleanInput_eq_tensor,
    Popout.boundary_tensor, ← cleanInput_eq_tensor, graphProg,
    placeProg_clean P.graphEmb (Function.Embedding.refl _) P.graphEw (fun _ => rfl) _
      (fun χ y => GraphPhase.phase P.qU P.qV y * χ y) (GraphPhase.exact_action P.qU P.qV)]
  congr 1
  funext x
  have hx : x ∘ ⇑(Function.Embedding.refl P.Res) = x := rfl
  have hg : glue (Function.Embedding.refl P.Res) x x = x := by
    funext r
    exact glue_e (Function.Embedding.refl P.Res) x x r
  simp only [cQ0Res, phaseOp, hx, hg, graph_phase_eq, q0All_phase]
  rfl

/-- **`U_F`** realizes `PairData.uFOp`. -/
theorem uF_exact (ψ : Ket P.Res) :
    run P.uFProg (cleanInput ψ) = cleanInput (P.onRes P.uFOp ψ) := by
  rw [uFProg, placeProg_clean P.uFEmb P.uFEa P.uFEw (fun _ => rfl) _
    (fun χ a => χ (CoherentWrite.move (CoherentWrite.values P.uFRows) CoherentWrite.controls a))
    (CoherentWrite.write_exact P.uFRows)]
  change _ = cleanInput (P.onRes (fun ψ y => ψ (P.uFMap y)) ψ)
  rw [P.onRes_perm P.uFMap (fun y a => by simp [uFMap, shiftMap, PairWire.isRecTarget])]
  congr 1
  funext x
  exact congrArg ψ (funext fun r => P.uF_key x r)

/-- **`lem:general-merge`(a), exactness.** The compiled `P_res` maps `|0⟩` to
`P_res |0⟩_R` on the fresh wires and returns its scratch to `|0⟩`. -/
theorem prep_exact :
    run P.prepProg (NativeBank.basis fun _ : P.PWire => false) = cleanInput P.prepared := by
  have e : P.prepared = P.onRes P.uFOp (P.onRes P.cQ0Op (P.onRes P.uSwOp P.resState)) := by
    have : P.prepOp = P.uFOp ∘ (P.cQ0Op ∘ P.uSwOp) := rfl
    rw [prepared, this, P.onRes_comp _ _ (P.keepsData_comp P.keepsData_uSwOp P.keepsData_cQ0Op),
      P.onRes_comp _ _ P.keepsData_uSwOp]
  rw [e, prepProg, run_append, run_append, run_append, uTel_exact, uSw_exact, cQ0_exact,
    uF_exact]

/-! ## Depth -/

theorem uTel_depth : depth P.uTelProg ≤ max 5 (catDepth (max P.maxArity 5)) := by
  apply FamilyPreparation.program_depth
  rintro (a | a | ρ) _
  · change depth (P.portProg a) ≤ _
    unfold portProg
    split
    · exact le_max_of_le_left (le_of_eq (Teleport.omegaPrep_depth ..))
    · exact le_max_of_le_left (by simp [depth, Teleport.bellPrep])
  · exact le_max_of_le_left (by simp [depth, telProg])
  · exact le_trans (P.kp ρ).depth_le (le_trans (catDepth_mono (P.catArity_le ρ)) (le_max_right _ _))

theorem outerSw_depth : depth P.outerSwProg = 13 := by
  rw [outerSwProg, placeProg_depth, Efficient.ControlledSwap.compile_depth]

theorem innerSw_depth : depth P.innerSwProg = 13 := by
  rw [innerSwProg, placeProg_depth, Efficient.ControlledSwap.compile_depth]

theorem uBell_depth : depth P.uBellProg ≤ 2 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ fun _ _ => le_refl _

theorem uBellInv_depth : depth P.uBellInvProg ≤ 2 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ fun _ _ => le_refl _

theorem uSw_depth : depth P.uSwProg ≤ 13 + 2 + 13 + 2 := by
  have h1 := P.uBell_depth
  have h2 := P.uBellInv_depth
  simp only [uSwProg, depth, List.length_append] at *
  have h3 := P.outerSw_depth
  have h4 := P.innerSw_depth
  simp only [depth] at h3 h4
  omega

theorem cQ0_depth : depth P.cQ0Prog = 1 + 5 := by
  simp only [cQ0Prog, depth, List.length_append]
  have := placeProg_depth P.graphEmb (GraphPhase.compile P.qU P.qV)
  have h5 := (GraphPhase.resources P.qU P.qV).2.1
  simp only [depth] at this h5
  rw [graphProg, this, h5]
  rfl

theorem uF_depth : depth P.uFProg ≤ 13 := by
  rw [uFProg, placeProg_depth]
  exact CoherentWrite.depth_quadratic _ fun b => P.ΦIn_deg _

/-- **`lem:general-merge`(a), depth.** The depth of `P_res` depends only on
the maximal arity `k_max` of the monomials of the pair. -/
theorem prep_depth : depth P.prepProg ≤ prepBound P.maxArity := by
  have h1 := P.uTel_depth
  have h2 := P.uSw_depth
  have h3 := P.cQ0_depth
  have h4 := P.uF_depth
  simp only [prepProg, depth, List.length_append] at *
  unfold prepBound
  omega

/-! ## Width -/

/-- A default piece of a catalyst register. -/
def defaultSub (ρ : P.CatIdx) : CatalystSplitting.Subsets (P.catArity ρ) :=
  ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, P.catArity_pos ρ⟩⟩⟩

theorem catIdx_card : Fintype.card P.CatIdx ≤ Fintype.card P.Res := by
  refine Fintype.card_le_of_injective (fun ρ => P.catRes ρ (P.defaultSub ρ, 0)) ?_
  intro ρ ρ' h
  have := P.catWire_injective (a₁ := ⟨ρ, (P.defaultSub ρ, 0)⟩) (a₂ := ⟨ρ', (P.defaultSub ρ', 0)⟩)
    (congrArg Subtype.val h)
  exact congrArg Sigma.fst this

theorem kappaAnc_card :
    Fintype.card P.KappaAnc ≤ catWidth (max P.maxArity 5) * Fintype.card P.Res := by
  rw [Fintype.card_sigma]
  calc ∑ ρ, Fintype.card (P.kp ρ).Anc ≤ ∑ _ρ : P.CatIdx, catWidth (max P.maxArity 5) := by
        refine Finset.sum_le_sum fun ρ _ => ?_
        have h := (P.kp ρ).width_le
        rw [Fintype.card_sum] at h
        exact le_trans (by omega) (le_trans h (catWidth_mono (P.catArity_le ρ)))
    _ = Fintype.card P.CatIdx * catWidth (max P.maxArity 5) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ catWidth (max P.maxArity 5) * Fintype.card P.Res := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ P.catIdx_card

theorem outerControls_length (d : P.OuterPair) :
    (P.outerControls d).length ≤ max P.maxArity 5 := by
  rcases d with ⟨i, T, j⟩ | ⟨i, S, j⟩
  · simp only [outerControls, List.length_map, Finset.length_toList]
    exact le_trans (le_trans (Finset.card_le_univ _) (Fintype.card_fin _).le)
      (le_trans (P.k1_le_maxArity i) (le_max_left _ _))
  · simp only [outerControls, List.length_map, Finset.length_toList]
    exact le_trans (le_trans (Finset.card_le_univ _) (Fintype.card_fin _).le)
      (le_trans (P.k2_le_maxArity i) (le_max_left _ _))

theorem outerWork_card :
    Fintype.card P.OuterWork ≤ 196 * max P.maxArity 5 * Fintype.card P.Res := by
  refine le_trans (Efficient.ControlledSwap.work_width P.outerControls) ?_
  rw [CoherentWrite.controls, Finset.sum_map_toList, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have hc : Fintype.card P.OuterPair ≤ Fintype.card P.Res :=
    Fintype.card_le_of_injective P.outerLo fun d d' h => by
      have := P.outerEa.injective (a₁ := .inl (.inr d)) (a₂ := .inl (.inr d')) h
      simpa using this
  calc ∑ d, (P.outerControls d).length ≤ ∑ _d : P.OuterPair, max P.maxArity 5 :=
        Finset.sum_le_sum fun d _ => P.outerControls_length d
    _ = Fintype.card P.OuterPair * max P.maxArity 5 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ max P.maxArity 5 * Fintype.card P.Res := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ hc

theorem innerControls_length (d : P.InnerPair) : (P.innerControls d).length ≤ 2 := by
  obtain ⟨x, Sin, j⟩ := d
  simp only [innerControls]
  split_ifs <;> simp

theorem innerWork_card : Fintype.card P.InnerWork ≤ 392 * Fintype.card P.Res := by
  refine le_trans (Efficient.ControlledSwap.work_width P.innerControls) ?_
  rw [CoherentWrite.controls, Finset.sum_map_toList, show 392 = 196 * 2 by rfl, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have hc : Fintype.card P.InnerPair ≤ Fintype.card P.Res :=
    Fintype.card_le_of_injective P.innerLo fun d d' h => by
      have := P.innerEa.injective (a₁ := .inl (.inr d)) (a₂ := .inl (.inr d')) h
      simpa using this
  calc ∑ d, (P.innerControls d).length ≤ ∑ _d : P.InnerPair, 2 :=
        Finset.sum_le_sum fun d _ => P.innerControls_length d
    _ = Fintype.card P.InnerPair * 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ 2 * Fintype.card P.Res := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ hc

theorem qEdge_card : Fintype.card P.QEdge ≤ Fintype.card P.Res := by
  refine Fintype.card_le_of_injective P.qU ?_
  rintro ⟨ρ, S, e, he⟩ ⟨ρ', S', e', he'⟩ h
  have := P.catWire_injective (a₁ := ⟨ρ, (S, e.1)⟩) (a₂ := ⟨ρ', (S', e'.1)⟩) (congrArg Subtype.val h)
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp this
  obtain ⟨rfl, h3⟩ := Prod.mk.inj (eq_of_heq h2)
  have hB : ∀ {f : ZMod (2 ^ P.catArity ρ) × ZMod (2 ^ P.catArity ρ)},
      f ∈ (Popout.catReg (P.catArity_pos ρ) S).matchEdges (Popout.catReg (P.catArity_pos ρ) S).B →
        f.2 = (Popout.catReg (P.catArity_pos ρ) S).B f.1 := by
    intro f hf
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hf
    rfl
  have : e = e' := Prod.ext h3 (by rw [hB he, hB he', h3])
  subst this
  rfl

theorem kinWire_inj {x x' : P.InnerIdx} {w : CatalystSplitting.Reg (P.tOf x + 2)}
    {w' : CatalystSplitting.Reg (P.tOf x' + 2)} (h : P.kinWire x w = P.kinWire x' w') :
    x = x' ∧ HEq w w' := by
  obtain ⟨i, S, τ, r⟩ := x
  obtain ⟨i', S', τ', r'⟩ := x'
  simp only [kinWire] at h
  obtain ⟨rfl, h1, h2, h3, h4⟩ := PairWire.inner.inj h
  cases h1; cases h2; cases h3
  exact ⟨rfl, h4⟩

theorem slotIdx_card : Fintype.card P.SlotIdx ≤ Fintype.card P.Res := by
  refine Fintype.card_le_of_injective (fun z => (⟨P.kinWire z.1
    (z.2.1, (z.2.2.val : ZMod (2 ^ (P.tOf z.1 + 2)))), rfl⟩ : P.Res)) ?_
  intro z z' h
  obtain ⟨x, Sin, q⟩ := z
  obtain ⟨x', Sin', q'⟩ := z'
  obtain ⟨rfl, h4⟩ := P.kinWire_inj (congrArg Subtype.val h)
  have h4' : (Sin, (q.val : ZMod (2 ^ (P.tOf x + 2)))) = (Sin', (q'.val : ZMod (2 ^ (P.tOf x + 2)))) :=
    eq_of_heq h4
  obtain ⟨rfl, hz⟩ := Prod.mk.inj h4'
  have hb : P.tOf x + 2 < 2 ^ (P.tOf x + 2) := Nat.lt_two_pow_self
  have hq1 := q.isLt
  have hq2 : q'.val < P.tOf x := q'.isLt
  have hq := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hq
  rw [Fin.ext hq]

theorem recTWire_injective : Function.Injective P.recTWire := by
  rintro (a | ⟨i, w⟩) (a' | ⟨i', w'⟩) h <;> simp only [recTWire, reduceCtorEq] at h
  · cases h; rfl
  · cases h; rfl

theorem dqR_length (x : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf x + 2))
    (f : ZMod (2 ^ (P.tOf x + 2)) → P.KinW) : (dqR (P.catIn x Sin) f).length ≤ 1024 := by
  simp only [dqR, edgePoly, quadPoly, List.length_map, Finset.length_toList]
  have h5 : P.tOf x + 2 ≤ 5 := by have := P.tOf_le x; omega
  have h32 : 2 ^ (P.tOf x + 2) ≤ 32 :=
    le_trans (Nat.pow_le_pow_right (n := 2) (by norm_num) h5) (by norm_num)
  calc (dqEdges (P.catIn x Sin)).card ≤
        Fintype.card (ZMod (2 ^ (P.tOf x + 2)) × ZMod (2 ^ (P.tOf x + 2))) := Finset.card_le_univ _
    _ = 2 ^ (P.tOf x + 2) * 2 ^ (P.tOf x + 2) := by rw [Fintype.card_prod, ZMod.card]
    _ ≤ 32 * 32 := Nat.mul_le_mul h32 h32
    _ = 1024 := by norm_num

theorem ΦIn_length (w : PairWire P) :
    (P.ΦIn w).length ≤ 1024 * ((Finset.univ : Finset P.SlotIdx).filter fun z =>
      z.2.2.succ.succ ∈ z.2.1.1 ∧ ((P.litOf z.1).slots z.2.2).recWire = some w).card := by
  simp only [ΦIn, sum, List.length_flatten, List.map_map]
  rw [Finset.sum_map_toList, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun z _ => P.dqR_length _ _ _

theorem sum_filter_le : ∑ b : P.RecT, ((Finset.univ : Finset P.SlotIdx).filter fun z =>
      z.2.2.succ.succ ∈ z.2.1.1 ∧
        ((P.litOf z.1).slots z.2.2).recWire = some (P.recTWire b)).card ≤
    Fintype.card P.SlotIdx := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ z : P.SlotIdx, ∑ b : P.RecT, (if z.2.2.succ.succ ∈ z.2.1.1 ∧
          ((P.litOf z.1).slots z.2.2).recWire = some (P.recTWire b) then 1 else 0) ≤
        ∑ _z : P.SlotIdx, 1 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← Finset.card_filter]
        refine Finset.card_le_one.mpr fun b hb b' hb' => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
        exact P.recTWire_injective (Option.some.inj (hb.2.symm.trans hb'.2))
    _ = Fintype.card P.SlotIdx := by simp

theorem writeWork_card : Fintype.card P.WriteWork ≤ 7 * 1024 * Fintype.card P.Res := by
  have hdeg := CoherentWrite.write_degree P.uFRows 2 (fun b => P.ΦIn_deg _)
    CoherentWrite.controls
  refine le_trans (NativeBank.work_width _ 3 hdeg) ?_
  have hlen : (CoherentWrite.polynomial P.uFRows CoherentWrite.controls).length ≤
      1024 * Fintype.card P.Res := by
    simp only [CoherentWrite.polynomial, sum, List.length_flatten, List.map_map]
    rw [CoherentWrite.controls, Finset.sum_map_toList]
    calc ∑ b, (List.length ∘ fun j => CoherentWrite.row (P.uFRows j) j) b =
          ∑ b, (P.uFRows b).length := by simp [CoherentWrite.row]
      _ ≤ ∑ b : P.RecT, 1024 * ((Finset.univ : Finset P.SlotIdx).filter fun z =>
            z.2.2.succ.succ ∈ z.2.1.1 ∧
              ((P.litOf z.1).slots z.2.2).recWire = some (P.recTWire b)).card :=
          Finset.sum_le_sum fun b _ => P.ΦIn_length _
      _ = 1024 * ∑ b : P.RecT, ((Finset.univ : Finset P.SlotIdx).filter fun z =>
            z.2.2.succ.succ ∈ z.2.1.1 ∧
              ((P.litOf z.1).slots z.2.2).recWire = some (P.recTWire b)).card := by
          rw [Finset.mul_sum]
      _ ≤ 1024 * Fintype.card P.Res :=
          Nat.mul_le_mul_left _ (le_trans P.sum_filter_le P.slotIdx_card)
  calc (CoherentWrite.polynomial P.uFRows CoherentWrite.controls).length * (2 * 3 + 1) ≤
        1024 * Fintype.card P.Res * 7 := Nat.mul_le_mul_right _ hlen
    _ = 7 * 1024 * Fintype.card P.Res := by ring

/-- **The scratch of `P_res`** is linear in the fresh wires, with a constant
depending only on `max k_max 5`. -/
theorem scratch_card :
    Fintype.card P.Scratch ≤ scratchConst (max P.maxArity 5) * Fintype.card P.Res := by
  have h1 := P.kappaAnc_card
  have h2 := P.outerWork_card
  have h3 := P.innerWork_card
  have h4 := P.writeWork_card
  have h5 := P.qEdge_card
  change Fintype.card (P.KappaAnc ⊕ P.OuterWork ⊕ P.InnerWork ⊕ P.WriteWork ⊕ P.QEdge) ≤ _
  rw [Fintype.card_sum (α := P.KappaAnc), Fintype.card_sum (α := P.OuterWork),
    Fintype.card_sum (α := P.InnerWork), Fintype.card_sum (α := P.WriteWork)]
  unfold scratchConst
  nlinarith

end PairData

end

end DepthReduction.Manuscript.Pair
