module

public import DepthReduction.Manuscript.MergeKernels
public import DepthReduction.Manuscript.HDChain

/-! # One pair of the general merge: data, wires, polynomials, operators

The objects of one pair `H_{Y_2} D_2 H_{Y_1} D_1` of a Hadamard–diagonal chain
in the general catalytic merge (counting.tex, `sec:shared-port`, `sec:stage2`,
`sec:full-merge`, `lem:general-merge`)
itself is proved in `Manuscript.GeneralMerge`; the compiled programs are in
`Manuscript.PairPrograms`.

* **Data** (`PairData`, `PairData.WF`): the wires `Y = Y_0 ∪ Y_1 ∪ Y_2` of the
  pair with their sides, the diagonals `D_1` (old bank `2J`) and `D_2` (old
  bank `2J+1`), and the incoming frame `P_in = X^{a_in} Z^{c_in}` as
  polynomials in the transcript `Prev` of the preceding pairs
  (`deg a_in ≤ 6`, `deg c_in ≤ 1`, zero off `Y_0`).
* **Inner factors** (`Lit`, `hPrime`, `sec:stage2`(a)–(b)): the mod-2
  support of `h' = h_{2,S}(β_1, e, α_2) ⊕ Σ_{i ∈ S ∩ W_1} Σ_{T ∋ i} m_T`,
  with `m_T = q_0(β_{κ_1,T}) ⊕ g_T Δq_T(β_{κ_1,T})` expanded into its
  `t = 2` (`q_0`) and `t = 3` (`g_T Δq_T`) monomials (`hPrime_parity`).
* **Wires** (`PairWire`): the measured inputs (`data`, holding `β` after the
  Bell measurement), the Bell ports `B_j` (`port`, holding `α`), the work
  wires `W_0`, `W_1^{post}`, `W_2` (`work`), `W_1^{pre}` (`pre`), the label
  targets `W_lab` (`lab`), and the catalysts `κ_1` (`outer1`), `κ_2`
  (`outer2`), `κ_in` (`inner`). `split`: the wires are the outputs `W_out ≅ Y`
  plus the transcript wires `Rec`.
* **Polynomials** (`sec:stage2`(c)–(d), `sec:full-merge`): the singlet
  parities `m1` (`κ_1`), `mIn` (`κ_in`), `m2` (`κ_2`, with the inner Pauli
  pushed into the fixed readout, `Kernels.flipRB`), the frame exponents
  `m1At`/`m2At`, the shift polynomials `Φ` of `U_F`, the substituted kernels
  `G = Δq ∘ F` and the combined diagonal
  `D_comb = (-1)^{v · G + v_0 · t_lab}` (`dComb`, three term families).
* **Operators**: the resource state of `U_tel`, the layers `U_sw`, `C_{Q_0}`,
  `U_F` of `P_res`, the Bell measurement `𝓑`, the readout Hadamards
  `H_read`, the branch circuit, the logical pair `D_2 H_{Y_1} D_1`, and the
  frames `P_in(σ)`, `P_out(σ, τ)` of `lem:general-merge`.

Conventions. Lean programs run head first; `Frame.act` is `Z` first, then
`X`. The Bell measurement `Teleport.bellMeasure (data a) (port a)` leaves `β`
on `data a` and `α` on `port a`. Catalyst registers are
`SwitchedReadout.Register`s `Popout.catReg`; outcomes of `κ_1`, `κ_2`, `κ_in`
are read on the physical (post-`H_read`) wires.

Implementation notes:
* `Lit.erase` carries the proof that its wire is on `Y_1` (it names the wire
  `pre a`).
* `m2` follows `Kernels.flipRB` (K5): the `Z`-labels `δ_b` shift the even end
  of a `B`-pair (the `XX` bit), and the `X`-labels `δ_a` shift the odd end
  (the `ZZ` bit).
* The transcript wires `Rec` and the fresh wires `Res` are subtypes cut out by
  the Boolean projections `workY`, `isData`.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

noncomputable section

/-! ## Edge polynomials of a catalyst register -/

section Edges

variable {R W : Type} [Fintype R] [DecidableEq R]

/-- The quadratic form `Σ_{(u,v) ∈ π} y_{z u} y_{z v}` as a polynomial on the
wires `z`. -/
noncomputable def edgePoly (π : Finset (R × R)) (z : R → W) : Poly W :=
  quadPoly (π.toList.map (Prod.map z z))

theorem parity_map_eq_bodd {ι : Type} (l : List ι) (f : ι → Bool) :
    Junction.parity (l.map f) = Nat.bodd (l.map fun i => (f i).toNat).sum := by
  induction l with
  | nil => simp [Junction.parity]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.bodd_add, Junction.parity, List.foldr_cons] at *
    rw [ih]
    cases f a <;> simp

omit [Fintype R] [DecidableEq R] in
theorem eval_edgePoly (π : Finset (R × R)) (z : R → W) (x : W → Bool) :
    eval (edgePoly π z) x = qEdges π (x ∘ z) := by
  rw [edgePoly, eval_quadPoly, List.map_map, parity_map_eq_bodd, qEdges,
    ← Finset.sum_map_toList]
  rfl

omit [Fintype R] [DecidableEq R] in
theorem degree_edgePoly (π : Finset (R × R)) (z : R → W) : degreeLE (edgePoly π z) 2 :=
  degree_quadPoly _

omit [Fintype R] [DecidableEq R] in
theorem mem_edgePoly {π : Finset (R × R)} {z : R → W} {t : List W} (ht : t ∈ edgePoly π z)
    {w : W} (hw : w ∈ t) : ∃ r, w = z r := by
  simp only [edgePoly, quadPoly, List.map_map, List.mem_map, Function.comp_apply,
    Prod.map_fst, Prod.map_snd] at ht
  obtain ⟨e, _, rfl⟩ := ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The edge set `B △ A B A` of the switch `Δq` of a register. -/
def dqEdges (K : Register R) : Finset (R × R) :=
  symmDiff (K.matchEdges K.B) (K.matchEdges (K.A * K.B * K.A))

/-- The readout kernel `q_0 = q_B` of a register on the wires `z`. -/
noncomputable def q0R (K : Register R) (z : R → W) : Poly W := edgePoly (K.matchEdges K.B) z

/-- The switch `Δq = q_B + q_{ABA}` of a register on the wires `z`. -/
noncomputable def dqR (K : Register R) (z : R → W) : Poly W := edgePoly (dqEdges K) z

theorem eval_q0R (K : Register R) (z : R → W) (x : W → Bool) :
    eval (q0R K z) x = K.q0 (x ∘ z) := eval_edgePoly _ _ _

theorem eval_dqR (K : Register R) (z : R → W) (x : W → Bool) :
    eval (dqR K z) x = K.dq (x ∘ z) := by
  rw [dqR, eval_edgePoly, K.dq_eq_symmDiff]; rfl

theorem dqEdges_catReg {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    dqEdges (Popout.catReg hk S) = Popout.switchEdges hk S := rfl

end Edges

/-! ## Polynomial bookkeeping -/

section PolyTools

variable {α : Type*}

theorem degree_sum_map {ι : Type*} (l : List ι) (f : ι → Poly α) {d : ℕ}
    (h : ∀ i ∈ l, degreeLE (f i) d) : degreeLE (sum (l.map f)) d := by
  apply degree_sum
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  exact h i hi

theorem mem_sum_map {ι : Type*} {l : List ι} {f : ι → Poly α} {t : List α}
    (ht : t ∈ sum (l.map f)) : ∃ i ∈ l, t ∈ f i := by
  obtain ⟨p, hp, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  exact ⟨i, hi, ht⟩

theorem degree_nil (d : ℕ) : degreeLE ([] : Poly α) d := by
  intro t ht; simp at ht

end PolyTools

/-! ## Parities in `ℤ/2` -/

section Mod2

/-- A Boolean as an element of `ℤ/2`. -/
def bZ (b : Bool) : ZMod 2 := (b.toNat : ZMod 2)

theorem bZ_xor (a b : Bool) : bZ (xor a b) = bZ a + bZ b := by
  cases a <;> cases b <;> decide

theorem bZ_and (a b : Bool) : bZ (a && b) = bZ a * bZ b := by
  cases a <;> cases b <;> decide

theorem bZ_inj {a b : Bool} (h : bZ a = bZ b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem bZ_bodd (n : ℕ) : bZ (Nat.bodd n) = (n : ZMod 2) := by
  conv_rhs => rw [← Nat.bodd_add_div2 n]
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]; rfl

theorem bZ_parity (l : List Bool) : bZ (Junction.parity l) = (l.map bZ).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [Junction.parity, List.foldr_cons, List.map_cons, List.sum_cons] at *; rw [bZ_xor, ih]

theorem bZ_cparity {k : ℕ} (f : Fin k → Bool) (S : Finset (Fin k)) :
    bZ (CatalystSplitting.parity f S) = ∑ p ∈ S, bZ (f p) := by
  rw [CatalystSplitting.parity, bZ_bodd]; push_cast; rfl

theorem bZ_qEdges {R : Type} (π : Finset (R × R)) (z : R → Bool) :
    bZ (qEdges π z) = ∑ e ∈ π, bZ (z e.1) * bZ (z e.2) := by
  rw [qEdges, bZ_bodd]; push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← bZ_and]; rfl

theorem bZ_eval_sum {α : Type*} (ps : List (Poly α)) (v : α → Bool) :
    bZ (eval (sum ps) v) = (ps.map fun p => bZ (eval p v)).sum := by
  rw [Junction.eval_sum, bZ_parity, List.map_map]; rfl

theorem sum_map_flatMap {ι κ : Type*} (l : List ι) (f : ι → List κ) (g : κ → ZMod 2) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_oddFilter {ι : Type*} (s : Finset ι) (n : ι → ℕ) (g : ι → ZMod 2) :
    ∑ a ∈ s.filter (fun a => Odd (n a)), g a = ∑ a ∈ s, (n a : ZMod 2) * g a := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [(ZMod.natCast_eq_one_iff_odd).mpr h, one_mul]
  · rw [(ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp h), zero_mul]

theorem card_filter_mul {ι : Type*} (s : Finset ι) (q : ι → Prop) [DecidablePred q] (c : ZMod 2) :
    (((s.filter q).card : ℕ) : ZMod 2) * c = ∑ p ∈ s, if q p then c else 0 := by
  rw [Finset.natCast_card_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp


end Mod2

/-! ## 6.1 The data of one pair -/

/-- **One pair** `H_{Y_2} D_2 H_{Y_1} D_1` of the chain (`lem:general-merge`):
the wires `Y = Y_0 ∪ Y_1 ∪ Y_2` (idle wires omitted) with their sides, the
diagonals `D_1` (old bank `2J`) and `D_2` (old bank `2J+1`, `[]` for a padded
last pair), and the incoming frame `P_in(σ) = X^{a_in(σ)} Z^{c_in(σ)}` on
`Y_0`, polynomials in the transcript `σ : Prev → Bool` of the preceding pairs. -/
structure PairData where
  /-- The wires `Y_0 ∪ Y_1 ∪ Y_2` of the pair. -/
  Y : Type
  [finY : Fintype Y]
  [decY : DecidableEq Y]
  /-- The register (`Y_0`, `Y_1`, `Y_2`) of each wire. -/
  side : Y → Side
  /-- `D_1`, on `(Y_0, Y_1)`. -/
  D1 : Poly Y
  /-- `D_2`, on `(Y_1, Y_2)`. -/
  D2 : Poly Y
  /-- The transcript wires of the preceding pairs read by the incoming frame. -/
  Prev : Type
  [finPrev : Fintype Prev]
  [decPrev : DecidableEq Prev]
  /-- `a_in`, the `X` part of `P_in` (`[]` off two-sided `Y_0` wires). -/
  aIn : Y → Poly Prev
  /-- `c_in`, the `Z` part of `P_in`. -/
  cIn : Y → Poly Prev

attribute [instance] PairData.finY PairData.decY PairData.finPrev PairData.decPrev

/-- The hypotheses of `lem:general-merge` on a pair: `D_1` acts on
`(Y_0, Y_1)`, `D_2` on `(Y_1, Y_2)`, `deg a_in ≤ 6`, `deg c_in ≤ 1`, and
the incoming frame vanishes off `Y_0`. -/
structure PairData.WF (P : PairData) : Prop where
  d1 : ∀ t ∈ P.D1, ∀ a ∈ t, P.side a ≠ .y2
  d2 : ∀ t ∈ P.D2, ∀ a ∈ t, P.side a ≠ .y0
  aIn_deg : ∀ a, degreeLE (P.aIn a) 6
  cIn_deg : ∀ a, degreeLE (P.cIn a) 1
  aIn_off : ∀ a, P.side a ≠ .y0 → P.aIn a = [] ∧ P.cIn a = []

namespace PairData

variable (P : PairData)

/-! ### Derived index types -/

/-- The nonconstant monomials of `D_1` (each gets an outer catalyst `κ_1`). -/
abbrev T1 := {i : Fin P.D1.length // P.D1.get i ≠ []}

/-- The nonconstant monomials of `D_2` (each gets an outer catalyst `κ_2`). -/
abbrev T2 := {i : Fin P.D2.length // P.D2.get i ≠ []}

/-- The arity of a monomial of `D_1`. -/
def k1 (i : P.T1) : ℕ := (P.D1.get i.1).length

/-- The arity of a monomial of `D_2`. -/
def k2 (i : P.T2) : ℕ := (P.D2.get i.1).length

theorem k1_pos (i : P.T1) : 1 ≤ P.k1 i :=
  List.length_pos_iff.mpr i.2

theorem k2_pos (i : P.T2) : 1 ≤ P.k2 i :=
  List.length_pos_iff.mpr i.2

/-- The wire at input position `p` of a monomial of `D_1`. -/
def wire1 (i : P.T1) (p : Fin (P.k1 i)) : P.Y := (P.D1.get i.1).get p

/-- The wire at input position `p` of a monomial of `D_2`. -/
def wire2 (i : P.T2) (p : Fin (P.k2 i)) : P.Y := (P.D2.get i.1).get p

/-- The number of constant monomials (`[]`, a global `-1`) of `D_1` and `D_2`;
they get no catalyst and contribute `(-1)^{nConst}` to the coefficient. -/
def nConst : ℕ := (P.D1.filter (·.isEmpty)).length + (P.D2.filter (·.isEmpty)).length

/-- The catalyst register `κ_{1,T}` of subset `T` of a monomial of `D_1`. -/
abbrev catK1 (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) :
    Register (ZMod (2 ^ P.k1 i)) :=
  Popout.catReg (P.k1_pos i) T

/-- The catalyst register `κ_{2,S}` of subset `S` of a monomial of `D_2`. -/
abbrev catK2 (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) :
    Register (ZMod (2 ^ P.k2 i)) :=
  Popout.catReg (P.k2_pos i) S

/-- The swap pairs `τ = (j, A_S j)`, `j < A_S j`, of the swap layer `A_{2,S}`
on `κ_{2,S}` (`sec:stage2`(b)). -/
abbrev Tau (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) :=
  {j : ZMod (2 ^ P.k2 i) // j.val < (CatalystSplitting.A_S S.1 j).val}

theorem Tau.ne {i : P.T2} {S : CatalystSplitting.Subsets (P.k2 i)} (τ : P.Tau i S) :
    τ.1 ≠ CatalystSplitting.A_S S.1 τ.1 := by
  intro h
  have := τ.2
  rw [← h] at this
  exact lt_irrefl _ this

/-! ## 6.2 The inner factors `h'` (`sec:stage2`(a)–(b)) -/

/-- A monomial `b_r` of the shift `h'` of a catalyst piece of `D_2`:
* `t = 1` (native, host `M_2`): the Bell label `β_1`, the erasure record `e`,
  the Bell label `α_2` of one wire;
* `t = 2`: `β_{κ_1,u} β_{κ_1,B u}` (`u` even), a term of `q_0(β_{κ_1,T})`;
* `t = 3`: `ℓ_p β_{κ_1,u} β_{κ_1,v}`, `(u,v) ∈ B △ A_T B A_T`, `p ∈ T`, a
  term of `g_T Δq_T(β_{κ_1,T})`. -/
inductive Lit (P : PairData)
  | beta1 (a : P.Y)
  | erase (a : {a : P.Y // P.side a = .y1})
  | alpha2 (a : P.Y)
  | pair (i1 : P.T1) (T : CatalystSplitting.Subsets (P.k1 i1)) (u : ZMod (2 ^ P.k1 i1))
  | edge (i1 : P.T1) (T : CatalystSplitting.Subsets (P.k1 i1)) (u v : ZMod (2 ^ P.k1 i1))
      (p : Fin (P.k1 i1))
  deriving DecidableEq

variable {P} in
/-- The number `t ∈ {1,2,3}` of literals of a factor. -/
def Lit.t : Lit P → ℕ
  | .beta1 _ => 1
  | .erase _ => 1
  | .alpha2 _ => 1
  | .pair .. => 2
  | .edge .. => 3

/-- `#{i ∈ S | side (wire i) = Y_1, wire i = a}`. -/
def s1 (i2 : P.T2) (S : CatalystSplitting.Subsets (P.k2 i2)) (a : P.Y) : ℕ :=
  (S.1.filter fun p => P.side (P.wire2 i2 p) = .y1 ∧ P.wire2 i2 p = a).card

/-- `#{i ∈ S | side (wire i) = Y_2, wire i = a}`. -/
def s2 (i2 : P.T2) (S : CatalystSplitting.Subsets (P.k2 i2)) (a : P.Y) : ℕ :=
  (S.1.filter fun p => P.side (P.wire2 i2 p) = .y2 ∧ P.wire2 i2 p = a).card

/-- The multiplicity of `m_T` (piece `T` of the monomial `i1` of `D_1`) in
`h'_S`: the pairs `(p, q)`, `p ∈ S` on a wire of `Y_1`, `q ∈ T`, on the same
wire. -/
def mult (i2 : P.T2) (S : CatalystSplitting.Subsets (P.k2 i2)) (i1 : P.T1)
    (T : CatalystSplitting.Subsets (P.k1 i1)) : ℕ :=
  ((S.1 ×ˢ T.1).filter fun pq =>
    P.side (P.wire2 i2 pq.1) = .y1 ∧ P.wire2 i2 pq.1 = P.wire1 i1 pq.2).card

/-- The even wires `u` of `ℤ_{2^k}` (one end of each pair of `B`). -/
noncomputable def evens {k : ℕ} (hk : 1 ≤ k) : List (ZMod (2 ^ k)) :=
  (Finset.univ.filter fun u => Popout.oddBit hk u = false).toList

/-- **`h'_S`** (`sec:stage2`(a)): the mod-2 support of the shift of the piece
`S` of the monomial `i2` of `D_2`, as a list of factors. Mod-2
multiplicities are kept for `m_T` and for the native literals; the inside of
each `m_T` is expanded unreduced (one `t = 3` factor per position `p ∈ T`). -/
@[irreducible] noncomputable def hPrime (i2 : P.T2) (S : CatalystSplitting.Subsets (P.k2 i2)) : List (Lit P) :=
  (((Finset.univ : Finset {a : P.Y // P.side a = .y1}).filter
      fun a => Odd (P.s1 i2 S a.1)).toList.flatMap fun a => [Lit.beta1 a.1, Lit.erase a]) ++
  (((Finset.univ : Finset P.Y).filter fun a => Odd (P.s2 i2 S a)).toList.map Lit.alpha2) ++
  (((Finset.univ : Finset (Σ i1 : P.T1, CatalystSplitting.Subsets (P.k1 i1))).filter
      fun x => Odd (P.mult i2 S x.1 x.2)).toList.flatMap fun x =>
    ((evens (P.k1_pos x.1)).map fun u => Lit.pair x.1 x.2 u) ++
    ((Popout.switchEdges (P.k1_pos x.1) x.2).toList.flatMap fun e =>
      x.2.1.toList.map fun p => Lit.edge x.1 x.2 e.1 e.2 p))

/-! ## 6.3 The wires of a pair -/

/-- The wires of a pair (`lem:general-merge`): the measured inputs, the Bell
ports `B_0, B_1, B_2`, the work wires `W_0, W_1^{post}, W_2` and
`W_1^{pre}`, the label targets `W_lab`, and the catalysts `κ_1`, `κ_2`,
`κ_in` (one inner catalyst per swap pair `τ` and factor `b_r` of `h'`). -/
inductive PairWire (P : PairData)
  /-- The measured input `x` (holds `β` after the Bell measurement). -/
  | data (a : P.Y)
  /-- The Bell port `B_{side a}` (holds `α` after the Bell measurement). -/
  | port (a : P.Y)
  /-- The output work wire of `a`: `W_0`, `W_1^{post}` or `W_2`. -/
  | work (a : P.Y)
  /-- `W_1^{pre}` (erased in the `X` basis, record `e`). -/
  | pre (a : {a : P.Y // P.side a = .y1})
  /-- The label target `t ∈ W_lab` of a wire of `Y_0`. -/
  | lab (a : {a : P.Y // P.side a = .y0})
  /-- The outer catalyst `κ_1` of a monomial of `D_1`. -/
  | outer1 (i : P.T1) (w : CatalystSplitting.Reg (P.k1 i))
  /-- The outer catalyst `κ_2` of a monomial of `D_2`. -/
  | outer2 (i : P.T2) (w : CatalystSplitting.Reg (P.k2 i))
  /-- The inner catalyst `κ_in` of the factor `r` of `h'_S` on the swap pair
  `τ` of `κ_{2,S}`. -/
  | inner (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (τ : P.Tau i S)
      (r : Fin (P.hPrime i S).length) (w : CatalystSplitting.Reg (((P.hPrime i S).get r).t + 2))
  deriving DecidableEq, Fintype

namespace PairWire

variable {P}

/-- The logical wire of a measured input wire. -/
def dataY : PairWire P → Option P.Y
  | .data a => some a
  | _ => none

/-- Is this a measured input wire? -/
def isData (w : PairWire P) : Bool := w.dataY.isSome

/-- The logical wire carried by an output work wire. -/
def workY : PairWire P → Option P.Y
  | .work a => some a
  | _ => none

/-- Is this a wire of an inner catalyst `κ_in`? -/
def isInner : PairWire P → Bool
  | .inner .. => true
  | _ => false

/-- The targets of `U_F`: `W_1^{pre}` and the outer catalysts `κ_1`. -/
def isRecTarget : PairWire P → Bool
  | .pre _ => true
  | .outer1 .. => true
  | _ => false

/-- The wires carrying a readout Hadamard in `H_read`: `κ_1`, `κ_2`, `κ_in`,
`W_lab` and the erasure Hadamard on `W_1^{pre}`. -/
def readSet : PairWire P → Bool
  | .pre _ => true
  | .lab _ => true
  | .outer1 .. => true
  | .outer2 .. => true
  | .inner .. => true
  | _ => false

end PairWire

/-- The fresh wires of the pair (all wires but the measured inputs). -/
abbrev Res := {w : PairWire P // w.isData = false}

/-- The transcript wires (all wires but the output work wires): `β` on
`data`, `α` on `port`, `e` on `pre`, `w_lab`, `β_{κ_1}`, `β_{κ_2}`,
`β_{κ_in}`. -/
abbrev Rec := {w : PairWire P // w.workY = none}

/-- The output work wire `W_out(a)` of a logical wire. -/
def outW (a : P.Y) : PairWire P := .work a

/-- The wires are the outputs `W_out ≅ Y` plus the transcript wires. -/
def split : PairWire P ≃ P.Y ⊕ P.Rec where
  toFun w := match h : w.workY with
    | some a => .inl a
    | none => .inr ⟨w, h⟩
  invFun := Sum.elim P.outW Subtype.val
  left_inv w := by cases w <;> rfl
  right_inv x := by
    rcases x with a | ⟨w, hw⟩
    · rfl
    · cases w <;> first | rfl | simp [PairWire.workY] at hw

/-- The wires are the measured inputs `Y` plus the fresh wires. -/
def dataSplit : PairWire P ≃ P.Y ⊕ P.Res where
  toFun w := match h : w.dataY with
    | some a => .inl a
    | none => .inr ⟨w, by simp [PairWire.isData, h]⟩
  invFun := Sum.elim PairWire.data Subtype.val
  left_inv w := by cases w <;> rfl
  right_inv x := by
    rcases x with a | ⟨w, hw⟩
    · rfl
    · cases w <;> first | rfl | simp [PairWire.isData, PairWire.dataY] at hw

/-- A full wire assignment from the output values and the transcript. -/
def assemble (out : P.Y → Bool) (τ : P.Rec → Bool) : PairWire P → Bool :=
  fun w => Sum.elim out τ (P.split w)

/-- The transcript as a wire assignment (outputs set to `0`, never read). -/
def recEval (τ : P.Rec → Bool) : PairWire P → Bool := P.assemble (fun _ => false) τ

/-- A fresh-wire assignment, extended by `0` on the measured inputs. -/
def withZeroData (r : P.Res → Bool) : PairWire P → Bool :=
  fun w => if h : w.isData = false then r ⟨w, h⟩ else false

/-! ### Coordinates of the catalysts -/

/-- The wire `e_j` of `κ_{1,T}` of the monomial `i` of `D_1`. -/
def k1coord (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) (j : ZMod (2 ^ P.k1 i)) :
    PairWire P := .outer1 i (T, j)

/-- The wire `e_j` of `κ_{2,S}` of the monomial `i` of `D_2`. -/
def k2coord (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (j : ZMod (2 ^ P.k2 i)) :
    PairWire P := .outer2 i (S, j)

/-- The swap pairs of all pieces of all monomials of `D_2`. -/
abbrev TauIdx := Σ i : P.T2, Σ S : CatalystSplitting.Subsets (P.k2 i), P.Tau i S

/-- The first wire `j_1 = j` of a swap pair (it carries `a_τ` in the Bell
basis). -/
def tauJ1 (x : P.TauIdx) : PairWire P := P.k2coord x.1 x.2.1 x.2.2.1

/-- The second wire `j_2 = A_S j` of a swap pair (it carries `b_τ`). -/
def tauJ2 (x : P.TauIdx) : PairWire P :=
  P.k2coord x.1 x.2.1 (CatalystSplitting.A_S x.2.1.1 x.2.2.1)

theorem tauJ1_ne_tauJ2 (x : P.TauIdx) : P.tauJ1 x ≠ P.tauJ2 x := by
  intro h
  simp only [tauJ1, tauJ2, k2coord, PairWire.outer2.injEq, heq_eq_eq, Prod.mk.injEq,
    true_and] at h
  exact Tau.ne P x.2.2 h

/-- The inner catalysts: one per swap pair `τ` and factor `r` of `h'`. -/
abbrev InnerIdx := Σ i : P.T2, Σ S : CatalystSplitting.Subsets (P.k2 i),
  Σ _ : P.Tau i S, Fin (P.hPrime i S).length

/-- The factor `b_r` of an inner catalyst. -/
def litOf (x : P.InnerIdx) : Lit P := (P.hPrime x.1 x.2.1).get x.2.2.2

/-- The number of literals of the factor of an inner catalyst. -/
def tOf (x : P.InnerIdx) : ℕ := (P.litOf x).t

/-- The swap pair of an inner catalyst. -/
def tauOf (x : P.InnerIdx) : P.TauIdx := ⟨x.1, x.2.1, x.2.2.1⟩

/-- A wire of an inner catalyst. -/
noncomputable def kinWire (x : P.InnerIdx) (w : CatalystSplitting.Reg (P.tOf x + 2)) :
    PairWire P :=
  .inner x.1 x.2.1 x.2.2.1 x.2.2.2 w

/-- The wire `e_j` of `κ_{in,S_in}`. -/
noncomputable def kinCoord (x : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf x + 2))
    (j : ZMod (2 ^ (P.tOf x + 2))) : PairWire P :=
  P.kinWire x (Sin, j)

/-- The register `κ_{in,S_in}`. -/
noncomputable abbrev catIn (x : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf x + 2)) :
    Register (ZMod (2 ^ (P.tOf x + 2))) :=
  Popout.catReg (Kernels.inner_hk _) Sin

/-! ## 6.4 Polynomials -/

/-! ### Labels -/

/-- The label `v_0 = α_0 ⊕ a_in` of a wire of `Y_0` (degree `≤ 6`). -/
noncomputable def v0 (a : P.Y) : Poly (PairWire P ⊕ P.Prev) :=
  lit (.inl (.port a)) ++ rename Sum.inr (P.aIn a)

/-- The single wire read as the label of position `p` of a monomial of `D_1`
inside the singlet parities: the label target `t ∈ W_lab` on `Y_0`, the
Bell port (`α_1`) on `Y_1`. -/
def labelLit1 (i : P.T1) (p : Fin (P.k1 i)) : PairWire P :=
  match h : P.side (P.wire1 i p) with
  | .y0 => .lab ⟨_, h⟩
  | _ => .port (P.wire1 i p)

/-- The label of position `p` of a monomial of `D_1` as a polynomial (the
switch inside `D_comb`): `v_0` on `Y_0`, `α_1` on `Y_1`. -/
noncomputable def labelVal1 (i : P.T1) (p : Fin (P.k1 i)) : Poly (PairWire P ⊕ P.Prev) :=
  match P.side (P.wire1 i p) with
  | .y0 => P.v0 (P.wire1 i p)
  | _ => lit (.inl (.port (P.wire1 i p)))

/-- The prepared wire of position `p` of a monomial of `D_1`: `W_0` on `Y_0`,
`W_1^{pre}` on `Y_1`. -/
def prepWire1 (i : P.T1) (p : Fin (P.k1 i)) : PairWire P :=
  match h : P.side (P.wire1 i p) with
  | .y1 => .pre ⟨_, h⟩
  | _ => .work (P.wire1 i p)

/-- The prepared wire of position `p` of a monomial of `D_2`: `W_1^{post}` on
`Y_1`, `W_2` on `Y_2`. -/
def prepWire2 (i : P.T2) (p : Fin (P.k2 i)) : PairWire P := .work (P.wire2 i p)

/-! ### The outer catalysts `κ_1` -/

/-- The singlet parity of `κ_{1,T}` on the physical outcome:
`m_T = q_{0,T}(β) ⊕ g_T Δq_T(β)`, `g_T` the parity of the labels of `T`
(read on single wires, `labelLit1`). Degree `≤ 3`. -/
noncomputable def m1 (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) : Poly (PairWire P) :=
  q0R (P.catK1 i T) (P.k1coord i T) ++
    mul (parityPoly (T.1.toList.map (P.labelLit1 i))) (dqR (P.catK1 i T) (P.k1coord i T))

/-- The exponent of the `Z` byproduct of `κ_1` on the prepared wire of `a`
(`m_1^{(W_0)}` on `Y_0`, `m_1^{(W_1)}` on `Y_1`): `Σ_{(i, T, p ∈ T), wire p = a} m_T`. -/
noncomputable def m1At (a : P.Y) : Poly (PairWire P) :=
  sum (((Finset.univ : Finset (Σ i : P.T1, CatalystSplitting.Subsets (P.k1 i) × Fin (P.k1 i))).filter
      fun x => x.2.2 ∈ x.2.1.1 ∧ P.wire1 x.1 x.2.2 = a).toList.map fun x => P.m1 x.1 x.2.1)

/-- `m_1^{(W_0)}`. -/
noncomputable abbrev m1W0 (a : P.Y) : Poly (PairWire P) := P.m1At a

/-- `m_1^{(W_1)}`. -/
noncomputable abbrev m1W1 (a : P.Y) : Poly (PairWire P) := P.m1At a

/-! ### The inner catalysts `κ_in` -/

/-- One literal slot of an inner factor: a record (read after its own
Hadamard, popped out into `U_F`) or a label (a fixed bit, read on a single
wire inside the singlet parity, and as the polynomial `v` inside `D_comb`). -/
inductive Slot (P : PairData)
  | record (w : PairWire P)
  | label (w : PairWire P) (v : Poly (PairWire P ⊕ P.Prev))

namespace Slot

variable {P}

/-- The wire read by the slot. -/
def wire : Slot P → PairWire P
  | .record w => w
  | .label w _ => w

/-- The record wire of a record slot. -/
def recWire : Slot P → Option (PairWire P)
  | .record w => some w
  | .label .. => none

/-- The switch polynomial of a label slot (`[]` for a record). -/
def switch : Slot P → Poly (PairWire P ⊕ P.Prev)
  | .record _ => []
  | .label _ v => v

end Slot

variable {P} in
/-- The literal slots of a factor (`sec:stage2`(c)): records `e` (on
`W_1^{pre}`) and `β_{κ_1}`; labels `β_1`, `α_2` and `ℓ_3`. -/
noncomputable def Lit.slots : (l : Lit P) → Fin l.t → Slot P
  | .beta1 a => fun _ => .label (.data a) (lit (.inl (.data a)))
  | .erase a => fun _ => .record (.pre a)
  | .alpha2 a => fun _ => .label (.port a) (lit (.inl (.port a)))
  | .pair i1 T u => ![.record (P.k1coord i1 T u), .record (P.k1coord i1 T ((P.catK1 i1 T).B u))]
  | .edge i1 T u v p => ![.record (P.k1coord i1 T u), .record (P.k1coord i1 T v),
      .label (P.labelLit1 i1 p) (P.labelVal1 i1 p)]

variable {P} in
/-- The value `b_r` of a factor on a wire assignment: the product of its
literals. -/
def Lit.val (l : Lit P) (y : PairWire P → Bool) : Bool :=
  decide (∀ q, y (l.slots q).wire = true)

/-- The literal positions `q.succ.succ ∈ S_in` (positions `0`, `1` are the
prepared Bell-basis wires `a_τ`, `b_τ`, as in `Kernels.innerInputs`). -/
noncomputable def litPos (x : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf x + 2)) :
    List (Fin (P.tOf x)) :=
  (Finset.univ.filter fun q : Fin (P.tOf x) => q.succ.succ ∈ Sin.1).toList

/-- The singlet parity of `κ_{in,S_in}` on the physical outcome:
`m = q_0(β) ⊕ (h ⊕ g) Δq(β)`, the switch read on the literal wires of
`S_in` (`Popout.singletParity`). Degree `≤ 3`. -/
noncomputable def mIn (x : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf x + 2)) :
    Poly (PairWire P) :=
  q0R (P.catIn x Sin) (P.kinCoord x Sin) ++
    mul (parityPoly ((P.litPos x Sin).map fun q => ((P.litOf x).slots q).wire))
      (dqR (P.catIn x Sin) (P.kinCoord x Sin))

/-- `Σ_{S_in ∋ n} m_{S_in}`: the `Z`-shift of the inner catalyst on its
prepared position `n` (`Kernels.posShift`). -/
noncomputable def posShiftPoly (x : P.InnerIdx) (n : Fin (P.tOf x + 2)) : Poly (PairWire P) :=
  sum (((Finset.univ : Finset (CatalystSplitting.Subsets (P.tOf x + 2))).filter
    fun Sin => n ∈ Sin.1).toList.map (P.mIn x))

/-- `δ_{a,τ}`: the sum of the inner singlet parities on `a_τ` over all
factors of the swap pair `τ`. -/
noncomputable def δa (x : P.TauIdx) : Poly (PairWire P) :=
  sum ((Finset.univ : Finset (Fin (P.hPrime x.1 x.2.1).length)).toList.map
    fun r => P.posShiftPoly ⟨x.1, x.2.1, x.2.2, r⟩ 0)

/-- `δ_{b,τ}`: the sum of the inner singlet parities on `b_τ`. -/
noncomputable def δb (x : P.TauIdx) : Poly (PairWire P) :=
  sum ((Finset.univ : Finset (Fin (P.hPrime x.1 x.2.1).length)).toList.map
    fun r => P.posShiftPoly ⟨x.1, x.2.1, x.2.2, r⟩ 1)

/-! ### The outer catalysts `κ_2` -/

/-- The `X` label of the inner Pauli `(XX)^{δ_a}(ZZ)^{δ_b}` on the wire `e_j`
of `κ_{2,S}`: `Σ_{τ ∋ j} δ_{a,τ}`. -/
noncomputable def xsh (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (j : ZMod (2 ^ P.k2 i)) :
    Poly (PairWire P) :=
  sum (((Finset.univ : Finset (P.Tau i S)).filter
    fun τ => τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j).toList.map fun τ => P.δa ⟨i, S, τ⟩)

/-- The `Z` label of the inner Pauli on the wire `e_j` of `κ_{2,S}`:
`Σ_{τ ∋ j} δ_{b,τ}`. -/
noncomputable def zsh (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (j : ZMod (2 ^ P.k2 i)) :
    Poly (PairWire P) :=
  sum (((Finset.univ : Finset (P.Tau i S)).filter
    fun τ => τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j).toList.map fun τ => P.δb ⟨i, S, τ⟩)

/-- The singlet parity of `κ_{2,S}` read by the fixed, unswitched readout
`R_B` after the inner Pauli (`sec:stage2`(d)):
`m_S = Σ_{(u, B u) ∈ B} (μ_u ⊕ δ_{μ,u})(ν_{B u} ⊕ δ_{ν,u})`, the even end
shifted by the `Z` labels, the odd end by the `X` labels
(`Kernels.flipRB`). Degree `≤ 6`. -/
noncomputable def m2 (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) : Poly (PairWire P) :=
  sum ((evens (P.k2_pos i)).map fun u =>
    mul (lit (P.k2coord i S u) ++ P.zsh i S u ++ P.zsh i S ((P.catK2 i S).B u))
      (lit (P.k2coord i S ((P.catK2 i S).B u)) ++ P.xsh i S ((P.catK2 i S).B u) ++ P.xsh i S u))

/-- The exponent of the `Z` byproduct of `κ_2` on the prepared wire of `a`
(`m_2^{(W_1)}` on `Y_1`, `m_2^{(W_2)}` on `Y_2`). -/
noncomputable def m2At (a : P.Y) : Poly (PairWire P) :=
  sum (((Finset.univ : Finset (Σ i : P.T2, CatalystSplitting.Subsets (P.k2 i) × Fin (P.k2 i))).filter
      fun x => x.2.2 ∈ x.2.1.1 ∧ P.wire2 x.1 x.2.2 = a).toList.map fun x => P.m2 x.1 x.2.1)

/-- `m_2^{(W_1)}`. -/
noncomputable abbrev m2W1 (a : P.Y) : Poly (PairWire P) := P.m2At a

/-- `m_2^{(W_2)}`. -/
noncomputable abbrev m2W2 (a : P.Y) : Poly (PairWire P) := P.m2At a

/-! ### `U_F` and the combined diagonal -/

/-- The literal slots of all inner catalysts: `(x, S_in, q)`. -/
abbrev SlotIdx := Σ x : P.InnerIdx, CatalystSplitting.Subsets (P.tOf x + 2) × Fin (P.tOf x)

/-- The shift `Φ_w` of `U_F` on a record wire `w` (`W_1^{pre}` or a wire of
`κ_1`): `Σ Δq_{S_in}` over the inner pieces `S_in` containing a literal
position whose record is `w` (`Popout.recFlip`). Quadratic in `κ_in`. -/
noncomputable def Φ (w : PairWire P) : Poly (PairWire P) :=
  sum (((Finset.univ : Finset P.SlotIdx).filter fun z =>
      z.2.2.succ.succ ∈ z.2.1.1 ∧ ((P.litOf z.1).slots z.2.2).recWire = some w).toList.map
    fun z => dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1))

/-- `F(z_L, z_R) = (z_L + Φ(z_R), z_R)`: the basis map of `U_F`. -/
def uFMap : (PairWire P → Bool) → PairWire P → Bool :=
  shiftMap PairWire.isRecTarget fun w y => eval (P.Φ w) y

/-- The substituted kernel `G_{i,T} = Δq_T ∘ F` of `κ_{1,T}` (degree `≤ 4`). -/
noncomputable def G (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) : Poly (PairWire P) :=
  subst (fun j => lit (P.k1coord i T j) ++ P.Φ (P.k1coord i T j)) (edgePoly (dqEdges (P.catK1 i T)) id)

/-- The label switches of `κ_1`: `Σ_{i, T, p ∈ T} v_p · G_{i,T}` (degree
`≤ 6 + 4`). -/
noncomputable def κ1Sw : Poly (PairWire P ⊕ P.Prev) :=
  sum (((Finset.univ : Finset (Σ i : P.T1, CatalystSplitting.Subsets (P.k1 i) × Fin (P.k1 i))).filter
      fun x => x.2.2 ∈ x.2.1.1).toList.map
    fun x => mul (P.labelVal1 x.1 x.2.2) (rename Sum.inl (P.G x.1 x.2.1)))

/-- The same switches before the substitution of `F` (`Δq_T` in place of `G`). -/
noncomputable def κ1Orig : Poly (PairWire P ⊕ P.Prev) :=
  sum (((Finset.univ : Finset (Σ i : P.T1, CatalystSplitting.Subsets (P.k1 i) × Fin (P.k1 i))).filter
      fun x => x.2.2 ∈ x.2.1.1).toList.map
    fun x => mul (P.labelVal1 x.1 x.2.2) (rename Sum.inl (dqR (P.catK1 x.1 x.2.1) (P.k1coord x.1 x.2.1))))

/-- The label switches of the inner catalysts: `β_1`, `α_2`, `ℓ_3` (as the
polynomial `v_0` on `Y_0`) times `Δq_{S_in}` (degree `≤ 6 + 2`). -/
noncomputable def innerSw : Poly (PairWire P ⊕ P.Prev) :=
  sum (((Finset.univ : Finset P.SlotIdx).filter fun z => z.2.2.succ.succ ∈ z.2.1.1).toList.map
    fun z => mul ((P.litOf z.1).slots z.2.2).switch
      (rename Sum.inl (dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1))))

/-- The label write `Σ_{a ∈ Y_0} v_{0,a} t_a` (degree `≤ 6 + 1`). -/
noncomputable def labWrite : Poly (PairWire P ⊕ P.Prev) :=
  sum ((Finset.univ : Finset {a : P.Y // P.side a = .y0}).toList.map
    fun a => mul (P.v0 a.1) (lit (.inl (.lab a))))

/-- **`D_combined = (-1)^{v · G + v_0 · t_lab}`** (`lem:general-merge`(b)):
the `κ_1` label switches with the substituted kernel `G = q ∘ F`, the inner
label switches, and the label write. Degree `≤ 10`. -/
noncomputable def dComb : Poly (PairWire P ⊕ P.Prev) := sum [P.κ1Sw, P.innerSw, P.labWrite]

/-- `D_comb` before the substitution of `F` (`G` replaced by `Δq`). -/
noncomputable def dOrig : Poly (PairWire P ⊕ P.Prev) := sum [P.κ1Orig, P.innerSw, P.labWrite]

/-- Fix the transcript `σ` of the preceding pairs in a polynomial. -/
noncomputable def evalPrev (σ : P.Prev → Bool) (p : Poly (PairWire P ⊕ P.Prev)) :
    Poly (PairWire P) :=
  subst (Sum.elim lit fun q => if σ q then [[]] else []) p

/-- The `C_{Q_0}` phase: `Σ q_0` over all catalyst registers. -/
noncomputable def q0All : Poly (PairWire P) :=
  sum (((Finset.univ : Finset (Σ i : P.T1, CatalystSplitting.Subsets (P.k1 i))).toList.map
      fun x => q0R (P.catK1 x.1 x.2) (P.k1coord x.1 x.2)) ++
    ((Finset.univ : Finset (Σ i : P.T2, CatalystSplitting.Subsets (P.k2 i))).toList.map
      fun x => q0R (P.catK2 x.1 x.2) (P.k2coord x.1 x.2)) ++
    ((Finset.univ : Finset (Σ x : P.InnerIdx, CatalystSplitting.Subsets (P.tOf x + 2))).toList.map
      fun x => q0R (P.catIn x.1 x.2) (P.kinCoord x.1 x.2)))

/-! ### Semantics of `h'` and of the polynomials -/

/-- The shift of position `p` of a monomial of `D_2` (`sec:stage2`(a)):
`β_1 ⊕ e ⊕ m_1^{(W_1)}` on `Y_1`, `α_2` on `Y_2`, read on a wire
assignment. -/
noncomputable def shift2 (i : P.T2) (y : PairWire P → Bool) (p : Fin (P.k2 i)) : Bool :=
  match h : P.side (P.wire2 i p) with
  | .y1 => xor (y (.data (P.wire2 i p))) (xor (y (.pre ⟨_, h⟩)) (eval (P.m1At (P.wire2 i p)) y))
  | .y2 => y (.port (P.wire2 i p))
  | .y0 => false

omit P in
/-- A parity over a `Finset` listed in any order. -/
theorem parity_toList {k : ℕ} (S : Finset (Fin k)) (f : Fin k → Bool) :
    Junction.parity (S.toList.map f) = CatalystSplitting.parity f S := by
  rw [parity_map_eq_bodd, CatalystSplitting.parity, ← Finset.sum_map_toList]

/-- `m1` is the singlet parity of `κ_{1,T}` of `Kernels.kappaOne_site`, with
the labels read on the wires `labelLit1`. -/
theorem eval_m1 (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) (y : PairWire P → Bool) :
    eval (P.m1 i T) y = Kernels.kappaOneParity (P.k1_pos i) (fun p => y (P.labelLit1 i p))
      (fun w => y (.outer1 i w)) T := by
  rw [m1, eval_add, eval_q0R, eval_mul, eval_parityPoly, eval_dqR, List.map_map, parity_toList]
  rfl

/-! ### Proof of `hPrime_parity`: regrouping in `ℤ/2` by wire and by piece -/

theorem val_beta1 (a : P.Y) (y : PairWire P → Bool) : (Lit.beta1 a).val y = y (.data a) := by
  simp [Lit.val, Lit.slots, Lit.t, Slot.wire]

theorem val_erase (a) (y : PairWire P → Bool) : (Lit.erase a : Lit P).val y = y (.pre a) := by
  simp [Lit.val, Lit.slots, Lit.t, Slot.wire]

theorem val_alpha2 (a : P.Y) (y : PairWire P → Bool) : (Lit.alpha2 a).val y = y (.port a) := by
  simp [Lit.val, Lit.slots, Lit.t, Slot.wire]

theorem val_pair (i1 : P.T1) (T) (u) (y : PairWire P → Bool) :
    (Lit.pair i1 T u).val y = (y (P.k1coord i1 T u) && y (P.k1coord i1 T ((P.catK1 i1 T).B u))) := by
  simp [Lit.val, Lit.slots, Lit.t, Slot.wire, Fin.forall_fin_two]

theorem val_edge (i1 : P.T1) (T) (u v) (p) (y : PairWire P → Bool) :
    (Lit.edge i1 T u v p).val y =
      (y (P.k1coord i1 T u) && y (P.k1coord i1 T v) && y (P.labelLit1 i1 p)) := by
  simp [Lit.val, Lit.slots, Lit.t, Slot.wire, Fin.forall_fin_succ, Bool.and_assoc]

/-- `m_T` on `ℤ/2`. -/
theorem bZ_m1 (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) (y : PairWire P → Bool) :
    bZ (eval (P.m1 i T) y) =
      ∑ u ∈ Finset.univ.filter (fun u => Popout.oddBit (P.k1_pos i) u = false),
          bZ (y (P.k1coord i T u)) * bZ (y (P.k1coord i T ((P.catK1 i T).B u))) +
        (∑ p ∈ T.1, bZ (y (P.labelLit1 i p))) *
          ∑ e ∈ Popout.switchEdges (P.k1_pos i) T,
            bZ (y (P.k1coord i T e.1)) * bZ (y (P.k1coord i T e.2)) := by
  rw [eval_m1, Kernels.kappaOneParity, bZ_xor, bZ_and, bZ_cparity, Register.q0,
    Register.qEdges_matchEdges, bZ_bodd, Register.dq_eq_symmDiff, bZ_qEdges]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← bZ_and]; rfl


theorem bZ_shift2 (i : P.T2) (y : PairWire P → Bool) (p : Fin (P.k2 i)) :
    bZ (P.shift2 i y p) =
      (if h : P.side (P.wire2 i p) = .y1 then
          bZ (y (.data (P.wire2 i p))) + bZ (y (.pre ⟨_, h⟩)) else 0) +
      (if P.side (P.wire2 i p) = .y1 then bZ (eval (P.m1At (P.wire2 i p)) y) else 0) +
      (if P.side (P.wire2 i p) = .y2 then bZ (y (.port (P.wire2 i p))) else 0) := by
  unfold shift2
  split
  · next h => simp [h, bZ_xor]; ring
  · next h => simp [h]
  · next h => simp [h]; rfl

theorem bZ_m1At (a : P.Y) (y : PairWire P → Bool) :
    bZ (eval (P.m1At a) y) =
      ∑ x ∈ (Finset.univ : Finset (Σ i : P.T1, CatalystSplitting.Subsets (P.k1 i) × Fin (P.k1 i))).filter
        (fun x => x.2.2 ∈ x.2.1.1 ∧ P.wire1 x.1 x.2.2 = a), bZ (eval (P.m1 x.1 x.2.1) y) := by
  rw [m1At, bZ_eval_sum, List.map_map, ← Finset.sum_map_toList]; rfl

theorem sum_s1_eq (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (y : PairWire P → Bool) :
    ∑ a ∈ (Finset.univ : Finset {a : P.Y // P.side a = .y1}).filter (fun a => Odd (P.s1 i S a.1)),
        (bZ (y (.data a.1)) + bZ (y (.pre a))) =
      ∑ p ∈ S.1, (if h : P.side (P.wire2 i p) = .y1 then
          bZ (y (.data (P.wire2 i p))) + bZ (y (.pre ⟨_, h⟩)) else 0) := by
  rw [sum_oddFilter]
  simp only [s1, card_filter_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨P.wire2 i p, h⟩]
    · simp [h]
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun he => absurd (Subtype.ext he.2.symm) hb
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    exact ite_eq_right_iff.mpr fun he => absurd he.1 h

theorem sum_s2_eq (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (y : PairWire P → Bool) :
    ∑ a ∈ (Finset.univ : Finset P.Y).filter (fun a => Odd (P.s2 i S a)), bZ (y (.port a)) =
      ∑ p ∈ S.1, (if P.side (P.wire2 i p) = .y2 then bZ (y (.port (P.wire2 i p))) else 0) := by
  rw [sum_oddFilter]
  simp only [s2, card_filter_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single (P.wire2 i p)]
    · simp [h]
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun he => absurd he.2.symm hb
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    exact ite_eq_right_iff.mpr fun he => absurd he.1 h

theorem sum_mult_eq (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (y : PairWire P → Bool) :
    ∑ x ∈ (Finset.univ : Finset (Σ i1 : P.T1, CatalystSplitting.Subsets (P.k1 i1))).filter
        (fun x => Odd (P.mult i S x.1 x.2)), bZ (eval (P.m1 x.1 x.2) y) =
      ∑ p ∈ S.1, (if P.side (P.wire2 i p) = .y1 then bZ (eval (P.m1At (P.wire2 i p)) y) else 0) := by
  rw [sum_oddFilter]
  simp only [mult, card_filter_mul, Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : P.side (P.wire2 i p) = .y1
  · simp only [h, true_and, ite_true, bZ_m1At, Finset.sum_filter]
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp only
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp [eq_comm]
  · simp [h]


theorem bZ_mBlock (i1 : P.T1) (T : CatalystSplitting.Subsets (P.k1 i1)) (y : PairWire P → Bool) :
    ((((evens (P.k1_pos i1)).map fun u => Lit.pair i1 T u) ++
      ((Popout.switchEdges (P.k1_pos i1) T).toList.flatMap fun e =>
        T.1.toList.map fun p => Lit.edge i1 T e.1 e.2 p)).map fun l => bZ (l.val y)).sum =
      bZ (eval (P.m1 i1 T) y) := by
  rw [bZ_m1, List.map_append, List.sum_append, List.map_map, evens, Finset.sum_map_toList,
    sum_map_flatMap, Finset.sum_map_toList]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp [val_pair, bZ_and]
  · simp only [List.map_map, Finset.sum_map_toList, Function.comp_def, val_edge, bZ_and]
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring

theorem bZ_hPrime (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (y : PairWire P → Bool) :
    bZ (Junction.parity ((P.hPrime i S).map fun l => l.val y)) =
      ∑ a ∈ (Finset.univ : Finset {a : P.Y // P.side a = .y1}).filter (fun a => Odd (P.s1 i S a.1)),
        (bZ (y (.data a.1)) + bZ (y (.pre a))) +
      ∑ a ∈ (Finset.univ : Finset P.Y).filter (fun a => Odd (P.s2 i S a)), bZ (y (.port a)) +
      ∑ x ∈ (Finset.univ : Finset (Σ i1 : P.T1, CatalystSplitting.Subsets (P.k1 i1))).filter
        (fun x => Odd (P.mult i S x.1 x.2)), bZ (eval (P.m1 x.1 x.2) y) := by
  rw [bZ_parity, List.map_map]
  unfold hPrime
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sum_map_flatMap,
    Finset.sum_map_toList, List.map_map, Finset.sum_map_toList, sum_map_flatMap,
    Finset.sum_map_toList]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [val_beta1, val_erase]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [val_alpha2]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← bZ_mBlock]; rfl


/-- **The content of `h'`** (`sec:stage2`(a)–(b)): the factors of
`hPrime i S` multiply out to the parity over `S` of the shifts
`β_1 ⊕ e ⊕ Σ_{T ∋ i} m_T` (on `Y_1`) and `α_2` (on `Y_2`). -/
theorem hPrime_parity (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i))
    (y : PairWire P → Bool) :
    Junction.parity ((P.hPrime i S).map fun l => l.val y) =
      CatalystSplitting.parity (P.shift2 i y) S.1 := by
  apply bZ_inj
  rw [bZ_hPrime, bZ_cparity, sum_s1_eq, sum_s2_eq, sum_mult_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bZ_shift2]; ring

theorem m1_deg (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) : degreeLE (P.m1 i T) 3 :=
  degree_add (degree_mono (degree_edgePoly _ _) (by norm_num))
    (degree_mul (degree_parityPoly _) (degree_edgePoly _ _))

theorem m1At_deg (a : P.Y) : degreeLE (P.m1At a) 3 :=
  degree_sum_map _ _ fun _ _ => P.m1_deg _ _

theorem mIn_deg (x : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf x + 2)) :
    degreeLE (P.mIn x Sin) 3 :=
  degree_add (degree_mono (degree_edgePoly _ _) (by norm_num))
    (degree_mul (degree_parityPoly _) (degree_edgePoly _ _))

theorem δa_deg (x : P.TauIdx) : degreeLE (P.δa x) 3 :=
  degree_sum_map _ _ fun _ _ => degree_sum_map _ _ fun _ _ => P.mIn_deg _ _

theorem δb_deg (x : P.TauIdx) : degreeLE (P.δb x) 3 :=
  degree_sum_map _ _ fun _ _ => degree_sum_map _ _ fun _ _ => P.mIn_deg _ _

theorem m2_deg (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) : degreeLE (P.m2 i S) 6 := by
  have hx (j : ZMod (2 ^ P.k2 i)) : degreeLE (P.xsh i S j) 3 :=
    degree_sum_map _ _ fun _ _ => P.δa_deg _
  have hz (j : ZMod (2 ^ P.k2 i)) : degreeLE (P.zsh i S j) 3 :=
    degree_sum_map _ _ fun _ _ => P.δb_deg _
  apply degree_sum_map
  intro u _
  exact degree_mul (a := 3) (b := 3)
    (degree_add (degree_add (degree_mono (degree_lit _) (by norm_num)) (hz _)) (hz _))
    (degree_add (degree_add (degree_mono (degree_lit _) (by norm_num)) (hx _)) (hx _))

theorem m2At_deg (a : P.Y) : degreeLE (P.m2At a) 6 :=
  degree_sum_map _ _ fun _ _ => P.m2_deg _ _

/-- `Φ` reads only the inner catalysts `κ_in`. -/
theorem Φ_reads (w : PairWire P) : ∀ t ∈ P.Φ w, ∀ v ∈ t, v.isInner = true := by
  intro t ht v hv
  obtain ⟨z, _, hz⟩ := mem_sum_map ht
  obtain ⟨r, rfl⟩ := mem_edgePoly hz hv
  rfl

theorem Φ_deg (w : PairWire P) : degreeLE (P.Φ w) 2 :=
  degree_sum_map _ _ fun _ _ => degree_edgePoly _ _

/-- `U_F` is an involution: `Φ` reads only `κ_in`, which `U_F` never
modifies. -/
theorem uFMap_involutive : Function.Involutive P.uFMap := by
  apply shiftMap_involutive
  intro w
  apply readsOutside_eval
  intro t ht v hv
  have := P.Φ_reads w t ht v hv
  cases v <;> simp_all [PairWire.isInner, PairWire.isRecTarget]

theorem G_deg (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) : degreeLE (P.G i T) 4 := by
  have h := degree_subst (σ := fun j => lit (P.k1coord i T j) ++ P.Φ (P.k1coord i T j))
    (degree_edgePoly (dqEdges (P.catK1 i T)) id)
    (fun j => degree_add (degree_mono (degree_lit _) (by norm_num)) (P.Φ_deg _))
  exact h

theorem v0_deg (hP : P.WF) (a : P.Y) : degreeLE (P.v0 a) 6 :=
  degree_add (degree_mono (degree_lit _) (by norm_num)) (degree_rename (hP.aIn_deg a))

theorem labelVal1_deg (hP : P.WF) (i : P.T1) (p : Fin (P.k1 i)) :
    degreeLE (P.labelVal1 i p) 6 := by
  unfold labelVal1
  split
  · exact P.v0_deg hP _
  · exact degree_mono (degree_lit _) (by norm_num)

theorem switch_deg (hP : P.WF) (l : Lit P) (q : Fin l.t) : degreeLE (l.slots q).switch 6 := by
  cases l with
  | beta1 a => exact degree_mono (degree_lit _) (by norm_num)
  | erase a => exact degree_nil _
  | alpha2 a => exact degree_mono (degree_lit _) (by norm_num)
  | pair i1 T u =>
    fin_cases q <;> exact degree_nil _
  | edge i1 T u v p =>
    fin_cases q
    · exact degree_nil _
    · exact degree_nil _
    · exact P.labelVal1_deg hP _ _

/-- **`lem:general-merge`(b)**: `deg D_comb ≤ 10`. -/
theorem dComb_deg (hP : P.WF) : degreeLE P.dComb 10 := by
  apply degree_sum
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact degree_sum_map _ _ fun x _ =>
      degree_mul (P.labelVal1_deg hP _ _) (degree_rename (P.G_deg _ _))
  · exact degree_sum_map _ _ fun z _ =>
      degree_mono (degree_mul (P.switch_deg hP _ _) (degree_rename (degree_edgePoly _ _)))
        (by norm_num)
  · exact degree_sum_map _ _ fun a _ =>
      degree_mono (degree_mul (P.v0_deg hP _) (degree_lit _)) (by norm_num)

/-- No variable of `p` is a target of `U_F` (`W_1^{pre}` or `κ_1`). -/
def NoTarget (p : Poly (PairWire P ⊕ P.Prev)) : Prop :=
  ∀ t ∈ p, ∀ v ∈ t, ∀ w, v = Sum.inl w → w.isRecTarget = false

theorem eval_uF_noTarget {p : Poly (PairWire P ⊕ P.Prev)} (hp : P.NoTarget p)
    (y : PairWire P → Bool) (σ : P.Prev → Bool) :
    eval p (Sum.elim (P.uFMap y) σ) = eval p (Sum.elim y σ) := by
  apply eval_congr
  intro t ht v hv
  rcases v with w | q
  · exact shiftMap_outside (s := PairWire.isRecTarget) (Φ := fun w y => eval (P.Φ w) y) y w
      (hp t ht _ hv w rfl)
  · rfl

/-- `Φ` is unchanged by `U_F` (it reads only `κ_in`). -/
theorem eval_Φ_uF (w : PairWire P) (y : PairWire P → Bool) :
    eval (P.Φ w) (P.uFMap y) = eval (P.Φ w) y := by
  apply eval_congr
  intro t ht v hv
  have := P.Φ_reads w t ht v hv
  apply shiftMap_outside
  cases v <;> simp_all [PairWire.isInner, PairWire.isRecTarget]

theorem noTarget_append {p q : Poly (PairWire P ⊕ P.Prev)} (hp : P.NoTarget p)
    (hq : P.NoTarget q) : P.NoTarget (p ++ q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h

theorem noTarget_mul {p q : Poly (PairWire P ⊕ P.Prev)} (hp : P.NoTarget p)
    (hq : P.NoTarget q) : P.NoTarget (mul p q) := by
  intro t ht v hv
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp ht
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  rcases List.mem_append.mp hv with h | h
  · exact hp a ha v h
  · exact hq b hb v h

theorem noTarget_sum_map {ι : Type*} (l : List ι) (f : ι → Poly (PairWire P ⊕ P.Prev))
    (h : ∀ i ∈ l, P.NoTarget (f i)) : P.NoTarget (sum (l.map f)) := by
  intro t ht
  obtain ⟨i, hi, ht⟩ := mem_sum_map ht
  exact h i hi t ht

theorem noTarget_nil : P.NoTarget [] := by
  intro t ht; simp at ht

theorem noTarget_lit {w : PairWire P} (hw : w.isRecTarget = false) :
    P.NoTarget (lit (.inl w)) := by
  intro t ht v hv w' hv'
  simp only [lit, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  subst hv
  cases hv'
  exact hw

theorem noTarget_rename_inr (p : Poly P.Prev) : P.NoTarget (rename Sum.inr p) := by
  intro t ht v hv w hw
  simp only [rename, List.mem_map] at ht
  obtain ⟨t', _, rfl⟩ := ht
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
  cases hw

theorem noTarget_rename_inl {p : Poly (PairWire P)}
    (h : ∀ t ∈ p, ∀ w ∈ t, w.isRecTarget = false) : P.NoTarget (rename Sum.inl p) := by
  intro t ht v hv w hw
  simp only [rename, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hv
  injection hw with hw
  subst hw
  exact h t' ht' _ hw'

theorem v0_noTarget (a : P.Y) : P.NoTarget (P.v0 a) :=
  P.noTarget_append (P.noTarget_lit rfl) (P.noTarget_rename_inr _)

theorem labelVal1_noTarget (i : P.T1) (p : Fin (P.k1 i)) : P.NoTarget (P.labelVal1 i p) := by
  unfold labelVal1
  split
  · exact P.v0_noTarget _
  · exact P.noTarget_lit rfl

theorem switch_noTarget (l : Lit P) (q : Fin l.t) : P.NoTarget (l.slots q).switch := by
  cases l with
  | beta1 a => exact P.noTarget_lit rfl
  | erase a => exact P.noTarget_nil
  | alpha2 a => exact P.noTarget_lit rfl
  | pair i1 T u =>
    fin_cases q <;> exact P.noTarget_nil
  | edge i1 T u v p =>
    fin_cases q
    · exact P.noTarget_nil
    · exact P.noTarget_nil
    · exact P.labelVal1_noTarget _ _

theorem innerSw_noTarget : P.NoTarget P.innerSw := by
  apply noTarget_sum_map
  intro z _
  apply P.noTarget_mul (P.switch_noTarget _ _)
  apply noTarget_rename_inl
  intro t ht w hw
  obtain ⟨r, rfl⟩ := mem_edgePoly ht hw
  rfl

theorem labWrite_noTarget : P.NoTarget P.labWrite :=
  P.noTarget_sum_map _ _ fun _ _ => P.noTarget_mul (P.v0_noTarget _) (P.noTarget_lit rfl)

/-- `U_F` moves through `D_comb` as the substitution `q ↦ q ∘ F`:
`D_comb(F y) = D_orig(y)`. -/
theorem dComb_eq_orig (y : PairWire P → Bool) (σ : P.Prev → Bool) :
    eval P.dComb (Sum.elim (P.uFMap y) σ) = eval P.dOrig (Sum.elim y σ) := by
  simp only [dComb, dOrig, Junction.eval_sum, List.map_cons, List.map_nil]
  rw [P.eval_uF_noTarget P.innerSw_noTarget, P.eval_uF_noTarget P.labWrite_noTarget]
  congr 2
  simp only [κ1Sw, κ1Orig, Junction.eval_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, eval_mul]
  rw [P.eval_uF_noTarget (P.labelVal1_noTarget _ _)]
  congr 1
  rw [eval_rename, eval_rename]
  have hl : Sum.elim (P.uFMap y) σ ∘ Sum.inl = P.uFMap y := rfl
  have hr : Sum.elim y σ ∘ Sum.inl = y := rfl
  rw [hl, hr, G, eval_subst, dqR, eval_edgePoly, eval_edgePoly]
  congr 1
  funext j
  simp only [Function.comp_apply, id, eval_add, eval_lit]
  rw [P.eval_Φ_uF]
  simp only [uFMap, shiftMap, k1coord, PairWire.isRecTarget, Bool.true_and]
  cases y (.outer1 x.1 (x.2.1, j)) <;> cases eval (P.Φ (.outer1 x.1 (x.2.1, j))) y <;> rfl

/-! ## 6.5 Operator-level resource and circuit -/

/-- The amplitude of a teleportation port: `|Φ⟩` on `(B_j, W_j)` for `Y_0`,
`Y_2`; `|Ω⟩` on `(B_1, W_1^{post}, W_1^{pre})` for `Y_1` (`lem:shared-port`). -/
noncomputable def portAmp (a : P.Y) (y : PairWire P → Bool) : ℂ :=
  match h : P.side a with
  | .y1 => Teleport.omega (y (.port a)) (y (.work a)) (y (.pre ⟨a, h⟩))
  | _ => Teleport.bellPair (y (.port a)) (y (.work a))

/-- The amplitude of the resource prepared by `U_tel`: the teleportation
resources, `|+⟩` on `W_lab`, and the catalyst states `|κ⟩` on every outer and
inner catalyst register (`CatalystSplitting.kappa`). -/
noncomputable def resAmp (y : PairWire P → Bool) : ℂ :=
  (∏ a : P.Y, P.portAmp a y) * scale ^ Fintype.card {a : P.Y // P.side a = .y0} *
    (∏ i : P.T1, CatalystSplitting.kappa (P.k1 i) fun w => y (.outer1 i w)) *
    (∏ i : P.T2, CatalystSplitting.kappa (P.k2 i) fun w => y (.outer2 i w)) *
    (∏ x : P.InnerIdx, CatalystSplitting.kappa (P.tOf x + 2) fun w => y (P.kinWire x w))

/-- The resource state `U_tel |0⟩_R` on the fresh wires. -/
noncomputable def resState : Ket P.Res := fun r => P.resAmp (P.withZeroData r)

/-- An operator on all wires of the pair, restricted to the fresh wires (the
measured inputs held at `0`; used for operators that never touch them). -/
noncomputable def onRes (O : Ket (PairWire P) → Ket (PairWire P)) (φ : Ket P.Res) : Ket P.Res :=
  fun r => O (fun y => if ∀ a, y (.data a) = false then φ fun r => y r.1 else 0) (P.withZeroData r)

/-- The basis map of the outer swaps `A_{1,T}^{p_{1,T}}` (controlled by
`(W_0, W_1^{pre})`) and `A_{2,S}^{p_{2,S}}` (controlled by
`(W_1^{post}, W_2)`). -/
def outerSwMap (y : PairWire P → Bool) : PairWire P → Bool
  | .outer1 i (T, j) => y (.outer1 i (T, ((P.catK1 i T).A ^
      (CatalystSplitting.parity (fun p => y (P.prepWire1 i p)) T.1).toNat) j))
  | .outer2 i (S, j) => y (.outer2 i (S, ((P.catK2 i S).A ^
      (CatalystSplitting.parity (fun p => y (P.prepWire2 i p)) S.1).toNat) j))
  | w => y w

/-- The outer swaps. -/
def outerSwOp (ψ : Ket (PairWire P)) : Ket (PairWire P) := fun y => ψ (P.outerSwMap y)

/-- `∏_τ U_{Bell,τ}` on all swap pairs of `κ_2`. -/
noncomputable def bellConjProg : Program (PairWire P) :=
  (Finset.univ : Finset P.TauIdx).toList.flatMap fun x =>
    Kernels.uBell (P.tauJ1 x) (P.tauJ2 x) (P.tauJ1_ne_tauJ2 x)

/-- `∏_τ U_{Bell,τ}^†`. -/
noncomputable def bellConjInvProg : Program (PairWire P) :=
  (Finset.univ : Finset P.TauIdx).toList.flatMap fun x =>
    Kernels.uBellInv (P.tauJ1 x) (P.tauJ2 x) (P.tauJ1_ne_tauJ2 x)

/-- The prepared parity of an inner piece `S_in`: `a_τ`, `b_τ` at positions
`0`, `1` (the literal positions have no prepared part). -/
def innerCtrl (x : P.TauIdx) {t : ℕ} (Sin : CatalystSplitting.Subsets (t + 2))
    (y : PairWire P → Bool) : Bool :=
  xor (decide ((0 : Fin (t + 2)) ∈ Sin.1) && y (P.tauJ1 x))
    (decide ((1 : Fin (t + 2)) ∈ Sin.1) && y (P.tauJ2 x))

/-- The basis map of the inner swaps `A_{S_in}^{p_{S_in}(a_τ, b_τ)}`. -/
def innerSwMap (y : PairWire P → Bool) : PairWire P → Bool
  | .inner i S τ r (Sin, j) => y (.inner i S τ r (Sin,
      ((Popout.catReg (Kernels.inner_hk _) Sin).A ^ (P.innerCtrl ⟨i, S, τ⟩ Sin y).toNat) j))
  | w => y w

/-- The inner swaps. -/
def innerSwOp (ψ : Ket (PairWire P)) : Ket (PairWire P) := fun y => ψ (P.innerSwMap y)

/-- **`U_sw`**: the outer swaps, then `U_{Bell,τ}` on every swap pair of
`κ_2`, the inner swaps, and `U_{Bell,τ}^†` (time order). -/
noncomputable def uSwOp (ψ : Ket (PairWire P)) : Ket (PairWire P) :=
  run P.bellConjInvProg (P.innerSwOp (run P.bellConjProg (P.outerSwOp ψ)))

/-- The odd wires of all catalyst registers. -/
noncomputable def oddCat : PairWire P → Bool
  | .outer1 i (_, j) => Popout.oddBit (P.k1_pos i) j
  | .outer2 i (_, j) => Popout.oddBit (P.k2_pos i) j
  | .inner _ _ _ _ (_, j) => Popout.oddBit (Kernels.inner_hk _) j
  | _ => false

/-- **`C_{Q_0}`**: `H_odd` then `(-1)^{q_0}` on every catalyst register. -/
noncomputable def cQ0Op (ψ : Ket (PairWire P)) : Ket (PairWire P) :=
  phaseOp (eval P.q0All) (run [TerminalChain.boundary P.oddCat] ψ)

/-- **`U_F`**: the permutation `|y⟩ ↦ |F y⟩`. -/
def uFOp (ψ : Ket (PairWire P)) : Ket (PairWire P) := permuteKet P.uFMap ψ

/-- `P_res` after `U_tel`: `U_F C_{Q_0} U_sw` (time order `U_sw`, `C_{Q_0}`,
`U_F`). -/
noncomputable def prepOp (ψ : Ket (PairWire P)) : Ket (PairWire P) :=
  P.uFOp (P.cQ0Op (P.uSwOp ψ))

/-- **`P_res |0⟩_R`** on the fresh wires. -/
noncomputable def prepared : Ket P.Res := P.onRes P.prepOp P.resState

section Circuit

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The input `Ψ` on `Y` (and a reference `E`) on the measured input wires,
tensored with a state of the fresh wires. -/
def attach (Ψ : Ket (P.Y ⊕ E)) (φ : Ket P.Res) : Ket (PairWire P ⊕ E) := fun y =>
  Ψ (Sum.elim (fun a => y (.inl (.data a))) fun e => y (.inr e)) * φ fun r => y (.inl r.1)

/-- **`𝓑`**: the coherent Bell measurement of every input wire with its port. -/
noncomputable def bellProg : Program (PairWire P ⊕ E) :=
  (Finset.univ : Finset P.Y).toList.flatMap fun a =>
    Teleport.bellMeasure (.inl (.data a)) (.inl (.port a)) (by simp)

/-- **`𝓑`** as an operator. -/
noncomputable def bellOp (ψ : Ket (PairWire P ⊕ E)) : Ket (PairWire P ⊕ E) := run P.bellProg ψ

/-- **`H_read`**: the readout Hadamards on `κ_1`, `κ_2`, `κ_in`, `W_lab` and
the erasure Hadamard on `W_1^{pre}`. -/
noncomputable def hReadOp (ψ : Ket (PairWire P ⊕ E)) : Ket (PairWire P ⊕ E) :=
  run [TerminalChain.boundary (Sum.elim PairWire.readSet fun _ => false)] ψ

/-- The branch circuit of `lem:general-merge`:
`H_read D_comb(σ) 𝓑 P_res (Ψ ⊗ |0⟩_R)`. -/
noncomputable def circuit (σ : P.Prev → Bool) (Ψ : Ket (P.Y ⊕ E)) : Ket (PairWire P ⊕ E) :=
  P.hReadOp (NativeBank.action (rename Sum.inl (P.evalPrev σ P.dComb))
    (P.bellOp (P.attach Ψ P.prepared)))

/-- The logical pair `D_2 H_{Y_1} D_1` on `Y` (and a reference `E`). -/
noncomputable def logical (Ψ : Ket (P.Y ⊕ E)) : Ket (P.Y ⊕ E) :=
  NativeBank.action (rename Sum.inl P.D2)
    (run [TerminalChain.boundary (Sum.elim (fun a => decide (P.side a = .y1)) fun _ => false)]
      (NativeBank.action (rename Sum.inl P.D1) Ψ))

/-- The branch at the transcript `τ`: project the transcript wires on `τ`,
keeping the output work wires `W_out ≅ Y` (and the reference). -/
def branch (τ : P.Rec → Bool) (Φ : Ket (PairWire P ⊕ E)) : Ket (P.Y ⊕ E) := fun y =>
  Φ (Sum.elim (P.assemble (fun a => y (.inl a)) τ) fun e => y (.inr e))

end Circuit

/-- The incoming frame `P_in(σ) = X^{a_in(σ)} Z^{c_in(σ)}`. -/
def frameIn (σ : P.Prev → Bool) : Frame P.Y :=
  ⟨fun a => eval (P.aIn a) σ, fun a => eval (P.cIn a) σ⟩

/-- `X` exponent of `P_out(σ, τ)` on the output wire of `a`. -/
def frameOutX (σ : P.Prev → Bool) (τ : P.Rec → Bool) (a : P.Y) : Bool :=
  match h : P.side a with
  | .y0 => xor (P.recEval τ (.port a)) (eval (P.aIn a) σ)
  | .y1 => xor (P.recEval τ (.data a)) (xor (P.recEval τ (.pre ⟨a, h⟩))
      (eval (P.m1W1 a) (P.recEval τ)))
  | .y2 => P.recEval τ (.port a)

/-- `Z` exponent of `P_out(σ, τ)` on the output wire of `a`. -/
def frameOutZ (σ : P.Prev → Bool) (τ : P.Rec → Bool) (a : P.Y) : Bool :=
  match P.side a with
  | .y0 => xor (P.recEval τ (.data a)) (xor (eval (P.cIn a) σ) (eval (P.m1W0 a) (P.recEval τ)))
  | .y1 => xor (P.recEval τ (.port a)) (eval (P.m2W1 a) (P.recEval τ))
  | .y2 => xor (P.recEval τ (.data a)) (eval (P.m2W2 a) (P.recEval τ))

/-- **The outgoing frame** of `lem:general-merge`:
`P_out = X^{α_0 ⊕ a_in} Z^{β_0 ⊕ c_in ⊕ m_1^{(W_0)}}` on `W_0`,
`X^{β_1 ⊕ e ⊕ m_1^{(W_1)}} Z^{α_1 ⊕ m_2^{(W_1)}}` on `W_1^{post}`,
`X^{α_2} Z^{β_2 ⊕ m_2^{(W_2)}}` on `W_2`. -/
def frameOut (σ : P.Prev → Bool) (τ : P.Rec → Bool) : Frame P.Y :=
  ⟨P.frameOutX σ τ, P.frameOutZ σ τ⟩

end PairData

end

end DepthReduction.Manuscript.Pair
