module

public import DepthReduction.Manuscript.GeneralMergeAux10

/-! # The general catalytic merge (`lem:general-merge`)

The fixed-transcript identity of one pair `H_{Y_2} D_2 H_{Y_1} D_1` of a
Hadamard–diagonal chain (counting.tex, `lem:general-merge`, assembled from
`sec:shared-port`, `sec:stage2` and `sec:full-merge`)
operators, frames) are those of `Manuscript.PairData`.

* **The pair identity** (`PairData.general_merge`). For every transcript `σ`
  of the preceding pairs there is a coefficient `c_{τ|σ}`, a function of the
  readout transcript `τ` only, such that for every reference system `E` and
  every input `Ψ` on `(Y_0, Y_1, Y_2) ⊗ E`,
  `⟨τ| H_read D_comb(σ) 𝓑 P_res (P_in(σ) Ψ ⊗ |0⟩_R)
     = c_{τ|σ} P_out(σ, τ) (D_2 H_{Y_1} D_1 Ψ)_{Y → W}`,
  with the explicit incoming frame `P_in(σ) = X^{a_in(σ)} Z^{c_in(σ)}`
  (`PairData.frameIn`) and outgoing frame `P_out(σ, τ)` (`PairData.frameOut`)
  of the paper. The coefficient is chosen before `E` and `Ψ`, so it never
  depends on the input (input independence).
* **Label support**: `w_lab = α_0 ⊕ a_in(σ)` on every branch with
  `c_{τ|σ} ≠ 0` (`general_merge` second part, `general_merge_lab`, proved
  from the identity `general_merge_identity` and `branch_circuit_lab`).
* **(b) Combined diagonal** (`general_merge_degree`): `D_comb(σ)` has degree
  `≤ 10`, `G = q ∘ F` degree `≤ 4`, the labels `v` degree `≤ 6`, the label
  write degree `≤ 7`; `D_comb` reads only `κ_1`, `κ_in`, `W_lab`, the Bell
  labels (`port`, `data`) and the preceding transcript (`dComb_reads`).
* **(c) Frame** (`general_merge_frame`): the exponents of `P_out` are
  polynomials of degree `≤ 6` in the transcript `τ` and `σ`
  (`frameOutXPoly`, `frameOutZPoly`, read on the transcript wires only through
  `recPoly`), with `deg m_1^{(W_0)}, deg m_1^{(W_1)} ≤ 3` and
  `deg m_2^{(W_1)}, deg m_2^{(W_2)} ≤ 6`.

Not formalized: `Σ_τ |c_{τ|σ}|² = 1` (not needed by
`Paper.Composition.Pass`) and the width count (d),
which lives with the compiled programs (`Manuscript.PairPrograms`).

## Proof (design §7, GM-0 … GM-9; all steps proved)

The helper files, in order:
1. `Manuscript.GeneralMergeAuxStage`: **preparation past `𝓑`**
   (`attach_prepared`, `bellOp_liftOp_prepOp`); **Stage A** (`circuit_stageA`:
   `U_F` commutes with `𝓑`, `D_comb U_F = U_F D_orig`, pop-out through the record
   Hadamards as `recPhase`); **Stage B** (`lem:shared-port`, `teleState_eq`,
   `circuit_stageAB`).
2. `Manuscript.GeneralMergeAux2`: the catalyst kernels in amplitude form
   (label-only site `siteAmp_eq`, inner catalyst `innerAmp_eq`, Bell-basis
   family `bellFamily_apply`, `κ_2` group `kappaTwo_amp`), checked against the
   frame polynomials of `PairData` (`eval_m2`, `eval_δa`, `hShift_eq`, …).
3. `Manuscript.GeneralMergeAux3`: generic tools: sums over the words of a family
   of wires (`sum_hKernel_fam`), families of registers (`famKet`,
   `fam_boundary`, `fam_diag`, `fam_permute`), operators reading a slice
   (`LocOn`), diagonals commuting with programs.
4. `Manuscript.GeneralMergeAux4` (G1, G2): the branch on the pair wires
   (`branch_stageAB`), the record switches read at the transcript
   (`stageAB_G1`), `H_read = H_{pre,lab} H_cat` (`hPL_sum`), the phases split
   into inner and outer parts (`phase_split`), and the reordering
   `hCat_reorder`: all operators on the inner catalysts act right after the
   inner swaps.
5. `Manuscript.GeneralMergeAux5` (G3, GM-3): the inner catalysts register by
   register (`inner_family`).
6. `Manuscript.GeneralMergeAux6` (GM-4): with the inner catalysts read at the
   transcript they are the diagonal `innerDiag` (`Oout_slice`);
   `∏ U_Bell^† (·) ∏ U_Bell` on the pair wires (`bell_PW`) splits over the
   monomials of `D_2` (`bellState_eq`); the outer catalysts register by register
   (`outer_family`).
7. `Manuscript.GeneralMergeAux7`: the branch amplitude as a sum over the
   pre-Hadamard values of `W_1^{pre}`, `W_lab` of a product over the catalysts
   (`branch_amp`).
8. `Manuscript.GeneralMergeAux8` (GM-5, GM-7): on the support
   `w_lab = α_0 ⊕ a_in(σ)`, the `κ_1` sites (`kappaOne_pair`) and `κ_2` groups
   (`kappaTwo_pair`) give the gates, which multiply out to `D_1`, `D_2`
   (`phase_eval_split`), and the frames `m_1`, `m_2` (`frame1_prod`,
   `frame2_prod`).
9. `Manuscript.GeneralMergeAux9` (G4, K10): the sum over the label targets is
   `1` (`t_sum`); the branch is a sum over `p` of one factor per wire
   (`branch_formula`).
10. `Manuscript.GeneralMergeAux10` (G5, G6, K7): the right-hand side as a sum
    over the values `u_1` before `H_{Y_1}` (`rhs_formula`), and wire by wire
    with `u_1 = p ⊕ α_1` (`LW_eq`): `general_merge_supp`, with the explicit
    coefficient `coefS` (inner catalysts, `κ_1` sites, `κ_2` groups, constant
    monomials and one constant per wire).
Off the support the branch vanishes (`branch_circuit_lab`), so
`c_{τ|σ} = [w_lab = α_0 ⊕ a_in(σ)] · coefS σ τ` (`general_merge_identity`).

The identity is linear in `Ψ` (`circuit_add`, `logical_add`, …;
`general_merge_of_ket`); the proof above does not need this reduction.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

namespace PairData

variable (P : PairData)

/-! ## Fixing the preceding transcript -/

theorem degree_evalPrev (σ : P.Prev → Bool) {p : Poly (PairWire P ⊕ P.Prev)} {d : ℕ}
    (hp : degreeLE p d) : degreeLE (P.evalPrev σ p) d := by
  have h := degree_subst (σ := Sum.elim lit fun q => if σ q then ([[]] : Poly (PairWire P)) else [])
    (e := 1) hp (fun v => by
      rcases v with w | q
      · exact degree_lit _
      · simp only [Sum.elim_inr]
        split
        · intro t ht; simp at ht; simp [ht]
        · exact degree_nil _)
  rw [Nat.mul_one] at h
  exact h

/-! ## What `D_comb` reads -/


namespace PairWire

variable {P}

/-- The wires read by `D_comb` (`lem:general-merge`: a diagonal on
`(κ_1, κ_in, W_lab)` controlled by the Bell labels): the Bell labels `β`
(`data`) and `α` (`port`), the label targets `W_lab`, the outer catalysts
`κ_1` and the inner catalysts `κ_in`. Never the work wires, `W_1^{pre}` or
`κ_2`. -/
def isDCombRead : PairWire P → Bool
  | .data _ => true
  | .port _ => true
  | .lab _ => true
  | .outer1 .. => true
  | .inner .. => true
  | _ => false

end PairWire

/-- Every pair wire read by `p` is a wire of `D_comb` (`PairWire.isDCombRead`);
the preceding transcript `Prev` may be read freely. -/
def DCombReads (p : Poly (PairWire P ⊕ P.Prev)) : Prop :=
  ∀ t ∈ p, ∀ v ∈ t, ∀ w, v = Sum.inl w → w.isDCombRead = true

theorem dCombReads_append {p q : Poly (PairWire P ⊕ P.Prev)} (hp : P.DCombReads p)
    (hq : P.DCombReads q) : P.DCombReads (p ++ q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h

theorem dCombReads_mul {p q : Poly (PairWire P ⊕ P.Prev)} (hp : P.DCombReads p)
    (hq : P.DCombReads q) : P.DCombReads (mul p q) := by
  intro t ht v hv
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp ht
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  rcases List.mem_append.mp hv with h | h
  · exact hp a ha v h
  · exact hq b hb v h

theorem dCombReads_sum_map {ι : Type*} (l : List ι) (f : ι → Poly (PairWire P ⊕ P.Prev))
    (h : ∀ i ∈ l, P.DCombReads (f i)) : P.DCombReads (sum (l.map f)) := by
  intro t ht
  obtain ⟨i, hi, ht⟩ := mem_sum_map ht
  exact h i hi t ht

theorem dCombReads_nil : P.DCombReads [] := by
  intro t ht; simp at ht

theorem dCombReads_lit {w : PairWire P} (hw : w.isDCombRead = true) :
    P.DCombReads (lit (.inl w)) := by
  intro t ht v hv w' hv'
  simp only [lit, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  subst hv
  cases hv'
  exact hw

theorem dCombReads_rename_inr (p : Poly P.Prev) : P.DCombReads (rename Sum.inr p) := by
  intro t ht v hv w hw
  simp only [rename, List.mem_map] at ht
  obtain ⟨t', _, rfl⟩ := ht
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
  cases hw

theorem dCombReads_rename_inl {p : Poly (PairWire P)}
    (h : ∀ t ∈ p, ∀ w ∈ t, w.isDCombRead = true) : P.DCombReads (rename Sum.inl p) := by
  intro t ht v hv w hw
  simp only [rename, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hv
  injection hw with hw
  subst hw
  exact h t' ht' _ hw'

theorem v0_dCombReads (a : P.Y) : P.DCombReads (P.v0 a) :=
  P.dCombReads_append (P.dCombReads_lit rfl) (P.dCombReads_rename_inr _)

theorem labelVal1_dCombReads (i : P.T1) (p : Fin (P.k1 i)) :
    P.DCombReads (P.labelVal1 i p) := by
  unfold labelVal1
  split
  · exact P.v0_dCombReads _
  · exact P.dCombReads_lit rfl

theorem switch_dCombReads (l : Lit P) (q : Fin l.t) : P.DCombReads (l.slots q).switch := by
  cases l with
  | beta1 a => exact P.dCombReads_lit rfl
  | erase a => exact P.dCombReads_nil
  | alpha2 a => exact P.dCombReads_lit rfl
  | pair i1 T u =>
    fin_cases q <;> exact P.dCombReads_nil
  | edge i1 T u v p =>
    fin_cases q
    · exact P.dCombReads_nil
    · exact P.dCombReads_nil
    · exact P.labelVal1_dCombReads _ _

/-- `G = q ∘ F` reads only `κ_1` and `κ_in`. -/
theorem G_reads (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) :
    ∀ t ∈ P.G i T, ∀ w ∈ t, w.isDCombRead = true := by
  intro t ht w hw
  obtain ⟨u, -, j, -, s, hs, hw⟩ := mem_subst ht hw
  rcases List.mem_append.mp hs with hs | hs
  · simp only [lit, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    rfl
  · have := P.Φ_reads _ s hs w hw
    cases w <;> simp_all [PairWire.isInner, PairWire.isDCombRead]

/-- **`lem:general-merge`**: `D_comb` is a diagonal on `(κ_1, κ_in, W_lab)`
controlled by the pair's Bell labels and the preceding transcript. -/
theorem dComb_reads : P.DCombReads P.dComb := by
  intro t ht
  simp only [dComb, sum, List.flatten_cons, List.flatten_nil, List.append_nil] at ht
  revert t
  refine P.dCombReads_append ?_ (P.dCombReads_append ?_ ?_)
  · exact P.dCombReads_sum_map _ _ fun x _ =>
      P.dCombReads_mul (P.labelVal1_dCombReads _ _) (P.dCombReads_rename_inl (P.G_reads _ _))
  · refine P.dCombReads_sum_map _ _ fun z _ =>
      P.dCombReads_mul (P.switch_dCombReads _ _) (P.dCombReads_rename_inl ?_)
    intro t ht w hw
    obtain ⟨r, rfl⟩ := mem_edgePoly ht hw
    rfl
  · exact P.dCombReads_sum_map _ _ fun _ _ =>
      P.dCombReads_mul (P.v0_dCombReads _) (P.dCombReads_lit rfl)

/-- `D_comb(σ)` with the preceding transcript fixed reads only the wires of
`D_comb`. -/
theorem evalPrev_dComb_reads (σ : P.Prev → Bool) :
    ∀ t ∈ P.evalPrev σ P.dComb, ∀ w ∈ t, w.isDCombRead = true := by
  intro t ht w hw
  obtain ⟨u, hu, a, ha, s, hs, hw⟩ := mem_subst ht hw
  rcases a with w' | q
  · simp only [Sum.elim_inl, lit, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact P.dComb_reads u hu _ ha _ rfl
  · simp only [Sum.elim_inr] at hs
    split at hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; simp at hw
    · simp at hs

/-! ## (b) Degrees of the combined diagonal -/

theorem labWrite_deg (hP : P.WF) : degreeLE P.labWrite 7 :=
  degree_sum_map _ _ fun _ _ => degree_mul (P.v0_deg hP _) (degree_lit _)

/-- **`lem:general-merge`(b)**: `D_comb = (-1)^{v · G + v_0 · t_lab}` with
`deg G ≤ 4`, `deg v ≤ 6`, `deg(v_0 · t_lab) ≤ 7`, hence `deg D_comb(σ) ≤ 10`
for every preceding transcript `σ`. -/
theorem general_merge_degree (hP : P.WF) (σ : P.Prev → Bool) :
    degreeLE (P.evalPrev σ P.dComb) 10 ∧
      (∀ i T, degreeLE (P.G i T) 4) ∧
      (∀ a, degreeLE (P.v0 a) 6) ∧
      (∀ i p, degreeLE (P.labelVal1 i p) 6) ∧
      degreeLE P.labWrite 7 :=
  ⟨P.degree_evalPrev σ (P.dComb_deg hP), P.G_deg, P.v0_deg hP, P.labelVal1_deg hP,
    P.labWrite_deg hP⟩

/-! ## (c) The outgoing frame as polynomials in the transcript -/

/-- A polynomial in the pair wires, read on the transcript (the output work
wires set to `0`): the monomials through a work wire vanish and are dropped. -/
def recPoly (p : Poly (PairWire P)) : Poly P.Rec :=
  (p.filter fun t => t.all fun w => w.workY.isNone).map fun t =>
    t.filterMap fun w => if h : w.workY = none then some ⟨w, h⟩ else none

theorem recEval_rec (τ : P.Rec → Bool) (w : PairWire P) (h : w.workY = none) :
    P.recEval τ w = τ ⟨w, h⟩ := by
  cases w <;> first | rfl | simp [PairWire.workY] at h

theorem recEval_work (τ : P.Rec → Bool) (a : P.Y) : P.recEval τ (.work a) = false := rfl

theorem all_filterMap_rec (τ : P.Rec → Bool) (t : List (PairWire P))
    (ht : (t.all fun w => w.workY.isNone) = true) :
    (t.filterMap fun w => if h : w.workY = none then some ⟨w, h⟩ else none).all τ =
      t.all (P.recEval τ) := by
  induction t with
  | nil => rfl
  | cons w t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ht
    have hw : w.workY = none := Option.isNone_iff_eq_none.mp ht.1
    simp only [List.filterMap_cons, hw, ↓reduceDIte]
    simp only [List.all_cons, ih ht.2, P.recEval_rec τ w hw]

theorem all_recEval_of_work (τ : P.Rec → Bool) (t : List (PairWire P))
    (ht : ¬ (t.all fun w => w.workY.isNone) = true) : t.all (P.recEval τ) = false := by
  simp only [List.all_eq_true, not_forall] at ht
  obtain ⟨w, hw, hn⟩ := ht
  rw [List.all_eq_false]
  refine ⟨w, hw, ?_⟩
  cases w <;> simp_all [PairWire.workY, recEval_work]

theorem eval_recPoly (p : Poly (PairWire P)) (τ : P.Rec → Bool) :
    eval (P.recPoly p) τ = eval p (P.recEval τ) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [recPoly, List.filter_cons] at ih ⊢
    split
    · next h =>
      rw [List.map_cons, eval_cons, eval_cons, ih, P.all_filterMap_rec τ t h]
    · next h =>
      rw [ih, eval_cons, P.all_recEval_of_work τ t h, Bool.false_xor]

theorem degree_recPoly {p : Poly (PairWire P)} {d : ℕ} (hp : degreeLE p d) :
    degreeLE (P.recPoly p) d := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact (List.length_filterMap_le _ _).trans (hp s (List.mem_filter.mp hs).1)

/-- The transcript wire `β_a` (`data a`). -/
def recData (a : P.Y) : P.Rec := ⟨.data a, rfl⟩

/-- The transcript wire `α_a` (`port a`). -/
def recPort (a : P.Y) : P.Rec := ⟨.port a, rfl⟩

/-- The transcript wire `e_a` (`pre a`) of a wire of `Y_1`. -/
def recPre (a : {a : P.Y // P.side a = .y1}) : P.Rec := ⟨.pre a, rfl⟩

/-- The transcript wire `w_lab` (`lab a`) of a wire of `Y_0`. -/
def recLab (a : {a : P.Y // P.side a = .y0}) : P.Rec := ⟨.lab a, rfl⟩

/-- The `X` exponent of `P_out(σ, τ)` as a polynomial in `(τ, σ)`. -/
noncomputable def frameOutXPoly (a : P.Y) : Poly (P.Rec ⊕ P.Prev) :=
  match h : P.side a with
  | .y0 => lit (.inl (P.recPort a)) ++ rename Sum.inr (P.aIn a)
  | .y1 => lit (.inl (P.recData a)) ++ lit (.inl (P.recPre ⟨a, h⟩)) ++
      rename Sum.inl (P.recPoly (P.m1W1 a))
  | .y2 => lit (.inl (P.recPort a))

/-- The `Z` exponent of `P_out(σ, τ)` as a polynomial in `(τ, σ)`. -/
noncomputable def frameOutZPoly (a : P.Y) : Poly (P.Rec ⊕ P.Prev) :=
  match P.side a with
  | .y0 => lit (.inl (P.recData a)) ++ rename Sum.inr (P.cIn a) ++
      rename Sum.inl (P.recPoly (P.m1W0 a))
  | .y1 => lit (.inl (P.recPort a)) ++ rename Sum.inl (P.recPoly (P.m2W1 a))
  | .y2 => lit (.inl (P.recData a)) ++ rename Sum.inl (P.recPoly (P.m2W2 a))

theorem eval_frameOutXPoly (σ : P.Prev → Bool) (τ : P.Rec → Bool) (a : P.Y) :
    eval (P.frameOutXPoly a) (Sum.elim τ σ) = P.frameOutX σ τ a := by
  unfold frameOutXPoly frameOutX
  split <;> rename_i h <;> split <;> rename_i h' <;> simp only [h] at h' <;>
    first
    | exact absurd h' (by decide)
    | simp only [eval_add, eval_lit, eval_rename, Sum.elim_inl, Sum.elim_inr,
        Function.comp_def, P.eval_recPoly, recData, recPort, recPre, Bool.xor_assoc]
      rfl

theorem eval_frameOutZPoly (σ : P.Prev → Bool) (τ : P.Rec → Bool) (a : P.Y) :
    eval (P.frameOutZPoly a) (Sum.elim τ σ) = P.frameOutZ σ τ a := by
  unfold frameOutZPoly frameOutZ
  split <;> rename_i h <;> split <;> rename_i h' <;> simp only [h] at h' <;>
    first
    | exact absurd h' (by decide)
    | simp only [eval_add, eval_lit, eval_rename, Sum.elim_inl, Sum.elim_inr,
        Function.comp_def, P.eval_recPoly, recData, recPort, Bool.xor_assoc]
      rfl

theorem frameOutXPoly_deg (hP : P.WF) (a : P.Y) : degreeLE (P.frameOutXPoly a) 6 := by
  have h1 : ∀ r : P.Rec, degreeLE (lit (Sum.inl r) : Poly (P.Rec ⊕ P.Prev)) 6 :=
    fun r => degree_mono (degree_lit _) (by norm_num)
  unfold frameOutXPoly
  split
  · exact degree_add (h1 _) (degree_rename (hP.aIn_deg a))
  · exact degree_add (degree_add (h1 _) (h1 _))
      (degree_rename (degree_recPoly P (degree_mono (P.m1At_deg a) (by norm_num))))
  · exact h1 _

theorem frameOutZPoly_deg (hP : P.WF) (a : P.Y) : degreeLE (P.frameOutZPoly a) 6 := by
  have h1 : ∀ r : P.Rec, degreeLE (lit (Sum.inl r) : Poly (P.Rec ⊕ P.Prev)) 6 :=
    fun r => degree_mono (degree_lit _) (by norm_num)
  unfold frameOutZPoly
  split
  · exact degree_add (degree_add (h1 _)
      (degree_rename (degree_mono (hP.cIn_deg a) (by norm_num))))
      (degree_rename (degree_recPoly P (degree_mono (P.m1At_deg a) (by norm_num))))
  · exact degree_add (h1 _) (degree_rename (degree_recPoly P (P.m2At_deg a)))
  · exact degree_add (h1 _) (degree_rename (degree_recPoly P (P.m2At_deg a)))

/-- **`lem:general-merge`(c)**: the nonlinear frame exponents have
`deg m_1^{(W_0)}, deg m_1^{(W_1)} ≤ 3` and `deg m_2^{(W_1)}, deg m_2^{(W_2)} ≤ 6`;
every exponent of `P_out(σ, τ)` is a polynomial of degree `≤ 6` in the
transcript `τ` and the preceding transcript `σ`. -/
theorem general_merge_frame (hP : P.WF) :
    (∀ a, degreeLE (P.m1W0 a) 3) ∧ (∀ a, degreeLE (P.m1W1 a) 3) ∧
      (∀ a, degreeLE (P.m2W1 a) 6) ∧ (∀ a, degreeLE (P.m2W2 a) 6) ∧
      (∀ a, degreeLE (P.frameOutXPoly a) 6 ∧ degreeLE (P.frameOutZPoly a) 6) ∧
      ∀ σ τ a, eval (P.frameOutXPoly a) (Sum.elim τ σ) = (P.frameOut σ τ).x a ∧
        eval (P.frameOutZPoly a) (Sum.elim τ σ) = (P.frameOut σ τ).z a :=
  ⟨P.m1At_deg, P.m1At_deg, P.m2At_deg, P.m2At_deg,
    fun a => ⟨P.frameOutXPoly_deg hP a, P.frameOutZPoly_deg hP a⟩,
    fun σ τ a => ⟨P.eval_frameOutXPoly σ τ a, P.eval_frameOutZPoly σ τ a⟩⟩

/-! ## Linearity -/

section Linear

variable {E : Type} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem attach_add (Ψ Ψ' : Ket (P.Y ⊕ E)) (φ : Ket P.Res) :
    P.attach (Ψ + Ψ') φ = P.attach Ψ φ + P.attach Ψ' φ := by
  funext y; simp only [attach, Pi.add_apply]; ring

omit [Fintype E] [DecidableEq E] in
theorem attach_smul (c : ℂ) (Ψ : Ket (P.Y ⊕ E)) (φ : Ket P.Res) :
    P.attach (c • Ψ) φ = c • P.attach Ψ φ := by
  funext y; simp only [attach, Pi.smul_apply, smul_eq_mul]; ring

omit P in
/-- Native programs act additively. -/
theorem run_add' {V : Type*} [DecidableEq V] (p : Program V) (ψ φ : Ket V) :
    run p (ψ + φ) = run p ψ + run p φ := by
  rw [← linearRun_apply, ← linearRun_apply, ← linearRun_apply, map_add]

omit P in
theorem action_add' {V : Type*} (p : Poly V) (ψ φ : Ket V) :
    NativeBank.action p (ψ + φ) = NativeBank.action p ψ + NativeBank.action p φ := by
  funext y; simp only [NativeBank.action, Pi.add_apply]; ring

omit P in
theorem action_smul' {V : Type*} (p : Poly V) (c : ℂ) (ψ : Ket V) :
    NativeBank.action p (c • ψ) = c • NativeBank.action p ψ := by
  funext y; simp only [NativeBank.action, Pi.smul_apply, smul_eq_mul]; ring

theorem circuit_add (σ : P.Prev → Bool) (Ψ Ψ' : Ket (P.Y ⊕ E)) :
    P.circuit σ (Ψ + Ψ') = P.circuit σ Ψ + P.circuit σ Ψ' := by
  simp only [circuit, attach_add, bellOp, hReadOp, run_add', action_add']

theorem circuit_smul (σ : P.Prev → Bool) (c : ℂ) (Ψ : Ket (P.Y ⊕ E)) :
    P.circuit σ (c • Ψ) = c • P.circuit σ Ψ := by
  simp only [circuit, attach_smul, bellOp, hReadOp, run_smul, action_smul']

theorem logical_add (Ψ Ψ' : Ket (P.Y ⊕ E)) :
    P.logical (Ψ + Ψ') = P.logical Ψ + P.logical Ψ' := by
  simp only [logical, run_add', action_add']

theorem logical_smul (c : ℂ) (Ψ : Ket (P.Y ⊕ E)) :
    P.logical (c • Ψ) = c • P.logical Ψ := by
  simp only [logical, run_smul, action_smul']

omit [Fintype E] [DecidableEq E] in
theorem branch_add (τ : P.Rec → Bool) (Φ Φ' : Ket (PairWire P ⊕ E)) :
    P.branch τ (Φ + Φ') = P.branch τ Φ + P.branch τ Φ' := rfl

omit [Fintype E] [DecidableEq E] in
theorem branch_smul (τ : P.Rec → Bool) (c : ℂ) (Φ : Ket (PairWire P ⊕ E)) :
    P.branch τ (c • Φ) = c • P.branch τ Φ := rfl

/-- Every ket is the sum of its basis components. -/
theorem ket_decomp {W : Type*} [Fintype W] [DecidableEq W] (Ψ : Ket W) : Ψ = ∑ v, Ψ v • ket v := by
  funext y
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · simp [ket]
  · intro v _ hv
    simp [ket, Ne.symm hv]
  · simp

/-- Linearity: the identity of `lem:general-merge` with a fixed coefficient
holds for every input once it holds on basis inputs. -/
theorem general_merge_of_ket (σ : P.Prev → Bool) (τ : P.Rec → Bool) (c : ℂ)
    (h : ∀ v : P.Y ⊕ E → Bool, P.branch τ (P.circuit σ ((P.frameIn σ).lift.act (ket v))) =
      c • (P.frameOut σ τ).lift.act (P.logical (ket v)))
    (Ψ : Ket (P.Y ⊕ E)) :
    P.branch τ (P.circuit σ ((P.frameIn σ).lift.act Ψ)) =
      c • (P.frameOut σ τ).lift.act (P.logical Ψ) := by
  let L : Ket (P.Y ⊕ E) →ₗ[ℂ] Ket (P.Y ⊕ E) :=
    { toFun := fun Ψ => P.branch τ (P.circuit σ ((P.frameIn σ).lift.act Ψ))
      map_add' := fun Ψ Ψ' => by
        simp only [Frame.act_add, circuit_add, branch_add]
      map_smul' := fun c Ψ => by
        simp only [Frame.act_smul, circuit_smul, branch_smul, RingHom.id_apply] }
  let R : Ket (P.Y ⊕ E) →ₗ[ℂ] Ket (P.Y ⊕ E) :=
    { toFun := fun Ψ => c • (P.frameOut σ τ).lift.act (P.logical Ψ)
      map_add' := fun Ψ Ψ' => by
        simp only [logical_add, Frame.act_add, smul_add]
      map_smul' := fun c' Ψ => by
        simp only [logical_smul, Frame.act_smul, RingHom.id_apply, smul_comm c c'] }
  change L Ψ = R Ψ
  rw [ket_decomp Ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, map_smul]
  exact congrArg _ (h v)

end Linear


/-! ## Label support (`lem:general-merge`, K10) -/

section Lab

variable {E : Type} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
/-- `U_tel |0⟩` never reads the label targets (they are prepared in `|+⟩`). -/
theorem attach_resState_lab (Ψ : Ket (P.Y ⊕ E)) (m : PairWire P ⊕ E → Bool)
    (hm : SuppT (Sum.elim PairWire.isLab fun _ => false) m) (y : PairWire P ⊕ E → Bool) :
    P.attach Ψ P.resState (xorShift m y) = P.attach Ψ P.resState y := by
  simp only [attach, resState]
  have h1 : (fun a => xorShift m y (.inl (.data a))) = fun a => y (.inl (.data a)) :=
    funext fun a => by simp [xorShift, hm (.inl (.data a)) rfl]
  have h2 : (fun e => xorShift m y (.inr e)) = fun e => y (.inr e) :=
    funext fun e => by simp [xorShift, hm (.inr e) rfl]
  rw [h1, h2]
  congr 1
  apply P.resAmp_congr
  intro w hw
  simp only [withZeroData]
  split
  · simp [xorShift, hm (.inl w) hw]
  · rfl

omit [Fintype E] in
/-- The measured state `𝓑 P_res (Ψ ⊗ |0⟩_R)` does not depend on the label
targets: neither `U_tel`, `P_res` nor `𝓑` touches them. -/
theorem measured_lab (Ψ : Ket (P.Y ⊕ E)) (m : PairWire P ⊕ E → Bool)
    (hm : SuppT (Sum.elim PairWire.isLab fun _ => false) m) (y : PairWire P ⊕ E → Bool) :
    P.bellOp (P.attach Ψ P.prepared) (xorShift m y) = P.bellOp (P.attach Ψ P.prepared) y := by
  have hB : FreeOn (Sum.elim PairWire.isLab fun _ => false) (run (P.bellProg (E := E))) := by
    refine FreeOn.ofRun _ fun l hl g hg w hw => ?_
    obtain ⟨a, _, hl⟩ := List.mem_flatMap.mp hl
    simp only [Teleport.bellMeasure, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
      rcases hw with rfl | rfl <;> rfl
  have hL := (P.prepOp_freeOn PairWire.isLab PairWire.isLab_spect).liftE (E := E)
  have hm' : SuppT (Sum.elim PairWire.isLab fun _ => true) m := by
    intro v hv
    rcases v with w | e
    · exact hm (.inl w) hv
    · exact absurd hv (by simp)
  have hA : ∀ y, P.attach Ψ P.prepared (xorShift m y) = P.attach Ψ P.prepared y := by
    intro y
    rw [attach_prepared]
    change liftE P.prepOp _ _ = liftE P.prepOp _ _
    rw [← hL.shift m hm']
    congr 1
    funext x
    exact P.attach_resState_lab Ψ m hm x
  unfold bellOp
  rw [← hB.shift m hm]
  congr 1
  funext x
  exact hA x

omit P in
/-- Flipping a wire `L` under a Hadamard multiplies the kernel `⟨z|H_s|x⟩`
by `(-1)^{z_L}`. -/
theorem hKernel_flip {V : Type*} [Fintype V] [DecidableEq V] (s : V → Bool) (L : V)
    (hL : s L = true) (z x : V → Bool) :
    hKernel s z (xorShift (fun w => decide (w = L)) x) = phase (z L) * hKernel s z x := by
  simp only [hKernel]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ L),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ L)]
  have e : ∏ w ∈ Finset.univ.erase L, hFactor (s w) (z w) (xorShift (fun w => decide (w = L)) x w) =
      ∏ w ∈ Finset.univ.erase L, hFactor (s w) (z w) (x w) := by
    refine Finset.prod_congr rfl fun w hw => ?_
    simp [xorShift, Finset.ne_of_mem_erase hw]
  rw [e, ← mul_assoc]
  congr 1
  simp only [xorShift, decide_true, Bool.xor_true, hL, hFactor, ite_true]
  cases z L <;> cases x L <;> simp [phase]

/-- **K10, label targets.** If the label target of `a ∈ Y_0` was read with
`w_lab ≠ α_0 ⊕ a_in(σ)`, the branch vanishes, for every input: the phase
`(-1)^{v_0 · t_lab}` on `|+⟩` followed by `H` forces `w_lab = v_0`. -/
theorem branch_circuit_lab (σ : P.Prev → Bool) (τ : P.Rec → Bool) (a : P.Y)
    (ha : P.side a = .y0)
    (hne : ¬ τ (P.recLab ⟨a, ha⟩) = xor (τ (P.recPort a)) (eval (P.aIn a) σ))
    (Ψ : Ket (P.Y ⊕ E)) : P.branch τ (P.circuit σ Ψ) = 0 := by
  funext y
  simp only [branch, circuit, hReadOp, boundary_sweep, Pi.zero_apply]
  set z : PairWire P ⊕ E → Bool := Sum.elim (P.assemble (fun a => y (.inl a)) τ)
    fun e => y (.inr e) with hz
  set X := P.bellOp (P.attach Ψ P.prepared) with hX
  set L : PairWire P ⊕ E := .inl (.lab ⟨a, ha⟩) with hLdef
  set s : PairWire P ⊕ E → Bool := Sum.elim PairWire.readSet fun _ => false with hs
  set f : (PairWire P ⊕ E → Bool) → ℂ := fun x => hKernel s z x *
    NativeBank.action (rename Sum.inl (P.evalPrev σ P.dComb)) X x with hf
  have hmL : SuppT (Sum.elim PairWire.isLab fun _ => false) (fun w => decide (w = L)) := by
    intro v hv
    cases h : decide (v = L)
    · exact h
    · simp only [decide_eq_true_eq] at h
      subst h
      exact absurd hv (by simp [L, PairWire.isLab])
  have hflip : ∀ x, f (xorShift (fun w => decide (w = L)) x) = - f x := by
    intro x
    simp only [hf, action_eq_phaseOp, phaseOp]
    have hXi : X (xorShift (fun w => decide (w = L)) x) = X x := P.measured_lab Ψ _ hmL x
    rw [hKernel_flip s L rfl, hXi]
    have hx : (fun w => xorShift (fun w => decide (w = L)) x (.inl w)) =
        xorShift (fun w => decide (w = (PairWire.lab ⟨a, ha⟩ : PairWire P))) fun w => x (.inl w) := by
      funext w
      simp [xorShift, L]
    simp only [eval_rename, Function.comp_def, eval_evalPrev, hx, eval_dComb_flip, phase_xor]
    by_cases h0 : hKernel s z x = 0
    · simp [h0]
    · have hag : ∀ w, s w = false → x w = z w := by
        by_contra hc
        rw [hKernel_eq, ite_eq_right_iff.mpr (fun h => absurd h hc)] at h0
        exact h0 rfl
      have hport : x (.inl (.port a)) = τ (P.recPort a) := hag (.inl (.port a)) rfl
      have hv0 : eval (P.v0 a) (Sum.elim (fun w => x (.inl w)) σ) =
          xor (τ (P.recPort a)) (eval (P.aIn a) σ) := by
        simp only [v0, eval_add, eval_lit, Sum.elim_inl, eval_rename, Function.comp_def,
          Sum.elim_inr, hport]
      have hzL : z L = τ (P.recLab ⟨a, ha⟩) := rfl
      have hpL : phase (z L) * phase (eval (P.v0 a) (Sum.elim (fun w => x (.inl w)) σ)) = -1 := by
        rw [← phase_xor, hzL, hv0]
        cases h1 : τ (P.recLab ⟨a, ha⟩) <;>
          cases h2 : xor (τ (P.recPort a)) (eval (P.aIn a) σ) <;> simp_all [phase]
      linear_combination (hKernel s z x * phase (eval P.dComb (Sum.elim (fun w => x (.inl w)) σ)) *
        X x) * hpL
  have hsum := Equiv.sum_comp ((xorShift_involutive (fun w => decide (w = L))).toPerm _) f
  simp only [Function.Involutive.coe_toPerm, hflip, Finset.sum_neg_distrib] at hsum
  change ∑ x, f x = 0
  linear_combination -hsum / 2

end Lab

omit P in
theorem action_action {V : Type*} (p : Poly V) (ψ : Ket V) :
    NativeBank.action p (NativeBank.action p ψ) = ψ := by
  funext x
  simp only [action_eq_phaseOp, phaseOp, ← mul_assoc, Kernels.phase_mul_self, one_mul]

omit P in
theorem action_zero {V : Type*} (p : Poly V) : NativeBank.action p (0 : Ket V) = 0 := by
  funext x
  simp [action_eq_phaseOp, phaseOp]

/-- The logical pair `D_2 H_{Y_1} D_1` is injective. -/
theorem logical_eq_zero {E : Type} [Fintype E] [DecidableEq E] {Ψ : Ket (P.Y ⊕ E)}
    (h : P.logical Ψ = 0) : Ψ = 0 := by
  unfold logical at h
  have h1 := congrArg (NativeBank.action (rename Sum.inl P.D2)) h
  rw [action_action, action_zero] at h1
  have h2 := congrArg (run [TerminalChain.boundary
    (Sum.elim (fun a => decide (P.side a = .y1)) fun _ => (false : Bool))]) h1
  rw [boundary_twice] at h2
  have h3 : run [TerminalChain.boundary
      (Sum.elim (fun a => decide (P.side a = .y1)) fun _ => (false : Bool))] (0 : Ket (P.Y ⊕ E)) =
      0 := by
    have := run_smul [TerminalChain.boundary
      (Sum.elim (fun a => decide (P.side a = .y1)) fun _ => (false : Bool))] 0 (0 : Ket (P.Y ⊕ E))
    simpa using this
  rw [h3] at h2
  have h4 := congrArg (NativeBank.action (rename Sum.inl P.D1)) h2
  rw [action_action, action_zero] at h4
  exact h4

/-! ## The pair identity -/

/-- **The identity of `lem:general-merge`.** Fix the transcript `σ` of the
preceding pairs. There is a coefficient `c_{τ|σ}`, depending only on the
readout transcript `τ` (chosen before the reference `E` and the input `Ψ`),
such that

`⟨τ| H_read D_comb(σ) 𝓑 P_res (P_in(σ) Ψ ⊗ |0⟩_R)
   = c_{τ|σ} P_out(σ, τ) (D_2 H_{Y_1} D_1 Ψ)_{Y → W}`

for every reference `E` and every input `Ψ` on `(Y_0, Y_1, Y_2) ⊗ E`. -/
theorem general_merge_identity (hP : P.WF) (σ : P.Prev → Bool) :
    ∃ coef : (P.Rec → Bool) → ℂ, ∀ (E : Type) [Fintype E] [DecidableEq E]
      (τ : P.Rec → Bool) (Ψ : Ket (P.Y ⊕ E)),
        P.branch τ (P.circuit σ ((P.frameIn σ).lift.act Ψ)) =
          coef τ • (P.frameOut σ τ).lift.act (P.logical Ψ) := by
  classical
  refine ⟨fun τ => if P.LabSupp σ τ then P.coefS σ τ else 0, fun E _ _ τ Ψ => ?_⟩
  by_cases hs : P.LabSupp σ τ
  · funext y
    simp only [hs, ite_true, Pi.smul_apply, smul_eq_mul]
    exact P.general_merge_supp hP σ τ hs Ψ y
  · simp only [hs, ite_false, zero_smul]
    simp only [LabSupp, not_forall] at hs
    obtain ⟨a, ha, hne⟩ := hs
    exact P.branch_circuit_lab σ τ a ha hne _

/-- **`lem:general-merge`(c), label targets**: on every branch of nonzero
amplitude, `w_lab = α_0 ⊕ a_in(σ)`. Stated for any coefficient satisfying the
identity (it is unique, the logical pair being invertible). Proof: a branch
with `w_lab ≠ α_0 ⊕ a_in(σ)` vanishes for every input
(`branch_circuit_lab`), while `P_out (D_2 H_{Y_1} D_1 Ψ) ≠ 0` for `Ψ ≠ 0`. -/
theorem general_merge_lab (σ : P.Prev → Bool) (coef : (P.Rec → Bool) → ℂ)
    (hcoef : ∀ (E : Type) [Fintype E] [DecidableEq E] (τ : P.Rec → Bool) (Ψ : Ket (P.Y ⊕ E)),
      P.branch τ (P.circuit σ ((P.frameIn σ).lift.act Ψ)) =
        coef τ • (P.frameOut σ τ).lift.act (P.logical Ψ))
    (τ : P.Rec → Bool) (hτ : coef τ ≠ 0) (a : P.Y) (ha : P.side a = .y0) :
    τ (P.recLab ⟨a, ha⟩) = xor (τ (P.recPort a)) (eval (P.aIn a) σ) := by
  by_contra hne
  set Ψ : Ket (P.Y ⊕ Empty) := ket fun _ => false
  have h0 := hcoef Empty τ Ψ
  rw [P.branch_circuit_lab σ τ a ha hne] at h0
  have h1 : (P.frameOut σ τ).lift.act (P.logical Ψ) = 0 := by
    rcases smul_eq_zero.mp h0.symm with h | h
    · exact absurd h hτ
    · exact h
  have h2 := congrArg (Frame.act (Frame.lift (E := Empty) (P.frameOut σ τ))) h1
  rw [Frame.act_act] at h2
  have hz : (P.frameOut σ τ).lift.act (0 : Ket (P.Y ⊕ Empty)) = 0 := by
    have := Frame.act_smul (P.frameOut σ τ).lift 0 (0 : Ket (P.Y ⊕ Empty))
    simpa using this
  rw [hz] at h2
  have h3 : P.logical Ψ = 0 := by
    rcases smul_eq_zero.mp h2 with h | h
    · exact absurd h (by
        cases dot (Frame.lift (E := Empty) (P.frameOut σ τ)).z
          (Frame.lift (E := Empty) (P.frameOut σ τ)).x <;> simp [phase])
    · exact h
  have h4 := congrFun (P.logical_eq_zero h3) fun _ => false
  simp [Ψ, ket] at h4

/-- **`lem:general-merge`** (the fixed-transcript pair identity). Fix the
transcript `σ` of the preceding pairs. There is a coefficient `c_{τ|σ}`,
depending only on the readout transcript `τ` (chosen before the reference
`E` and the input `Ψ`), such that

`⟨τ| H_read D_comb(σ) 𝓑 P_res (P_in(σ) Ψ ⊗ |0⟩_R)
   = c_{τ|σ} P_out(σ, τ) (D_2 H_{Y_1} D_1 Ψ)_{Y → W}`

for every reference `E` and every input `Ψ` on `(Y_0, Y_1, Y_2) ⊗ E`, with
`P_in(σ) = X^{a_in(σ)} Z^{c_in(σ)}` (`frameIn`) and
`P_out(σ, τ) = X^{α_0 ⊕ a_in} Z^{β_0 ⊕ c_in ⊕ m_1^{(W_0)}} ⊗
  X^{β_1 ⊕ e ⊕ m_1^{(W_1)}} Z^{α_1 ⊕ m_2^{(W_1)}} ⊗ X^{α_2} Z^{β_2 ⊕ m_2^{(W_2)}}`
(`frameOut`). Moreover the label targets hold `w_lab = α_0 ⊕ a_in(σ)` on
every branch with `c_{τ|σ} ≠ 0`. -/
theorem general_merge (hP : P.WF) (σ : P.Prev → Bool) :
    ∃ coef : (P.Rec → Bool) → ℂ,
      (∀ (E : Type) [Fintype E] [DecidableEq E] (τ : P.Rec → Bool) (Ψ : Ket (P.Y ⊕ E)),
        P.branch τ (P.circuit σ ((P.frameIn σ).lift.act Ψ)) =
          coef τ • (P.frameOut σ τ).lift.act (P.logical Ψ)) ∧
      ∀ τ, coef τ ≠ 0 → ∀ (a : P.Y) (ha : P.side a = .y0),
        τ (P.recLab ⟨a, ha⟩) = xor (τ (P.recPort a)) (eval (P.aIn a) σ) :=
  let ⟨coef, h⟩ := P.general_merge_identity hP σ
  ⟨coef, h, fun τ hτ a ha => P.general_merge_lab σ coef h τ hτ a ha⟩

end PairData

end DepthReduction.Manuscript.Pair
