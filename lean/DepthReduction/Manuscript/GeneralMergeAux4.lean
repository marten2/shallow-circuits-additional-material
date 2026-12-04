module

public import DepthReduction.Manuscript.GeneralMergeAux3
public import DepthReduction.Manuscript.GeneralMergeAuxStage

/-! # The branch of a pair, reordered (helper for `lem:general-merge`)

Helper for `Manuscript.GeneralMerge` (counting.tex, `lem:general-merge`). Starting from Stages A and B
(`PairData.circuit_stageAB`), the branch of a pair at the transcript `τ` is
written on the pair wires alone (the reference `E` sliced off,
`branch_stageAB`), the record switches are read at the transcript (G1,
`recPhase` becomes the diagonal `cZ` on `κ_in`), the readout Hadamards on
`W_1^{pre}` and `W_lab` are split off (`hPL_sum`), and the remaining
operators are reordered so that all operators on the inner catalysts act
right after the inner swaps, before `U_{Bell}^†` (`hCat_reorder`):

`H_cat D(c_Z) D_orig C_{Q_0} U_sw =
   H_out D_out H_odd,out U_Bell^† · H_in D_in H_odd,in · U_inner U_Bell U_outer`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

namespace PairData

namespace PairWire

variable {P : PairData}

/-- The outer catalysts `κ_1`, `κ_2`. -/
def isOuter : PairWire P → Bool
  | .outer1 .. => true
  | .outer2 .. => true
  | _ => false

/-- `W_1^{pre}` and the label targets `W_lab`. -/
def isPL : PairWire P → Bool
  | .pre _ => true
  | .lab _ => true
  | _ => false

/-- The Bell ports (holding `α`). -/
def isPortW : PairWire P → Bool
  | .port _ => true
  | _ => false

/-- The data wires and the Bell ports (holding `β`, `α`). -/
def isDP : PairWire P → Bool
  | .data _ => true
  | .port _ => true
  | _ => false

end PairWire

variable (P : PairData)

/-! ## Programs and their supports -/

omit P in
theorem suppIn_boundary {W : Type*} [Fintype W] [DecidableEq W] (s : W → Bool) :
    Kernels.SuppIn [TerminalChain.boundary s] {w | s w = true} := by
  intro l hl g hg w hw
  simp only [List.mem_singleton] at hl
  subst hl
  obtain ⟨v, hv, rfl⟩ := mem_boundary_gates hg
  simp only [Gate.support, Finset.mem_singleton] at hw
  subst hw
  exact hv

omit P in
theorem run_swap {W : Type*} [DecidableEq W] {p q : Program W} {s t : Set W}
    (hp : Kernels.SuppIn p s) (hq : Kernels.SuppIn q t) (hst : Disjoint s t) (ψ : Ket W) :
    run p (run q ψ) = run q (run p ψ) := by
  have := Kernels.run_comm_of_suppIn hp hq hst ψ
  rw [run_append, run_append] at this
  exact this.symm

omit P in
theorem run_diagOp_comm_of_suppIn {W : Type*} [DecidableEq W] {p : Program W} {s : Set W}
    (hp : Kernels.SuppIn p s) (c : (W → Bool) → ℂ)
    (hc : ∀ x x' : W → Bool, (∀ w, w ∉ s → x w = x' w) → c x = c x') (ψ : Ket W) :
    run p (diagOp c ψ) = diagOp c (run p ψ) :=
  run_diagOp_comm p c (fun l hl g hg x x' h => hc x x' fun w hw =>
    h w fun hg' => hw (hp l hl g hg w hg')) ψ

theorem suppIn_bellConjInv : Kernels.SuppIn P.bellConjInvProg
    {w | ∃ i S j, w = PairWire.outer2 i (S, j)} := by
  intro l hl
  obtain ⟨x, _, hl⟩ := List.mem_flatMap.mp hl
  refine (Sites.uBellInv_suppIn _ _ _).mono ?_ l hl
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

theorem suppIn_bellConj : Kernels.SuppIn P.bellConjProg
    {w | ∃ i S j, w = PairWire.outer2 i (S, j)} := by
  intro l hl
  obtain ⟨x, _, hl⟩ := List.mem_flatMap.mp hl
  refine (Sites.uBell_suppIn _ _ _).mono ?_ l hl
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

/-! ## The branch on the pair wires -/

/-- The record switches `∏_{w ∈ W_1^{pre} ∪ κ_1} (-1)^{x_w Φ_w(x)}` on the pair
wires. -/
noncomputable def recPhaseP (x : PairWire P → Bool) : ℂ :=
  ∏ w ∈ Finset.univ.filter (fun w : PairWire P => w.isRecTarget), phase (x w && eval (P.Φ w) x)

/-- The record switches with the records read at the transcript `Z` (G1). -/
noncomputable def cZ (Z : PairWire P → Bool) (x : PairWire P → Bool) : ℂ :=
  ∏ w ∈ Finset.univ.filter (fun w : PairWire P => w.isRecTarget), phase (Z w && eval (P.Φ w) x)

theorem recPhase_elim {E : Type} [Fintype E] [DecidableEq E] (x : PairWire P → Bool)
    (e : E → Bool) : P.recPhase (Sum.elim x e) = P.recPhaseP x := by
  rw [recPhase, recPhaseP, Finset.prod_filter, Finset.prod_filter, Fintype.prod_sum_type]
  simp [recSetE, ΦE]
  rfl

/-- The input slice of the teleported state at the reference value `e`. -/
noncomputable def teleSlice {E : Type} [Fintype E] [DecidableEq E] (Ψ : Ket (P.Y ⊕ E))
    (e : E → Bool) : Ket (PairWire P) := fun x => P.teleState Ψ (Sum.elim x e)

/-- **The branch on the pair wires** (Stages A and B, the reference sliced
off). -/
theorem branch_stageAB {E : Type} [Fintype E] [DecidableEq E] (σ : P.Prev → Bool)
    (τ : P.Rec → Bool) (Ψ : Ket (P.Y ⊕ E)) (y : P.Y ⊕ E → Bool) :
    P.branch τ (P.circuit σ Ψ) y =
      run [TerminalChain.boundary fun w : PairWire P => w.readSet && !w.isRecTarget]
        (diagOp P.recPhaseP (run [TerminalChain.boundary fun w : PairWire P => w.isRecTarget]
          (phaseOp (eval (P.evalPrev σ P.dOrig))
            (P.prep0 (P.teleSlice Ψ fun e => y (.inr e))))))
        (P.assemble (fun a => y (.inl a)) τ) := by
  rw [circuit_stageAB]
  simp only [branch]
  rw [restSetE, boundary_inl]
  congr 1
  funext x
  simp only [diagOp]
  rw [recPhase_elim, recSetE, boundary_inl]
  congr 1
  congr 1
  funext x'
  simp only [action_eq_phaseOp, phaseOp, eval_rename]
  rfl

/-! ## G1: the record switches at the transcript -/

theorem cZ_reads (Z : PairWire P → Bool) (x x' : PairWire P → Bool)
    (h : ∀ w, w.isInner = true → x w = x' w) : P.cZ Z x = P.cZ Z x' := by
  unfold cZ
  refine Finset.prod_congr rfl fun w _ => ?_
  congr 2
  exact eval_congr _ fun t ht v hv => h v (P.Φ_reads w t ht v hv)

/-- **G1.** The record switches read the records at the transcript; then they
commute with the record Hadamards, and the two Hadamard layers merge into
`H_read`. -/
theorem stageAB_G1 (Z : PairWire P → Bool) (χ : Ket (PairWire P)) :
    run [TerminalChain.boundary fun w : PairWire P => w.readSet && !w.isRecTarget]
        (diagOp P.recPhaseP (run [TerminalChain.boundary fun w : PairWire P => w.isRecTarget] χ)) Z =
      run [TerminalChain.boundary fun w : PairWire P => w.readSet] (diagOp (P.cZ Z) χ) Z := by
  rw [Sites.boundary_diag_congr _ P.recPhaseP (P.cZ Z) Z (fun x hx => ?_)]
  · rw [← boundary_diagOp_comm _ _ (fun x x' h => P.cZ_reads Z x x' fun w hw => h w (by
      cases w <;> simp_all [PairWire.isInner, PairWire.isRecTarget])), ← boundary_union]
    · congr 3
      funext w
      cases w <;> rfl
    · intro w hw
      cases w <;> first | rfl | exact absurd hw Bool.false_ne_true
  · unfold recPhaseP cZ
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw' : w.isRecTarget = true := (Finset.mem_filter.1 hw).2
    rw [hx w (by simp [hw'])]

/-! ## Splitting off the Hadamards on `W_1^{pre}` and `W_lab` -/

/-- The wires `W_1^{pre}` and `W_lab`, indexed. -/
abbrev PLIdx := {a : P.Y // P.side a = .y1} ⊕ {a : P.Y // P.side a = .y0}

/-- The wire of an index of `PLIdx`. -/
def embPL : P.PLIdx → PairWire P := Sum.elim PairWire.pre PairWire.lab

theorem embPL_injective : Function.Injective P.embPL := by
  rintro (a | a) (b | b) h <;> simp_all [embPL]

/-- The catalyst wires `κ_1`, `κ_2`, `κ_in`. -/
def catSet (w : PairWire P) : Bool := w.isInner || w.isOuter

/-- **`H_read = H_{pre,lab} H_cat`**, and the sum over the pre-Hadamard values
of `W_1^{pre}` and `W_lab`. -/
theorem hPL_sum (Z : PairWire P → Bool) (χ : Ket (PairWire P)) :
    run [TerminalChain.boundary fun w : PairWire P => w.readSet] χ Z =
      ∑ v : P.PLIdx → Bool, (∏ f, hFactor true (Z (P.embPL f)) (v f)) *
        run [TerminalChain.boundary fun w : PairWire P => w.isOuter]
          (run [TerminalChain.boundary fun w : PairWire P => w.isInner] χ) (mergeE P.embPL Z v) := by
  have e1 : (fun w : PairWire P => w.readSet) = fun w => P.catSet w || w.isPL := by
    funext w; cases w <;> rfl
  rw [e1, boundary_union, boundary_sweep]
  · simp only
    rw [sum_hKernel_fam P.embPL_injective]
    · refine Finset.sum_congr rfl fun v _ => ?_
      have e2 : P.catSet = fun w => w.isInner || w.isOuter := rfl
      rw [e2, boundary_union]
      · congr 1
        refine Finset.prod_congr rfl fun f _ => ?_
        rcases f with a | a <;> rfl
      · intro w hw; cases w <;> first | rfl | exact absurd hw Bool.false_ne_true
    · intro w hw
      cases w with
      | pre a => exact ⟨.inl a, rfl⟩
      | lab a => exact ⟨.inr a, rfl⟩
      | _ => exact absurd hw (by simp [PairWire.isPL])
  · intro w hw; cases w <;> first | rfl | exact absurd hw Bool.false_ne_true

/-! ## The catalyst families -/

/-- The arity of an outer catalyst (`κ_1` of a monomial of `D_1`, `κ_2` of a
monomial of `D_2`). -/
def kk : P.T1 ⊕ P.T2 → ℕ := Sum.elim P.k1 P.k2

theorem kk_pos : ∀ g, 1 ≤ P.kk g
  | .inl i => P.k1_pos i
  | .inr i => P.k2_pos i

/-- The wires of the outer catalysts, as a family of registers. -/
def embOut : (Σ g : P.T1 ⊕ P.T2, CatalystSplitting.Reg (P.kk g)) → PairWire P
  | ⟨.inl i, w⟩ => .outer1 i w
  | ⟨.inr i, w⟩ => .outer2 i w

/-- The wires of the inner catalysts, as a family of registers. -/
noncomputable def embIn : (Σ xi : P.InnerIdx, CatalystSplitting.Reg (P.tOf xi + 2)) → PairWire P :=
  fun a => P.kinWire a.1 a.2

theorem embOut_injective : Function.Injective P.embOut := by
  rintro ⟨i | i, w⟩ ⟨i' | i', w'⟩ h
  · have h' : PairWire.outer1 i w = PairWire.outer1 i' w' := h
    cases h'; rfl
  · have h' : PairWire.outer1 i w = PairWire.outer2 i' w' := h
    cases h'
  · have h' : PairWire.outer2 i w = PairWire.outer1 i' w' := h
    cases h'
  · have h' : PairWire.outer2 i w = PairWire.outer2 i' w' := h
    cases h'; rfl

theorem embIn_injective : Function.Injective P.embIn := by
  rintro ⟨⟨i, S, τ, r⟩, w⟩ ⟨⟨i', S', τ', r'⟩, w'⟩ h
  have h' : PairWire.inner i S τ r w = PairWire.inner i' S' τ' r' w' := h
  cases h'; rfl

theorem embOut_range (w : PairWire P) : (∃ a, P.embOut a = w) ↔ w.isOuter = true := by
  constructor
  · rintro ⟨⟨i | i, a⟩, rfl⟩ <;> rfl
  · intro h
    cases w with
    | outer1 i a => exact ⟨⟨.inl i, a⟩, rfl⟩
    | outer2 i a => exact ⟨⟨.inr i, a⟩, rfl⟩
    | _ => exact absurd h Bool.false_ne_true

theorem embIn_range (w : PairWire P) : (∃ a, P.embIn a = w) ↔ w.isInner = true := by
  constructor
  · rintro ⟨a, rfl⟩; rfl
  · intro h
    cases w with
    | inner i S τ r a => exact ⟨⟨⟨i, S, τ, r⟩, a⟩, rfl⟩
    | _ => exact absurd h Bool.false_ne_true

/-! ## Phases as products over the catalysts -/

omit P in
theorem phase_parity (l : List Bool) : phase (Junction.parity l) = (l.map phase).prod := by
  induction l with
  | nil => simp [Junction.parity, phase]
  | cons b l ih =>
    simp only [Junction.parity, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [phase_xor, ih]

omit P in
theorem phase_eval_sum {V : Type*} (ps : List (Poly V)) (x : V → Bool) :
    phase (eval (sum ps) x) = (ps.map fun p => phase (eval p x)).prod := by
  rw [Junction.eval_sum, phase_parity, List.map_map]; rfl

omit P in
theorem phase_and_eval_sum {V : Type*} (b : Bool) (ps : List (Poly V)) (x : V → Bool) :
    phase (b && eval (sum ps) x) = (ps.map fun p => phase (b && eval p x)).prod := by
  cases b
  · simp [phase]
  · simpa using phase_eval_sum ps x

/-- `(-1)^{q_0}` on the outer catalysts. -/
noncomputable def q0Out (y : PairWire P → Bool) : ℂ :=
  (∏ i : P.T1, phase ((Popout.cat0 (P.k1_pos i)).q0 fun w => y (.outer1 i w))) *
    ∏ i : P.T2, phase ((Popout.cat0 (P.k2_pos i)).q0 fun w => y (.outer2 i w))

/-- `(-1)^{q_0}` on the inner catalysts. -/
noncomputable def q0In (y : PairWire P → Bool) : ℂ :=
  ∏ xi : P.InnerIdx, phase ((Popout.cat0 (Kernels.inner_hk (P.tOf xi))).q0
    fun w => y (P.kinWire xi w))

theorem phase_q0All (y : PairWire P → Bool) : phase (eval P.q0All y) = P.q0Out y * P.q0In y := by
  rw [q0All, phase_eval_sum, List.map_append, List.map_append, List.prod_append,
    List.prod_append, List.map_map, List.map_map, List.map_map, Finset.prod_map_toList,
    Finset.prod_map_toList, Finset.prod_map_toList]
  simp only [Function.comp_apply, eval_q0R, Fintype.prod_sigma, q0Out, q0In,
    Popout.phase_q0_combined]
  rfl

/-- The label `v_p` of position `p` of a monomial of `D_1` (`labelVal1`). -/
noncomputable def v1 (σ : P.Prev → Bool) (i : P.T1) (y : PairWire P → Bool) :
    Fin (P.k1 i) → Bool := fun p => eval (P.labelVal1 i p) (Sum.elim y σ)

theorem phase_κ1Orig (σ : P.Prev → Bool) (y : PairWire P → Bool) :
    phase (eval P.κ1Orig (Sum.elim y σ)) =
      ∏ i : P.T1, Sites.labelSw (P.k1_pos i) (P.v1 σ i y) fun w => y (.outer1 i w) := by
  rw [κ1Orig, phase_eval_sum, List.map_map, Finset.prod_map_toList, Finset.prod_filter,
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_prod_type, Sites.labelSw]
  refine Finset.prod_congr rfl fun T _ => ?_
  dsimp only
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, eval_mul, eval_rename, eval_dqR]
  rfl

/-- The value of a literal slot of an inner factor: a record is read at the
transcript `Z` (G1), a label is its switch polynomial on the branch. -/
noncomputable def slotVal (Z : PairWire P → Bool) (σ : P.Prev → Bool) (y : PairWire P → Bool) :
    Slot P → Bool
  | .record w => Z w
  | .label _ v => eval v (Sum.elim y σ)

/-- The literal values of an inner catalyst. -/
noncomputable def lvOp (Z : PairWire P → Bool) (σ : P.Prev → Bool) (xi : P.InnerIdx)
    (y : PairWire P → Bool) : Fin (P.tOf xi) → Bool :=
  fun q => P.slotVal Z σ y ((P.litOf xi).slots q)

theorem recWire_target (l : Lit P) (q : Fin l.t) (w : PairWire P)
    (h : (l.slots q).recWire = some w) : w.isRecTarget = true := by
  cases l with
  | beta1 a => simp [Lit.slots, Slot.recWire] at h
  | erase a =>
    simp only [Lit.slots, Slot.recWire, Option.some.injEq] at h
    subst h; rfl
  | alpha2 a => simp [Lit.slots, Slot.recWire] at h
  | pair i1 T u =>
    fin_cases q <;> (obtain rfl := Option.some.inj h; rfl)
  | edge i1 T u v p =>
    fin_cases q
    · obtain rfl := Option.some.inj h; rfl
    · obtain rfl := Option.some.inj h; rfl
    · have h' : (none : Option (PairWire P)) = some w := h
      cases h'

theorem slot_phase (Z : PairWire P → Bool) (σ : P.Prev → Bool) (y : PairWire P → Bool)
    (s : Slot P) (d : Bool) :
    (match s.recWire with
      | some w => phase (Z w && d)
      | none => 1) * phase (eval s.switch (Sum.elim y σ) && d) =
      phase (P.slotVal Z σ y s && d) := by
  cases s with
  | record w => simp [Slot.recWire, Slot.switch, slotVal, eval, phase]
  | label w v => simp [Slot.recWire, Slot.switch, slotVal]

omit P in
theorem prod_vIn {t : ℕ} (lv : Fin t → Bool) (S : Finset (Fin (t + 2))) (d : Bool) :
    ∏ n ∈ S, phase (Sites.vIn lv n && d) =
      ∏ q ∈ Finset.univ.filter (fun q : Fin t => q.succ.succ ∈ S), phase (lv q && d) := by
  rw [← Finset.univ_inter S, ← Finset.prod_ite_mem, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Finset.prod_filter]
  have h0 : Sites.vIn lv 0 = false := rfl
  have h1 : Sites.vIn lv (Fin.succ 0) = false := rfl
  have h2 : ∀ q : Fin t, Sites.vIn lv q.succ.succ = lv q := fun q => rfl
  simp only [h0, h1, h2, Bool.false_and, Finset.univ_inter]
  simp [phase]

/-- `Δq` of the inner piece of a literal slot. -/
noncomputable def dqz (z : P.SlotIdx) (y : PairWire P → Bool) : Bool :=
  (P.catIn z.1 z.2.1).dq fun j => y (P.kinCoord z.1 z.2.1 j)

/-- The literal slots inside their pieces. -/
noncomputable abbrev slotsF : Finset P.SlotIdx :=
  Finset.univ.filter fun z => z.2.2.succ.succ ∈ z.2.1.1

theorem cZ_eq (Z y : PairWire P → Bool) :
    P.cZ Z y = ∏ z ∈ P.slotsF, (match ((P.litOf z.1).slots z.2.2).recWire with
      | some w => phase (Z w && P.dqz z y)
      | none => 1) := by
  unfold cZ
  have hw : ∀ w, phase (Z w && eval (P.Φ w) y) = ∏ z ∈ P.slotsF,
      (if ((P.litOf z.1).slots z.2.2).recWire = some w then phase (Z w && P.dqz z y) else 1) := by
    intro w
    rw [Φ, phase_and_eval_sum, List.map_map, Finset.prod_map_toList, Finset.prod_filter,
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun z _ => ?_
    by_cases h1 : z.2.2.succ.succ ∈ z.2.1.1 <;>
      by_cases h2 : ((P.litOf z.1).slots z.2.2).recWire = some w <;>
      simp [h1, h2, eval_dqR, dqz, Function.comp_def]
  simp only [hw]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun z _ => ?_
  cases h : ((P.litOf z.1).slots z.2.2).recWire with
  | none => simp
  | some w0 =>
    simp only [Option.some.injEq, Finset.prod_ite_eq, Finset.mem_filter, Finset.mem_univ,
      true_and, P.recWire_target _ _ _ h, ite_true]

theorem phase_innerSw (σ : P.Prev → Bool) (y : PairWire P → Bool) :
    phase (eval P.innerSw (Sum.elim y σ)) = ∏ z ∈ P.slotsF,
      phase (eval ((P.litOf z.1).slots z.2.2).switch (Sum.elim y σ) && P.dqz z y) := by
  rw [innerSw, phase_eval_sum, List.map_map, Finset.prod_map_toList]
  refine Finset.prod_congr rfl fun z _ => ?_
  simp only [Function.comp_apply, eval_mul, eval_rename, eval_dqR, dqz]
  rfl

theorem prod_slotsF (G : P.SlotIdx → ℂ) :
    ∏ z ∈ P.slotsF, G z = ∏ xi : P.InnerIdx, ∏ Sin : CatalystSplitting.Subsets (P.tOf xi + 2),
      ∏ q ∈ Finset.univ.filter (fun q : Fin (P.tOf xi) => q.succ.succ ∈ Sin.1), G ⟨xi, Sin, q⟩ := by
  rw [Finset.prod_filter, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun xi _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun Sin _ => ?_
  rw [Finset.prod_filter]

/-- **The inner label switches** (`innerSw` of `D_orig` and the record switches
`c_Z` read at the transcript): on every inner catalyst, the label switches
`∏_{S_in} ∏_{q ∈ S_in} (-1)^{ℓ_q Δq_{S_in}}` with the literal values `lvOp`. -/
theorem phase_inner (Z : PairWire P → Bool) (σ : P.Prev → Bool) (y : PairWire P → Bool) :
    P.cZ Z y * phase (eval P.innerSw (Sum.elim y σ)) =
      ∏ xi : P.InnerIdx, Sites.labelSw (Kernels.inner_hk (P.tOf xi))
        (Sites.vIn (P.lvOp Z σ xi y)) fun w => y (P.kinWire xi w) := by
  rw [cZ_eq, phase_innerSw, ← Finset.prod_mul_distrib]
  simp only [slot_phase, prod_slotsF]
  refine Finset.prod_congr rfl fun xi _ => ?_
  rw [Sites.labelSw]
  refine Finset.prod_congr rfl fun Sin _ => ?_
  rw [prod_vIn]
  rfl

/-- The phases acting on the inner catalysts (after the inner swaps): the
label switches and `(-1)^{q_0}` of every inner catalyst. -/
noncomputable def PhIn (Z : PairWire P → Bool) (σ : P.Prev → Bool) (y : PairWire P → Bool) : ℂ :=
  ∏ xi : P.InnerIdx, (Sites.labelSw (Kernels.inner_hk (P.tOf xi))
    (Sites.vIn (P.lvOp Z σ xi y)) (fun w => y (P.kinWire xi w)) *
      phase ((Popout.cat0 (Kernels.inner_hk (P.tOf xi))).q0 fun w => y (P.kinWire xi w)))

/-- The phases acting on the outer catalysts and the label targets: the
`κ_1` label switches, the label write, and `(-1)^{q_0}` of every outer
catalyst. -/
noncomputable def PhOut (σ : P.Prev → Bool) (y : PairWire P → Bool) : ℂ :=
  phase (eval P.labWrite (Sum.elim y σ)) *
    ((∏ i : P.T1, (Sites.labelSw (P.k1_pos i) (P.v1 σ i y) (fun w => y (.outer1 i w)) *
        phase ((Popout.cat0 (P.k1_pos i)).q0 fun w => y (.outer1 i w)))) *
      ∏ i : P.T2, phase ((Popout.cat0 (P.k2_pos i)).q0 fun w => y (.outer2 i w)))

/-- The phases of the branch (`c_Z`, `D_orig`, `C_{Q_0}`) split into the phases
on the inner catalysts and the others. -/
theorem phase_split (Z : PairWire P → Bool) (σ : P.Prev → Bool) (y : PairWire P → Bool) :
    P.cZ Z y * phase (eval (P.evalPrev σ P.dOrig) y) * phase (eval P.q0All y) =
      P.PhOut σ y * P.PhIn Z σ y := by
  have hD : phase (eval (P.evalPrev σ P.dOrig) y) = phase (eval P.κ1Orig (Sum.elim y σ)) *
      phase (eval P.innerSw (Sum.elim y σ)) * phase (eval P.labWrite (Sum.elim y σ)) := by
    rw [eval_evalPrev, dOrig, phase_eval_sum]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hI := P.phase_inner Z σ y
  rw [hD, phase_q0All, phase_κ1Orig]
  unfold PhOut PhIn q0Out q0In
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hI]
  ring

/-! ## What the phases read -/

theorem v0_readsIn {s : PairWire P → Bool} (hs : ∀ a, s (.port a) = true) (a : P.Y) :
    P.ReadsIn s (P.v0 a) :=
  ReadsIn.append (ReadsIn.lit (hs a)) (ReadsIn.rename_inr _ _)

theorem labelVal1_readsIn {s : PairWire P → Bool} (hs : ∀ a, s (.port a) = true) (i : P.T1)
    (p : Fin (P.k1 i)) : P.ReadsIn s (P.labelVal1 i p) := by
  unfold labelVal1
  split
  · exact P.v0_readsIn hs _
  · exact ReadsIn.lit (hs _)

theorem switch_readsIn {s : PairWire P → Bool} (hs : ∀ a, s (.port a) = true)
    (hd : ∀ a, s (.data a) = true) (l : Lit P) (q : Fin l.t) : P.ReadsIn s (l.slots q).switch := by
  cases l with
  | beta1 a => exact ReadsIn.lit (hd a)
  | erase a => exact ReadsIn.nil _
  | alpha2 a => exact ReadsIn.lit (hs a)
  | pair i1 T u => fin_cases q <;> exact ReadsIn.nil _
  | edge i1 T u v p =>
    fin_cases q
    · exact ReadsIn.nil _
    · exact ReadsIn.nil _
    · exact P.labelVal1_readsIn hs _ _

theorem labWrite_readsIn {s : PairWire P → Bool} (hs : ∀ a, s (.port a) = true)
    (hl : ∀ a, s (.lab a) = true) : P.ReadsIn s P.labWrite :=
  ReadsIn.sum_map _ _ fun a _ => ReadsIn.mul (P.v0_readsIn hs _) (ReadsIn.lit (hl a))

theorem v1_congr (σ : P.Prev → Bool) (i : P.T1) {y y' : PairWire P → Bool}
    (h : ∀ a, y (.port a) = y' (.port a)) : P.v1 σ i y = P.v1 σ i y' := by
  funext p
  exact ReadsIn.eval_eq (P.labelVal1_readsIn (s := PairWire.isPortW) (fun _ => rfl) i p)
    (fun w hw => by cases w <;> first | exact h _ | exact absurd hw Bool.false_ne_true) σ

theorem lvOp_congr (Z : PairWire P → Bool) (σ : P.Prev → Bool) (xi : P.InnerIdx)
    {y y' : PairWire P → Bool} (h : ∀ w, w.isDP = true → y w = y' w) :
    P.lvOp Z σ xi y = P.lvOp Z σ xi y' := by
  funext q
  simp only [lvOp]
  have hs := P.switch_readsIn (s := PairWire.isDP) (fun _ => rfl) (fun _ => rfl) (P.litOf xi) q
  generalize (P.litOf xi).slots q = sl at hs
  cases sl with
  | record w => rfl
  | label w v => exact ReadsIn.eval_eq hs h σ

theorem PhOut_congr (σ : P.Prev → Bool) {y y' : PairWire P → Bool}
    (h : ∀ w, w.isInner = false → y w = y' w) : P.PhOut σ y = P.PhOut σ y' := by
  have hp : ∀ a, y (.port a) = y' (.port a) := fun a => h _ rfl
  unfold PhOut
  rw [ReadsIn.eval_eq (P.labWrite_readsIn (s := fun w => !w.isInner) (fun _ => rfl) (fun _ => rfl))
    (fun w hw => h w (by simpa using hw)) σ]
  simp only [P.v1_congr σ _ hp]
  congr 2
  · refine Finset.prod_congr rfl fun i _ => ?_
    have e : (fun w => y (.outer1 i w)) = fun w => y' (.outer1 i w) := funext fun w => h _ rfl
    rw [e]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have e : (fun w => y (.outer2 i w)) = fun w => y' (.outer2 i w) := funext fun w => h _ rfl
    rw [e]

theorem PhIn_congr (Z : PairWire P → Bool) (σ : P.Prev → Bool) {y y' : PairWire P → Bool}
    (h : ∀ w, w.isOuter = false → y w = y' w) : P.PhIn Z σ y = P.PhIn Z σ y' := by
  unfold PhIn
  refine Finset.prod_congr rfl fun xi _ => ?_
  rw [P.lvOp_congr Z σ xi (y' := y') fun w hw => h w (by cases w <;> first | rfl |
    exact absurd hw Bool.false_ne_true)]
  have e : (fun w => y (P.kinWire xi w)) = fun w => y' (P.kinWire xi w) := funext fun w => h _ rfl
  rw [e]

/-! ## Reordering the branch -/

/-- The odd wires of the inner catalysts. -/
noncomputable def oddIn (w : PairWire P) : Bool := w.isInner && P.oddCat w

/-- The odd wires of the outer catalysts. -/
noncomputable def oddOut (w : PairWire P) : Bool := w.isOuter && P.oddCat w

theorem oddCat_split : P.oddCat = fun w => P.oddIn w || P.oddOut w := by
  funext w; cases w <;> simp [oddIn, oddOut, oddCat, PairWire.isInner, PairWire.isOuter]

theorem disj_inner_outer2 (s : PairWire P → Bool) (hs : ∀ w, s w = true → w.isInner = true) :
    Disjoint {w | s w = true} {w : PairWire P | ∃ i S j, w = PairWire.outer2 i (S, j)} := by
  refine Set.disjoint_left.2 fun w hw ⟨i, S, j, hj⟩ => ?_
  subst hj
  exact absurd (hs _ hw) Bool.false_ne_true

/-- **Reordering (G2).** All operators on the inner catalysts move right after
the inner swaps, before `U_Bell^†`; the phases split into `PhIn` and
`PhOut`. -/
theorem hCat_reorder (Z : PairWire P → Bool) (σ : P.Prev → Bool) (Θ : Ket (PairWire P)) :
    run [TerminalChain.boundary fun w : PairWire P => w.isOuter]
        (run [TerminalChain.boundary fun w : PairWire P => w.isInner]
          (diagOp (P.cZ Z) (phaseOp (eval (P.evalPrev σ P.dOrig)) (P.prep0 Θ)))) =
      run [TerminalChain.boundary fun w : PairWire P => w.isOuter] (diagOp (P.PhOut σ)
        (run [TerminalChain.boundary P.oddOut] (run P.bellConjInvProg
          (run [TerminalChain.boundary fun w : PairWire P => w.isInner] (diagOp (P.PhIn Z σ)
            (run [TerminalChain.boundary P.oddIn]
              (P.innerSwOp (run P.bellConjProg (P.outerSwOp Θ))))))))) := by
  have hprep : P.prep0 Θ = phaseOp (eval P.q0All) (run [TerminalChain.boundary P.oddCat]
      (run P.bellConjInvProg (P.innerSwOp (run P.bellConjProg (P.outerSwOp Θ))))) := rfl
  rw [hprep]
  have hph : ∀ ψ : Ket (PairWire P), diagOp (P.cZ Z) (phaseOp (eval (P.evalPrev σ P.dOrig))
      (phaseOp (eval P.q0All) ψ)) = diagOp (P.PhOut σ) (diagOp (P.PhIn Z σ) ψ) := by
    intro ψ
    funext x
    simp only [diagOp, phaseOp]
    rw [← mul_assoc, ← mul_assoc, phase_split]
    ring
  rw [hph, oddCat_split, boundary_union P.oddIn P.oddOut (fun w hw => by
    cases w <;> first | rfl | exact absurd hw (by simp [oddIn, PairWire.isInner]))]
  congr 1
  rw [boundary_diagOp_comm _ (P.PhOut σ) (fun x x' h => P.PhOut_congr σ h)]
  congr 1
  set U := P.innerSwOp (run P.bellConjProg (P.outerSwOp Θ))
  have hd1 := P.disj_inner_outer2 P.oddIn fun w hw => by
    cases w <;> first | rfl | exact absurd hw (by simp [oddIn, PairWire.isInner])
  have hd2 := P.disj_inner_outer2 (fun w => w.isInner) fun w hw => hw
  rw [run_swap (suppIn_boundary P.oddIn) P.suppIn_bellConjInv hd1]
  rw [← boundary_diagOp_comm P.oddOut (P.PhIn Z σ) (fun x x' h => P.PhIn_congr Z σ fun w hw =>
    h w (by simp [oddOut, hw]))]
  rw [run_swap (suppIn_boundary fun w : PairWire P => w.isInner) (suppIn_boundary P.oddOut)
    (by
      refine Set.disjoint_left.2 fun w hw hw' => ?_
      change w.isInner = true at hw
      change P.oddOut w = true at hw'
      cases w <;> first | exact absurd hw Bool.false_ne_true |
        exact absurd hw' (by simp [oddOut, PairWire.isOuter]))]
  rw [← run_diagOp_comm_of_suppIn P.suppIn_bellConjInv (P.PhIn Z σ) (fun x x' h =>
    P.PhIn_congr Z σ fun w hw => h w fun ⟨i, S, j, hj⟩ => by
      subst hj; exact absurd hw (by simp [PairWire.isOuter]))]
  rw [run_swap (suppIn_boundary fun w : PairWire P => w.isInner) P.suppIn_bellConjInv hd2]

end PairData

end DepthReduction.Manuscript.Pair
