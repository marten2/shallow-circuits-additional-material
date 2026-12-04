module

public import DepthReduction.Manuscript.MergePassAuxU

/-! # The core of one stage of the merge pass

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:general-merge`, `lem:pass-compose`(d)
`Manuscript.MergePassAux3`, items 5–6 of its plan).

* `stage_core`: on the decoded state (prepared state of pair `J` on its
  heads, the logical state at the live positions with the frame of the
  output word `z`), the Bell measurements, `D_combined(σ_z)` and `H_read` of
  pair `J` give `c_{τ|σ}` times `P_out(σ, τ)` of the old chain's pair
  `D_{2J+2} H_{Y_{2J+1}} D_{2J+1}`, read at the live positions after stage `J`;
* `handoff`: `H_{y2Set J}` then completes step `2J+1` of the old chain with
  the frame `frameAt (J+1) z`, up to a sign depending on the transcript.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

section Core

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

variable (V) in
/-- The decoded state before stage `J` at the output word `z`: the prepared
state of pair `J` on its heads, and the logical state `ψ` at the live
positions with the frame of `z`. -/
def chiDec (J : Fin (nPairs c)) (z : Wl c V → Bool) (ψ : Ket (c.Register ⊕ V)) : Ket (Wl c V) :=
  fun w => (pairData c J).prepared (fun r => w (headW ⟨J, r⟩)) *
    (frameAt V J.1 z).act ψ (fun b => w (live V J.1 b))

variable (c V) in
/-- `D_{2J+2} H_{Y_{2J+1}} D_{2J+1}` of the old chain. -/
def logMid (J : ℕ) (ψ : Ket (c.Register ⊕ V)) : Ket (c.Register ⊕ V) :=
  logPhase c V (2 * J + 1) (run [boundary (cutL c V (2 * J + 1))] (logPhase c V (2 * J) ψ))

theorem chiDec_eq (h : IsHD c) (J : Fin (nPairs c)) (z : Wl c V → Bool) (ψ : Ket (c.Register ⊕ V)) :
    chiDec V J z ψ = relabel (pairEquiv V J) ((pairData c J).attach
      (((pairData c J).frameIn (prevRec J J.2 z)).lift.act
        ((onE (pushF (logEmb h J) (frameAt V J.1 z))).act (pull (logEmb h J) ψ)))
      (pairData c J).prepared) := by
  funext w
  simp only [chiDec, relabel, PairData.attach, Function.comp_apply, pairEquiv_inl, pairEquiv_inr]
  rw [mul_comm]
  congr 1
  · rw [← pushF_in h J _ _ (fun a => frameAt_pairJ h J a z), ← pull_act (logEmb_injective h J)]
    simp only [pull]
    congr 1
    exact (comp_logEmb_data h J w).symm
  · congr 1
    funext r
    rw [pw_head J r.1 r.2]
    rfl

variable (V) in
/-- The coefficient `c_{τ|σ}` of `lem:general-merge` for pair `J` (chosen once
for every `σ`). -/
def gmCoef (h : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c)) (σ : (pairData c J).Prev → Bool) :
    ((pairData c J).Rec → Bool) → ℂ :=
  (gm_named (V := V) h hro J σ).choose

theorem gmCoef_lab (h : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c)) (σ : (pairData c J).Prev → Bool)
    (τ : (pairData c J).Rec → Bool) (hτ : gmCoef V h hro J σ τ ≠ 0) (a : (pairData c J).Y)
    (ha : (pairData c J).side a = .y0) :
    τ ((pairData c J).recLab ⟨a, ha⟩) = xor (τ ((pairData c J).recPort a)) (eval ((pairData c J).aIn a) σ) :=
  (gm_named (V := V) h hro J σ).choose_spec.2 τ hτ a ha

/-- **`lem:general-merge` in stage `J`** on the decoded state. -/
theorem stage_core (h : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c)) (z : Wl c V → Bool)
    (ψ : Ket (c.Register ⊕ V)) (w : Wl c V → Bool) :
    run [boundary (hReadSet (V := V) J)]
      (NativeBank.action (rename (pw (V := V) J)
        ((pairData c J).evalPrev (prevRec J J.2 z) (pairData c J).dComb))
        (run (bellPair c V J) (chiDec V J z ψ))) w =
      gmCoef V h hro J (prevRec J J.2 z) (recView J w) *
        (frOut h J (frameAt V J.1 z) (prevRec J J.2 z) (recView J w)).act
          (logMid c V J.1 ψ) (fun b => w (live V (J.1 + 1) b)) := by
  have hid := (gm_named (V := V) h hro J (prevRec J J.2 z)).choose_spec.1
  rw [chiDec_eq h J z ψ, hid]
  unfold gmCoef
  congr 1
  rw [logical_onE, logical_pull h hro J, pushF_out', ← pull_act (logEmb_injective h J)]
  simp only [pull]
  congr 1
  exact comp_logEmb_work h J w

end Core

/-! ## The hand-off -/

section HandOffStage

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem y2Set_pw (J : Fin (nPairs c)) (v : PairWire (pairData c J)) (hv : v.workY = none) :
    y2Set c V J (pw J v) = false := by
  rcases pw_cases (V := V) J v with ⟨a, ha⟩ | ⟨r, hr⟩
  · rw [ha]
    simp [y2Set, pw_old_inPair ha]
  · rw [hr]
    obtain ⟨K, ⟨u, hu⟩⟩ := r
    cases u with
    | work y =>
      simp only [headW, y2Set, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      intro hK
      cases hd : v.isData
      · rw [pw_head J v hd] at hr
        simp only [headW, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq] at hr
        obtain ⟨rfl, e⟩ := hr
        have e' := congrArg Subtype.val (eq_of_heq e)
        simp only at e'
        subst e'
        simp [PairWire.workY] at hv
      · cases v with
        | data a =>
          rw [pw_data] at hr
          rcases dataPosN_cases J.1 J.2 a with ⟨b, hb⟩ | ⟨r', hr'⟩
          · rw [hb] at hr; cases hr
          · rw [hr'] at hr
            simp only [symHead, headPos, wl, headW, Sum.inr.injEq, Sum.inl.injEq] at hr
            have h1 := (dataPosN_wire hr').1
            rw [hr] at h1
            simp at h1; omega
        | _ => simp [PairWire.isData, PairWire.dataY] at hd
    | _ => rfl

theorem freeOn_boundary {W : Type} [Fintype W] [DecidableEq W] (s T : W → Bool)
    (h : ∀ w, s w = true → T w = false) : FreeOn T (run [boundary s]) := by
  refine FreeOn.ofRun _ fun l hl g hg w hw => ?_
  simp only [List.mem_singleton] at hl
  subst hl
  simp only [boundary, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and] at hg
  obtain ⟨q, hq, rfl⟩ := hg
  simp only [Gate.support, Finset.mem_singleton] at hw
  subst hw
  exact h _ hq

/-- **The hand-off `H_{Y_{2J+2}}`**: at the output word `z`, `H_{y2Set J}`
completes step `2J+1` of the old chain and turns the frame after pair `J`
into `frameAt (J+1) z`, up to a sign depending on the transcript. -/
theorem handoff (h : IsHD c) (J : Fin (nPairs c)) (z : Wl c V → Bool) (C : (Wl c V → Bool) → ℂ)
    (hC : ∀ x x', (∀ w, y2Set c V J w = false → x w = x' w) → C x = C x') (Ω : Ket (c.Register ⊕ V)) :
    run [boundary (y2Set c V J)] (fun w => C w *
        (frOut h J (frameAt V J.1 z) (prevRec J J.2 z) (recView J w)).act Ω
          (fun b => w (live V (J.1 + 1) b))) z =
      C z * Slots.phase (dot (fun b => cutL c V (2 * J.1 + 2) b &&
          (frOut h J (frameAt V J.1 z) (prevRec J J.2 z) (recView J z)).x b)
          (frOut h J (frameAt V J.1 z) (prevRec J J.2 z) (recView J z)).z) *
        (frameAt V (J.1 + 1) z).act (run [boundary (cutL c V (2 * J.1 + 2))] Ω)
          (fun b => z (live V (J.1 + 1) b)) := by
  set Fz := frOut h J (frameAt V J.1 z) (prevRec J J.2 z) (recView J z) with hFz
  have hF : FreeOn (fun w => !y2Set c V J w) (run [boundary (y2Set c V J)]) :=
    freeOn_boundary _ _ fun w hw => by simp [hw]
  rw [LocOn.congr (LocOn.ofFreeOn hF) z (ψ' := fun w => C z * Fz.act Ω (fun b => w (live V (J.1 + 1) b)))]
  · have e : (fun w => C z * Fz.act Ω (fun b => w (live V (J.1 + 1) b))) =
        C z • pull (live V (J.1 + 1)) (Fz.act Ω) := by
      funext w; rfl
    rw [e, hF.smul, Pi.smul_apply, smul_eq_mul,
      pull_boundary (live_injective _) _ (y2Set_range h J), y2Set_live h J]
    simp only [pull]
    rw [Frame.boundary_frame', frOut_swap h J z, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rfl
  · intro x hx
    have hx' : ∀ w, y2Set c V J w = false → x w = z w := fun w hw => hx w (by simp [hw])
    rw [hC x z hx']
    have hr : recView J x = recView J z := by
      funext v
      exact hx' _ (y2Set_pw J v.1 v.2)
    rw [hr]

end HandOffStage

/-! ## Generic commutations -/

section Generic

variable {W : Type*} [DecidableEq W]

/-- An operator free on `T` commutes with a change of the `T`-wires computed
from the `T`-wires (`enc`). -/
theorem freeOn_comp {T : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O) (E : (W → Bool) → W → Bool)
    (hE1 : ∀ x w, T w = false → E x w = x w)
    (hE2 : ∀ x x', (∀ w, T w = true → x w = x' w) → ∀ w, T w = true → E x w = E x' w)
    (Ψ : Ket W) : O (fun x => Ψ (E x)) = fun y => O Ψ (E y) := by
  funext y
  have e1 : ∀ x, E (mergeOn T y x) = mergeOn T (E y) x := by
    intro x; funext w
    cases hw : T w
    · simp only [mergeOn, hw, Bool.false_eq_true, ite_false]
      rw [hE1 _ w hw]; simp [mergeOn, hw]
    · simp only [mergeOn, hw, ite_true]
      exact hE2 _ _ (fun w' hw' => by simp [mergeOn, hw']) w hw
  rw [h.loc, show (fun x => Ψ (E (mergeOn T y x))) = fun x => Ψ (mergeOn T (E y) x) from
    funext fun x => by rw [e1], h.loc Ψ (E y)]
  refine h.offT _ (fun x x' hx => ?_) _ _ fun w hw => hE1 y w hw
  congr 1; funext w; cases hw : T w <;> simp [mergeOn, hw, hx w]

end Generic

/-! ## The wires of the cut of stage `J` -/

section CutSets

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

variable (c V) in
/-- The terminal targets `t^{ret}_{J-1}` written in stage `J`. -/
def retSet (J : ℕ) : Wl c V → Bool
  | .inr (.inr (.inr (.inl x))) => decide (x.1.1 + 1 = J)
  | _ => false

variable (c V) in
/-- The `H_read` heads of pair `J` and all its copies. -/
def grpSet (J : ℕ) : Wl c V → Bool
  | .inr (.inl r) => decide (r.1.1 = J) && r.2.1.readSet
  | .inr (.inr (.inl u)) => decide (u.1.1.1 = J)
  | _ => false

theorem cutSet_split (J : ℕ) (w : Wl c V) : cutSet c V J w = (grpSet c V J w || retSet c V J w) := by
  rcases w with (a | v) | (r | u | x | q)
  · rfl
  · rfl
  · simp only [cutSet, mergeCut, grpSet, retSet, Bool.or_false]
    congr 1
    simp only [decide_eq_decide]; omega
  · simp only [cutSet, mergeCut, grpSet, retSet, Bool.or_false, decide_eq_decide]; omega
  · simp only [cutSet, mergeCut, grpSet, retSet, Bool.false_or, decide_eq_decide]; omega
  · rfl

theorem grp_ret_disj (J : ℕ) (w : Wl c V) : ¬ (grpSet c V J w = true ∧ retSet c V J w = true) := by
  rcases w with (a | v) | (r | u | x | q) <;> simp [grpSet, retSet]

theorem hReadSet_iff (J : Fin (nPairs c)) (w : Wl c V) :
    hReadSet (V := V) J w = true ↔
      ∃ r : (pairData c J).Res, r.1.readSet = true ∧ w = headW ⟨J, r⟩ := by
  by_cases hw : w ∈ Set.range (pw (V := V) J)
  · obtain ⟨v, rfl⟩ := hw
    have e : (pairEquiv V J).symm (pw J v) = .inl v := by
      rw [← pairEquiv_inl, Equiv.symm_apply_apply]
    simp only [hReadSet, e, Sum.elim_inl]
    constructor
    · intro hv
      have hd : v.isData = false := by cases v <;> first | rfl | simp [PairWire.readSet] at hv
      exact ⟨⟨v, hd⟩, hv, pw_head J v hd⟩
    · rintro ⟨r, hr, e2⟩
      have e3 : pw (V := V) J v = pw J r.1 := by rw [e2, pw_head J r.1 r.2]; rfl
      rw [pw_injective J e3]; exact hr
  · have e : (pairEquiv V J).symm w = .inr ⟨w, hw⟩ := by
      apply (pairEquiv V J).injective
      rw [Equiv.apply_symm_apply]; rfl
    simp only [hReadSet, e, Sum.elim_inr, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro r _ e2
    exact hw ⟨r.1, by rw [pw_head J r.1 r.2, e2]; rfl⟩

theorem hReadSet_grp (J : Fin (nPairs c)) (w : Wl c V) (hw : hReadSet (V := V) J w = true) :
    grpSet c V J w = true := by
  obtain ⟨r, hr, rfl⟩ := (hReadSet_iff J w).mp hw
  simp [grpSet, headW, hr]

end CutSets

/-! ## The encoded groups of pair `J` -/

section Groups

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

/-- The `H_read` wires of pair `J`, each with its copies. -/
abbrev Grp (J : Fin (nPairs c)) := {r : (pairData c J).Res // r.1.readSet = true}

/-- The number of copies of a group. -/
abbrev kG (J : Fin (nPairs c)) (g : Grp J) : ℕ := nCopies c ⟨J, g.1⟩

variable (V) in
/-- The wires of the groups: the head (`0`) and the copies (`j+1`). -/
def fam (J : Fin (nPairs c)) (x : Σ g : Grp J, Fin (kG J g + 1)) : Wl c V :=
  Fin.cases (headW ⟨J, x.1.1⟩) (fun j => copyW ⟨⟨J, x.1.1⟩, j⟩) x.2

@[simp] theorem fam_zero (J : Fin (nPairs c)) (g : Grp J) : fam V J ⟨g, 0⟩ = headW ⟨J, g.1⟩ := rfl

@[simp] theorem fam_succ (J : Fin (nPairs c)) (g : Grp J) (j : Fin (kG J g)) :
    fam V J ⟨g, j.succ⟩ = copyW ⟨⟨J, g.1⟩, j⟩ := rfl

theorem fam_injective (J : Fin (nPairs c)) : Function.Injective (fam V J) := by
  rintro ⟨g, i⟩ ⟨g', i'⟩ e
  cases i using Fin.cases <;> cases i' using Fin.cases
  · simp only [fam_zero, headW, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
    have : g = g' := Subtype.ext e
    subst this; rfl
  · simp [copyW, headW] at e
  · simp [copyW, headW] at e
  · rename_i j j'
    simp only [fam_succ, copyW, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    simp only [heq_eq_eq, true_and] at e1
    have : g = g' := Subtype.ext e1
    subst this
    simp only [heq_eq_eq] at e2
    have : j = j' := e2
    subst this; rfl

theorem fam_range (J : Fin (nPairs c)) (w : Wl c V) :
    grpSet c V J.1 w = true ↔ ∃ x, fam V J x = w := by
  constructor
  · intro hw
    rcases w with (a | v) | (r | u | x | q)
    · cases hw
    · cases hw
    · obtain ⟨K, r⟩ := r
      simp only [grpSet, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain rfl : K = J := Fin.ext hw.1
      exact ⟨⟨⟨r, hw.2⟩, 0⟩, rfl⟩
    · obtain ⟨⟨K, r⟩, j⟩ := u
      simp only [grpSet, decide_eq_true_eq] at hw
      obtain rfl : K = J := Fin.ext hw
      have hr : r.1.readSet = true := by
        cases e : r.1.readSet
        · have := nCopies_eq_zero_of_readSet (c := c) (w := ⟨K, r⟩) e
          exact absurd j.2 (by simp only [nCopies] at this; omega)
        · rfl
      exact ⟨⟨⟨r, hr⟩, j.succ⟩, rfl⟩
    · cases hw
    · cases hw
  · rintro ⟨⟨g, i⟩, rfl⟩
    cases i using Fin.cases
    · simp [grpSet, headW, g.2]
    · simp [grpSet, copyW]

theorem fam_heads (J : Fin (nPairs c)) (w : Wl c V) :
    hReadSet (V := V) J w = true ↔ ∃ g, fam V J ⟨g, 0⟩ = w := by
  rw [hReadSet_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩
  · rintro ⟨g, rfl⟩; exact ⟨g.1, g.2, rfl⟩

theorem sum_nCopies (J : Fin (nPairs c)) :
    ∑ r : (pairData c J).Res, nCopies c ⟨J, r⟩ = ∑ g : Grp J, kG J g := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun r : (pairData c J).Res => r.1.readSet = true)]
  have h2 : ∑ r : {r : (pairData c J).Res // ¬ r.1.readSet = true}, nCopies c ⟨J, r.1⟩ = 0 :=
    Finset.sum_eq_zero fun r _ => nCopies_eq_zero_of_readSet (c := c) (w := ⟨J, r.1⟩) (by simpa using r.2)
  rw [h2, add_zero]

/-- **The prepared state of pair `J` with its encoders** is `2^{-Σk/2}` times
the prepared state read at the heads, after the heads are replaced by the
parities of their groups. -/
theorem pairAmp_enc (J : Fin (nPairs c)) (w : Wl c V → Bool) :
    pairAmp J w = Slots.scale ^ (∑ g, kG J g) * (pairData c J).prepared (fun r =>
      mergeE (fun g => fam V J ⟨g, 0⟩) w (grpPar (kG J) (fam V J) w) (headW ⟨J, r⟩)) := by
  unfold pairAmp
  rw [sum_nCopies]
  refine congrArg (Slots.scale ^ (∑ g, kG J g) * ·) (congrArg (pairData c J).prepared ?_)
  funext r
  have hhd : Function.Injective (fun g : Grp J => fam V J ⟨g, 0⟩) := fun g g' e =>
    by have := fam_injective (V := V) J e; simp only [Sigma.mk.injEq] at this; exact this.1
  by_cases hr : r.1.readSet = true
  · have e1 : headW ⟨J, r⟩ = (fun g : Grp J => fam V J ⟨g, 0⟩) ⟨r, hr⟩ := rfl
    rw [e1, mergeE_e hhd]
    simp only [grpPar, copyWires, List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
      fam_zero, fam_succ]
    rfl
  · have hr' : r.1.readSet = false := by simpa using hr
    rw [mergeE_out _ _ _ _ (fun g e => hr (by
      have : g.1 = r := by
        simp only [fam_zero, headW, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
          true_and] at e
        exact e
      rw [← this]; exact g.2))]
    have h0 : nCopies c ⟨J, r⟩ = 0 := nCopies_eq_zero_of_readSet hr'
    have e2 : copyWires (c := c) ⟨J, r⟩ = [headPos ⟨J, r⟩] := by
      simp only [copyWires, List.cons.injEq, true_and, List.map_eq_nil_iff]
      simp only [nCopies] at h0
      rw [h0]; rfl
    rw [e2]
    simp only [List.map_cons, List.map_nil, Junction.parity, List.foldr_cons, List.foldr_nil,
      Bool.xor_false]
    rfl

end Groups

/-! ## The encoding of the heads -/

section Enc

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

variable (V) in
/-- The heads of the groups of pair `J` replaced by the parities of their
groups. -/
def encW (J : Fin (nPairs c)) (x : Wl c V → Bool) : Wl c V → Bool :=
  mergeE (fun g : Grp J => fam V J ⟨g, 0⟩) x (grpPar (kG J) (fam V J) x)

theorem hd_injective (J : Fin (nPairs c)) : Function.Injective (fun g : Grp J => fam V J ⟨g, 0⟩) :=
  fun g g' e => by
    have := fam_injective (V := V) J e; simp only [Sigma.mk.injEq] at this; exact this.1

theorem grpPar_eq (J : Fin (nPairs c)) (x : Wl c V → Bool) (g : Grp J) :
    grpPar (kG J) (fam V J) x g = Junction.parity ((copyWires (c := c) ⟨J, g.1⟩).map fun p => x (wl p)) := by
  simp only [grpPar, copyWires, List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
    fam_zero, fam_succ]
  rfl

theorem encW_head (J : Fin (nPairs c)) (x : Wl c V → Bool) (g : Grp J) :
    encW V J x (headW ⟨J, g.1⟩) = Junction.parity ((copyWires (c := c) ⟨J, g.1⟩).map fun p => x (wl p)) := by
  rw [← grpPar_eq]
  exact mergeE_e (hd_injective J) x _ g

theorem encW_out (J : Fin (nPairs c)) (x : Wl c V → Bool) (w : Wl c V)
    (hw : ∀ g : Grp J, headW ⟨J, g.1⟩ ≠ w) : encW V J x w = x w :=
  mergeE_out _ x _ w hw

theorem encW_off (J : Fin (nPairs c)) (x : Wl c V → Bool) (w : Wl c V) (hw : grpSet c V J.1 w = false) :
    encW V J x w = x w :=
  encW_out J x w fun g e => by
    have : grpSet c V J.1 w = true := (fam_range J w).mpr ⟨⟨g, 0⟩, e⟩
    rw [hw] at this; cases this

theorem encW_on (J : Fin (nPairs c)) (x x' : Wl c V → Bool)
    (hx : ∀ w, grpSet c V J.1 w = true → x w = x' w) (w : Wl c V) (hw : grpSet c V J.1 w = true) :
    encW V J x w = encW V J x' w := by
  by_cases hh : ∃ g : Grp J, headW ⟨J, g.1⟩ = w
  · obtain ⟨g, rfl⟩ := hh
    show mergeE (fun g : Grp J => fam V J ⟨g, 0⟩) x (grpPar (kG J) (fam V J) x) (fam V J ⟨g, 0⟩) =
      mergeE (fun g : Grp J => fam V J ⟨g, 0⟩) x' (grpPar (kG J) (fam V J) x') (fam V J ⟨g, 0⟩)
    rw [mergeE_e (hd_injective J) x _ g, mergeE_e (hd_injective J) x' _ g]
    unfold grpPar
    congr 2
    funext i
    exact hx _ ((fam_range J _).mpr ⟨_, rfl⟩)
  · push Not at hh
    rw [encW_out J x w hh, encW_out J x' w hh]
    exact hx w hw

/-- `D_combined^{(J)}` reads the wires of pair `J` through `ownView`: the
copied wires as the parities of their copies, i.e. the encoded heads. -/
theorem ownView_encW (J : Fin (nPairs c)) (x : Wl c V → Bool) (w : PairWire (pairData c J)) :
    ownView J (symEval (x ∘ wl)) w = encW V J x (pw J w) := by
  unfold ownView
  by_cases hc : w.isData = false ∧ isCopied w = true
  · simp only [ownSym, dite_eq_left hc]
    rw [symEval_all, pw_head J w hc.1]
    have := encW_head J x ⟨⟨w, hc.1⟩, readSet_of_isCopied hc.2⟩
    exact this.symm
  · simp only [ownSym, dite_eq_right hc]
    have e1 : symEval (x ∘ wl) (pairPos c J w) = x (pw J w) := by
      unfold symEval pw pairPosP
      rcases pairPos_cases J w with ⟨b, hb⟩ | ⟨r, hr⟩
      · rw [hb]; simp only [toPos, eval_lit]; rfl
      · rw [hr]; simp only [toPos, eval_lit]; rfl
    rw [e1]
    by_cases hh : ∃ g : Grp J, headW ⟨J, g.1⟩ = pw (V := V) J w
    · obtain ⟨g, hg⟩ := hh
      have hw : w = g.1.1 := by
        have : pw (V := V) J g.1.1 = pw J w := by rw [← hg, pw_head J g.1.1 g.1.2]; rfl
        exact (pw_injective J this).symm
      subst hw
      rw [← hg, encW_head]
      have hnc : isCopied g.1.1 = false := by
        cases e : isCopied g.1.1
        · rfl
        · exact absurd ⟨g.1.2, e⟩ hc
      have h0 : nCopies c ⟨J, g.1⟩ = 0 := nCopies_eq_zero hnc
      have e2 : copyWires (c := c) ⟨J, g.1⟩ = [headPos ⟨J, g.1⟩] := by
        simp only [copyWires, List.cons.injEq, true_and, List.map_eq_nil_iff]
        simp only [nCopies] at h0
        rw [h0]; rfl
      rw [e2]
      simp only [List.map_cons, List.map_nil, Junction.parity, List.foldr_cons, List.foldr_nil,
        Bool.xor_false]
      rfl
    · push Not at hh
      rw [encW_out J x _ hh]

end Enc

/-! ## Merged block `J` on the slice of the output word -/

section Slice

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

variable (V) in
/-- The phase of the retired-frame writer of pair `J-1` with its frame
components read off the output word `z`. -/
def retPh (J : Fin (nPairs c)) (z x : Wl c V → Bool) : ℂ :=
  if hJ : J.1 = 0 then 1 else
    ∏ x' : {x : Ret × ActiveY c (J.1 - 1) // retActive c (J.1 - 1) x.1 x.2 = true},
      Slots.phase (retF (⟨J.1 - 1, by omega⟩ : Fin (nPairs c)) x' z && x (retW ⟨⟨J.1 - 1, by omega⟩, x'⟩))

theorem prev_agree (K : ℕ) (hK : K + 1 < nPairs c) (x z : Wl c V → Bool)
    (hxz : ∀ w, Processed (K + 1) w → x w = z w) (q : PairWire (pairData c K)) (hq : q.workY = none) :
    pairView (⟨K, by omega⟩ : Fin (nPairs c)) (symEval (x ∘ wl)) q =
      (pairData c K).recEval (recView (⟨K, by omega⟩ : Fin (nPairs c)) z) q := by
  have e1 : pairView (⟨K, by omega⟩ : Fin (nPairs c)) (symEval (x ∘ wl)) q = x (pw ⟨K, by omega⟩ q) := by
    unfold pairView symEval pw pairPosP
    rcases pairPos_cases (⟨K, by omega⟩ : Fin (nPairs c)) q with ⟨b, hb⟩ | ⟨r, hr⟩
    · rw [hb]; simp only [toPos, eval_lit]; rfl
    · rw [hr]; simp only [toPos, eval_lit]; rfl
  rw [e1]
  refine (hxz _ (processed_recView (K := ⟨K, by omega⟩) (by simp) ⟨q, hq⟩)).trans ?_
  exact (recEval_recView (V := V) (⟨K, by omega⟩ : Fin (nPairs c)) z q hq).symm

theorem aIn_vars (K : ℕ) (a : ActiveY c (K + 1)) (t : List (PairWire (pairData c K)))
    (ht : t ∈ (pairData c (K + 1)).aIn a) (q : PairWire (pairData c K)) (hq : q ∈ t) :
    q.workY = none := by
  rw [pairData_aIn_succ] at ht
  split_ifs at ht with h2
  · rcases List.mem_append.mp ht with ht | ht
    · simp only [lit, List.mem_singleton] at ht
      subst ht
      simp only [List.mem_singleton] at hq
      subst hq; rfl
    · exact noWork_m2At _ t ht q hq
  · cases ht

theorem eval_blockPoly (J : Fin (nPairs c)) (x : Wl c V → Bool) :
    eval (blockPoly c V J) x = eval (symBank c J) (symEval (x ∘ wl)) := by
  unfold blockPoly
  rw [eval_rename, List.getD_eq_getElem?_getD, mergeBanks_getElem, symBanks_getElem_lt c J.2]
  exact eval_mergeBank _ _

/-- **Merged block `J` on the slice of `z`**: `D_combined(σ_z)` on the encoded
heads, times the retired-frame writer with `f^{ret}` read off `z`. -/
theorem blockPoly_slice (J : Fin (nPairs c)) (z x : Wl c V → Bool)
    (hxz : ∀ w, Processed J.1 w → x w = z w) (hC : J.1 ≠ 0 → CopiesOK (J.1 - 1) z) :
    Slots.phase (eval (blockPoly c V J) x) =
      Slots.phase (eval ((pairData c J).evalPrev (prevRec J J.2 z) (pairData c J).dComb)
        (fun w => encW V J x (pw J w))) * retPh V J z x := by
  have hCx : J.1 ≠ 0 → RecvAgree (symEval (x ∘ wl)) (J.1 - 1) := by
    intro hJ
    apply recvAgree_of_copiesAgree
    intro w hw k
    have hJ' : w.1.1 < J.1 := by omega
    have hcp : isCopied w.2.1 = true := by
      cases e : isCopied w.2.1
      · have := nCopies_eq_zero (c := c) (w := w) e
        exact absurd k.2 (by simp only [nCopies] at this; omega)
      · rfl
    have hnw : w.2.1.workY = none := by
      obtain ⟨K, ⟨v, hv⟩⟩ := w
      cases v <;> first | rfl | simp [isCopied] at hcp
    simp only [Function.comp_apply]
    rw [show wl (copyAt w k) = copyW (V := V) ⟨w, k⟩ from rfl, show wl (headPos w) = headW (V := V) w from rfl,
      hxz _ (processed_copy ⟨w, k⟩ hJ'), hC hJ ⟨w, k⟩ hw]
    have hp := processed_recView (V := V) (K := w.1) hJ' ⟨w.2.1, hnw⟩
    rw [pw_head w.1 w.2.1 w.2.2] at hp
    exact (hxz _ hp).symm
  rw [eval_blockPoly, eval_symBank, phase_xor]
  congr 1
  · rw [eval_dCombSym J hCx, show ownView J (symEval (x ∘ wl)) = fun w => encW V J x (pw J w) from
      funext (ownView_encW J x)]
    congr 1
    apply eval_evalPrev_congr
    obtain ⟨j, hj⟩ := J
    cases j with
    | zero => intro a t ht q; exact q.elim
    | succ K =>
      intro a t ht q hq
      exact prev_agree K hj x z hxz q (aIn_vars K a t ht q hq)
  · unfold retPh
    split_ifs with hJ
    · simp [Slots.phase]
    · rw [phase_retWriter]
      refine Finset.prod_congr rfl fun x' _ => ?_
      congr 1
      have : eval (retFrame c ⟨J.1 - 1, by omega⟩ x') (symEval (x ∘ wl)) =
          retF (⟨J.1 - 1, by omega⟩ : Fin (nPairs c)) x' z := by
        show retF _ x' x = _
        apply retF_congr
        intro p hp
        apply hxz
        have := posRd_processed (V := V) (j := J.1 - 1) (by omega) hp
        rwa [show J.1 - 1 + 1 = J.1 by omega] at this
      rw [this]
      simp only [symEval, toPos, eval_lit]
      rfl

end Slice

/-! ## Which gates of stage `J` touch which wires -/

section Free

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem dataPos_not_grp (J : Fin (nPairs c)) (a : ActiveY c J) :
    grpSet c V J.1 (wl (dataPos J a)) = false ∧ retSet c V J.1 (wl (dataPos J a)) = false := by
  unfold dataPos
  rcases dataPosN_cases J.1 J.2 a with ⟨b, hb⟩ | ⟨r, hr⟩
  · rw [hb]; exact ⟨rfl, rfl⟩
  · rw [hr]
    obtain ⟨K, y, rfl, -⟩ := dataPosN_wire_val hr
    have h1 := (dataPosN_wire hr).1
    refine ⟨?_, rfl⟩
    simp only [symHead, headPos, wl, grpSet, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; simp at h1; omega

theorem portPos_not_grp (J : Fin (nPairs c)) (a : ActiveY c J) :
    grpSet c V J.1 (wl (portPos J a)) = false ∧ retSet c V J.1 (wl (portPos J a)) = false := by
  simp [portPos, headPos, wl, grpSet, retSet, PairWire.readSet]

/-- The Bell measurements of pair `J` touch neither its `H_read` heads, nor
copies, nor terminal targets. -/
theorem bell_freeOn (J : Fin (nPairs c)) :
    FreeOn (fun w => grpSet c V J.1 w || retSet c V J.1 w) (run (bellPair c V J)) := by
  refine FreeOn.ofRun _ fun l hl g hg w hw => ?_
  obtain ⟨a, ha⟩ := touches_bell c V ⟨l, hl, g, hg, hw⟩
  rcases ha with rfl | rfl
  · simp [(dataPos_not_grp J a).1, (dataPos_not_grp J a).2]
  · simp [(portPos_not_grp J a).1, (portPos_not_grp J a).2]

theorem y2Set_not (J : Fin (nPairs c)) (w : Wl c V) (hw : y2Set c V J.1 w = true) :
    grpSet c V J.1 w = false ∧ retSet c V J.1 w = false := by
  rcases w with (a | v) | (⟨K, ⟨u, hu⟩⟩ | u | x | q)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · cases u with
    | work y => simp [grpSet, retSet, PairWire.readSet]
    | _ => cases hw
  · cases hw
  · cases hw
  · cases hw

end Free

/-! ## The tail of stage `J`: cut and hand-off -/

section Tail

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

/-- `f` does not read the wires `T`. -/
def NoRead {W α : Type*} (T : W → Bool) (f : (W → Bool) → α) : Prop :=
  ∀ x x', (∀ w, T w = false → x w = x' w) → f x = f x'

theorem noRead_freeOn {W : Type*} [DecidableEq W] {T : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O)
    {ψ : Ket W} (hψ : NoRead T ψ) : NoRead T (O ψ) :=
  fun x x' hx => (h.offT ψ hψ x x' hx).symm

theorem noRead_mono {W α : Type*} {T T' : W → Bool} (hT : ∀ w, T w = true → T' w = true) {f : (W → Bool) → α}
    (hf : NoRead T' f) : NoRead T f :=
  fun x x' hx => hf x x' fun w hw => hx w (by
    cases e : T w
    · rfl
    · rw [hT w e] at hw; cases hw)

theorem chiDec_noRead (J : Fin (nPairs c)) (z : Wl c V → Bool) (Λ : Ket (c.Register ⊕ V)) :
    NoRead (fun w => (grpSet c V J.1 w && !hReadSet (V := V) J w) || retSet c V J.1 w) (chiDec V J z Λ) := by
  intro x x' hx
  unfold chiDec
  congr 1
  · congr 1; funext r
    apply hx
    show (grpSet c V J.1 (headW ⟨J, r⟩) && !hReadSet J (headW ⟨J, r⟩) ||
      retSet c V J.1 (headW ⟨J, r⟩)) = false
    cases e : grpSet c V J.1 (headW ⟨J, r⟩)
    · rfl
    · have e' := e
      simp only [headW, grpSet, decide_true, Bool.true_and] at e'
      have hR : hReadSet (V := V) J (headW ⟨J, r⟩) = true := (hReadSet_iff J _).mpr ⟨r, e', rfl⟩
      simp only [hR, Bool.not_true, Bool.and_false, Bool.false_or]
      rfl
  · congr 1; funext b
    apply hx
    rcases b with a | v
    · rcases live_val (V := V) J.1 a with e | ⟨K, y, -, -, e⟩ <;> rw [e]
      · rfl
      · simp [grpSet, retSet, headW, PairWire.readSet]
    · rw [live_inr]; rfl

variable (V) in
/-- The indicator that every copy of pair `J` agrees with its head. -/
def copInd (J : Fin (nPairs c)) (y : Wl c V → Bool) : ℂ :=
  ∏ g : Grp J, ∏ i : Fin (kG J g + 1), if y (fam V J ⟨g, i⟩) = y (fam V J ⟨g, 0⟩) then 1 else 0

variable (V) in
/-- The indicator that the terminal targets of pair `J-1` hold the frame
components read off `z`. -/
def retInd (J : Fin (nPairs c)) (z : Wl c V → Bool) : ℂ :=
  if hJ : J.1 = 0 then 1 else
    ∏ x' : {x : Ret × ActiveY c (J.1 - 1) // retActive c (J.1 - 1) x.1 x.2 = true},
      if z (retW ⟨⟨J.1 - 1, by omega⟩, x'⟩) = retF (⟨J.1 - 1, by omega⟩ : Fin (nPairs c)) x' z then 1 else 0

/-- The `|+⟩` amplitudes of the terminal targets of pair `J-1`. -/
def retScale (J : ℕ) : ℂ := ∏ x : RetT c, if x.1.1 + 1 = J then Slots.scale else 1

theorem retScale_succ {K : ℕ} (hK' : K < nPairs c) :
    retScale (c := c) (K + 1) =
      ∏ _x : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true}, Slots.scale := by
  unfold retScale
  rw [Fintype.prod_sigma, Finset.prod_eq_single (⟨K, hK'⟩ : Fin (nPairs c))]
  · exact Finset.prod_congr rfl fun x _ => ite_eq_left rfl
  · intro J _ hJ
    refine Finset.prod_eq_one fun x _ => ite_eq_right ?_
    have : J.1 ≠ K := fun e => hJ (Fin.ext e)
    show ¬ (J.1 + 1 = K + 1)
    omega
  · simp

theorem retScale_zero : retScale (c := c) 0 = 1 :=
  Finset.prod_eq_one fun x _ => ite_eq_right (by omega)

theorem copInd_noRead (J : Fin (nPairs c)) : NoRead (fun w => !grpSet c V J.1 w) (copInd V J) := by
  intro x x' hx
  have h1 : ∀ i, x (fam V J i) = x' (fam V J i) := fun i =>
    hx _ (by simp [(fam_range J _).mpr ⟨i, rfl⟩])
  unfold copInd
  simp only [h1]

theorem retPh_noRead (J : Fin (nPairs c)) (z : Wl c V → Bool) :
    NoRead (fun w => !retSet c V J.1 w) (retPh V J z) := by
  intro x x' hx
  unfold retPh
  split_ifs with hJ
  · rfl
  · refine Finset.prod_congr rfl fun x'' _ => ?_
    rw [hx _ (by simp [retSet, retW]; omega)]

/-- **The tail of stage `J`**: `H_{cutSet}` (copy collapse and terminal
targets) and `H_{y2Set}` on the encoded state after `D_J`. -/
theorem stage_tail (J : Fin (nPairs c)) (z : Wl c V → Bool) (X : Ket (Wl c V))
    (hXc : NoRead (fun w => grpSet c V J.1 w && !hReadSet (V := V) J w) X)
    (hXr : NoRead (retSet c V J.1) X) (C : ℂ) :
    run [boundary (y2Set c V J)] (run [boundary (cutSet c V J)] (fun x => retPh V J z x *
        (retScale (c := c) J.1 * (C * (Slots.scale ^ (∑ g, kG J g) * X (encW V J x)))))) z =
      retInd V J z * (C * (copInd V J z *
        run [boundary (y2Set c V J)] (run [boundary (hReadSet (V := V) J)] X) z)) := by
  -- split the cut
  have hcut : ∀ φ : Ket (Wl c V), run [boundary (cutSet c V J)] φ =
      run [boundary (retSet c V J.1)] (run [boundary (grpSet c V J.1)] φ) := by
    intro φ
    rw [boundary_or _ _ (grp_ret_disj J.1)]
    congr 3
    funext w; exact cutSet_split J.1 w
  rw [hcut]
  -- copy collapse under the terminal-target phase
  have hgr : FreeOn (retSet c V J.1) (run [boundary (grpSet c V J.1)]) :=
    freeOn_boundary _ _ fun w hw => by
      cases e : retSet c V J.1 w
      · rfl
      · exact absurd ⟨hw, e⟩ (grp_ret_disj J.1 w)
  have e1 : (fun x => retPh V J z x * (retScale (c := c) J.1 * (C * (Slots.scale ^ (∑ g, kG J g) *
      X (encW V J x))))) = fun x => (retPh V J z x * (retScale (c := c) J.1 * C)) *
        (Slots.scale ^ (∑ g, kG J g) * X (encW V J x)) := by
    funext x; ring
  rw [e1, freeOn_mul hgr _ (fun x x' hx => by
    rw [retPh_noRead J z x x' fun w hw => hx w (by simpa using hw)])]
  have hcc : ∀ y, run [boundary (grpSet c V J.1)]
      (fun x => Slots.scale ^ (∑ g, kG J g) * X (encW V J x)) y =
        copInd V J y * run [boundary (hReadSet (V := V) J)] X y := by
    intro y
    refine copy_collapse (kG J) (fam V J) (fam_injective J) _ (fam_range J) _ (fam_heads J) X ?_ y
    intro x x' hx
    apply hXc
    intro w hw
    apply hx
    rintro g i rfl
    have h1 : grpSet c V J.1 (fam V J ⟨g, i.succ⟩) = true := (fam_range J _).mpr ⟨_, rfl⟩
    have h2 : hReadSet (V := V) J (fam V J ⟨g, i.succ⟩) = false := by
      cases e : hReadSet (V := V) J (fam V J ⟨g, i.succ⟩)
      · rfl
      · obtain ⟨r, -, e'⟩ := (hReadSet_iff J _).mp e
        simp [copyW, headW] at e'
    have h3 : (grpSet c V J.1 (fam V J ⟨g, i.succ⟩) &&
        !hReadSet (V := V) J (fam V J ⟨g, i.succ⟩)) = false := hw
    rw [h1, h2] at h3; cases h3
  simp only [hcc]
  -- the hand-off commutes with the terminal targets and the copies
  rw [H_comm c V (fun w hw => (y2Set_not J w hw).2)]
  have hyr : FreeOn (retSet c V J.1) (run [boundary (y2Set c V J)]) :=
    freeOn_boundary _ _ fun w hw => (y2Set_not J w hw).2
  have hyg : FreeOn (grpSet c V J.1) (run [boundary (y2Set c V J)]) :=
    freeOn_boundary _ _ fun w hw => (y2Set_not J w hw).1
  have e2 : (fun y => retPh V J z y * (retScale (c := c) J.1 * C) *
      (copInd V J y * run [boundary (hReadSet (V := V) J)] X y)) =
        fun y => (retPh V J z y * (retScale (c := c) J.1 * C)) *
          (copInd V J y * run [boundary (hReadSet (V := V) J)] X y) := rfl
  rw [freeOn_mul hyr _ (fun x x' hx => by
    rw [retPh_noRead J z x x' fun w hw => hx w (by simpa using hw)])]
  rw [freeOn_mul hyg _ (fun x x' hx => copInd_noRead J x x' fun w hw => hx w (by simpa using hw))]
  -- the terminal targets
  set HH := run [boundary (y2Set c V J)] (run [boundary (hReadSet (V := V) J)] X) with hHH
  have hHr : NoRead (retSet c V J.1) HH := by
    refine noRead_freeOn hyr (noRead_freeOn (freeOn_boundary _ _ fun w hw => ?_) hXr)
    cases e : retSet c V J.1 w
    · rfl
    · exact absurd ⟨hReadSet_grp J w hw, e⟩ (grp_ret_disj J.1 w)
  by_cases hJ : J.1 = 0
  · have hr : ∀ w, retSet c V J.1 w = false := by
      intro w
      rcases w with (a | v) | (r | u | x | q)
      · rfl
      · rfl
      · rfl
      · rfl
      · simp only [retSet, decide_eq_false_iff_not]; omega
      · rfl
    rw [run_boundary_none _ hr]
    simp only [retPh, retInd, hJ, dite_true, retScale_zero]
    ring
  · let Kf : Fin (nPairs c) := ⟨J.1 - 1, by omega⟩
    let t : {x : Ret × ActiveY c (J.1 - 1) // retActive c (J.1 - 1) x.1 x.2 = true} → Wl c V :=
      fun x' => retW ⟨Kf, x'⟩
    have ht : Function.Injective t := by
      intro x x' e
      simp only [t, retW, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
      exact e
    have hs : ∀ w, retSet c V J.1 w = true → ∃ i, t i = w := by
      intro w hw
      rcases w with (a | v) | (r | u | ⟨J', x''⟩ | q)
      · cases hw
      · cases hw
      · cases hw
      · cases hw
      · simp only [retSet, decide_eq_true_eq] at hw
        obtain rfl : J' = Kf := Fin.ext (by simp only [Kf]; omega)
        exact ⟨x'', rfl⟩
      · cases hw
    have hst : ∀ i, retSet c V J.1 (t i) = true := fun i => by
      simp only [t, retW, retSet, decide_eq_true_eq, Kf]; omega
    have hA : ∀ x x', (∀ w, (∀ j, t j ≠ w) → x w = x' w) →
        C * (copInd V J x * HH x) = C * (copInd V J x' * HH x') := by
      intro x x' hx
      have hx' : ∀ w, retSet c V J.1 w = false → x w = x' w := fun w hw => hx w fun j e => by
        rw [← e, hst j] at hw; cases hw
      rw [copInd_noRead J x x' fun w hw => hx' w (by
          cases e : retSet c V J.1 w
          · rfl
          · exact absurd ⟨by simpa using hw, e⟩ (grp_ret_disj J.1 w)),
        hHr x x' hx']
    have hRS : retScale (c := c) J.1 =
        ∏ _x : {x : Ret × ActiveY c (J.1 - 1) // retActive c (J.1 - 1) x.1 x.2 = true}, Slots.scale := by
      have := retScale_succ (c := c) (K := J.1 - 1) (by omega)
      rwa [show J.1 - 1 + 1 = J.1 by omega] at this
    have hform : ∀ y, retPh V J z y * (retScale (c := c) J.1 * C) * (copInd V J y * HH y) =
        (∏ i, (Slots.scale * Slots.phase (retF Kf i z && y (t i)))) *
          (C * (copInd V J y * HH y)) := by
      intro y
      rw [Finset.prod_mul_distrib, hRS]
      simp only [retPh, dite_eq_right hJ]
      ring
    rw [boundary_sweep]
    simp only [hform]
    rw [write_fam t ht _ hs hst (fun i _ => retF Kf i z) (fun _ _ _ _ => rfl) _ hA z]
    simp only [retInd, dite_eq_right hJ]
    ring

end Tail

/-! ## The transcript wires are untouched by stage `J` -/

section Untouched

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem pw_head_index {K : Fin (nPairs c)} {v : PairWire (pairData c K)} {r : PairRes c}
    (hv : pw (V := V) K v = headW r) : r.1.1 ≤ K.1 := by
  cases hd : v.isData
  · rw [pw_head K v hd] at hv
    simp only [headW, Sum.inr.injEq, Sum.inl.injEq] at hv
    subst hv; exact le_rfl
  · cases v with
    | data a =>
      rw [pw_data] at hv
      rcases dataPosN_cases K.1 K.2 a with ⟨b, hb⟩ | ⟨r', hr'⟩
      · rw [hb] at hv; cases hv
      · rw [hr'] at hv
        simp only [symHead, headPos, wl, headW, Sum.inr.injEq, Sum.inl.injEq] at hv
        subst hv
        have := (dataPosN_wire hr').1
        omega
    | _ => simp [PairWire.isData, PairWire.dataY] at hd

theorem processed_not_grp {J : Fin (nPairs c)} {w : Wl c V} (hw : Processed J.1 w) :
    grpSet c V J.1 w = false ∧ retSet c V J.1 w = false := by
  obtain ⟨K, hK, hKn, h⟩ := processed_iff.mp hw
  rcases h with ⟨v, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨x, hx, rfl⟩
  · rcases pw_cases (V := V) ⟨K, hKn⟩ v.1 with ⟨a, ha⟩ | ⟨r, hr⟩
    · rw [ha]; exact ⟨rfl, rfl⟩
    · rw [hr]
      have := pw_head_index hr
      refine ⟨?_, rfl⟩
      simp only [headW, grpSet, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; simp at this; omega
  · have : u.1.1.1 = K := by rw [hu]
    refine ⟨?_, rfl⟩
    simp only [copyW, grpSet, decide_eq_false_iff_not]; omega
  · have : x.1.1 + 1 = K := hx
    refine ⟨rfl, ?_⟩
    simp only [retW, retSet, decide_eq_false_iff_not]; omega

theorem processed_not_y2 (h : IsHD c) {J : Fin (nPairs c)} {w : Wl c V} (hw : Processed J.1 w) :
    y2Set c V J.1 w = false := by
  cases e : y2Set c V J.1 w
  · rfl
  · exfalso
    obtain ⟨K, hK, hKn, hp⟩ := processed_iff.mp hw
    rcases w with (a | v) | (⟨K', ⟨u, hu⟩⟩ | u | x | q)
    · simp only [y2Set, Bool.and_eq_true, Bool.not_eq_true'] at e
      rcases hp with ⟨v, hv⟩ | ⟨u, -, hu⟩ | ⟨x, -, hx⟩
      · have := pw_old_inPair hv.symm
        rw [rightOnly_none h e.1 e.2 K (by omega)] at this; cases this
      · cases hu
      · cases hx
    · cases e
    · cases u with
      | work y =>
        simp only [y2Set, Bool.and_eq_true, decide_eq_true_eq] at e
        rcases hp with ⟨v, hv⟩ | ⟨u, -, hu⟩ | ⟨x, -, hx⟩
        · have := pw_head_index (r := ⟨K', ⟨.work y, hu⟩⟩) hv.symm
          simp at this; omega
        · cases hu
        · cases hx
      | _ => cases e
    · cases e
    · cases e
    · cases e

theorem pw_ne_head_work (K : Fin (nPairs c)) (v : PairWire (pairData c K)) (hv : v.workY = none)
    (y : ActiveY c K) : pw (V := V) K v ≠ headW ⟨K, ⟨PairWire.work (P := pairData c K) y, rfl⟩⟩ := by
  intro e
  cases hd : v.isData
  · rw [pw_head K v hd] at e
    simp only [headW, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
    have e' := congrArg Subtype.val e
    simp only at e'
    subst e'; simp [PairWire.workY] at hv
  · cases v with
    | data a =>
      rw [pw_data] at e
      rcases dataPosN_cases K.1 K.2 a with ⟨b, hb⟩ | ⟨r', hr'⟩
      · rw [hb] at e; cases e
      · rw [hr'] at e
        simp only [symHead, headPos, wl, headW, Sum.inr.injEq, Sum.inl.injEq] at e
        have h1 := (dataPosN_wire hr').1
        rw [e] at h1; simp at h1
    | _ => simp [PairWire.isData, PairWire.dataY] at hd

theorem bell_not_processed (h : IsHD c) (J : Fin (nPairs c)) (a : ActiveY c J) :
    ¬ Processed (V := V) J.1 (wl (dataPos J a)) ∧ ¬ Processed (V := V) J.1 (wl (portPos J a)) := by
  constructor
  · intro hp
    obtain ⟨K, hK, hKn, hw⟩ := processed_iff.mp hp
    rcases hw with ⟨v, hv⟩ | ⟨u, -, hu⟩ | ⟨x, -, hx⟩
    · unfold dataPos at hv
      rcases dataPosN_cases J.1 J.2 a with ⟨b, hb⟩ | ⟨r, hr⟩
      · rw [hb] at hv
        have h1 := pw_old_inPair hv.symm
        obtain ⟨e1, e2⟩ := dataPosN_old hb
        subst e1
        obtain ⟨-, ht⟩ := inPair_adj h h1 a.2 hK
        rw [ht] at e2; cases e2
      · rw [hr] at hv
        obtain ⟨J', y, rfl, -⟩ := dataPosN_wire_val hr
        have h1 := (dataPosN_wire hr).1
        have h2 := pw_head_index (r := ⟨J', ⟨.work y, rfl⟩⟩) hv.symm
        simp at h1 h2
        obtain rfl : (⟨K, hKn⟩ : Fin (nPairs c)) = J' := Fin.ext (by simp; omega)
        exact pw_ne_head_work _ v.1 v.2 y hv.symm
    · unfold dataPos at hu
      rcases dataPosN_cases J.1 J.2 a with ⟨b, hb⟩ | ⟨r, hr⟩
      · rw [hb] at hu; cases hu
      · rw [hr] at hu; cases hu
    · unfold dataPos at hx
      rcases dataPosN_cases J.1 J.2 a with ⟨b, hb⟩ | ⟨r, hr⟩
      · rw [hb] at hx; cases hx
      · rw [hr] at hx; cases hx
  · intro hp
    obtain ⟨K, hK, hKn, hw⟩ := processed_iff.mp hp
    rcases hw with ⟨v, hv⟩ | ⟨u, -, hu⟩ | ⟨x, -, hx⟩
    · have := pw_head_index (r := ⟨J, ⟨.port a, rfl⟩⟩) hv.symm
      simp at this; omega
    · cases hu
    · cases hx

end Untouched

/-! ## The front of stage `J` -/

section Front

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem live_not_grp (J : Fin (nPairs c)) (b : c.Register ⊕ V) :
    grpSet c V J.1 (live V J.1 b) = false := by
  rcases b with a | v
  · rcases live_val (V := V) J.1 a with e | ⟨K, y, -, -, e⟩ <;> rw [e]
    · rfl
    · simp [grpSet, headW, PairWire.readSet]
  · rw [live_inr]; rfl

/-- **The front of stage `J`** at the output word `z`: on the slice of `z`,
the frame is `frameAt J z`, `D_J` is `D_comb(σ_z)` on the encoded heads
times the retired-frame writer with `f^{ret}` off `z`, and the encoded state
commutes with the Bell measurements. -/
theorem stage_front (h : IsHD c) (J : Fin (nPairs c)) (z : Wl c V → Bool) (Λ : Ket (c.Register ⊕ V))
    (hC : J.1 ≠ 0 → CopiesOK (J.1 - 1) z) :
    run [boundary (y2Set c V J)] (run [boundary (cutSet c V J)]
      (NativeBank.action (blockPoly c V J) (run (bellPair c V J)
        (fun w => pairAmp J w * (retScale (c := c) J.1 *
          (frameAt V J.1 w).act Λ (fun b => w (live V J.1 b))))))) z =
    run [boundary (y2Set c V J)] (run [boundary (cutSet c V J)] (fun x => retPh V J z x *
      (retScale (c := c) J.1 * (1 * (Slots.scale ^ (∑ g, kG J g) *
        NativeBank.action (rename (pw (V := V) J)
          ((pairData c J).evalPrev (prevRec J J.2 z) (pairData c J).dComb))
          (run (bellPair c V J) (chiDec V J z Λ)) (encW V J x)))))) z := by
  classical
  let P : Wl c V → Bool := fun w => decide (Processed J.1 w)
  have hHH : FreeOn P (fun φ => run [boundary (y2Set c V J)] (run [boundary (cutSet c V J)] φ)) :=
    FreeOn.comp (freeOn_boundary _ _ fun w hw => by
        simp only [P, decide_eq_false_iff_not]
        intro hp; rw [processed_not_y2 h hp] at hw; cases hw)
      (freeOn_boundary _ _ fun w hw => by
        simp only [P, decide_eq_false_iff_not]
        intro hp
        rw [cutSet_split, (processed_not_grp hp).1, (processed_not_grp hp).2] at hw; cases hw)
  refine LocOn.congr (LocOn.ofFreeOn hHH) z fun x hx => ?_
  have hxz : ∀ w, Processed J.1 w → x w = z w := fun w hw => hx w (by simp [P, hw])
  have hBP : FreeOn P (run (bellPair c V J)) := by
    refine FreeOn.ofRun _ fun l hl g hg w hw => ?_
    obtain ⟨a, ha⟩ := touches_bell c V ⟨l, hl, g, hg, hw⟩
    simp only [P, decide_eq_false_iff_not]
    rcases ha with rfl | rfl
    · exact (bell_not_processed h J a).1
    · exact (bell_not_processed h J a).2
  set χ := chiDec V J z Λ with hχ
  have hψ : run (bellPair c V J) (fun w => pairAmp J w * (retScale (c := c) J.1 *
      (frameAt V J.1 w).act Λ (fun b => w (live V J.1 b)))) x =
      run (bellPair c V J) ((retScale (c := c) J.1 * Slots.scale ^ (∑ g, kG J g)) •
        fun w => χ (encW V J w)) x := by
    refine LocOn.congr (LocOn.ofFreeOn hBP) x fun y hy => ?_
    have hyz : ∀ w, Processed J.1 w → y w = z w := fun w hw =>
      (hy w (by simp [P, hw])).trans (hxz w hw)
    rw [frameAt_congr hyz, pairAmp_enc]
    simp only [Pi.smul_apply, smul_eq_mul, hχ, chiDec]
    have e : (fun b => y (live V J.1 b)) = fun b => encW V J y (live V J.1 b) :=
      funext fun b => (encW_off J y _ (live_not_grp J b)).symm
    rw [← e]
    unfold encW
    ring
  have hB2 : run (bellPair c V J) ((retScale (c := c) J.1 * Slots.scale ^ (∑ g, kG J g)) •
      fun w => χ (encW V J w)) = (retScale (c := c) J.1 * Slots.scale ^ (∑ g, kG J g)) •
        fun y => run (bellPair c V J) χ (encW V J y) := by
    rw [(bell_freeOn (V := V) J).smul, freeOn_comp ((bell_freeOn J).mono fun w hw => by simp [hw])
      (encW V J) (fun x w hw => encW_off J x w hw) (fun x x' hx w hw => encW_on J x x' hx w hw) χ]
  show Slots.phase (eval (blockPoly c V J) x) * _ = _
  rw [hψ, hB2, blockPoly_slice J z x hxz hC]
  simp only [Pi.smul_apply, smul_eq_mul, NativeBank.action, eval_rename, Function.comp_def]
  ring

end Front

/-! ## One stage at an output word -/

section StageFormula

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem pw_not_copy_ret (J : Fin (nPairs c)) (v : PairWire (pairData c J)) :
    (grpSet c V J.1 (pw J v) && !hReadSet (V := V) J (pw J v)) = false ∧
      retSet c V J.1 (pw J v) = false := by
  rcases pw_cases (V := V) J v with ⟨a, ha⟩ | ⟨r, hr⟩
  · rw [ha]; exact ⟨rfl, rfl⟩
  · refine ⟨?_, by rw [hr]; rfl⟩
    cases e : grpSet c V J.1 (pw J v)
    · rfl
    · rw [hr] at e ⊢
      obtain ⟨K, r⟩ := r
      simp only [headW, grpSet, Bool.and_eq_true, decide_eq_true_eq] at e
      obtain rfl : K = J := Fin.ext e.1
      have : hReadSet (V := V) K (headW ⟨K, r⟩) = true := (hReadSet_iff K _).mpr ⟨r, e.2, rfl⟩
      rw [this]; rfl

theorem Xc_noRead (J : Fin (nPairs c)) (z : Wl c V → Bool) (Λ : Ket (c.Register ⊕ V))
    (T : Wl c V → Bool) (hT : ∀ w, T w = true → (grpSet c V J.1 w && !hReadSet (V := V) J w) = true ∨
      retSet c V J.1 w = true) :
    NoRead T (NativeBank.action (rename (pw (V := V) J)
      ((pairData c J).evalPrev (prevRec J J.2 z) (pairData c J).dComb))
      (run (bellPair c V J) (chiDec V J z Λ))) := by
  intro x x' hx
  simp only [NativeBank.action, eval_rename]
  have e1 : x ∘ pw J = x' ∘ pw J := by
    funext v
    apply hx
    cases e : T (pw J v)
    · rfl
    · rcases hT _ e with h1 | h1
      · rw [(pw_not_copy_ret J v).1] at h1; cases h1
      · rw [(pw_not_copy_ret J v).2] at h1; cases h1
  rw [e1]
  congr 1
  refine noRead_freeOn ((bell_freeOn J).mono fun w hw => ?_)
    (noRead_mono (fun w hw => ?_) (chiDec_noRead J z Λ)) x x' hx
  · rcases hT w hw with h1 | h1
    · simp only [Bool.and_eq_true] at h1; simp [h1.1]
    · simp [h1]
  · rcases hT w hw with h1 | h1
    · simp [h1]
    · simp [h1]

/-- **Stage `J` at the output word `z`** on the pending state of pair `J`
(frame read off the input word): the terminal-target and copy indicators,
the coefficient of `lem:general-merge`, the sign of the hand-off, and the
frame `frameAt (J+1) z` on the old chain's steps `2J`, `2J+1`. -/
theorem stage_formula (h : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c)) (z : Wl c V → Bool)
    (hC : J.1 ≠ 0 → CopiesOK (J.1 - 1) z) (Λ : Ket (c.Register ⊕ V)) :
        stageOp c V J (fun w => pairAmp J w * (retScale (c := c) J.1 *
          (frameAt V J.1 w).act Λ (fun b => w (live V J.1 b)))) z =
        retInd V J z * (copInd V J z * (gmCoef V h hro J (prevRec J J.2 z) (recView J z) *
          Slots.phase (dot (fun b => cutL c V (2 * J.1 + 2) b &&
            (frOut h J (frameAt V J.1 z) (prevRec J J.2 z) (recView J z)).x b)
            (frOut h J (frameAt V J.1 z) (prevRec J J.2 z) (recView J z)).z) *
          (frameAt V (J.1 + 1) z).act (run [boundary (cutL c V (2 * J.1 + 2))] (logMid c V J.1 Λ))
            (fun b => z (live V (J.1 + 1) b)))) := by
  unfold stageOp
  rw [stage_front h J z Λ hC]
  rw [stage_tail J z _ (Xc_noRead J z Λ _ fun w hw => Or.inl hw)
    (Xc_noRead J z Λ _ fun w hw => Or.inr hw)]
  have e1 : run [boundary (hReadSet (V := V) J)] (NativeBank.action (rename (pw (V := V) J)
      ((pairData c J).evalPrev (prevRec J J.2 z) (pairData c J).dComb))
      (run (bellPair c V J) (chiDec V J z Λ))) = fun w => gmCoef V h hro J (prevRec J J.2 z) (recView J w) *
        (frOut h J (frameAt V J.1 z) (prevRec J J.2 z) (recView J w)).act (logMid c V J.1 Λ)
          (fun b => w (live V (J.1 + 1) b)) := funext fun w => stage_core h hro J z Λ w
  rw [e1, handoff h J z (fun w => gmCoef V h hro J (prevRec J J.2 z) (recView J w)) (fun x x' hx => by
    congr 1; funext v; exact hx _ (y2Set_pw J v.1 v.2))]
  ring

end StageFormula

/-! ## Factoring the untouched amplitude out of a stage -/

section Factor

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

open Classical in
variable (V) in
/-- The wires touched by stage `J`. -/
noncomputable def touchJ (J : Fin (nPairs c)) (w : Wl c V) : Bool :=
  grpSet c V J.1 w || retSet c V J.1 w || y2Set c V J.1 w ||
    decide (∃ a, w = wl (dataPos J a) ∨ w = wl (portPos J a))

theorem stageOp_mul (J : Fin (nPairs c)) (A : (Wl c V → Bool) → ℂ)
    (hA : ∀ x x', (∀ w, touchJ V J w = false → x w = x' w) → A x = A x') (ψ : Ket (Wl c V)) :
    stageOp c V J (fun w => A w * ψ w) = fun z => A z * stageOp c V J ψ z := by
  have hA' : ∀ x x', (∀ w, (!touchJ V J w) = true → x w = x' w) → A x = A x' :=
    fun x x' hx => hA x x' fun w hw => hx w (by simp [hw])
  have hb : FreeOn (fun w => !touchJ V J w) (run (bellPair c V J)) := by
    refine FreeOn.ofRun _ fun l hl g hg w hw => ?_
    obtain ⟨a, ha⟩ := touches_bell c V ⟨l, hl, g, hg, hw⟩
    simp only [touchJ, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨a, ha⟩
  have hc : FreeOn (fun w => !touchJ V J w) (run [boundary (cutSet c V J)]) :=
    freeOn_boundary _ _ fun w hw => by
      rw [cutSet_split] at hw
      simp only [touchJ, Bool.not_eq_eq_eq_not, Bool.not_false]
      simp only [Bool.or_eq_true] at hw ⊢
      tauto
  have hy : FreeOn (fun w => !touchJ V J w) (run [boundary (y2Set c V J)]) :=
    freeOn_boundary _ _ fun w hw => by
      simp only [touchJ, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.or_eq_true]
      tauto
  unfold stageOp
  rw [freeOn_mul hb A hA']
  have hD : NativeBank.action (blockPoly c V J) (fun w => A w * run (bellPair c V J) ψ w) =
      fun w => A w * NativeBank.action (blockPoly c V J) (run (bellPair c V J) ψ) w := by
    funext w; simp only [NativeBank.action]; ring
  rw [hD, freeOn_mul hc A hA', freeOn_mul hy A hA']

theorem processed_not_touch (h : IsHD c) (J : Fin (nPairs c)) {w : Wl c V} (hw : Processed J.1 w) :
    touchJ V J w = false := by
  simp only [touchJ, (processed_not_grp hw).1, (processed_not_grp hw).2, processed_not_y2 h hw,
    Bool.false_or, decide_eq_false_iff_not, not_exists, not_or]
  intro a
  constructor
  · rintro rfl; exact (bell_not_processed h J a).1 hw
  · rintro rfl; exact (bell_not_processed h J a).2 hw

theorem later_not_touch (J : Fin (nPairs c)) {K : Fin (nPairs c)} (hK : J.1 + 1 ≤ K.1)
    (r : (pairData c K).Res) (p : Pos c) (hp : p ∈ copyWires (c := c) ⟨K, r⟩) :
    touchJ V J (wl p) = false := by
  simp only [copyWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hp
  rcases hp with rfl | ⟨k, rfl⟩
  · simp only [touchJ, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_or]
    refine ⟨⟨⟨?_, rfl⟩, ?_⟩, fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
    · simp only [wl, headPos, grpSet, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
    · obtain ⟨v, hv⟩ := r
      cases v with
      | work y => simp only [wl, headPos, y2Set, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
      | _ => rfl
    · unfold dataPos at e
      rcases dataPosN_cases J.1 J.2 a with ⟨b, hb⟩ | ⟨r', hr'⟩
      · rw [hb] at e; cases e
      · rw [hr'] at e
        simp only [wl, headPos, symHead, Sum.inr.injEq, Sum.inl.injEq] at e
        have := (dataPosN_wire hr').1
        rw [← e] at this; simp at this; omega
    · simp only [wl, headPos, portPos, Sum.inr.injEq, Sum.inl.injEq] at e
      have := congrArg (fun q : PairRes c => q.1.1) e
      simp at this; omega
  · simp only [touchJ, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_or]
    refine ⟨⟨⟨?_, rfl⟩, rfl⟩, fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
    · simp only [wl, copyAt, grpSet, decide_eq_false_iff_not]; omega
    · unfold dataPos at e
      rcases dataPosN_cases J.1 J.2 a with ⟨b, hb⟩ | ⟨r', hr'⟩
      · rw [hb] at e; cases e
      · rw [hr'] at e; cases e
    · cases e

theorem pend_noRead (J : Fin (nPairs c)) (x x' : Wl c V → Bool)
    (hx : ∀ w, touchJ V J w = false → x w = x' w) : pend (J.1 + 1) x = pend (J.1 + 1) x' := by
  have hpa : ∀ K : Fin (nPairs c), J.1 + 1 ≤ K.1 → pairAmp K x = pairAmp K x' := by
    intro K hK
    unfold pairAmp
    have e : (fun r : (pairData c K).Res =>
        Junction.parity ((copyWires (c := c) ⟨K, r⟩).map fun p => x (wl p))) =
        (fun r => Junction.parity ((copyWires (c := c) ⟨K, r⟩).map fun p => x' (wl p))) :=
      funext fun r => by rw [List.map_congr_left fun p hp => hx _ (later_not_touch J hK r p hp)]
    rw [e]
  have h1 : ∀ K : Fin (nPairs c), (if J.1 + 1 ≤ K.1 then pairAmp K x else 1) =
      (if J.1 + 1 ≤ K.1 then pairAmp K x' else 1) := fun K => by
    split_ifs with hK
    · exact hpa K hK
    · rfl
  have h3 : ∀ q, x (scrW q) = x' (scrW q) := by
    intro q
    apply hx
    simp only [touchJ, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_or]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
    · unfold dataPos at e
      rcases dataPosN_cases J.1 J.2 a with ⟨b, hb⟩ | ⟨r', hr'⟩
      · rw [hb] at e; cases e
      · rw [hr'] at e; cases e
    · cases e
  unfold pend
  rw [Finset.prod_congr rfl fun K _ => h1 K]
  simp only [h3]

end Factor

/-! ## The new coefficient -/

section NewCoef

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem retInd_reads (J : Fin (nPairs c)) (z z' : Wl c V → Bool)
    (hz : ∀ w, Processed (J.1 + 1) w → z w = z' w) : retInd V J z = retInd V J z' := by
  unfold retInd
  split_ifs with hJ
  · rfl
  · refine Finset.prod_congr rfl fun x' _ => ?_
    have e1 : z (retW ⟨⟨J.1 - 1, by omega⟩, x'⟩) = z' (retW ⟨⟨J.1 - 1, by omega⟩, x'⟩) :=
      hz _ (processed_ret _ (by simp; omega) (by simp; omega))
    have e2 : retF (⟨J.1 - 1, by omega⟩ : Fin (nPairs c)) x' z = retF ⟨J.1 - 1, by omega⟩ x' z' := by
      apply retF_congr
      intro p hp
      apply hz
      have := posRd_processed (V := V) (j := J.1 - 1) (by omega) hp
      exact processed_mono (by omega) this
    rw [e1, e2]

theorem head_processed (J : Fin (nPairs c)) (g : Grp J) :
    Processed (V := V) (J.1 + 1) (headW ⟨J, g.1⟩) := by
  have hnw : g.1.1.workY = none := by
    obtain ⟨⟨v, hv⟩, hr⟩ := g
    cases v <;> first | rfl | simp [PairWire.readSet] at hr
  have := processed_recView (V := V) (K := J) (J := J.1 + 1) (by omega) ⟨g.1.1, hnw⟩
  rw [pw_head J g.1.1 g.1.2] at this
  exact this

theorem copInd_reads (J : Fin (nPairs c)) (z z' : Wl c V → Bool)
    (hz : ∀ w, Processed (J.1 + 1) w → z w = z' w) : copInd V J z = copInd V J z' := by
  have hf : ∀ i, z (fam V J i) = z' (fam V J i) := by
    rintro ⟨g, i⟩
    cases i using Fin.cases
    · exact hz _ (head_processed J g)
    · exact hz _ (processed_copy _ (by simp))
  unfold copInd
  simp only [hf]

theorem copInd_ok (J : Fin (nPairs c)) (z : Wl c V → Bool) (h : copInd V J z ≠ 0) : CopiesOK J.1 z := by
  rintro ⟨⟨K, r⟩, k⟩ hK
  obtain rfl : K = J := Fin.ext hK
  have hr : r.1.readSet = true := by
    cases e : r.1.readSet
    · have := nCopies_eq_zero_of_readSet (c := c) (w := ⟨K, r⟩) e
      exact absurd k.2 (by simp only [nCopies] at this; omega)
    · rfl
  by_contra hne
  apply h
  unfold copInd
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨r, hr⟩) ?_
  exact Finset.prod_eq_zero (Finset.mem_univ k.succ) (ite_eq_right hne)

theorem retInd_ok (J : Fin (nPairs c)) (z : Wl c V → Bool) (h : retInd V J z ≠ 0) (hJ : 0 < J.1)
    (hC : CopiesOK (J.1 - 1) z) : RetOK (⟨J.1 - 1, by omega⟩ : Fin (nPairs c)) z := by
  intro x
  unfold retInd at h
  rw [dite_eq_right (by omega)] at h
  have hx : z (retW ⟨⟨J.1 - 1, by omega⟩, x⟩) = retF (⟨J.1 - 1, by omega⟩ : Fin (nPairs c)) x z := by
    by_contra hne
    exact h (Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hne))
  rw [hx, retF_eq _ hC]

theorem lab_ok (h : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c)) (z : Wl c V → Bool)
    (hc : gmCoef V h hro J (prevRec J J.2 z) (recView J z) ≠ 0) : LabOK J z := by
  intro a ha
  exact gmCoef_lab h hro J _ _ hc a ha

end NewCoef

end

end DepthReduction.Manuscript.Merge
