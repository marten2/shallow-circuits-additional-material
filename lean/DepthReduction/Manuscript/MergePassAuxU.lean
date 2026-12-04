module

public import DepthReduction.Manuscript.MergePassAuxT

/-! # The logical wires of one stage of the merge pass

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:general-merge`, `lem:pass-compose`(d)
`Manuscript.MergePassAux3`).

The logical register `old ⊕ spectators` embeds into the register
`Y ⊕ E` of `lem:general-merge` for pair `J` (`logEmb`): a wire of pair `J`
is its logical wire `a ∈ Y`, every other wire sits at its live position in
the reference `E`. Reading the named register at the measured positions of
pair `J` (resp. at its output work wires) through `logEmb` is reading it at
the live positions before (resp. after) stage `J`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

section LogEmb

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem live_val (J : ℕ) (a : c.Register) :
    live V J (.inl a) = .inl (.inl a) ∨
      ∃ (K : Fin (nPairs c)) (y : ActiveY c K), y.1 = a ∧ K.1 < J ∧
        live V J (.inl a) = headW ⟨K, ⟨PairWire.work (P := pairData c K) y, rfl⟩⟩ := by
  induction J with
  | zero => exact Or.inl rfl
  | succ J ih =>
    simp only [live]
    split
    · next hh => exact Or.inr ⟨⟨J, hh.1⟩, ⟨a, hh.2⟩, rfl, by simp, rfl⟩
    · rcases ih with e | ⟨K, y, hy, hK, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨K, y, hy, by omega, e⟩

theorem live_injective (J : ℕ) : Function.Injective (live (c := c) V J) := by
  intro b b' e
  rcases b with a | v <;> rcases b' with a' | v'
  · rcases live_val (V := V) J a with h1 | ⟨K, y, hy, -, h1⟩ <;>
      rcases live_val (V := V) J a' with h2 | ⟨K', y', hy', -, h2⟩ <;> rw [h1, h2] at e
    · simp only [Sum.inl.injEq] at e; rw [e]
    · cases e
    · cases e
    · simp only [headW, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have e' := congrArg Subtype.val (eq_of_heq e)
      simp only [PairWire.work.injEq] at e'
      rw [← hy, ← hy', e']
  · rw [live_inr] at e
    rcases live_val (V := V) J a with h1 | ⟨K, y, hy, -, h1⟩ <;> rw [h1] at e <;> cases e
  · rw [live_inr] at e
    rcases live_val (V := V) J a' with h1 | ⟨K, y, hy, -, h1⟩ <;> rw [h1] at e <;> cases e
  · rw [live_inr, live_inr] at e
    simp only [Sum.inl.injEq, Sum.inr.injEq] at e
    rw [e]

/-- A live position of a wire not in pair `J` is not a position of pair `J`. -/
theorem live_not_pw (_h : IsHD c) (J : Fin (nPairs c)) (b : c.Register ⊕ V)
    (hb : ∀ a, b = .inl a → inPair c J a.1 = false) : live V J.1 b ∉ Set.range (pw (V := V) J) := by
  rintro ⟨w, hw⟩
  rcases b with a | v
  · have ha := hb a rfl
    rcases live_val (V := V) J.1 a with h1 | ⟨K, y, hy, hK, h1⟩
    · rw [h1] at hw
      have := pw_old_inPair hw
      rw [ha] at this; cases this
    · rw [h1] at hw
      cases hd : w.isData
      · rw [pw_head J w hd] at hw
        simp only [headW, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq] at hw
        have := congrArg Fin.val hw.1
        omega
      · cases w with
        | data a' =>
          rw [pw_data] at hw
          rcases dataPosN_cases J.1 J.2 a' with ⟨b', hb'⟩ | ⟨r, hr⟩
          · rw [hb'] at hw; cases hw
          · rw [hr] at hw
            simp only [symHead, headPos, wl, headW, Sum.inr.injEq, Sum.inl.injEq] at hw
            obtain ⟨J', y', e1, e2⟩ := dataPosN_wire_val hr
            subst e1
            simp only [Sigma.mk.injEq] at hw
            obtain ⟨rfl, e⟩ := hw
            have e' := congrArg Subtype.val (eq_of_heq e)
            simp only [PairWire.work.injEq] at e'
            have : a'.1 = a := by rw [← e2, e', hy]
            rw [← this, a'.2] at ha; cases ha
        | _ => simp [PairWire.isData, PairWire.dataY] at hd
  · rw [live_inr] at hw
    rcases pw_cases (V := V) J w with ⟨a, ha⟩ | ⟨r, hr⟩
    · rw [ha] at hw; cases hw
    · rw [hr] at hw; cases hw

/-- **The logical wires in the register of `lem:general-merge`** for pair `J`:
a wire of pair `J` is its logical wire, every other wire its live position in
the reference. -/
def logEmb (h : IsHD c) (J : Fin (nPairs c)) : c.Register ⊕ V → (pairData c J).Y ⊕ PE V J
  | .inl a => if ha : inPair c J a.1 = true then .inl ⟨a, ha⟩ else
      .inr ⟨live V J.1 (.inl a), live_not_pw h J _ fun a' e => by
        simp only [Sum.inl.injEq] at e; subst e; simpa using ha⟩
  | .inr v => .inr ⟨live V J.1 (.inr v), live_not_pw h J _ fun a' e => by cases e⟩

theorem logEmb_pair (h : IsHD c) (J : Fin (nPairs c)) (a : ActiveY c J) :
    logEmb (V := V) h J (.inl a.1) = .inl a := by
  simp only [logEmb, dite_eq_left a.2]

theorem logEmb_other (h : IsHD c) (J : Fin (nPairs c)) (b : c.Register ⊕ V)
    (hb : ∀ a, b = .inl a → inPair c J a.1 = false) :
    ∃ hq, logEmb (V := V) h J b = .inr ⟨live V J.1 b, hq⟩ := by
  rcases b with a | v
  · have ha : ¬ inPair c J a.1 = true := by rw [hb a rfl]; simp
    refine ⟨live_not_pw h J _ hb, ?_⟩
    simp only [logEmb, dite_eq_right ha]
  · exact ⟨_, rfl⟩

theorem logEmb_cases (h : IsHD c) (J : Fin (nPairs c)) (b : c.Register ⊕ V) :
    (∃ a : ActiveY c J, b = .inl a.1 ∧ logEmb (V := V) h J b = .inl a) ∨
      ((∀ a, b = .inl a → inPair c J a.1 = false) ∧
        ∃ hq, logEmb (V := V) h J b = .inr ⟨live V J.1 b, hq⟩) := by
  by_cases hb : ∃ a, b = .inl a ∧ inPair c J a.1 = true
  · obtain ⟨a, rfl, ha⟩ := hb
    exact Or.inl ⟨⟨a, ha⟩, rfl, logEmb_pair h J ⟨a, ha⟩⟩
  · have hb' : ∀ a, b = .inl a → inPair c J a.1 = false := fun a e => by
      cases e' : inPair c J a.1
      · rfl
      · exact absurd ⟨a, e, e'⟩ hb
    exact Or.inr ⟨hb', logEmb_other h J b hb'⟩

theorem logEmb_injective (h : IsHD c) (J : Fin (nPairs c)) :
    Function.Injective (logEmb (V := V) h J) := by
  intro b b' e
  rcases logEmb_cases (V := V) h J b with ⟨a, rfl, h1⟩ | ⟨hb, hq, h1⟩ <;>
    rcases logEmb_cases (V := V) h J b' with ⟨a', rfl, h2⟩ | ⟨hb', hq', h2⟩ <;> rw [h1, h2] at e
  · simp only [Sum.inl.injEq] at e; rw [e]
  · cases e
  · cases e
  · simp only [Sum.inr.injEq, Subtype.mk.injEq] at e
    exact live_injective J.1 e

/-- Reading the named register at the measured positions of pair `J` and the
reference, through `logEmb`, is reading it at the live positions before
stage `J`. -/
theorem comp_logEmb_data (h : IsHD c) (J : Fin (nPairs c)) (w : Wl c V → Bool) :
    (Sum.elim (fun a => w (pw J (.data a))) (fun q => w q.1)) ∘ logEmb (V := V) h J =
      w ∘ live V J.1 := by
  funext b
  rcases logEmb_cases (V := V) h J b with ⟨a, rfl, h1⟩ | ⟨hb, hq, h1⟩
  · simp only [Function.comp_apply, h1, Sum.elim_inl, live_pairJ h J a]
  · simp only [Function.comp_apply, h1, Sum.elim_inr]

/-- Reading the named register at the output work wires of pair `J` and the
reference, through `logEmb`, is reading it at the live positions after
stage `J`. -/
theorem comp_logEmb_work (h : IsHD c) (J : Fin (nPairs c)) (w : Wl c V → Bool) :
    (Sum.elim (fun a => w (pw J (.work a))) (fun q => w q.1)) ∘ logEmb (V := V) h J =
      w ∘ live V (J.1 + 1) := by
  funext b
  rcases logEmb_cases (V := V) h J b with ⟨a, rfl, h1⟩ | ⟨hb, hq, h1⟩
  · simp only [Function.comp_apply, h1, Sum.elim_inl]
    simp only [live, dite_eq_left (show J.1 < nPairs c ∧ inPair c J a.1.1 = true from ⟨J.2, a.2⟩)]
    rw [pw_head J (.work a) rfl]
    rfl
  · simp only [Function.comp_apply, h1, Sum.elim_inr]
    rcases b with a | v
    · simp only [live, dite_eq_right (show ¬ (J.1 < nPairs c ∧ inPair c J a.1 = true) by
        rw [hb a rfl]; simp)]
    · rfl

end LogEmb

/-! ## The logical pair of `lem:general-merge` is the old chain's pair -/

section LogicalPair

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

variable (c V) in
/-- The phase `D_{i+1}` of the old chain on the old register. -/
def logPhase (i : ℕ) (ψ : Ket (c.Register ⊕ V)) : Ket (c.Register ⊕ V) :=
  fun y => Slots.phase (eval (bankAt c i) (extOld c V y)) * ψ y

theorem logOp_eq (i : ℕ) (ψ : Ket (c.Register ⊕ V)) :
    logOp c V i ψ = run [boundary (cutL c V (i + 1))] (logPhase c V i ψ) := rfl

theorem eval_pairBank_pull (h : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c)) (i : ℕ)
    (hi : i = 2 * J.1 ∨ i = 2 * J.1 + 1) (y : (pairData c J).Y ⊕ PE V J → Bool) :
    eval (pairBank c J i) (y ∘ Sum.inl) = eval (bankAt c i) (extOld c V (y ∘ logEmb h J)) := by
  have hmap : (pairBank c J i).map (List.map fun a => a.1.1) = bankAt c i := by
    rcases hi with rfl | rfl
    · exact pairData_D1 h hro J
    · exact pairData_D2 h hro J
  rw [← hmap, ← rename, eval_rename]
  congr 1
  funext a
  simp only [Function.comp_apply, extOld, dite_eq_left a.1.2]
  rw [show (⟨a.1.1, a.1.2⟩ : c.Register) = a.1 from rfl, logEmb_pair h J a]

theorem action_pull (h : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c)) (i : ℕ)
    (hi : i = 2 * J.1 ∨ i = 2 * J.1 + 1) (ψ : Ket (c.Register ⊕ V)) :
    NativeBank.action (rename Sum.inl (pairBank c J i)) (pull (logEmb (V := V) h J) ψ) =
      pull (logEmb h J) (logPhase c V i ψ) := by
  funext y
  simp only [NativeBank.action, pull, logPhase, eval_rename, eval_pairBank_pull h hro J i hi]

theorem cut_comp_logEmb (h : IsHD c) (J : Fin (nPairs c)) :
    (Sum.elim (fun a => decide ((pairData c J).side a = .y1)) fun _ => false) ∘ logEmb (V := V) h J =
      cutL c V (2 * J.1 + 1) := by
  funext b
  rcases logEmb_cases (V := V) h J b with ⟨a, rfl, h1⟩ | ⟨hb, hq, h1⟩
  · simp only [Function.comp_apply, h1, Sum.elim_inl, cutL]
    show decide (ySide c J a = .y1) = _
    by_cases hc : c.cut (2 * J.1 + 1) a.1.1 = true
    · have h0 : c.cut (2 * J.1) a.1.1 = false := by
        cases e : c.cut (2 * J.1) a.1.1
        · rfl
        · have := h.unique _ _ _ e hc; omega
      rw [hc]; simp [ySide_y1, h0, hc]
    · have hc' : c.cut (2 * J.1 + 1) a.1.1 = false := by simpa using hc
      rw [hc']; simp [ySide_y1, hc']
  · simp only [Function.comp_apply, h1, Sum.elim_inr]
    rcases b with a | v
    · simp only [cutL]
      cases e : c.cut (2 * J.1 + 1) a.1
      · rfl
      · have : inPair c J a.1 = true := by simp [inPair, e]
        rw [hb a rfl] at this; cases this
    · rfl

/-- **The logical pair** `D_2 H_{Y_1} D_1` of `lem:general-merge` on
`Y ⊕ E`, read through `logEmb`, is `D_{2J+2} H_{Y_{2J+1}} D_{2J+1}` of the
old chain. -/
theorem logical_pull (h : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c)) (ψ : Ket (c.Register ⊕ V)) :
    (pairData c J).logical (pull (logEmb (V := V) h J) ψ) =
      pull (logEmb h J) (logPhase c V (2 * J.1 + 1)
        (run [boundary (cutL c V (2 * J.1 + 1))] (logPhase c V (2 * J.1) ψ))) := by
  unfold PairData.logical
  rw [show (pairData c J).D1 = pairBank c J (2 * J.1) from rfl,
    show (pairData c J).D2 = pairBank c J (2 * J.1 + 1) from rfl,
    action_pull h hro J _ (Or.inl rfl)]
  rw [pull_boundary (logEmb_injective h J) _ (fun w hw => by
      rcases w with a | q
      · exact ⟨.inl a.1, logEmb_pair h J a⟩
      · cases hw), cut_comp_logEmb h J]
  exact action_pull h hro J _ (Or.inr rfl) _

end LogicalPair

/-! ## Frames on disjoint wires -/

section DisjFrames

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem dot_disjoint (a b : W → Bool) (h : ∀ w, a w = true → b w = false) : dot a b = false := by
  unfold dot
  rw [Finset.filter_false_of_mem fun w _ => by cases e : a w <;> simp [e, h w]]
  simp

theorem act_mul_disj (f g : Frame W) (h : ∀ w, f.z w = true → g.x w = false) (ψ : Ket W) :
    f.act (g.act ψ) = (f.mul g).act ψ := by
  rw [Frame.act_mul', dot_disjoint _ _ h]
  simp [Slots.phase]

theorem act_diag_off (f : Frame W) (c : (W → Bool) → ℂ) (hc : ∀ y, c (xorShift f.x y) = c y)
    (ψ : Ket W) : f.act (diagOp c ψ) = diagOp c (f.act ψ) := by
  rw [Frame.act_diag]
  simp only [hc]

theorem act_boundary_off (f : Frame W) (s : W → Bool)
    (hs : ∀ w, s w = true → f.x w = false ∧ f.z w = false) (ψ : Ket W) :
    run [boundary s] (f.act ψ) = f.act (run [boundary s] ψ) := by
  rw [Frame.boundary_frame', dot_disjoint _ _ (fun w hw => by
    simp only [Bool.and_eq_true] at hw; exact (hs w hw.1).2)]
  have : f.swapOn s = f := by
    ext w
    · simp only [Frame.swapOn]; split_ifs with h1
      · rw [(hs w h1).1, (hs w h1).2]
      · rfl
    · simp only [Frame.swapOn]; split_ifs with h1
      · rw [(hs w h1).1, (hs w h1).2]
      · rfl
  rw [this]
  simp [Slots.phase]

end DisjFrames

section PairFrames

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

/-- A frame on the reference wires only. -/
def onE {J : Fin (nPairs c)} (F : Frame ((pairData c J).Y ⊕ PE V J)) : Frame ((pairData c J).Y ⊕ PE V J) :=
  ⟨Sum.elim (fun _ => false) (F.x ∘ Sum.inr), Sum.elim (fun _ => false) (F.z ∘ Sum.inr)⟩

/-- Frames on the reference commute with the logical pair. -/
theorem logical_onE (J : Fin (nPairs c)) (F : Frame ((pairData c J).Y ⊕ PE V J))
    (ψ : Ket ((pairData c J).Y ⊕ PE V J)) :
    (pairData c J).logical ((onE F).act ψ) = (onE F).act ((pairData c J).logical ψ) := by
  have hd : ∀ p : Poly (pairData c J).Y, ∀ φ : Ket ((pairData c J).Y ⊕ PE V J),
      NativeBank.action (rename Sum.inl p) ((onE F).act φ) =
        (onE F).act (NativeBank.action (rename Sum.inl p) φ) := by
    intro p φ
    have e : ∀ φ' : Ket ((pairData c J).Y ⊕ PE V J), NativeBank.action (rename Sum.inl p) φ' =
        diagOp (fun y => Slots.phase (eval (rename Sum.inl p) y)) φ' := fun _ => rfl
    rw [e, e, act_diag_off]
    intro y
    rw [eval_rename, eval_rename]
    congr 2
    funext a
    simp [xorShift, onE]
  unfold PairData.logical
  rw [hd, act_boundary_off, hd]
  rintro (a | q) h
  · exact ⟨rfl, rfl⟩
  · cases h

/-- The frame before pair `J`, pushed into `Y ⊕ E`, is `P_in(σ)` on `Y` times a
frame on the reference. -/
theorem pushF_in (h : IsHD c) (J : Fin (nPairs c)) (fr : Frame (c.Register ⊕ V))
    (σ : (pairData c J).Prev → Bool)
    (hfr : ∀ a : ActiveY c J, fr.x (.inl a.1) = eval ((pairData c J).aIn a) σ ∧
      fr.z (.inl a.1) = eval ((pairData c J).cIn a) σ)
    (ψ : Ket ((pairData c J).Y ⊕ PE V J)) :
    (pushF (logEmb h J) fr).act ψ =
      ((pairData c J).frameIn σ).lift.act ((onE (pushF (logEmb h J) fr)).act ψ) := by
  rw [act_mul_disj]
  · congr 1
    have hp := fun a : ActiveY c J => pushF_apply (logEmb_injective (V := V) h J) fr (.inl a.1)
    ext w
    · rcases w with a | q
      · simp only [Frame.mul, Frame.lift, onE, Sum.elim_inl, Bool.xor_false, PairData.frameIn]
        rw [← (hfr a).1, ← (hp a).1, logEmb_pair]
      · simp [Frame.mul, Frame.lift, onE]
    · rcases w with a | q
      · simp only [Frame.mul, Frame.lift, onE, Sum.elim_inl, Bool.xor_false, PairData.frameIn]
        rw [← (hfr a).2, ← (hp a).2, logEmb_pair]
      · simp [Frame.mul, Frame.lift, onE]
  · rintro (a | q) h
    · rfl
    · simp [Frame.lift] at h

/-- The frame after pair `J` on the old register: `P_out(σ, τ)` on the wires
of pair `J`, the frame `fr` elsewhere. -/
def frOut (h : IsHD c) (J : Fin (nPairs c)) (fr : Frame (c.Register ⊕ V)) (σ : (pairData c J).Prev → Bool)
    (τ : (pairData c J).Rec → Bool) : Frame (c.Register ⊕ V) :=
  ⟨fun b => Sum.elim ((pairData c J).frameOut σ τ).x (fun _ => fr.x b) (logEmb h J b),
   fun b => Sum.elim ((pairData c J).frameOut σ τ).z (fun _ => fr.z b) (logEmb h J b)⟩

theorem pushF_out' (h : IsHD c) (J : Fin (nPairs c)) (fr : Frame (c.Register ⊕ V))
    (σ : (pairData c J).Prev → Bool) (τ : (pairData c J).Rec → Bool)
    (ψ : Ket ((pairData c J).Y ⊕ PE V J)) :
    ((pairData c J).frameOut σ τ).lift.act ((onE (pushF (logEmb h J) fr)).act ψ) =
      (pushF (logEmb h J) (frOut h J fr σ τ)).act ψ := by
  rw [act_mul_disj]
  · congr 1
    have hi := logEmb_injective (V := V) h J
    ext w
    · rcases w with a | q
      · simp only [Frame.mul, Frame.lift, onE, Sum.elim_inl, Bool.xor_false]
        rw [← logEmb_pair (V := V) h J a, (pushF_apply hi _ _).1]
        simp only [frOut, logEmb_pair, Sum.elim_inl]
      · simp only [Frame.mul, Frame.lift, onE, Sum.elim_inr, Function.comp_apply, Bool.false_xor]
        by_cases hq : ∃ b, logEmb h J b = .inr q
        · obtain ⟨b, hb⟩ := hq
          rw [← hb, (pushF_apply hi _ _).1, (pushF_apply hi _ _).1]
          simp only [frOut, hb, Sum.elim_inr]
        · push Not at hq
          rw [(pushF_out _ _ hq).1, (pushF_out _ _ hq).1]
    · rcases w with a | q
      · simp only [Frame.mul, Frame.lift, onE, Sum.elim_inl, Bool.xor_false]
        rw [← logEmb_pair (V := V) h J a, (pushF_apply hi _ _).2]
        simp only [frOut, logEmb_pair, Sum.elim_inl]
      · simp only [Frame.mul, Frame.lift, onE, Sum.elim_inr, Function.comp_apply, Bool.false_xor]
        by_cases hq : ∃ b, logEmb h J b = .inr q
        · obtain ⟨b, hb⟩ := hq
          rw [← hb, (pushF_apply hi _ _).2, (pushF_apply hi _ _).2]
          simp only [frOut, hb, Sum.elim_inr]
        · push Not at hq
          rw [(pushF_out _ _ hq).2, (pushF_out _ _ hq).2]
  · rintro (a | q) h
    · rfl
    · simp [Frame.lift] at h

end PairFrames

/-! ## The hand-off `H_{Y_{2J+2}}` -/

section HandOff

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem rightOnly_none (h : IsHD c) {J : ℕ} {a : c.Register} (hc : c.cut (2 * J + 2) a.1 = true)
    (ha : inPair c J a.1 = false) (K : ℕ) (hK : K < J + 1) : inPair c K a.1 = false := by
  cases e : inPair c K a.1
  · rfl
  · have := inPair_cut_range h e hc
    have : K = J := by omega
    subst this; rw [e] at ha; cases ha

theorem cut2_iff_y2 (h : IsHD c) {J : ℕ} (a : ActiveY c J) :
    c.cut (2 * J + 2) a.1.1 = true ↔ ySide c J a = .y2 := by
  rw [ySide_y2]
  constructor
  · intro hc
    constructor
    · cases e : c.cut (2 * J) a.1.1
      · rfl
      · have := h.unique _ _ _ e hc; omega
    · cases e : c.cut (2 * J + 1) a.1.1
      · rfl
      · have := h.unique _ _ _ e hc; omega
  · rintro ⟨h0, h1⟩
    have := a.2
    simp only [inPair, Bool.or_eq_true, Bool.and_eq_true, h0, h1] at this
    rcases this with (⟨e, _⟩ | e) | ⟨e, _⟩
    · cases e
    · cases e
    · exact e

/-- `H_{Y_{2J+2}}` exchanges `X` and `Z` of the frame after pair `J` exactly
where `frameAt (J+1)` does. -/
theorem frOut_swap (h : IsHD c) (J : Fin (nPairs c)) (z : Wl c V → Bool) :
    (frOut h J (frameAt V J.1 z) (prevRec J J.2 z) (recView J z)).swapOn (cutL c V (2 * J.1 + 2)) =
      frameAt V (J.1 + 1) z := by
  ext w
  all_goals
    rcases w with a | v
    · rcases logEmb_cases (V := V) h J (.inl a) with ⟨a', e, h1⟩ | ⟨hb, hq, h1⟩
      · simp only [Sum.inl.injEq] at e
        subst e
        simp only [Frame.swapOn, frOut, cutL, h1, Sum.elim_inl, frameAt,
          dite_eq_left (show J.1 < nPairs c ∧ inPair c J a'.1.1 = true from ⟨J.2, a'.2⟩)]
        simp only [pairFrameX, pairFrameZ]
        have key := cut2_iff_y2 h a'
        split_ifs <;> simp_all <;> rfl
      · have ha := hb a rfl
        simp only [Frame.swapOn, frOut, cutL, h1, Sum.elim_inr, frameAt,
          dite_eq_right (show ¬ (J.1 < nPairs c ∧ inPair c J a.1 = true) by rw [ha]; simp)]
        split_ifs with hc
        · have hn := frameAt_none (V := V) (J := J.1) (a := a)
            (fun K hK _ => rightOnly_none h hc ha K (by omega)) z
          rw [hn.1, hn.2]
        · rfl
    · simp [Frame.swapOn, frOut, cutL, (frameAt_inr _ z v).1, (frameAt_inr _ z v).2]
      rcases logEmb_cases (V := V) h J (.inr v) with ⟨a', e, -⟩ | ⟨-, hq, h1⟩
      · cases e
      · simp [h1]

theorem live_succ_pair (J : Fin (nPairs c)) (a : ActiveY c J) :
    live V (J.1 + 1) (.inl a.1) = headW ⟨J, ⟨PairWire.work (P := pairData c J) a, rfl⟩⟩ := by
  simp only [live, dite_eq_left (show J.1 < nPairs c ∧ inPair c J a.1.1 = true from ⟨J.2, a.2⟩)]

/-- The hand-off acts on the live positions of `Y_{2J+2}` after stage `J`. -/
theorem y2Set_live (h : IsHD c) (J : Fin (nPairs c)) :
    y2Set c V J ∘ live V (J.1 + 1) = cutL c V (2 * J.1 + 2) := by
  funext b
  rcases b with a | v
  · simp only [Function.comp_apply, cutL]
    by_cases ha : inPair c J a.1 = true
    · rw [show (Sum.inl a : c.Register ⊕ V) = .inl (⟨a, ha⟩ : ActiveY c J).1 from rfl,
        live_succ_pair J ⟨a, ha⟩]
      simp only [y2Set, headW, decide_true, Bool.true_and]
      cases e : c.cut (2 * J.1 + 2) a.1
      · simp only [decide_eq_false_iff_not]
        exact fun hs => by rw [(cut2_iff_y2 h ⟨a, ha⟩).mpr hs] at e; cases e
      · simpa using (cut2_iff_y2 h ⟨a, ha⟩).mp e
    · have ha' : inPair c J a.1 = false := by simpa using ha
      simp only [live, dite_eq_right (show ¬ (J.1 < nPairs c ∧ inPair c J a.1 = true) by rw [ha']; simp)]
      cases e : c.cut (2 * J.1 + 2) a.1
      · rcases live_val (V := V) J.1 a with h1 | ⟨K, y, -, hK, h1⟩ <;> rw [h1]
        · simp [y2Set, e]
        · simp only [y2Set, headW, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left; omega
      · rw [live_none fun K hK _ => rightOnly_none h e ha' K (by omega)]
        simp [y2Set, e, ha']
  · simp [live_inr, y2Set, cutL]

theorem y2Set_range (h : IsHD c) (J : Fin (nPairs c)) (w : Wl c V) (hw : y2Set c V J w = true) :
    ∃ b, live V (J.1 + 1) b = w := by
  rcases w with (a | v) | (⟨K, ⟨v, hv⟩⟩ | u)
  · simp only [y2Set, Bool.and_eq_true, Bool.not_eq_true'] at hw
    refine ⟨.inl a, ?_⟩
    simp only [live, dite_eq_right (show ¬ (J.1 < nPairs c ∧ inPair c J a.1 = true) by rw [hw.2]; simp)]
    exact live_none fun K hK _ => rightOnly_none h hw.1 hw.2 K (by omega)
  · cases hw
  · cases v with
    | work y =>
      simp only [y2Set, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨hK, -⟩ := hw
      obtain rfl : K = J := Fin.ext hK
      exact ⟨.inl y.1, live_succ_pair K y⟩
    | _ => cases hw
  · cases hw

end HandOff

/-! ## Only copied wires have copies -/

section RecvOK

variable {c : ActiveChain}

/-- A symbolic name read through a copy reads a copied wire. -/
def RecvOK (s : Sym c) : Prop := ∀ w d, s = .recv w d → isCopied w.2.1 = true

theorem recvOK_pairPos (K : Fin (nPairs c)) (w : PairWire (pairData c K)) : RecvOK (pairPos c K w) := by
  intro w' d e
  rcases pairPos_cases K w with ⟨b, hb⟩ | ⟨r, hr⟩
  · rw [e] at hb; cases hb
  · rw [e] at hr; cases hr

theorem recvOK_recvOr (K : Fin (nPairs c)) (d : Receiver c) (w : PairWire (pairData c K)) :
    RecvOK (recvOr c K d w) := by
  unfold recvOr
  split
  · next hw => intro w' d' e; cases e; exact hw.2
  · exact recvOK_pairPos K w

theorem recvOK_ownSym (K : Fin (nPairs c)) (w : PairWire (pairData c K)) : RecvOK (ownSym c K w) := by
  unfold ownSym
  split
  · intro w' d e; cases e
  · exact recvOK_pairPos K w

theorem recvOK_ret (x : RetT c) : RecvOK (Sym.ret x) := fun _ _ e => by cases e

variable (c)

theorem recvOK_m2AtR (K : Fin (nPairs c)) (dOf) (a) : Reads (m2AtR c K dOf a) RecvOK := by
  have hm : ∀ x Sin, Reads (mInR c K x Sin) RecvOK := fun x Sin =>
    reads_rename _ fun w => recvOK_recvOr K _ w
  have hx : ∀ i S u, Reads (xshR c K i S u) RecvOK := fun i S u =>
    reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ => hm _ _
  have hz : ∀ i S u, Reads (zshR c K i S u) RecvOK := fun i S u =>
    reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ => hm _ _
  exact reads_sum_map fun x _ => reads_sum_map fun u _ =>
    reads_mul (reads_add (reads_add (reads_lit (recvOK_recvOr K _ _)) (hz _ _ _)) (hz _ _ _))
      (reads_add (reads_add (reads_lit (recvOK_recvOr K _ _)) (hx _ _ _)) (hx _ _ _))

theorem recvOK_retWriter (K : Fin (nPairs c)) : Reads (retWriter c K) RecvOK := by
  apply reads_sum_map
  intro x _
  refine reads_mul ?_ (reads_lit (recvOK_ret _))
  unfold retFrame
  split
  · exact reads_sum_map fun _ _ => reads_rename _ fun w => recvOK_recvOr K _ w
  · exact reads_sum_map fun _ _ => reads_rename _ fun w => recvOK_recvOr K _ w
  · exact recvOK_m2AtR c K _ _
  · exact recvOK_m2AtR c K _ _

theorem recvOK_aInSym (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J) (ctx : LabelCtx) :
    Reads (aInSym c J hJ a ctx) RecvOK := by
  cases J with
  | zero => exact reads_nil _
  | succ J =>
    simp only [aInSym]
    split
    · exact reads_add (reads_lit (recvOK_pairPos _ _)) (recvOK_m2AtR c ⟨J, by omega⟩ _ _)
    · exact reads_nil _

theorem recvOK_v0Sym (J : Fin (nPairs c)) (a) (ctx) : Reads (v0Sym c J a ctx) RecvOK :=
  reads_add (reads_lit (recvOK_pairPos _ _)) (recvOK_aInSym c J J.2 a ctx)

theorem recvOK_labelSym (J : Fin (nPairs c)) (i p) : Reads (labelSym c J i p) RecvOK := by
  unfold labelSym
  split
  · exact recvOK_v0Sym c J _ _
  · exact reads_lit (recvOK_pairPos _ _)

theorem recvOK_switchSymL (J : Fin (nPairs c)) (l : Lit (pairData c J)) (q : Fin l.t) :
    Reads (switchSymL c J l q) RecvOK := by
  cases l with
  | beta1 a => exact reads_lit (recvOK_pairPos _ _)
  | erase a => exact reads_nil _
  | alpha2 a => exact reads_lit (recvOK_pairPos _ _)
  | pair i1 T u => exact reads_nil _
  | edge i1 T u v p =>
    simp only [switchSymL]
    split
    · exact recvOK_labelSym c J _ _
    · exact reads_nil _

theorem recvOK_dCombSym (J : Fin (nPairs c)) : Reads (dCombSym c J) RecvOK := by
  apply reads_sum
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact reads_sum_map fun x _ =>
      reads_mul (recvOK_labelSym c J _ _) (reads_rename _ fun w => recvOK_ownSym J w)
  · exact reads_sum_map fun z _ =>
      reads_mul (recvOK_switchSymL c J _ _) (reads_rename _ fun w => recvOK_pairPos J w)
  · exact reads_sum_map fun a _ =>
      reads_mul (recvOK_v0Sym c J _ _) (reads_lit (recvOK_ownSym J _))

theorem recvOK_symBanks : ∀ p ∈ symBanks c, Reads p RecvOK := by
  intro p hp
  simp only [symBanks, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hp
  rcases hp with ⟨J, rfl⟩ | rfl
  · apply reads_add (recvOK_dCombSym c J)
    split_ifs
    · exact reads_nil _
    · exact recvOK_retWriter c _
  · unfold symLast
    split_ifs
    · exact recvOK_retWriter c _
    · exact reads_nil _

variable {c}

/-- **Only the copied wires (`W_1^{pre}`, `W_lab`, `κ_1`, `κ_2`) have
copies.** -/
theorem nCopies_eq_zero {w : PairRes c} (hw : isCopied w.2.1 = false) : nCopies c w = 0 := by
  have : receivers c w = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    obtain ⟨p, hp, t, ht, hd⟩ := mem_receivers.mp hd
    have := recvOK_symBanks c p hp t ht _ hd w d rfl
    rw [hw] at this; cases this
  simp [nCopies, this]

theorem readSet_of_isCopied {P : PairData} {w : PairWire P} (h : isCopied w = true) : w.readSet = true := by
  cases w <;> first | rfl | simp [isCopied] at h

theorem nCopies_eq_zero_of_readSet {w : PairRes c} (hw : w.2.1.readSet = false) : nCopies c w = 0 :=
  nCopies_eq_zero (by cases e : isCopied w.2.1
                      · rfl
                      · rw [readSet_of_isCopied e] at hw; cases hw)

end RecvOK

/-! ## `D_combined(σ)` reads `σ` only through `a_in` -/

section PrevReads

variable (P : PairData)

/-- The variables of `D_combined` on the transcript of the preceding pair lie
in the polynomials `a_in`. -/
theorem reads_dComb (Q : P.Prev → Prop) (hQ : ∀ a, Reads (P.aIn a) Q) :
    Reads P.dComb (Sum.elim (fun _ => True) Q) := by
  have hv0 : ∀ a, Reads (P.v0 a) (Sum.elim (fun _ => True) Q) := fun a =>
    reads_add (reads_lit trivial) (reads_rename_of _ (fun q hq => hq) (hQ a))
  have hl : ∀ i p, Reads (P.labelVal1 i p) (Sum.elim (fun _ => True) Q) := by
    intro i p
    unfold PairData.labelVal1
    split <;> first | exact hv0 _ | exact reads_lit trivial
  have hin : ∀ (G : Poly (PairWire P)), Reads (rename Sum.inl G) (Sum.elim (fun _ => True) (β := P.Prev) Q) :=
    fun G => reads_rename _ fun _ => trivial
  have hsw : ∀ (l : PairData.Lit P) (q : Fin l.t), Reads (l.slots q).switch (Sum.elim (fun _ => True) Q) := by
    intro l q
    cases l with
    | beta1 a => exact reads_lit trivial
    | erase a => exact reads_nil _
    | alpha2 a => exact reads_lit trivial
    | pair i1 T u =>
      change Fin 2 at q
      fin_cases q <;> exact reads_nil _
    | edge i1 T u v p =>
      change Fin 3 at q
      fin_cases q
      · exact reads_nil _
      · exact reads_nil _
      · exact hl _ _
  apply reads_sum
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact reads_sum_map fun x _ => reads_mul (hl _ _) (hin _)
  · exact reads_sum_map fun z _ => reads_mul (hsw _ _) (hin _)
  · exact reads_sum_map fun a _ => reads_mul (hv0 _) (reads_lit trivial)

/-- `D_combined(σ)` depends on `σ` only through the variables of `a_in`. -/
theorem eval_evalPrev_congr (σ σ' : P.Prev → Bool) (hσ : ∀ a, ∀ t ∈ P.aIn a, ∀ q ∈ t, σ q = σ' q)
    (y : PairWire P → Bool) :
    eval (P.evalPrev σ P.dComb) y = eval (P.evalPrev σ' P.dComb) y := by
  rw [eval_evalPrev, eval_evalPrev]
  apply eval_congr
  intro t ht q hq
  have := reads_dComb P (fun q => σ q = σ' q) (fun a t ht q hq => hσ a t ht q hq) t ht q hq
  rcases q with w | q
  · rfl
  · exact this

end PrevReads

end

end DepthReduction.Manuscript.Merge
