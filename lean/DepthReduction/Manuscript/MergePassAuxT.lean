module

public import DepthReduction.Manuscript.MergePassAuxS

/-! # `lem:general-merge` on the named register of the merge pass

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:general-merge`, `lem:pass-compose`(d)
item 4 of the plan of `inv_step` in `Manuscript.MergePassAux3`).

The wires of pair `J` sit at the positions `pw J` of the named register
`Wl = (old ⊕ spectators) ⊕ R`; every other wire of `Wl` is a reference wire
(`PE J`). Under the renaming `pairEquiv J : PairWire ⊕ PE J ≃ Wl`, the Bell
measurements of pair `J` (`bellPair`), its `D_combined(σ)` read at its
positions, and `H_read` on its heads are the circuit of `lem:general-merge`
(`PairData.circuit`), and `PairData.general_merge` gives the branch identity
on the named register (`gm_named`).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

section Transport

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem pw_data (J : Fin (nPairs c)) (a : ActiveY c J) :
    pw (V := V) J (.data a) = wl (symHead (dataPosN c J J.2 a)) := rfl

theorem dataPosN_wire_val {K : ℕ} {hK : K < nPairs c} {a : ActiveY c K} {r : PairRes c}
    (h : dataPosN c K hK a = .wire r) :
    ∃ (J : Fin (nPairs c)) (y : ActiveY c J), r = ⟨J, ⟨PairWire.work (P := pairData c J) y, rfl⟩⟩ ∧
      y.1 = a.1 := by
  cases K with
  | zero => simp [dataPosN] at h
  | succ K =>
    simp only [dataPosN] at h
    split at h
    · cases h; exact ⟨_, _, rfl, rfl⟩
    · cases h

theorem dataPosN_inj {K : ℕ} {hK : K < nPairs c} {a a' : ActiveY c K}
    (h : wl (V := V) (symHead (dataPosN c K hK a)) = wl (symHead (dataPosN c K hK a'))) : a = a' := by
  apply Subtype.ext
  rcases dataPosN_cases K hK a with ⟨b, hb⟩ | ⟨r, hr⟩
  · rcases dataPosN_cases K hK a' with ⟨b', hb'⟩ | ⟨r', hr'⟩
    · rw [hb, hb'] at h
      simp only [symHead, wl, Sum.inl.injEq] at h
      rw [← (dataPosN_old hb).1, ← (dataPosN_old hb').1, h]
    · rw [hb, hr'] at h; cases h
  · rcases dataPosN_cases K hK a' with ⟨b', hb'⟩ | ⟨r', hr'⟩
    · rw [hr, hb'] at h; cases h
    · rw [hr, hr'] at h
      simp only [symHead, headPos, wl, Sum.inr.injEq, Sum.inl.injEq] at h
      subst h
      obtain ⟨J, y, rfl, hy⟩ := dataPosN_wire_val hr
      obtain ⟨J', y', e, hy'⟩ := dataPosN_wire_val hr'
      simp only [Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have e' := congrArg Subtype.val (eq_of_heq e)
      simp only [PairWire.work.injEq] at e'
      rw [← hy, ← hy', e']

theorem pw_injective (J : Fin (nPairs c)) : Function.Injective (pw (V := V) J) := by
  intro w w' e
  cases hw : w.isData <;> cases hw' : w'.isData
  · rw [pw_head J w hw, pw_head J w' hw'] at e
    simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
    exact congrArg Subtype.val e
  · exfalso
    cases w' with
    | data a' =>
      rw [pw_head J w hw, pw_data] at e
      rcases dataPosN_cases J.1 J.2 a' with ⟨b, hb⟩ | ⟨r, hr⟩
      · rw [hb] at e; cases e
      · rw [hr] at e
        simp only [symHead, headPos, wl, Sum.inr.injEq, Sum.inl.injEq] at e
        have := congrArg (fun q : PairRes c => q.1.1) e
        have h3 := (dataPosN_wire hr).1
        simp at this; omega
    | _ => simp [PairWire.isData, PairWire.dataY] at hw'
  · exfalso
    cases w with
    | data a =>
      rw [pw_head J w' hw', pw_data] at e
      rcases dataPosN_cases J.1 J.2 a with ⟨b, hb⟩ | ⟨r, hr⟩
      · rw [hb] at e; cases e
      · rw [hr] at e
        simp only [symHead, headPos, wl, Sum.inr.injEq, Sum.inl.injEq] at e
        have := congrArg (fun q : PairRes c => q.1.1) e
        have h3 := (dataPosN_wire hr).1
        simp at this; omega
    | _ => simp [PairWire.isData, PairWire.dataY] at hw
  · cases w with
    | data a =>
      cases w' with
      | data a' =>
        rw [pw_data, pw_data] at e
        rw [dataPosN_inj e]
      | _ => simp [PairWire.isData, PairWire.dataY] at hw'
    | _ => simp [PairWire.isData, PairWire.dataY] at hw

variable (V) in
/-- The reference wires of pair `J`: all wires of the named register that are
not a position of pair `J`. -/
abbrev PE (J : Fin (nPairs c)) := {w : Wl c V // w ∉ Set.range (pw (V := V) J)}

variable (V) in
/-- The named register as the wires of pair `J` plus the reference. -/
def pairEquiv (J : Fin (nPairs c)) : PairWire (pairData c J) ⊕ PE V J ≃ Wl c V :=
  (Equiv.sumCongr (Equiv.ofInjective _ (pw_injective (V := V) J)) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (pw (V := V) J)))

@[simp] theorem pairEquiv_inl (J : Fin (nPairs c)) (w : PairWire (pairData c J)) :
    pairEquiv V J (.inl w) = pw J w := rfl

@[simp] theorem pairEquiv_inr (J : Fin (nPairs c)) (q : PE V J) : pairEquiv V J (.inr q) = q.1 := rfl

/-- `H_read` of pair `J` on the named register: its heads in `H_read`. -/
def hReadSet (J : Fin (nPairs c)) (w : Wl c V) : Bool :=
  Sum.elim PairWire.readSet (fun _ => false) ((pairEquiv V J).symm w)

theorem bellPair_eq (J : Fin (nPairs c)) :
    bellPair c V J = ((pairData c J).bellProg (E := PE V J)).map
      (Layer.rename (pairEquiv V J).toEmbedding) := by
  unfold bellPair PairData.bellProg
  rw [List.map_flatMap]
  rfl

theorem bell_relabel (J : Fin (nPairs c)) (φ : Ket (PairWire (pairData c J) ⊕ PE V J)) :
    run (bellPair c V J) (relabel (pairEquiv V J) φ) =
      relabel (pairEquiv V J) ((pairData c J).bellOp φ) := by
  rw [bellPair_eq]
  exact rename_run _ _ _

theorem action_relabel (J : Fin (nPairs c)) (p : Poly (PairWire (pairData c J)))
    (φ : Ket (PairWire (pairData c J) ⊕ PE V J)) :
    NativeBank.action (rename (pw (V := V) J) p) (relabel (pairEquiv V J) φ) =
      relabel (pairEquiv V J) (NativeBank.action (rename Sum.inl p) φ) := by
  funext x
  simp only [NativeBank.action, relabel, eval_rename]
  rfl

theorem hRead_relabel (J : Fin (nPairs c)) (φ : Ket (PairWire (pairData c J) ⊕ PE V J)) :
    run [boundary (hReadSet (V := V) J)] (relabel (pairEquiv V J) φ) =
      relabel (pairEquiv V J) ((pairData c J).hReadOp φ) := by
  rw [boundary_relabel_equiv]
  have e : (hReadSet (V := V) J ∘ pairEquiv V J) = Sum.elim PairWire.readSet (fun _ => false) := by
    funext w; simp only [Function.comp_apply, hReadSet, Equiv.symm_apply_apply]
  rw [e]
  rfl

theorem comp_pairEquiv (J : Fin (nPairs c)) (z : Wl c V → Bool) :
    z ∘ pairEquiv V J = Sum.elim ((pairData c J).assemble (fun a => z (pw J (.work a))) (recView J z))
      (fun q => z q.1) := by
  funext w
  rcases w with w | q
  · cases w <;> rfl
  · rfl

/-- **`lem:general-merge` on the named register** (fixed `σ`): the Bell
measurements of pair `J`, `D_combined(σ)` at its positions and `H_read` on
its heads, applied to `P_res|0⟩` and the input `P_in(σ) Ψ` on its measured
positions and the reference, give at every word `z` the coefficient
`c_{τ|σ}` of the transcript `τ = recView J z` times `P_out(σ, τ)` of the
logical pair, read at the output work wires and the reference. -/
theorem gm_named (h : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c))
    (σ : (pairData c J).Prev → Bool) :
    ∃ coef : ((pairData c J).Rec → Bool) → ℂ,
      (∀ (Ψ : Ket ((pairData c J).Y ⊕ PE V J)) (z : Wl c V → Bool),
        run [boundary (hReadSet (V := V) J)]
          (NativeBank.action (rename (pw (V := V) J) ((pairData c J).evalPrev σ (pairData c J).dComb))
            (run (bellPair c V J) (relabel (pairEquiv V J)
              ((pairData c J).attach (((pairData c J).frameIn σ).lift.act Ψ) (pairData c J).prepared)))) z =
          coef (recView J z) * (((pairData c J).frameOut σ (recView J z)).lift.act
            ((pairData c J).logical Ψ)) (Sum.elim (fun a => z (pw J (.work a))) (fun q => z q.1))) ∧
      ∀ τ, coef τ ≠ 0 → ∀ (a : (pairData c J).Y) (ha : (pairData c J).side a = .y0),
        τ ((pairData c J).recLab ⟨a, ha⟩) = xor (τ ((pairData c J).recPort a))
          (eval ((pairData c J).aIn a) σ) := by
  obtain ⟨coef, hid, hlab⟩ := (pairData c J).general_merge (pairData_WF h hro J) σ
  refine ⟨coef, fun Ψ z => ?_, hlab⟩
  rw [bell_relabel, action_relabel, hRead_relabel]
  change PairData.circuit _ σ _ (z ∘ pairEquiv V J) = _
  rw [comp_pairEquiv]
  have := congrFun (hid (PE V J) (recView J z) Ψ) (Sum.elim (fun a => z (pw J (.work a))) (fun q => z q.1))
  exact this

end Transport

/-! ## The wires of pair `J` before stage `J` -/

section PairJ

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

/-- The pairs holding a wire of pair `J + 1` before it: at most pair `J`. -/
theorem not_inPair_before (h : IsHD c) {J K : ℕ} {a : c.Register} (hJ : inPair c (J + 1) a.1 = true)
    (hK : inPair c J a.1 = false) (hKJ : K < J + 1) : inPair c K a.1 = false := by
  cases e : inPair c K a.1
  · rfl
  · obtain ⟨h1, -⟩ := inPair_adj h e hJ hKJ
    have : K = J := by omega
    subst this
    rw [e] at hK; cases hK

theorem isTwoSided_of_inPair (h : IsHD c) {J : ℕ} {a : c.Register} (hJ : inPair c (J + 1) a.1 = true)
    (hK : inPair c J a.1 = true) : isTwoSided c (J + 1) a.1 = true :=
  (inPair_adj h hK hJ (by omega)).2

theorem not_twoSided (_h : IsHD c) {J : ℕ} {a : c.Register} (hK : inPair c J a.1 = false) :
    isTwoSided c (J + 1) a.1 = false := by
  cases e : isTwoSided c (J + 1) a.1
  · rfl
  · rw [inPair_of_twoSided e] at hK; cases hK

/-- **The measured position of a wire of pair `J` is its live position.** -/
theorem live_pairJ (h : IsHD c) (J : Fin (nPairs c)) (a : ActiveY c J) :
    live V J.1 (.inl a.1) = pw J (.data a) := by
  obtain ⟨j, hj⟩ := J
  cases j with
  | zero => rfl
  | succ K =>
    rw [pw_data]
    show live V (K + 1) _ = _
    by_cases hK : inPair c K a.1.1 = true
    · have ht := isTwoSided_of_inPair h a.2 hK
      rw [live_last (K := K) (by omega) (by omega) hK fun K' h1 h2 => absurd h2 (by omega)]
      simp only [dataPosN, ht, dite_true]
      rfl
    · have hK' : inPair c K a.1.1 = false := by simpa using hK
      rw [live_none fun K' hK'' _ => not_inPair_before h a.2 hK' hK'']
      simp only [dataPosN, not_twoSided h hK', Bool.false_eq_true, dite_false]
      rfl

/-- **The frame entering pair `J`** is `P_in(σ_J)` on its wires
(`sec:full-merge`: the frame left by pair `J-1` on a two-sided wire, `X` and
`Z` exchanged by `H_{Y_{2J}}`, is `a_in`, `c_in`). -/
theorem frameAt_pairJ (h : IsHD c) (J : Fin (nPairs c)) (a : ActiveY c J) (z : Wl c V → Bool) :
    (frameAt V J.1 z).x (.inl a.1) = eval ((pairData c J).aIn a) (prevRec J J.2 z) ∧
      (frameAt V J.1 z).z (.inl a.1) = eval ((pairData c J).cIn a) (prevRec J J.2 z) := by
  obtain ⟨j, hj⟩ := J
  cases j with
  | zero => exact ⟨rfl, rfl⟩
  | succ K =>
    show (frameAt V (K + 1) z).x (.inl a.1) = eval ((pairData c (K + 1)).aIn a) (prevRec (K + 1) hj z) ∧
      (frameAt V (K + 1) z).z (.inl a.1) = eval ((pairData c (K + 1)).cIn a) (prevRec (K + 1) hj z)
    rw [pairData_aIn_succ, pairData_cIn_succ]
    by_cases hK : inPair c K a.1.1 = true
    · have ht := isTwoSided_of_inPair h a.2 hK
      have hfr := frameAt_last (V := V) (J := K + 1) (K := K) (by omega) (by omega) hK
        (fun K' h1 h2 => absurd h2 (by omega)) z
      rw [hfr.1, hfr.2, dite_eq_left ht, dite_eq_left ht]
      obtain ⟨c0, c1, -⟩ := inPair_succ h hK a.2
      have hs : ySide c K ⟨a.1, hK⟩ = .y2 := by simp [ySide, c0, c1]
      unfold pairFrameX pairFrameZ
      rw [ite_eq_left hs, ite_eq_left hs, frameOutZ_y2 _ _ _ hs, frameOutX_y2 _ _ _ hs]
      constructor
      · show _ = eval (α := PairWire (pairData c K))
          (lit (PairWire.data (prevY a ht)) ++ (pairData c K).m2At (prevY a ht))
          ((pairData c K).recEval (recView ⟨K, by omega⟩ z))
        rw [eval_add, eval_lit]
        rfl
      · show _ = eval (α := PairWire (pairData c K)) (lit (PairWire.port (prevY a ht)))
          ((pairData c K).recEval (recView ⟨K, by omega⟩ z))
        rw [eval_lit]
        rfl
    · have hK' : inPair c K a.1.1 = false := by simpa using hK
      have hn := frameAt_none (V := V) (J := K + 1) (a := a.1)
        (fun K' hK'' _ => not_inPair_before h a.2 hK' hK'') z
      rw [hn.1, hn.2, dite_eq_right (by simp [not_twoSided h hK']), dite_eq_right (by simp [not_twoSided h hK'])]
      exact ⟨rfl, rfl⟩

end PairJ

end

end DepthReduction.Manuscript.Merge
