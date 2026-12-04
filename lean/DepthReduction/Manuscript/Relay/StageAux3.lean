module

public import DepthReduction.Manuscript.Relay.StageAux2

/-! # Kernels of the stage pieces of the relayed seed pass

Closed forms of the pieces of one stage of the relayed seed pass
(`lem:relayed`, `construction.tex`, `sec:compose`, `sec:relay`), on the explicit names `Glob S`:

* `stepGlob_apply`: the chain step `H_{Y_{j+1}} D_{j+1}` acts by the
  Hadamard kernel on `Y_{j+1}` (`cutG`) after the phase
  `(-1)^{D_{j+1}}` of the seed bank read through `seedVal`;
* `seedVal_writes`: overwriting the label targets `t_{j+1}` is `atTargets`;
* `frameAt_congr`: the incoming frame reads only the records of the
  previous stage;
* `rowsStage_apply`: the native shift parities of stage `j`
  (`rem:fanout-parity`) add the row parities of the stage's Bell records to
  `s_{j+1}`;
* `choi_amp`: the prepared Choi state of `C_{j+1}` (`Spread.prepare`) in
  amplitude form.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

/-! ## The chain step on the explicit names -/

/-- The wires of `Y_{j+1}` (the Hadamard boundary of step `j`) on all names. -/
def cutG (j : ℕ) : Glob S → Bool
  | .inl c => relayCut S (j + 1) (ChainWire.toWire S c)
  | .inr _ => false

theorem eval_map_inl {I V : Type} (p : Poly I) (x : I ⊕ V → Bool) :
    eval (p.map (List.map Sum.inl)) x = eval p (x ∘ Sum.inl) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change xor _ (eval (p.map (List.map Sum.inl)) x) = xor _ (eval p _)
    rw [ih]; simp [List.all_map]

theorem run_parallel_boundary {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
    [Fintype V] (cut : I → Bool) (ψ : Ket (I ⊕ V)) :
    run [parallelLayer (TerminalChain.boundary cut) idle] ψ =
      fun x => ∑ y, hKernel (Sum.elim cut (fun _ => false)) x y * ψ y := by
  classical
  rw [run_singleton]
  have hg : (parallelLayer (TerminalChain.boundary cut) (idle : Layer V)).gates =
      ((Finset.univ.filter (fun w => cut w)).toList.map Sum.inl).map Gate.H := by
    simp [parallelLayer, idle, Layer.rename, TerminalChain.boundary, Gate.rename]
  rw [hg, sweep_hadamards _ ((Finset.nodup_toList _).map Sum.inl_injective)]
  funext x
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  unfold hKernel
  refine Finset.prod_congr rfl fun w _ => ?_
  congr 1
  rcases w with a | b <;> simp

theorem globEquiv_symm_inl (r : (relayChain S).Register) :
    (globEquiv S).symm (.inl r) = .inl ((chainEquiv S).symm r) := rfl

theorem seedVal_val (y : Glob S → Bool) (r : (relayChain S).Register) :
    seedVal S y r.val = y (.inl ((chainEquiv S).symm r)) := by
  simp only [seedVal]
  split
  · rfl
  · exact absurd r.property ‹_›

/-- `H_{Y_{j+1}} D_{j+1}` on the explicit names. -/
theorem stepGlob_apply (j : ℕ) (hj : j < S.tDepth + 1) (Φ : Ket (Glob S)) (x : Glob S → Bool) :
    stepGlob S j Φ x = ∑ y, hKernel (cutG S j) x y *
      (Slots.phase (eval (bankPoly S j) (seedVal S y)) * Φ y) := by
  classical
  obtain ⟨hp, hst⟩ := steps_getElem S j hj
  have hst' : ((relayChain S).steps.map (Paper.Composition.retain (spectators S)))[j]? =
      some (Paper.Composition.retain (spectators S) ⟨(relayChain S).restrictBank ⟨bankPoly S j, hp⟩,
        TerminalChain.boundary (fun a => (relayChain S).cut (j + 1) a.val)⟩) := by
    rw [List.getElem?_map, hst]; rfl
  unfold stepGlob stepG
  rw [hst']
  simp only [TerminalChain.action, Paper.Composition.retain]
  rw [run_parallel_boundary]
  simp only [relabel, NativeBank.action]
  -- reindex the sum over `G S` by `globEquiv`
  rw [← (Equiv.arrowCongr (globEquiv S) (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [eval_map_inl]
  have hy : (Equiv.arrowCongr (globEquiv S) (Equiv.refl Bool)) y ∘ (globEquiv S) = y := by
    funext w; simp [Equiv.arrowCongr]
  have hev : (((Equiv.arrowCongr (globEquiv S) (Equiv.refl Bool)) y) ∘ Sum.inl) =
      seedVal S y ∘ Subtype.val := by
    funext r
    exact (seedVal_val S y r).symm
  have hre := (relayChain S).restrict_eval ⟨bankPoly S j, hp⟩ (seedVal S y)
  rw [hy, hev]
  congr 1
  swap
  · congr 2
  unfold hKernel
  rw [← (globEquiv S).prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply, Equiv.refl_apply]
  rcases w with c | v <;> rfl

/-! ## Seed names -/

theorem seedVal_off (y : Glob S → Bool) (w : Seed.Wire N)
    (hw : ¬ ∃ c : ChainWire S, ChainWire.toWire S c = w) : seedVal S y w = false := by
  have : w ∉ (relayChain S).wires := fun h => hw ((wires_iff S w).mp h)
  simp only [seedVal]
  split
  · exact absurd ‹_› this
  · rfl

/-- The label targets `t_{j+1}` on all names. -/
def writeEmb (j : Fin (S.tDepth + 1)) : Seed.Coord N ↪ Glob S :=
  ⟨fun i => gWrite S j i, fun i i' h => by
    simpa [gWrite, sWrite, siteToGlob] using h⟩

/-- The native shift wires `s_{j+1}` on all names. -/
def srcEmb (j : Fin (S.tDepth + 1)) : Seed.Coord N ↪ Glob S :=
  ⟨fun i => gSource S j i, fun i i' h => by
    simpa [gSource, sSource, siteToGlob] using h⟩

theorem toWire_write_iff (c : ChainWire S) (j : Fin (S.tDepth + 1)) (i : Seed.Coord N) :
    ChainWire.toWire S c = .write j.val i ↔ c = .inr (.inl (j, i)) := by
  constructor
  · intro h
    rcases c with ⟨k, i'⟩ | ⟨k, i'⟩ | ⟨g, c, r⟩ <;> simp [ChainWire.toWire] at h
    obtain ⟨h1, rfl⟩ := h
    rw [Fin.ext h1]
  · rintro rfl; rfl

/-- Overwriting the label targets `t_{j+1}` is `atTargets` on the seed names. -/
theorem seedVal_writes (j : Fin (S.tDepth + 1)) (x : Glob S → Bool) (a : Seed.Coord N → Bool) :
    seedVal S (glue (writeEmb S j) x a) = Seed.atTargets j.val (seedVal S x) a := by
  funext w
  by_cases hw : ∃ c : ChainWire S, ChainWire.toWire S c = w
  · obtain ⟨c, rfl⟩ := hw
    rw [seedVal_toWire]
    rcases c with ⟨k, i⟩ | ⟨k, i⟩ | ⟨g, c, r⟩
    · simp only [ChainWire.toWire, Seed.atTargets]
      rw [seedVal_source, glue_off]
      · rfl
      rintro ⟨i', hi⟩
      simp [writeEmb, gWrite, sWrite, gSource, sSource, siteToGlob] at hi
    · simp only [ChainWire.toWire, Seed.atTargets]
      by_cases hk : k = j
      · subst hk
        simp only [↓reduceIte]
        exact glue_apply (writeEmb S k) x a i
      · have hk' : k.val ≠ j.val := fun h => hk (Fin.ext h)
        simp only [hk', ↓reduceIte]
        rw [seedVal_write, glue_off]
        · rfl
        rintro ⟨i', hi⟩
        simp only [writeEmb, gWrite, sWrite, siteToGlob, Function.Embedding.coeFn_mk,
          Sum.elim_inl, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hi
        exact hk hi.1.symm
    · have key := seedVal_toWire S x (.inr (.inr (g, c, r)))
      simp only [ChainWire.toWire, Seed.atTargets] at key ⊢
      rw [key, glue_off]
      rintro ⟨i', hi⟩
      simp [writeEmb, gWrite, sWrite, siteToGlob] at hi
  · rw [seedVal_off S _ _ hw]
    cases w with
    | write k i =>
      simp only [Seed.atTargets]
      split
      · rename_i hk
        subst hk
        exact absurd ⟨.inr (.inl (j, i)), rfl⟩ hw
      · rw [seedVal_off S _ _ hw]
    | _ => simp only [Seed.atTargets]; rw [seedVal_off S _ _ hw]

/-! ## The incoming frame reads only records -/

theorem processed_of_cut (j : Fin (S.tDepth + 1)) (c : ChainWire S)
    (h : Seed.cut j.val (ChainWire.toWire S c) = true) : Processed S j (.inl c) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rintro ⟨k, hk, hjk⟩
    rcases c with ⟨k', i⟩ | ⟨k', i⟩ | ⟨g, c, r⟩ <;>
      simp [ChainWire.toWire, Seed.cut, stageOf] at h hk
    · subst hk; omega
    · subst hk; omega
  · unfold entry at hq
    split_ifs at hq <;> simp [gData, gCol4, sCol4, gChoiOut, sChoiOut, sChoi, siteToGlob] at hq

/-- `f_j` reads only the records processed before stage `j`. -/
theorem frameAt_congr (j : Fin (S.tDepth + 1)) (x x' : Glob S → Bool)
    (h : ∀ w, Processed S j w → x w = x' w) : frameAt S j x = frameAt S j x' := by
  funext i
  unfold frameAt
  apply eval_congr
  intro t ht w hw
  have hc := (prevAt_zero_props S.blocks j.val i).2 t ht w hw
  by_cases hw' : ∃ c : ChainWire S, ChainWire.toWire S c = w
  · obtain ⟨c, rfl⟩ := hw'
    rw [seedVal_toWire, seedVal_toWire]
    exact h _ (processed_of_cut S j c hc)
  · rw [seedVal_off S _ _ hw', seedVal_off S _ _ hw']

/-! ## The blocks -/

theorem blockAt_transfer (j : Fin (S.tDepth + 1)) :
    (blockAt S j).transfer = Seed.Native.Spread.transfers (S.cliff j) := by
  unfold blockAt Source.cliff
  have hb : j.val < S.blocks.length := by rw [S.blocks_length]; exact j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  split
  · rename_i hj
    simp only [Source.blocks]
    rw [List.getElem_append_left (by simpa [Source.tDepth] using hj)]
    simp [Source.stage]
    rfl
  · rename_i hj
    simp only [Source.blocks]
    rw [List.getElem_append_right (by simpa [Source.tDepth] using hj)]
    simp

theorem bank_independent (j : ℕ) :
    Seed.Independent j (prevAt (fun _ => []) 0 S.blocks j) := by
  cases j with
  | zero => exact Seed.first_independent
  | succ k =>
    by_cases hk : k < S.blocks.length
    · rw [prevAt_zero_succ S.blocks k hk]
      exact Seed.frame_independent _ _
    · have : prevAt (fun _ => []) 0 S.blocks (k + 1) = fun _ => [] := by
        simp [prevAt, List.getElem?_eq_none (not_lt.mp hk)]
      rw [this]
      intro _ _ _; rfl

/-! ## The native shift parities of one stage -/

/-- The native shift parities of stage `j` (`rem:fanout-parity`), on a state
whose ports of stage `j` are clean: `s_{j+1}` receives the row parities of the
stage's Bell records, the ports stay clean. -/
theorem rowsStage_apply (j : Fin (S.tDepth + 1)) (Φ : Ket (Glob S))
    (hΦ : ∀ y : Glob S → Bool, (∃ e, y (gPort S j e) = true) → Φ y = 0) (y : Glob S → Bool) :
    run (rowsStage S j) Φ y = if ∀ e, y (gPort S j e) = false then
      Φ (glue (srcEmb S j) y (fun i => xor (y (gSource S j i))
        (LinearWriteFast.rowValues (stageRows S j) (fun b => y (bitWire S j b)) i))) else 0 := by
  classical
  unfold rowsStage
  rw [placed_rows _ _ Φ (fun y ⟨p, hp⟩ => hΦ y ⟨p, hp⟩) y]
  unfold cleanInput
  by_cases hP : ∀ e, y (gPort S j e) = false
  · rw [if_pos hP, if_pos (show ∀ a, (y ∘ member (RowsW S) (rowsPlace S) j) (.inr a) = false from
      fun p => hP p)]
    dsimp only
    congr 1
    funext w
    set e := member (RowsW S) (rowsPlace S) j
    by_cases hw : w ∈ Set.range e
    · obtain ⟨σ, rfl⟩ := hw
      rw [glue_apply]
      rcases σ with (b | i) | p
      · rw [glue_off]
        · rfl
        rintro ⟨i, hi⟩
        exact bitWire_ne_source S j b j i hi.symm
      · have : e (.inl (.inr i)) = srcEmb S j i := rfl
        rw [this, glue_apply]
        simp [CoherentWrite.move, CoherentWrite.controls]
        rfl
      · rw [glue_off]
        · exact (hP p).symm
        rintro ⟨i, hi⟩
        simp [srcEmb, e, member, rowsPlace, rowsPlaceFun, gSource, sSource, gPort, sPort,
          siteToGlob] at hi
    · rw [glue_off _ _ _ hw, glue_off]
      rintro ⟨i, rfl⟩
      exact hw ⟨.inl (.inr i), rfl⟩
  · rw [if_neg hP, if_neg (show ¬ ∀ a, (y ∘ member (RowsW S) (rowsPlace S) j) (.inr a) = false from
      fun h => hP h)]

/-! ## The prepared Choi state -/

/-- The global phase of the Choi preparation of `C_{j+1}` (`Spread.prepare_exact`). -/
def choiPhase (j : Fin (S.tDepth + 1)) : ℂ :=
  (Seed.Native.Spread.prepare_exact (S.cliff j) (S.cliff_ok j)).choose

/-- The prepared Choi state of `C_{j+1}` with clean work wires. -/
theorem choi_amp (j : Fin (S.tDepth + 1)) (w : ChoiReg S j → Bool) :
    run (Seed.Native.Spread.prepare (S.cliff j) (S.cliff_ok j)) (NativeBank.basis fun _ => false) w =
      choiPhase S j * (if ∀ a, w (.inr a) = false then
        Slots.scale ^ N * run (S.cliff j) (NativeBank.basis (fun q => w (.inl (.inl q))))
          (fun q => w (.inl (.inr q))) else 0) := by
  rw [(Seed.Native.Spread.prepare_exact (S.cliff j) (S.cliff_ok j)).choose_spec.2]
  simp only [Pi.smul_apply, smul_eq_mul, cleanInput]
  have hc : Seed.Native.choiState (S.cliff j) (w ∘ Sum.inl) = Slots.scale ^ N *
      run (S.cliff j) (NativeBank.basis (fun q => w (.inl (.inl q)))) (fun q => w (.inl (.inr q))) := by
    rw [← Seed.Native.choi_prepare, Seed.Native.choi_amplitude]
    rfl
  rw [hc]
  rfl

/-! ## The Bell connections of one stage -/

/-- Placement of the Bell connections of stage `j`. -/
def bellEmb (j : Fin (S.tDepth + 1)) : (Σ _ : BellPair S j, Bool) ↪ Glob S :=
  ⟨fun p => bitPlace S ⟨j, pairBit S p.1 p.2⟩, by
      rintro ⟨p, b⟩ ⟨p', b'⟩ h
      have h' := (bitPlace S).injective h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
      have := pairBit_injective S (j := j) (a₁ := (p, b)) (a₂ := (p', b')) h'
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl⟩

theorem bellStage_eq (j : Fin (S.tDepth + 1)) :
    bellStage S j = FamilyPreparation.program (fun _ : BellPair S j => Bool) (bellEmb S j)
      Finset.univ.toList (Finset.nodup_toList _) (fun _ => bellProg) := rfl

theorem bellStage_apply (j : Fin (S.tDepth + 1)) (Φ : Ket (Glob S)) (y : Glob S → Bool) :
    run (bellStage S j) Φ y =
      ∑ z : BellPair S j → Bool, (∏ p, Slots.scale * Slots.phase (y (bellEmb S j ⟨p, false⟩) && z p)) *
        Φ (bellSet (bellEmb S j) Finset.univ.toList z y) := by
  rw [bellStage_eq, bell_family]

theorem bellEmb_apply (j : Fin (S.tDepth + 1)) (p : BellPair S j) (b : Bool) :
    bellEmb S j ⟨p, b⟩ = bitWire S j (pairBit S p b) := rfl

/-! ## `C_out` -/

/-- The phase of `afterMember`: `CZ(t_Z, ·)` read after the `CNOT` and `SWAP`. -/
def afterC (a : Fin 4 → Bool) : ℂ := Slots.phase (a 0 && xor (a 3) (a 1))

/-- The basis permutation of `afterMember`. -/
def afterPi (a : Fin 4 → Bool) : Fin 4 → Bool := ![a 0, a 1, xor (a 3) (a 1), a 2]

theorem afterMember_apply (Ψ : Ket (Fin 4)) (a : Fin 4 → Bool) :
    run afterMember Ψ a = afterC a * Ψ (afterPi a) := by
  rw [afterMember, run_append, run_serial]
  simp only [sweep, List.foldl, Gate.act]
  rw [czLayers_act]
  have e : flipTargets 1 {2} (flipTargets 2 {3} (flipTargets 3 {2} (flipTargets 2 {3} a))) =
      afterPi a := by
    funext k
    fin_cases k <;> simp [flipTargets, afterPi] <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl
  rw [e]
  simp [afterC, afterPi]

end DepthReduction.Manuscript.Relay

end
