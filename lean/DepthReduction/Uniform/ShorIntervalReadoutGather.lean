module

public import DepthReduction.Uniform.ShorIntervalFullReadout
public import DepthReduction.Exact.VasconcelosWideFamily

/-! # Native loaded-row interval readout, gather, and cleanup -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank ShorParityEmit Exact.PlacedReversibleRows Exact.SmallArithmetic
open Exact.VasconcelosWideCircuit (relabel_basis)

abbrev GatherBits (w : ℕ) := Fin (clauseRows w) ⊕ Fin (w+1)

abbrev GatherSpectator (w : ℕ) := Fin (literalWires w) ⊕ (Fin (clauseRows w) × RowScratch w)

@[no_expose] def gatherWiring (w : ℕ) :
    SourceWires (clauseRows w) (gatherRows w) (w+1) ⊕ GatherSpectator w ≃
      ReadoutLogical w ⊕ ReadoutScratch w where
  toFun
    | .inl (.inl f) => .inl (.inl (.inr f))
    | .inl (.inr (.inl j)) => .inl (.inr j)
    | .inl (.inr (.inr a)) => .inr (.inr a)
    | .inr (.inl i) => .inl (.inl (.inl i))
    | .inr (.inr a) => .inr (.inl a)
  invFun
    | .inl (.inl (.inl i)) => .inr (.inl i)
    | .inl (.inl (.inr f)) => .inl (.inl f)
    | .inl (.inr j) => .inl (.inr (.inl j))
    | .inr (.inl a) => .inr (.inr a)
    | .inr (.inr a) => .inl (.inr (.inr a))
  left_inv := by rintro ((f|(j|a))|(i|b)) <;> rfl
  right_inv := by rintro (((i|f)|j)|(b|a)) <;> rfl

def readoutGatherLayout (w : ℕ) : Fin (flagWidth w) ⊕ GatherSpectator w ≃
    ReadoutLogical w ⊕ ReadoutScratch w :=
  (Equiv.sumCongr (layout (clauseRows w) (gatherRows w) (w+1)).symm (Equiv.refl _)).trans (gatherWiring w)

/-- The emitted five gather clocks on the full-readout layout. -/
@[no_expose] noncomputable def readoutGather (w : ℕ) : Program (ReadoutLogical w ⊕ ReadoutScratch w) :=
  (parallel (intervalFlagsProgram w) ([] : Program (GatherSpectator w))).map
    (Layer.rename (readoutGatherLayout w).toEmbedding)

private def extractGather {w : ℕ} (x : ReadoutLogical w → Bool) : GatherBits w → Bool :=
  Sum.elim (fun f => x (.inl (.inr f))) (fun j => x (.inr j))

@[no_expose] noncomputable def readoutGatherMove (w : ℕ) (x : ReadoutLogical w → Bool) :
    ReadoutLogical w → Bool
  | .inl z => x (.inl z)
  | .inr j => flagMove w (extractGather x) (.inr j)

private def wordWithOccurrences (w : ℕ) (u : GatherBits w → Bool) :
    SourceWires (clauseRows w) (gatherRows w) (w+1) → Bool :=
  Sum.elim (u ∘ Sum.inl) (Sum.elim (u ∘ Sum.inr) (fun _ => false))

private theorem cleanOccurrences_basis (w : ℕ) (u : GatherBits w → Bool) :
    cleanFlagOccurrences w (basis u) = basis (wordWithOccurrences w u) := by
  classical
  funext y
  have eq : y = wordWithOccurrences w u ↔
      (∀ a, y (.inr (.inr a)) = false) ∧ Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl) = u := by
    constructor
    · intro h
      subst y
      exact ⟨fun _ => rfl, funext (fun j => by cases j <;> rfl)⟩
    · rintro ⟨work, logical⟩
      funext j
      rcases j with f | j | a
      · exact congrFun logical (.inl f)
      · exact congrFun logical (.inr j)
      · exact work a
  by_cases work : ∀ a, y (.inr (.inr a)) = false <;> simp [cleanFlagOccurrences,basis,eq,work]

private theorem flagMove_involutive (w : ℕ) : Function.Involutive (flagMove w) := by
  intro u
  funext j
  cases j with
  | inl f => rfl
  | inr j =>
    change xor (xor (u (.inr j)) _) _ = _
    let b := LinearWriteFast.parityAt (target (gatherRows w) (w+1)) (copyBad w (u ∘ Sum.inl)) j
    change xor (xor (u (.inr j)) b) b = u (.inr j)
    cases u (.inr j) <;> cases b <;> rfl

private theorem flagMove_basis (w : ℕ) (u : GatherBits w → Bool) :
    basis u ∘ flagMove w = basis (flagMove w u) := by
  classical
  funext y
  have eq : flagMove w y = u ↔ y = flagMove w u :=
    ⟨fun h => by rw [← h, flagMove_involutive], fun h => by rw [h, flagMove_involutive]⟩
  simp [basis,eq]

private theorem gather_basis_stage (w : ℕ) (u : GatherBits w → Bool) :
    run (intervalFlagsProgram w) (basis (wordWithOccurrences w u ∘
      (layout (clauseRows w) (gatherRows w) (w+1)).symm)) =
    basis (wordWithOccurrences w (flagMove w u) ∘
      (layout (clauseRows w) (gatherRows w) (w+1)).symm) := by
  simpa only [flagMove_basis, cleanOccurrences_basis, relabel_basis] using intervalFlags_clean w (basis u)

private theorem gather_basis (w : ℕ) (x : ReadoutLogical w → Bool) :
    run (readoutGather w) (cleanInput (A := ReadoutScratch w) (basis x)) =
      cleanInput (basis (readoutGatherMove w x)) := by
  let ux := extractGather x
  let vx : GatherSpectator w → Bool := Sum.elim (fun i => x (.inl (.inl i))) (fun _ => false)
  let e := layout (clauseRows w) (gatherRows w) (w+1)
  let q := readoutGatherLayout w
  have chart (v : ReadoutLogical w → Bool) :
      Sum.elim (wordWithOccurrences w (extractGather v) ∘ e.symm)
        (Sum.elim (fun i => v (.inl (.inl i))) (fun _ => false)) ∘ q.symm =
        zeroExtend (A := ReadoutScratch w) v := by
    funext j
    rcases j with ((i|f)|j)|(a|b) <;>
      simp [e,q,readoutGatherLayout,gatherWiring,Function.comp_def,wordWithOccurrences,extractGather,zeroExtend]
  have extract : extractGather (readoutGatherMove w x) = flagMove w (extractGather x) := by
    funext j
    cases j <;> rfl
  have before := chart x
  have after := chart (readoutGatherMove w x)
  rw [extract] at after
  change Sum.elim (wordWithOccurrences w ux ∘ e.symm) vx ∘ q.symm = _ at before
  change Sum.elim (wordWithOccurrences w (flagMove w ux) ∘ e.symm) vx ∘ q.symm = _ at after
  rw [clean_basis,clean_basis,← before,← after,← relabel_basis,← relabel_basis,readoutGather,
    tensor_basis,tensor_basis,rename_run,parallel_run,run_nil,gather_basis_stage,
    ← tensor_basis,← tensor_basis]

private theorem readoutGatherMove_involutive (w : ℕ) : Function.Involutive (readoutGatherMove w) := by
  intro x
  funext j
  cases j with
  | inl z => rfl
  | inr j =>
    have e : extractGather (readoutGatherMove w x) = flagMove w (extractGather x) := by
      funext i
      cases i <;> rfl
    change flagMove w (extractGather (readoutGatherMove w x)) (.inr j) = x (.inr j)
    rw [e,flagMove_involutive]
    rfl

theorem readoutGather_exact (w : ℕ) (ψ : Ket (ReadoutLogical w)) :
    run (readoutGather w) (cleanInput (A := ReadoutScratch w) ψ) =
      cleanInput (ψ ∘ readoutGatherMove w) :=
  of_basis _ (readoutGatherMove_involutive w).toPerm (gather_basis w) ψ

/-- Read every loaded clause row, XOR the interval targets, and erase the clause scratch. -/
@[no_expose] noncomputable def intervalReadout (w : ℕ) : Program (ReadoutLogical w ⊕ ReadoutScratch w) :=
  fullReadoutProgram w ++ readoutGather w ++ fullReadoutProgram w

@[no_expose] noncomputable def intervalReadoutMove (w : ℕ) :
    (ReadoutLogical w → Bool) → (ReadoutLogical w → Bool) :=
  fullReadoutMove w ∘ readoutGatherMove w ∘ fullReadoutMove w

theorem intervalReadout_exact (w : ℕ) (ψ : Ket (ReadoutLogical w)) :
    run (intervalReadout w) (cleanInput (A := ReadoutScratch w) ψ) =
      cleanInput (ψ ∘ intervalReadoutMove w) := by
  simp only [intervalReadout,run_append,fullReadoutProgram_exact,readoutGather_exact,intervalReadoutMove]
  rfl

theorem intervalReadout_basis (w : ℕ) (x : ReadoutLogical w → Bool) :
    run (intervalReadout w) (cleanInput (A := ReadoutScratch w) (basis x)) =
      cleanInput (basis (intervalReadoutMove w x)) := by
  have inv : Function.Involutive (intervalReadoutMove w) := by
    intro y
    simp only [intervalReadoutMove,Function.comp_apply]
    rw [fullReadoutMove_involutive,readoutGatherMove_involutive,fullReadoutMove_involutive]
  rw [intervalReadout_exact]
  congr 1
  classical
  funext y
  have eq : intervalReadoutMove w y = x ↔ y = intervalReadoutMove w x :=
    ⟨fun h => by rw [← h, inv], fun h => by rw [h, inv]⟩
  simp [basis,eq]

theorem intervalReadout_preserves (w : ℕ) (x : ReadoutLogical w → Bool)
    (j : Fin (literalWires w) ⊕ Fin (clauseRows w)) :
    intervalReadoutMove w x (.inl j) = x (.inl j) := by
  have equal : (fun z => readoutGatherMove w (fullReadoutMove w x) (.inl z)) =
      fun z => fullReadoutMove w x (.inl z) := rfl
  have h (a b : ReadoutLogical w → Bool) (hh : ∀ z, a (.inl z) = b (.inl z)) :
      fullReadoutMove w a (.inl j) = fullReadoutMove w b (.inl j) := by
    cases j <;> simp [fullReadoutMove,hh]
  change fullReadoutMove w (readoutGatherMove w (fullReadoutMove w x)) (.inl j) = _
  rw [h _ _ (congrFun equal),fullReadoutMove_involutive]

theorem intervalReadout_target_xor (w : ℕ) (a : Fin (literalWires w) ⊕ Fin (clauseRows w) → Bool)
    (b : Fin (w+1) → Bool) (i : Fin (w+1)) :
    intervalReadoutMove w (Sum.elim a b) (.inr i) =
      xor (b i) (intervalReadoutMove w (Sum.elim a (fun _ => false)) (.inr i)) := by
  change flagMove w (extractGather (fullReadoutMove w (Sum.elim a b))) (.inr i) =
    xor (b i) (flagMove w (extractGather (fullReadoutMove w (Sum.elim a (fun _ => false)))) (.inr i))
  simp [flagMove,extractGather,fullReadoutMove] <;> rfl

theorem intervalReadout_depth (w : ℕ) : depth (intervalReadout w) ≤
    40 * ShorCountingReadout.height w + 59 := by
  have g : depth (readoutGather w) = 5 := by
    simp only [readoutGather,depth,List.length_map]
    change depth (parallel (intervalFlagsProgram w) ([] : Program (GatherSpectator w))) = 5
    rw [parallel_depth,intervalFlagsProgram_depth]
    rfl
  have r := fullReadoutProgram_depth w
  simp only [intervalReadout,depth,List.length_append]
  change depth (fullReadoutProgram w) + depth (readoutGather w) + depth (fullReadoutProgram w) ≤ _
  omega

/-- Each clause reserves one readout layout, alongside the gather slots and targets. -/
theorem intervalReadout_width (w : ℕ) :
    Fintype.card (ReadoutLogical w ⊕ ReadoutScratch w) ≤
      clauseRows w * (5*(w+1)) + gatherWires w + (w+1) := by
  have h := Nat.mul_le_mul_left (clauseRows w) (ShorCountingReadout.program_width w)
  simp only [ReadoutLogical,ReadoutScratch,Logical,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_unit,Fintype.card_prod,Nat.mul_add,Nat.mul_one] at h ⊢
  omega

open ShorUniform Exact.ShorModExp Exact.DyadicCatalysis

/-- The post-scatter word with the clause and interval targets initialized to zero. -/
def loadedIntervalWord (src : Source) (x : Fin src.paddedWidth → Bool) :
    ReadoutLogical src.paddedWidth → Bool :=
  Sum.elim (Sum.elim (loadedLiteral src x) (fun _ => false)) (fun _ => false)

/-- The physical full readout on loaded rows produces the genuine remainder-selection bank. -/
theorem intervalReadout_loaded (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool)
    (subtotal : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat) :
    (fun j => intervalReadoutMove src.paddedWidth (loadedIntervalWord src (padIntervalData s)) (.inr j)) =
      ShorCorrectionSchedule.paddedFlags src (oddBankSize src.crtBound) _ s := by
  let w := src.paddedWidth
  let E : Fin (w+1) × Fin w ≃ Fin (clauseRows w) := finProdFinEquiv
  let x := loadedIntervalWord src (padIntervalData s)
  have extract : extractGather (fullReadoutMove w x) =
      Sum.elim (fun i => loadedClauseFlag src (padIntervalData s) (E.symm i).1 (E.symm i).2)
        (fun _ => false) := by
    funext j
    rcases j with q|j
    · obtain ⟨⟨k,p⟩,rfl⟩ := E.surjective q
      simp only [extractGather,Sum.elim_inl,Equiv.symm_apply_apply,fullReadoutMove,loadedIntervalWord,
        x,Sum.elim_inr,Bool.false_xor]
      rw [loadedClauseFlag_eval]
      exact decide_eq_decide.mpr (loadedLiteral_all_iff src (padIntervalData s) k p)
    · rfl
  change (fun j => flagMove w (extractGather (fullReadoutMove w x)) (.inr j)) = _
  rw [extract]
  exact gatheredFlags_eq_padded src a valid s subtotal

theorem readoutGatherLayout_literal (w : ℕ) (i : Fin (literalWires w)) :
    (readoutGatherLayout w).symm (.inl (.inl (.inl i))) = .inr (.inl i) := by
  rw [readoutGatherLayout]
  simp [gatherWiring]

theorem readoutGatherLayout_work (w : ℕ) (i : Fin (clauseRows w) × RowScratch w) :
    (readoutGatherLayout w).symm (.inr (.inl i)) = .inr (.inr i) := by
  rw [readoutGatherLayout]
  simp [gatherWiring]

theorem readoutGatherLayout_clause (w : ℕ) (r : Fin (clauseRows w)) :
    readoutGatherLayout w (.inl (layout (clauseRows w) (gatherRows w) (w+1) (.inl r))) =
      .inl (.inl (.inr r)) := by
  rw [readoutGatherLayout]
  simp [gatherWiring]

theorem readoutGatherLayout_target (w : ℕ) (i : Fin (w+1)) :
    readoutGatherLayout w (.inl (layout (clauseRows w) (gatherRows w) (w+1) (.inr (.inl i)))) =
      .inl (.inr i) := by
  rw [readoutGatherLayout]
  simp [gatherWiring]

theorem readoutGather_def (w : ℕ) : readoutGather w =
    (parallel (intervalFlagsProgram w) ([] : Program (GatherSpectator w))).map
      (Layer.rename (readoutGatherLayout w).toEmbedding) := by rw [readoutGather]

theorem intervalReadout_def (w : ℕ) :
    intervalReadout w = fullReadoutProgram w ++ readoutGather w ++ fullReadoutProgram w := by rw [intervalReadout]

theorem intervalReadoutMove_def (w : ℕ) :
    intervalReadoutMove w = fullReadoutMove w ∘ readoutGatherMove w ∘ fullReadoutMove w := by
  rw [intervalReadoutMove]

end DepthReduction.Uniform.ShorIntervalSource
