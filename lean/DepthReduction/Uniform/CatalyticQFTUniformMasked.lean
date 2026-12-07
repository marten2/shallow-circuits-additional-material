module

public import DepthReduction.Uniform.CatalyticQFTUniformMaskedCore
public import DepthReduction.Uniform.CatalyticQFTUniformDecoder
public import DepthReduction.Uniform.CatalyticQFTUniformCRT

/-! # Strict-Logspace Constant-Depth Uniform Masked Catalytic QFT

Delivers **Deliverable 1** (`catalyticQFT_masked_uniform`):
- `emitMaskedCatalyticQFT (nQ : Query) : Transducer`: strict-logspace, constant-depth (`≤ H₀`),
  polynomial-width emitter for ALL `n : ℕ` (handling `n = 0, 1` directly with `p_coeff = 1` and
  `n = k + 2 ≥ 2` via the 27-band flat layout of `Exact.CatalyticQFT.maskRoutedProgram`).
- `catalyticQFTMaskedTransducer : Transducer`: zero-advice emitter reading `n := t.length`.
- `catalyticQFTMaskedInvTransducer : Transducer`: zero-advice strict-logspace compact inverse
  emitter (`MainUniform.compileStep.comp (emitInverseCompact catalyticQFTMaskedTransducer)`),
  also constant-depth `≤ H₀`.
- `catalyticQFT_masked_workspace` and `catalyticQFT_masked_uniform`. -/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ArithmeticUniform
open Exact.CatalyticQFT Exact.DyadicCatalysis Exact.SubtractionPreparation
open Exact.ThresholdLayer (writeMove)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-! ## Section 1: Permutation invariance of `allH`, coordinate equivalences, and clean-prefix bridge -/

/-- Reordering the wires of a Hadamard layer along any permutation `π : Fin T ≃ Fin T` does not
change its unitary action. -/
theorem allH_rename_perm {T W : ℕ} (π : Fin T ≃ Fin T) (e : Fin T ↪ Fin W) (ψ : Ket (Fin W)) :
    run ([Seed.Native.allH T].map (Layer.rename (π.toEmbedding.trans e))) ψ =
      run ([Seed.Native.allH T].map (Layer.rename e)) ψ := by
  funext x
  rw [allH_rename_apply, allH_rename_apply]
  congr 1
  let eA : (Fin T → Bool) ≃ (Fin T → Bool) := Equiv.arrowCongr π (Equiv.refl Bool)
  rw [← Equiv.sum_comp eA.symm]
  apply Finset.sum_congr rfl
  intro a _
  have ha_eq : eA.symm a = a ∘ π := rfl
  rw [ha_eq]
  refine congrArg₂ (· * ·) ?_ ?_
  · apply congrArg ψ; funext q
    by_cases hmem : ∃ j : Fin T, e j = q
    · have hmem' : ∃ j : Fin T, (π.toEmbedding.trans e) j = q :=
        ⟨π.symm hmem.choose, by simp [hmem.choose_spec]⟩
      rw [dite_eq_left hmem', dite_eq_left hmem]
      have hc : π hmem'.choose = hmem.choose := e.injective (hmem'.choose_spec.trans hmem.choose_spec.symm)
      exact congrArg a hc
    · have hmem' : ¬ ∃ j : Fin T, (π.toEmbedding.trans e) j = q := by
        rintro ⟨j, hj⟩; exact hmem ⟨π j, hj⟩
      rw [dite_eq_right hmem', dite_eq_right hmem]
  · simp only [Seed.Native.character, Function.comp_apply]
    exact Equiv.prod_comp π (fun j : Fin T => Slots.phase (a j && x (e j)))

/-- Generic transport of a flat `cleanPrefix` permutation certificate on `Fin W` across a prefix-
preserving equivalence `e : A ⊕ Fin (W - k) ≃ Fin W` into a `cleanInput` certificate on `A ⊕ Fin (W - k)`. -/
theorem cleanPrefix_to_cleanInput {A : Type} [DecidableEq A] {k W : ℕ} (fits : k ≤ W)
    (eA : A ≃ Fin k) (e : A ⊕ Fin (W - k) ≃ Fin W)
    (hL : ∀ a : A, (e (.inl a)).val = (eA a).val)
    (hR : ∀ r : Fin (W - k), (e (.inr r)).val = k + r.val)
    (p : Program (Fin W)) (fFlat : (Fin k → Bool) → (Fin k → Bool))
    (fStruct : (A → Bool) → (A → Bool))
    (hf : ∀ x : Fin k → Bool, fFlat x ∘ eA = fStruct (x ∘ eA))
    (hp : ∀ φ : Ket (Fin k), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ fFlat)) :
    ∀ φ : Ket A,
      run (p.map (Layer.rename e.symm.toEmbedding)) (cleanInput φ) = cleanInput (φ ∘ fStruct) := by
  intro φ
  have hrel (ψ : Ket A) :
      relabel e (cleanInput (A := Fin (W - k)) ψ) = cleanPrefix fits (relabel eA ψ) := by
    funext x
    simp only [relabel, cleanInput, cleanPrefix, Function.comp_apply, writePrefixClean_iff]
    have hc : (∀ r : Fin (W - k), x (e (.inr r)) = false) ↔ (∀ q : Fin W, k ≤ q.val → x q = false) := by
      constructor
      · intro h q hq
        have hq_eq : q = e (.inr ⟨q.val - k, by have := q.isLt; omega⟩) :=
          Fin.ext (by rw [hR]; dsimp; omega)
        rw [hq_eq]; exact h _
      · intro h r; exact h (e (.inr r)) (by rw [hR]; omega)
    by_cases hxc : ∀ r : Fin (W - k), x (e (.inr r)) = false
    · rw [ite_eq_left hxc, ite_eq_left (hc.mp hxc)]
      apply congrArg ψ; funext a
      apply congrArg x; apply Fin.ext
      rw [hL a, writePrefixLayout_left_val]
    · rw [ite_eq_right hxc, ite_eq_right (fun h => hxc (hc.mpr h))]
  rw [rename_equiv_run]
  have hsymm : e.symm.symm = e := rfl
  rw [hsymm, hrel φ, hp (relabel eA φ)]
  have hcomp : relabel eA φ ∘ fFlat = relabel eA (φ ∘ fStruct) := by
    funext x; dsimp only [relabel, Function.comp_apply]
    exact congrArg φ (hf x)
  rw [hcomp, ← hrel (φ ∘ fStruct)]
  funext u; simp [relabel, Function.comp_def]

/-- Flat coordinate equivalence `Transcript n s ≃ Fin (n * (2 * s))` matching `transcriptIndex`. -/
def transcriptFlatEquiv (n s : ℕ) : Transcript n s ≃ Fin (n * (2 * s)) :=
  { toFun := fun p => ⟨transcriptIndex s p.1.val p.2.1 p.2.2.val, transcriptIndex_lt p.1 p.2.1 p.2.2⟩
    invFun := fun q =>
      have hs : 0 < s := by by_contra h0; simp [show s = 0 by omega] at q; exact q.elim0
      have h2s : 0 < 2 * s := by omega
      let j : Fin n := ⟨q.val / (2 * s), (Nat.div_lt_iff_lt_mul h2s).mpr q.isLt⟩
      let rem := q.val % (2 * s)
      let b : Bool := decide (s ≤ rem)
      let i : Fin s := ⟨if s ≤ rem then rem - s else rem, by
        have hrem : rem < 2 * s := Nat.mod_lt q.val h2s
        split_ifs <;> omega⟩
      (j, b, i)
    left_inv := by
      rintro ⟨j, b, i⟩
      have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have h2s : 0 < 2 * s := by omega
      have hrem_lt : b.toNat * s + i.val < 2 * s := by cases b <;> simp <;> have := i.isLt <;> omega
      have hdiv : transcriptIndex s j.val b i.val / (2 * s) = j.val := by
        unfold transcriptIndex
        rw [Nat.add_assoc, Nat.mul_comm j.val (2 * s), Nat.mul_add_div h2s,
          Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      have hmod : transcriptIndex s j.val b i.val % (2 * s) = b.toNat * s + i.val := by
        unfold transcriptIndex
        rw [Nat.add_assoc, Nat.mul_comm j.val (2 * s), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      refine Prod.ext (Fin.ext hdiv) (Prod.ext ?_ (Fin.ext ?_))
      · dsimp only; rw [hmod]; cases b <;> simp [show ¬ (s ≤ i.val) by have := i.isLt; omega]
      · dsimp only; rw [hmod]; cases b <;> simp [show ¬ (s ≤ i.val) by have := i.isLt; omega]
    right_inv := by
      intro q
      have hs : 0 < s := by by_contra h0; simp [show s = 0 by omega] at q; exact q.elim0
      have h2s : 0 < 2 * s := by omega
      apply Fin.ext
      dsimp only [transcriptIndex]
      have hdm := Nat.div_add_mod' q.val (2 * s)
      by_cases hle : s ≤ q.val % (2 * s)
      · rw [decide_eq_true hle, ite_eq_left hle]; simp only [Bool.toNat_true, one_mul]; omega
      · rw [decide_eq_false hle, ite_eq_right hle]; simp only [Bool.toNat_false, zero_mul, add_zero]; omega }

@[simp] theorem transcriptFlatEquiv_val (n s : ℕ) (p : Transcript n s) :
    (transcriptFlatEquiv n s p).val = transcriptIndex s p.1.val p.2.1 p.2.2.val := rfl

/-- Matching `finProdFinEquiv.symm : Fin ((s + s) * n) ≃ Fin (s + s) × Fin n` with
`maskBatchLayout` and `transcriptFlatEquiv`: index `t = r * n + bit` maps to
`(n - 1 - bit) * (2 * s) + r`. -/
theorem batchToTranscriptFlat_val (n s : ℕ) (t : Fin ((s + s) * n)) :
    (transcriptFlatEquiv n s ((maskBatchLayout n s).symm (finProdFinEquiv.symm t))).val =
      (n - 1 - t.val % n) * (2 * s) + t.val / n := by
  have hn : 0 < n := by by_contra h0; simp [show n = 0 by omega] at t; exact t.elim0
  have hs : 0 < s := by by_contra h0; simp [show s = 0 by omega] at t; exact t.elim0
  let p := finProdFinEquiv.symm t
  have hp1 : p.1.val = t.val / n := rfl
  have hp2 : p.2.val = t.val % n := rfl
  rw [transcriptFlatEquiv_val]
  dsimp only [maskBatchLayout, Equiv.symm_trans_apply, Equiv.prodComm_symm, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.prodComm_apply, Prod.map_apply, Equiv.coe_refl]
  change (Fin.rev p.2).val * (2 * s) +
      ((Equiv.boolProdEquivSum (Fin s)).symm (finSumFinEquiv.symm p.1)).1.toNat * s +
      ((Equiv.boolProdEquivSum (Fin s)).symm (finSumFinEquiv.symm p.1)).2.val = _
  rw [Fin.val_rev, show n - (p.2.val + 1) = n - 1 - p.2.val by omega, hp2, ← hp1]
  have hsum : ((Equiv.boolProdEquivSum (Fin s)).symm (finSumFinEquiv.symm p.1)).1.toNat * s +
      ((Equiv.boolProdEquivSum (Fin s)).symm (finSumFinEquiv.symm p.1)).2.val = p.1.val := by
    rcases h : finSumFinEquiv.symm p.1 with i | i
    · have hp1' : p.1.val = i.val := by
        have h1 := congrArg Fin.val (finSumFinEquiv.apply_symm_apply p.1)
        rw [h] at h1; simpa using h1.symm
      simp [Equiv.boolProdEquivSum, hp1']
    · have hp1' : p.1.val = s + i.val := by
        have h1 := congrArg Fin.val (finSumFinEquiv.apply_symm_apply p.1)
        rw [h] at h1; simpa [Nat.add_comm] using h1.symm
      simp [Equiv.boolProdEquivSum, hp1']
  omega

/-- Flat-to-structured equivalence for one `MaskEstimatorWire n s (Fin decScr)`. -/
def decoderFlatEquiv (n s W_dec : ℕ) (fits : n * (2 * s) + n ≤ W_dec) :
    MaskEstimatorWire n s (Fin (W_dec - (n * (2 * s) + n))) ≃ Fin W_dec :=
  (((Equiv.sumCongr (transcriptFlatEquiv n s) (Equiv.refl (Fin n))).trans finSumFinEquiv).sumCongr
    (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega)))

/-- Flat-to-structured equivalence for `(QuotientInput n ⊕ QuotientOutput n) ⊕ Fin crtScr`. -/
def quotientFlatEquiv (n W_crt : ℕ) (fits : 3 * n + 1 ≤ W_crt) :
    ((QuotientInput n ⊕ QuotientOutput n) ⊕ Fin (W_crt - (3 * n + 1))) ≃ Fin W_crt :=
  let eIn : QuotientInput n ≃ Fin (2 * n) := wordsEquiv n
  let eOut : QuotientOutput n ≃ Fin (n + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv
  (((Equiv.sumCongr eIn eOut).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Flat-to-structured equivalence for `(Words n ⊕ Fin n) ⊕ Fin prodScr`. -/
def prodFlatEquiv (n W_prod : ℕ) (fits : 3 * n ≤ W_prod) :
    ((Words n ⊕ Fin n) ⊕ Fin (W_prod - 3 * n)) ≃ Fin W_prod :=
  (((Equiv.sumCongr (wordsEquiv n) (Equiv.refl (Fin n))).trans finSumFinEquiv).sumCongr
    (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega)))

/-- Flat-to-structured equivalence for `(MaskSamples n L ⊕ Fin n) ⊕ Fin seScr`. -/
def seFlatEquiv (n L W_se : ℕ) (fits : n + L * n + n ≤ W_se) :
    ((MaskSamples n L ⊕ Fin n) ⊕ Fin (W_se - (n + L * n + n))) ≃ Fin W_se :=
  let eMS : MaskSamples n L ≃ Fin (n + L * n) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv
  (((Equiv.sumCongr eMS (Equiv.refl (Fin n))).trans finSumFinEquiv).sumCongr
    (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega)))

def seFlatEquiv2 (n s W_se : ℕ) (fits : n + (2 * s) * n + n ≤ W_se) :
    ((MaskSamples n (s + s) ⊕ Fin n) ⊕ Fin (W_se - (n + (2 * s) * n + n))) ≃ Fin W_se :=
  (Equiv.sumCongr (Equiv.refl _) (finCongr (by rw [two_mul]))).trans
    (seFlatEquiv n (s + s) W_se (by simpa [two_mul] using fits))

private theorem allH_rename_cast {M N W : ℕ} (h : M = N) (π : Fin M ≃ Fin N) (e : Fin N ↪ Fin W) :
    [Seed.Native.allH M].map (Layer.rename (π.toEmbedding.trans e)) =
      [Seed.Native.allH N].map (Layer.rename (((finCongr h.symm).trans π).toEmbedding.trans e)) := by
  subst h; rfl

private theorem cleanPrefix_seFlatEquiv2_aux {n s L W_se : ℕ} (hL : L = s + s)
    (fitsSE : n + L * n + n ≤ W_se) (pSE : Program (Fin W_se))
    (hSE_act : ∀ φ : Ket (Fin (n + L * n + n)),
      run pSE (cleanPrefix fitsSE φ) = cleanPrefix fitsSE (φ ∘ sampleExponentWord n L)) :
    ∀ φ : Ket (MaskSamples n (s + s) ⊕ Fin n),
      run (pSE.map (Layer.rename (((Equiv.sumCongr (Equiv.refl (MaskSamples n (s + s) ⊕ Fin n))
          (finCongr (show W_se - (n + L * n + n) = W_se - (n + (s + s) * n + n) by rw [hL]))).trans
          (seFlatEquiv n (s + s) W_se (by simpa [hL] using fitsSE))).symm.toEmbedding))) (cleanInput φ) =
        cleanInput (φ ∘ writeMove (sampleExponent n (s + s))) := by
  subst hL
  have h1 : (Equiv.sumCongr (Equiv.refl (MaskSamples n (s + s) ⊕ Fin n))
      (finCongr (rfl : W_se - (n + (s + s) * n + n) = W_se - (n + (s + s) * n + n)))).trans
      (seFlatEquiv n (s + s) W_se fitsSE) = seFlatEquiv n (s + s) W_se fitsSE := by
    ext u; rcases u with (i | p) | r <;> rfl
  rw [h1]
  exact cleanPrefix_to_cleanInput fitsSE
    (((Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv)
      (Equiv.refl (Fin n))).trans finSumFinEquiv).trans (finCongr (by omega)))
    (seFlatEquiv n (s + s) W_se fitsSE)
    (fun a => by rcases a with (i | p) | i <;> simp [seFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right])
    (fun r => by simp [seFlatEquiv, finSumFinEquiv_apply_right])
    pSE (sampleExponentWord n (s + s)) (writeMove (sampleExponent n (s + s)))
    (fun x => by
      funext u; rcases u with (i | p) | i
      · simp [sampleExponentWord, writeMove, finSumFinEquiv_apply_left, show ¬ (n + (s + s) * n ≤ i.val) by omega]
      · have hp : p.2.val + n * p.1.val < (s + s) * n := by
          simpa using (finProdFinEquiv p).isLt
        simp [sampleExponentWord, writeMove, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          show ¬ (s + s) * n ≤ p.2.val + n * p.1.val by omega]
      · have hse := sampleExponentWord_eq_sampleExponent n (s + s) x i
        have hfin : (Fin.cast (by omega) (Fin.natAdd (n + (s + s) * n) (id i)) :
            Fin (n + (s + s) * n + n)) = ⟨n + (s + s) * n + i.val, by omega⟩ := Fin.ext rfl
        simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl,
          Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply, writeMove, Sum.elim_inr]
        rw [hfin, hse]
        congr 2; funext q; rcases q with j | p
        · exact congrArg x (Fin.ext rfl)
        · exact congrArg x (Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, Nat.mul_comm, Nat.add_comm])))
    hSE_act

theorem cleanPrefix_seFlatEquiv2 {n s W_se : ℕ} (fitsSE : n + (2 * s) * n + n ≤ W_se)
    (pSE : Program (Fin W_se))
    (hSE_act : ∀ φ : Ket (Fin (n + (2 * s) * n + n)),
      run pSE (cleanPrefix fitsSE φ) = cleanPrefix fitsSE (φ ∘ sampleExponentWord n (2 * s))) :
    ∀ φ : Ket (MaskSamples n (s + s) ⊕ Fin n),
      run (pSE.map (Layer.rename (seFlatEquiv2 n s W_se fitsSE).symm.toEmbedding)) (cleanInput φ) =
        cleanInput (φ ∘ writeMove (sampleExponent n (s + s))) :=
  cleanPrefix_seFlatEquiv2_aux (two_mul s) fitsSE pSE hSE_act

/-! ## Section 2: Local uniform emitters (`emitOddMaskLocal`, `emitBatchPrepLocal`) -/

/-- Strict-logspace 6-clock odd-mask duplicate emitter on `Fin (2 * n)` (`n ≥ 2`). -/
def emitOddMaskLocal (nQ : Query) : Transducer :=
  let n := constQ nQ
  let W := mulQ (smallQuery 2) n
  let x0 := emitMaskX W (fun q => chooseEqQ q (smallQuery 0) (smallQuery 1) (smallQuery 0))
  let hTail := emitRangeH W (smallQuery 1) (subQ n (smallQuery 1))
  let copy := emitCNOTClock W n id (fun j => addQ n j) (fun _ => smallQuery 1)
  serialGen x0 (serialGen hTail copy)

theorem emitOddMaskLocal_read (nQ : Query) (t : Input) {k : ℕ}
    (hn : nQ.eval t 0 = k + 2) :
    ∃ pOdd : Program (Fin (2 * (k + 2))),
      read ((emitOddMaskLocal nQ).output t).toList = some ⟨2 * (k + 2), pOdd⟩ ∧
      depth pOdd = 6 ∧
      run (pOdd.map (Layer.rename (wordsEquiv (k + 2)).symm.toEmbedding)) (basis (fun _ => false)) =
        fun x => if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet (k + 1) (x ∘ Sum.inl) else 0 := by
  let n := k + 2
  let n_Q := constQ nQ
  let W_Q := mulQ (smallQuery 2) n_Q
  have hQ (i : ℕ) : n_Q.eval t i = n ∧ W_Q.eval t i = 2 * n := by
    have h1 : n_Q.eval t i = n := by rw [constQ_eval, hn]
    exact ⟨h1, by simp only [W_Q, mulQ_eval, smallQuery_eval, h1]⟩
  let mask0 : Fin (2 * n) → Bool := fun q => decide (q.val = 0)
  obtain ⟨pX, hX_read, hX_dep, _, hX_act⟩ := emitMaskX_read W_Q
    (fun q => chooseEqQ q (smallQuery 0) (smallQuery 1) (smallQuery 0)) t mask0 (hQ 0).2
    (fun gQ i _ => by
      simp only [chooseEqQ_eval, smallQuery_eval, mask0]
      by_cases h0 : gQ.eval t i = 0 <;> simp [h0])
  let eTail : Fin (n - 1) ↪ Fin (2 * n) :=
    ⟨fun j => ⟨1 + j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hH_read : read ((emitRangeH W_Q (smallQuery 1) (subQ n_Q (smallQuery 1))).output t).toList =
      some ⟨2 * n, [Seed.Native.allH (n - 1)].map (Layer.rename eTail)⟩ :=
    emitRangeH_read W_Q (smallQuery 1) (subQ n_Q (smallQuery 1)) t (hQ 0).2 (smallQuery_eval 1 t 0)
      (by simp only [subQ_eval, (hQ 0).1, smallQuery_eval]) (by omega)
  let pH := [Seed.Native.allH (n - 1)].map (Layer.rename eTail)
  obtain ⟨pCN, hCN_read, hCN_dep, _, hCN_act⟩ := emitCNOTClock_action W_Q n_Q id
    (fun j => addQ n_Q j) (fun _ => smallQuery 1) t id (fun j => n + j) (fun _ => true)
    (hQ 0).2 (hQ 0).1 (fun _ _ _ => rfl) (fun gQ i _ => by simp only [addQ_eval, (hQ i).1])
    (fun _ i _ => smallQuery_eval 1 t i) (fun j hj => by dsimp; omega) (fun j hj => by omega)
    (fun j hj => by dsimp; omega) (fun j1 j2 h1 h2 hne => ⟨hne, by dsimp; omega, by dsimp; omega, by omega⟩)
  let pOdd := pX ++ (pH ++ pCN)
  have hOdd_read : read ((emitOddMaskLocal nQ).output t).toList = some ⟨2 * n, pOdd⟩ :=
    serialGen_read _ _ t (2 * n) _ _ hX_read (serialGen_read _ _ t (2 * n) _ _ hH_read hCN_read)
  have hOdd_dep : depth pOdd = 6 := by
    simp only [pOdd, pH, depth, List.length_append, List.length_map, List.length_singleton]
    have d1 : pX.length = 4 := hX_dep
    have d2 : pCN.length = 1 := hCN_dep
    omega
  refine ⟨pOdd, hOdd_read, hOdd_dep, ?_⟩
  have hb0 : relabel (wordsEquiv n) (basis (fun _ : Words n => false)) = basis (fun _ : Fin (2 * n) => false) := by
    funext w; simp [relabel, basis, show w ∘ wordsEquiv n = (fun _ => false) ↔ w = (fun _ => false) from
      ⟨fun h => funext fun q => by simpa using congrFun h ((wordsEquiv n).symm q), fun h => by simp [h]⟩]
  rw [rename_equiv_run]
  have hsymm : (wordsEquiv n).symm.symm = wordsEquiv n := rfl
  rw [hsymm, hb0]
  have hflat (w : Fin (2 * n) → Bool) :
      run pOdd (basis (fun _ : Fin (2 * n) => false)) w =
        if (∀ j : Fin n, w ⟨j.val, by omega⟩ = w ⟨n + j.val, by omega⟩) then
          if w ⟨0, by omega⟩ = true then Slots.scale ^ (k + 1) else 0
        else 0 := by
    dsimp only [pOdd]
    rw [run_append, run_append, hX_act, hCN_act]
    let fCN : (Fin (2 * n) → Bool) → Fin (2 * n) → Bool := fun y q =>
      if h : ∃ g : Fin n, true = true ∧ n + g.val = q.val then
        xor (y q) (y ⟨id h.choose.val, by have := h.choose.isLt; dsimp; omega⟩)
      else y q
    have hfCN_lo (y : Fin (2 * n) → Bool) (j : Fin n) : fCN y ⟨j.val, by omega⟩ = y ⟨j.val, by omega⟩ := by
      have hno : ¬ ∃ g : Fin n, true = true ∧ n + g.val = j.val := by rintro ⟨g, _, h⟩; omega
      dsimp only [fCN]; rw [dite_eq_right hno]
    have hfCN_hi (y : Fin (2 * n) → Bool) (j : Fin n) :
        fCN y ⟨n + j.val, by omega⟩ = xor (y ⟨n + j.val, by omega⟩) (y ⟨j.val, by omega⟩) := by
      have hex : ∃ g : Fin n, true = true ∧ n + g.val = n + j.val := ⟨j, rfl, rfl⟩
      dsimp only [fCN]; rw [dite_eq_left hex]
      have hch : id hex.choose.val = j.val := by have := hex.choose_spec.2; dsimp; omega
      exact congrArg (xor _) (congrArg y (Fin.ext hch))
    change run pH (basis (fun _ : Fin (2 * n) => false) ∘ maskFlipWord mask0) (fCN w) = _
    dsimp only [pH]
    rw [allH_rename_apply]
    have hnm1 : n - 1 = k + 1 := by omega
    let y := fCN w
    change Slots.scale ^ (n - 1) * ∑ a : Fin (n - 1) → Bool,
        basis (fun _ : Fin (2 * n) => false) (maskFlipWord mask0
          (fun q => if h : ∃ j : Fin (n - 1), eTail j = q then a h.choose else y q)) *
        Seed.Native.character a (y ∘ eTail) = _
    have hcond : (y ⟨0, by omega⟩ = true ∧ ∀ j : Fin n, y ⟨n + j.val, by omega⟩ = false) ↔
        ((∀ j : Fin n, w ⟨j.val, by omega⟩ = w ⟨n + j.val, by omega⟩) ∧ w ⟨0, by omega⟩ = true) := by
      constructor
      · rintro ⟨h0, hhi⟩
        have hw0 : w ⟨0, by omega⟩ = true := by dsimp only [y] at h0; rwa [hfCN_lo w ⟨0, by omega⟩] at h0
        refine ⟨fun j => ?_, hw0⟩
        have hj := hhi j
        rw [show y ⟨n + j.val, by omega⟩ = xor (w ⟨n + j.val, by omega⟩) (w ⟨j.val, by omega⟩) from hfCN_hi w j] at hj
        generalize hb1 : w ⟨j.val, by omega⟩ = b1 at hj ⊢
        generalize hb2 : w ⟨n + j.val, by omega⟩ = b2 at hj ⊢
        cases b1 <;> cases b2 <;> simp_all
      · rintro ⟨heq, hw0⟩
        refine ⟨by dsimp only [y]; rwa [hfCN_lo w ⟨0, by omega⟩], fun j => ?_⟩
        rw [show y ⟨n + j.val, by omega⟩ = xor (w ⟨n + j.val, by omega⟩) (w ⟨j.val, by omega⟩) from hfCN_hi w j, ← heq j]
        cases w ⟨j.val, by omega⟩ <;> rfl
    by_cases hc : y ⟨0, by omega⟩ = true ∧ ∀ j : Fin n, y ⟨n + j.val, by omega⟩ = false
    · obtain ⟨heq, hw0⟩ := hcond.mp hc
      rw [ite_eq_left heq, ite_eq_left hw0]
      rw [Finset.sum_eq_single (fun _ : Fin (n - 1) => false)]
      · have hzero : maskFlipWord mask0
            (fun q : Fin (2 * n) => if h : ∃ j : Fin (n - 1), eTail j = q then false else y q) =
            fun _ => false := by
          funext q
          by_cases hq0 : q.val = 0
          · have hno : ¬ ∃ j : Fin (n - 1), eTail j = q := by rintro ⟨j, rfl⟩; dsimp [eTail] at hq0; omega
            dsimp [maskFlipWord, mask0]; rw [ite_eq_right hno, decide_eq_true hq0]
            have hq_eq : q = ⟨0, by omega⟩ := Fin.ext hq0
            rw [hq_eq, hc.1]; rfl
          · by_cases hq1 : q.val < n
            · have hex : ∃ j : Fin (n - 1), eTail j = q := ⟨⟨q.val - 1, by omega⟩, Fin.ext (by dsimp [eTail]; omega)⟩
              dsimp [maskFlipWord, mask0]; rw [ite_eq_left hex, decide_eq_false hq0]; rfl
            · have hno : ¬ ∃ j : Fin (n - 1), eTail j = q := by rintro ⟨j, rfl⟩; have := j.isLt; dsimp [eTail] at hq1; omega
              dsimp [maskFlipWord, mask0]; rw [ite_eq_right hno, decide_eq_false hq0, Bool.xor_false]
              have hq_eq : q = ⟨n + (q.val - n), by have := q.isLt; omega⟩ := Fin.ext (by dsimp; omega)
              rw [hq_eq]; exact hc.2 ⟨q.val - n, by have := q.isLt; omega⟩
        rw [hzero]
        simp [basis, Seed.Native.character, Slots.phase, hnm1]
      · intro a _ ha
        have hne : maskFlipWord mask0
            (fun q : Fin (2 * n) => if h : ∃ j : Fin (n - 1), eTail j = q then a h.choose else y q) ≠
            fun _ => false := by
          intro h0; apply ha; funext j
          have h1 := congrFun h0 (eTail j)
          have hex : ∃ r : Fin (n - 1), eTail r = eTail j := ⟨j, rfl⟩
          dsimp [maskFlipWord, mask0] at h1
          rw [dite_eq_left hex, decide_eq_false (by dsimp [eTail]; omega), Bool.xor_false] at h1
          rwa [eTail.injective hex.choose_spec] at h1
        simp [basis, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hzero (a : Fin (n - 1) → Bool) :
          basis (fun _ : Fin (2 * n) => false) (maskFlipWord mask0
            (fun q : Fin (2 * n) => if h : ∃ j : Fin (n - 1), eTail j = q then a h.choose else y q)) = 0 := by
        have hne : maskFlipWord mask0
            (fun q : Fin (2 * n) => if h : ∃ j : Fin (n - 1), eTail j = q then a h.choose else y q) ≠
            fun _ => false := by
          intro h0; apply hc
          refine ⟨?_, fun j => ?_⟩
          · have h1 := congrFun h0 ⟨0, by omega⟩
            have hno : ¬ ∃ r : Fin (n - 1), eTail r = 0 := by
              rintro ⟨r, hr⟩; have hval := congrArg Fin.val hr; dsimp [eTail] at hval; omega
            dsimp [maskFlipWord, mask0] at h1
            rw [dite_eq_right hno, decide_eq_true rfl] at h1
            cases hy0 : y ⟨0, by omega⟩ <;> simp_all
          · have h1 := congrFun h0 ⟨n + j.val, by omega⟩
            have hno : ¬ ∃ r : Fin (n - 1), eTail r = ⟨n + j.val, by omega⟩ := by
              rintro ⟨r, hr⟩; have hval := congrArg Fin.val hr; have := r.isLt; dsimp [eTail] at hval; omega
            dsimp [maskFlipWord, mask0] at h1
            rw [dite_eq_right hno, decide_eq_false (by omega), Bool.xor_false] at h1
            exact h1
        simp [basis, hne]
      simp only [hzero, zero_mul, Finset.sum_const_zero, mul_zero]
      by_cases heq : ∀ j : Fin n, w ⟨j.val, by omega⟩ = w ⟨n + j.val, by omega⟩
      · have hnw0 : w ⟨0, by omega⟩ ≠ true := fun hw0 => hc (hcond.mpr ⟨heq, hw0⟩)
        rw [ite_eq_left heq, ite_eq_right hnw0]
      · rw [ite_eq_right heq]
  funext x
  simp only [relabel]
  rw [hflat]
  dsimp only [Function.comp_apply]
  have hiff : (∀ j : Fin n, x ((wordsEquiv (k + 2)).symm ⟨j.val, by omega⟩) = x ((wordsEquiv (k + 2)).symm ⟨n + j.val, by omega⟩)) ↔
      x ∘ Sum.inl = x ∘ Sum.inr := by
    have hlo (j : Fin n) : (wordsEquiv (k + 2)).symm ⟨j.val, by omega⟩ = .inl j := by
      apply (wordsEquiv (k + 2)).injective; rw [(wordsEquiv (k + 2)).apply_symm_apply]; exact Fin.ext (by simp)
    have hhi (j : Fin n) : (wordsEquiv (k + 2)).symm ⟨n + j.val, by omega⟩ = .inr j := by
      apply (wordsEquiv (k + 2)).injective; rw [(wordsEquiv (k + 2)).apply_symm_apply]; exact Fin.ext (by simp; rfl)
    simp_rw [hlo, hhi]
    exact ⟨fun h => funext h, fun h j => congrFun h j⟩
  have h0eq : (wordsEquiv (k + 2)).symm ⟨0, by omega⟩ = .inl ⟨0, by omega⟩ := by
    apply (wordsEquiv (k + 2)).injective; rw [(wordsEquiv (k + 2)).apply_symm_apply]; exact Fin.ext (by simp)
  simp only [h0eq]
  by_cases hlr : x ∘ Sum.inl = x ∘ Sum.inr
  · rw [ite_eq_left (hiff.mpr hlr), ite_eq_left hlr]; rfl
  · rw [ite_eq_right (fun h => hlr (hiff.mp h)), ite_eq_right hlr]

private noncomputable def roFactorKet {W : Type} [Fintype W] (f : W → Bool → ℂ) : Ket W :=
  fun x => ∏ i, f i (x i)

private noncomputable def roSingleOp (op : ℕ) (f : Bool → ℂ) : Bool → ℂ :=
  match op with
  | 0 => Slots.H f
  | 1 => fun b => (if b then Complex.I else 1) * f b
  | _ => f

private theorem roSingleGate_factorKet {W : ℕ} (op : ℕ) (hop : op = 0 ∨ op = 1 ∨ 3 ≤ op)
    (q : Fin W) (f : Fin W → Bool → ℂ) :
    (singleGate op q).act (roFactorKet f) = roFactorKet (Function.update f q (roSingleOp op (f q))) := by
  rcases hop with rfl | rfl | h3
  · funext x
    let R := ∏ j ∈ (Finset.univ : Finset (Fin W)).erase q, f j (x j)
    have hrep (b : Bool) : roFactorKet f (Function.update x q b) = f q b * R := by
      unfold roFactorKet
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hrhs : roFactorKet (Function.update f q (roSingleOp 0 (f q))) x = Slots.H (f q) (x q) * R := by
      unfold roFactorKet
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrhs]
    change Slots.H (fun b => roFactorKet f (Function.update x q b)) (x q) = Slots.H (f q) (x q) * R
    rw [Slots.H, Slots.H, hrep false, hrep true]; ring
  · funext x
    let R := ∏ j ∈ (Finset.univ : Finset (Fin W)).erase q, f j (x j)
    have horig : roFactorKet f x = f q (x q) * R :=
      (Finset.mul_prod_erase _ (fun j => f j (x j)) (Finset.mem_univ q)).symm
    have hrhs : roFactorKet (Function.update f q (roSingleOp 1 (f q))) x =
        ((if x q then Complex.I else 1) * f q (x q)) * R := by
      unfold roFactorKet
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrhs]
    change (if x q then Complex.I else 1) * roFactorKet f x = ((if x q then Complex.I else 1) * f q (x q)) * R
    rw [horig, mul_assoc]
  · rw [singleGate_noop_act op h3 q]
    have hnop : roSingleOp op (f q) = f q := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h3; rfl
    rw [hnop, Function.update_eq_self]

private theorem roSweep_factorKet {W : ℕ} (opFn : Fin W → ℕ)
    (hop : ∀ q, opFn q = 0 ∨ opFn q = 1 ∨ 3 ≤ opFn q)
    (qs : List (Fin W)) (hnd : qs.Nodup) (f : Fin W → Bool → ℂ) :
    sweep (qs.map fun q => singleGate (opFn q) q) (roFactorKet f) =
      roFactorKet (fun j => if j ∈ qs then roSingleOp (opFn j) (f j) else f j) := by
  induction qs generalizing f with
  | nil => simp [sweep_nil]
  | cons q rest ih =>
    obtain ⟨hq_not, hrest⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, sweep_cons, roSingleGate_factorKet (opFn q) (hop q) q f, ih hrest]
    congr 1; funext j
    by_cases eq : j = q
    · subst eq; simp [hq_not]
    · simp [eq]

/-- Strict-logspace 3-clock coherent batch readout emitter on `Fin (n * (2 * s))`,
implementing `Exact.CatalyticQFT.batchReadout n s` across `transcriptFlatEquiv n s`.
Clock 0 applies `S` on all wires; clock 1 applies `S` iff `q % (2 * s) < s` (`y = false`);
clock 2 applies `H` on all wires. -/
def emitBatchReadoutLocal (nQ sQ : Query) : Transducer :=
  let n := constQ nQ
  let s := constQ sQ
  let L := mulQ (smallQuery 2) s
  let W := mulQ n L
  let c0 := emitSingleGateClock W W (fun _ => smallQuery 1) id
  let c1 := emitSingleGateClock W W (fun q => chooseLtQ (modQ q L) s (smallQuery 1) (smallQuery 3)) id
  let c2 := emitSingleGateClock W W (fun _ => smallQuery 0) id
  serialGen c0 (serialGen c1 c2)

theorem emitBatchReadoutLocal_read (nQ sQ : Query) (t : Input) {n s : ℕ}
    (hn : nQ.eval t 0 = n) (hs : sQ.eval t 0 = s) (_hs0 : 0 < s) :
    ∃ pRO : Program (Fin (n * (2 * s))),
      read ((emitBatchReadoutLocal nQ sQ).output t).toList = some ⟨n * (2 * s), pRO⟩ ∧
      depth pRO = 3 ∧
      ∀ ψ : Ket (Fin (n * (2 * s))),
        run pRO ψ = run ((batchReadout n s).map (Layer.rename (transcriptFlatEquiv n s).toEmbedding)) ψ := by
  let W := n * (2 * s)
  let n_Q := constQ nQ
  let s_Q := constQ sQ
  let L_Q := mulQ (smallQuery 2) s_Q
  let W_Q := mulQ n_Q L_Q
  have hQ (i : ℕ) : n_Q.eval t i = n ∧ s_Q.eval t i = s ∧ L_Q.eval t i = 2 * s ∧ W_Q.eval t i = W := by
    have h1 : n_Q.eval t i = n := by rw [constQ_eval, hn]
    have h2 : s_Q.eval t i = s := by rw [constQ_eval, hs]
    have h3 : L_Q.eval t i = 2 * s := by simp only [L_Q, mulQ_eval, smallQuery_eval, h2]
    exact ⟨h1, h2, h3, by simp only [W_Q, mulQ_eval, h1, h3, W]⟩
  have ⟨hc0_read, _⟩ := emitSingleGateClock_read W_Q W_Q (fun _ => smallQuery 1) id t
    (fun _ => 1) id (hQ 0).2.2.2 (hQ 0).2.2.2
    (fun _ i _ => smallQuery_eval 1 t i) (fun _ _ _ => rfl) (fun _ hj => hj) (fun _ _ _ _ h => h)
  have ⟨hc1_read, _⟩ := emitSingleGateClock_read W_Q W_Q
    (fun q => chooseLtQ (modQ q L_Q) s_Q (smallQuery 1) (smallQuery 3)) id t
    (fun q => if q % (2 * s) < s then 1 else 3) id (hQ 0).2.2.2 (hQ 0).2.2.2
    (fun gQ i _ => by simp only [chooseLtQ_eval, modQ_eval, smallQuery_eval, (hQ i).2.1, (hQ i).2.2.1])
    (fun _ _ _ => rfl) (fun _ hj => hj) (fun _ _ _ _ h => h)
  have ⟨hc2_read, _⟩ := emitSingleGateClock_read W_Q W_Q (fun _ => smallQuery 0) id t
    (fun _ => 0) id (hQ 0).2.2.2 (hQ 0).2.2.2
    (fun _ i _ => smallQuery_eval 0 t i) (fun _ _ _ => rfl) (fun _ hj => hj) (fun _ _ _ _ h => h)
  let gs0 : List (Gate (Fin W)) := (List.finRange W).map fun j => singleGate 1 ⟨j.val, j.isLt⟩
  let gs1 : List (Gate (Fin W)) := (List.finRange W).map fun j =>
    singleGate (if j.val % (2 * s) < s then 1 else 3) ⟨j.val, j.isLt⟩
  let gs2 : List (Gate (Fin W)) := (List.finRange W).map fun j => singleGate 0 ⟨j.val, j.isLt⟩
  let l0 : Layer (Fin W) := ⟨gs0, List.Pairwise.map _ (fun a b hne => by
    rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]
    intro heq; exact hne (Fin.ext (congrArg Fin.val heq))) (List.nodup_finRange W)⟩
  let l1 : Layer (Fin W) := ⟨gs1, List.Pairwise.map _ (fun a b hne => by
    rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]
    intro heq; exact hne (Fin.ext (congrArg Fin.val heq))) (List.nodup_finRange W)⟩
  let l2 : Layer (Fin W) := ⟨gs2, List.Pairwise.map _ (fun a b hne => by
    rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]
    intro heq; exact hne (Fin.ext (congrArg Fin.val heq))) (List.nodup_finRange W)⟩
  let pRO : Program (Fin W) := [l0] ++ ([l1] ++ [l2])
  have hpRO_read : read ((emitBatchReadoutLocal nQ sQ).output t).toList = some ⟨W, pRO⟩ :=
    serialGen_read _ _ t W _ _ hc0_read (serialGen_read _ _ t W _ _ hc1_read hc2_read)
  refine ⟨pRO, hpRO_read, rfl, fun ψ => ?_⟩
  let pRHS : Program (Fin W) := (batchReadout n s).map (Layer.rename (transcriptFlatEquiv n s).toEmbedding)
  -- Check agreement on every computational basis state `basis y`
  have hbasis (y : Fin W → Bool) : run pRO (basis y) = run pRHS (basis y) := by
    have hby : basis y = roFactorKet (fun q b => if b = y q then 1 else 0) := by
      funext x; simp only [basis, roFactorKet]
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [ite_eq_right hxy]
        have hex : ∃ q, x q ≠ y q := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        obtain ⟨q, hq⟩ := hex
        exact (Finset.prod_eq_zero (f := fun j => if x j = y j then (1 : ℂ) else 0) (Finset.mem_univ q) (ite_eq_right hq)).symm
    have hlhs : run pRO (basis y) =
        roFactorKet (fun q => roSingleOp 0 (roSingleOp (if q.val % (2 * s) < s then 1 else 3)
          (roSingleOp 1 (fun b => if b = y q then 1 else 0)))) := by
      rw [hby]
      dsimp only [pRO]
      rw [run_append, run_append, run_singleton, run_singleton, run_singleton]
      have h0 : sweep gs0 (roFactorKet (fun q b => if b = y q then 1 else 0)) =
          roFactorKet (fun q => roSingleOp 1 (fun b => if b = y q then 1 else 0)) := by
        simpa [gs0] using roSweep_factorKet (fun _ => 1) (fun _ => Or.inr (Or.inl rfl))
          (List.finRange W) (List.nodup_finRange W) (fun q b => if b = y q then 1 else 0)
      have h1 : sweep gs1 (roFactorKet (fun q => roSingleOp 1 (fun b => if b = y q then 1 else 0))) =
          roFactorKet (fun q => roSingleOp (if q.val % (2 * s) < s then 1 else 3)
            (roSingleOp 1 (fun b => if b = y q then 1 else 0))) := by
        simpa [gs1] using roSweep_factorKet (fun q => if q.val % (2 * s) < s then 1 else 3)
          (fun q => by split_ifs <;> simp)
          (List.finRange W) (List.nodup_finRange W)
          (fun q => roSingleOp 1 (fun b => if b = y q then 1 else 0))
      have h2 : sweep gs2 (roFactorKet (fun q => roSingleOp (if q.val % (2 * s) < s then 1 else 3)
            (roSingleOp 1 (fun b => if b = y q then 1 else 0)))) =
          roFactorKet (fun q => roSingleOp 0 (roSingleOp (if q.val % (2 * s) < s then 1 else 3)
            (roSingleOp 1 (fun b => if b = y q then 1 else 0)))) := by
        simpa [gs2] using roSweep_factorKet (fun _ => 0) (fun _ => Or.inl rfl)
          (List.finRange W) (List.nodup_finRange W)
          (fun q => roSingleOp (if q.val % (2 * s) < s then 1 else 3)
            (roSingleOp 1 (fun b => if b = y q then 1 else 0)))
      change sweep gs2 (sweep gs1 (sweep gs0 _)) = _
      rw [h0, h1, h2]
    let eTr := transcriptFlatEquiv n s
    let eFull : (Σ _ : Transcript n s, Unit) ≃ Fin W := (transcriptLayout n s).trans eTr
    have hpRHS_eq : pRHS =
        (Exact.ParallelKetFamilies.family (fun i : Transcript n s => plusReadout i.2.1)).map
          (Layer.rename eFull.toEmbedding) := by
      dsimp only [pRHS, batchReadout]
      rw [Manuscript.Pair.map_rename_rename]; rfl
    have hby_prod : basis y = relabel eFull
        (Exact.ParallelKetFamilies.productKet (fun i : Transcript n s => fun u : Unit → Bool =>
          if u () = y (eTr i) then 1 else 0)) := by
      rw [hby]; funext x; dsimp only [relabel, roFactorKet, Exact.ParallelKetFamilies.productKet, Function.comp_apply]
      rw [← Fintype.prod_equiv eTr (fun i => if x (eTr i) = y (eTr i) then 1 else 0) _ (fun _ => rfl)]
      apply Finset.prod_congr rfl; intro i _; rfl
    rw [hlhs, hpRHS_eq, hby_prod, rename_run, Exact.ParallelKetFamilies.family_exact]
    funext x
    dsimp only [roFactorKet, relabel, Exact.ParallelKetFamilies.productKet, Function.comp_apply]
    rw [← Fintype.prod_equiv eTr (fun i => roSingleOp 0 (roSingleOp (if (eTr i).val % (2 * s) < s then 1 else 3)
        (roSingleOp 1 (fun b => if b = y (eTr i) then 1 else 0))) (x (eTr i))) _ (fun _ => rfl)]
    apply Finset.prod_congr rfl
    intro i _
    have hmod : (eTr i).val % (2 * s) = i.2.1.toNat * s + i.2.2.val := by
      rw [transcriptFlatEquiv_val]; unfold transcriptIndex
      have hrem : i.2.1.toNat * s + i.2.2.val < 2 * s := by
        cases i.2.1 <;> simp <;> have := i.2.2.isLt <;> omega
      rw [Nat.add_assoc, Nat.mul_comm i.1.val (2 * s), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hlt_iff : (eTr i).val % (2 * s) < s ↔ i.2.1 = false := by
      rw [hmod]; cases i.2.1 <;> simp
    have h_ev : (fun _ : Unit => x (eFull ⟨i, ()⟩)) = (fun _ : Unit => x (eTr i)) := rfl
    rw [h_ev]
    cases hb : i.2.1 with
    | false =>
      have hlt : (eTr i).val % (2 * s) < s := hlt_iff.mpr hb
      rw [ite_eq_left hlt]
      cases hy : y (eTr i) <;> cases hx : x (eTr i) <;>
        simp [plusReadout, run_serial, sweep_cons, sweep_nil, Gate.act, roSingleOp,
          Slots.H, Slots.phase, Function.update_self]
    | true =>
      have hnlt : ¬ ((eTr i).val % (2 * s) < s) := by rw [hlt_iff, hb]; decide
      rw [ite_eq_right hnlt]
      cases hy : y (eTr i) <;> cases hx : x (eTr i) <;>
        simp [plusReadout, run_serial, sweep_cons, sweep_nil, Gate.act, roSingleOp,
          Slots.H, Slots.phase, Function.update_self]
  have hexp : ψ = ∑ y : Fin W → Bool, ψ y • basis y := by
    funext x; simp [Finset.sum_apply, basis]
  rw [hexp, ← linearRun_apply, ← linearRun_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [map_smul, map_smul, linearRun_apply, linearRun_apply, hbasis y]

/-- Local wire layout equivalence for one batch preparation `Transcript n s ⊕ MaskSampleSupport n (Fin seScr) (Fin arScr)`. -/
def batchLocalFlatEquiv (n s seScr arScr : ℕ) :
    (Transcript n s ⊕ MaskSampleSupport n (Fin seScr) (Fin arScr)) ≃
      Fin (n * (2 * s) + n + n + seScr + n + arScr) :=
  let e1 : (Fin n ⊕ Fin n) ≃ Fin (n + n) := finSumFinEquiv
  let e2 : (Fin n ⊕ Fin arScr) ≃ Fin (n + arScr) := finSumFinEquiv
  let e3 : (Fin seScr ⊕ (Fin n ⊕ Fin arScr)) ≃ Fin (seScr + (n + arScr)) :=
    (Equiv.sumCongr (Equiv.refl _) e2).trans finSumFinEquiv
  let eSup : MaskSampleSupport n (Fin seScr) (Fin arScr) ≃ Fin ((n + n) + (seScr + (n + arScr))) :=
    (Equiv.sumCongr e1 e3).trans finSumFinEquiv
  ((Equiv.sumCongr (transcriptFlatEquiv n s) eSup).trans finSumFinEquiv).trans (finCongr (by omega))

/-- Strict-logspace local batch preparation emitter on `Fin W_bp` (`depth ≤ 3 * H₀ + 1`). -/
noncomputable def emitBatchPrepLocal (nQ sQ : Query) (seM arM : Transducer) : Transducer :=
  let n := constQ nQ
  let s := constQ sQ
  let L := mulQ (smallQuery 2) s
  let T := mulQ n L
  let W_se := constQ (declaredCircuitWidth seM)
  let W_ar := constQ (declaredCircuitWidth arM)
  let seScr := subQ W_se (addQ (addQ n T) n)
  let arScr := subQ W_ar (mulQ (smallQuery 2) n)
  let bOdd := T
  let bExp := addQ bOdd n
  let bSeScr := addQ bExp n
  let bChar := addQ bSeScr seScr
  let bArScr := addQ bChar n
  let W := addQ bArScr arScr
  let hTr := emitRangeH W (smallQuery 0) T
  let sePort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' n (addQ bOdd j')
        (chooseLtQ j' (addQ n T)
          (let idx := subQ j' n
           addQ (mulQ (subQ (subQ n (smallQuery 1)) (modQ idx n)) L) (divQ idx n))
          (chooseLtQ j' (addQ (addQ n T) n) (addQ bExp (subQ j' (addQ n T)))
            (addQ bSeScr (subQ j' (addQ (addQ n T) n)))))) j
  let tSE := routeCircuit seM W sePort
  let arPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' n (addQ bExp j')
        (chooseLtQ j' (mulQ (smallQuery 2) n) (addQ bChar (subQ j' n))
          (addQ bArScr (subQ j' (mulQ (smallQuery 2) n))))) j
  let tAr := routeCircuit arM W arPort
  serialGen hTr (serialGen tSE (serialGen tAr tSE))

theorem emitBatchPrepLocal_read (nQ sQ : Query) (seM arM : Transducer) (t : Input) {n s : ℕ}
    (hn : nQ.eval t 0 = n) (hs : sQ.eval t 0 = s) (hn_pos : 0 < n)
    {W_se W_ar : ℕ} (fitsSE : n + (2 * s) * n + n ≤ W_se) (fitsAr : 2 * n ≤ W_ar)
    (pSE : Program (Fin W_se)) (pAr : Program (Fin W_ar))
    (hSE_read : read (seM.output t).toList = some ⟨W_se, pSE⟩)
    (hSE_dep : depth pSE ≤ H₀)
    (hAr_read : read (arM.output t).toList = some ⟨W_ar, pAr⟩)
    (hAr_dep : depth pAr ≤ H₀) :
    let seScr := W_se - (n + (2 * s) * n + n)
    let arScr := W_ar - 2 * n
    ∃ pBP : Program (Fin (n * (2 * s) + n + n + seScr + n + arScr)),
      read ((emitBatchPrepLocal nQ sQ seM arM).output t).toList = some ⟨_, pBP⟩ ∧
      depth pBP ≤ 3 * H₀ + 1 ∧
      let pSE_s : Program ((MaskSamples n (s + s) ⊕ Fin n) ⊕ Fin seScr) :=
        pSE.map (Layer.rename (seFlatEquiv2 n s W_se fitsSE).symm.toEmbedding)
      let pAr_s : Program (Words n ⊕ Fin arScr) :=
        pAr.map (Layer.rename (wordsWorkOfFlat n W_ar fitsAr).symm.toEmbedding)
      let pBatch := [Seed.Native.allH ((s + s) * n)].map
          (Layer.rename (batchHadamardEmbed (R := Fin seScr) (S := Fin arScr) n (s + s))) ++
        (pSE_s.map (Layer.rename (expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin arScr) n)) ++
         pAr_s.map (Layer.rename (expPhaseEmbed2 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin arScr) n)) ++
         pSE_s.map (Layer.rename (expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin arScr) n)))
      let pTr := pBatch.map (Layer.rename (batchTranscriptEquiv n s (Fin seScr) (Fin arScr)).toEmbedding)
      ∀ ψ : Ket (Fin _),
        run pBP ψ = run (pTr.map (Layer.rename (batchLocalFlatEquiv n s seScr arScr).toEmbedding)) ψ := by
  revert hSE_dep hAr_dep
  let n_Q := constQ nQ
  let s_Q := constQ sQ
  let L_Q := mulQ (smallQuery 2) s_Q
  let T_Q := mulQ n_Q L_Q
  obtain ⟨clSE, hbySE, _⟩ := decodedWidthSource seM t pSE hSE_read
  have hWse : (declaredCircuitWidth seM).eval t 0 = W_se :=
    declaredCircuitWidth_coded _ t ⟨W_se, clSE⟩ hbySE 0
  obtain ⟨clAr, hbyAr, _⟩ := decodedWidthSource arM t pAr hAr_read
  have hWar : (declaredCircuitWidth arM).eval t 0 = W_ar :=
    declaredCircuitWidth_coded _ t ⟨W_ar, clAr⟩ hbyAr 0
  have hLn_eq : (2 * s) * n = n * (2 * s) := Nat.mul_comm _ _
  let T := n * (2 * s)
  let seScr := W_se - (n + (2 * s) * n + n)
  let arScr := W_ar - 2 * n
  let bOdd := T
  let bExp := bOdd + n
  let bSeScr := bExp + n
  let bChar := bSeScr + seScr
  let bArScr := bChar + n
  let W_bp := bArScr + arScr
  let W_se_Q := constQ (declaredCircuitWidth seM)
  let W_ar_Q := constQ (declaredCircuitWidth arM)
  let seScr_Q := subQ W_se_Q (addQ (addQ n_Q T_Q) n_Q)
  let arScr_Q := subQ W_ar_Q (mulQ (smallQuery 2) n_Q)
  let bOdd_Q := T_Q
  let bExp_Q := addQ bOdd_Q n_Q
  let bSeScr_Q := addQ bExp_Q n_Q
  let bChar_Q := addQ bSeScr_Q seScr_Q
  let bArScr_Q := addQ bChar_Q n_Q
  let W_bp_Q := addQ bArScr_Q arScr_Q
  have hQ (i : ℕ) : n_Q.eval t i = n ∧ L_Q.eval t i = 2 * s ∧ T_Q.eval t i = T ∧
      seScr_Q.eval t i = seScr ∧ arScr_Q.eval t i = arScr ∧
      bOdd_Q.eval t i = bOdd ∧ bExp_Q.eval t i = bExp ∧ bSeScr_Q.eval t i = bSeScr ∧
      bChar_Q.eval t i = bChar ∧ bArScr_Q.eval t i = bArScr ∧ W_bp_Q.eval t i = W_bp := by
    have h1 : n_Q.eval t i = n := by rw [constQ_eval, hn]
    have h2 : L_Q.eval t i = 2 * s := by simp only [L_Q, s_Q, mulQ_eval, smallQuery_eval, constQ_eval, hs]
    have h3 : T_Q.eval t i = T := by simp only [T_Q, mulQ_eval, h1, h2]; rfl
    have h4 : W_se_Q.eval t i = W_se := by rw [constQ_eval, hWse]
    have h5 : W_ar_Q.eval t i = W_ar := by rw [constQ_eval, hWar]
    have h6 : seScr_Q.eval t i = seScr := by
      simp only [seScr_Q, subQ_eval, addQ_eval, h1, h3, h4, seScr, T, hLn_eq]
    have h7 : arScr_Q.eval t i = arScr := by
      simp only [arScr_Q, subQ_eval, mulQ_eval, smallQuery_eval, h1, h5]; rfl
    refine ⟨h1, h2, h3, h6, h7, h3, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (simp only [bExp_Q, bSeScr_Q, bChar_Q, bArScr_Q, W_bp_Q, bOdd_Q, addQ_eval, h1, h3, h6, h7]; rfl)
  let eHTr : Fin T ↪ Fin W_bp :=
    ⟨fun j => ⟨0 + j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hHTr_read : read ((emitRangeH W_bp_Q (smallQuery 0) T_Q).output t).toList =
      some ⟨W_bp, [Seed.Native.allH T].map (Layer.rename eHTr)⟩ :=
    emitRangeH_read W_bp_Q (smallQuery 0) T_Q t (hQ 0).2.2.2.2.2.2.2.2.2.2 (smallQuery_eval 0 t 0)
      (hQ 0).2.2.1 (by omega)
  let pHTr := [Seed.Native.allH T].map (Layer.rename eHTr)
  have hse_idx_lt (idx : ℕ) (hidx : idx < T) : (n - 1 - idx % n) * (2 * s) + idx / n < T := by
    have hr : idx / n < 2 * s := (Nat.div_lt_iff_lt_mul hn_pos).mpr (by simpa [T, Nat.mul_comm] using hidx)
    have h1 : (n - 1 - idx % n + 1) * (2 * s) ≤ n * (2 * s) := Nat.mul_le_mul_right (2 * s) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; dsimp [T]; omega
  have heSE_lt (j : Fin W_se) :
      (if j.val < n then bOdd + j.val
       else if j.val < n + T then (n - 1 - (j.val - n) % n) * (2 * s) + (j.val - n) / n
       else if j.val < n + T + n then bExp + (j.val - (n + T))
       else bSeScr + (j.val - (n + T + n))) < W_bp := by
    have hj := j.isLt
    split_ifs with h1 h2 h3
    · omega
    · have := hse_idx_lt (j.val - n) (by omega); omega
    · omega
    · dsimp [W_bp, bArScr, bChar, bSeScr, seScr, T] at *; omega
  let eSE_flat : Fin W_se ↪ Fin W_bp :=
    ⟨fun j => ⟨if j.val < n then bOdd + j.val
      else if j.val < n + T then (n - 1 - (j.val - n) % n) * (2 * s) + (j.val - n) / n
      else if j.val < n + T + n then bExp + (j.val - (n + T))
      else bSeScr + (j.val - (n + T + n)), heSE_lt j⟩, by
      intro a b hab
      have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h with ha1 hb1 hb2 hb3 ha2 hb1' hb2' hb3' ha3 hb1'' hb2'' hb3''
      all_goals try (apply Fin.ext; omega)
      all_goals try (have := hse_idx_lt (a.val - n) (by omega); omega)
      all_goals try (have := hse_idx_lt (b.val - n) (by omega); omega)
      have h2s : 0 < 2 * s := by by_contra h0; simp [T, show s = 0 by omega] at ha2; omega
      have hr1 : (a.val - n) / n < 2 * s := (Nat.div_lt_iff_lt_mul hn_pos).mpr (by dsimp [T] at ha2; rw [Nat.mul_comm]; omega)
      have hr2 : (b.val - n) / n < 2 * s := (Nat.div_lt_iff_lt_mul hn_pos).mpr (by dsimp [T] at hb2'; rw [Nat.mul_comm]; omega)
      have hdiv := congrArg (· / (2 * s)) h
      have hmod := congrArg (· % (2 * s)) h
      rw [Nat.mul_comm _ (2 * s), Nat.mul_add_div h2s, Nat.div_eq_of_lt hr1, Nat.add_zero,
          Nat.mul_comm _ (2 * s), Nat.mul_add_div h2s, Nat.div_eq_of_lt hr2, Nat.add_zero] at hdiv
      rw [Nat.mul_comm _ (2 * s), Nat.mul_add_mod, Nat.mod_eq_of_lt hr1,
          Nat.mul_comm _ (2 * s), Nat.mul_add_mod, Nat.mod_eq_of_lt hr2] at hmod
      have hm1 : (a.val - n) % n < n := Nat.mod_lt _ hn_pos
      have hm2 : (b.val - n) % n < n := Nat.mod_lt _ hn_pos
      have hmod_eq : (a.val - n) % n = (b.val - n) % n := by omega
      have hdm1 := Nat.div_add_mod (a.val - n) n
      have hdm2 := Nat.div_add_mod (b.val - n) n
      have hsub_eq : a.val - n = b.val - n := by rw [← hdm1, ← hdm2, hmod, hmod_eq]
      exact Fin.ext (by omega)⟩
  let sePort (j : Query) : Query :=
    clampWireQ W_bp_Q (fun j' =>
      chooseLtQ j' n_Q (addQ bOdd_Q j')
        (chooseLtQ j' (addQ n_Q T_Q)
          (let idx := subQ j' n_Q
           addQ (mulQ (subQ (subQ n_Q (smallQuery 1)) (modQ idx n_Q)) L_Q) (divQ idx n_Q))
          (chooseLtQ j' (addQ (addQ n_Q T_Q) n_Q) (addQ bExp_Q (subQ j' (addQ n_Q T_Q)))
            (addQ bSeScr_Q (subQ j' (addQ (addQ n_Q T_Q) n_Q)))))) j
  have ⟨hTSE_read, _⟩ := routeCircuit_read_of_read seM W_bp_Q sePort t
    (fun j => let v := if j < n then bOdd + j
      else if j < n + T then (n - 1 - (j - n) % n) * (2 * s) + (j - n) / n
      else if j < n + T + n then bExp + (j - (n + T))
      else bSeScr + (j - (n + T + n)); if v < W_bp then v else 0)
    pSE eSE_flat hSE_read (fun i => (hQ i).2.2.2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [sePort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, modQ_eval,
        divQ_eval, smallQuery_eval, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2])
    (fun j => by dsimp [eSE_flat]; rw [ite_eq_left (heSE_lt j)])
    (fun j => clamp_le _ W_bp)
  have heAr_lt (j : Fin W_ar) :
      (if j.val < n then bExp + j.val
       else if j.val < 2 * n then bChar + (j.val - n)
       else bArScr + (j.val - 2 * n)) < W_bp := by
    have := j.isLt; split_ifs <;> omega
  let eAr_flat : Fin W_ar ↪ Fin W_bp :=
    ⟨fun j => ⟨if j.val < n then bExp + j.val
      else if j.val < 2 * n then bChar + (j.val - n)
      else bArScr + (j.val - 2 * n), heAr_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let arPort (j : Query) : Query :=
    clampWireQ W_bp_Q (fun j' =>
      chooseLtQ j' n_Q (addQ bExp_Q j')
        (chooseLtQ j' (mulQ (smallQuery 2) n_Q) (addQ bChar_Q (subQ j' n_Q))
          (addQ bArScr_Q (subQ j' (mulQ (smallQuery 2) n_Q))))) j
  have ⟨hTAr_read, _⟩ := routeCircuit_read_of_read arM W_bp_Q arPort t
    (fun j => let v := if j < n then bExp + j else if j < 2 * n then bChar + (j - n)
      else bArScr + (j - 2 * n); if v < W_bp then v else 0)
    pAr eAr_flat hAr_read (fun i => (hQ i).2.2.2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [arPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        smallQuery_eval, hq.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2])
    (fun j => by dsimp [eAr_flat]; rw [ite_eq_left (heAr_lt j)])
    (fun j => clamp_le _ W_bp)
  let pTSE := pSE.map (Layer.rename eSE_flat)
  let pTAr := pAr.map (Layer.rename eAr_flat)
  let pBP : Program (Fin W_bp) := pHTr ++ (pTSE ++ (pTAr ++ pTSE))
  have hBP_read : read ((emitBatchPrepLocal nQ sQ seM arM).output t).toList = some ⟨W_bp, pBP⟩ :=
    serialGen_read _ _ t W_bp _ _ hHTr_read
      (serialGen_read _ _ t W_bp _ _ hTSE_read (serialGen_read _ _ t W_bp _ _ hTAr_read hTSE_read))
  intro hSE_dep hAr_dep
  have hBP_dep : depth pBP ≤ 3 * H₀ + 1 := by
    have h1 : depth pBP = 1 + 2 * depth pSE + depth pAr := by
      simp only [pBP, pHTr, pTSE, pTAr, depth, List.length_append, List.length_map, List.length_singleton]
      omega
    clear * - h1 hSE_dep hAr_dep
    generalize H₀ = H at hSE_dep hAr_dep ⊢
    omega
  refine ⟨pBP, hBP_read, hBP_dep, fun ψ => ?_⟩
  clear hBP_dep hSE_dep hAr_dep
  let eFull := (batchTranscriptEquiv n s (Fin seScr) (Fin arScr)).trans (batchLocalFlatEquiv n s seScr arScr)
  let eSE_struct : Fin W_se ↪ Fin W_bp :=
    ((seFlatEquiv2 n s W_se fitsSE).symm.toEmbedding.trans
      (expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin arScr) n)).trans eFull.toEmbedding
  let eAr_struct : Fin W_ar ↪ Fin W_bp :=
    ((wordsWorkOfFlat n W_ar fitsAr).symm.toEmbedding.trans
      (expPhaseEmbed2 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin arScr) n)).trans eFull.toEmbedding
  have hT_eq : (s + s) * n = T := by dsimp [T]; rw [← two_mul, Nat.mul_comm]
  have heSE_eq : eSE_flat = eSE_struct := by
    ext j
    obtain ⟨u, rfl⟩ := (seFlatEquiv2 n s W_se fitsSE).surjective j
    change (eSE_flat (seFlatEquiv2 n s W_se fitsSE u)).val =
      (eFull (expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin arScr) n
        ((seFlatEquiv2 n s W_se fitsSE).symm (seFlatEquiv2 n s W_se fitsSE u)))).val
    rw [Equiv.symm_apply_apply]
    rcases u with (((i | p) | i) | r)
    · have hjv : (seFlatEquiv2 n s W_se fitsSE (.inl (.inl (.inl i)))).val = i.val := by
        simp [seFlatEquiv2, seFlatEquiv]
      dsimp only [eSE_flat, Function.Embedding.coeFn_mk]
      rw [hjv, ite_eq_left i.isLt]
      simp [eFull, expPhaseEmbed1, batchTranscriptEquiv, batchLocalFlatEquiv, bOdd, T]
    · have hjv : (seFlatEquiv2 n s W_se fitsSE (.inl (.inl (.inr p)))).val = n + (finProdFinEquiv p).val := by
        simp [seFlatEquiv2, seFlatEquiv]
      have h1 : ¬ (n + (finProdFinEquiv p).val < n) := by omega
      have h2 : n + (finProdFinEquiv p).val < n + T := by have := (finProdFinEquiv p).isLt; omega
      dsimp only [eSE_flat, Function.Embedding.coeFn_mk]
      rw [hjv, ite_eq_right h1, ite_eq_left h2, Nat.add_sub_cancel_left]
      have hbt := batchToTranscriptFlat_val n s (finProdFinEquiv p)
      rw [Equiv.symm_apply_apply] at hbt
      have hrhs : (eFull (expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin arScr) n
          (.inl (.inl (.inr p))))).val = (transcriptFlatEquiv n s ((maskBatchLayout n s).symm p)).val := by
        simp [eFull, expPhaseEmbed1, batchTranscriptEquiv, batchLocalFlatEquiv]
      rw [hrhs]; exact hbt.symm
    · have hjv : (seFlatEquiv2 n s W_se fitsSE (.inl (.inr i))).val = n + T + i.val := by
        simp [seFlatEquiv2, seFlatEquiv, hT_eq]
      have h1 : ¬ (n + T + i.val < n) := by omega
      have h2 : ¬ (n + T + i.val < n + T) := by omega
      have h3 : n + T + i.val < n + T + n := by have := i.isLt; omega
      dsimp only [eSE_flat, Function.Embedding.coeFn_mk]
      rw [hjv, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, Nat.add_sub_cancel_left]
      simp [eFull, expPhaseEmbed1, batchTranscriptEquiv, batchLocalFlatEquiv, bExp, bOdd, T]; omega
    · have hjv : (seFlatEquiv2 n s W_se fitsSE (.inr r)).val = n + T + n + r.val := by
        simp [seFlatEquiv2, seFlatEquiv, hT_eq]
      have h1 : ¬ (n + T + n + r.val < n) := by omega
      have h2 : ¬ (n + T + n + r.val < n + T) := by omega
      have h3 : ¬ (n + T + n + r.val < n + T + n) := by omega
      dsimp only [eSE_flat, Function.Embedding.coeFn_mk]
      rw [hjv, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, Nat.add_sub_cancel_left]
      simp [eFull, expPhaseEmbed1, batchTranscriptEquiv, batchLocalFlatEquiv, bSeScr, bExp, bOdd, T]; omega
  have heAr_eq : eAr_flat = eAr_struct := by
    ext j
    obtain ⟨u, rfl⟩ := (wordsWorkOfFlat n W_ar fitsAr).surjective j
    change (eAr_flat (wordsWorkOfFlat n W_ar fitsAr u)).val =
      (eFull (expPhaseEmbed2 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin arScr) n
        ((wordsWorkOfFlat n W_ar fitsAr).symm (wordsWorkOfFlat n W_ar fitsAr u)))).val
    rw [Equiv.symm_apply_apply]
    rcases u with ((i | i) | r)
    · dsimp only [eAr_flat, Function.Embedding.coeFn_mk]
      rw [wordsWorkOfFlat_inl_inl_val, ite_eq_left i.isLt]
      simp [eFull, expPhaseEmbed2, batchTranscriptEquiv, batchLocalFlatEquiv, bExp, bOdd, T]; omega
    · dsimp only [eAr_flat, Function.Embedding.coeFn_mk]
      rw [wordsWorkOfFlat_inl_inr_val, ite_eq_right (by omega), ite_eq_left (by have := i.isLt; omega), Nat.add_sub_cancel_left]
      simp [eFull, expPhaseEmbed2, batchTranscriptEquiv, batchLocalFlatEquiv, bChar, bSeScr, bExp, bOdd, T]; omega
    · dsimp only [eAr_flat, Function.Embedding.coeFn_mk]
      rw [wordsWorkOfFlat_inr_val, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      simp [eFull, expPhaseEmbed2, batchTranscriptEquiv, batchLocalFlatEquiv, bArScr, bChar, bSeScr, bExp, bOdd, T]; omega
  let π : Fin ((s + s) * n) ≃ Fin T :=
    (finProdFinEquiv.symm.trans ((maskBatchLayout n s).symm.trans (transcriptFlatEquiv n s)))
  have hH_run (φ : Ket (Fin W_bp)) :
      run pHTr φ = run (([Seed.Native.allH ((s + s) * n)].map
        (Layer.rename (batchHadamardEmbed (R := Fin seScr) (S := Fin arScr) n (s + s)))).map
        (Layer.rename eFull.toEmbedding)) φ := by
    rw [Manuscript.Pair.map_rename_rename]
    have heH_eq : (batchHadamardEmbed (R := Fin seScr) (S := Fin arScr) n (s + s)).trans eFull.toEmbedding =
        π.toEmbedding.trans eHTr := by
      ext q
      change (eFull (batchHadamardEmbed (R := Fin seScr) (S := Fin arScr) n (s + s) q)).val = (eHTr (π q)).val
      dsimp only [eHTr, Function.Embedding.coeFn_mk]
      simp [π, eFull, batchHadamardEmbed, batchTranscriptEquiv, batchLocalFlatEquiv]; rfl
    rw [heH_eq, allH_rename_cast hT_eq π eHTr, allH_rename_perm]
  have hpTSE_eq :
      pTSE = ((pSE.map (Layer.rename (seFlatEquiv2 n s W_se fitsSE).symm.toEmbedding)).map
        (Layer.rename (expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin arScr) n))).map
        (Layer.rename eFull.toEmbedding) := by
    simp only [pTSE, Manuscript.Pair.map_rename_rename]
    exact congrArg (fun e => pSE.map (Layer.rename e)) heSE_eq
  have hpTAr_eq :
      pTAr = ((pAr.map (Layer.rename (wordsWorkOfFlat n W_ar fitsAr).symm.toEmbedding)).map
        (Layer.rename (expPhaseEmbed2 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin arScr) n))).map
        (Layer.rename eFull.toEmbedding) := by
    simp only [pTAr, Manuscript.Pair.map_rename_rename]
    exact congrArg (fun e => pAr.map (Layer.rename e)) heAr_eq
  have heFull_emb : eFull.toEmbedding =
      (batchTranscriptEquiv n s (Fin seScr) (Fin arScr)).toEmbedding.trans
        (batchLocalFlatEquiv n s seScr arScr).toEmbedding := rfl
  simp only [pBP, List.map_append, Manuscript.Pair.map_rename_rename, run_append]
  rw [hH_run ψ, hpTSE_eq, hpTAr_eq]
  simp only [heFull_emb, Manuscript.Pair.map_rename_rename, Function.Embedding.trans_assoc]
  rfl

/-! ## Section 3: 27-band flat layout and `emitMaskedCatalyticQFTMain` (`n ≥ 2`) -/

/-- The 27-band cumulative-offset layout for `MaskRoutedWire ... ⊕ Fin addScr`. -/
structure MaskedLayout where
  n : ℕ
  s : ℕ
  decScr : ℕ
  crtScr : ℕ
  seScr : ℕ
  prodScr : ℕ
  addScr : ℕ
  subScr : ℕ

namespace MaskedLayout

def T (L : MaskedLayout) : ℕ := L.n * (2 * L.s)
def b0 (_ : MaskedLayout) : ℕ := 0
def b1 (L : MaskedLayout) : ℕ := L.n
def b2 (L : MaskedLayout) : ℕ := 2 * L.n
def b3 (L : MaskedLayout) : ℕ := L.b2 + L.T
def b4 (L : MaskedLayout) : ℕ := L.b3 + L.n
def b5 (L : MaskedLayout) : ℕ := L.b4 + L.decScr
def b6 (L : MaskedLayout) : ℕ := L.b5 + L.T
def b7 (L : MaskedLayout) : ℕ := L.b6 + L.n
def b8 (L : MaskedLayout) : ℕ := L.b7 + L.decScr
def b9 (L : MaskedLayout) : ℕ := L.b8 + 1
def b10 (L : MaskedLayout) : ℕ := L.b9 + L.crtScr
def b11 (L : MaskedLayout) : ℕ := L.b10 + L.n
def b12 (L : MaskedLayout) : ℕ := L.b11 + L.n
def b13 (L : MaskedLayout) : ℕ := L.b12 + L.seScr
def b14 (L : MaskedLayout) : ℕ := L.b13 + L.addScr
def b15 (L : MaskedLayout) : ℕ := L.b14 + L.n
def b16 (L : MaskedLayout) : ℕ := L.b15 + L.n
def b17 (L : MaskedLayout) : ℕ := L.b16 + L.seScr
def b18 (L : MaskedLayout) : ℕ := L.b17 + L.n
def b19 (L : MaskedLayout) : ℕ := L.b18 + L.subScr
def b20 (L : MaskedLayout) : ℕ := L.b19 + L.n
def b21 (L : MaskedLayout) : ℕ := L.b20 + L.n
def b22 (L : MaskedLayout) : ℕ := L.b21 + L.prodScr
def b23 (L : MaskedLayout) : ℕ := L.b22 + L.addScr
def b24 (L : MaskedLayout) : ℕ := L.b23 + L.n
def b25 (L : MaskedLayout) : ℕ := L.b24 + L.prodScr
def b26 (L : MaskedLayout) : ℕ := L.b25 + L.subScr
def totalW (L : MaskedLayout) : ℕ := L.b26 + L.addScr

abbrev Wire (L : MaskedLayout) :=
  MaskRoutedWire L.n L.s (Fin L.decScr) (Fin L.crtScr) (Fin L.seScr) (Fin L.addScr)
    (Fin L.seScr) (Fin L.subScr)
    (MaskPhasePrivate L.n (Fin L.prodScr) (Fin L.addScr))
    (MaskPhasePrivate L.n (Fin L.prodScr) (Fin L.subScr)) ⊕ Fin L.addScr

noncomputable def toFlatVal (L : MaskedLayout) : Wire L → ℕ
  | .inl (.inl (.inl (.inl (.inl (.inr (.inl i)))))) => L.b0 + i.val
  | .inl (.inl (.inl (.inr (.inl (.inr (.inr (.inl i))))))) => L.b1 + i.val
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl tr)))))))) => L.b2 + (transcriptFlatEquiv L.n L.s tr).val
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))) => L.b3 + i.val
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr a))))))) => L.b4 + a.val
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr (.inl (.inl tr)))))))) => L.b5 + (transcriptFlatEquiv L.n L.s tr).val
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr (.inl (.inr i)))))))) => L.b6 + i.val
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr (.inr a))))))) => L.b7 + a.val
  | .inl (.inl (.inl (.inl (.inl (.inr (.inr ())))))) => L.b8
  | .inl (.inl (.inl (.inl (.inr r)))) => L.b9 + r.val
  | .inl (.inl (.inl (.inr (.inl (.inl (.inl i)))))) => L.b10 + i.val
  | .inl (.inl (.inl (.inr (.inl (.inl (.inr i)))))) => L.b11 + i.val
  | .inl (.inl (.inl (.inr (.inl (.inr (.inl r)))))) => L.b12 + r.val
  | .inl (.inl (.inl (.inr (.inl (.inr (.inr (.inr s))))))) => L.b13 + s.val
  | .inl (.inl (.inl (.inr (.inr (.inl (.inl i)))))) => L.b14 + i.val
  | .inl (.inl (.inl (.inr (.inr (.inl (.inr i)))))) => L.b15 + i.val
  | .inl (.inl (.inl (.inr (.inr (.inr (.inl r)))))) => L.b16 + r.val
  | .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl i))))))) => L.b17 + i.val
  | .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr s))))))) => L.b18 + s.val
  | .inl (.inl (.inr i)) => L.b19 + i.val
  | .inl (.inr (.inl (.inl i))) => L.b20 + i.val
  | .inl (.inr (.inl (.inr (.inl r)))) => L.b21 + r.val
  | .inl (.inr (.inl (.inr (.inr s)))) => L.b22 + s.val
  | .inl (.inr (.inr (.inl i))) => L.b23 + i.val
  | .inl (.inr (.inr (.inr (.inl r)))) => L.b24 + r.val
  | .inl (.inr (.inr (.inr (.inr s)))) => L.b25 + s.val
  | .inr s => L.b26 + s.val

theorem toFlatVal_lt (L : MaskedLayout) (w : Wire L) : L.toFlatVal w < L.totalW := by
  rcases w with (((((((((tr | i) | a) | ((tr | i) | a)) | (i | ⟨⟩)) | r) |
      (((i | i) | (r | (i | s))) | ((i | i) | (r | (i | s))))) | i) |
      ((i | (r | s)) | (i | (r | s)))) | s)
  all_goals
    dsimp only [toFlatVal, totalW, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15,
      b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, T]
    first | (have := i.isLt; omega) | (have := a.isLt; omega) | (have := r.isLt; omega)
          | (have := s.isLt; omega) | (have := (transcriptFlatEquiv L.n L.s tr).isLt; omega) | omega

private theorem layout_arith (L : MaskedLayout) :
    L.b0 = 0 ∧ L.b1 = L.n ∧ L.b2 = 2 * L.n ∧ L.b3 = L.b2 + L.T ∧ L.b4 = L.b3 + L.n ∧
    L.b5 = L.b4 + L.decScr ∧ L.b6 = L.b5 + L.T ∧ L.b7 = L.b6 + L.n ∧ L.b8 = L.b7 + L.decScr ∧
    L.b9 = L.b8 + 1 ∧ L.b10 = L.b9 + L.crtScr ∧ L.b11 = L.b10 + L.n ∧ L.b12 = L.b11 + L.n ∧
    L.b13 = L.b12 + L.seScr ∧ L.b14 = L.b13 + L.addScr ∧ L.b15 = L.b14 + L.n ∧ L.b16 = L.b15 + L.n ∧
    L.b17 = L.b16 + L.seScr ∧ L.b18 = L.b17 + L.n ∧ L.b19 = L.b18 + L.subScr ∧ L.b20 = L.b19 + L.n ∧
    L.b21 = L.b20 + L.n ∧ L.b22 = L.b21 + L.prodScr ∧ L.b23 = L.b22 + L.addScr ∧ L.b24 = L.b23 + L.n ∧
    L.b25 = L.b24 + L.prodScr ∧ L.b26 = L.b25 + L.subScr ∧ L.totalW = L.b26 + L.addScr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def bandOf (L : MaskedLayout) : Wire L → ℕ
  | .inl (.inl (.inl (.inl (.inl (.inr (.inl _)))))) => 0
  | .inl (.inl (.inl (.inr (.inl (.inr (.inr (.inl _))))))) => 1
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl _)))))))) => 2
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr _)))))))) => 3
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr _))))))) => 4
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr (.inl (.inl _)))))))) => 5
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr (.inl (.inr _)))))))) => 6
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr (.inr _))))))) => 7
  | .inl (.inl (.inl (.inl (.inl (.inr (.inr ())))))) => 8
  | .inl (.inl (.inl (.inl (.inr _)))) => 9
  | .inl (.inl (.inl (.inr (.inl (.inl (.inl _)))))) => 10
  | .inl (.inl (.inl (.inr (.inl (.inl (.inr _)))))) => 11
  | .inl (.inl (.inl (.inr (.inl (.inr (.inl _)))))) => 12
  | .inl (.inl (.inl (.inr (.inl (.inr (.inr (.inr _))))))) => 13
  | .inl (.inl (.inl (.inr (.inr (.inl (.inl _)))))) => 14
  | .inl (.inl (.inl (.inr (.inr (.inl (.inr _)))))) => 15
  | .inl (.inl (.inl (.inr (.inr (.inr (.inl _)))))) => 16
  | .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl _))))))) => 17
  | .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr _))))))) => 18
  | .inl (.inl (.inr _)) => 19
  | .inl (.inr (.inl (.inl _))) => 20
  | .inl (.inr (.inl (.inr (.inl _)))) => 21
  | .inl (.inr (.inl (.inr (.inr _)))) => 22
  | .inl (.inr (.inr (.inl _))) => 23
  | .inl (.inr (.inr (.inr (.inl _)))) => 24
  | .inl (.inr (.inr (.inr (.inr _)))) => 25
  | .inr _ => 26

noncomputable def bandStart (L : MaskedLayout) : ℕ → ℕ
  | 0 => L.b0 | 1 => L.b1 | 2 => L.b2 | 3 => L.b3 | 4 => L.b4 | 5 => L.b5 | 6 => L.b6
  | 7 => L.b7 | 8 => L.b8 | 9 => L.b9 | 10 => L.b10 | 11 => L.b11 | 12 => L.b12 | 13 => L.b13
  | 14 => L.b14 | 15 => L.b15 | 16 => L.b16 | 17 => L.b17 | 18 => L.b18 | 19 => L.b19
  | 20 => L.b20 | 21 => L.b21 | 22 => L.b22 | 23 => L.b23 | 24 => L.b24 | 25 => L.b25
  | 26 => L.b26 | _ => L.totalW

private theorem bandStart_le_succ (L : MaskedLayout) (k : ℕ) :
    L.bandStart k ≤ L.bandStart (k + 1) := by
  match k with
  | 0 => exact Nat.zero_le _
  | 1 => simp only [bandStart, b1, b2]; omega
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 =>
    exact Nat.le_add_right _ _
  | _ + 27 => exact le_rfl

private theorem bandStart_mono (L : MaskedLayout) {a b : ℕ} (h : a ≤ b) :
    L.bandStart a ≤ L.bandStart b :=
  monotone_nat_of_le_succ L.bandStart_le_succ h

private theorem toFlatVal_in_band (L : MaskedLayout) (w : Wire L) :
    L.bandStart (L.bandOf w) ≤ L.toFlatVal w ∧ L.toFlatVal w < L.bandStart (L.bandOf w + 1) := by
  rcases w with (((((((((tr | i) | a) | ((tr | i) | a)) | (i | ⟨⟩)) | r) |
      (((i | i) | (r | (i | s))) | ((i | i) | (r | (i | s))))) | i) |
      ((i | (r | s)) | (i | (r | s)))) | s)
  all_goals
    simp only [bandOf, bandStart, toFlatVal]
    constructor
    · first | exact Nat.le_add_right _ _ | exact le_rfl
    · first
      | exact Nat.add_lt_add_left i.isLt _
      | exact Nat.add_lt_add_left a.isLt _
      | exact Nat.add_lt_add_left r.isLt _
      | exact Nat.add_lt_add_left s.isLt _
      | exact Nat.add_lt_add_left (transcriptFlatEquiv L.n L.s tr).isLt _
      | exact Nat.lt_succ_self _
      | (dsimp only [b0, b1, b2]; have := i.isLt; omega)

private theorem bandOf_eq_of_toFlatVal_eq (L : MaskedLayout) {w1 w2 : Wire L}
    (h : L.toFlatVal w1 = L.toFlatVal w2) : L.bandOf w1 = L.bandOf w2 := by
  have h1 := L.toFlatVal_in_band w1
  have h2 := L.toFlatVal_in_band w2
  rcases lt_trichotomy (L.bandOf w1) (L.bandOf w2) with hlt | heq | hgt
  · have hm := L.bandStart_mono (show L.bandOf w1 + 1 ≤ L.bandOf w2 by omega); omega
  · exact heq
  · have hm := L.bandStart_mono (show L.bandOf w2 + 1 ≤ L.bandOf w1 by omega); omega

noncomputable def decodeBand (L : MaskedLayout) : ℕ → ℕ → Option (Wire L)
  | 0, off => if h : off < L.n then some (.inl (.inl (.inl (.inl (.inl (.inr (.inl ⟨off, h⟩))))))) else none
  | 1, off => if h : off < L.n then some (.inl (.inl (.inl (.inr (.inl (.inr (.inr (.inl ⟨off, h⟩)))))))) else none
  | 2, off => if h : off < L.n * (2 * L.s) then some (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl ((transcriptFlatEquiv L.n L.s).symm ⟨off, h⟩)))))))))) else none
  | 3, off => if h : off < L.n then some (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨off, h⟩))))))))) else none
  | 4, off => if h : off < L.decScr then some (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨off, h⟩)))))))) else none
  | 5, off => if h : off < L.n * (2 * L.s) then some (.inl (.inl (.inl (.inl (.inl (.inl (.inr (.inl (.inl ((transcriptFlatEquiv L.n L.s).symm ⟨off, h⟩)))))))))) else none
  | 6, off => if h : off < L.n then some (.inl (.inl (.inl (.inl (.inl (.inl (.inr (.inl (.inr ⟨off, h⟩))))))))) else none
  | 7, off => if h : off < L.decScr then some (.inl (.inl (.inl (.inl (.inl (.inl (.inr (.inr ⟨off, h⟩)))))))) else none
  | 8, _ => some (.inl (.inl (.inl (.inl (.inl (.inr (.inr ())))))))
  | 9, off => if h : off < L.crtScr then some (.inl (.inl (.inl (.inl (.inr ⟨off, h⟩))))) else none
  | 10, off => if h : off < L.n then some (.inl (.inl (.inl (.inr (.inl (.inl (.inl ⟨off, h⟩))))))) else none
  | 11, off => if h : off < L.n then some (.inl (.inl (.inl (.inr (.inl (.inl (.inr ⟨off, h⟩))))))) else none
  | 12, off => if h : off < L.seScr then some (.inl (.inl (.inl (.inr (.inl (.inr (.inl ⟨off, h⟩))))))) else none
  | 13, off => if h : off < L.addScr then some (.inl (.inl (.inl (.inr (.inl (.inr (.inr (.inr ⟨off, h⟩)))))))) else none
  | 14, off => if h : off < L.n then some (.inl (.inl (.inl (.inr (.inr (.inl (.inl ⟨off, h⟩))))))) else none
  | 15, off => if h : off < L.n then some (.inl (.inl (.inl (.inr (.inr (.inl (.inr ⟨off, h⟩))))))) else none
  | 16, off => if h : off < L.seScr then some (.inl (.inl (.inl (.inr (.inr (.inr (.inl ⟨off, h⟩))))))) else none
  | 17, off => if h : off < L.n then some (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl ⟨off, h⟩)))))))) else none
  | 18, off => if h : off < L.subScr then some (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr ⟨off, h⟩)))))))) else none
  | 19, off => if h : off < L.n then some (.inl (.inl (.inr ⟨off, h⟩))) else none
  | 20, off => if h : off < L.n then some (.inl (.inr (.inl (.inl ⟨off, h⟩)))) else none
  | 21, off => if h : off < L.prodScr then some (.inl (.inr (.inl (.inr (.inl ⟨off, h⟩))))) else none
  | 22, off => if h : off < L.addScr then some (.inl (.inr (.inl (.inr (.inr ⟨off, h⟩))))) else none
  | 23, off => if h : off < L.n then some (.inl (.inr (.inr (.inl ⟨off, h⟩)))) else none
  | 24, off => if h : off < L.prodScr then some (.inl (.inr (.inr (.inr (.inl ⟨off, h⟩))))) else none
  | 25, off => if h : off < L.subScr then some (.inl (.inr (.inr (.inr (.inr ⟨off, h⟩))))) else none
  | 26, off => if h : off < L.addScr then some (.inr ⟨off, h⟩) else none
  | _, _ => none

private theorem decodeBand_spec (L : MaskedLayout) (w : Wire L) :
    L.decodeBand (L.bandOf w) (L.toFlatVal w - L.bandStart (L.bandOf w)) = some w := by
  rcases w with (((((((((tr | i) | a) | ((tr | i) | a)) | (i | ⟨⟩)) | r) |
      (((i | i) | (r | (i | s))) | ((i | i) | (r | (i | s))))) | i) |
      ((i | (r | s)) | (i | (r | s)))) | s)
  all_goals simp only [bandOf, bandStart, toFlatVal, decodeBand, Nat.add_sub_cancel_left]
  all_goals
    first
    | rw [dite_eq_left i.isLt]
    | rw [dite_eq_left a.isLt]
    | rw [dite_eq_left r.isLt]
    | rw [dite_eq_left s.isLt]
    | (rw [dite_eq_left (transcriptFlatEquiv L.n L.s tr).isLt]; simp only [Fin.eta, Equiv.symm_apply_apply])

private theorem toFlatVal_injective (L : MaskedLayout) :
    Function.Injective (fun w : Wire L => (⟨L.toFlatVal w, L.toFlatVal_lt w⟩ : Fin L.totalW)) := by
  intro w1 w2 h
  have hv : L.toFlatVal w1 = L.toFlatVal w2 := congrArg Fin.val h
  have hb : L.bandOf w1 = L.bandOf w2 := L.bandOf_eq_of_toFlatVal_eq hv
  have hopt : some w1 = some w2 := by
    rw [← L.decodeBand_spec w1, ← L.decodeBand_spec w2, hb, hv]
  exact Option.some.inj hopt

private theorem card_wire_eq_totalW (L : MaskedLayout) :
    Fintype.card (Wire L) = Fintype.card (Fin L.totalW) := by
  have hL := L.layout_arith
  have hT : L.T = L.n * (2 * L.s) := rfl
  simp only [Wire, MaskRoutedWire, MaskWiredCore, MaskEstimatorWire, MaskSampleSupport,
    MaskPhasePrivate, QuotientOutput, Transcript,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_punit]
  omega

theorem toFlatVal_bijective (L : MaskedLayout) :
    Function.Bijective (fun w : Wire L => (⟨L.toFlatVal w, L.toFlatVal_lt w⟩ : Fin L.totalW)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨L.toFlatVal_injective, L.card_wire_eq_totalW⟩

noncomputable def equiv (L : MaskedLayout) : Wire L ≃ Fin L.totalW :=
  Equiv.ofBijective (fun w => ⟨L.toFlatVal w, L.toFlatVal_lt w⟩) L.toFlatVal_bijective

@[simp] theorem equiv_apply_val (L : MaskedLayout) (w : Wire L) :
    (L.equiv w).val = L.toFlatVal w := rfl

theorem equiv_catalyst_inl (L : MaskedLayout) (i : Fin L.n) :
    (L.equiv (maskRoutedCatalystPorts L.n L.s _ _ _ _ _ _ _ _ _ (.inl i))).val = i.val := by
  simp [equiv_apply_val, toFlatVal, maskRoutedCatalystPorts, b0]

theorem equiv_catalyst_inr (L : MaskedLayout) (i : Fin L.n) :
    (L.equiv (maskRoutedCatalystPorts L.n L.s _ _ _ _ _ _ _ _ _ (.inr i))).val = L.n + i.val := by
  simp [equiv_apply_val, toFlatVal, maskRoutedCatalystPorts, b1]

theorem fits_two_mul_n (L : MaskedLayout) : 2 * L.n ≤ L.totalW := by
  have := L.bandStart_mono (show 2 ≤ 27 by decide)
  simpa [bandStart, b2] using this

theorem b17_add_n_le (L : MaskedLayout) : L.b17 + L.n ≤ L.totalW := by
  have := L.bandStart_mono (show 18 ≤ 27 by decide)
  simpa [bandStart, b18] using this

theorem b19_add_n_le (L : MaskedLayout) : L.b19 + L.n ≤ L.totalW := by
  have := L.bandStart_mono (show 20 ≤ 27 by decide)
  simpa [bandStart, b20] using this

theorem n_le_b17 (L : MaskedLayout) : L.n ≤ L.b17 := by
  have := L.bandStart_mono (show 1 ≤ 17 by decide)
  simpa [bandStart, b1] using this

theorem bandPiece_lt (L : MaskedLayout) {m : ℕ} (f band base : ℕ → ℕ)
    (hspec : ∀ j < m, band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1))
    (j : Fin m) : f j.val < L.totalW :=
  Nat.lt_of_lt_of_le (hspec j.val j.isLt).2.2.2 (L.bandStart_mono (hspec j.val j.isLt).1)

theorem bandPiece_inj (L : MaskedLayout) {m : ℕ} (f band base : ℕ → ℕ)
    (hspec : ∀ j < m, band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1))
    {a b : Fin m} (h : f a.val = f b.val) : a = b := by
  obtain ⟨_, hba, hfa, hha⟩ := hspec a.val a.isLt
  obtain ⟨_, hbb, hfb, hhb⟩ := hspec b.val b.isLt
  have hband : band a.val = band b.val := by
    rcases lt_trichotomy (band a.val) (band b.val) with hlt | heq | hgt
    · have := L.bandStart_mono (show band a.val + 1 ≤ band b.val by omega); omega
    · exact heq
    · have := L.bandStart_mono (show band b.val + 1 ≤ band a.val by omega); omega
  rw [hband] at hba hfa
  exact Fin.ext (by omega)

noncomputable def eHAdd (L : MaskedLayout) : Fin L.n ↪ Fin L.totalW :=
  ⟨fun j => ⟨L.b19 + j.val, by have := j.isLt; have := L.b19_add_n_le; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

noncomputable def eAdd (L : MaskedLayout) {W_add : ℕ} (hW : W_add ≤ 2 * L.n + L.addScr) : Fin W_add ↪ Fin L.totalW :=
  let f : ℕ → ℕ := fun j => if j < L.n then L.b19 + j else if j < 2 * L.n then j - L.n else L.b26 + (j - 2 * L.n)
  let band : ℕ → ℕ := fun j => if j < L.n then 19 else if j < 2 * L.n then 0 else 26
  let base : ℕ → ℕ := fun b => match b with | 19 => 0 | 0 => L.n | _ => 2 * L.n
  have hspec : ∀ j < W_add, band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1) := by
    intro j hj
    by_cases h1 : j < L.n
    · simp only [f, band, base, h1, ↓reduceIte, bandStart, b20, Nat.sub_zero]
      exact ⟨by decide, Nat.zero_le _, trivial, Nat.add_lt_add_left h1 _⟩
    · by_cases h2 : j < 2 * L.n
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, b0, b1, Nat.zero_add]
        exact ⟨by decide, by omega, trivial, by omega⟩
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, totalW]
        exact ⟨by decide, by omega, trivial, by omega⟩
  ⟨fun j => ⟨f j.val, L.bandPiece_lt f band base hspec j⟩,
   fun _ _ hab => L.bandPiece_inj f band base hspec (congrArg Fin.val hab)⟩

noncomputable def eOdd (L : MaskedLayout) : Fin (2 * L.n) ↪ Fin L.totalW :=
  let f : ℕ → ℕ := fun j => if j < L.n then L.b10 + j else L.b14 + (j - L.n)
  let band : ℕ → ℕ := fun j => if j < L.n then 10 else 14
  let base : ℕ → ℕ := fun b => match b with | 10 => 0 | _ => L.n
  have hspec : ∀ j < 2 * L.n, band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1) := by
    intro j hj
    by_cases h1 : j < L.n
    · simp only [f, band, base, h1, ↓reduceIte, bandStart, b11, Nat.sub_zero]
      exact ⟨by decide, Nat.zero_le _, trivial, Nat.add_lt_add_left h1 _⟩
    · simp only [f, band, base, h1, ↓reduceIte, bandStart, b15]
      exact ⟨by decide, by omega, trivial, by omega⟩
  ⟨fun j => ⟨f j.val, L.bandPiece_lt f band base hspec j⟩,
   fun _ _ hab => L.bandPiece_inj f band base hspec (congrArg Fin.val hab)⟩

noncomputable def eHFour (L : MaskedLayout) : Fin L.n ↪ Fin L.totalW :=
  ⟨fun j => ⟨L.b17 + j.val, by have := j.isLt; have := L.b17_add_n_le; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

noncomputable def ePrepProd (L : MaskedLayout) {W_prod : ℕ} (hW : W_prod ≤ 3 * L.n + L.prodScr) : Fin W_prod ↪ Fin L.totalW :=
  let f : ℕ → ℕ := fun j => if j < L.n then j else if j < 2 * L.n then L.b17 + (j - L.n)
    else if j < 3 * L.n then L.b20 + (j - 2 * L.n) else L.b21 + (j - 3 * L.n)
  let band : ℕ → ℕ := fun j => if j < L.n then 0 else if j < 2 * L.n then 17 else if j < 3 * L.n then 20 else 21
  let base : ℕ → ℕ := fun b => match b with | 0 => 0 | 17 => L.n | 20 => 2 * L.n | _ => 3 * L.n
  have hspec : ∀ j < W_prod, band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1) := by
    intro j hj
    by_cases h1 : j < L.n
    · simp only [f, band, base, h1, ↓reduceIte, bandStart, b0, b1, Nat.zero_add, Nat.sub_zero]
      exact ⟨by decide, Nat.zero_le _, trivial, trivial⟩
    · by_cases h2 : j < 2 * L.n
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, b18]
        exact ⟨by decide, by omega, trivial, by omega⟩
      · by_cases h3 : j < 3 * L.n
        · simp only [f, band, base, h1, h2, h3, ↓reduceIte, bandStart, b21]
          exact ⟨by decide, by omega, trivial, by omega⟩
        · simp only [f, band, base, h1, h2, h3, ↓reduceIte, bandStart, b22]
          exact ⟨by decide, by omega, trivial, by omega⟩
  ⟨fun j => ⟨f j.val, L.bandPiece_lt f band base hspec j⟩,
   fun _ _ hab => L.bandPiece_inj f band base hspec (congrArg Fin.val hab)⟩

noncomputable def ePrepAdd (L : MaskedLayout) {W_add : ℕ} (hW : W_add ≤ 2 * L.n + L.addScr) : Fin W_add ↪ Fin L.totalW :=
  let f : ℕ → ℕ := fun j => if j < L.n then L.b20 + j else if j < 2 * L.n then L.b1 + (j - L.n) else L.b22 + (j - 2 * L.n)
  let band : ℕ → ℕ := fun j => if j < L.n then 20 else if j < 2 * L.n then 1 else 22
  let base : ℕ → ℕ := fun b => match b with | 20 => 0 | 1 => L.n | _ => 2 * L.n
  have hspec : ∀ j < W_add, band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1) := by
    intro j hj
    by_cases h1 : j < L.n
    · simp only [f, band, base, h1, ↓reduceIte, bandStart, b21, Nat.sub_zero]
      exact ⟨by decide, Nat.zero_le _, trivial, Nat.add_lt_add_left h1 _⟩
    · by_cases h2 : j < 2 * L.n
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, b1, b2]
        exact ⟨by decide, by omega, trivial, by omega⟩
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, b23]
        exact ⟨by decide, by omega, trivial, by omega⟩
  ⟨fun j => ⟨f j.val, L.bandPiece_lt f band base hspec j⟩,
   fun _ _ hab => L.bandPiece_inj f band base hspec (congrArg Fin.val hab)⟩

noncomputable def eBP1 (L : MaskedLayout) : Fin (L.n * (2 * L.s) + L.n + L.n + L.seScr + L.n + L.addScr) ↪ Fin L.totalW :=
  let c1 := L.T; let c2 := c1 + L.n; let c3 := c2 + L.n; let c4 := c3 + L.seScr; let c5 := c4 + L.n
  let f : ℕ → ℕ := fun j => if j < c1 then L.b2 + j
    else if j < c2 then L.b10 + (j - c1)
    else if j < c3 then L.b11 + (j - c2)
    else if j < c4 then L.b12 + (j - c3)
    else if j < c5 then L.b1 + (j - c4)
    else L.b13 + (j - c5)
  let band : ℕ → ℕ := fun j => if j < c1 then 2 else if j < c2 then 10 else if j < c3 then 11
    else if j < c4 then 12 else if j < c5 then 1 else 13
  let base : ℕ → ℕ := fun b => match b with | 2 => 0 | 10 => c1 | 11 => c2 | 12 => c3 | 1 => c4 | _ => c5
  have hspec : ∀ j < L.n * (2 * L.s) + L.n + L.n + L.seScr + L.n + L.addScr,
      band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1) := by
    intro j hj
    by_cases h1 : j < c1
    · simp only [f, band, base, h1, ↓reduceIte, bandStart, b3, Nat.sub_zero]
      exact ⟨by decide, Nat.zero_le _, trivial, Nat.add_lt_add_left h1 _⟩
    · by_cases h2 : j < c2
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, b11]
        exact ⟨by decide, by omega, trivial, by dsimp only [c2] at h2; omega⟩
      · by_cases h3 : j < c3
        · simp only [f, band, base, h1, h2, h3, ↓reduceIte, bandStart, b12]
          exact ⟨by decide, by omega, trivial, by dsimp only [c3] at h3; omega⟩
        · by_cases h4 : j < c4
          · simp only [f, band, base, h1, h2, h3, h4, ↓reduceIte, bandStart, b13]
            exact ⟨by decide, by omega, trivial, by dsimp only [c4] at h4; omega⟩
          · by_cases h5 : j < c5
            · simp only [f, band, base, h1, h2, h3, h4, h5, ↓reduceIte, bandStart, b1, b2]
              exact ⟨by decide, by omega, trivial, by dsimp only [c5] at h5; omega⟩
            · simp only [f, band, base, h1, h2, h3, h4, h5, ↓reduceIte, bandStart, b14]
              exact ⟨by decide, by omega, trivial, by dsimp only [c5, c4, c3, c2, c1, T] at h5 ⊢; omega⟩
  ⟨fun j => ⟨f j.val, L.bandPiece_lt f band base hspec j⟩,
   fun _ _ hab => L.bandPiece_inj f band base hspec (congrArg Fin.val hab)⟩

noncomputable def eBP2 (L : MaskedLayout) : Fin (L.n * (2 * L.s) + L.n + L.n + L.seScr + L.n + L.subScr) ↪ Fin L.totalW :=
  let c1 := L.T; let c2 := c1 + L.n; let c3 := c2 + L.n; let c4 := c3 + L.seScr; let c5 := c4 + L.n
  let f : ℕ → ℕ := fun j => if j < c1 then L.b5 + j
    else if j < c2 then L.b14 + (j - c1)
    else if j < c3 then L.b15 + (j - c2)
    else if j < c4 then L.b16 + (j - c3)
    else if j < c5 then L.b17 + (j - c4)
    else L.b18 + (j - c5)
  let band : ℕ → ℕ := fun j => if j < c1 then 5 else if j < c2 then 14 else if j < c3 then 15
    else if j < c4 then 16 else if j < c5 then 17 else 18
  let base : ℕ → ℕ := fun b => match b with | 5 => 0 | 14 => c1 | 15 => c2 | 16 => c3 | 17 => c4 | _ => c5
  have hspec : ∀ j < L.n * (2 * L.s) + L.n + L.n + L.seScr + L.n + L.subScr,
      band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1) := by
    intro j hj
    by_cases h1 : j < c1
    · simp only [f, band, base, h1, ↓reduceIte, bandStart, b6, Nat.sub_zero]
      exact ⟨by decide, Nat.zero_le _, trivial, Nat.add_lt_add_left h1 _⟩
    · by_cases h2 : j < c2
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, b15]
        exact ⟨by decide, by omega, trivial, by dsimp only [c2] at h2; omega⟩
      · by_cases h3 : j < c3
        · simp only [f, band, base, h1, h2, h3, ↓reduceIte, bandStart, b16]
          exact ⟨by decide, by omega, trivial, by dsimp only [c3] at h3; omega⟩
        · by_cases h4 : j < c4
          · simp only [f, band, base, h1, h2, h3, h4, ↓reduceIte, bandStart, b17]
            exact ⟨by decide, by omega, trivial, by dsimp only [c4] at h4; omega⟩
          · by_cases h5 : j < c5
            · simp only [f, band, base, h1, h2, h3, h4, h5, ↓reduceIte, bandStart, b18]
              exact ⟨by decide, by omega, trivial, by dsimp only [c5] at h5; omega⟩
            · simp only [f, band, base, h1, h2, h3, h4, h5, ↓reduceIte, bandStart, b19]
              exact ⟨by decide, by omega, trivial, by dsimp only [c5, c4, c3, c2, c1, T] at h5 ⊢; omega⟩
  ⟨fun j => ⟨f j.val, L.bandPiece_lt f band base hspec j⟩,
   fun _ _ hab => L.bandPiece_inj f band base hspec (congrArg Fin.val hab)⟩

noncomputable def eRO1 (L : MaskedLayout) : Fin (L.n * (2 * L.s)) ↪ Fin L.totalW :=
  ⟨fun j => ⟨L.b2 + j.val, by
    have := j.isLt; have hT : L.T = L.n * (2 * L.s) := rfl
    have h3 := L.bandStart_mono (show 3 ≤ 27 by decide); simp only [bandStart, b3] at h3; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

noncomputable def eRO2 (L : MaskedLayout) : Fin (L.n * (2 * L.s)) ↪ Fin L.totalW :=
  ⟨fun j => ⟨L.b5 + j.val, by
    have := j.isLt; have hT : L.T = L.n * (2 * L.s) := rfl
    have h6 := L.bandStart_mono (show 6 ≤ 27 by decide); simp only [bandStart, b6] at h6; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

noncomputable def eDec1 (L : MaskedLayout) {W_dec : ℕ} (hW : W_dec ≤ L.n * (2 * L.s) + L.n + L.decScr) : Fin W_dec ↪ Fin L.totalW :=
  ⟨fun j => ⟨L.b2 + j.val, by
    have := j.isLt; have hT : L.T = L.n * (2 * L.s) := rfl
    have h5 := L.bandStart_mono (show 5 ≤ 27 by decide); simp only [bandStart, b5, b4, b3] at h5; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

noncomputable def eDec2 (L : MaskedLayout) {W_dec : ℕ} (hW : W_dec ≤ L.n * (2 * L.s) + L.n + L.decScr) : Fin W_dec ↪ Fin L.totalW :=
  ⟨fun j => ⟨L.b5 + j.val, by
    have := j.isLt; have hT : L.T = L.n * (2 * L.s) := rfl
    have h8 := L.bandStart_mono (show 8 ≤ 27 by decide); simp only [bandStart, b8, b7, b6] at h8; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

noncomputable def eCRT (L : MaskedLayout) {W_crt : ℕ} (hW : W_crt ≤ 3 * L.n + 1 + L.crtScr) : Fin W_crt ↪ Fin L.totalW :=
  let f : ℕ → ℕ := fun j => if j < L.n then L.b3 + j else if j < 2 * L.n then L.b6 + (j - L.n)
    else if j < 3 * L.n then j - 2 * L.n else if j = 3 * L.n then L.b8 else L.b9 + (j - (3 * L.n + 1))
  let band : ℕ → ℕ := fun j => if j < L.n then 3 else if j < 2 * L.n then 6
    else if j < 3 * L.n then 0 else if j = 3 * L.n then 8 else 9
  let base : ℕ → ℕ := fun b => match b with | 3 => 0 | 6 => L.n | 0 => 2 * L.n | 8 => 3 * L.n | _ => 3 * L.n + 1
  have hspec : ∀ j < W_crt, band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1) := by
    intro j hj
    by_cases h1 : j < L.n
    · simp only [f, band, base, h1, ↓reduceIte, bandStart, b4, Nat.sub_zero]
      exact ⟨by decide, Nat.zero_le _, trivial, Nat.add_lt_add_left h1 _⟩
    · by_cases h2 : j < 2 * L.n
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, b7]
        exact ⟨by decide, by omega, trivial, by omega⟩
      · by_cases h3 : j < 3 * L.n
        · simp only [f, band, base, h1, h2, h3, ↓reduceIte, bandStart, b0, b1, Nat.zero_add]
          exact ⟨by decide, by omega, trivial, by omega⟩
        · by_cases h4 : j = 3 * L.n
          · dsimp only [f, band]
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
              ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
            simp only [base, bandStart, b9, h4, Nat.sub_self, Nat.add_zero]
            exact ⟨by decide, le_rfl, trivial, Nat.lt_succ_self _⟩
          · simp only [f, band, base, h1, h2, h3, h4, ↓reduceIte, bandStart, b10]
            exact ⟨by decide, by omega, trivial, by omega⟩
  ⟨fun j => ⟨f j.val, L.bandPiece_lt f band base hspec j⟩,
   fun _ _ hab => L.bandPiece_inj f band base hspec (congrArg Fin.val hab)⟩

noncomputable def eUnmProd (L : MaskedLayout) {W_prod : ℕ} (hW : W_prod ≤ 3 * L.n + L.prodScr) : Fin W_prod ↪ Fin L.totalW :=
  let f : ℕ → ℕ := fun j => if j < L.n then L.b19 + j else if j < 2 * L.n then L.b17 + (j - L.n)
    else if j < 3 * L.n then L.b23 + (j - 2 * L.n) else L.b24 + (j - 3 * L.n)
  let band : ℕ → ℕ := fun j => if j < L.n then 19 else if j < 2 * L.n then 17 else if j < 3 * L.n then 23 else 24
  let base : ℕ → ℕ := fun b => match b with | 19 => 0 | 17 => L.n | 23 => 2 * L.n | _ => 3 * L.n
  have hspec : ∀ j < W_prod, band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1) := by
    intro j hj
    by_cases h1 : j < L.n
    · simp only [f, band, base, h1, ↓reduceIte, bandStart, b20, Nat.sub_zero]
      exact ⟨by decide, Nat.zero_le _, trivial, Nat.add_lt_add_left h1 _⟩
    · by_cases h2 : j < 2 * L.n
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, b18]
        exact ⟨by decide, by omega, trivial, by omega⟩
      · by_cases h3 : j < 3 * L.n
        · simp only [f, band, base, h1, h2, h3, ↓reduceIte, bandStart, b24]
          exact ⟨by decide, by omega, trivial, by omega⟩
        · simp only [f, band, base, h1, h2, h3, ↓reduceIte, bandStart, b25]
          exact ⟨by decide, by omega, trivial, by omega⟩
  ⟨fun j => ⟨f j.val, L.bandPiece_lt f band base hspec j⟩,
   fun _ _ hab => L.bandPiece_inj f band base hspec (congrArg Fin.val hab)⟩

noncomputable def eUnmSub (L : MaskedLayout) {W_sub : ℕ} (hW : W_sub ≤ 2 * L.n + L.subScr) : Fin W_sub ↪ Fin L.totalW :=
  let f : ℕ → ℕ := fun j => if j < L.n then L.b23 + j else if j < 2 * L.n then L.b1 + (j - L.n) else L.b25 + (j - 2 * L.n)
  let band : ℕ → ℕ := fun j => if j < L.n then 23 else if j < 2 * L.n then 1 else 25
  let base : ℕ → ℕ := fun b => match b with | 23 => 0 | 1 => L.n | _ => 2 * L.n
  have hspec : ∀ j < W_sub, band j < 27 ∧ base (band j) ≤ j ∧
      f j = L.bandStart (band j) + (j - base (band j)) ∧ f j < L.bandStart (band j + 1) := by
    intro j hj
    by_cases h1 : j < L.n
    · simp only [f, band, base, h1, ↓reduceIte, bandStart, b24, Nat.sub_zero]
      exact ⟨by decide, Nat.zero_le _, trivial, Nat.add_lt_add_left h1 _⟩
    · by_cases h2 : j < 2 * L.n
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, b1, b2]
        exact ⟨by decide, by omega, trivial, by omega⟩
      · simp only [f, band, base, h1, h2, ↓reduceIte, bandStart, b26]
        exact ⟨by decide, by omega, trivial, by omega⟩
  ⟨fun j => ⟨f j.val, L.bandPiece_lt f band base hspec j⟩,
   fun _ _ hab => L.bandPiece_inj f band base hspec (congrArg Fin.val hab)⟩

theorem eHAdd_val (L : MaskedLayout) (j : Fin L.n) : (L.eHAdd j).val = L.b19 + j.val := rfl
theorem eAdd_val (L : MaskedLayout) {W_add : ℕ} (hW : W_add ≤ 2 * L.n + L.addScr) (j : Fin W_add) :
    (L.eAdd hW j).val = if j.val < L.n then L.b19 + j.val else if j.val < 2 * L.n then j.val - L.n else L.b26 + (j.val - 2 * L.n) := rfl
theorem eOdd_val (L : MaskedLayout) (j : Fin (2 * L.n)) :
    (L.eOdd j).val = if j.val < L.n then L.b10 + j.val else L.b14 + (j.val - L.n) := rfl
theorem eHFour_val (L : MaskedLayout) (j : Fin L.n) : (L.eHFour j).val = L.b17 + j.val := rfl
theorem ePrepProd_val (L : MaskedLayout) {W_prod : ℕ} (hW : W_prod ≤ 3 * L.n + L.prodScr) (j : Fin W_prod) :
    (L.ePrepProd hW j).val = if j.val < L.n then j.val else if j.val < 2 * L.n then L.b17 + (j.val - L.n)
      else if j.val < 3 * L.n then L.b20 + (j.val - 2 * L.n) else L.b21 + (j.val - 3 * L.n) := rfl
theorem ePrepAdd_val (L : MaskedLayout) {W_add : ℕ} (hW : W_add ≤ 2 * L.n + L.addScr) (j : Fin W_add) :
    (L.ePrepAdd hW j).val = if j.val < L.n then L.b20 + j.val else if j.val < 2 * L.n then L.b1 + (j.val - L.n)
      else L.b22 + (j.val - 2 * L.n) := rfl
theorem eBP1_val (L : MaskedLayout) (j : Fin (L.n * (2 * L.s) + L.n + L.n + L.seScr + L.n + L.addScr)) :
    (L.eBP1 j).val =
      if j.val < L.T then L.b2 + j.val
      else if j.val < L.T + L.n then L.b10 + (j.val - L.T)
      else if j.val < L.T + L.n + L.n then L.b11 + (j.val - (L.T + L.n))
      else if j.val < L.T + L.n + L.n + L.seScr then L.b12 + (j.val - (L.T + L.n + L.n))
      else if j.val < L.T + L.n + L.n + L.seScr + L.n then L.b1 + (j.val - (L.T + L.n + L.n + L.seScr))
      else L.b13 + (j.val - (L.T + L.n + L.n + L.seScr + L.n)) := rfl
theorem eBP2_val (L : MaskedLayout) (j : Fin (L.n * (2 * L.s) + L.n + L.n + L.seScr + L.n + L.subScr)) :
    (L.eBP2 j).val =
      if j.val < L.T then L.b5 + j.val
      else if j.val < L.T + L.n then L.b14 + (j.val - L.T)
      else if j.val < L.T + L.n + L.n then L.b15 + (j.val - (L.T + L.n))
      else if j.val < L.T + L.n + L.n + L.seScr then L.b16 + (j.val - (L.T + L.n + L.n))
      else if j.val < L.T + L.n + L.n + L.seScr + L.n then L.b17 + (j.val - (L.T + L.n + L.n + L.seScr))
      else L.b18 + (j.val - (L.T + L.n + L.n + L.seScr + L.n)) := rfl
theorem eRO1_val (L : MaskedLayout) (j : Fin (L.n * (2 * L.s))) : (L.eRO1 j).val = L.b2 + j.val := rfl
theorem eRO2_val (L : MaskedLayout) (j : Fin (L.n * (2 * L.s))) : (L.eRO2 j).val = L.b5 + j.val := rfl
theorem eDec1_val (L : MaskedLayout) {W_dec : ℕ} (hW : W_dec ≤ L.n * (2 * L.s) + L.n + L.decScr) (j : Fin W_dec) :
    (L.eDec1 hW j).val = L.b2 + j.val := rfl
theorem eDec2_val (L : MaskedLayout) {W_dec : ℕ} (hW : W_dec ≤ L.n * (2 * L.s) + L.n + L.decScr) (j : Fin W_dec) :
    (L.eDec2 hW j).val = L.b5 + j.val := rfl
theorem eCRT_val (L : MaskedLayout) {W_crt : ℕ} (hW : W_crt ≤ 3 * L.n + 1 + L.crtScr) (j : Fin W_crt) :
    (L.eCRT hW j).val = if j.val < L.n then L.b3 + j.val else if j.val < 2 * L.n then L.b6 + (j.val - L.n)
      else if j.val < 3 * L.n then j.val - 2 * L.n else if j.val = 3 * L.n then L.b8 else L.b9 + (j.val - (3 * L.n + 1)) := rfl
theorem eUnmProd_val (L : MaskedLayout) {W_prod : ℕ} (hW : W_prod ≤ 3 * L.n + L.prodScr) (j : Fin W_prod) :
    (L.eUnmProd hW j).val = if j.val < L.n then L.b19 + j.val else if j.val < 2 * L.n then L.b17 + (j.val - L.n)
      else if j.val < 3 * L.n then L.b23 + (j.val - 2 * L.n) else L.b24 + (j.val - 3 * L.n) := rfl
theorem eUnmSub_val (L : MaskedLayout) {W_sub : ℕ} (hW : W_sub ≤ 2 * L.n + L.subScr) (j : Fin W_sub) :
    (L.eUnmSub hW j).val = if j.val < L.n then L.b23 + j.val else if j.val < 2 * L.n then L.b1 + (j.val - L.n)
      else L.b25 + (j.val - 2 * L.n) := rfl

abbrev F (L : MaskedLayout) := MaskPhasePrivate L.n (Fin L.prodScr) (Fin L.addScr)
abbrev U (L : MaskedLayout) := MaskPhasePrivate L.n (Fin L.prodScr) (Fin L.subScr)
abbrev addPorts (L : MaskedLayout) := maskAdditivePorts L.n L.s (Fin L.decScr) (Fin L.crtScr) (Fin L.seScr) (Fin L.addScr) (Fin L.seScr) (Fin L.subScr) L.F L.U (Fin L.addScr)
abbrev oddPorts (L : MaskedLayout) := maskOddPorts L.n L.s (Fin L.decScr) (Fin L.crtScr) (Fin L.seScr) (Fin L.addScr) (Fin L.seScr) (Fin L.subScr) L.F L.U (Fin L.addScr)
abbrev addWordPorts (L : MaskedLayout) := maskAdditiveWordPorts L.n L.s (Fin L.decScr) (Fin L.crtScr) (Fin L.seScr) (Fin L.addScr) (Fin L.seScr) (Fin L.subScr) L.F L.U (Fin L.addScr)
abbrev outPorts (L : MaskedLayout) := maskOutputPorts L.n L.s (Fin L.decScr) (Fin L.crtScr) (Fin L.seScr) (Fin L.addScr) (Fin L.seScr) (Fin L.subScr) L.F L.U (Fin L.addScr)
abbrev spine (L : MaskedLayout) := maskEstimatorSpine L.n L.s (Fin L.decScr) (Fin L.crtScr) (Fin L.seScr) (Fin L.addScr) (Fin L.seScr) (Fin L.subScr) L.F L.U
abbrev prepWrap (L : MaskedLayout) : MaskPhaseWire L.n (Fin L.prodScr) (Fin L.addScr) ↪ L.Wire :=
  ((Function.Embedding.inl.trans (maskFourierRoute L.n (Fin L.prodScr) (Fin L.addScr) L.U).toEmbedding).trans L.spine).trans Function.Embedding.inl
abbrev unmWrap (L : MaskedLayout) : MaskPhaseWire L.n (Fin L.prodScr) (Fin L.subScr) ↪ L.Wire :=
  (((Function.Embedding.inl.trans (maskFourierRoute L.n (Fin L.prodScr) (Fin L.subScr) L.F).toEmbedding).trans
    (maskFourierSwap L.n L.U L.F).toEmbedding).trans L.spine).trans Function.Embedding.inl
abbrev midWrap (L : MaskedLayout) : MaskWiredCore L.n L.s (Fin L.decScr) (Fin L.crtScr) (Fin L.seScr) (Fin L.addScr) (Fin L.seScr) (Fin L.subScr) ↪ L.Wire :=
  (Function.Embedding.inl.trans Function.Embedding.inl).trans Function.Embedding.inl

theorem eHAdd_eq (L : MaskedLayout) : L.eHAdd = L.addWordPorts.trans L.equiv.toEmbedding := by
  ext j; simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eHAdd_val, addWordPorts,
    maskAdditiveWordPorts, Function.Embedding.coeFn_mk, equiv_apply_val, toFlatVal]

theorem eHAdd_pre_eq (L : MaskedLayout) :
    L.eHAdd = (Function.Embedding.inl.trans (Function.Embedding.inl.trans L.addPorts)).trans L.equiv.toEmbedding := by
  ext j; simp only [Function.Embedding.trans_apply, Function.Embedding.inl_apply, Equiv.coe_toEmbedding,
    eHAdd_val, addPorts, maskAdditivePorts, Function.Embedding.coeFn_mk, equiv_apply_val, toFlatVal]

theorem eOdd_eq (L : MaskedLayout) :
    L.eOdd = ((wordsEquiv L.n).symm.toEmbedding.trans L.oddPorts).trans L.equiv.toEmbedding := by
  ext j; obtain ⟨u, rfl⟩ := (wordsEquiv L.n).surjective j
  rcases u with i | i
  · have hj : (wordsEquiv L.n (.inl i)).val = i.val := by simp
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      eOdd_val, oddPorts, maskOddPorts, Function.Embedding.coeFn_mk, equiv_apply_val, toFlatVal,
      hj, i.isLt, ↓reduceIte]
  · have hj : (wordsEquiv L.n (.inr i)).val = L.n + i.val := by simp
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      eOdd_val, oddPorts, maskOddPorts, Function.Embedding.coeFn_mk, equiv_apply_val, toFlatVal,
      hj, show ¬ (L.n + i.val < L.n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem eHFour_eq (L : MaskedLayout) :
    L.eHFour = ((Function.Embedding.inr.trans (Function.Embedding.inl.trans Function.Embedding.inl)).trans L.prepWrap).trans L.equiv.toEmbedding := by
  ext j; simp only [Function.Embedding.trans_apply, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
    Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk, eHFour_val, prepWrap, spine,
    maskEstimatorSpine, maskFourierRoute, equiv_apply_val, toFlatVal]

theorem eAdd_eq {n s decScr crtScr seScr prodScr subScr W_add : ℕ} (fitsAdd : 2 * n ≤ W_add)
    (hW : W_add ≤ 2 * n + (W_add - 2 * n)) :
    let L : MaskedLayout := ⟨n, s, decScr, crtScr, seScr, prodScr, W_add - 2 * n, subScr⟩
    L.eAdd hW = ((wordsWorkOfFlat n W_add fitsAdd).symm.toEmbedding.trans L.addPorts).trans L.equiv.toEmbedding := by
  intro L; have hLn : L.n = n := rfl
  ext j; obtain ⟨u, rfl⟩ := (wordsWorkOfFlat n W_add fitsAdd).surjective j
  rcases u with (i | i) | r
  · have hj : (wordsWorkOfFlat n W_add fitsAdd (.inl (.inl i))).val = i.val := wordsWorkOfFlat_inl_inl_val _ _ _ _
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      eAdd_val, addPorts, maskAdditivePorts, Function.Embedding.coeFn_mk, equiv_apply_val, toFlatVal,
      hLn, hj, i.isLt, ↓reduceIte]
  · have hj : (wordsWorkOfFlat n W_add fitsAdd (.inl (.inr i))).val = n + i.val := wordsWorkOfFlat_inl_inr_val _ _ _ _
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      eAdd_val, addPorts, maskAdditivePorts, Function.Embedding.coeFn_mk, equiv_apply_val, toFlatVal,
      b0, hLn, hj, show ¬ (n + i.val < n) by omega, show n + i.val < 2 * n by have := i.isLt; omega,
      ↓reduceIte, Nat.add_sub_cancel_left, Nat.zero_add]
  · have hj : (wordsWorkOfFlat n W_add fitsAdd (.inr r)).val = 2 * n + r.val := wordsWorkOfFlat_inr_val _ _ _ _
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      eAdd_val, addPorts, maskAdditivePorts, Function.Embedding.coeFn_mk, equiv_apply_val, toFlatVal,
      hLn, hj, show ¬ (2 * n + r.val < n) by omega, show ¬ (2 * n + r.val < 2 * n) by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]

theorem ePrepProd_eq {n s decScr crtScr seScr addScr subScr W_prod : ℕ} (fitsProd : 3 * n ≤ W_prod)
    (hW : W_prod ≤ 3 * n + (W_prod - 3 * n)) :
    let L : MaskedLayout := ⟨n, s, decScr, crtScr, seScr, W_prod - 3 * n, addScr, subScr⟩
    L.ePrepProd hW = (((prodFlatEquiv n W_prod fitsProd).symm.toEmbedding.trans
      (expPhaseEmbed1 (I := Words n) (R := Fin (W_prod - 3 * n)) (S := Fin addScr) n)).trans L.prepWrap).trans L.equiv.toEmbedding := by
  intro L; have hLn : L.n = n := rfl
  ext j; obtain ⟨u, rfl⟩ := (prodFlatEquiv n W_prod fitsProd).surjective j
  rcases u with ((i | i) | i) | r
  · have hj : (prodFlatEquiv n W_prod fitsProd (.inl (.inl (.inl i)))).val = i.val := by
      simp [prodFlatEquiv, finSumFinEquiv_apply_left]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk, ePrepProd_val, expPhaseEmbed1,
      prepWrap, spine, maskEstimatorSpine, maskFourierRoute, equiv_apply_val, toFlatVal, b0, hLn, hj,
      i.isLt, ↓reduceIte, Nat.zero_add]
  · have hj : (prodFlatEquiv n W_prod fitsProd (.inl (.inl (.inr i)))).val = n + i.val := by
      simp [prodFlatEquiv, finSumFinEquiv_apply_left]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk, ePrepProd_val, expPhaseEmbed1,
      prepWrap, spine, maskEstimatorSpine, maskFourierRoute, equiv_apply_val, toFlatVal, hLn, hj,
      show ¬ (n + i.val < n) by omega, show n + i.val < 2 * n by have := i.isLt; omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  · have hj : (prodFlatEquiv n W_prod fitsProd (.inl (.inr i))).val = 2 * n + i.val := by
      simp [prodFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk, ePrepProd_val, expPhaseEmbed1,
      prepWrap, spine, maskEstimatorSpine, maskFourierRoute, equiv_apply_val, toFlatVal, hLn, hj,
      show ¬ (2 * n + i.val < n) by omega, show ¬ (2 * n + i.val < 2 * n) by omega,
      show 2 * n + i.val < 3 * n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · have hj : (prodFlatEquiv n W_prod fitsProd (.inr r)).val = 3 * n + r.val := by
      simp [prodFlatEquiv, finSumFinEquiv_apply_right]; omega
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk, ePrepProd_val, expPhaseEmbed1,
      prepWrap, spine, maskEstimatorSpine, maskFourierRoute, equiv_apply_val, toFlatVal, hLn, hj,
      show ¬ (3 * n + r.val < n) by omega, show ¬ (3 * n + r.val < 2 * n) by omega,
      show ¬ (3 * n + r.val < 3 * n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem ePrepAdd_eq {n s decScr crtScr seScr prodScr subScr W_add : ℕ} (fitsAdd : 2 * n ≤ W_add)
    (hW : W_add ≤ 2 * n + (W_add - 2 * n)) :
    let L : MaskedLayout := ⟨n, s, decScr, crtScr, seScr, prodScr, W_add - 2 * n, subScr⟩
    L.ePrepAdd hW = (((wordsWorkOfFlat n W_add fitsAdd).symm.toEmbedding.trans
      (expPhaseEmbed2 (I := Words n) (R := Fin prodScr) (S := Fin (W_add - 2 * n)) n)).trans L.prepWrap).trans L.equiv.toEmbedding := by
  intro L; have hLn : L.n = n := rfl
  ext j; obtain ⟨u, rfl⟩ := (wordsWorkOfFlat n W_add fitsAdd).surjective j
  rcases u with (i | i) | r
  · have hj : (wordsWorkOfFlat n W_add fitsAdd (.inl (.inl i))).val = i.val := wordsWorkOfFlat_inl_inl_val _ _ _ _
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk, ePrepAdd_val, expPhaseEmbed2,
      prepWrap, spine, maskEstimatorSpine, maskFourierRoute, equiv_apply_val, toFlatVal, hLn, hj, i.isLt, ↓reduceIte]
  · have hj : (wordsWorkOfFlat n W_add fitsAdd (.inl (.inr i))).val = n + i.val := wordsWorkOfFlat_inl_inr_val _ _ _ _
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk, ePrepAdd_val, expPhaseEmbed2,
      prepWrap, spine, maskEstimatorSpine, maskFourierRoute, equiv_apply_val, toFlatVal, hLn, hj,
      show ¬ (n + i.val < n) by omega, show n + i.val < 2 * n by have := i.isLt; omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  · have hj : (wordsWorkOfFlat n W_add fitsAdd (.inr r)).val = 2 * n + r.val := wordsWorkOfFlat_inr_val _ _ _ _
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk, ePrepAdd_val, expPhaseEmbed2,
      prepWrap, spine, maskEstimatorSpine, maskFourierRoute, equiv_apply_val, toFlatVal, hLn, hj,
      show ¬ (2 * n + r.val < n) by omega, show ¬ (2 * n + r.val < 2 * n) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]

theorem eUnmProd_eq {n s decScr crtScr seScr addScr subScr W_prod : ℕ} (fitsProd : 3 * n ≤ W_prod)
    (hW : W_prod ≤ 3 * n + (W_prod - 3 * n)) :
    let L : MaskedLayout := ⟨n, s, decScr, crtScr, seScr, W_prod - 3 * n, addScr, subScr⟩
    L.eUnmProd hW = (((prodFlatEquiv n W_prod fitsProd).symm.toEmbedding.trans
      (expPhaseEmbed1 (I := Words n) (R := Fin (W_prod - 3 * n)) (S := Fin subScr) n)).trans L.unmWrap).trans L.equiv.toEmbedding := by
  intro L; have hLn : L.n = n := rfl
  ext j; obtain ⟨u, rfl⟩ := (prodFlatEquiv n W_prod fitsProd).surjective j
  rcases u with ((i | i) | i) | r
  · have hj : (prodFlatEquiv n W_prod fitsProd (.inl (.inl (.inl i)))).val = i.val := by
      simp [prodFlatEquiv, finSumFinEquiv_apply_left]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Equiv.sumComm_apply, Equiv.coe_refl,
      id_eq, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr, Function.Embedding.coeFn_mk,
      eUnmProd_val, expPhaseEmbed1, unmWrap, spine, maskEstimatorSpine, maskFourierRoute, maskFourierSwap,
      equiv_apply_val, toFlatVal, hLn, hj, i.isLt, ↓reduceIte]
  · have hj : (prodFlatEquiv n W_prod fitsProd (.inl (.inl (.inr i)))).val = n + i.val := by
      simp [prodFlatEquiv, finSumFinEquiv_apply_left]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Equiv.sumComm_apply, Equiv.coe_refl,
      id_eq, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr, Function.Embedding.coeFn_mk,
      eUnmProd_val, expPhaseEmbed1, unmWrap, spine, maskEstimatorSpine, maskFourierRoute, maskFourierSwap,
      equiv_apply_val, toFlatVal, hLn, hj, show ¬ (n + i.val < n) by omega,
      show n + i.val < 2 * n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · have hj : (prodFlatEquiv n W_prod fitsProd (.inl (.inr i))).val = 2 * n + i.val := by
      simp [prodFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Equiv.sumComm_apply, Equiv.coe_refl,
      id_eq, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr, Function.Embedding.coeFn_mk,
      eUnmProd_val, expPhaseEmbed1, unmWrap, spine, maskEstimatorSpine, maskFourierRoute, maskFourierSwap,
      equiv_apply_val, toFlatVal, hLn, hj, show ¬ (2 * n + i.val < n) by omega,
      show ¬ (2 * n + i.val < 2 * n) by omega, show 2 * n + i.val < 3 * n by have := i.isLt; omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
  · have hj : (prodFlatEquiv n W_prod fitsProd (.inr r)).val = 3 * n + r.val := by
      simp [prodFlatEquiv, finSumFinEquiv_apply_right]; omega
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Equiv.sumComm_apply, Equiv.coe_refl,
      id_eq, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr, Function.Embedding.coeFn_mk,
      eUnmProd_val, expPhaseEmbed1, unmWrap, spine, maskEstimatorSpine, maskFourierRoute, maskFourierSwap,
      equiv_apply_val, toFlatVal, hLn, hj, show ¬ (3 * n + r.val < n) by omega,
      show ¬ (3 * n + r.val < 2 * n) by omega, show ¬ (3 * n + r.val < 3 * n) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]

theorem eUnmSub_eq {n s decScr crtScr seScr prodScr addScr W_sub : ℕ} (fitsSub : 2 * n ≤ W_sub)
    (hW : W_sub ≤ 2 * n + (W_sub - 2 * n)) :
    let L : MaskedLayout := ⟨n, s, decScr, crtScr, seScr, prodScr, addScr, W_sub - 2 * n⟩
    L.eUnmSub hW = (((wordsWorkOfFlat n W_sub fitsSub).symm.toEmbedding.trans
      (expPhaseEmbed2 (I := Words n) (R := Fin prodScr) (S := Fin (W_sub - 2 * n)) n)).trans L.unmWrap).trans L.equiv.toEmbedding := by
  intro L; have hLn : L.n = n := rfl
  ext j; obtain ⟨u, rfl⟩ := (wordsWorkOfFlat n W_sub fitsSub).surjective j
  rcases u with (i | i) | r
  · have hj : (wordsWorkOfFlat n W_sub fitsSub (.inl (.inl i))).val = i.val := wordsWorkOfFlat_inl_inl_val _ _ _ _
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Equiv.sumComm_apply, Equiv.coe_refl,
      id_eq, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr, Function.Embedding.coeFn_mk,
      eUnmSub_val, expPhaseEmbed2, unmWrap, spine, maskEstimatorSpine, maskFourierRoute, maskFourierSwap,
      equiv_apply_val, toFlatVal, hLn, hj, i.isLt, ↓reduceIte]
  · have hj : (wordsWorkOfFlat n W_sub fitsSub (.inl (.inr i))).val = n + i.val := wordsWorkOfFlat_inl_inr_val _ _ _ _
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Equiv.sumComm_apply, Equiv.coe_refl,
      id_eq, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr, Function.Embedding.coeFn_mk,
      eUnmSub_val, expPhaseEmbed2, unmWrap, spine, maskEstimatorSpine, maskFourierRoute, maskFourierSwap,
      equiv_apply_val, toFlatVal, hLn, hj, show ¬ (n + i.val < n) by omega,
      show n + i.val < 2 * n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · have hj : (wordsWorkOfFlat n W_sub fitsSub (.inr r)).val = 2 * n + r.val := wordsWorkOfFlat_inr_val _ _ _ _
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Equiv.sumComm_apply, Equiv.coe_refl,
      id_eq, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr, Function.Embedding.coeFn_mk,
      eUnmSub_val, expPhaseEmbed2, unmWrap, spine, maskEstimatorSpine, maskFourierRoute, maskFourierSwap,
      equiv_apply_val, toFlatVal, hLn, hj, show ¬ (2 * n + r.val < n) by omega,
      show ¬ (2 * n + r.val < 2 * n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem eBP1_eq (L : MaskedLayout) :
    (batchLocalFlatEquiv L.n L.s L.seScr L.addScr).toEmbedding.trans L.eBP1 =
      ((middlePrepEmbed1 L.n L.s (Fin L.decScr) (Fin L.crtScr) (Fin L.seScr) (Fin L.addScr) (Fin L.seScr) (Fin L.subScr)).trans L.midWrap).trans L.equiv.toEmbedding := by
  ext u; rcases u with tr | ((i | i) | (r | (i | s')))
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP1_val, batchLocalFlatEquiv,
      middlePrepEmbed1, midWrap, equiv_apply_val, toFlatVal, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
      show (transcriptFlatEquiv L.n L.s tr).val < L.T from (transcriptFlatEquiv L.n L.s tr).isLt, ↓reduceIte]; rfl
  · have hv : (batchLocalFlatEquiv L.n L.s L.seScr L.addScr (.inr (.inl (.inl i)))).val = L.T + i.val := by
      simp [batchLocalFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, T]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP1_val, hv, middlePrepEmbed1, midWrap,
      equiv_apply_val, toFlatVal, show ¬ (L.T + i.val < L.T) by omega,
      show L.T + i.val < L.T + L.n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]; rfl
  · have hv : (batchLocalFlatEquiv L.n L.s L.seScr L.addScr (.inr (.inl (.inr i)))).val = L.T + L.n + i.val := by
      simp [batchLocalFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, T]; omega
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP1_val, hv, middlePrepEmbed1, midWrap,
      equiv_apply_val, toFlatVal, show ¬ (L.T + L.n + i.val < L.T) by omega,
      show ¬ (L.T + L.n + i.val < L.T + L.n) by omega,
      show L.T + L.n + i.val < L.T + L.n + L.n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]; rfl
  · have hv : (batchLocalFlatEquiv L.n L.s L.seScr L.addScr (.inr (.inr (.inl r)))).val = L.T + L.n + L.n + r.val := by
      simp [batchLocalFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, T]; omega
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP1_val, hv, middlePrepEmbed1, midWrap,
      equiv_apply_val, toFlatVal, show ¬ (L.T + L.n + L.n + r.val < L.T) by omega,
      show ¬ (L.T + L.n + L.n + r.val < L.T + L.n) by omega,
      show ¬ (L.T + L.n + L.n + r.val < L.T + L.n + L.n) by omega,
      show L.T + L.n + L.n + r.val < L.T + L.n + L.n + L.seScr by have := r.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]; rfl
  · have hv : (batchLocalFlatEquiv L.n L.s L.seScr L.addScr (.inr (.inr (.inr (.inl i))))).val = L.T + L.n + L.n + L.seScr + i.val := by
      simp [batchLocalFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, T]; omega
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP1_val, hv, middlePrepEmbed1, midWrap,
      equiv_apply_val, toFlatVal, show ¬ (L.T + L.n + L.n + L.seScr + i.val < L.T) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + i.val < L.T + L.n) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + i.val < L.T + L.n + L.n) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + i.val < L.T + L.n + L.n + L.seScr) by omega,
      show L.T + L.n + L.n + L.seScr + i.val < L.T + L.n + L.n + L.seScr + L.n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]; rfl
  · have hv : (batchLocalFlatEquiv L.n L.s L.seScr L.addScr (.inr (.inr (.inr (.inr s'))))).val = L.T + L.n + L.n + L.seScr + L.n + s'.val := by
      simp [batchLocalFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, T]; omega
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP1_val, hv, middlePrepEmbed1, midWrap,
      equiv_apply_val, toFlatVal, show ¬ (L.T + L.n + L.n + L.seScr + L.n + s'.val < L.T) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + L.n + s'.val < L.T + L.n) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + L.n + s'.val < L.T + L.n + L.n) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + L.n + s'.val < L.T + L.n + L.n + L.seScr) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + L.n + s'.val < L.T + L.n + L.n + L.seScr + L.n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]; rfl

theorem eBP2_eq (L : MaskedLayout) :
    (batchLocalFlatEquiv L.n L.s L.seScr L.subScr).toEmbedding.trans L.eBP2 =
      ((middlePrepEmbed2 L.n L.s (Fin L.decScr) (Fin L.crtScr) (Fin L.seScr) (Fin L.addScr) (Fin L.seScr) (Fin L.subScr)).trans L.midWrap).trans L.equiv.toEmbedding := by
  ext u; rcases u with tr | ((i | i) | (r | (i | s')))
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP2_val, batchLocalFlatEquiv,
      middlePrepEmbed2, midWrap, equiv_apply_val, toFlatVal, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
      show (transcriptFlatEquiv L.n L.s tr).val < L.T from (transcriptFlatEquiv L.n L.s tr).isLt, ↓reduceIte]; rfl
  · have hv : (batchLocalFlatEquiv L.n L.s L.seScr L.subScr (.inr (.inl (.inl i)))).val = L.T + i.val := by
      simp [batchLocalFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, T]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP2_val, hv, middlePrepEmbed2, midWrap,
      equiv_apply_val, toFlatVal, show ¬ (L.T + i.val < L.T) by omega,
      show L.T + i.val < L.T + L.n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]; rfl
  · have hv : (batchLocalFlatEquiv L.n L.s L.seScr L.subScr (.inr (.inl (.inr i)))).val = L.T + L.n + i.val := by
      simp [batchLocalFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, T]; omega
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP2_val, hv, middlePrepEmbed2, midWrap,
      equiv_apply_val, toFlatVal, show ¬ (L.T + L.n + i.val < L.T) by omega,
      show ¬ (L.T + L.n + i.val < L.T + L.n) by omega,
      show L.T + L.n + i.val < L.T + L.n + L.n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]; rfl
  · have hv : (batchLocalFlatEquiv L.n L.s L.seScr L.subScr (.inr (.inr (.inl r)))).val = L.T + L.n + L.n + r.val := by
      simp [batchLocalFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, T]; omega
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP2_val, hv, middlePrepEmbed2, midWrap,
      equiv_apply_val, toFlatVal, show ¬ (L.T + L.n + L.n + r.val < L.T) by omega,
      show ¬ (L.T + L.n + L.n + r.val < L.T + L.n) by omega,
      show ¬ (L.T + L.n + L.n + r.val < L.T + L.n + L.n) by omega,
      show L.T + L.n + L.n + r.val < L.T + L.n + L.n + L.seScr by have := r.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]; rfl
  · have hv : (batchLocalFlatEquiv L.n L.s L.seScr L.subScr (.inr (.inr (.inr (.inl i))))).val = L.T + L.n + L.n + L.seScr + i.val := by
      simp [batchLocalFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, T]; omega
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP2_val, hv, middlePrepEmbed2, midWrap,
      equiv_apply_val, toFlatVal, show ¬ (L.T + L.n + L.n + L.seScr + i.val < L.T) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + i.val < L.T + L.n) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + i.val < L.T + L.n + L.n) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + i.val < L.T + L.n + L.n + L.seScr) by omega,
      show L.T + L.n + L.n + L.seScr + i.val < L.T + L.n + L.n + L.seScr + L.n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]; rfl
  · have hv : (batchLocalFlatEquiv L.n L.s L.seScr L.subScr (.inr (.inr (.inr (.inr s'))))).val = L.T + L.n + L.n + L.seScr + L.n + s'.val := by
      simp [batchLocalFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, T]; omega
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, eBP2_val, hv, middlePrepEmbed2, midWrap,
      equiv_apply_val, toFlatVal, show ¬ (L.T + L.n + L.n + L.seScr + L.n + s'.val < L.T) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + L.n + s'.val < L.T + L.n) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + L.n + s'.val < L.T + L.n + L.n) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + L.n + s'.val < L.T + L.n + L.n + L.seScr) by omega,
      show ¬ (L.T + L.n + L.n + L.seScr + L.n + s'.val < L.T + L.n + L.n + L.seScr + L.n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]; rfl

theorem eRO1_eq (L : MaskedLayout) :
    (transcriptFlatEquiv L.n L.s).toEmbedding.trans L.eRO1 =
      ((estReadoutEmbed1 L.n L.s (Fin L.decScr) (Fin L.crtScr)).trans (Function.Embedding.inl.trans L.midWrap)).trans L.equiv.toEmbedding := by
  ext tr; simp only [Function.Embedding.trans_apply, Function.Embedding.inl_apply, Equiv.coe_toEmbedding,
    Function.Embedding.coeFn_mk, eRO1_val, estReadoutEmbed1, midWrap, equiv_apply_val, toFlatVal]

theorem eRO2_eq (L : MaskedLayout) :
    (transcriptFlatEquiv L.n L.s).toEmbedding.trans L.eRO2 =
      ((estReadoutEmbed2 L.n L.s (Fin L.decScr) (Fin L.crtScr)).trans (Function.Embedding.inl.trans L.midWrap)).trans L.equiv.toEmbedding := by
  ext tr; simp only [Function.Embedding.trans_apply, Function.Embedding.inl_apply, Equiv.coe_toEmbedding,
    Function.Embedding.coeFn_mk, eRO2_val, estReadoutEmbed2, midWrap, equiv_apply_val, toFlatVal]

theorem eDec1_eq {n s crtScr seScr prodScr addScr subScr W_dec : ℕ} (fitsDec : n * (2 * s) + n ≤ W_dec)
    (hW : W_dec ≤ n * (2 * s) + n + (W_dec - (n * (2 * s) + n))) :
    let L : MaskedLayout := ⟨n, s, W_dec - (n * (2 * s) + n), crtScr, seScr, prodScr, addScr, subScr⟩
    L.eDec1 hW = (((decoderFlatEquiv n s W_dec fitsDec).symm.toEmbedding.trans
      (estDecEmbed1 n s (Fin (W_dec - (n * (2 * s) + n))) (Fin crtScr))).trans
      (Function.Embedding.inl.trans L.midWrap)).trans L.equiv.toEmbedding := by
  intro L; have hLn : L.n = n := rfl; have hLT : L.T = n * (2 * s) := rfl
  ext j; obtain ⟨u, rfl⟩ := (decoderFlatEquiv n s W_dec fitsDec).surjective j
  rcases u with (tr | i) | a
  · have hj : (decoderFlatEquiv n s W_dec fitsDec (.inl (.inl tr))).val = (transcriptFlatEquiv n s tr).val := by
      simp [decoderFlatEquiv, finSumFinEquiv_apply_left]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eDec1_val, estDecEmbed1, midWrap,
      equiv_apply_val, toFlatVal, hj]; rfl
  · have hj : (decoderFlatEquiv n s W_dec fitsDec (.inl (.inr i))).val = L.T + i.val := by
      simp [decoderFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hLT]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eDec1_val, estDecEmbed1, midWrap,
      equiv_apply_val, toFlatVal, b3, hj]; omega
  · have hj : (decoderFlatEquiv n s W_dec fitsDec (.inr a)).val = L.T + n + a.val := by
      simp [decoderFlatEquiv, finSumFinEquiv_apply_right, hLT]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eDec1_val, estDecEmbed1, midWrap,
      equiv_apply_val, toFlatVal, b4, b3, hLn, hj]; omega

theorem eDec2_eq {n s crtScr seScr prodScr addScr subScr W_dec : ℕ} (fitsDec : n * (2 * s) + n ≤ W_dec)
    (hW : W_dec ≤ n * (2 * s) + n + (W_dec - (n * (2 * s) + n))) :
    let L : MaskedLayout := ⟨n, s, W_dec - (n * (2 * s) + n), crtScr, seScr, prodScr, addScr, subScr⟩
    L.eDec2 hW = (((decoderFlatEquiv n s W_dec fitsDec).symm.toEmbedding.trans
      (estDecEmbed2 n s (Fin (W_dec - (n * (2 * s) + n))) (Fin crtScr))).trans
      (Function.Embedding.inl.trans L.midWrap)).trans L.equiv.toEmbedding := by
  intro L; have hLn : L.n = n := rfl; have hLT : L.T = n * (2 * s) := rfl
  ext j; obtain ⟨u, rfl⟩ := (decoderFlatEquiv n s W_dec fitsDec).surjective j
  rcases u with (tr | i) | a
  · have hj : (decoderFlatEquiv n s W_dec fitsDec (.inl (.inl tr))).val = (transcriptFlatEquiv n s tr).val := by
      simp [decoderFlatEquiv, finSumFinEquiv_apply_left]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eDec2_val, estDecEmbed2, midWrap,
      equiv_apply_val, toFlatVal, hj]; rfl
  · have hj : (decoderFlatEquiv n s W_dec fitsDec (.inl (.inr i))).val = L.T + i.val := by
      simp [decoderFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hLT]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eDec2_val, estDecEmbed2, midWrap,
      equiv_apply_val, toFlatVal, b6, hj]; omega
  · have hj : (decoderFlatEquiv n s W_dec fitsDec (.inr a)).val = L.T + n + a.val := by
      simp [decoderFlatEquiv, finSumFinEquiv_apply_right, hLT]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eDec2_val, estDecEmbed2, midWrap,
      equiv_apply_val, toFlatVal, b7, b6, hLn, hj]; omega

theorem eCRT_eq {n s decScr seScr prodScr addScr subScr W_crt : ℕ} (fitsCRT : 3 * n + 1 ≤ W_crt)
    (hW : W_crt ≤ 3 * n + 1 + (W_crt - (3 * n + 1))) :
    let L : MaskedLayout := ⟨n, s, decScr, W_crt - (3 * n + 1), seScr, prodScr, addScr, subScr⟩
    L.eCRT hW = (((quotientFlatEquiv n W_crt fitsCRT).symm.toEmbedding.trans
      (estQuotEmbed n s (Fin decScr) (Fin (W_crt - (3 * n + 1))))).trans
      (Function.Embedding.inl.trans L.midWrap)).trans L.equiv.toEmbedding := by
  intro L; have hLn : L.n = n := rfl
  ext j; obtain ⟨u, rfl⟩ := (quotientFlatEquiv n W_crt fitsCRT).surjective j
  rcases u with ((i | i) | (i | ⟨⟩)) | r
  · have hj : (quotientFlatEquiv n W_crt fitsCRT (.inl (.inl (.inl i)))).val = i.val := by
      simp [quotientFlatEquiv, finSumFinEquiv_apply_left]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eCRT_val, estQuotEmbed, midWrap,
      equiv_apply_val, toFlatVal, hLn, hj, i.isLt, ↓reduceIte]
  · have hj : (quotientFlatEquiv n W_crt fitsCRT (.inl (.inl (.inr i)))).val = n + i.val := by
      simp [quotientFlatEquiv, finSumFinEquiv_apply_left]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eCRT_val, estQuotEmbed, midWrap,
      equiv_apply_val, toFlatVal, hLn, hj, show ¬ (n + i.val < n) by omega,
      show n + i.val < 2 * n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · have hj : (quotientFlatEquiv n W_crt fitsCRT (.inl (.inr (.inl i)))).val = 2 * n + i.val := by
      simp [quotientFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eCRT_val, estQuotEmbed, midWrap,
      equiv_apply_val, toFlatVal, b0, hLn, hj, show ¬ (2 * n + i.val < n) by omega,
      show ¬ (2 * n + i.val < 2 * n) by omega, show 2 * n + i.val < 3 * n by have := i.isLt; omega,
      ↓reduceIte, Nat.add_sub_cancel_left, Nat.zero_add]
  · have hj : (quotientFlatEquiv n W_crt fitsCRT (.inl (.inr (.inr ())))).val = 3 * n := by
      simp [quotientFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]; omega
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eCRT_val, estQuotEmbed, midWrap,
      equiv_apply_val, toFlatVal, hLn, hj, show ¬ (3 * n < n) by omega,
      show ¬ (3 * n < 2 * n) by omega, show ¬ (3 * n < 3 * n) by omega, ↓reduceIte]
  · have hj : (quotientFlatEquiv n W_crt fitsCRT (.inr r)).val = 3 * n + 1 + r.val := by
      simp [quotientFlatEquiv, finSumFinEquiv_apply_right]; omega
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Function.Embedding.coeFn_mk, eCRT_val, estQuotEmbed, midWrap,
      equiv_apply_val, toFlatVal, hLn, hj, show ¬ (3 * n + 1 + r.val < n) by omega,
      show ¬ (3 * n + 1 + r.val < 2 * n) by omega, show ¬ (3 * n + 1 + r.val < 3 * n) by omega,
      show ¬ (3 * n + 1 + r.val = 3 * n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem swap_eq (L : MaskedLayout) (pSwap : Program (Fin L.totalW))
    (hSwap_act : ∀ ψ : Ket (Fin L.totalW),
      run pSwap ψ = fun x => ψ (fun q =>
        if h : ∃ j : Fin L.n, true = true ∧ id j.val = q.val then
          x ⟨L.b17 + h.choose.val, by have := h.choose.isLt; have := L.b17_add_n_le; omega⟩
        else if h' : ∃ j : Fin L.n, true = true ∧ L.b17 + j.val = q.val then
          x ⟨id h'.choose.val, by dsimp only [id]; have := h'.choose.isLt; have := L.fits_two_mul_n; omega⟩
        else x q))
    (φ : Ket (Fin L.totalW)) :
    run pSwap φ = run ((Manuscript.Pair.placeProg L.outPorts Reversible.swapRegisters).map (Layer.rename L.equiv.toEmbedding)) φ := by
  classical
  rw [hSwap_act, rename_equiv_run]
  let eOut := Manuscript.Pair.placeEquiv L.outPorts
  have hplace : run (Manuscript.Pair.placeProg L.outPorts Reversible.swapRegisters) (relabel L.equiv.symm φ) =
      relabel eOut (run (parallel Reversible.swapRegisters ([] : Program (Manuscript.Pair.PlaceOut L.outPorts))) (relabel eOut.symm (relabel L.equiv.symm φ))) := by
    simp [Manuscript.Pair.placeProg, rename_equiv_run, eOut]
  rw [hplace]
  funext x
  have hpar : ∀ ξ : Ket (Words L.n ⊕ Manuscript.Pair.PlaceOut L.outPorts),
      run (parallel Reversible.swapRegisters ([] : Program (Manuscript.Pair.PlaceOut L.outPorts))) ξ =
        fun w => ξ (Sum.elim (Reversible.swapWord (w ∘ Sum.inl)) (w ∘ Sum.inr)) := by
    intro ξ
    have h1 : parallel (Reversible.swapRegisters : Program (Words L.n)) ([] : Program (Manuscript.Pair.PlaceOut L.outPorts)) =
        (Reversible.swapRegisters : Program (Words L.n)).map (Layer.rename Function.Embedding.inl) := parallel_nil_eq_rename_inl _
    rw [h1]
    have hsum : ξ = ∑ y : Manuscript.Pair.PlaceOut L.outPorts → Bool,
        tensor (fun a => ξ (Sum.elim a y)) (basis y) := by
      funext w; simp only [Finset.sum_apply, tensor, basis]
      rw [Finset.sum_eq_single (w ∘ Sum.inr)]
      · simp only [↓reduceIte, mul_one]; congr 1; funext u; rcases u with u | u <;> rfl
      · intro y _ hy; simp [hy.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    conv_lhs => rw [hsum]
    rw [← linearRun_apply, map_sum]
    funext w; simp only [Finset.sum_apply, linearRun_apply]
    have hterm (y : Manuscript.Pair.PlaceOut L.outPorts → Bool) :
        run ((Reversible.swapRegisters : Program (Words L.n)).map (Layer.rename Function.Embedding.inl))
          (tensor (fun a => ξ (Sum.elim a y)) (basis y)) w =
        if w ∘ Sum.inr = y then ξ (Sum.elim (Reversible.swapWord (w ∘ Sum.inl)) y) else 0 := by
      have hl := rename_left_tensor_run (Equiv.refl (Words L.n ⊕ Manuscript.Pair.PlaceOut L.outPorts))
        (Reversible.swapRegisters : Program (Words L.n)) (fun a => ξ (Sum.elim a y)) (basis y)
      have hre : ∀ η : Ket (Words L.n ⊕ Manuscript.Pair.PlaceOut L.outPorts),
          relabel (Equiv.refl _) η = η := fun _ => rfl
      rw [Equiv.refl_toEmbedding, Function.Embedding.trans_refl, hre, hre] at hl
      rw [hl]
      simp only [tensor, basis, Reversible.swap_action]
      by_cases hy : w ∘ Sum.inr = y <;> simp [hy]
    simp_rw [hterm]; rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [hpar]
  dsimp only [relabel]
  apply congrArg φ; funext q
  dsimp only [Function.comp_apply]
  by_cases hlt : q.val < L.n
  · let j : Fin L.n := ⟨q.val, hlt⟩
    have h1 : ∃ r : Fin L.n, true = true ∧ id r.val = q.val := ⟨j, rfl, rfl⟩
    rw [dite_eq_left h1]
    have hq_eq : L.equiv.symm q = L.outPorts (.inl j) := by
      apply L.equiv.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; simp [outPorts, maskOutputPorts, equiv_apply_val, toFlatVal, b0, j]
    have hinv : eOut.symm (L.equiv.symm q) = .inl (.inl j) := by
      apply eOut.injective; rw [Equiv.apply_symm_apply, hq_eq]; exact (Manuscript.Pair.placeEquiv_inl L.outPorts (.inl j)).symm
    rw [hinv]; conv_rhs => simp [Sum.elim, Reversible.swapWord, eOut, Manuscript.Pair.placeEquiv_inl]
    apply congrArg x; apply Fin.ext
    conv_rhs => simp only [outPorts, maskOutputPorts, equiv_apply_val, toFlatVal, j, Function.Embedding.coeFn_mk]
    exact congrArg (L.b17 + ·) (show h1.choose.val = q.val from h1.choose_spec.2)
  · by_cases hfour : L.b17 ≤ q.val ∧ q.val < L.b17 + L.n
    · let j : Fin L.n := ⟨q.val - L.b17, by omega⟩
      have hno : ¬ ∃ r : Fin L.n, true = true ∧ id r.val = q.val := by rintro ⟨r, _, hr⟩; have := r.isLt; dsimp only [id] at hr; omega
      have h2 : ∃ r : Fin L.n, true = true ∧ L.b17 + r.val = q.val := ⟨j, rfl, by dsimp [j]; omega⟩
      rw [dite_eq_right hno, dite_eq_left h2]
      have hq_eq : L.equiv.symm q = L.outPorts (.inr j) := by
        apply L.equiv.injective; rw [Equiv.apply_symm_apply]
        apply Fin.ext; simp [outPorts, maskOutputPorts, equiv_apply_val, toFlatVal, j]; omega
      have hinv : eOut.symm (L.equiv.symm q) = .inl (.inr j) := by
        apply eOut.injective; rw [Equiv.apply_symm_apply, hq_eq]; exact (Manuscript.Pair.placeEquiv_inl L.outPorts (.inr j)).symm
      rw [hinv]; conv_rhs => simp [Sum.elim, Reversible.swapWord, eOut, Manuscript.Pair.placeEquiv_inl]
      apply congrArg x; apply Fin.ext
      conv_rhs => simp only [outPorts, maskOutputPorts, equiv_apply_val, toFlatVal, b0, j, Function.Embedding.coeFn_mk, Nat.zero_add]
      exact show id h2.choose.val = q.val - L.b17 by dsimp only [id]; have := h2.choose_spec.2; omega
    · have hno1 : ¬ ∃ r : Fin L.n, true = true ∧ id r.val = q.val := by rintro ⟨r, _, hr⟩; have := r.isLt; dsimp at hr; omega
      have hno2 : ¬ ∃ r : Fin L.n, true = true ∧ L.b17 + r.val = q.val := by rintro ⟨r, _, hr⟩; have := r.isLt; omega
      rw [dite_eq_right hno1, dite_eq_right hno2]
      have hnot : L.equiv.symm q ∉ Set.range L.outPorts := by
        rintro ⟨u, hu⟩
        have h1 : q = L.equiv (L.outPorts u) := (Equiv.symm_apply_eq L.equiv).mp hu.symm
        rcases u with j | j
        · have hqv : q.val = j.val := by rw [h1]; simp [outPorts, maskOutputPorts, equiv_apply_val, toFlatVal, b0]
          exact hlt (by rw [hqv]; exact j.isLt)
        · have hqv : q.val = L.b17 + j.val := by rw [h1]; simp [outPorts, maskOutputPorts, equiv_apply_val, toFlatVal]
          exact hfour ⟨by omega, by have := j.isLt; omega⟩
      have hinv : eOut.symm (L.equiv.symm q) = .inr ⟨L.equiv.symm q, hnot⟩ := by
        apply eOut.injective; rw [Equiv.apply_symm_apply]
        exact (Manuscript.Pair.placeEquiv_inr L.outPorts ⟨L.equiv.symm q, hnot⟩).symm
      rw [hinv]; simp [Sum.elim, eOut, Manuscript.Pair.placeEquiv_inr, Equiv.apply_symm_apply]

end MaskedLayout

/-- Transporting `maskWorkProjection` and `maskCatalystInput` across `L.equiv` matches `wordsWorkOfFlat`. -/
theorem maskedLayout_block_transport (L : MaskedLayout) (fits : 2 * L.n ≤ L.totalW)
    (pStruct : Program (MaskedLayout.Wire L)) (pFlat : Program (Fin L.totalW))
    (hrun : ∀ ψ : Ket (Fin L.totalW),
      run pFlat ψ = run (pStruct.map (Layer.rename L.equiv.toEmbedding)) ψ)
    (γ : Ket (Fin L.n)) (T : Ket (Fin L.n) →ₗ[ℂ] Ket (Fin L.n))
    (hStruct :
      let ports := maskRoutedCatalystPorts L.n L.s _ _ _ _ _ _ _ _ _
      letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
      let e := Manuscript.Pair.placeEquiv ports
      ∀ ψ : Ket (Fin L.n),
        relabel e (maskWorkProjection (relabel e.symm (run pStruct (relabel e (maskCatalystInput γ ψ))))) =
          relabel e (maskCatalystInput γ (T ψ))) :
    ∀ ψ : Ket (Fin L.n),
      maskWorkProjection (relabel (wordsWorkOfFlat L.n L.totalW fits).symm
        (run pFlat (relabel (wordsWorkOfFlat L.n L.totalW fits) (maskCatalystInput γ ψ)))) =
      maskCatalystInput γ (T ψ) := by
  classical
  let ports := maskRoutedCatalystPorts L.n L.s (Fin L.decScr) (Fin L.crtScr) (Fin L.seScr)
    (Fin L.addScr) (Fin L.seScr) (Fin L.subScr)
    (MaskPhasePrivate L.n (Fin L.prodScr) (Fin L.addScr))
    (MaskPhasePrivate L.n (Fin L.prodScr) (Fin L.subScr)) (Fin L.addScr)
  let _ := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
  let e := Manuscript.Pair.placeEquiv ports
  let eF := wordsWorkOfFlat L.n L.totalW fits
  have hports_eq (u : Words L.n) : L.equiv (ports u) = eF (.inl u) := by
    apply Fin.ext
    rcases u with i | i
    · rw [L.equiv_catalyst_inl, wordsWorkOfFlat_inl_inl_val]
    · rw [L.equiv_catalyst_inr, wordsWorkOfFlat_inl_inr_val]
  have hclean_iff (x : Fin L.totalW → Bool) :
      (∀ w : Fin (L.totalW - 2 * L.n), x (eF (.inr w)) = false) ↔
      (∀ w : Manuscript.Pair.PlaceOut ports, x (L.equiv (e (.inr w))) = false) := by
    constructor
    · intro h w
      have hne : ∀ u : Words L.n, L.equiv (e (.inr w)) ≠ eF (.inl u) := by
        intro u heq; rw [← hports_eq u] at heq
        have h1 := L.equiv.injective heq; rw [Manuscript.Pair.placeEquiv_inr] at h1
        exact w.2 ⟨u, h1.symm⟩
      have hge : 2 * L.n ≤ (L.equiv (e (.inr w))).val := by
        by_contra hlt
        by_cases hlt1 : (L.equiv (e (.inr w))).val < L.n
        · exact hne (.inl ⟨(L.equiv (e (.inr w))).val, hlt1⟩)
            (Fin.ext (by dsimp only [eF]; rw [wordsWorkOfFlat_inl_inl_val]))
        · exact hne (.inr ⟨(L.equiv (e (.inr w))).val - L.n, by omega⟩)
            (Fin.ext (by dsimp only [eF]; rw [wordsWorkOfFlat_inl_inr_val]; exact (Nat.add_sub_cancel' (by omega)).symm))
      have heq : L.equiv (e (.inr w)) = eF (.inr ⟨(L.equiv (e (.inr w))).val - 2 * L.n, by
          have := (L.equiv (e (.inr w))).isLt; omega⟩) :=
        Fin.ext (by dsimp only [eF]; rw [wordsWorkOfFlat_inr_val]; exact (Nat.add_sub_cancel' hge).symm)
      rw [heq]; exact h _
    · intro h w
      have hne : L.equiv.symm (eF (.inr w)) ∉ Set.range ports := by
        rintro ⟨u, hu⟩
        have h1 : eF (.inr w) = eF (.inl u) := by rw [← hports_eq u, hu, Equiv.apply_symm_apply]
        have h2 := eF.injective h1; cases h2
      have h1 := h ⟨L.equiv.symm (eF (.inr w)), hne⟩
      rw [Manuscript.Pair.placeEquiv_inr, Equiv.apply_symm_apply] at h1
      exact h1
  have hcat_eq (φ : Ket (Fin L.n)) :
      relabel eF (maskCatalystInput γ φ) = relabel L.equiv (relabel e (maskCatalystInput γ φ)) := by
    funext x
    simp only [relabel, maskCatalystInput, cleanInput, tensor, LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply]
    by_cases hc : ∀ w : Fin (L.totalW - 2 * L.n), x (eF (.inr w)) = false
    · rw [ite_eq_left hc, ite_eq_left ((hclean_iff x).mp hc)]
      refine congrArg₂ (· * ·) ?_ ?_
      · apply congrArg φ; funext i; dsimp only [Function.comp_apply]; rw [Manuscript.Pair.placeEquiv_inl, hports_eq (.inl i)]
      · apply congrArg γ; funext i; dsimp only [Function.comp_apply]; rw [Manuscript.Pair.placeEquiv_inl, hports_eq (.inr i)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ((hclean_iff x).mpr h))]
  intro ψ
  have hre : relabel eF (maskWorkProjection (relabel eF.symm (run pFlat (relabel eF (maskCatalystInput γ ψ))))) =
      relabel eF (maskCatalystInput γ (T ψ)) := by
    rw [hcat_eq ψ, hrun, rename_run, hcat_eq (T ψ), ← hStruct ψ]
    funext x
    simp only [relabel, maskWorkProjection, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    have hc1 : (x ∘ eF) ∘ eF.symm = x := funext fun r => congrArg x (Equiv.apply_symm_apply _ r)
    have hc2 : ((x ∘ L.equiv) ∘ e) ∘ e.symm = x ∘ L.equiv := funext fun r => congrArg (x ∘ L.equiv) (Equiv.apply_symm_apply _ r)
    rw [hc1, hc2]
    by_cases hc : ∀ w : Fin (L.totalW - 2 * L.n), x (eF (.inr w)) = false
    · rw [ite_eq_left hc, ite_eq_left ((hclean_iff x).mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ((hclean_iff x).mpr h))]
  have hback := congrArg (relabel eF.symm) hre
  have hcancel (ξ : Ket (Words L.n ⊕ Fin (L.totalW - 2 * L.n))) :
      relabel eF.symm (relabel eF ξ) = ξ := funext fun z => by simp [relabel, Function.comp_def]
  rwa [hcancel, hcancel] at hback

/-- `Inverse.compact` reverses sequential program composition up to unitary action. -/
theorem compact_append_run {W : Type} [Fintype W] [DecidableEq W]
    (p1 p2 : Program W) (ψ : Ket W) :
    run (Inverse.compact (p1 ++ p2)) ψ = run (Inverse.compact p2 ++ Inverse.compact p1) ψ := by
  obtain ⟨φ, hφ⟩ := run_surjective (p1 ++ p2) ψ
  rw [linearRun_apply] at hφ
  rw [← hφ, Inverse.compact_cancel, run_append, run_append, Inverse.compact_cancel, Inverse.compact_cancel]

/-- `Inverse.compact` commutes with renaming along any injective wire embedding. -/
theorem compact_rename_run {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (p : Program A) (ψ : Ket B) :
    run ((Inverse.compact p).map (Layer.rename e)) ψ = run (Inverse.compact (p.map (Layer.rename e))) ψ := by
  obtain ⟨φ, hφ⟩ := run_surjective (p.map (Layer.rename e)) ψ
  rw [linearRun_apply] at hφ
  rw [← hφ, Inverse.compact_cancel]
  have h1 : run ((Inverse.compact p).map (Layer.rename e)) (run (p.map (Layer.rename e)) φ) =
      run ((p ++ Inverse.compact p).map (Layer.rename e)) φ := by
    rw [List.map_append, run_append]
  rw [h1]
  have h2 : ∀ ξ : Ket A, run (p ++ Inverse.compact p) ξ = ξ := fun ξ => by
    rw [run_append, Inverse.compact_cancel]
  have h3 : ∀ ξ : Ket B, run ((p ++ Inverse.compact p).map (Layer.rename e)) ξ = ξ := by
    intro ξ
    have hsplit : ξ = run (([] : Program A).map (Layer.rename e)) ξ := by simp [run]
    -- Use `run_eq_rename` with `[]`!
    exact (run_eq_rename e (p ++ Inverse.compact p) [] (fun η => by rw [h2, run_nil]) ξ).trans (by simp [run])
  exact h3 φ

private theorem nil_parallel_eq_rename_inr {A B : Type} [DecidableEq A] [DecidableEq B] (q : Program B) :
    parallel ([] : Program A) q = q.map (Layer.rename Function.Embedding.inr) := by
  simp only [parallel]
  refine List.map_congr_left fun l _ => Manuscript.Pair.layer_eq_of_gates ?_
  simp [parallelLayer, idle, Layer.rename]

private theorem placeProg_eq_rename {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (p : Program A) :
    Manuscript.Pair.placeProg e p = p.map (Layer.rename e) := by
  simp only [Manuscript.Pair.placeProg, parallel_nil_eq_rename_inl, Manuscript.Pair.map_rename_rename]
  have he : Function.Embedding.inl.trans (Manuscript.Pair.placeEquiv e).toEmbedding = e := by
    ext a; exact Manuscript.Pair.placeEquiv_inl e a
  rw [he]

private theorem run_inv_rename_trans {A B C W : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq W]
    (e1 : A ↪ B) (e2 : B ↪ W) (f1 : A ↪ C) (f2 : C ↪ W)
    (pFlat pFlatInv : Program B) (pStruct : Program A)
    (hp : ∀ η, run pFlat η = run (pStruct.map (Layer.rename e1)) η)
    (hpInv : ∀ η, run pFlatInv η = run (Inverse.compact pFlat) η)
    (he : e1.trans e2 = f1.trans f2)
    (φ : Ket W) :
    run (pFlatInv.map (Layer.rename e2)) φ =
      run ((Inverse.compact (pStruct.map (Layer.rename f1))).map (Layer.rename f2)) φ := by
  have hmap : (pStruct.map (Layer.rename e1)).map (Layer.rename e2) =
      (pStruct.map (Layer.rename f1)).map (Layer.rename f2) := by
    rw [Manuscript.Pair.map_rename_rename, he, Manuscript.Pair.map_rename_rename]
  rw [run_eq_rename e2 pFlatInv (Inverse.compact pFlat) hpInv φ,
    run_eq_rename e2 (Inverse.compact pFlat)
      (Inverse.compact (pStruct.map (Layer.rename e1)))
      (run_eq_imp_compact_eq pFlat _ hp) φ,
    compact_rename_run, hmap, run_compact_rename]

private theorem run_inv_rename_single {A B W : Type}
    [Fintype A] [Fintype B] [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq W]
    (e1 : A ↪ B) (e2 : B ↪ W) (f : A ↪ W)
    (pFlat pFlatInv : Program B) (pStruct : Program A)
    (hp : ∀ η, run pFlat η = run (pStruct.map (Layer.rename e1)) η)
    (hpInv : ∀ η, run pFlatInv η = run (Inverse.compact pFlat) η)
    (he : e1.trans e2 = f)
    (φ : Ket W) :
    run (pFlatInv.map (Layer.rename e2)) φ =
      run ((Inverse.compact pStruct).map (Layer.rename f)) φ := by
  have hmap : (pStruct.map (Layer.rename e1)).map (Layer.rename e2) =
      pStruct.map (Layer.rename f) := by
    rw [Manuscript.Pair.map_rename_rename, he]
  rw [run_eq_rename e2 pFlatInv (Inverse.compact pFlat) hpInv φ,
    run_eq_rename e2 (Inverse.compact pFlat)
      (Inverse.compact (pStruct.map (Layer.rename e1)))
      (run_eq_imp_compact_eq pFlat _ hp) φ,
    compact_rename_run, hmap, run_compact_rename]

/-- Strict-logspace constant-depth (`≤ H₀`) masked Catalytic QFT emitter for `n ≥ 2`. -/
noncomputable def emitMaskedCatalyticQFTMain (nQ : Query) : Transducer :=
  let n := constQ nQ
  let s := mulQ (smallQuery 32) (addQ (mulQ (smallQuery 2) n) (smallQuery 5))
  let L := mulQ (smallQuery 2) s
  let T := mulQ n L
  let addM := emitInPlaceAdder n
  let subM := emitInPlaceSubtractor n
  let prodM := emitMaskProduct n
  let seM := emitSampleExponent n L
  let decM := emitReadoutDecoder n s
  let crtM := emitGuardedMaskQuotient n
  let oddM := emitOddMaskLocal n
  let oddInvM := emitInverseCompact oddM
  let bp1M := emitBatchPrepLocal n s seM addM
  let bp2M := emitBatchPrepLocal n s seM subM
  let bp1InvM := emitInverseCompact bp1M
  let bp2InvM := emitInverseCompact bp2M
  let roM := emitBatchReadoutLocal n s
  let roInvM := emitInverseCompact roM
  let W_add := constQ (declaredCircuitWidth addM)
  let W_sub := constQ (declaredCircuitWidth subM)
  let W_prod := constQ (declaredCircuitWidth prodM)
  let W_se := constQ (declaredCircuitWidth seM)
  let W_dec := constQ (declaredCircuitWidth decM)
  let W_crt := constQ (declaredCircuitWidth crtM)
  let addScr := subQ W_add (mulQ (smallQuery 2) n)
  let subScr := subQ W_sub (mulQ (smallQuery 2) n)
  let prodScr := subQ W_prod (mulQ (smallQuery 3) n)
  let seScr := subQ W_se (addQ (addQ n T) n)
  let decScr := subQ W_dec (addQ T n)
  let crtScr := subQ W_crt (addQ (mulQ (smallQuery 3) n) (smallQuery 1))
  let b1 := n
  let b2 := mulQ (smallQuery 2) n
  let b3 := addQ b2 T
  let b4 := addQ b3 n
  let b5 := addQ b4 decScr
  let b6 := addQ b5 T
  let b7 := addQ b6 n
  let b8 := addQ b7 decScr
  let b9 := addQ b8 (smallQuery 1)
  let b10 := addQ b9 crtScr
  let b11 := addQ b10 n
  let b12 := addQ b11 n
  let b13 := addQ b12 seScr
  let b14 := addQ b13 addScr
  let b15 := addQ b14 n
  let b16 := addQ b15 n
  let b17 := addQ b16 seScr
  let b18 := addQ b17 n
  let b19 := addQ b18 subScr
  let b20 := addQ b19 n
  let b21 := addQ b20 n
  let b22 := addQ b21 prodScr
  let b23 := addQ b22 addScr
  let b24 := addQ b23 n
  let b25 := addQ b24 prodScr
  let b26 := addQ b25 subScr
  let W := addQ b26 addScr
  let hAddMask := emitRangeH W b19 n
  let rAdd := routeCircuit addM W (clampWireQ W (fun j =>
    chooseLtQ j n (addQ b19 j) (chooseLtQ j (mulQ (smallQuery 2) n) (subQ j n) (addQ b26 (subQ j (mulQ (smallQuery 2) n))))))
  let oddPort (j : Query) : Query :=
    clampWireQ W (fun j' => chooseLtQ j' n (addQ b10 j') (addQ b14 (subQ j' n))) j
  let rOdd := routeCircuit oddM W oddPort
  let rOddInv := routeCircuit oddInvM W oddPort
  let hFour := emitRangeH W b17 n
  let rPrepProd := routeCircuit prodM W (clampWireQ W (fun j =>
    chooseLtQ j n j
      (chooseLtQ j (mulQ (smallQuery 2) n) (addQ b17 (subQ j n))
        (chooseLtQ j (mulQ (smallQuery 3) n) (addQ b20 (subQ j (mulQ (smallQuery 2) n)))
          (addQ b21 (subQ j (mulQ (smallQuery 3) n)))))))
  let rPrepAdd := routeCircuit addM W (clampWireQ W (fun j =>
    chooseLtQ j n (addQ b20 j)
      (chooseLtQ j (mulQ (smallQuery 2) n) (addQ b1 (subQ j n))
        (addQ b22 (subQ j (mulQ (smallQuery 2) n))))))
  let bp1Port (j : Query) : Query :=
    let c1 := T
    let c2 := addQ c1 n
    let c3 := addQ c2 n
    let c4 := addQ c3 seScr
    let c5 := addQ c4 n
    clampWireQ W (fun j' =>
      chooseLtQ j' c1 (addQ b2 j')
        (chooseLtQ j' c2 (addQ b10 (subQ j' c1))
          (chooseLtQ j' c3 (addQ b11 (subQ j' c2))
            (chooseLtQ j' c4 (addQ b12 (subQ j' c3))
              (chooseLtQ j' c5 (addQ b1 (subQ j' c4))
                (addQ b13 (subQ j' c5))))))) j
  let bp2Port (j : Query) : Query :=
    let c1 := T
    let c2 := addQ c1 n
    let c3 := addQ c2 n
    let c4 := addQ c3 seScr
    let c5 := addQ c4 n
    clampWireQ W (fun j' =>
      chooseLtQ j' c1 (addQ b5 j')
        (chooseLtQ j' c2 (addQ b14 (subQ j' c1))
          (chooseLtQ j' c3 (addQ b15 (subQ j' c2))
            (chooseLtQ j' c4 (addQ b16 (subQ j' c3))
              (chooseLtQ j' c5 (addQ b17 (subQ j' c4))
                (addQ b18 (subQ j' c5))))))) j
  let rBP1 := routeCircuit bp1M W bp1Port
  let rBP2 := routeCircuit bp2M W bp2Port
  let rBP1Inv := routeCircuit bp1InvM W bp1Port
  let rBP2Inv := routeCircuit bp2InvM W bp2Port
  let rRO1 := routeCircuit roM W (clampWireQ W (fun j => addQ b2 j))
  let rRO2 := routeCircuit roM W (clampWireQ W (fun j => addQ b5 j))
  let rRO1Inv := routeCircuit roInvM W (clampWireQ W (fun j => addQ b2 j))
  let rRO2Inv := routeCircuit roInvM W (clampWireQ W (fun j => addQ b5 j))
  let rDec1 := routeCircuit decM W (clampWireQ W (fun j => addQ b2 j))
  let rDec2 := routeCircuit decM W (clampWireQ W (fun j => addQ b5 j))
  let rCRT := routeCircuit crtM W (clampWireQ W (fun j =>
    chooseLtQ j n (addQ b3 j)
      (chooseLtQ j (mulQ (smallQuery 2) n) (addQ b6 (subQ j n))
        (chooseLtQ j (mulQ (smallQuery 3) n) (subQ j (mulQ (smallQuery 2) n))
          (chooseEqQ j (mulQ (smallQuery 3) n) b8
            (addQ b9 (subQ j (addQ (mulQ (smallQuery 3) n) (smallQuery 1)))))))))
  let rUnmProd := routeCircuit prodM W (clampWireQ W (fun j =>
    chooseLtQ j n (addQ b19 j)
      (chooseLtQ j (mulQ (smallQuery 2) n) (addQ b17 (subQ j n))
        (chooseLtQ j (mulQ (smallQuery 3) n) (addQ b23 (subQ j (mulQ (smallQuery 2) n)))
          (addQ b24 (subQ j (mulQ (smallQuery 3) n)))))))
  let rUnmSub := routeCircuit subM W (clampWireQ W (fun j =>
    chooseLtQ j n (addQ b23 j)
      (chooseLtQ j (mulQ (smallQuery 2) n) (addQ b1 (subQ j n))
        (addQ b25 (subQ j (mulQ (smallQuery 2) n))))))
  let rSwap := emitSwapBank W n id (fun j => addQ b17 j) (fun _ => smallQuery 1)
  let raw :=
    serialGen hAddMask (serialGen rAdd (serialGen rOdd (serialGen hFour
    (serialGen rPrepProd (serialGen rPrepAdd (serialGen rPrepProd
    (serialGen rBP1 (serialGen rBP2
    (serialGen rRO1 (serialGen rDec1 (serialGen rRO2 (serialGen rDec2
    (serialGen rCRT (serialGen rDec2 (serialGen rRO2Inv (serialGen rDec1 (serialGen rRO1Inv
    (serialGen rBP2Inv (serialGen rBP1Inv (serialGen rUnmProd (serialGen rUnmSub (serialGen rUnmProd
    (serialGen rOddInv (serialGen hAddMask rSwap))))))))))))))))))))))))
  MainUniform.compileStep.comp raw

private theorem masked_raw_depth_le {H a b c d e f g h i j k l m n : ℕ}
    (hH : H = H₀)
    (ha : a ≤ H) (hb : b ≤ H) (hc : c ≤ H) (hd : d ≤ H) (he : e ≤ H)
    (hf : f = 6) (hg : g = 4 * f) (hh : h ≤ 3 * H + 1) (hi : i ≤ 3 * H + 1)
    (hj : j = 4 * h) (hk : k = 4 * i) (hl : l = 3) (hm : m = 3) (hn : n = 4 * m) :
    1 + (a + (f + (1 + (c + (a + (c + (h + (i + (m + (d + (m + (d + (e + (d + (n + (d + (n + (k + (j + (c + (b + (c + (g + (1 + l)))))))))))))))))))))))) ≤
      MainUniform.stepDepthCap := by
  apply le_stepDepthCap_of_linear (h := H) _ hH
  clear hH
  subst hf hg hj hk hl hm hn
  linarith

theorem emitMaskedCatalyticQFTMain_exact (nQ : Query) (t : Input) {k : ℕ}
    (hn : nQ.eval t 0 = k + 2) :
    let n := k + 2
    let s := 32 * (2 * n + 5)
    let p_coeff := maskScalar (fourierEstimatorWeight k s)
    ∃ (W : ℕ) (fits : 2 * n ≤ W) (p : Program (Fin W)),
      read ((emitMaskedCatalyticQFTMain nQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitMaskedCatalyticQFTMain nQ).lengthQuery.outputDegree ∧
      (1 - 1 / (4 * (2 : ℝ) ^ n) ≤ p_coeff ∧ p_coeff ≤ 1) ∧
      (∀ ψ : Ket (Fin n),
        maskWorkProjection (relabel (wordsWorkOfFlat n W fits).symm
          (run p (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput (gradient n) ψ)))) =
        maskCatalystInput (gradient n) ((p_coeff : ℂ) • maskWordFourier n ψ)) ∧
      (∀ ψ : Ket (Fin n),
        maskWorkProjection (relabel (wordsWorkOfFlat n W fits).symm
          (run (Inverse.compact p) (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput (gradient n) ψ)))) =
        maskCatalystInput (gradient n) ((p_coeff : ℂ) • maskWordFourierInverse n ψ)) := by
  let n := k + 2
  let s := 32 * (2 * n + 5)
  let n_Q := constQ nQ
  let s_Q := mulQ (smallQuery 32) (addQ (mulQ (smallQuery 2) n_Q) (smallQuery 5))
  let L_Q := mulQ (smallQuery 2) s_Q
  let T_Q := mulQ n_Q L_Q
  let addM := emitInPlaceAdder n_Q
  let subM := emitInPlaceSubtractor n_Q
  let prodM := emitMaskProduct n_Q
  let seM := emitSampleExponent n_Q L_Q
  let decM := emitReadoutDecoder n_Q s_Q
  let crtM := emitGuardedMaskQuotient n_Q
  let oddM := emitOddMaskLocal n_Q
  let oddInvM := emitInverseCompact oddM
  let bp1M := emitBatchPrepLocal n_Q s_Q seM addM
  let bp2M := emitBatchPrepLocal n_Q s_Q seM subM
  let bp1InvM := emitInverseCompact bp1M
  let bp2InvM := emitInverseCompact bp2M
  let roM := emitBatchReadoutLocal n_Q s_Q
  let roInvM := emitInverseCompact roM
  have hn' : n_Q.eval t 0 = n := by rw [constQ_eval, hn]
  have hs' : s_Q.eval t 0 = s := by simp only [s_Q, mulQ_eval, addQ_eval, smallQuery_eval, hn']; rfl
  have hL' : L_Q.eval t 0 = 2 * s := by simp only [L_Q, mulQ_eval, smallQuery_eval, hs']
  -- Extract all primitive circuits
  obtain ⟨W_add, fitsAdd, pAdd, hAdd_read, hAdd_dep, hAdd_wlt, hAdd_act⟩ := emitInPlaceAdder_exact n_Q t hn'
  have hWadd : (declaredCircuitWidth addM).eval t 0 = W_add := by
    obtain ⟨cl, hby, _⟩ := decodedWidthSource addM t pAdd hAdd_read
    exact declaredCircuitWidth_coded _ t ⟨W_add, cl⟩ hby 0
  obtain ⟨W_sub, fitsSub, pSub, hSub_read, hSub_dep, hSub_wlt, hSub_act⟩ := emitInPlaceSubtractor_exact n_Q t hn'
  have hWsub : (declaredCircuitWidth subM).eval t 0 = W_sub := by
    obtain ⟨cl, hby, _⟩ := decodedWidthSource subM t pSub hSub_read
    exact declaredCircuitWidth_coded _ t ⟨W_sub, cl⟩ hby 0
  obtain ⟨W_prod, fitsProd, pProd, hProd_read, hProd_dep, hProd_wlt, hProd_act⟩ := emitMaskProduct_exact n_Q t hn'
  have hWprod : (declaredCircuitWidth prodM).eval t 0 = W_prod := by
    obtain ⟨cl, hby, _⟩ := decodedWidthSource prodM t pProd hProd_read
    exact declaredCircuitWidth_coded _ t ⟨W_prod, cl⟩ hby 0
  obtain ⟨W_se, fitsSE, pSE, hSE_read, hSE_dep, hSE_wlt, hSE_act⟩ := emitSampleExponent_exact n_Q L_Q t hn' hL'
  have hWse : (declaredCircuitWidth seM).eval t 0 = W_se := by
    obtain ⟨cl, hby, _⟩ := decodedWidthSource seM t pSE hSE_read
    exact declaredCircuitWidth_coded _ t ⟨W_se, cl⟩ hby 0
  obtain ⟨W_dec, fitsDec, pDec, hDec_read, hDec_dep, hDec_wlt, hDec_act⟩ := emitReadoutDecoder_exact n_Q s_Q t hn' hs'
  have hWdec : (declaredCircuitWidth decM).eval t 0 = W_dec := by
    obtain ⟨cl, hby, _⟩ := decodedWidthSource decM t pDec hDec_read
    exact declaredCircuitWidth_coded _ t ⟨W_dec, cl⟩ hby 0
  obtain ⟨W_crt, fitsCRT, pCRT, hCRT_read, hCRT_dep, hCRT_wlt, hCRT_act⟩ :=
    emitGuardedMaskQuotient_exact n_Q t hn' (Nat.succ_pos _)
  have hWcrt : (declaredCircuitWidth crtM).eval t 0 = W_crt := by
    obtain ⟨cl, hby, _⟩ := decodedWidthSource crtM t pCRT hCRT_read
    exact declaredCircuitWidth_coded _ t ⟨W_crt, cl⟩ hby 0
  obtain ⟨pOdd, hOdd_read, hOdd_dep, hOdd_act⟩ := emitOddMaskLocal_read n_Q t hn'
  obtain ⟨pOddInv, hOddInv_read, hOddInv_dep, hOddInv_act⟩ :=
    emitInverseCompact_read oddM t pOdd hOdd_read
  obtain ⟨pBP1, hBP1_read, hBP1_dep, hBP1_act⟩ :=
    emitBatchPrepLocal_read n_Q s_Q seM addM t hn' hs' (Nat.succ_pos _) fitsSE fitsAdd pSE pAdd hSE_read hSE_dep hAdd_read hAdd_dep
  obtain ⟨pBP2, hBP2_read, hBP2_dep, hBP2_act⟩ :=
    emitBatchPrepLocal_read n_Q s_Q seM subM t hn' hs' (Nat.succ_pos _) fitsSE fitsSub pSE pSub hSE_read hSE_dep hSub_read hSub_dep
  obtain ⟨pBP1Inv, hBP1Inv_read, hBP1Inv_dep, hBP1Inv_act⟩ :=
    emitInverseCompact_read bp1M t pBP1 hBP1_read
  obtain ⟨pBP2Inv, hBP2Inv_read, hBP2Inv_dep, hBP2Inv_act⟩ :=
    emitInverseCompact_read bp2M t pBP2 hBP2_read
  obtain ⟨pRO, hRO_read, hRO_dep, hRO_act⟩ :=
    emitBatchReadoutLocal_read n_Q s_Q t hn' hs' (Nat.mul_pos (by decide) (Nat.succ_pos _))
  obtain ⟨pROInv, hROInv_read, hROInv_dep, hROInv_act⟩ :=
    emitInverseCompact_read roM t pRO hRO_read
  clear hAdd_wlt hSub_wlt hProd_wlt hSE_wlt hDec_wlt hCRT_wlt
  -- Define layout `L` and verify all 27 band queries evaluate to `L.b0 .. L.totalW`
  let decScr := W_dec - (n * (2 * s) + n)
  let crtScr := W_crt - (3 * n + 1)
  let seScr := W_se - (n + (2 * s) * n + n)
  let prodScr := W_prod - 3 * n
  let addScr := W_add - 2 * n
  let subScr := W_sub - 2 * n
  let L : MaskedLayout := ⟨n, s, decScr, crtScr, seScr, prodScr, addScr, subScr⟩
  let W_add_Q := constQ (declaredCircuitWidth addM)
  let W_sub_Q := constQ (declaredCircuitWidth subM)
  let W_prod_Q := constQ (declaredCircuitWidth prodM)
  let W_se_Q := constQ (declaredCircuitWidth seM)
  let W_dec_Q := constQ (declaredCircuitWidth decM)
  let W_crt_Q := constQ (declaredCircuitWidth crtM)
  let addScr_Q := subQ W_add_Q (mulQ (smallQuery 2) n_Q)
  let subScr_Q := subQ W_sub_Q (mulQ (smallQuery 2) n_Q)
  let prodScr_Q := subQ W_prod_Q (mulQ (smallQuery 3) n_Q)
  let seScr_Q := subQ W_se_Q (addQ (addQ n_Q T_Q) n_Q)
  let decScr_Q := subQ W_dec_Q (addQ T_Q n_Q)
  let crtScr_Q := subQ W_crt_Q (addQ (mulQ (smallQuery 3) n_Q) (smallQuery 1))
  let b1_Q := n_Q
  let b2_Q := mulQ (smallQuery 2) n_Q
  let b3_Q := addQ b2_Q T_Q
  let b4_Q := addQ b3_Q n_Q
  let b5_Q := addQ b4_Q decScr_Q
  let b6_Q := addQ b5_Q T_Q
  let b7_Q := addQ b6_Q n_Q
  let b8_Q := addQ b7_Q decScr_Q
  let b9_Q := addQ b8_Q (smallQuery 1)
  let b10_Q := addQ b9_Q crtScr_Q
  let b11_Q := addQ b10_Q n_Q
  let b12_Q := addQ b11_Q n_Q
  let b13_Q := addQ b12_Q seScr_Q
  let b14_Q := addQ b13_Q addScr_Q
  let b15_Q := addQ b14_Q n_Q
  let b16_Q := addQ b15_Q n_Q
  let b17_Q := addQ b16_Q seScr_Q
  let b18_Q := addQ b17_Q n_Q
  let b19_Q := addQ b18_Q subScr_Q
  let b20_Q := addQ b19_Q n_Q
  let b21_Q := addQ b20_Q n_Q
  let b22_Q := addQ b21_Q prodScr_Q
  let b23_Q := addQ b22_Q addScr_Q
  let b24_Q := addQ b23_Q n_Q
  let b25_Q := addQ b24_Q prodScr_Q
  let b26_Q := addQ b25_Q subScr_Q
  let W_Q := addQ b26_Q addScr_Q
  have hQ_n (i : ℕ) : n_Q.eval t i = n := by rw [constQ_eval, hn]
  have hQ_s (i : ℕ) : s_Q.eval t i = s := by simp only [s_Q, mulQ_eval, addQ_eval, smallQuery_eval, hQ_n i]; rfl
  have hQ_T (i : ℕ) : T_Q.eval t i = L.T := by
    simp only [T_Q, L_Q, mulQ_eval, smallQuery_eval, hQ_n i, hQ_s i, MaskedLayout.T, L]
  have hQ_addScr (i : ℕ) : addScr_Q.eval t i = addScr := by
    simp only [addScr_Q, W_add_Q, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hWadd, hQ_n i]; rfl
  have hQ_subScr (i : ℕ) : subScr_Q.eval t i = subScr := by
    simp only [subScr_Q, W_sub_Q, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hWsub, hQ_n i]; rfl
  have hQ_prodScr (i : ℕ) : prodScr_Q.eval t i = prodScr := by
    simp only [prodScr_Q, W_prod_Q, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hWprod, hQ_n i]; rfl
  have hQ_seScr (i : ℕ) : seScr_Q.eval t i = seScr := by
    simp only [seScr_Q, W_se_Q, subQ_eval, addQ_eval, constQ_eval, hWse, hQ_n i, hQ_T i, seScr, MaskedLayout.T, L, Nat.mul_comm]
  have hQ_decScr (i : ℕ) : decScr_Q.eval t i = decScr := by
    simp only [decScr_Q, W_dec_Q, subQ_eval, addQ_eval, constQ_eval, hWdec, hQ_n i, hQ_T i, decScr, MaskedLayout.T, L]
  have hQ_crtScr (i : ℕ) : crtScr_Q.eval t i = crtScr := by
    simp only [crtScr_Q, W_crt_Q, subQ_eval, addQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hWcrt, hQ_n i]; rfl
  have hQb1 (i : ℕ) : b1_Q.eval t i = L.b1 := hQ_n i
  have hQb2 (i : ℕ) : b2_Q.eval t i = L.b2 := by simp only [b2_Q, mulQ_eval, smallQuery_eval, hQ_n i, MaskedLayout.b2, L]
  have hQb3 (i : ℕ) : b3_Q.eval t i = L.b3 := by simp only [b3_Q, addQ_eval, hQb2 i, hQ_T i, MaskedLayout.b3, L]
  have hQb4 (i : ℕ) : b4_Q.eval t i = L.b4 := by simp only [b4_Q, addQ_eval, hQb3 i, hQ_n i, MaskedLayout.b4, L]
  have hQb5 (i : ℕ) : b5_Q.eval t i = L.b5 := by simp only [b5_Q, addQ_eval, hQb4 i, hQ_decScr i, MaskedLayout.b5, L]
  have hQb6 (i : ℕ) : b6_Q.eval t i = L.b6 := by simp only [b6_Q, addQ_eval, hQb5 i, hQ_T i, MaskedLayout.b6, L]
  have hQb7 (i : ℕ) : b7_Q.eval t i = L.b7 := by simp only [b7_Q, addQ_eval, hQb6 i, hQ_n i, MaskedLayout.b7, L]
  have hQb8 (i : ℕ) : b8_Q.eval t i = L.b8 := by simp only [b8_Q, addQ_eval, hQb7 i, hQ_decScr i, MaskedLayout.b8, L]
  have hQb9 (i : ℕ) : b9_Q.eval t i = L.b9 := by simp only [b9_Q, addQ_eval, hQb8 i, smallQuery_eval, MaskedLayout.b9, L]
  have hQb10 (i : ℕ) : b10_Q.eval t i = L.b10 := by simp only [b10_Q, addQ_eval, hQb9 i, hQ_crtScr i, MaskedLayout.b10, L]
  have hQb11 (i : ℕ) : b11_Q.eval t i = L.b11 := by simp only [b11_Q, addQ_eval, hQb10 i, hQ_n i, MaskedLayout.b11, L]
  have hQb12 (i : ℕ) : b12_Q.eval t i = L.b12 := by simp only [b12_Q, addQ_eval, hQb11 i, hQ_n i, MaskedLayout.b12, L]
  have hQb13 (i : ℕ) : b13_Q.eval t i = L.b13 := by simp only [b13_Q, addQ_eval, hQb12 i, hQ_seScr i, MaskedLayout.b13, L]
  have hQb14 (i : ℕ) : b14_Q.eval t i = L.b14 := by simp only [b14_Q, addQ_eval, hQb13 i, hQ_addScr i, MaskedLayout.b14, L]
  have hQb15 (i : ℕ) : b15_Q.eval t i = L.b15 := by simp only [b15_Q, addQ_eval, hQb14 i, hQ_n i, MaskedLayout.b15, L]
  have hQb16 (i : ℕ) : b16_Q.eval t i = L.b16 := by simp only [b16_Q, addQ_eval, hQb15 i, hQ_n i, MaskedLayout.b16, L]
  have hQb17 (i : ℕ) : b17_Q.eval t i = L.b17 := by simp only [b17_Q, addQ_eval, hQb16 i, hQ_seScr i, MaskedLayout.b17, L]
  have hQb18 (i : ℕ) : b18_Q.eval t i = L.b18 := by simp only [b18_Q, addQ_eval, hQb17 i, hQ_n i, MaskedLayout.b18, L]
  have hQb19 (i : ℕ) : b19_Q.eval t i = L.b19 := by simp only [b19_Q, addQ_eval, hQb18 i, hQ_subScr i, MaskedLayout.b19, L]
  have hQb20 (i : ℕ) : b20_Q.eval t i = L.b20 := by simp only [b20_Q, addQ_eval, hQb19 i, hQ_n i, MaskedLayout.b20, L]
  have hQb21 (i : ℕ) : b21_Q.eval t i = L.b21 := by simp only [b21_Q, addQ_eval, hQb20 i, hQ_n i, MaskedLayout.b21, L]
  have hQb22 (i : ℕ) : b22_Q.eval t i = L.b22 := by simp only [b22_Q, addQ_eval, hQb21 i, hQ_prodScr i, MaskedLayout.b22, L]
  have hQb23 (i : ℕ) : b23_Q.eval t i = L.b23 := by simp only [b23_Q, addQ_eval, hQb22 i, hQ_addScr i, MaskedLayout.b23, L]
  have hQb24 (i : ℕ) : b24_Q.eval t i = L.b24 := by simp only [b24_Q, addQ_eval, hQb23 i, hQ_n i, MaskedLayout.b24, L]
  have hQb25 (i : ℕ) : b25_Q.eval t i = L.b25 := by simp only [b25_Q, addQ_eval, hQb24 i, hQ_prodScr i, MaskedLayout.b25, L]
  have hQb26 (i : ℕ) : b26_Q.eval t i = L.b26 := by simp only [b26_Q, addQ_eval, hQb25 i, hQ_subScr i, MaskedLayout.b26, L]
  have hQW (i : ℕ) : W_Q.eval t i = L.totalW := by simp only [W_Q, addQ_eval, hQb26 i, hQ_addScr i, MaskedLayout.totalW, L]
  -- Instantiate all 15 flat embeddings from `MaskedLayout` and read all 22 stages (zero `omega` calls)
  let eHAdd : Fin n ↪ Fin L.totalW := L.eHAdd
  have hHAdd_read : read ((emitRangeH W_Q b19_Q n_Q).output t).toList =
      some ⟨L.totalW, [Seed.Native.allH n].map (Layer.rename eHAdd)⟩ :=
    emitRangeH_read W_Q b19_Q n_Q t (hQW 0) (hQb19 0) (hQ_n 0) L.b19_add_n_le
  let pHAdd := [Seed.Native.allH n].map (Layer.rename eHAdd)
  let eAdd : Fin W_add ↪ Fin L.totalW := L.eAdd (Nat.add_sub_of_le fitsAdd).ge
  have hRAdd_read := (routeCircuit_read_of_read addM W_Q
    (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b19_Q j) (chooseLtQ j (mulQ (smallQuery 2) n_Q) (subQ j n_Q) (addQ b26_Q (subQ j (mulQ (smallQuery 2) n_Q)))))) t
    (fun j => let v := if j < n then L.b19 + j else if j < 2 * n then j - n else L.b26 + (j - 2 * n); if v < L.totalW then v else 0)
    pAdd eAdd hAdd_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval, hQ_n i, hQb19 i, hQb26 i, hQW i])
    (fun j => ite_eq_left (eAdd j).isLt) (fun j => clamp_le _ L.totalW)).1
  let eOdd : Fin (2 * n) ↪ Fin L.totalW := L.eOdd
  let oddPortQ (j : Query) : Query :=
    clampWireQ W_Q (fun j' => chooseLtQ j' n_Q (addQ b10_Q j') (addQ b14_Q (subQ j' n_Q))) j
  have hROdd_read := (routeCircuit_read_of_read oddM W_Q oddPortQ t
    (fun j => let v := if j < n then L.b10 + j else L.b14 + (j - n); if v < L.totalW then v else 0)
    pOdd eOdd hOdd_read hQW
    (fun q i => by simp only [oddPortQ, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval, hQ_n i, hQb10 i, hQb14 i, hQW i])
    (fun j => ite_eq_left (eOdd j).isLt) (fun j => clamp_le _ L.totalW)).1
  have hROddInv_read := (routeCircuit_read_of_read oddInvM W_Q oddPortQ t
    (fun j => let v := if j < n then L.b10 + j else L.b14 + (j - n); if v < L.totalW then v else 0)
    pOddInv eOdd hOddInv_read hQW
    (fun q i => by simp only [oddPortQ, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval, hQ_n i, hQb10 i, hQb14 i, hQW i])
    (fun j => ite_eq_left (eOdd j).isLt) (fun j => clamp_le _ L.totalW)).1
  let eHFour : Fin n ↪ Fin L.totalW := L.eHFour
  have hHFour_read : read ((emitRangeH W_Q b17_Q n_Q).output t).toList =
      some ⟨L.totalW, [Seed.Native.allH n].map (Layer.rename eHFour)⟩ :=
    emitRangeH_read W_Q b17_Q n_Q t (hQW 0) (hQb17 0) (hQ_n 0) L.b17_add_n_le
  let pHFour := [Seed.Native.allH n].map (Layer.rename eHFour)
  let ePrepProd : Fin W_prod ↪ Fin L.totalW := L.ePrepProd (Nat.add_sub_of_le fitsProd).ge
  have hRPrepProd_read := (routeCircuit_read_of_read prodM W_Q
    (clampWireQ W_Q (fun j => chooseLtQ j n_Q j (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b17_Q (subQ j n_Q))
      (chooseLtQ j (mulQ (smallQuery 3) n_Q) (addQ b20_Q (subQ j (mulQ (smallQuery 2) n_Q))) (addQ b21_Q (subQ j (mulQ (smallQuery 3) n_Q))))))) t
    (fun j => let v := if j < n then j else if j < 2 * n then L.b17 + (j - n) else if j < 3 * n then L.b20 + (j - 2 * n) else L.b21 + (j - 3 * n); if v < L.totalW then v else 0)
    pProd ePrepProd hProd_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval, hQ_n i, hQb17 i, hQb20 i, hQb21 i, hQW i])
    (fun j => ite_eq_left (ePrepProd j).isLt) (fun j => clamp_le _ L.totalW)).1
  let ePrepAdd : Fin W_add ↪ Fin L.totalW := L.ePrepAdd (Nat.add_sub_of_le fitsAdd).ge
  have hRPrepAdd_read := (routeCircuit_read_of_read addM W_Q
    (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b20_Q j) (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b1_Q (subQ j n_Q)) (addQ b22_Q (subQ j (mulQ (smallQuery 2) n_Q)))))) t
    (fun j => let v := if j < n then L.b20 + j else if j < 2 * n then L.b1 + (j - n) else L.b22 + (j - 2 * n); if v < L.totalW then v else 0)
    pAdd ePrepAdd hAdd_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval, hQ_n i, hQb1 i, hQb20 i, hQb22 i, hQW i])
    (fun j => ite_eq_left (ePrepAdd j).isLt) (fun j => clamp_le _ L.totalW)).1
  let c1 := L.T
  let c2 := c1 + n
  let c3 := c2 + n
  let c4 := c3 + seScr
  let c5 := c4 + n
  let eBP1 : Fin (n * (2 * s) + n + n + seScr + n + addScr) ↪ Fin L.totalW := L.eBP1
  let eBP2 : Fin (n * (2 * s) + n + n + seScr + n + subScr) ↪ Fin L.totalW := L.eBP2
  let bp1PortQ (j : Query) : Query :=
    let c1Q := T_Q; let c2Q := addQ c1Q n_Q; let c3Q := addQ c2Q n_Q; let c4Q := addQ c3Q seScr_Q; let c5Q := addQ c4Q n_Q
    clampWireQ W_Q (fun j' =>
      chooseLtQ j' c1Q (addQ b2_Q j')
        (chooseLtQ j' c2Q (addQ b10_Q (subQ j' c1Q))
          (chooseLtQ j' c3Q (addQ b11_Q (subQ j' c2Q))
            (chooseLtQ j' c4Q (addQ b12_Q (subQ j' c3Q))
              (chooseLtQ j' c5Q (addQ b1_Q (subQ j' c4Q))
                (addQ b13_Q (subQ j' c5Q))))))) j
  let bp2PortQ (j : Query) : Query :=
    let c1Q := T_Q; let c2Q := addQ c1Q n_Q; let c3Q := addQ c2Q n_Q; let c4Q := addQ c3Q seScr_Q; let c5Q := addQ c4Q n_Q
    clampWireQ W_Q (fun j' =>
      chooseLtQ j' c1Q (addQ b5_Q j')
        (chooseLtQ j' c2Q (addQ b14_Q (subQ j' c1Q))
          (chooseLtQ j' c3Q (addQ b15_Q (subQ j' c2Q))
            (chooseLtQ j' c4Q (addQ b16_Q (subQ j' c3Q))
              (chooseLtQ j' c5Q (addQ b17_Q (subQ j' c4Q))
                (addQ b18_Q (subQ j' c5Q))))))) j
  let bp1Fn : ℕ → ℕ := fun j =>
    let v := if j < c1 then L.b2 + j
      else if j < c2 then L.b10 + (j - c1)
      else if j < c3 then L.b11 + (j - c2)
      else if j < c4 then L.b12 + (j - c3)
      else if j < c5 then L.b1 + (j - c4)
      else L.b13 + (j - c5)
    if v < L.totalW then v else 0
  let bp2Fn : ℕ → ℕ := fun j =>
    let v := if j < c1 then L.b5 + j
      else if j < c2 then L.b14 + (j - c1)
      else if j < c3 then L.b15 + (j - c2)
      else if j < c4 then L.b16 + (j - c3)
      else if j < c5 then L.b17 + (j - c4)
      else L.b18 + (j - c5)
    if v < L.totalW then v else 0
  have hbp1_eval (q : Query) (i : ℕ) : (bp1PortQ q).eval t i = bp1Fn (q.eval t i) := by
    simp only [bp1PortQ, bp1Fn, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
      hQ_T i, hQ_n i, hQ_seScr i, hQb1 i, hQb2 i, hQb10 i, hQb11 i, hQb12 i, hQb13 i, hQW i, c1, c2, c3, c4, c5]
  have hbp2_eval (q : Query) (i : ℕ) : (bp2PortQ q).eval t i = bp2Fn (q.eval t i) := by
    simp only [bp2PortQ, bp2Fn, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
      hQ_T i, hQ_n i, hQ_seScr i, hQb5 i, hQb14 i, hQb15 i, hQb16 i, hQb17 i, hQb18 i, hQW i, c1, c2, c3, c4, c5]
  have hRBP1_read := (routeCircuit_read_of_read bp1M W_Q bp1PortQ t bp1Fn pBP1 eBP1 hBP1_read hQW hbp1_eval
    (fun j => ite_eq_left (eBP1 j).isLt) (fun j => clamp_le _ L.totalW)).1
  have hRBP2_read := (routeCircuit_read_of_read bp2M W_Q bp2PortQ t bp2Fn pBP2 eBP2 hBP2_read hQW hbp2_eval
    (fun j => ite_eq_left (eBP2 j).isLt) (fun j => clamp_le _ L.totalW)).1
  have hRBP1Inv_read := (routeCircuit_read_of_read bp1InvM W_Q bp1PortQ t bp1Fn pBP1Inv eBP1 hBP1Inv_read hQW hbp1_eval
    (fun j => ite_eq_left (eBP1 j).isLt) (fun j => clamp_le _ L.totalW)).1
  have hRBP2Inv_read := (routeCircuit_read_of_read bp2InvM W_Q bp2PortQ t bp2Fn pBP2Inv eBP2 hBP2Inv_read hQW hbp2_eval
    (fun j => ite_eq_left (eBP2 j).isLt) (fun j => clamp_le _ L.totalW)).1
  let eRO1 : Fin (n * (2 * s)) ↪ Fin L.totalW := L.eRO1
  let eRO2 : Fin (n * (2 * s)) ↪ Fin L.totalW := L.eRO2
  have hRRO1_read := (routeCircuit_read_of_read roM W_Q (clampWireQ W_Q (fun j => addQ b2_Q j)) t
    (fun j => if L.b2 + j < L.totalW then L.b2 + j else 0) pRO eRO1 hRO_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, smallQuery_eval, hQb2 i, hQW i])
    (fun j => ite_eq_left (eRO1 j).isLt) (fun j => clamp_le _ L.totalW)).1
  have hRRO2_read := (routeCircuit_read_of_read roM W_Q (clampWireQ W_Q (fun j => addQ b5_Q j)) t
    (fun j => if L.b5 + j < L.totalW then L.b5 + j else 0) pRO eRO2 hRO_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, smallQuery_eval, hQb5 i, hQW i])
    (fun j => ite_eq_left (eRO2 j).isLt) (fun j => clamp_le _ L.totalW)).1
  have hRRO1Inv_read := (routeCircuit_read_of_read roInvM W_Q (clampWireQ W_Q (fun j => addQ b2_Q j)) t
    (fun j => if L.b2 + j < L.totalW then L.b2 + j else 0) pROInv eRO1 hROInv_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, smallQuery_eval, hQb2 i, hQW i])
    (fun j => ite_eq_left (eRO1 j).isLt) (fun j => clamp_le _ L.totalW)).1
  have hRRO2Inv_read := (routeCircuit_read_of_read roInvM W_Q (clampWireQ W_Q (fun j => addQ b5_Q j)) t
    (fun j => if L.b5 + j < L.totalW then L.b5 + j else 0) pROInv eRO2 hROInv_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, smallQuery_eval, hQb5 i, hQW i])
    (fun j => ite_eq_left (eRO2 j).isLt) (fun j => clamp_le _ L.totalW)).1
  let eDec1 : Fin W_dec ↪ Fin L.totalW := L.eDec1 (Nat.add_sub_of_le fitsDec).ge
  let eDec2 : Fin W_dec ↪ Fin L.totalW := L.eDec2 (Nat.add_sub_of_le fitsDec).ge
  have hRDec1_read := (routeCircuit_read_of_read decM W_Q (clampWireQ W_Q (fun j => addQ b2_Q j)) t
    (fun j => if L.b2 + j < L.totalW then L.b2 + j else 0) pDec eDec1 hDec_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, smallQuery_eval, hQb2 i, hQW i])
    (fun j => ite_eq_left (eDec1 j).isLt) (fun j => clamp_le _ L.totalW)).1
  have hRDec2_read := (routeCircuit_read_of_read decM W_Q (clampWireQ W_Q (fun j => addQ b5_Q j)) t
    (fun j => if L.b5 + j < L.totalW then L.b5 + j else 0) pDec eDec2 hDec_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, smallQuery_eval, hQb5 i, hQW i])
    (fun j => ite_eq_left (eDec2 j).isLt) (fun j => clamp_le _ L.totalW)).1
  let eCRT : Fin W_crt ↪ Fin L.totalW := L.eCRT (Nat.add_sub_of_le fitsCRT).ge
  have hRCRT_read := (routeCircuit_read_of_read crtM W_Q
    (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b3_Q j)
      (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b6_Q (subQ j n_Q))
        (chooseLtQ j (mulQ (smallQuery 3) n_Q) (subQ j (mulQ (smallQuery 2) n_Q))
          (chooseEqQ j (mulQ (smallQuery 3) n_Q) b8_Q (addQ b9_Q (subQ j (addQ (mulQ (smallQuery 3) n_Q) (smallQuery 1))))))))) t
    (fun j => let v := if j < n then L.b3 + j else if j < 2 * n then L.b6 + (j - n)
      else if j < 3 * n then j - 2 * n else if j = 3 * n then L.b8 else L.b9 + (j - (3 * n + 1)); if v < L.totalW then v else 0)
    pCRT eCRT hCRT_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, chooseEqQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval, hQ_n i, hQb3 i, hQb6 i, hQb8 i, hQb9 i, hQW i])
    (fun j => ite_eq_left (eCRT j).isLt) (fun j => clamp_le _ L.totalW)).1
  let eUnmProd : Fin W_prod ↪ Fin L.totalW := L.eUnmProd (Nat.add_sub_of_le fitsProd).ge
  have hRUnmProd_read := (routeCircuit_read_of_read prodM W_Q
    (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b19_Q j)
      (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b17_Q (subQ j n_Q))
        (chooseLtQ j (mulQ (smallQuery 3) n_Q) (addQ b23_Q (subQ j (mulQ (smallQuery 2) n_Q)))
          (addQ b24_Q (subQ j (mulQ (smallQuery 3) n_Q))))))) t
    (fun j => let v := if j < n then L.b19 + j else if j < 2 * n then L.b17 + (j - n)
      else if j < 3 * n then L.b23 + (j - 2 * n) else L.b24 + (j - 3 * n); if v < L.totalW then v else 0)
    pProd eUnmProd hProd_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval, hQ_n i, hQb17 i, hQb19 i, hQb23 i, hQb24 i, hQW i])
    (fun j => ite_eq_left (eUnmProd j).isLt) (fun j => clamp_le _ L.totalW)).1
  let eUnmSub : Fin W_sub ↪ Fin L.totalW := L.eUnmSub (Nat.add_sub_of_le fitsSub).ge
  have hRUnmSub_read := (routeCircuit_read_of_read subM W_Q
    (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b23_Q j)
      (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b1_Q (subQ j n_Q)) (addQ b25_Q (subQ j (mulQ (smallQuery 2) n_Q)))))) t
    (fun j => let v := if j < n then L.b23 + j else if j < 2 * n then L.b1 + (j - n) else L.b25 + (j - 2 * n); if v < L.totalW then v else 0)
    pSub eUnmSub hSub_read hQW
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval, hQ_n i, hQb1 i, hQb23 i, hQb25 i, hQW i])
    (fun j => ite_eq_left (eUnmSub j).isLt) (fun j => clamp_le _ L.totalW)).1
  obtain ⟨pSwap, hSwap_read, hSwap_dep, hSwap_len, hSwap_act⟩ := emitSwapBank_read W_Q n_Q id (fun j => addQ b17_Q j)
    (fun _ => smallQuery 1) t id (fun j => L.b17 + j) (fun _ => true) (hQW 0) (hQ_n 0)
    (fun _ _ _ => rfl) (fun q i _ => by simp only [addQ_eval, hQb17 i]) (fun _ i _ => smallQuery_eval 1 t i)
    (fun j hj => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj (Nat.le_mul_of_pos_left n (by decide))) L.fits_two_mul_n)
    (fun j hj => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj L.b17) L.b17_add_n_le)
    (fun j hj => Nat.ne_of_lt (Nat.lt_of_lt_of_le hj (L.n_le_b17.trans (Nat.le_add_right _ _))))
    (fun j1 j2 h1 h2 hne => ⟨hne,
      Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 (L.n_le_b17.trans (Nat.le_add_right _ _))),
      Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 (L.n_le_b17.trans (Nat.le_add_right _ _))),
      fun heq => hne (Nat.add_left_cancel heq)⟩)
  -- Assemble `pRaw`
  let pRaw : Program (Fin L.totalW) :=
    pHAdd ++ (pAdd.map (Layer.rename eAdd) ++ (pOdd.map (Layer.rename eOdd) ++ (pHFour ++
    (pProd.map (Layer.rename ePrepProd) ++ (pAdd.map (Layer.rename ePrepAdd) ++ (pProd.map (Layer.rename ePrepProd) ++
    (pBP1.map (Layer.rename eBP1) ++ (pBP2.map (Layer.rename eBP2) ++
    (pRO.map (Layer.rename eRO1) ++ (pDec.map (Layer.rename eDec1) ++ (pRO.map (Layer.rename eRO2) ++ (pDec.map (Layer.rename eDec2) ++
    (pCRT.map (Layer.rename eCRT) ++ (pDec.map (Layer.rename eDec2) ++ (pROInv.map (Layer.rename eRO2) ++ (pDec.map (Layer.rename eDec1) ++ (pROInv.map (Layer.rename eRO1) ++
    (pBP2Inv.map (Layer.rename eBP2) ++ (pBP1Inv.map (Layer.rename eBP1) ++ (pProd.map (Layer.rename eUnmProd) ++ (pSub.map (Layer.rename eUnmSub) ++ (pProd.map (Layer.rename eUnmProd) ++
    (pOddInv.map (Layer.rename eOdd) ++ (pHAdd ++ pSwap))))))))))))))))))))))))
  have hRaw_read : read ((serialGen (emitRangeH W_Q b19_Q n_Q)
      (serialGen (routeCircuit addM W_Q (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b19_Q j) (chooseLtQ j (mulQ (smallQuery 2) n_Q) (subQ j n_Q) (addQ b26_Q (subQ j (mulQ (smallQuery 2) n_Q)))))))
      (serialGen (routeCircuit oddM W_Q oddPortQ)
      (serialGen (emitRangeH W_Q b17_Q n_Q)
      (serialGen (routeCircuit prodM W_Q (clampWireQ W_Q (fun j => chooseLtQ j n_Q j (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b17_Q (subQ j n_Q)) (chooseLtQ j (mulQ (smallQuery 3) n_Q) (addQ b20_Q (subQ j (mulQ (smallQuery 2) n_Q))) (addQ b21_Q (subQ j (mulQ (smallQuery 3) n_Q))))))))
      (serialGen (routeCircuit addM W_Q (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b20_Q j) (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b1_Q (subQ j n_Q)) (addQ b22_Q (subQ j (mulQ (smallQuery 2) n_Q)))))))
      (serialGen (routeCircuit prodM W_Q (clampWireQ W_Q (fun j => chooseLtQ j n_Q j (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b17_Q (subQ j n_Q)) (chooseLtQ j (mulQ (smallQuery 3) n_Q) (addQ b20_Q (subQ j (mulQ (smallQuery 2) n_Q))) (addQ b21_Q (subQ j (mulQ (smallQuery 3) n_Q))))))))
      (serialGen (routeCircuit bp1M W_Q bp1PortQ)
      (serialGen (routeCircuit bp2M W_Q bp2PortQ)
      (serialGen (routeCircuit roM W_Q (clampWireQ W_Q (fun j => addQ b2_Q j)))
      (serialGen (routeCircuit decM W_Q (clampWireQ W_Q (fun j => addQ b2_Q j)))
      (serialGen (routeCircuit roM W_Q (clampWireQ W_Q (fun j => addQ b5_Q j)))
      (serialGen (routeCircuit decM W_Q (clampWireQ W_Q (fun j => addQ b5_Q j)))
      (serialGen (routeCircuit crtM W_Q (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b3_Q j) (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b6_Q (subQ j n_Q)) (chooseLtQ j (mulQ (smallQuery 3) n_Q) (subQ j (mulQ (smallQuery 2) n_Q)) (chooseEqQ j (mulQ (smallQuery 3) n_Q) b8_Q (addQ b9_Q (subQ j (addQ (mulQ (smallQuery 3) n_Q) (smallQuery 1))))))))))
      (serialGen (routeCircuit decM W_Q (clampWireQ W_Q (fun j => addQ b5_Q j)))
      (serialGen (routeCircuit roInvM W_Q (clampWireQ W_Q (fun j => addQ b5_Q j)))
      (serialGen (routeCircuit decM W_Q (clampWireQ W_Q (fun j => addQ b2_Q j)))
      (serialGen (routeCircuit roInvM W_Q (clampWireQ W_Q (fun j => addQ b2_Q j)))
      (serialGen (routeCircuit bp2InvM W_Q bp2PortQ)
      (serialGen (routeCircuit bp1InvM W_Q bp1PortQ)
      (serialGen (routeCircuit prodM W_Q (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b19_Q j) (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b17_Q (subQ j n_Q)) (chooseLtQ j (mulQ (smallQuery 3) n_Q) (addQ b23_Q (subQ j (mulQ (smallQuery 2) n_Q))) (addQ b24_Q (subQ j (mulQ (smallQuery 3) n_Q))))))))
      (serialGen (routeCircuit subM W_Q (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b23_Q j) (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b1_Q (subQ j n_Q)) (addQ b25_Q (subQ j (mulQ (smallQuery 2) n_Q)))))))
      (serialGen (routeCircuit prodM W_Q (clampWireQ W_Q (fun j => chooseLtQ j n_Q (addQ b19_Q j) (chooseLtQ j (mulQ (smallQuery 2) n_Q) (addQ b17_Q (subQ j n_Q)) (chooseLtQ j (mulQ (smallQuery 3) n_Q) (addQ b23_Q (subQ j (mulQ (smallQuery 2) n_Q))) (addQ b24_Q (subQ j (mulQ (smallQuery 3) n_Q))))))))
      (serialGen (routeCircuit oddInvM W_Q oddPortQ)
      (serialGen (emitRangeH W_Q b19_Q n_Q)
        (emitSwapBank W_Q n_Q id (fun j => addQ b17_Q j) (fun _ => smallQuery 1))))))))))))))))))))))))))).output t).toList =
      some ⟨L.totalW, pRaw⟩ :=
    serialGen_read _ _ t L.totalW _ _ hHAdd_read
      (serialGen_read _ _ t L.totalW _ _ hRAdd_read
      (serialGen_read _ _ t L.totalW _ _ hROdd_read
      (serialGen_read _ _ t L.totalW _ _ hHFour_read
      (serialGen_read _ _ t L.totalW _ _ hRPrepProd_read
      (serialGen_read _ _ t L.totalW _ _ hRPrepAdd_read
      (serialGen_read _ _ t L.totalW _ _ hRPrepProd_read
      (serialGen_read _ _ t L.totalW _ _ hRBP1_read
      (serialGen_read _ _ t L.totalW _ _ hRBP2_read
      (serialGen_read _ _ t L.totalW _ _ hRRO1_read
      (serialGen_read _ _ t L.totalW _ _ hRDec1_read
      (serialGen_read _ _ t L.totalW _ _ hRRO2_read
      (serialGen_read _ _ t L.totalW _ _ hRDec2_read
      (serialGen_read _ _ t L.totalW _ _ hRCRT_read
      (serialGen_read _ _ t L.totalW _ _ hRDec2_read
      (serialGen_read _ _ t L.totalW _ _ hRRO2Inv_read
      (serialGen_read _ _ t L.totalW _ _ hRDec1_read
      (serialGen_read _ _ t L.totalW _ _ hRRO1Inv_read
      (serialGen_read _ _ t L.totalW _ _ hRBP2Inv_read
      (serialGen_read _ _ t L.totalW _ _ hRBP1Inv_read
      (serialGen_read _ _ t L.totalW _ _ hRUnmProd_read
      (serialGen_read _ _ t L.totalW _ _ hRUnmSub_read
      (serialGen_read _ _ t L.totalW _ _ hRUnmProd_read
      (serialGen_read _ _ t L.totalW _ _ hROddInv_read
      (serialGen_read _ _ t L.totalW _ _ hHAdd_read hSwap_read))))))))))))))))))))))))
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    simp only [pRaw, pHAdd, pHFour, depth, List.length_append, List.length_map, List.length_singleton]
    exact masked_raw_depth_le rfl hAdd_dep hSub_dep hProd_dep hDec_dep hCRT_dep
      hOdd_dep hOddInv_dep hBP1_dep hBP2_dep hBP1Inv_dep hBP2Inv_dep hSwap_dep hRO_dep hROInv_dep
  obtain ⟨W, fitsFin, p, hp_read, hp_dep, hp_wlt, hp_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hp_read' : read ((emitMaskedCatalyticQFTMain nQ).output t).toList = some ⟨W, p⟩ := by
    rw [emitMaskedCatalyticQFTMain, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hp_read
  clear hp_wlt hp_read hRaw_dep hRaw_read hSwap_len hSwap_dep hSwap_read
    hRUnmSub_read hRUnmProd_read hRCRT_read hRDec2_read hRDec1_read
    hRRO2Inv_read hRRO1Inv_read hRRO2_read hRRO1_read
    hRBP2Inv_read hRBP1Inv_read hRBP2_read hRBP1_read hbp2_eval hbp1_eval bp2Fn bp1Fn bp2PortQ bp1PortQ
    hRPrepAdd_read hRPrepProd_read hHFour_read hROddInv_read hROdd_read oddPortQ hRAdd_read hHAdd_read
    hQW hQb26 hQb25 hQb24 hQb23 hQb22 hQb21 hQb20 hQb19 hQb18 hQb17 hQb16 hQb15 hQb14 hQb13
    hQb12 hQb11 hQb10 hQb9 hQb8 hQb7 hQb6 hQb5 hQb4 hQb3 hQb2 hQb1
    hQ_crtScr hQ_decScr hQ_seScr hQ_prodScr hQ_subScr hQ_addScr hQ_T hQ_s hQ_n
    W_Q b26_Q b25_Q b24_Q b23_Q b22_Q b21_Q b20_Q b19_Q b18_Q b17_Q b16_Q b15_Q b14_Q b13_Q
    b12_Q b11_Q b10_Q b9_Q b8_Q b7_Q b6_Q b5_Q b4_Q b3_Q b2_Q b1_Q
    crtScr_Q decScr_Q seScr_Q prodScr_Q subScr_Q addScr_Q
    W_crt_Q W_dec_Q W_se_Q W_prod_Q W_sub_Q W_add_Q
    hROInv_dep hROInv_read hRO_dep hRO_read hBP2Inv_dep hBP2Inv_read hBP1Inv_dep hBP1Inv_read
    hBP2_dep hBP2_read hBP1_dep hBP1_read hOddInv_dep hOddInv_read hOdd_dep hOdd_read
    hWcrt hCRT_dep hCRT_read hWdec hDec_dep hDec_read hWse hSE_dep hSE_read
    hWprod hProd_dep hProd_read hWsub hSub_dep hSub_read hWadd hAdd_dep hAdd_read
    hL' hs' hn' roInvM roM bp2InvM bp1InvM bp2M bp1M oddInvM oddM crtM decM seM prodM subM addM
    T_Q L_Q s_Q n_Q
  revert hp_dep
  -- Lift all 6 primitive circuits to structured cleanInput programs
  let regA : Paper.Composition.Register := ⟨Fin decScr, inferInstance, inferInstance⟩
  let regR : Paper.Composition.Register := ⟨Fin crtScr, inferInstance, inferInstance⟩
  let regR1 : Paper.Composition.Register := ⟨Fin seScr, inferInstance, inferInstance⟩
  let regS1 : Paper.Composition.Register := ⟨Fin addScr, inferInstance, inferInstance⟩
  let regR2 : Paper.Composition.Register := ⟨Fin seScr, inferInstance, inferInstance⟩
  let regS2 : Paper.Composition.Register := ⟨Fin subScr, inferInstance, inferInstance⟩
  let regP : Paper.Composition.Register := ⟨Fin prodScr, inferInstance, inferInstance⟩
  let regQ : Paper.Composition.Register := ⟨Fin addScr, inferInstance, inferInstance⟩
  let regP' : Paper.Composition.Register := ⟨Fin prodScr, inferInstance, inferInstance⟩
  let regQ' : Paper.Composition.Register := ⟨Fin subScr, inferInstance, inferInstance⟩
  let regD : Paper.Composition.Register := ⟨Fin addScr, inferInstance, inferInstance⟩
  let pAdd_s : Program (Words n ⊕ Fin addScr) := pAdd.map (Layer.rename (wordsWorkOfFlat n W_add fitsAdd).symm.toEmbedding)
  let pSub_s : Program (Words n ⊕ Fin subScr) := pSub.map (Layer.rename (wordsWorkOfFlat n W_sub fitsSub).symm.toEmbedding)
  let pProd_s : Program ((Words n ⊕ Fin n) ⊕ Fin prodScr) := pProd.map (Layer.rename (prodFlatEquiv n W_prod fitsProd).symm.toEmbedding)
  let pSE_s : Program ((MaskSamples n (s + s) ⊕ Fin n) ⊕ Fin seScr) :=
    pSE.map (Layer.rename (seFlatEquiv2 n s W_se fitsSE).symm.toEmbedding)
  let pDec_s : Program (MaskEstimatorWire n s (Fin decScr)) := pDec.map (Layer.rename (decoderFlatEquiv n s W_dec fitsDec).symm.toEmbedding)
  let pCRT_s : Program ((QuotientInput n ⊕ QuotientOutput n) ⊕ Fin crtScr) := pCRT.map (Layer.rename (quotientFlatEquiv n W_crt fitsCRT).symm.toEmbedding)
  let pOdd_s : Program (Words n) := pOdd.map (Layer.rename (wordsEquiv n).symm.toEmbedding)
  have hpAdd_s : ∀ φ : Ket (Words n), run pAdd_s (cleanInput φ) =
      cleanInput (φ ∘ fun w => inPlaceAddInv n (w ∘ (wordsEquiv n).symm) ∘ wordsEquiv n) :=
    cleanPrefix_to_cleanInput fitsAdd (wordsEquiv n) (wordsWorkOfFlat n W_add fitsAdd)
      (fun a => by rcases a with i | i <;> simp) (fun r => by simp) pAdd (inPlaceAddInv n) _
      (fun x => by
        funext u; dsimp only [Function.comp_apply]
        have hcomp : (x ∘ wordsEquiv n) ∘ (wordsEquiv n).symm = x := funext fun r => congrArg x (Equiv.apply_symm_apply _ r)
        rw [hcomp]) hAdd_act
  have hpSub_s : ∀ φ : Ket (Words n), run pSub_s (cleanInput φ) =
      cleanInput (φ ∘ fun w => inPlaceSubInv n (w ∘ (wordsEquiv n).symm) ∘ wordsEquiv n) :=
    cleanPrefix_to_cleanInput fitsSub (wordsEquiv n) (wordsWorkOfFlat n W_sub fitsSub)
      (fun a => by rcases a with i | i <;> simp) (fun r => by simp) pSub (inPlaceSubInv n) _
      (fun x => by
        funext u; dsimp only [Function.comp_apply]
        have hcomp : (x ∘ wordsEquiv n) ∘ (wordsEquiv n).symm = x := funext fun r => congrArg x (Equiv.apply_symm_apply _ r)
        rw [hcomp]) hSub_act
  have hpProd_s : ∀ φ : Ket (Words n ⊕ Fin n), run pProd_s (cleanInput φ) =
      cleanInput (φ ∘ writeMove (maskProduct n)) :=
    cleanPrefix_to_cleanInput fitsProd
      (((Equiv.sumCongr (wordsEquiv n) (Equiv.refl (Fin n))).trans finSumFinEquiv).trans (finCongr (by omega)))
      (prodFlatEquiv n W_prod fitsProd)
      (fun a => by rcases a with (i | i) | i <;> simp [prodFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right])
      (fun r => by simp [prodFlatEquiv, finSumFinEquiv_apply_right]; omega)
      pProd (maskProductWord n) (writeMove (maskProduct n))
      (fun x => by
        funext u; rcases u with (i | i) | i
        · simp [maskProductWord, writeMove, finSumFinEquiv_apply_left, show ¬ (2 * n ≤ i.val) by omega]
        · simp [maskProductWord, writeMove, finSumFinEquiv_apply_left, show ¬ (2 * n ≤ n + i.val) by omega]
        · simp only [Function.comp_apply, maskProductWord, writeMove, Equiv.trans_apply, Equiv.sumCongr_apply,
            Equiv.coe_refl, id_eq, Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
            Fin.val_natAdd, show 2 * n ≤ 2 * n + i.val by omega, ↓reduceIte, Nat.add_sub_cancel_left]
          congr 1
          dsimp only [maskProduct]
          rw [wordEquiv_apply_testBit, BitVec.toNat_mul, Nat.testBit_mod_two_pow,
            decide_eq_true i.isLt, Bool.true_and, ← wordVal_eq_wordValue_toNat, ← wordVal_eq_wordValue_toNat]
          congr 2)
      hProd_act
  have hpSE_s : ∀ φ : Ket (MaskSamples n (s + s) ⊕ Fin n), run pSE_s (cleanInput φ) =
      cleanInput (φ ∘ writeMove (sampleExponent n (s + s))) :=
    cleanPrefix_seFlatEquiv2 fitsSE pSE hSE_act
  have hpDec_s : ∀ φ : Ket (Transcript n s ⊕ Fin n), run pDec_s (cleanInput φ) =
      cleanInput (φ ∘ writeMove (maskEstimatorDecode n s)) :=
    cleanPrefix_to_cleanInput fitsDec
      (((Equiv.sumCongr (transcriptFlatEquiv n s) (Equiv.refl (Fin n))).trans finSumFinEquiv).trans (finCongr (by omega)))
      (decoderFlatEquiv n s W_dec fitsDec)
      (fun a => by rcases a with tr | i <;> simp [decoderFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right])
      (fun r => by simp [decoderFlatEquiv, finSumFinEquiv_apply_right])
      pDec (readoutDecoderWord n s) (writeMove (maskEstimatorDecode n s))
      (fun x => by
        funext u; rcases u with tr | i
        · have htr := (transcriptFlatEquiv n s tr).isLt
          simp only [Function.comp_apply, readoutDecoderWord, writeMove, Sum.elim_inl, Equiv.trans_apply,
            Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply,
            Fin.val_cast, Fin.val_castAdd, Nat.not_le.mpr htr, ↓reduceIte]
        · simp only [Function.comp_apply, readoutDecoderWord, writeMove, Sum.elim_inr, Equiv.trans_apply,
            Equiv.sumCongr_apply, Equiv.coe_refl, id_eq, Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd, Nat.le_add_right (n * (2 * s)) i.val, ↓reduceIte,
            Nat.add_sub_cancel_left, Fin.eta, maskEstimatorDecode]
          congr 2 <;> (funext j r; apply congrArg x; apply Fin.ext; simp [finSumFinEquiv_apply_left, transcriptFlatEquiv_val]))
      hDec_act
  have hpCRT_s : ∀ φ : Ket (QuotientInput n ⊕ QuotientOutput n), run pCRT_s (cleanInput φ) =
      cleanInput (φ ∘ writeMove (guardedMaskQuotient n)) :=
    cleanPrefix_to_cleanInput fitsCRT
      (((Equiv.sumCongr (wordsEquiv n) ((Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv)).trans finSumFinEquiv).trans (finCongr (by omega)))
      (quotientFlatEquiv n W_crt fitsCRT)
      (fun a => by rcases a with (i | i) | (i | ⟨⟩) <;> simp [quotientFlatEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right])
      (fun r => by simp [quotientFlatEquiv, finSumFinEquiv_apply_right]; omega)
      pCRT (guardedMaskQuotientWord n) (writeMove (guardedMaskQuotient n))
      (fun x => by
        funext u; rcases u with (i | i) | (i | ⟨⟩)
        · simp [guardedMaskQuotientWord, writeMove, finSumFinEquiv_apply_left, show ¬ (2 * n ≤ i.val) by omega]
        · simp [guardedMaskQuotientWord, writeMove, finSumFinEquiv_apply_left, show ¬ (2 * n ≤ n + i.val) by omega]
        · simp only [Function.comp_apply, guardedMaskQuotientWord, writeMove, Equiv.trans_apply, Equiv.sumCongr_apply,
            Equiv.coe_refl, id_eq, Sum.map_inr, Sum.map_inl, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
            finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
            show 2 * n ≤ 2 * n + i.val by omega, show 2 * n + i.val < 3 * n by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left, Fin.eta]
          congr 1
        · simp only [Function.comp_apply, guardedMaskQuotientWord, writeMove, Equiv.trans_apply, Equiv.sumCongr_apply,
            Equiv.coe_refl, Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
            Fin.val_eq_zero, show 2 * n ≤ 2 * n + (n + 0) by omega, show ¬ (2 * n + (n + 0) < 3 * n) by omega, ↓reduceDIte]
          congr 1)
      hCRT_act
  -- Build structured `pStruct` and instantiate `uniform_maskRouted_forward_inverse` without zeta-exploding its `let`s
  set F := MaskPhasePrivate n regP.Wire regQ.Wire
  set U := MaskPhasePrivate n regP'.Wire regQ'.Wire
  let addProg : Program (Words n ⊕ Fin addScr) :=
    parallel (parallel [Seed.Native.allH n] ([] : Program (Fin n))) ([] : Program (Fin addScr)) ++ pAdd_s
  let eExp1 := expPhaseEmbed1 (I := Words n) (R := Fin prodScr) (S := Fin addScr) n
  let eAdd1 := expPhaseEmbed2 (I := Words n) (R := Fin prodScr) (S := Fin addScr) n
  let pPrep : Program (MaskPhaseWire n (Fin prodScr) (Fin addScr)) :=
    parallel (parallel (parallel ([] : Program (Fin n)) [Seed.Native.allH n]) ([] : Program (Fin n)))
      ([] : Program (Fin prodScr ⊕ (Fin n ⊕ Fin addScr))) ++
    (pProd_s.map (Layer.rename eExp1) ++ pAdd_s.map (Layer.rename eAdd1) ++ pProd_s.map (Layer.rename eExp1))
  let eExp2 := expPhaseEmbed1 (I := Words n) (R := Fin prodScr) (S := Fin subScr) n
  let eSub2 := expPhaseEmbed2 (I := Words n) (R := Fin prodScr) (S := Fin subScr) n
  let pUnmask : Program (MaskPhaseWire n (Fin prodScr) (Fin subScr)) :=
    pProd_s.map (Layer.rename eExp2) ++ pSub_s.map (Layer.rename eSub2) ++ pProd_s.map (Layer.rename eExp2)
  let prepare := maskRouteStage (E := U) pPrep
  let unmask := (maskRouteStage (E := F) pUnmask).map (Layer.rename (maskFourierSwap n U F).toEmbedding)
  let eH1 := batchHadamardEmbed (R := Fin seScr) (S := Fin addScr) n (s + s)
  let eSE1 := expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin addScr) n
  let eAr1 := expPhaseEmbed2 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin addScr) n
  let pBatch1 := [Seed.Native.allH ((s + s) * n)].map (Layer.rename eH1) ++
    (pSE_s.map (Layer.rename eSE1) ++ pAdd_s.map (Layer.rename eAr1) ++ pSE_s.map (Layer.rename eSE1))
  let eH2 := batchHadamardEmbed (R := Fin seScr) (S := Fin subScr) n (s + s)
  let eSE2 := expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin subScr) n
  let eAr2 := expPhaseEmbed2 (I := MaskSamples n (s + s)) (R := Fin seScr) (S := Fin subScr) n
  let pBatch2 := [Seed.Native.allH ((s + s) * n)].map (Layer.rename eH2) ++
    (pSE_s.map (Layer.rename eSE2) ++ pSub_s.map (Layer.rename eAr2) ++ pSE_s.map (Layer.rename eSE2))
  let pTr1 := pBatch1.map (Layer.rename (batchTranscriptEquiv n s (Fin seScr) (Fin addScr)).toEmbedding)
  let pTr2 := pBatch2.map (Layer.rename (batchTranscriptEquiv n s (Fin seScr) (Fin subScr)).toEmbedding)
  let eP1 := middlePrepEmbed1 n s (Fin decScr) (Fin crtScr) (Fin seScr) (Fin addScr) (Fin seScr) (Fin subScr)
  let eP2 := middlePrepEmbed2 n s (Fin decScr) (Fin crtScr) (Fin seScr) (Fin addScr) (Fin seScr) (Fin subScr)
  let prep := pTr1.map (Layer.rename eP1) ++ pTr2.map (Layer.rename eP2)
  let eRO1_s := estReadoutEmbed1 n s (Fin decScr) (Fin crtScr)
  let eRO2_s := estReadoutEmbed2 n s (Fin decScr) (Fin crtScr)
  let eD1 := estDecEmbed1 n s (Fin decScr) (Fin crtScr)
  let eD2 := estDecEmbed2 n s (Fin decScr) (Fin crtScr)
  let eQ := estQuotEmbed n s (Fin decScr) (Fin crtScr)
  let pRO1_s := (batchReadout n s).map (Layer.rename eRO1_s)
  let pRO2_s := (batchReadout n s).map (Layer.rename eRO2_s)
  let pRO1Inv_s := (Inverse.compact (batchReadout n s)).map (Layer.rename eRO1_s)
  let pRO2Inv_s := (Inverse.compact (batchReadout n s)).map (Layer.rename eRO2_s)
  let pDec1_s := pDec_s.map (Layer.rename eD1)
  let pDec2_s := pDec_s.map (Layer.rename eD2)
  let est := (pRO1_s ++ pDec1_s) ++ (pRO2_s ++ pDec2_s) ++
    pCRT_s.map (Layer.rename eQ) ++ (pDec2_s ++ pRO2Inv_s) ++ (pDec1_s ++ pRO1Inv_s)
  let middle := prep ++ parallel est ([] : Program (MaskSampleSupport n (Fin seScr) (Fin addScr) ⊕ MaskSampleSupport n (Fin seScr) (Fin subScr))) ++
    Inverse.compact prep
  let addPorts := maskAdditivePorts n s (Fin decScr) (Fin crtScr) (Fin seScr) (Fin addScr) (Fin seScr) (Fin subScr) F U (Fin addScr)
  let oddPorts := maskOddPorts n s (Fin decScr) (Fin crtScr) (Fin seScr) (Fin addScr) (Fin seScr) (Fin subScr) F U (Fin addScr)
  let addWordPorts := maskAdditiveWordPorts n s (Fin decScr) (Fin crtScr) (Fin seScr) (Fin addScr) (Fin seScr) (Fin subScr) F U (Fin addScr)
  let outPorts := maskOutputPorts n s (Fin decScr) (Fin crtScr) (Fin seScr) (Fin addScr) (Fin seScr) (Fin subScr) F U (Fin addScr)
  let spine := maskEstimatorSpine n s (Fin decScr) (Fin crtScr) (Fin seScr) (Fin addScr) (Fin seScr) (Fin subScr) F U
  let pStruct : Program (MaskedLayout.Wire L) :=
    maskRoutedProgram (Manuscript.Pair.placeProg addPorts addProg) pOdd_s prepare unmask middle
  have ⟨hM_bd, hM_fwd, hM_inv⟩ :
      (1 - 1 / (4 * (2 : ℝ) ^ n) ≤ maskScalar (fourierEstimatorWeight k s) ∧
        maskScalar (fourierEstimatorWeight k s) ≤ 1) ∧
      (let ports := maskRoutedCatalystPorts n s (Fin decScr) (Fin crtScr) (Fin seScr) (Fin addScr) (Fin seScr) (Fin subScr) F U (Fin addScr)
       letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
       let e := Manuscript.Pair.placeEquiv ports
       ∀ ψ : Ket (Fin n),
         relabel e (maskWorkProjection (relabel e.symm (run pStruct (relabel e (maskCatalystInput (gradient n) ψ))))) =
           relabel e (maskCatalystInput (gradient n) (((maskScalar (fourierEstimatorWeight k s) : ℝ) : ℂ) • maskWordFourier n ψ))) ∧
      (let ports := maskRoutedCatalystPorts n s (Fin decScr) (Fin crtScr) (Fin seScr) (Fin addScr) (Fin seScr) (Fin subScr) F U (Fin addScr)
       letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
       let e := Manuscript.Pair.placeEquiv ports
       ∀ ψ : Ket (Fin n),
         relabel e (maskWorkProjection (relabel e.symm (run (Inverse.compact pStruct) (relabel e (maskCatalystInput (gradient n) ψ))))) =
           relabel e (maskCatalystInput (gradient n) (((maskScalar (fourierEstimatorWeight k s) : ℝ) : ℂ) • maskWordFourierInverse n ψ))) :=
    uniform_maskRouted_forward_inverse k s le_rfl
      regA regR regR1 regS1 regR2 regS2 regP regQ regP' regQ' regD
      pAdd_s hpAdd_s pOdd_s hOdd_act pProd_s hpProd_s pAdd_s hpAdd_s pProd_s hpProd_s pSub_s hpSub_s
      pSE_s hpSE_s pAdd_s hpAdd_s pSE_s hpSE_s pSub_s hpSub_s pDec_s hpDec_s pCRT_s hpCRT_s
  -- Embedding equalities connecting each flat stage to `L.equiv` on `pStruct`
  let ePrepWrap := L.prepWrap
  let eUnmWrap := L.unmWrap
  let eMidWrap := L.midWrap
  have heHAdd : eHAdd = addWordPorts.trans L.equiv.toEmbedding := L.eHAdd_eq
  have heHAdd_pre : eHAdd = (Function.Embedding.inl.trans (Function.Embedding.inl.trans addPorts)).trans L.equiv.toEmbedding := L.eHAdd_pre_eq
  have heAdd : eAdd = ((wordsWorkOfFlat n W_add fitsAdd).symm.toEmbedding.trans addPorts).trans L.equiv.toEmbedding :=
    MaskedLayout.eAdd_eq fitsAdd _
  have heOdd : eOdd = ((wordsEquiv n).symm.toEmbedding.trans oddPorts).trans L.equiv.toEmbedding := L.eOdd_eq
  have heHFour : eHFour = ((Function.Embedding.inr.trans (Function.Embedding.inl.trans Function.Embedding.inl)).trans ePrepWrap).trans L.equiv.toEmbedding := L.eHFour_eq
  have hePrepProd : ePrepProd = (((prodFlatEquiv n W_prod fitsProd).symm.toEmbedding.trans eExp1).trans ePrepWrap).trans L.equiv.toEmbedding :=
    MaskedLayout.ePrepProd_eq fitsProd _
  have hePrepAdd : ePrepAdd = (((wordsWorkOfFlat n W_add fitsAdd).symm.toEmbedding.trans eAdd1).trans ePrepWrap).trans L.equiv.toEmbedding :=
    MaskedLayout.ePrepAdd_eq fitsAdd _
  have heUnmProd : eUnmProd = (((prodFlatEquiv n W_prod fitsProd).symm.toEmbedding.trans eExp2).trans eUnmWrap).trans L.equiv.toEmbedding :=
    MaskedLayout.eUnmProd_eq fitsProd _
  have heUnmSub : eUnmSub = (((wordsWorkOfFlat n W_sub fitsSub).symm.toEmbedding.trans eSub2).trans eUnmWrap).trans L.equiv.toEmbedding :=
    MaskedLayout.eUnmSub_eq fitsSub _
  have heBP1 : (batchLocalFlatEquiv n s seScr addScr).toEmbedding.trans eBP1 =
      (eP1.trans eMidWrap).trans L.equiv.toEmbedding := L.eBP1_eq
  have heBP2 : (batchLocalFlatEquiv n s seScr subScr).toEmbedding.trans eBP2 =
      (eP2.trans eMidWrap).trans L.equiv.toEmbedding := L.eBP2_eq
  have heRO1 : (transcriptFlatEquiv n s).toEmbedding.trans eRO1 =
      (eRO1_s.trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding := L.eRO1_eq
  have heRO2 : (transcriptFlatEquiv n s).toEmbedding.trans eRO2 =
      (eRO2_s.trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding := L.eRO2_eq
  have heDec1 : eDec1 = (((decoderFlatEquiv n s W_dec fitsDec).symm.toEmbedding.trans eD1).trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding :=
    MaskedLayout.eDec1_eq fitsDec _
  have heDec2 : eDec2 = (((decoderFlatEquiv n s W_dec fitsDec).symm.toEmbedding.trans eD2).trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding :=
    MaskedLayout.eDec2_eq fitsDec _
  have heCRT : eCRT = (((quotientFlatEquiv n W_crt fitsCRT).symm.toEmbedding.trans eQ).trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding :=
    MaskedLayout.eCRT_eq fitsCRT _
  have hSwap_eq (φ : Ket (Fin L.totalW)) :
      run pSwap φ = run ((Manuscript.Pair.placeProg outPorts Reversible.swapRegisters).map (Layer.rename L.equiv.toEmbedding)) φ :=
    L.swap_eq pSwap hSwap_act φ
  -- Full stage-by-stage action match `run pRaw = run (pStruct.map L.equiv)`
  have hRaw_eq_struct (ψ : Ket (Fin L.totalW)) :
      run pRaw ψ = run (pStruct.map (Layer.rename L.equiv.toEmbedding)) ψ := by
    have hstep1 : (Manuscript.Pair.placeProg addPorts addProg).map (Layer.rename L.equiv.toEmbedding) =
        pHAdd ++ pAdd.map (Layer.rename eAdd) := by
      simp only [placeProg_eq_rename, addProg, List.map_append, parallel_nil_eq_rename_inl,
        Manuscript.Pair.map_rename_rename, pAdd_s, pHAdd]
      rw [heHAdd_pre, heAdd]; rfl
    have hstep2 : (Manuscript.Pair.placeProg oddPorts pOdd_s).map (Layer.rename L.equiv.toEmbedding) =
        pOdd.map (Layer.rename eOdd) := by
      simp only [placeProg_eq_rename, Manuscript.Pair.map_rename_rename, pOdd_s, heOdd]
    have hstep3 : ((Manuscript.Pair.placeProg spine prepare).map (Layer.rename Function.Embedding.inl)).map (Layer.rename L.equiv.toEmbedding) =
        pHFour ++ pProd.map (Layer.rename ePrepProd) ++ pAdd.map (Layer.rename ePrepAdd) ++ pProd.map (Layer.rename ePrepProd) := by
      simp only [placeProg_eq_rename, prepare, maskRouteStage, pPrep, List.map_append,
        parallel_nil_eq_rename_inl, nil_parallel_eq_rename_inr, Manuscript.Pair.map_rename_rename,
        pProd_s, pAdd_s, pHFour, List.append_assoc]
      rw [heHFour, hePrepProd, hePrepAdd]
      simp only [ePrepWrap, Function.Embedding.trans_assoc]; rfl
    have hstep4 : ((Manuscript.Pair.placeProg spine unmask).map (Layer.rename Function.Embedding.inl)).map (Layer.rename L.equiv.toEmbedding) =
        pProd.map (Layer.rename eUnmProd) ++ pSub.map (Layer.rename eUnmSub) ++ pProd.map (Layer.rename eUnmProd) := by
      simp only [placeProg_eq_rename, unmask, maskRouteStage, pUnmask, List.map_append,
        parallel_nil_eq_rename_inl, Manuscript.Pair.map_rename_rename, pProd_s, pSub_s, List.append_assoc]
      rw [heUnmProd, heUnmSub]
      simp only [eUnmWrap, Function.Embedding.trans_assoc]; rfl
    have hbp1_flat (φ : Ket (Fin L.totalW)) :
        run (pBP1.map (Layer.rename eBP1)) φ = run (pTr1.map (Layer.rename ((eP1.trans eMidWrap).trans L.equiv.toEmbedding))) φ := by
      rw [run_eq_rename eBP1 pBP1 _ hBP1_act φ, Manuscript.Pair.map_rename_rename, heBP1]
    have hbp2_flat (φ : Ket (Fin L.totalW)) :
        run (pBP2.map (Layer.rename eBP2)) φ = run (pTr2.map (Layer.rename ((eP2.trans eMidWrap).trans L.equiv.toEmbedding))) φ := by
      rw [run_eq_rename eBP2 pBP2 _ hBP2_act φ, Manuscript.Pair.map_rename_rename, heBP2]
    have hbp1Inv_flat (φ : Ket (Fin L.totalW)) :
        run (pBP1Inv.map (Layer.rename eBP1)) φ =
          run ((Inverse.compact (pTr1.map (Layer.rename eP1))).map (Layer.rename (eMidWrap.trans L.equiv.toEmbedding))) φ :=
      run_inv_rename_trans _ _ _ _ pBP1 pBP1Inv pTr1 hBP1_act hBP1Inv_act
        (heBP1.trans (Function.Embedding.trans_assoc _ _ _)) φ
    have hbp2Inv_flat (φ : Ket (Fin L.totalW)) :
        run (pBP2Inv.map (Layer.rename eBP2)) φ =
          run ((Inverse.compact (pTr2.map (Layer.rename eP2))).map (Layer.rename (eMidWrap.trans L.equiv.toEmbedding))) φ :=
      run_inv_rename_trans _ _ _ _ pBP2 pBP2Inv pTr2 hBP2_act hBP2Inv_act
        (heBP2.trans (Function.Embedding.trans_assoc _ _ _)) φ
    have hprepInv_flat (φ : Ket (Fin L.totalW)) :
        run (pBP2Inv.map (Layer.rename eBP2) ++ pBP1Inv.map (Layer.rename eBP1)) φ =
          run ((Inverse.compact prep).map (Layer.rename (eMidWrap.trans L.equiv.toEmbedding))) φ := by
      rw [run_append, hbp2Inv_flat, hbp1Inv_flat, ← run_append, ← List.map_append]
      exact run_eq_rename (eMidWrap.trans L.equiv.toEmbedding)
        (Inverse.compact (pTr2.map (Layer.rename eP2)) ++ Inverse.compact (pTr1.map (Layer.rename eP1)))
        (Inverse.compact prep) (fun η => (compact_append_run _ _ η).symm) φ
    have hoddInv_flat (φ : Ket (Fin L.totalW)) :
        run (pOddInv.map (Layer.rename eOdd)) φ =
          run ((Manuscript.Pair.placeProg oddPorts (Inverse.compact pOdd_s)).map (Layer.rename L.equiv.toEmbedding)) φ := by
      rw [placeProg_eq_rename, Manuscript.Pair.map_rename_rename,
        run_eq_rename eOdd pOddInv (Inverse.compact pOdd) hOddInv_act φ,
        heOdd, Function.Embedding.trans_assoc, ← Manuscript.Pair.map_rename_rename]
      have h1 : ∀ η : Ket (Words n), run ((Inverse.compact pOdd).map (Layer.rename (wordsEquiv n).symm.toEmbedding)) η =
          run (Inverse.compact pOdd_s) η := fun η => compact_rename_run _ pOdd η
      exact run_eq_rename (oddPorts.trans L.equiv.toEmbedding) _ _ h1 φ
    have hro1_flat (φ : Ket (Fin L.totalW)) :
        run (pRO.map (Layer.rename eRO1)) φ =
          run ((batchReadout n s).map (Layer.rename ((eRO1_s.trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding))) φ := by
      rw [run_eq_rename eRO1 pRO _ hRO_act φ, Manuscript.Pair.map_rename_rename, heRO1]
    have hro2_flat (φ : Ket (Fin L.totalW)) :
        run (pRO.map (Layer.rename eRO2)) φ =
          run ((batchReadout n s).map (Layer.rename ((eRO2_s.trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding))) φ := by
      rw [run_eq_rename eRO2 pRO _ hRO_act φ, Manuscript.Pair.map_rename_rename, heRO2]
    have hro1Inv_flat (φ : Ket (Fin L.totalW)) :
        run (pROInv.map (Layer.rename eRO1)) φ =
          run ((Inverse.compact (batchReadout n s)).map (Layer.rename ((eRO1_s.trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding))) φ :=
      run_inv_rename_single _ _ _ pRO pROInv (batchReadout n s) hRO_act hROInv_act heRO1 φ
    have hro2Inv_flat (φ : Ket (Fin L.totalW)) :
        run (pROInv.map (Layer.rename eRO2)) φ =
          run ((Inverse.compact (batchReadout n s)).map (Layer.rename ((eRO2_s.trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding))) φ :=
      run_inv_rename_single _ _ _ pRO pROInv (batchReadout n s) hRO_act hROInv_act heRO2 φ
    have hest_run (φ : Ket (Fin L.totalW)) :
        run (est.map (Layer.rename ((Function.Embedding.inl.trans eMidWrap).trans L.equiv.toEmbedding))) φ =
        run (pRO.map (Layer.rename eRO1) ++ (pDec.map (Layer.rename eDec1) ++
          (pRO.map (Layer.rename eRO2) ++ (pDec.map (Layer.rename eDec2) ++
          (pCRT.map (Layer.rename eCRT) ++ (pDec.map (Layer.rename eDec2) ++
          (pROInv.map (Layer.rename eRO2) ++ (pDec.map (Layer.rename eDec1) ++
          pROInv.map (Layer.rename eRO1))))))))) φ := by
      simp only [est, pRO1_s, pRO2_s, pRO1Inv_s, pRO2Inv_s, pDec1_s, pDec2_s, pDec_s, pCRT_s,
        List.map_append, Manuscript.Pair.map_rename_rename, run_append]
      have hd1 : ((decoderFlatEquiv n s W_dec fitsDec).symm.toEmbedding.trans eD1).trans
          ((Function.Embedding.inl.trans eMidWrap).trans L.equiv.toEmbedding) = eDec1 := by
        rw [← Function.Embedding.trans_assoc, ← heDec1]
      have hd2 : ((decoderFlatEquiv n s W_dec fitsDec).symm.toEmbedding.trans eD2).trans
          ((Function.Embedding.inl.trans eMidWrap).trans L.equiv.toEmbedding) = eDec2 := by
        rw [← Function.Embedding.trans_assoc, ← heDec2]
      have hcrt : ((quotientFlatEquiv n W_crt fitsCRT).symm.toEmbedding.trans eQ).trans
          ((Function.Embedding.inl.trans eMidWrap).trans L.equiv.toEmbedding) = eCRT := by
        rw [← Function.Embedding.trans_assoc, ← heCRT]
      have hr1 : eRO1_s.trans ((Function.Embedding.inl.trans eMidWrap).trans L.equiv.toEmbedding) =
          (eRO1_s.trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding :=
        (Function.Embedding.trans_assoc _ _ _).symm
      have hr2 : eRO2_s.trans ((Function.Embedding.inl.trans eMidWrap).trans L.equiv.toEmbedding) =
          (eRO2_s.trans (Function.Embedding.inl.trans eMidWrap)).trans L.equiv.toEmbedding :=
        (Function.Embedding.trans_assoc _ _ _).symm
      rw [hd1, hd2, hcrt, hr1, hr2, ← hro1_flat, ← hro2_flat, ← hro2Inv_flat, ← hro1Inv_flat]
    have hHAdd_post : (Manuscript.Pair.placeProg addWordPorts [Seed.Native.allH n]).map (Layer.rename L.equiv.toEmbedding) = pHAdd := by
      simp only [placeProg_eq_rename, Manuscript.Pair.map_rename_rename, pHAdd, heHAdd]
    -- Unfold `pStruct` and rewrite stage by stage!
    have hmid_assoc :
        ((Function.Embedding.inl.trans Function.Embedding.inl).trans Function.Embedding.inl).trans L.equiv.toEmbedding =
          eMidWrap.trans L.equiv.toEmbedding := by
      ext x; rfl
    have hest_assoc :
        (((Function.Embedding.inl.trans Function.Embedding.inl).trans Function.Embedding.inl).trans
            Function.Embedding.inl).trans L.equiv.toEmbedding =
          (Function.Embedding.inl.trans eMidWrap).trans L.equiv.toEmbedding := by
      ext x; rfl
    dsimp only [pStruct, maskRoutedProgram, maskEstimatorWithFourier, middle]
    simp only [parallel_nil_eq_rename_inl, List.map_append, run_append]
    dsimp only [pRaw]
    rw [hstep1, hstep2, hstep3, hstep4, hHAdd_post, ← hSwap_eq, ← hoddInv_flat]
    simp only [Manuscript.Pair.map_rename_rename, run_append]
    rw [hmid_assoc, hest_assoc, ← hprepInv_flat, hest_run]
    simp only [prep, List.map_append, Manuscript.Pair.map_rename_rename, run_append]
    have hp1_a : eP1.trans (eMidWrap.trans L.equiv.toEmbedding) =
        (eP1.trans eMidWrap).trans L.equiv.toEmbedding :=
      (Function.Embedding.trans_assoc _ _ _).symm
    have hp2_a : eP2.trans (eMidWrap.trans L.equiv.toEmbedding) =
        (eP2.trans eMidWrap).trans L.equiv.toEmbedding :=
      (Function.Embedding.trans_assoc _ _ _).symm
    rw [hp1_a, hp2_a, hbp1_flat, hbp2_flat]
  -- Transport `hM_fwd`/`hM_inv` across `L.equiv` to `pRaw` and then through `MainUniform.compileStep` to `p`!
  have fitsRaw : 2 * n ≤ L.totalW := L.fits_two_mul_n
  have hRaw_fwd := maskedLayout_block_transport L fitsRaw pStruct pRaw hRaw_eq_struct
    (gradient n) (((maskScalar (fourierEstimatorWeight k s) : ℝ) : ℂ) • maskWordFourier n) hM_fwd
  have hRaw_inv_eq (ψ : Ket (Fin L.totalW)) :
      run (Inverse.compact pRaw) ψ =
        run ((Inverse.compact pStruct).map (Layer.rename L.equiv.toEmbedding)) ψ := by
    rw [run_eq_imp_compact_eq pRaw _ hRaw_eq_struct, run_compact_rename]
  have hRaw_inv := maskedLayout_block_transport L fitsRaw (Inverse.compact pStruct) (Inverse.compact pRaw)
    hRaw_inv_eq (gradient n) (((maskScalar (fourierEstimatorWeight k s) : ℝ) : ℂ) • maskWordFourierInverse n) hM_inv
  intro hp_dep
  refine ⟨W, fitsRaw.trans fitsFin, p, hp_read', hp_dep,
    read_width_lt_transducer_deg (emitMaskedCatalyticQFTMain nQ) p hp_read', hM_bd, ?_, ?_⟩
  · exact block_cleanPrefix_preserve fitsRaw fitsFin pRaw p hp_act (gradient n)
      (((maskScalar (fourierEstimatorWeight k s) : ℝ) : ℂ) • maskWordFourier n) hRaw_fwd
  · exact block_cleanPrefix_preserve fitsRaw fitsFin (Inverse.compact pRaw) (Inverse.compact p)
      (inverseCompact_cleanPrefix_of_forward fitsFin pRaw p hp_act) (gradient n)
      (((maskScalar (fourierEstimatorWeight k s) : ℝ) : ℂ) • maskWordFourierInverse n) hRaw_inv

/-! ## Section 4: Uniform Masked Catalytic QFT for ALL `n : ℕ` (Deliverable 1) -/

/-- Exact masked scalar coefficient for word size `n`: `1` for `n < 2`, and
`maskScalar (fourierEstimatorWeight (n - 2) (32 * (2 * n + 5)))` for `n ≥ 2`. -/
noncomputable def maskedQFTCoeff (n : ℕ) : ℝ :=
  if n < 2 then 1 else maskScalar (fourierEstimatorWeight (n - 2) (32 * (2 * n + 5)))

/-- Strict-logspace constant-depth (`≤ H₀`) masked Catalytic QFT emitter for ALL `n : ℕ`. -/
noncomputable def emitMaskedCatalyticQFT (nQ : Query) : Transducer :=
  let n := constQ nQ
  let m0 := emitRangeH (smallQuery 0) (smallQuery 0) (smallQuery 0)
  let m1 := emitRangeH (smallQuery 2) (smallQuery 0) (smallQuery 1)
  let mMain := emitMaskedCatalyticQFTMain nQ
  selectTransducer (chooseEqQ n (smallQuery 0) (smallQuery 1) (smallQuery 0)) m0
    (selectTransducer (chooseEqQ n (smallQuery 1) (smallQuery 1) (smallQuery 0)) m1 mMain)

theorem emitMaskedCatalyticQFT_exact (nQ : Query) (t : Input) {n : ℕ}
    (hn : nQ.eval t 0 = n) :
    ∃ (W : ℕ) (fits : 2 * n ≤ W) (p : Program (Fin W)),
      read ((emitMaskedCatalyticQFT nQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitMaskedCatalyticQFT nQ).lengthQuery.outputDegree ∧
      (1 - 1 / (4 * (2 : ℝ) ^ n) ≤ maskedQFTCoeff n ∧ maskedQFTCoeff n ≤ 1) ∧
      (∀ ψ : Ket (Fin n),
        maskWorkProjection (relabel (wordsWorkOfFlat n W fits).symm
          (run p (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput (gradient n) ψ)))) =
        maskCatalystInput (gradient n) ((maskedQFTCoeff n : ℂ) • maskWordFourier n ψ)) ∧
      (∀ ψ : Ket (Fin n),
        maskWorkProjection (relabel (wordsWorkOfFlat n W fits).symm
          (run (Inverse.compact p) (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput (gradient n) ψ)))) =
        maskCatalystInput (gradient n) ((maskedQFTCoeff n : ℂ) • maskWordFourierInverse n ψ)) := by
  match n with
  | 0 =>
    have hsel : (emitMaskedCatalyticQFT nQ).output t =
        (emitRangeH (smallQuery 0) (smallQuery 0) (smallQuery 0)).output t := by
      unfold emitMaskedCatalyticQFT
      exact selectTransducer_output_ne_zero _ _ _ t (by simp [chooseEqQ_eval, constQ_eval, smallQuery_eval, hn])
    let e0 : Fin 0 ↪ Fin 0 := ⟨fun j => ⟨0 + j.val, by omega⟩, fun a => a.elim0⟩
    have hread0 : read ((emitRangeH (smallQuery 0) (smallQuery 0) (smallQuery 0)).output t).toList =
        some ⟨0, [Seed.Native.allH 0].map (Layer.rename e0)⟩ :=
      emitRangeH_read (smallQuery 0) (smallQuery 0) (smallQuery 0) t
        (smallQuery_eval 0 t 0) (smallQuery_eval 0 t 0) (smallQuery_eval 0 t 0) le_rfl
    rw [← hsel] at hread0
    let p0 := [Seed.Native.allH 0].map (Layer.rename e0)
    have hrun0 (φ : Ket (Fin 0)) : run p0 φ = φ := by
      funext x; dsimp only [p0]; rw [allH_rename_apply]
      simp only [pow_zero, one_mul]
      rw [Finset.sum_eq_single (fun j : Fin 0 => j.elim0)]
      · have harg : (fun q : Fin 0 => if h : ∃ j : Fin 0, e0 j = q then (fun j : Fin 0 => j.elim0) h.choose else x q) = x :=
          funext fun q => q.elim0
        rw [harg]
        simp [Seed.Native.character, Slots.phase]
      · intro a _ ha; exact (ha (funext fun j => j.elim0)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hinv0 (φ : Ket (Fin 0)) : run (Inverse.compact p0) φ = φ := by
      have h1 := hrun0 φ; conv_lhs => rw [← h1]
      exact Inverse.compact_cancel p0 φ
    have hF0 (ψ : Ket (Fin 0)) : maskWordFourier 0 ψ = ψ := mask_word_fourier_zero ψ
    have hFi0 (ψ : Ket (Fin 0)) : maskWordFourierInverse 0 ψ = ψ := by
      have h := mask_word_fourier_inverse_left 0 ψ; rwa [hF0] at h
    refine ⟨0, le_rfl, p0, hread0, by simpa [p0, depth] using Nat.succ_le_of_lt MainUniform.uniformDepthBound_pos,
      read_width_lt_transducer_deg (emitMaskedCatalyticQFT nQ) p0 hread0,
      by simp only [maskedQFTCoeff, show 0 < 2 by decide, ↓reduceIte]; constructor <;> norm_num, ?_, ?_⟩
    · intro ψ; rw [hrun0, hF0]; funext x
      simp only [maskedQFTCoeff, show 0 < 2 by decide, ↓reduceIte, Complex.ofReal_one, one_smul,
        maskWorkProjection, relabel, maskCatalystInput, cleanInput, tensor, LinearMap.coe_mk,
        AddHom.coe_mk, Function.comp_apply]
      have hclean : ∀ w : Fin (0 - 2 * 0), x (.inr w) = false := fun w => w.elim0
      have hclean' : ∀ a : Fin (0 - 2 * 0), x ((wordsWorkOfFlat 0 0 le_rfl).symm (wordsWorkOfFlat 0 0 le_rfl (.inr a))) = false :=
        fun a => a.elim0
      rw [ite_eq_left hclean, ite_eq_left hclean']
      congr 1 <;> (congr 1; funext i; exact i.elim0)
    · intro ψ; rw [hinv0, hFi0]; funext x
      simp only [maskedQFTCoeff, show 0 < 2 by decide, ↓reduceIte, Complex.ofReal_one, one_smul,
        maskWorkProjection, relabel, maskCatalystInput, cleanInput, tensor, LinearMap.coe_mk,
        AddHom.coe_mk, Function.comp_apply]
      have hclean : ∀ w : Fin (0 - 2 * 0), x (.inr w) = false := fun w => w.elim0
      have hclean' : ∀ a : Fin (0 - 2 * 0), x ((wordsWorkOfFlat 0 0 le_rfl).symm (wordsWorkOfFlat 0 0 le_rfl (.inr a))) = false :=
        fun a => a.elim0
      rw [ite_eq_left hclean, ite_eq_left hclean']
      congr 1 <;> (congr 1; funext i; exact i.elim0)
  | 1 =>
    have hsel : (emitMaskedCatalyticQFT nQ).output t =
        (emitRangeH (smallQuery 2) (smallQuery 0) (smallQuery 1)).output t := by
      unfold emitMaskedCatalyticQFT
      rw [selectTransducer_output_eq_zero _ _ _ t (by simp [chooseEqQ_eval, constQ_eval, smallQuery_eval, hn])]
      exact selectTransducer_output_ne_zero _ _ _ t (by simp [chooseEqQ_eval, constQ_eval, smallQuery_eval, hn])
    let e1 : Fin 1 ↪ Fin 2 := ⟨fun j => ⟨0 + j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hread1 : read ((emitRangeH (smallQuery 2) (smallQuery 0) (smallQuery 1)).output t).toList =
        some ⟨2, [Seed.Native.allH 1].map (Layer.rename e1)⟩ :=
      emitRangeH_read (smallQuery 2) (smallQuery 0) (smallQuery 1) t
        (smallQuery_eval 2 t 0) (smallQuery_eval 0 t 0) (smallQuery_eval 1 t 0) (by omega)
    rw [← hsel] at hread1
    let p1 := [Seed.Native.allH 1].map (Layer.rename e1)
    have hrun1 (ψ : Ket (Fin 1)) :
        run p1 (relabel (wordsWorkOfFlat 1 2 le_rfl) (maskCatalystInput (gradient 1) ψ)) =
          relabel (wordsWorkOfFlat 1 2 le_rfl) (maskCatalystInput (gradient 1) (maskWordFourier 1 ψ)) := by
      rw [mask_word_fourier_one]
      have hleft (ψ : Ket (Fin 1)) :
          relabel (wordsWorkOfFlat 1 2 le_rfl) (maskCatalystInput (gradient 1) ψ) =
            relabel ((Equiv.sumAssoc _ _ _).symm.trans (wordsWorkOfFlat 1 2 le_rfl))
              (tensor ψ (tensor (gradient 1) (basis (fun _ : Fin (2 - 2 * 1) => false)))) := by
        funext x; simp [relabel, maskCatalystInput, cleanInput, tensor, basis,
          show (∀ w : Fin (2 - 2 * 1), x (wordsWorkOfFlat 1 2 le_rfl (.inr w)) = false) from fun w => w.elim0]
        rfl
      rw [hleft ψ, hleft (run [Seed.Native.allH 1] ψ)]
      have he1_assoc : e1 = Function.Embedding.inl.trans ((Equiv.sumAssoc _ _ _).symm.trans (wordsWorkOfFlat 1 2 le_rfl)).toEmbedding := by
        ext j; simp only [e1, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Function.Embedding.inl_apply,
          Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inl, wordsWorkOfFlat_inl_inl_val]; omega
      dsimp only [p1]; rw [he1_assoc, rename_left_tensor_run]
    have hselfInv (φ : Ket (Fin 2)) : run p1 (run p1 φ) = φ := by
      have he1_e : e1 = Function.Embedding.inl.trans (finSumFinEquiv (m := 1) (n := 1)).toEmbedding := by
        ext j; fin_cases j; rfl
      have hH_sq (u : Ket (Fin 1)) : run [Seed.Native.allH 1] (run [Seed.Native.allH 1] u) = u := by
        have h := mask_word_fourier_inverse_left 1 u
        have h1 : maskWordFourierInverse 1 = maskWordFourier 1 :=
          LinearMap.ext fun v => by funext x; simp [maskWordFourierInverse, maskWordFourier, wordCharacter, maskedCharacter]
        rw [h1, mask_word_fourier_one, mask_word_fourier_one] at h; exact h
      have hdecomp : φ = ∑ b : Fin 1 → Bool, relabel (finSumFinEquiv (m := 1) (n := 1))
          (tensor (fun a => φ (fun q => if q.val = 0 then a ⟨0, by omega⟩ else b ⟨0, by omega⟩)) (basis b)) := by
        funext x; simp only [Finset.sum_apply, relabel, tensor, basis]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => x ⟨1, by omega⟩)]
        · have hrin : ((x ∘ finSumFinEquiv (m := 1) (n := 1)) ∘ Sum.inr) = fun _ : Fin 1 => x ⟨1, by omega⟩ :=
            funext fun i => by fin_cases i; rfl
          rw [hrin, ite_eq_left rfl, mul_one]
          apply congrArg φ; funext q; fin_cases q <;> rfl
        · intro b _ hb
          have hne : ((x ∘ finSumFinEquiv (m := 1) (n := 1)) ∘ Sum.inr) ≠ b := fun h => hb (by
            funext i; fin_cases i; exact (congrFun h 0).symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      conv_lhs => rw [hdecomp]
      conv_rhs => rw [hdecomp]
      rw [← linearRun_apply, ← linearRun_apply, map_sum, map_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [linearRun_apply, linearRun_apply]; dsimp only [p1]; rw [he1_e, rename_left_tensor_run, rename_left_tensor_run, hH_sq]
    have hinv1 (φ : Ket (Fin 2)) : run (Inverse.compact p1) φ = run p1 φ := by
      have h := congrArg (run (Inverse.compact p1)) (hselfInv φ)
      rwa [Inverse.compact_cancel] at h
    have hFi1 (ψ : Ket (Fin 1)) : maskWordFourierInverse 1 ψ = maskWordFourier 1 ψ := by
      funext x; simp [maskWordFourierInverse, maskWordFourier, wordCharacter, maskedCharacter]
    have hproj_id (ξ : Ket (Words 1 ⊕ Fin (2 - 2 * 1))) : maskWorkProjection ξ = ξ := by
      funext x; simp [maskWorkProjection]
    refine ⟨2, le_rfl, p1, hread1, by simpa [p1, depth] using Nat.succ_le_of_lt MainUniform.uniformDepthBound_pos,
      read_width_lt_transducer_deg (emitMaskedCatalyticQFT nQ) p1 hread1,
      by simp only [maskedQFTCoeff, show 1 < 2 by decide, ↓reduceIte]; constructor <;> norm_num, ?_, ?_⟩
    · intro ψ; rw [hrun1, hproj_id]; funext z; simp [maskedQFTCoeff, relabel, Function.comp_def]
    · intro ψ; rw [hinv1, hrun1, hFi1, hproj_id]; funext z; simp [maskedQFTCoeff, relabel, Function.comp_def]
  | k + 2 =>
    have hsel : (emitMaskedCatalyticQFT nQ).output t = (emitMaskedCatalyticQFTMain nQ).output t := by
      unfold emitMaskedCatalyticQFT
      rw [selectTransducer_output_eq_zero _ _ _ t (by simp [chooseEqQ_eval, constQ_eval, smallQuery_eval, hn])]
      exact selectTransducer_output_eq_zero _ _ _ t (by simp [chooseEqQ_eval, constQ_eval, smallQuery_eval, hn])
    obtain ⟨W, fits, p, hp_read, hp_dep, _, hbd, hfwd, hinv⟩ := emitMaskedCatalyticQFTMain_exact nQ t hn
    rw [← hsel] at hp_read
    have hcoeff : maskedQFTCoeff (k + 2) = maskScalar (fourierEstimatorWeight k (32 * (2 * (k + 2) + 5))) := by
      simp only [maskedQFTCoeff, show ¬ (k + 2 < 2) from Nat.not_lt.mpr (Nat.le_add_left 2 k), ↓reduceIte]; rfl
    rw [← hcoeff] at hbd hfwd hinv
    exact ⟨W, fits, p, hp_read, hp_dep,
      read_width_lt_transducer_deg (emitMaskedCatalyticQFT nQ) p hp_read, hbd, hfwd, hinv⟩

/-- Zero-advice strict-logspace transducer emitting the constant-depth masked Catalytic QFT
circuit for word size `n := t.length`. -/
noncomputable def catalyticQFTMaskedTransducer : Transducer :=
  emitMaskedCatalyticQFT inputLengthQuery

/-- Zero-advice strict-logspace transducer emitting the constant-depth compact inverse of
`catalyticQFTMaskedTransducer` (`MainUniform.compileStep.comp (emitInverseCompact ...)`). -/
noncomputable def catalyticQFTMaskedInvTransducer : Transducer :=
  MainUniform.compileStep.comp (emitInverseCompact catalyticQFTMaskedTransducer)

/-- Strict `O(log N)` workspace bound for BOTH forward and inverse zero-advice masked Catalytic QFT transducers. -/
theorem catalyticQFT_masked_workspace :
    (∃ C_ws, ∀ N, catalyticQFTMaskedTransducer.workspaceBits N ≤ C_ws * Nat.clog 2 (N + 2)) ∧
    (∃ C_ws, ∀ N, catalyticQFTMaskedInvTransducer.workspaceBits N ≤ C_ws * Nat.clog 2 (N + 2)) :=
  ⟨⟨_, catalyticQFTMaskedTransducer.workspaceBits_le⟩, ⟨_, catalyticQFTMaskedInvTransducer.workspaceBits_le⟩⟩

private theorem sigma_wordsWorkEquiv_eq {n W work : ℕ} (hW : 2 * n + work = W)
    (eF : (Words n ⊕ Fin work) ≃ Fin W) (he : ∀ u, (eF u).val = (wordsWorkEquiv n work u).val)
    (pFlat : Program (Fin W)) :
    (⟨2 * n + work, (pFlat.map (Layer.rename eF.symm.toEmbedding)).map
      (Layer.rename (wordsWorkEquiv n work).toEmbedding)⟩ : Σ m, Program (Fin m)) = ⟨W, pFlat⟩ := by
  subst hW
  have heF : eF = wordsWorkEquiv n work := Equiv.ext fun u => Fin.ext (he u)
  subst heF
  congr 1
  simp only [Manuscript.Pair.map_rename_rename]
  have hid : (wordsWorkEquiv n work).symm.toEmbedding.trans (wordsWorkEquiv n work).toEmbedding =
      Function.Embedding.refl _ := by ext j; simp
  rw [hid]
  have hgate : ∀ a : Gate (Fin (2 * n + work)), a.rename (Function.Embedding.refl _) = a := by
    intro a; cases a <;> simp [Gate.rename]
  have hlayer : ∀ l : Layer (Fin (2 * n + work)), l.rename (Function.Embedding.refl _) = l := by
    intro l; cases l; simp [Layer.rename, show Gate.rename (Function.Embedding.refl _) = id from funext hgate]
  rw [show Layer.rename (Function.Embedding.refl _) = id from funext hlayer, List.map_id]

/-- **Deliverable 1 (Zero-Advice Strict-Logspace Constant-Depth Masked Catalytic QFT)**:
On ANY input tape `t : Input` of length `n := t.length` (ZERO advice), the fixed strict-logspace
transducers `catalyticQFTMaskedTransducer` and `catalyticQFTMaskedInvTransducer` emit native circuits
`p` and `pInv` of constant depth `≤ MainUniform.uniformDepthBound` and polynomial width
`≤ C * (n + 4)^E` implementing forward `(p_coeff : ℂ) • maskWordFourier n` and inverse
`(p_coeff : ℂ) • maskWordFourierInverse n` block encodings on `(data, gradient n)` with
`1 - 1 / (4 * 2^n) ≤ p_coeff ≤ 1`. -/
theorem catalyticQFT_masked_uniform :
    ∃ (C E C_ws : ℕ),
      (∀ N, catalyticQFTMaskedTransducer.workspaceBits N ≤ C_ws * Nat.clog 2 (N + 2)) ∧
      (∀ N, catalyticQFTMaskedInvTransducer.workspaceBits N ≤ C_ws * Nat.clog 2 (N + 2)) ∧
      ∀ (t : Input),
        let n := t.length
        ∃ (work workInv : ℕ) (p : Program (Words n ⊕ Fin work)) (pInv : Program (Words n ⊕ Fin workInv))
          (p_coeff : ℝ),
          read (catalyticQFTMaskedTransducer.output t).toList =
            some ⟨2 * n + work, p.map (Layer.rename (wordsWorkEquiv n work).toEmbedding)⟩ ∧
          read (catalyticQFTMaskedInvTransducer.output t).toList =
            some ⟨2 * n + workInv, pInv.map (Layer.rename (wordsWorkEquiv n workInv).toEmbedding)⟩ ∧
          depth p ≤ MainUniform.uniformDepthBound ∧
          depth pInv ≤ MainUniform.uniformDepthBound ∧
          2 * n + work ≤ C * (n + 4) ^ E ∧
          2 * n + workInv ≤ C * (n + 4) ^ E ∧
          (1 - 1 / (4 * (2 : ℝ) ^ n) ≤ p_coeff ∧ p_coeff ≤ 1) ∧
          (∀ ψ : Ket (Fin n),
            maskWorkProjection (run p (maskCatalystInput (gradient n) ψ)) =
              maskCatalystInput (gradient n) ((p_coeff : ℂ) • maskWordFourier n ψ)) ∧
          (∀ ψ : Ket (Fin n),
            maskWorkProjection (run pInv (maskCatalystInput (gradient n) ψ)) =
              maskCatalystInput (gradient n) ((p_coeff : ℂ) • maskWordFourierInverse n ψ)) := by
  obtain ⟨C1, hws1⟩ := catalyticQFT_masked_workspace.1
  obtain ⟨C2, hws2⟩ := catalyticQFT_masked_workspace.2
  let D := max catalyticQFTMaskedTransducer.lengthQuery.outputDegree
    catalyticQFTMaskedInvTransducer.lengthQuery.outputDegree
  refine ⟨1, D, max C1 C2,
    fun N => (hws1 N).trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
    fun N => (hws2 N).trans (Nat.mul_le_mul_right _ (le_max_right _ _)), fun t => ?_⟩
  let n := t.length
  have hn : inputLengthQuery.eval t 0 = n := inputLengthQuery_eval t 0
  obtain ⟨W, fits, pFlat, hp_read, hp_dep, hW_lt, hbd, hfwd, hinv⟩ :=
    emitMaskedCatalyticQFT_exact inputLengthQuery t hn
  -- Emit `pInvFlat` via `catalyticQFTMaskedInvTransducer`
  obtain ⟨pRawInv, hRawInv_read, hRawInv_dep, hRawInv_act⟩ :=
    emitInverseCompact_read catalyticQFTMaskedTransducer t pFlat hp_read
  have hRawInv_cap : depth pRawInv ≤ MainUniform.stepDepthCap := by
    have hd : depth pRawInv ≤ 4 * H₀ := by rw [hRawInv_dep]; exact Nat.mul_le_mul_left 4 hp_dep
    generalize hH : H₀ = H at hd
    exact le_stepDepthCap_of_linear (h := H) (by clear * - hd; omega) hH.symm
  obtain ⟨WInv, fitsInv, pInvFlat, hpInv_read, hpInv_dep, _, hpInv_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRawInv hRawInv_read hRawInv_cap
  have hpInv_read' : read (catalyticQFTMaskedInvTransducer.output t).toList = some ⟨WInv, pInvFlat⟩ := by
    rw [catalyticQFTMaskedInvTransducer, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hpInv_read
  have hWInv_lt : WInv < (n + 2) ^ catalyticQFTMaskedInvTransducer.lengthQuery.outputDegree :=
    read_width_lt_transducer_deg catalyticQFTMaskedInvTransducer pInvFlat hpInv_read'
  have hInv_blk : ∀ ψ : Ket (Fin n),
      maskWorkProjection (relabel (wordsWorkOfFlat n WInv (fits.trans fitsInv)).symm
        (run pInvFlat (relabel (wordsWorkOfFlat n WInv (fits.trans fitsInv)) (maskCatalystInput (gradient n) ψ)))) =
      maskCatalystInput (gradient n) ((maskedQFTCoeff n : ℂ) • maskWordFourierInverse n ψ) := by
    refine block_cleanPrefix_preserve fits fitsInv pRawInv pInvFlat hpInv_act (gradient n)
      ((maskedQFTCoeff n : ℂ) • maskWordFourierInverse n) ?_
    intro ψ; rw [hRawInv_act]; exact hinv ψ
  -- Re-index `Fin W` and `Fin WInv` to `Words n ⊕ Fin (W - 2*n)` and `Words n ⊕ Fin (WInv - 2*n)`
  let work := W - 2 * n
  let workInv := WInv - 2 * n
  have hW_eq : 2 * n + work = W := Nat.add_sub_of_le fits
  have hWInv_eq : 2 * n + workInv = WInv := Nat.add_sub_of_le (fits.trans fitsInv)
  let eF := wordsWorkOfFlat n W fits
  let eFInv := wordsWorkOfFlat n WInv (fits.trans fitsInv)
  let p : Program (Words n ⊕ Fin work) := pFlat.map (Layer.rename eF.symm.toEmbedding)
  let pInv : Program (Words n ⊕ Fin workInv) := pInvFlat.map (Layer.rename eFInv.symm.toEmbedding)
  have hp_sig := sigma_wordsWorkEquiv_eq hW_eq eF
    (fun u => by rcases u with (i | i) | w
                 · exact (wordsWorkOfFlat_inl_inl_val n W fits i).trans (wordsWorkEquiv_inl_inl_val n work i).symm
                 · exact (wordsWorkOfFlat_inl_inr_val n W fits i).trans (wordsWorkEquiv_inl_inr_val n work i).symm
                 · exact (wordsWorkOfFlat_inr_val n W fits w).trans (wordsWorkEquiv_inr_val n work w).symm) pFlat
  have hpInv_sig := sigma_wordsWorkEquiv_eq hWInv_eq eFInv
    (fun u => by rcases u with (i | i) | w
                 · exact (wordsWorkOfFlat_inl_inl_val n WInv (fits.trans fitsInv) i).trans (wordsWorkEquiv_inl_inl_val n workInv i).symm
                 · exact (wordsWorkOfFlat_inl_inr_val n WInv (fits.trans fitsInv) i).trans (wordsWorkEquiv_inl_inr_val n workInv i).symm
                 · exact (wordsWorkOfFlat_inr_val n WInv (fits.trans fitsInv) w).trans (wordsWorkEquiv_inr_val n workInv w).symm) pInvFlat
  refine ⟨work, workInv, p, pInv, maskedQFTCoeff n,
    by rw [hp_sig]; exact hp_read, by rw [hpInv_sig]; exact hpInv_read',
    by simpa [p, depth] using hp_dep, by simpa [pInv, depth] using hpInv_dep,
    by
      rw [hW_eq]
      calc W ≤ (n + 2) ^ catalyticQFTMaskedTransducer.lengthQuery.outputDegree := hW_lt.le
        _ ≤ (n + 4) ^ D := (Nat.pow_le_pow_left (Nat.add_le_add_left (show 2 ≤ 4 by decide) n) _).trans
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
        _ = 1 * (n + 4) ^ D := (Nat.one_mul _).symm,
    by
      rw [hWInv_eq]
      calc WInv ≤ (n + 2) ^ catalyticQFTMaskedInvTransducer.lengthQuery.outputDegree := hWInv_lt.le
        _ ≤ (n + 4) ^ D := (Nat.pow_le_pow_left (Nat.add_le_add_left (show 2 ≤ 4 by decide) n) _).trans
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
        _ = 1 * (n + 4) ^ D := (Nat.one_mul _).symm,
    hbd, ?_, ?_⟩
  · intro ψ
    have hrun : run p (maskCatalystInput (gradient n) ψ) =
        relabel eF.symm (run pFlat (relabel eF (maskCatalystInput (gradient n) ψ))) := by
      dsimp only [p]; rw [rename_equiv_run]; rfl
    rw [hrun]; exact hfwd ψ
  · intro ψ
    have hrun : run pInv (maskCatalystInput (gradient n) ψ) =
        relabel eFInv.symm (run pInvFlat (relabel eFInv (maskCatalystInput (gradient n) ψ))) := by
      dsimp only [pInv]; rw [rename_equiv_run]; rfl
    rw [hrun]; exact hInv_blk ψ

end DepthReduction.Uniform.CatalyticQFTUniform
