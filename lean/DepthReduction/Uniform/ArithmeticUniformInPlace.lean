module

public import DepthReduction.Uniform.ArithmeticUniformCosetSeed
public import DepthReduction.Uniform.ArithmeticUniformModPow2Bank

/-! # In-place modular adders/subtractors and site-parametric `mod 2^(k_s+1)` bank emitters -/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- In-place modular `2^w` adder `|d, tgt⟩ ↦ |d, (tgt + d) mod 2^w⟩` from an XOR adder `addM`
(`2 * depth + 11`, width = `W_add`, zero extra wires beyond `addM`). -/
@[no_expose] def emitInPlaceAdderFromAdder (wQ : Query) (addM : Transducer) : Transducer :=
  let w := constQ wQ
  let W := constQ (declaredCircuitWidth addM)
  let maskTmp (g : Query) : Query :=
    chooseLtQ g (mulQ (smallQuery 2) w) (smallQuery 0)
      (chooseLtQ g (mulQ (smallQuery 3) w) (smallQuery 1) (smallQuery 0))
  let maskTgtTmp (g : Query) : Query :=
    chooseLtQ g w (smallQuery 0)
      (chooseLtQ g (mulQ (smallQuery 3) w) (smallQuery 1) (smallQuery 0))
  let permSub (q : Query) : Query :=
    clampWireQ W (fun q' =>
      chooseLtQ q' w (addQ (mulQ (smallQuery 2) w) q')
        (chooseLtQ q' (mulQ (smallQuery 2) w) (subQ q' w)
          (chooseLtQ q' (mulQ (smallQuery 3) w) (subQ q' w) q'))) q
  let routedAdd := routeCircuit addM W permSub
  let subStep := serialGen (emitMaskX W maskTmp) (serialGen routedAdd (emitMaskX W maskTgtTmp))
  let swapStep := emitSwapBank W w (fun j => addQ w j) (fun j => addQ (mulQ (smallQuery 2) w) j)
    (fun _ => smallQuery 1)
  serialGen addM (serialGen subStep swapStep)

theorem emitInPlaceAdderFromAdder_read (wQ : Query) (addM : Transducer) (t : Input)
    {w W_add : ℕ} (fits3 : 3 * w ≤ W_add) (pAdd : Program (Fin W_add))
    (hw : wQ.eval t 0 = w)
    (hAdd_read : read (addM.output t).toList = some ⟨W_add, pAdd⟩)
    (hAdd_act : ∀ φ : Ket (Fin (3 * w)),
      run pAdd (cleanPrefix fits3 φ) = cleanPrefix fits3 (φ ∘ adderWord w)) :
    let fits2 : 2 * w ≤ W_add := by omega
    ∃ p : Program (Fin W_add),
      read ((emitInPlaceAdderFromAdder wQ addM).output t).toList = some ⟨W_add, p⟩ ∧
      depth p = 2 * depth pAdd + 11 ∧
      ((emitInPlaceAdderFromAdder wQ addM).output t).length ≤
        (addM.output t).length +
        (W_add + 2 + (addM.output t).length * (W_add + (addM.output t).length + 1)) +
        8 * (W_add + 4 + W_add * (W_add + 8)) +
        3 * (W_add + 4 + w * (2 * W_add + 8)) ∧
      ∀ φ : Ket (Fin (2 * w)),
        run p (cleanPrefix fits2 φ) = cleanPrefix fits2 (φ ∘ inPlaceAddInv w) := by
  intro fits2
  obtain ⟨cl, hbytes, _⟩ := decodedWidthSource addM t pAdd hAdd_read
  have hW : (declaredCircuitWidth addM).eval t 0 = W_add :=
    declaredCircuitWidth_coded addM t ⟨W_add, cl⟩ hbytes 0
  let w_Q := constQ wQ
  let W_Q := constQ (declaredCircuitWidth addM)
  let maskTmp (g : Query) : Query :=
    chooseLtQ g (mulQ (smallQuery 2) w_Q) (smallQuery 0)
      (chooseLtQ g (mulQ (smallQuery 3) w_Q) (smallQuery 1) (smallQuery 0))
  let maskTgtTmp (g : Query) : Query :=
    chooseLtQ g w_Q (smallQuery 0)
      (chooseLtQ g (mulQ (smallQuery 3) w_Q) (smallQuery 1) (smallQuery 0))
  let permSub (q : Query) : Query :=
    clampWireQ W_Q (fun q' =>
      chooseLtQ q' w_Q (addQ (mulQ (smallQuery 2) w_Q) q')
        (chooseLtQ q' (mulQ (smallQuery 2) w_Q) (subQ q' w_Q)
          (chooseLtQ q' (mulQ (smallQuery 3) w_Q) (subQ q' w_Q) q'))) q
  have hWconst (i : ℕ) : W_Q.eval t i = W_add := by
    rw [show W_Q = constQ (declaredCircuitWidth addM) from rfl, constQ_eval, hW]
  let rawSub (j : ℕ) : ℕ :=
    if j < w then 2 * w + j
    else if j < 2 * w then j - w
    else if j < 3 * w then j - w
    else j
  let addrSub (j : ℕ) : ℕ := if rawSub j < W_add then rawSub j else 0
  let eSub : Fin W_add ↪ Fin W_add :=
    ⟨fun j => ⟨rawSub j.val, by
        unfold rawSub; split <;> [omega; split <;> [omega; split <;> omega]]⟩,
     by
      intro a b hab
      have h := congrArg Fin.val hab
      dsimp [rawSub] at h
      by_cases ha1 : a.val < w <;> by_cases ha2 : a.val < 2 * w <;> by_cases ha3 : a.val < 3 * w <;>
        by_cases hb1 : b.val < w <;> by_cases hb2 : b.val < 2 * w <;> by_cases hb3 : b.val < 3 * w <;>
        simp only [ha1, ha2, ha3, hb1, hb2, hb3, ite_true, ite_false] at h <;>
        exact Fin.ext (by omega)⟩
  obtain ⟨hRouted_read, hRouted_len⟩ := routeCircuit_read_of_read addM
    W_Q permSub t addrSub pAdd eSub hAdd_read hWconst
    (fun q i => by
      simp [permSub, w_Q, W_Q, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, constQ_eval,
        smallQuery_eval, hw, hW, addrSub, rawSub])
    (fun j => by
      have hlt : rawSub j.val < W_add := (eSub j).isLt
      simp [addrSub, hlt, eSub])
    (fun j => by unfold addrSub; split <;> omega)
  let mTmp (q : Fin W_add) : Bool := decide (2 * w ≤ q.val ∧ q.val < 3 * w)
  let mTgtTmp (q : Fin W_add) : Bool := decide (w ≤ q.val ∧ q.val < 3 * w)
  obtain ⟨pTmp, hpTmp_read, hpTmp_dep, hpTmp_len, hpTmp_act⟩ :=
    emitMaskX_read W_Q maskTmp t mTmp (hWconst 0)
      (fun gQ i _ => by
        simp only [maskTmp, w_Q, chooseLtQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hw, mTmp]
        by_cases h1 : gQ.eval t i < 2 * w
        · simp [h1, show ¬ (2 * w ≤ gQ.eval t i ∧ gQ.eval t i < 3 * w) by omega]
        · by_cases h2 : gQ.eval t i < 3 * w
          · simp [h1, h2, show 2 * w ≤ gQ.eval t i by omega]
          · simp [h1, h2])
  obtain ⟨pTgtTmp, hpTgtTmp_read, hpTgtTmp_dep, hpTgtTmp_len, hpTgtTmp_act⟩ :=
    emitMaskX_read W_Q maskTgtTmp t mTgtTmp (hWconst 0)
      (fun gQ i _ => by
        simp only [maskTgtTmp, w_Q, chooseLtQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hw, mTgtTmp]
        by_cases h1 : gQ.eval t i < w
        · simp [h1, show ¬ (w ≤ gQ.eval t i ∧ gQ.eval t i < 3 * w) by omega]
        · by_cases h2 : gQ.eval t i < 3 * w
          · simp [h1, h2, show w ≤ gQ.eval t i by omega]
          · simp [h1, h2])
  obtain ⟨pSwap, hpSwap_read, hpSwap_dep, hpSwap_len, hpSwap_act⟩ :=
    emitSwapBank_read W_Q w_Q
      (fun j => addQ w_Q j) (fun j => addQ (mulQ (smallQuery 2) w_Q) j)
      (fun _ => smallQuery 1) t (fun j => w + j) (fun j => 2 * w + j) (fun _ => true)
      (hWconst 0) (by rw [show w_Q = constQ wQ from rfl, constQ_eval, hw])
      (fun gQ i _ => by simp [w_Q, addQ_eval, constQ_eval, hw])
      (fun gQ i _ => by simp [w_Q, addQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hw])
      (fun _ _ _ => smallQuery_eval 1 t _)
      (fun j hj => by omega) (fun j hj => by omega) (fun j hj => by omega)
      (fun j₁ j₂ h1 h2 hne => by omega)
  let pSub : Program (Fin W_add) := pTmp ++ (pAdd.map (Layer.rename eSub) ++ pTgtTmp)
  let p : Program (Fin W_add) := pAdd ++ (pSub ++ pSwap)
  have hpSub_read : read ((serialGen (emitMaskX W_Q maskTmp) (serialGen (routeCircuit addM W_Q permSub) (emitMaskX W_Q maskTgtTmp))).output t).toList =
      some ⟨W_add, pSub⟩ :=
    serialGen_read _ _ t W_add _ _ hpTmp_read (serialGen_read _ _ t W_add _ _ hRouted_read hpTgtTmp_read)
  have hp_read : read ((emitInPlaceAdderFromAdder wQ addM).output t).toList = some ⟨W_add, p⟩ :=
    serialGen_read _ _ t W_add _ _ hAdd_read (serialGen_read _ _ t W_add _ _ hpSub_read hpSwap_read)
  have hp_dep : depth p = 2 * depth pAdd + 11 := by
    simp only [p, pSub, depth, List.length_append, List.length_map]
    have d1 : pTmp.length = 4 := hpTmp_dep
    have d2 : pTgtTmp.length = 4 := hpTgtTmp_dep
    have d3 : pSwap.length = 3 := hpSwap_dep
    omega
  have hp_len : ((emitInPlaceAdderFromAdder wQ addM).output t).length ≤
      (addM.output t).length +
      (W_add + 2 + (addM.output t).length * (W_add + (addM.output t).length + 1)) +
      8 * (W_add + 4 + W_add * (W_add + 8)) +
      3 * (W_add + 4 + w * (2 * W_add + 8)) := by
    have h1 := serialGen_bits_length_le _ _ t _ _ hRouted_read hpTgtTmp_read
    have h2 := serialGen_bits_length_le _ _ t _ _ hpTmp_read
      (serialGen_read _ _ t W_add _ _ hRouted_read hpTgtTmp_read)
    have h3 := serialGen_bits_length_le _ _ t _ _ hpSub_read hpSwap_read
    have h4 := serialGen_bits_length_le _ _ t _ _ hAdd_read
      (serialGen_read _ _ t W_add _ _ hpSub_read hpSwap_read)
    have hchain : ((emitInPlaceAdderFromAdder wQ addM).output t).length ≤
        (addM.output t).length +
        ((((emitMaskX W_Q maskTmp).output t).length +
          (((routeCircuit addM W_Q permSub).output t).length + ((emitMaskX W_Q maskTgtTmp).output t).length)) +
         ((emitSwapBank W_Q w_Q (fun j => addQ w_Q j) (fun j => addQ (mulQ (smallQuery 2) w_Q) j)
             (fun _ => smallQuery 1)).output t).length) :=
      h4.trans (Nat.add_le_add_left (h3.trans (Nat.add_le_add_right (h2.trans (Nat.add_le_add_left h1 _)) _)) _)
    omega
  refine ⟨p, hp_read, hp_dep, hp_len, fun φ => ?_⟩
  clear hp_len hp_dep hp_read hpSub_read hpSwap_len hpSwap_dep hpSwap_read
    hpTgtTmp_len hpTgtTmp_dep hpTgtTmp_read hpTmp_len hpTmp_dep hpTmp_read
    hRouted_len hRouted_read hWconst permSub maskTgtTmp maskTmp W_Q w_Q
  let φ3 : Ket (Fin (3 * w)) := cleanPrefix (by omega : 2 * w ≤ 3 * w) φ
  have hcp_eq : cleanPrefix fits2 φ = cleanPrefix fits3 φ3 :=
    (cleanPrefix_trans (by omega : 2 * w ≤ 3 * w) fits3 φ).symm
  have hclean3 (ξ : Ket (Fin (3 * w))) :
      ∀ x : Fin W_add → Bool, (∃ j : Fin W_add, 3 * w ≤ j.val ∧ x (eSub j) = true) →
        cleanPrefix fits3 ξ x = 0 := by
    intro x ⟨j, hj, hxt⟩
    have hej : eSub j = j := Fin.ext (by simp [eSub, rawSub, show ¬ (j.val < w) by omega,
      show ¬ (j.val < 2 * w) by omega, show ¬ (j.val < 3 * w) by omega])
    rw [hej] at hxt
    have hnot : ¬ ∀ a : Fin (W_add - 3 * w), x (writePrefixLayout (3 * w) W_add fits3 (.inr a)) = false := by
      intro hall
      have := (writePrefixClean_iff fits3 x).mp hall j hj
      rw [hxt] at this; cases this
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, ite_eq_right hnot]
  have hstep1 : run pAdd (cleanPrefix fits3 φ3) = cleanPrefix fits3 (φ3 ∘ adderWord w) := hAdd_act φ3
  let fTmp (x : Fin (3 * w) → Bool) : Fin (3 * w) → Bool := fun q => if 2 * w ≤ q.val then !(x q) else x q
  let fTgtTmp (x : Fin (3 * w) → Bool) : Fin (3 * w) → Bool := fun q => if w ≤ q.val then !(x q) else x q
  let fRotAdd (x : Fin (3 * w) → Bool) : Fin (3 * w) → Bool :=
    fun q =>
      if w ≤ q.val ∧ q.val < 2 * w then
        xor (x q) ((wordVal (wordC x) + wordVal (wordA x)).testBit (q.val - w))
      else x q
  let fSwap (x : Fin (3 * w) → Bool) : Fin (3 * w) → Bool :=
    fun q =>
      if h1 : w ≤ q.val ∧ q.val < 2 * w then x ⟨q.val + w, by omega⟩
      else if h2 : 2 * w ≤ q.val then x ⟨q.val - w, by omega⟩
      else x q
  have hlift (gW : (Fin W_add → Bool) → (Fin W_add → Bool)) (g3 : (Fin (3 * w) → Bool) → (Fin (3 * w) → Bool))
      (hhi : ∀ (x : Fin W_add → Bool) (q : Fin W_add), 3 * w ≤ q.val → gW x q = x q)
      (hlo : ∀ (x : Fin W_add → Bool) (i : Fin (3 * w)),
        gW x ⟨i.val, i.isLt.trans_le fits3⟩ = g3 (fun j => x ⟨j.val, j.isLt.trans_le fits3⟩) i)
      (ξ : Ket (Fin (3 * w))) :
      cleanPrefix fits3 ξ ∘ gW = cleanPrefix fits3 (ξ ∘ g3) := by
    funext x
    have hc_iff :
        (∀ a : Fin (W_add - 3 * w), gW x (writePrefixLayout (3 * w) W_add fits3 (.inr a)) = false) ↔
        (∀ a : Fin (W_add - 3 * w), x (writePrefixLayout (3 * w) W_add fits3 (.inr a)) = false) := by
      rw [writePrefixClean_iff, writePrefixClean_iff]
      constructor <;> intro h q hq <;> [rw [← hhi x q hq]; rw [hhi x q hq]] <;> exact h q hq
    simp only [Function.comp_apply, cleanPrefix, relabel, cleanInput]
    by_cases hc : ∀ a : Fin (W_add - 3 * w), x (writePrefixLayout (3 * w) W_add fits3 (.inr a)) = false
    · rw [ite_eq_left (hc_iff.mpr hc), ite_eq_left hc]
      exact congrArg ξ (funext fun i => by
        have hi : writePrefixLayout (3 * w) W_add fits3 (.inl i) = ⟨i.val, i.isLt.trans_le fits3⟩ :=
          Fin.ext (writePrefixLayout_left_val (3 * w) W_add fits3 i)
        simp only [Function.comp_apply, hi]
        exact hlo x i)
    · rw [ite_eq_right (fun h => hc (hc_iff.mp h)), ite_eq_right hc]
  have hstep2 : run pTmp (cleanPrefix fits3 (φ3 ∘ adderWord w)) =
      cleanPrefix fits3 ((φ3 ∘ adderWord w) ∘ fTmp) := by
    rw [hpTmp_act]
    exact hlift _ _ (fun x q hq => by simp [maskFlipWord, mTmp, show ¬ (q.val < 3 * w) by omega])
      (fun x i => by by_cases h : 2 * w ≤ i.val <;> simp [maskFlipWord, mTmp, fTmp, h, i.isLt]) _
  have hstep3 : run (pAdd.map (Layer.rename eSub)) (cleanPrefix fits3 ((φ3 ∘ adderWord w) ∘ fTmp)) =
      cleanPrefix fits3 (((φ3 ∘ adderWord w) ∘ fTmp) ∘ fRotAdd) := by
    rw [placed_cleanPrefix_perm fits3 eSub pAdd (adderWord w) hAdd_act _ (hclean3 _)]
    refine hlift _ _ (fun x q hq => ?_) (fun x i => ?_) _
    · have heq : eSub q = q := Fin.ext (by simp [eSub, rawSub, show ¬ (q.val < w) by omega,
        show ¬ (q.val < 2 * w) by omega, show ¬ (q.val < 3 * w) by omega])
      rw [← heq, placedInvolutive_at_scratch fits3 eSub (adderWord w) x q hq]
    · by_cases hi1 : i.val < w
      · have he : eSub ⟨w + i.val, by omega⟩ = ⟨i.val, i.isLt.trans_le fits3⟩ :=
          Fin.ext (by simp [eSub, rawSub, show ¬ (w + i.val < w) by omega, show w + i.val < 2 * w by omega])
        rw [← he, placedInvolutive_at_data fits3 eSub (adderWord w) x ⟨w + i.val, by omega⟩]
        simp [adderWord, fRotAdd, show ¬ (w ≤ i.val) by omega, show ¬ (2 * w ≤ w + i.val) by omega, he]
      · by_cases hi2 : i.val < 2 * w
        · have he : eSub ⟨w + i.val, by omega⟩ = ⟨i.val, i.isLt.trans_le fits3⟩ :=
            Fin.ext (by simp [eSub, rawSub, show ¬ (w + i.val < w) by omega,
              show ¬ (w + i.val < 2 * w) by omega, show w + i.val < 3 * w by omega])
          rw [← he, placedInvolutive_at_data fits3 eSub (adderWord w) x ⟨w + i.val, by omega⟩]
          have hA_eq : wordA (fun j : Fin (3 * w) => x (eSub ⟨j.val, j.isLt.trans_le fits3⟩)) =
              wordC (fun j : Fin (3 * w) => x ⟨j.val, j.isLt.trans_le fits3⟩) := by
            funext r; apply congrArg x; apply Fin.ext; simp [eSub, rawSub, r.isLt]
          have hB_eq : wordB (fun j : Fin (3 * w) => x (eSub ⟨j.val, j.isLt.trans_le fits3⟩)) =
              wordA (fun j : Fin (3 * w) => x ⟨j.val, j.isLt.trans_le fits3⟩) := by
            funext r; apply congrArg x; apply Fin.ext
            simp [eSub, rawSub, show ¬ (w + r.val < w) by omega, show w + r.val < 2 * w by omega]
          simp only [adderWord, fRotAdd, show 2 * w ≤ w + i.val by omega, show w ≤ i.val ∧ i.val < 2 * w by omega,
            and_self, ↓reduceIte, hA_eq, hB_eq, he, show w + i.val - 2 * w = i.val - w by omega]
        · have he : eSub ⟨i.val - 2 * w, by omega⟩ = ⟨i.val, i.isLt.trans_le fits3⟩ :=
            Fin.ext (by simp [eSub, rawSub, show i.val - 2 * w < w by omega]; omega)
          rw [← he, placedInvolutive_at_data fits3 eSub (adderWord w) x ⟨i.val - 2 * w, by omega⟩]
          simp [adderWord, fRotAdd, show ¬ (2 * w ≤ i.val - 2 * w) by omega, show ¬ (i.val < 2 * w) by omega, he]
  have hstep4 : run pTgtTmp (cleanPrefix fits3 (((φ3 ∘ adderWord w) ∘ fTmp) ∘ fRotAdd)) =
      cleanPrefix fits3 ((((φ3 ∘ adderWord w) ∘ fTmp) ∘ fRotAdd) ∘ fTgtTmp) := by
    rw [hpTgtTmp_act]
    exact hlift _ _ (fun x q hq => by simp [maskFlipWord, mTgtTmp, show ¬ (q.val < 3 * w) by omega])
      (fun x i => by by_cases h : w ≤ i.val <;> simp [maskFlipWord, mTgtTmp, fTgtTmp, h, i.isLt]) _
  have hstep5 : run pSwap (cleanPrefix fits3 ((((φ3 ∘ adderWord w) ∘ fTmp) ∘ fRotAdd) ∘ fTgtTmp)) =
      cleanPrefix fits3 (((((φ3 ∘ adderWord w) ∘ fTmp) ∘ fRotAdd) ∘ fTgtTmp) ∘ fSwap) := by
    rw [hpSwap_act]
    refine hlift _ _ (fun x q hq => ?_) (fun x i => ?_) _
    · have h1 : ¬ ∃ j : Fin w, true = true ∧ w + j.val = q.val := fun ⟨j, _, heq⟩ => by omega
      have h2 : ¬ ∃ j : Fin w, true = true ∧ 2 * w + j.val = q.val := fun ⟨j, _, heq⟩ => by omega
      rw [dite_eq_right h1, dite_eq_right h2]
    · by_cases hi1 : i.val < w
      · have h1 : ¬ ∃ j : Fin w, true = true ∧ w + j.val = i.val := fun ⟨j, _, heq⟩ => by omega
        have h2 : ¬ ∃ j : Fin w, true = true ∧ 2 * w + j.val = i.val := fun ⟨j, _, heq⟩ => by omega
        rw [dite_eq_right h1, dite_eq_right h2]
        dsimp only [fSwap]
        rw [dite_eq_right (show ¬ (w ≤ i.val ∧ i.val < 2 * w) by omega),
          dite_eq_right (show ¬ (2 * w ≤ i.val) by omega)]
      · by_cases hi2 : i.val < 2 * w
        · have h1 : ∃ j : Fin w, true = true ∧ w + j.val = i.val := ⟨⟨i.val - w, by omega⟩, rfl, by dsimp; omega⟩
          rw [dite_eq_left h1]
          have hch : h1.choose.val = i.val - w := by have := h1.choose_spec.2; omega
          dsimp only [fSwap]
          rw [dite_eq_left (show w ≤ i.val ∧ i.val < 2 * w by omega)]
          exact congrArg x (Fin.ext (by dsimp; omega))
        · have h1 : ¬ ∃ j : Fin w, true = true ∧ w + j.val = i.val := fun ⟨j, _, heq⟩ => by omega
          have h2 : ∃ j : Fin w, true = true ∧ 2 * w + j.val = i.val := ⟨⟨i.val - 2 * w, by omega⟩, rfl, by dsimp; omega⟩
          rw [dite_eq_right h1, dite_eq_left h2]
          have hch : h2.choose.val = i.val - 2 * w := by have := h2.choose_spec.2; omega
          dsimp only [fSwap]
          rw [dite_eq_right (show ¬ (w ≤ i.val ∧ i.val < 2 * w) by omega),
            dite_eq_left (show 2 * w ≤ i.val by omega)]
          exact congrArg x (Fin.ext (by dsimp; omega))
  rw [hcp_eq]
  simp only [p, pSub, run_append, hstep1, hstep2, hstep3, hstep4, hstep5]
  rw [← cleanPrefix_trans (by omega : 2 * w ≤ 3 * w) fits3 (φ ∘ inPlaceAddInv w)]
  congr 1
  clear hstep5 hstep4 hstep3 hstep2 hstep1 hlift hclean3 hcp_eq p pSub
    hpSwap_act pSwap hpTgtTmp_act pTgtTmp hpTmp_act pTmp mTgtTmp mTmp eSub addrSub rawSub
    hAdd_act
  funext x
  let x1 := fSwap x
  let x2 := fTgtTmp x1
  let x3 := fRotAdd x2
  let x4 := fTmp x3
  let x5 := adderWord w x4
  have hA4 : wordA x4 = wordA x := by
    funext j
    change fTmp (fRotAdd (fTgtTmp (fSwap x))) ⟨j.val, by omega⟩ = x ⟨j.val, by omega⟩
    dsimp only [fTmp, fRotAdd, fTgtTmp, fSwap]
    rw [ite_eq_right (show ¬ (2 * w ≤ j.val) by omega),
      ite_eq_right (show ¬ (w ≤ j.val ∧ j.val < 2 * w) by omega),
      ite_eq_right (show ¬ (w ≤ j.val) by omega),
      dite_eq_right (show ¬ (w ≤ j.val ∧ j.val < 2 * w) by omega),
      dite_eq_right (show ¬ (2 * w ≤ j.val) by omega)]
  have hC4 : wordC x4 = wordB x := by
    funext j
    change fTmp (fRotAdd (fTgtTmp (fSwap x))) ⟨2 * w + j.val, by omega⟩ = x ⟨w + j.val, by omega⟩
    dsimp only [fTmp, fRotAdd, fTgtTmp, fSwap]
    rw [ite_eq_left (show 2 * w ≤ 2 * w + j.val by omega),
      ite_eq_right (show ¬ (w ≤ 2 * w + j.val ∧ 2 * w + j.val < 2 * w) by omega),
      ite_eq_left (show w ≤ 2 * w + j.val by omega),
      dite_eq_right (show ¬ (w ≤ 2 * w + j.val ∧ 2 * w + j.val < 2 * w) by omega),
      dite_eq_left (show 2 * w ≤ 2 * w + j.val by omega),
      Bool.not_not]
    exact congrArg x (Fin.ext (by dsimp; omega))
  have hB4 (j : Fin w) : wordB x4 j =
      xor (wordC x j)
        (((wordVal (wordB x) : ZMod (2 ^ w)) - (wordVal (wordA x) : ZMod (2 ^ w))).val.testBit j.val) := by
    have hA2 : wordA x2 = wordA x := by
      funext r
      change fTgtTmp (fSwap x) ⟨r.val, by omega⟩ = x ⟨r.val, by omega⟩
      dsimp only [fTgtTmp, fSwap]
      rw [ite_eq_right (show ¬ (w ≤ r.val) by omega),
        dite_eq_right (show ¬ (w ≤ r.val ∧ r.val < 2 * w) by omega),
        dite_eq_right (show ¬ (2 * w ≤ r.val) by omega)]
    have hC2 : wordC x2 = fun r => !(wordB x r) := by
      funext r
      change fTgtTmp (fSwap x) ⟨2 * w + r.val, by omega⟩ = !(x ⟨w + r.val, by omega⟩)
      dsimp only [fTgtTmp, fSwap]
      rw [ite_eq_left (show w ≤ 2 * w + r.val by omega),
        dite_eq_right (show ¬ (w ≤ 2 * w + r.val ∧ 2 * w + r.val < 2 * w) by omega),
        dite_eq_left (show 2 * w ≤ 2 * w + r.val by omega)]
      exact congrArg (fun b => !b) (congrArg x (Fin.ext (by dsimp; omega)))
    have hx4_eq : wordB x4 j = x3 ⟨w + j.val, by omega⟩ := by
      change fTmp x3 ⟨w + j.val, by omega⟩ = _
      dsimp only [fTmp]
      exact ite_eq_right (show ¬ (2 * w ≤ w + j.val) by omega)
    have hx3_eq : x3 ⟨w + j.val, by omega⟩ =
        xor (x2 ⟨w + j.val, by omega⟩) ((wordVal (wordC x2) + wordVal (wordA x2)).testBit j.val) := by
      change fRotAdd x2 ⟨w + j.val, by omega⟩ = _
      dsimp only [fRotAdd]
      rw [ite_eq_left (show w ≤ w + j.val ∧ w + j.val < 2 * w by omega),
        show w + j.val - w = j.val by omega]
    have hx2_eq : x2 ⟨w + j.val, by omega⟩ = !(wordC x j) := by
      change fTgtTmp (fSwap x) ⟨w + j.val, by omega⟩ = !(x ⟨2 * w + j.val, by omega⟩)
      dsimp only [fTgtTmp, fSwap]
      rw [ite_eq_left (show w ≤ w + j.val by omega),
        dite_eq_left (show w ≤ w + j.val ∧ w + j.val < 2 * w by omega)]
      exact congrArg (fun b => !b) (congrArg x (Fin.ext (by dsimp; omega)))
    rw [hx4_eq, hx3_eq, hx2_eq, hA2, hC2]
    have hbit := zmod_sub_testBit_complement (wordB x) (wordA x) j
    have hxor_not (u v : Bool) : xor (!u) v = xor u (!v) := by cases u <;> cases v <;> rfl
    rw [hxor_not, hbit]
  have hclean_iff : (∀ j : Fin w, wordC x5 j = false) ↔ (∀ j : Fin w, wordC x j = false) := by
    have hC5 (j : Fin w) : wordC x5 j = xor (wordB x j) ((wordVal (wordA x) + wordVal (wordB x4)).testBit j.val) := by
      have h1 : wordC x5 j = xor (wordC x4 j) ((wordVal (wordA x4) + wordVal (wordB x4)).testBit j.val) := by
        change adderWord w x4 ⟨2 * w + j.val, by omega⟩ = _
        dsimp only [adderWord]
        rw [ite_eq_left (show 2 * w ≤ 2 * w + j.val by omega), show 2 * w + j.val - 2 * w = j.val by omega]
        rfl
      rw [h1, hA4, hC4]
    have hxor_false : ∀ u v : Bool, xor u v = false → u = v := by decide
    have hxor_self_eq : ∀ u v : Bool, v = xor u v → u = false := by decide
    constructor
    · intro h5
      have hz_eq : (wordVal (wordB x) : ZMod (2 ^ w)) = (wordVal (wordA x) : ZMod (2 ^ w)) + (wordVal (wordB x4) : ZMod (2 ^ w)) := by
        have hbits (j : Fin w) : wordB x j = (wordVal (wordA x) + wordVal (wordB x4)).testBit j.val := by
          have := h5 j; rw [hC5 j] at this
          exact hxor_false _ _ this
        have hnat : wordVal (wordB x) = (wordVal (wordA x) + wordVal (wordB x4)) % 2 ^ w := by
          rw [← wordVal_of_testBit]
          exact congrArg wordVal (funext hbits)
        rw [hnat, ← Nat.cast_add]; apply ZMod.val_injective
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod]
      have hB4_val : (wordVal (wordB x4) : ZMod (2 ^ w)) = (wordVal (wordB x) : ZMod (2 ^ w)) - (wordVal (wordA x) : ZMod (2 ^ w)) := by
        linear_combination -hz_eq
      intro j
      have h4j := hB4 j
      have h4j' : wordB x4 j = (((wordVal (wordB x) : ZMod (2 ^ w)) - (wordVal (wordA x) : ZMod (2 ^ w))).val).testBit j.val := by
        rw [← hB4_val, ZMod.val_natCast, Nat.mod_eq_of_lt (wordVal_lt _), wordVal_testBit]
      rw [h4j'] at h4j
      exact hxor_self_eq _ _ h4j
    · intro hx0 j
      have hB4_eq : wordVal (wordB x4) = ((wordVal (wordB x) : ZMod (2 ^ w)) - (wordVal (wordA x) : ZMod (2 ^ w))).val := by
        have hbits : wordB x4 = fun r => (((wordVal (wordB x) : ZMod (2 ^ w)) - (wordVal (wordA x) : ZMod (2 ^ w))).val).testBit r.val := by
          funext r; rw [hB4 r, hx0 r, Bool.false_xor]
        rw [hbits, wordVal_of_testBit, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      have hsum_zmod : ((wordVal (wordA x) + wordVal (wordB x4) : ℕ) : ZMod (2 ^ w)) = (wordVal (wordB x) : ZMod (2 ^ w)) := by
        push_cast; rw [hB4_eq, ZMod.natCast_zmod_val]; ring
      have hbit : (wordVal (wordA x) + wordVal (wordB x4)).testBit j.val = wordB x j := by
        have hmod : (wordVal (wordA x) + wordVal (wordB x4)) % 2 ^ w = wordVal (wordB x) := by
          have hv := congrArg ZMod.val hsum_zmod
          simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (wordVal_lt _)] at hv
          exact hv
        rw [← wordVal_testBit (wordB x) j, ← hmod, Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
      rw [hC5 j, hbit, Bool.xor_self]
  have hclean_to_wordC (y : Fin (3 * w) → Bool) :
      (∀ a : Fin (3 * w - 2 * w), y (writePrefixLayout (2 * w) (3 * w) (by omega) (.inr a)) = false) ↔
      (∀ j : Fin w, wordC y j = false) := by
    rw [writePrefixClean_iff]
    constructor
    · intro h j; exact h ⟨2 * w + j.val, by omega⟩ (by dsimp; omega)
    · intro h q hq
      have h' := h ⟨q.val - 2 * w, by omega⟩
      exact (congrArg y (Fin.ext (by dsimp [wordC]; omega))).trans h'
  change φ3 x5 = cleanPrefix (by omega : 2 * w ≤ 3 * w) (φ ∘ inPlaceAddInv w) x
  unfold φ3
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
  by_cases hx0 : ∀ j : Fin w, wordC x j = false
  · rw [ite_eq_left ((hclean_to_wordC x5).mpr (hclean_iff.mpr hx0)),
      ite_eq_left ((hclean_to_wordC x).mpr hx0)]
    exact congrArg φ (funext fun i => by
      have hi_val : (writePrefixLayout (2 * w) (3 * w) (by omega) (.inl i)).val = i.val :=
        writePrefixLayout_left_val (2 * w) (3 * w) (by omega) i
      have hi_fin : writePrefixLayout (2 * w) (3 * w) (by omega) (.inl i) = ⟨i.val, by omega⟩ := Fin.ext hi_val
      dsimp only [Function.comp_apply]
      rw [hi_fin]
      by_cases hiw : i.val < w
      · simp only [inPlaceAddInv, show ¬ (w ≤ i.val) by omega, ↓reduceIte]
        have h1 : x5 ⟨i.val, by omega⟩ = wordA x5 ⟨i.val, hiw⟩ := rfl
        have h2 : wordA x5 = wordA x4 := by funext r; simp [x5, wordA, adderWord, show ¬ (2 * w ≤ r.val) by omega]
        rw [h1, h2, hA4]; rfl
      · simp only [inPlaceAddInv, show w ≤ i.val by omega, ↓reduceIte]
        have h1 : x5 ⟨i.val, by omega⟩ = wordB x5 ⟨i.val - w, by omega⟩ := by
          congr 1; apply Fin.ext; dsimp; omega
        have h2 : wordB x5 = wordB x4 := by
          funext r; simp [x5, wordB, adderWord, show ¬ (2 * w ≤ w + r.val) by omega]
        have hBeq : wordB x = fun r : Fin w => ((x ∘ writePrefixLayout (2 * w) (3 * w) (by omega)) ∘ Sum.inl) ⟨w + r.val, by omega⟩ := by
          funext r; exact congrArg x (Fin.ext (writePrefixLayout_left_val (2 * w) (3 * w) (by omega) ⟨w + r.val, by omega⟩).symm)
        have hAeq : wordA x = fun r : Fin w => ((x ∘ writePrefixLayout (2 * w) (3 * w) (by omega)) ∘ Sum.inl) ⟨r.val, by omega⟩ := by
          funext r; exact congrArg x (Fin.ext (writePrefixLayout_left_val (2 * w) (3 * w) (by omega) ⟨r.val, by omega⟩).symm)
        rw [h1, h2, hB4 ⟨i.val - w, by omega⟩, hx0 ⟨i.val - w, by omega⟩, Bool.false_xor, hBeq, hAeq])
  · rw [ite_eq_right (fun h => hx0 (hclean_iff.mp ((hclean_to_wordC x5).mp h))),
      ite_eq_right (fun h => hx0 ((hclean_to_wordC x).mp h))]

/-- In-place modular `2^w` subtractor `|d, tgt⟩ ↦ |d, (tgt - d) mod 2^w⟩` (`2 * depth + 19`, width `W_add`). -/
@[no_expose] def emitInPlaceSubtractorFromAdder (wQ : Query) (addM : Transducer) : Transducer :=
  let w := constQ wQ
  let W := constQ (declaredCircuitWidth addM)
  let maskTgt (g : Query) : Query :=
    chooseLtQ g w (smallQuery 0)
      (chooseLtQ g (mulQ (smallQuery 2) w) (smallQuery 1) (smallQuery 0))
  let mClk := emitMaskX W maskTgt
  serialGen mClk (serialGen (emitInPlaceAdderFromAdder wQ addM) mClk)

theorem emitInPlaceSubtractorFromAdder_read (wQ : Query) (addM : Transducer) (t : Input)
    {w W_add : ℕ} (fits3 : 3 * w ≤ W_add) (pAdd : Program (Fin W_add))
    (hw : wQ.eval t 0 = w)
    (hAdd_read : read (addM.output t).toList = some ⟨W_add, pAdd⟩)
    (hAdd_act : ∀ φ : Ket (Fin (3 * w)),
      run pAdd (cleanPrefix fits3 φ) = cleanPrefix fits3 (φ ∘ adderWord w)) :
    let fits2 : 2 * w ≤ W_add := by omega
    ∃ p : Program (Fin W_add),
      read ((emitInPlaceSubtractorFromAdder wQ addM).output t).toList = some ⟨W_add, p⟩ ∧
      depth p = 2 * depth pAdd + 19 ∧
      ((emitInPlaceSubtractorFromAdder wQ addM).output t).length ≤
        (addM.output t).length +
        (W_add + 2 + (addM.output t).length * (W_add + (addM.output t).length + 1)) +
        16 * (W_add + 4 + W_add * (W_add + 8)) +
        3 * (W_add + 4 + w * (2 * W_add + 8)) ∧
      ∀ φ : Ket (Fin (2 * w)),
        run p (cleanPrefix fits2 φ) = cleanPrefix fits2 (φ ∘ inPlaceSubInv w) := by
  intro fits2
  obtain ⟨cl, hbytes, _⟩ := decodedWidthSource addM t pAdd hAdd_read
  have hW : (declaredCircuitWidth addM).eval t 0 = W_add :=
    declaredCircuitWidth_coded addM t ⟨W_add, cl⟩ hbytes 0
  let w_Q := constQ wQ
  let W_Q := constQ (declaredCircuitWidth addM)
  let maskTgt (g : Query) : Query :=
    chooseLtQ g w_Q (smallQuery 0)
      (chooseLtQ g (mulQ (smallQuery 2) w_Q) (smallQuery 1) (smallQuery 0))
  obtain ⟨pIP, hpIP_read, hpIP_dep, hpIP_len, hpIP_act⟩ :=
    emitInPlaceAdderFromAdder_read wQ addM t fits3 pAdd hw hAdd_read hAdd_act
  let mTgt (q : Fin W_add) : Bool := decide (w ≤ q.val ∧ q.val < 2 * w)
  obtain ⟨pM, hpM_read, hpM_dep, hpM_len, hpM_act⟩ :=
    emitMaskX_read W_Q maskTgt t mTgt (by rw [show W_Q = constQ (declaredCircuitWidth addM) from rfl, constQ_eval, hW])
      (fun gQ i _ => by
        simp only [maskTgt, w_Q, chooseLtQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hw, mTgt]
        by_cases h1 : gQ.eval t i < w
        · simp [h1, show ¬ (w ≤ gQ.eval t i ∧ gQ.eval t i < 2 * w) by omega]
        · by_cases h2 : gQ.eval t i < 2 * w
          · simp [h1, h2, show w ≤ gQ.eval t i by omega]
          · simp [h1, h2])
  let p := pM ++ (pIP ++ pM)
  have hp_read : read ((emitInPlaceSubtractorFromAdder wQ addM).output t).toList = some ⟨W_add, p⟩ :=
    serialGen_read _ _ t W_add _ _ hpM_read (serialGen_read _ _ t W_add _ _ hpIP_read hpM_read)
  have hp_len : ((emitInPlaceSubtractorFromAdder wQ addM).output t).length ≤
      (addM.output t).length +
      (W_add + 2 + (addM.output t).length * (W_add + (addM.output t).length + 1)) +
      16 * (W_add + 4 + W_add * (W_add + 8)) +
      3 * (W_add + 4 + w * (2 * W_add + 8)) := by
    have h1 := serialGen_bits_length_le _ _ t _ _ hpIP_read hpM_read
    have h2 := serialGen_bits_length_le _ _ t _ _ hpM_read (serialGen_read _ _ t W_add _ _ hpIP_read hpM_read)
    have h3 : ((emitInPlaceSubtractorFromAdder wQ addM).output t).length ≤
        ((emitMaskX W_Q maskTgt).output t).length +
        (((emitInPlaceAdderFromAdder wQ addM).output t).length + ((emitMaskX W_Q maskTgt).output t).length) :=
      h2.trans (Nat.add_le_add_left h1 _)
    omega
  have hp_dep : depth p = 2 * depth pAdd + 19 := by
    simp only [p, depth, List.length_append]
    have d1 : pM.length = 4 := hpM_dep
    have d2 : pIP.length = 2 * pAdd.length + 11 := hpIP_dep
    omega
  refine ⟨p, hp_read, hp_dep, hp_len, fun φ => ?_⟩
  let fM (x : Fin (2 * w) → Bool) : Fin (2 * w) → Bool := fun q => if w ≤ q.val then !(x q) else x q
  have hm_clean (ξ : Ket (Fin (2 * w))) :
      cleanPrefix fits2 ξ ∘ maskFlipWord mTgt = cleanPrefix fits2 (ξ ∘ fM) := by
    funext x
    have hc_iff :
        (∀ a : Fin (W_add - 2 * w), maskFlipWord mTgt x (writePrefixLayout (2 * w) W_add fits2 (.inr a)) = false) ↔
        (∀ a : Fin (W_add - 2 * w), x (writePrefixLayout (2 * w) W_add fits2 (.inr a)) = false) := by
      rw [writePrefixClean_iff, writePrefixClean_iff]
      constructor <;> intro h q hq <;> have h' := h q hq <;>
        simpa [maskFlipWord, mTgt, show ¬ (q.val < 2 * w) by omega] using h'
    simp only [Function.comp_apply, cleanPrefix, relabel, cleanInput]
    by_cases hc : ∀ a : Fin (W_add - 2 * w), x (writePrefixLayout (2 * w) W_add fits2 (.inr a)) = false
    · rw [ite_eq_left (hc_iff.mpr hc), ite_eq_left hc]
      exact congrArg ξ (funext fun i => by
        have hi : writePrefixLayout (2 * w) W_add fits2 (.inl i) = ⟨i.val, i.isLt.trans_le fits2⟩ :=
          Fin.ext (writePrefixLayout_left_val (2 * w) W_add fits2 i)
        by_cases h : w ≤ i.val <;> simp [Function.comp_apply, hi, maskFlipWord, mTgt, fM, h, i.isLt])
    · rw [ite_eq_right (fun h => hc (hc_iff.mp h)), ite_eq_right hc]
  simp only [p, run_append, hpM_act, hm_clean, hpIP_act]
  apply congrArg (cleanPrefix fits2)
  funext x; exact congrArg φ (funext fun q => by
    by_cases hq : w ≤ q.val
    · simp only [Function.comp_apply, fM, inPlaceAddInv, inPlaceSubInv, hq, ↓reduceIte]
      have hd_eq : (fun j : Fin w => fM x ⟨j.val, by omega⟩) = (fun j : Fin w => x ⟨j.val, by omega⟩) := by
        funext j; simp [fM, show ¬ (w ≤ j.val) by omega]
      have ht_eq : (fun j : Fin w => fM x ⟨w + j.val, by omega⟩) =
          (fun j : Fin w => !(x ⟨w + j.val, by omega⟩)) := by
        funext j; simp [fM]
      rw [hd_eq, ht_eq]
      let dW : Fin w → Bool := fun j => x ⟨j.val, by omega⟩
      let tW : Fin w → Bool := fun j => x ⟨w + j.val, by omega⟩
      have hcomp_zmod (u : Fin w → Bool) :
          (wordVal (fun i => !(u i)) : ZMod (2 ^ w)) = -(wordVal u : ZMod (2 ^ w)) - 1 := by
        have hc := wordVal_complement u
        have hpos : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
        have hcast : ((wordVal (fun i => !(u i)) + wordVal u + 1 : ℕ) : ZMod (2 ^ w)) = 0 := by
          rw [hc, Nat.sub_add_cancel hpos, ZMod.natCast_self]
        push_cast at hcast; linear_combination hcast
      let z : ZMod (2 ^ w) := (wordVal (fun j => !(tW j)) : ZMod (2 ^ w)) - (wordVal dW : ZMod (2 ^ w))
      have hz : z = -((wordVal tW + wordVal dW : ℕ) : ZMod (2 ^ w)) - 1 := by
        dsimp [z]; rw [hcomp_zmod tW]; push_cast; ring
      have hcomp_val : wordVal (fun i : Fin w => !(z.val.testBit i.val)) = (wordVal tW + wordVal dW) % 2 ^ w := by
        have h1 : (wordVal (fun i : Fin w => !(z.val.testBit i.val)) : ZMod (2 ^ w)) =
            ((wordVal tW + wordVal dW : ℕ) : ZMod (2 ^ w)) := by
          rw [hcomp_zmod (fun i => z.val.testBit i.val), wordVal_of_testBit,
            Nat.mod_eq_of_lt (ZMod.val_lt z), ZMod.natCast_zmod_val, hz]; ring
        have hv := congrArg ZMod.val h1
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (wordVal_lt _)] at hv
        exact hv
      have hbit := wordVal_testBit (fun i : Fin w => !(z.val.testBit i.val)) ⟨q.val - w, by omega⟩
      rw [hcomp_val, Nat.testBit_mod_two_pow, decide_eq_true (show q.val - w < w by omega), Bool.true_and] at hbit
      exact hbit.symm
    · simp [Function.comp_apply, fM, inPlaceAddInv, inPlaceSubInv, hq])

end DepthReduction.Uniform.ArithmeticUniform
