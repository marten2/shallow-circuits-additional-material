module

public import DepthReduction.Uniform.ArithmeticUniformSumTree

/-! # Online Signed-Coset Bank Completion (`emitCosetBankOnline`) -/


@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode
open NativeBank (basis)
open ShorParityEmit (serialGen)
open SerializedCircuitSerial (serialGen_read)
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open TerminalSeedSerialize (smallQuery smallQuery_eval)
open SerializedCircuitRoute (routeCircuit)
open TerminalMergeReceiver (cleanPrefix cleanPrefix_trans declaredCircuitWidth declaredCircuitWidth_coded
  decodedWidthSource writePrefixLayout writePrefixClean_iff writePrefixLayout_left_val)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


/-! ## Section 6: Online Signed-Coset Bank Completion (`emitCosetBankOnline`) -/

/-- Number of supplied `cosetBankKet (B^2 - 1)` banks needed by `emitCosetBankOnline R_FIXED`:
`K * B ^ (R_FIXED - 1) * (R_FIXED * B^2)`. -/
def cosetBankOnlineBanks (R_FIXED u B : ℕ) : ℕ :=
  Nat.clog 2 (u + 1) * sumTreeBanks R_FIXED B

/-- Logical prefix width of `emitCosetBankOnline R_FIXED`:
`cosetBankWidth u` (output coset bank) + `cosetBankOnlineBanks R_FIXED u B * cosetBankWidth (B^2 - 1)`. -/
def cosetBankOnlineLogical (R_FIXED u B : ℕ) : ℕ :=
  cosetBankWidth u + cosetBankOnlineBanks R_FIXED u B * cosetBankWidth (B * B - 1)

/-- Total wire width of `emitCosetBankOnline R_FIXED`. -/
def cosetBankOnlineWidth (R_FIXED u b B W_add2b W_zt2b W_addK : ℕ) : ℕ :=
  let K := Nat.clog 2 (u + 1)
  let treeScr := sumTreeWidth R_FIXED u b B K W_add2b W_zt2b W_addK - sumTreeLogical R_FIXED u B K
  let subStride := 2 * K + (W_addK - 3 * K)
  cosetBankOnlineLogical R_FIXED u B + K * K + K * treeScr + K * subStride

theorem cosetBankOnlineLogical_le_width (R_FIXED u b B W_add2b W_zt2b W_addK : ℕ) :
    cosetBankOnlineLogical R_FIXED u B ≤ cosetBankOnlineWidth R_FIXED u b B W_add2b W_zt2b W_addK := by
  dsimp only [cosetBankOnlineWidth]; omega

/-- Fixed-depth online signed-coset bank completion circuit for Tag 0 (`CosetBank(u)`):
prepares `cosetBankKet u` on `[0, cosetBankWidth u)` using `cosetBankOnlineBanks R_FIXED u B`
supplied copies of `cosetBankKet (B^2 - 1)` and child adders/zero-tests `(add2b, zt2b, addK)`.
Depth: `128 * R_FIXED * depth(add2b) + 16 * R_FIXED * depth(zt2b) + (4 * R_FIXED + 4) * depth(addK) + 1816 * R_FIXED + 34`. -/
@[no_expose] def emitCosetBankOnline (R_FIXED : ℕ) (uQ bQ B_Q : Query)
    (add2b zt2b addK : Transducer) : Transducer :=
  let u := constQ uQ
  let b := constQ bQ
  let B := constQ B_Q
  let K := clog2SuccQ u
  let u1 := addQ u (smallQuery 1)
  let cbW := mulQ (mulQ K u1) K
  let B2 := mulQ B B
  let twoB := mulQ (smallQuery 2) b
  let bankW := mulQ (mulQ twoB B2) twoB
  let treeBanks := mulQ (powQ B (R_FIXED - 1)) (mulQ (smallQuery R_FIXED) B2)
  let banksBase := cbW
  let logW := addQ cbW (mulQ (mulQ K treeBanks) bankW)
  let tailSumBase := logW
  let treeScrBase := addQ tailSumBase (mulQ K K)
  let treeTrans := emitSumTreeOnline R_FIXED uQ bQ B_Q K add2b zt2b addK
  let treeDataW := addQ (mulQ u K) K
  let treeLog := addQ treeDataW (mulQ treeBanks bankW)
  let treeW := constQ (declaredCircuitWidth treeTrans)
  let treeScr := subQ treeW treeLog
  let subScrBase := addQ treeScrBase (mulQ K treeScr)
  let subStride := addQ (mulQ (smallQuery 2) K)
    (subQ (constQ (declaredCircuitWidth addK)) (mulQ (smallQuery 3) K))
  let W := addQ subScrBase (mulQ K subStride)
  let seed := padCircuitWidth (emitCosetSeed uQ) W
  let treePort (k j : Query) : Query :=
    let uK := mulQ u K
    chooseLtQ j uK
      (addQ (mulQ (addQ (mulQ k u1) (smallQuery 1)) K) j)
      (chooseLtQ j treeDataW
        (addQ tailSumBase (addQ (mulQ k K) (subQ j uK)))
        (chooseLtQ j treeLog
          (addQ banksBase (addQ (mulQ k (mulQ treeBanks bankW)) (subQ j treeDataW)))
          (addQ treeScrBase (addQ (mulQ k treeScr) (subQ j treeLog)))))
  let repTree := replicateCircuit K treeTrans W treePort
  let subBank := emitInPlaceSubModPow2Bank W K K subScrBase addK
    (fun k => addQ tailSumBase (mulQ k K))
    (fun k => mulQ (mulQ k u1) K)
    id
  serialGen seed (serialGen repTree (serialGen subBank repTree))

theorem emitCosetBankOnline_read (R_FIXED : ℕ) (uQ bQ B_Q : Query)
    (add2b zt2b addK : Transducer) (t : Input)
    {u b B W_add2b W_zt2b W_addK : ℕ}
    (hR_pos : 1 ≤ R_FIXED) (hb : 1 ≤ b) (hB_pow : B = 2 ^ b)
    (hu_le : u + 1 ≤ B ^ R_FIXED)
    (fitsAdd2b : 3 * (2 * b) ≤ W_add2b) (fitsZT2b : 2 * b + 1 ≤ W_zt2b)
    (fitsAddK : 3 * Nat.clog 2 (u + 1) ≤ W_addK)
    (pAdd2b : Program (Fin W_add2b)) (pZT2b : Program (Fin W_zt2b)) (pAddK : Program (Fin W_addK))
    (huQ : uQ.eval t 0 = u) (hbQ : bQ.eval t 0 = b) (hBQ : B_Q.eval t 0 = B)
    (hAdd2b_read : read (add2b.output t).toList = some ⟨W_add2b, pAdd2b⟩)
    (hAdd2b_act : ∀ φ : Ket (Fin (3 * (2 * b))),
      run pAdd2b (cleanPrefix fitsAdd2b φ) = cleanPrefix fitsAdd2b (φ ∘ adderWord (2 * b)))
    (hZT2b_read : read (zt2b.output t).toList = some ⟨W_zt2b, pZT2b⟩)
    (hZT2b_act : ∀ φ : Ket (Fin (2 * b + 1)),
      run pZT2b (cleanPrefix fitsZT2b φ) = cleanPrefix fitsZT2b (φ ∘ zeroTestWord (2 * b)))
    (hAddK_read : read (addK.output t).toList = some ⟨W_addK, pAddK⟩)
    (hAddK_act : ∀ φ : Ket (Fin (3 * Nat.clog 2 (u + 1))),
      run pAddK (cleanPrefix fitsAddK φ) = cleanPrefix fitsAddK (φ ∘ adderWord (Nat.clog 2 (u + 1)))) :
    let W := cosetBankOnlineWidth R_FIXED u b B W_add2b W_zt2b W_addK
    ∃ p : Program (Fin W),
      read ((emitCosetBankOnline R_FIXED uQ bQ B_Q add2b zt2b addK).output t).toList = some ⟨W, p⟩ ∧
      depth p = 128 * R_FIXED * depth pAdd2b + 16 * R_FIXED * depth pZT2b +
        (4 * R_FIXED + 4) * depth pAddK + 1816 * R_FIXED + 34 ∧
      run p (catalyticInputKet (B * B - 1) (cosetBankOnlineBanks R_FIXED u B) (cosetBankWidth u) W
          (cosetBankOnlineLogical_le_width R_FIXED u b B W_add2b W_zt2b W_addK) (basis fun _ => false)) =
        catalyticInputKet (B * B - 1) (cosetBankOnlineBanks R_FIXED u B) (cosetBankWidth u) W
          (cosetBankOnlineLogical_le_width R_FIXED u b B W_add2b W_zt2b W_addK) (cosetBankKet u) := by
  intro W
  let K := Nat.clog 2 (u + 1)
  have hK_le : K ≤ R_FIXED * b := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm, pow_mul, ← hB_pow]
    exact hu_le
  have hBpos : 0 < B := by subst hB_pow; exact Nat.two_pow_pos b
  have hB2_pos : 1 ≤ B * B := Nat.mul_pos hBpos hBpos
  have hKc : Nat.clog 2 ((B * B - 1) + 1) = 2 * b := by subst hB_pow; exact clog2_pow2_sq b hb
  have hbankW : cosetBankWidth (B * B - 1) = (2 * b) * (B * B) * (2 * b) := by
    unfold cosetBankWidth; rw [hKc, Nat.sub_add_cancel hB2_pos]
  let uc := B * B - 1
  let bankW := cosetBankWidth uc
  let cbW := cosetBankWidth u
  let treeBanks := sumTreeBanks R_FIXED B
  let S_tot := cosetBankOnlineBanks R_FIXED u B
  let logW := cosetBankOnlineLogical R_FIXED u B
  let tailSumBase := logW
  let treeScrBase := tailSumBase + K * K
  let treeW := sumTreeWidth R_FIXED u b B K W_add2b W_zt2b W_addK
  let treeLog := sumTreeLogical R_FIXED u B K
  let treeScr := treeW - treeLog
  let treeDataW := sumTreeDataWidth u K
  let subScrBase := treeScrBase + K * treeScr
  let subStride := 2 * K + (W_addK - 3 * K)
  have htreeLog_le : treeLog ≤ treeW := sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK
  have hW_eq : W = subScrBase + K * subStride := by unfold W cosetBankOnlineWidth; rfl
  -- Named queries matching `emitCosetBankOnline`
  let u_c := constQ uQ
  let b_c := constQ bQ
  let B_c := constQ B_Q
  let K_c := clog2SuccQ u_c
  let u1_c := addQ u_c (smallQuery 1)
  let cbW_c := mulQ (mulQ K_c u1_c) K_c
  let B2_c := mulQ B_c B_c
  let twoB_c := mulQ (smallQuery 2) b_c
  let bankW_c := mulQ (mulQ twoB_c B2_c) twoB_c
  let treeBanks_c := mulQ (powQ B_c (R_FIXED - 1)) (mulQ (smallQuery R_FIXED) B2_c)
  let logW_c := addQ cbW_c (mulQ (mulQ K_c treeBanks_c) bankW_c)
  let tailSumBase_c := logW_c
  let treeScrBase_c := addQ tailSumBase_c (mulQ K_c K_c)
  let treeTrans := emitSumTreeOnline R_FIXED uQ bQ B_Q K_c add2b zt2b addK
  let treeDataW_c := addQ (mulQ u_c K_c) K_c
  let treeLog_c := addQ treeDataW_c (mulQ treeBanks_c bankW_c)
  let treeW_c := constQ (declaredCircuitWidth treeTrans)
  let treeScr_c := subQ treeW_c treeLog_c
  let subScrBase_c := addQ treeScrBase_c (mulQ K_c treeScr_c)
  let subStride_c := addQ (mulQ (smallQuery 2) K_c)
    (subQ (constQ (declaredCircuitWidth addK)) (mulQ (smallQuery 3) K_c))
  let W_c := addQ subScrBase_c (mulQ K_c subStride_c)
  have hK_eval (i : ℕ) : K_c.eval t i = K := by
    rw [show K_c = clog2SuccQ (constQ uQ) from rfl, clog2SuccQ_eval, constQ_eval, huQ]
  -- Read `emitCosetSeed`, `treeTrans`, and `addK` widths
  obtain ⟨pSeed0, hpSeed0_read, hpSeed0_dep, _, hpSeed0_act⟩ := emitCosetSeed_read uQ t huQ
  obtain ⟨pTree, hpTree_read, hpTree_dep, hpTree_act⟩ :=
    emitSumTreeOnline_read R_FIXED uQ bQ B_Q K_c add2b zt2b addK t hR_pos hb hB_pow
      (by omega : u ≤ B ^ R_FIXED) hK_le fitsAdd2b fitsZT2b fitsAddK pAdd2b pZT2b pAddK
      huQ hbQ hBQ (hK_eval 0) hAdd2b_read hAdd2b_act hZT2b_read hZT2b_act hAddK_read hAddK_act
  obtain ⟨clTree, hbytesTree, _⟩ := decodedWidthSource treeTrans t pTree hpTree_read
  have hWtree_eval (i : ℕ) : treeW_c.eval t i = treeW := by
    rw [show treeW_c = constQ (declaredCircuitWidth treeTrans) from rfl, constQ_eval]
    exact declaredCircuitWidth_coded treeTrans t ⟨treeW, clTree⟩ hbytesTree 0
  obtain ⟨clAddK, hbytesAddK, _⟩ := decodedWidthSource addK t pAddK hAddK_read
  have hWaddK_eval : (declaredCircuitWidth addK).eval t 0 = W_addK :=
    declaredCircuitWidth_coded addK t ⟨W_addK, clAddK⟩ hbytesAddK 0
  have hW_eval (i : ℕ) : W_c.eval t i = W := by
    simp only [W_c, subStride_c, subScrBase_c, treeScr_c, treeScrBase_c, tailSumBase_c, logW_c,
      treeBanks_c, bankW_c, twoB_c, B2_c, cbW_c, u1_c, treeLog_c, treeDataW_c, u_c, b_c, B_c,
      addQ_eval, subQ_eval, mulQ_eval, powQ_eval, constQ_eval, smallQuery_eval,
      huQ, hbQ, hBQ, hK_eval, hWtree_eval, hWaddK_eval, hW_eq, subStride, subScrBase,
      treeScr, treeScrBase, tailSumBase, logW, cosetBankOnlineLogical, cosetBankOnlineBanks,
      sumTreeBanks, radixNodeBanks, treeLog, sumTreeLogical, sumTreeDataWidth, bankW, uc, hbankW]
    simp only [cosetBankWidth, K]
  -- 1. Pad `emitCosetSeed uQ` to `W`
  have hcb_le_W : cbW ≤ W := by dsimp only [W, cosetBankOnlineWidth, cosetBankOnlineLogical, cbW]; omega
  obtain ⟨hSeed_read, _⟩ := padCircuitWidth_read_and_length (emitCosetSeed uQ) W_c t pSeed0
    hcb_le_W hpSeed0_read (hW_eval 0)
  -- 2. Replicate `treeTrans` `K` times
  let treePortQ (k j : Query) : Query :=
    let uK := mulQ u_c K_c
    chooseLtQ j uK
      (addQ (mulQ (addQ (mulQ k u1_c) (smallQuery 1)) K_c) j)
      (chooseLtQ j treeDataW_c
        (addQ tailSumBase_c (addQ (mulQ k K_c) (subQ j uK)))
        (chooseLtQ j treeLog_c
          (addQ cbW_c (addQ (mulQ k (mulQ treeBanks_c bankW_c)) (subQ j treeDataW_c)))
          (addQ treeScrBase_c (addQ (mulQ k treeScr_c) (subQ j treeLog_c)))))
  let treeAddr (k j : ℕ) : ℕ :=
    if j < u * K then (k * (u + 1) + 1) * K + j
    else if j < treeDataW then tailSumBase + k * K + (j - u * K)
    else if j < treeLog then cbW + k * (treeBanks * bankW) + (j - treeDataW)
    else treeScrBase + k * treeScr + (j - treeLog)
  have htreeAddr_lt (k : Fin K) (j : Fin treeW) : treeAddr k.val j.val < W := by
    have hk := k.isLt; have hj := j.isLt
    unfold treeAddr
    by_cases h1 : j.val < u * K
    · simp only [h1, ite_true]
      have htot : (k.val * (u + 1) + 1) * K + j.val < cbW := by
        have hstep : (k.val * (u + 1) + 1) * K + j.val < (k.val + 1) * (u + 1) * K := by
          have : (k.val * (u + 1) + 1) * K + u * K = (k.val + 1) * (u + 1) * K := by ring
          omega
        have hK1 : (k.val + 1) * (u + 1) * K ≤ K * (u + 1) * K :=
          Nat.mul_le_mul_right K (Nat.mul_le_mul_right (u + 1) hk)
        dsimp only [cbW, cosetBankWidth, K] at hstep hK1 ⊢; omega
      omega
    · by_cases h2 : j.val < treeDataW
      · simp only [h1, h2, ite_false, ite_true]
        have htot : k.val * K + (j.val - u * K) < K * K :=
          calc k.val * K + (j.val - u * K) < k.val * K + K := Nat.add_lt_add_left (by dsimp [treeDataW, sumTreeDataWidth] at h2; omega) _
            _ = (k.val + 1) * K := by ring
            _ ≤ K * K := Nat.mul_le_mul_right K hk
        dsimp only [W, cosetBankOnlineWidth, tailSumBase, logW, K] at htot ⊢; omega
      · by_cases h3 : j.val < treeLog
        · simp only [h1, h2, h3, ite_false, ite_true]
          have hsub : j.val - treeDataW < treeBanks * bankW := by
            dsimp only [treeLog, sumTreeLogical, treeDataW, treeBanks, bankW, uc] at h3 ⊢; omega
          have htot : k.val * (treeBanks * bankW) + (j.val - treeDataW) < S_tot * bankW :=
            calc k.val * (treeBanks * bankW) + (j.val - treeDataW)
                < k.val * (treeBanks * bankW) + treeBanks * bankW := Nat.add_lt_add_left hsub _
              _ = (k.val + 1) * (treeBanks * bankW) := by ring
              _ ≤ K * (treeBanks * bankW) := Nat.mul_le_mul_right _ hk
              _ = S_tot * bankW := by unfold S_tot cosetBankOnlineBanks treeBanks; ring
          dsimp only [W, cosetBankOnlineWidth, cosetBankOnlineLogical, cbW, S_tot, bankW, uc] at htot ⊢; omega
        · simp only [h1, h2, h3, ite_false]
          have hsub : j.val - treeLog < treeScr := by dsimp [treeScr]; omega
          have htot : k.val * treeScr + (j.val - treeLog) < K * treeScr :=
            calc k.val * treeScr + (j.val - treeLog) < k.val * treeScr + treeScr := Nat.add_lt_add_left hsub _
              _ = (k.val + 1) * treeScr := by ring
              _ ≤ K * treeScr := Nat.mul_le_mul_right treeScr hk
          have htsW : treeScrBase + K * treeScr ≤ W := by
            dsimp only [W, cosetBankOnlineWidth, treeScrBase, tailSumBase, logW, treeScr, treeW, treeLog, K]; omega
          omega
  have htree_inj (k₁ k₂ : Fin K) (a b' : Fin treeW) (heq : treeAddr k₁.val a.val = treeAddr k₂.val b'.val) :
      k₁ = k₂ ∧ a = b' := by
    have hblk (u₁ u₂ o₁ o₂ S_blk : ℕ) (ho₁ : o₁ < S_blk) (ho₂ : o₂ < S_blk)
        (h : u₁ * S_blk + o₁ = u₂ * S_blk + o₂) : u₁ = u₂ ∧ o₁ = o₂ := by
      have hu : u₁ = u₂ := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.mul_le_mul_right S_blk hlt; rw [Nat.succ_mul] at this; omega
        · have := Nat.mul_le_mul_right S_blk hgt; rw [Nat.succ_mul] at this; omega
      exact ⟨hu, by rw [hu] at h; omega⟩
    have hreg (k : Fin K) (j : Fin treeW) :
        (j.val < u * K ∧ treeAddr k.val j.val < cbW) ∨
        (u * K ≤ j.val ∧ j.val < treeDataW ∧ tailSumBase ≤ treeAddr k.val j.val ∧ treeAddr k.val j.val < treeScrBase) ∨
        (treeDataW ≤ j.val ∧ j.val < treeLog ∧ cbW ≤ treeAddr k.val j.val ∧ treeAddr k.val j.val < tailSumBase) ∨
        (treeLog ≤ j.val ∧ treeScrBase ≤ treeAddr k.val j.val) := by
      unfold treeAddr
      by_cases h1 : j.val < u * K
      · left; refine ⟨h1, ?_⟩; simp only [h1, ite_true]
        have hstep : (k.val * (u + 1) + 1) * K + j.val < (k.val + 1) * (u + 1) * K := by
          have : (k.val * (u + 1) + 1) * K + u * K = (k.val + 1) * (u + 1) * K := by ring
          omega
        have hK1 : (k.val + 1) * (u + 1) * K ≤ K * (u + 1) * K :=
          Nat.mul_le_mul_right K (Nat.mul_le_mul_right (u + 1) k.isLt)
        dsimp only [cbW, cosetBankWidth, K] at hstep hK1 ⊢; omega
      · by_cases h2 : j.val < treeDataW
        · right; left; refine ⟨by omega, h2, ?_, ?_⟩
          · simp only [h1, h2, ite_false, ite_true]; omega
          · simp only [h1, h2, ite_false, ite_true]
            have htot : k.val * K + (j.val - u * K) < K * K :=
              calc k.val * K + (j.val - u * K) < k.val * K + K := Nat.add_lt_add_left (by dsimp [treeDataW, sumTreeDataWidth] at h2; omega) _
                _ = (k.val + 1) * K := by ring
                _ ≤ K * K := Nat.mul_le_mul_right K k.isLt
            dsimp [treeScrBase]; omega
        · by_cases h3 : j.val < treeLog
          · right; right; left; refine ⟨by omega, h3, ?_, ?_⟩
            · simp only [h1, h2, h3, ite_false, ite_true]; omega
            · simp only [h1, h2, h3, ite_false, ite_true]
              have hsub : j.val - treeDataW < treeBanks * bankW := by
                dsimp only [treeLog, sumTreeLogical, treeDataW, treeBanks, bankW, uc] at h3 ⊢; omega
              have htot : k.val * (treeBanks * bankW) + (j.val - treeDataW) < S_tot * bankW :=
                calc k.val * (treeBanks * bankW) + (j.val - treeDataW)
                    < k.val * (treeBanks * bankW) + treeBanks * bankW := Nat.add_lt_add_left hsub _
                  _ = (k.val + 1) * (treeBanks * bankW) := by ring
                  _ ≤ K * (treeBanks * bankW) := Nat.mul_le_mul_right _ k.isLt
                  _ = S_tot * bankW := by unfold S_tot cosetBankOnlineBanks treeBanks; ring
              dsimp only [tailSumBase, logW, cosetBankOnlineLogical, cbW, S_tot, bankW, uc] at htot ⊢; omega
          · right; right; right; refine ⟨by omega, ?_⟩; simp only [h1, h2, h3, ite_false]; omega
    have hord : cbW ≤ tailSumBase ∧ tailSumBase ≤ treeScrBase := by
      dsimp [treeScrBase, tailSumBase, logW, cosetBankOnlineLogical]; omega
    have huK_le_td : u * K ≤ treeDataW := by dsimp only [treeDataW, sumTreeDataWidth]; omega
    have htd_le_tl : treeDataW ≤ treeLog := by dsimp only [treeLog, sumTreeLogical, treeDataW]; omega
    rcases hreg k₁ a with ⟨ha1, haR⟩ | ⟨ha1, ha2, haL, haR⟩ | ⟨ha1, ha2, haL, haR⟩ | ⟨ha1, haL⟩ <;>
    rcases hreg k₂ b' with ⟨hb1, hbR⟩ | ⟨hb1, hb2, hbL, hbR⟩ | ⟨hb1, hb2, hbL, hbR⟩ | ⟨hb1, hbL⟩
    all_goals try omega
    · simp only [treeAddr, ha1, hb1, ite_true] at heq
      have h1 : (k₁.val * (u + 1) + 1) * K + a.val = k₁.val * ((u + 1) * K) + (K + a.val) := by ring
      have h2 : (k₂.val * (u + 1) + 1) * K + b'.val = k₂.val * ((u + 1) * K) + (K + b'.val) := by ring
      have ho1 : K + a.val < (u + 1) * K := by rw [Nat.add_mul, Nat.one_mul]; omega
      have ho2 : K + b'.val < (u + 1) * K := by rw [Nat.add_mul, Nat.one_mul]; omega
      have ⟨hk, ho⟩ := hblk k₁.val k₂.val (K + a.val) (K + b'.val) ((u + 1) * K) ho1 ho2 (by omega)
      exact ⟨Fin.ext hk, Fin.ext (by omega)⟩
    · simp only [treeAddr, show ¬ a.val < u * K by omega, ha2, show ¬ b'.val < u * K by omega, hb2, ite_false, ite_true] at heq
      have ⟨hk, ho⟩ := hblk k₁.val k₂.val (a.val - u * K) (b'.val - u * K) K
        (by dsimp [treeDataW, sumTreeDataWidth] at ha2; omega)
        (by dsimp [treeDataW, sumTreeDataWidth] at hb2; omega) (by omega)
      exact ⟨Fin.ext hk, Fin.ext (by omega)⟩
    · simp only [treeAddr, show ¬ a.val < u * K by omega, show ¬ a.val < treeDataW by omega, ha2,
        show ¬ b'.val < u * K by omega, show ¬ b'.val < treeDataW by omega, hb2, ite_false, ite_true] at heq
      have ⟨hk, ho⟩ := hblk k₁.val k₂.val (a.val - treeDataW) (b'.val - treeDataW) (treeBanks * bankW)
        (by dsimp only [treeLog, sumTreeLogical, treeDataW, treeBanks, bankW, uc] at ha2 ⊢; omega)
        (by dsimp only [treeLog, sumTreeLogical, treeDataW, treeBanks, bankW, uc] at hb2 ⊢; omega) (by omega)
      exact ⟨Fin.ext hk, Fin.ext (by omega)⟩
    · simp only [treeAddr, show ¬ a.val < u * K by omega, show ¬ a.val < treeDataW by omega, show ¬ a.val < treeLog by omega,
        show ¬ b'.val < u * K by omega, show ¬ b'.val < treeDataW by omega, show ¬ b'.val < treeLog by omega, ite_false] at heq
      have ⟨hk, ho⟩ := hblk k₁.val k₂.val (a.val - treeLog) (b'.val - treeLog) treeScr
        (by dsimp [treeScr]; have := a.isLt; omega) (by dsimp [treeScr]; have := b'.isLt; omega) (by omega)
      exact ⟨Fin.ext hk, Fin.ext (by omega)⟩
  let eTree (k : Fin K) : Fin treeW ↪ Fin W :=
    ⟨fun j => ⟨treeAddr k.val j.val, htreeAddr_lt k j⟩,
      fun a b' hab => (htree_inj k k a b' (congrArg Fin.val hab)).2⟩
  have heTree_val (k : Fin K) (j : Fin treeW) : (eTree k j).val = treeAddr k.val j.val := rfl
  have heTree_disj : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∀ a b', eTree k₁ a ≠ eTree k₂ b' :=
    fun k₁ k₂ hne a b' hab => hne (htree_inj k₁ k₂ a b' (congrArg Fin.val hab)).1
  obtain ⟨hRepTree_read, _⟩ := replicateCircuit_read_of_read K_c treeTrans W_c treePortQ t
    treeAddr pTree eTree heTree_disj hpTree_read (hK_eval 0) (hW_eval 0)
    (fun kQ jQ i _ => by
      simp only [treePortQ, treeScrBase_c, treeScr_c, tailSumBase_c, logW_c, treeBanks_c, bankW_c,
        twoB_c, B2_c, cbW_c, u1_c, treeLog_c, treeDataW_c, u_c, b_c, B_c,
        chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, powQ_eval, constQ_eval, smallQuery_eval,
        huQ, hbQ, hBQ, hK_eval, hWtree_eval, treeAddr, treeScrBase, treeScr, tailSumBase, logW,
        cosetBankOnlineLogical, cosetBankOnlineBanks, treeBanks, sumTreeBanks, radixNodeBanks,
        bankW, uc, hbankW, treeLog, sumTreeLogical, treeDataW, sumTreeDataWidth, Nat.add_assoc]
      simp only [cbW, cosetBankWidth, K])
    (fun _ _ => rfl)
  -- 3. Read `subBank` (`emitInPlaceSubModPow2Bank`)
  have hcb_eq : cbW = K * (u + 1) * K := rfl
  have hlog_def : cbW + S_tot * cosetBankWidth uc = logW := rfl
  obtain ⟨pSub, hpSub_read, hpSub_dep, _, hpSub_act⟩ :=
    emitInPlaceSubModPow2Bank_read W_c K_c K_c subScrBase_c addK
      (fun k => addQ tailSumBase_c (mulQ k K_c))
      (fun k => mulQ (mulQ k u1_c) K_c) id t (scratchBase := subScrBase) fitsAddK pAddK
      (fun k => tailSumBase + k * K) (fun k => k * (u + 1) * K) id
      (hW_eval 0) (hK_eval 0) (hK_eval 0)
      (by
        simp only [subScrBase_c, treeScrBase_c, tailSumBase_c, logW_c, treeBanks_c, bankW_c,
          twoB_c, B2_c, cbW_c, u1_c, treeScr_c, treeLog_c, treeDataW_c, u_c, b_c, B_c,
          addQ_eval, subQ_eval, mulQ_eval, powQ_eval, constQ_eval, smallQuery_eval,
          huQ, hbQ, hBQ, hK_eval, hWtree_eval, subScrBase, treeScrBase, treeScr, tailSumBase, logW,
          cosetBankOnlineLogical, cosetBankOnlineBanks, treeBanks, sumTreeBanks, radixNodeBanks,
          bankW, uc, hbankW, treeLog, sumTreeLogical, treeDataW, sumTreeDataWidth]
        simp only [cbW, cosetBankWidth, K])
      hAddK_read hAddK_act
      (fun kQ i _ => by
        simp only [tailSumBase_c, logW_c, treeBanks_c, bankW_c, twoB_c, B2_c, cbW_c, u1_c, u_c, b_c, B_c,
          addQ_eval, mulQ_eval, powQ_eval, constQ_eval, smallQuery_eval, huQ, hbQ, hBQ, hK_eval,
          tailSumBase, logW, cosetBankOnlineLogical, cosetBankOnlineBanks, treeBanks,
          sumTreeBanks, radixNodeBanks, bankW, uc, hbankW]
        simp only [cbW, cosetBankWidth, K])
      (fun kQ i _ => by simp [u1_c, u_c, addQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, huQ, hK_eval])
      (fun _ _ _ => rfl)
      (fun k hk => by
        have htot : k * K + K ≤ K * K := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K hk
        dsimp only [subScrBase, treeScrBase]; omega)
      (fun k hk => by
        have htot : k * (u + 1) * K + K ≤ cbW := by
          have h1 : k * (u + 1) * K + K ≤ (k + 1) * (u + 1) * K := by
            have : (k + 1) * (u + 1) * K = k * (u + 1) * K + u * K + K := by ring
            omega
          have h2 : (k + 1) * (u + 1) * K ≤ K * (u + 1) * K :=
            Nat.mul_le_mul_right K (Nat.mul_le_mul_right (u + 1) hk)
          rw [hcb_eq]; omega
        dsimp only [subScrBase, treeScrBase, tailSumBase, logW, cosetBankOnlineLogical]; omega)
      (by exact le_of_eq hW_eq.symm)
      (fun k hk => hk)
      (fun k hk b₁ hb₁ b₂ hb₂ => by
        have h1 : k * (u + 1) * K + b₂ < cbW := by
          have ha : k * (u + 1) * K + b₂ < (k + 1) * (u + 1) * K := by
            have : (k + 1) * (u + 1) * K = k * (u + 1) * K + u * K + K := by ring
            omega
          have hb' : (k + 1) * (u + 1) * K ≤ K * (u + 1) * K :=
            Nat.mul_le_mul_right K (Nat.mul_le_mul_right (u + 1) hk)
          rw [hcb_eq]; omega
        dsimp only [tailSumBase, logW, cosetBankOnlineLogical]; omega)
      (fun k₁ k₂ hk₁ hk₂ hne b₁ hb₁ b₂ hb₂ => by
        have hblk (u₁ u₂ o₁ o₂ S_blk : ℕ) (ho₁ : o₁ < S_blk) (ho₂ : o₂ < S_blk)
            (h : u₁ * S_blk + o₁ = u₂ * S_blk + o₂) : u₁ = u₂ := by
          by_contra hne'; rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have := Nat.mul_le_mul_right S_blk hlt; rw [Nat.succ_mul] at this; omega
          · have := Nat.mul_le_mul_right S_blk hgt; rw [Nat.succ_mul] at this; omega
        have ht1 : k₁ * (u + 1) * K + b₁ < cbW := by
          have ha : k₁ * (u + 1) * K + b₁ < (k₁ + 1) * (u + 1) * K := by
            have : (k₁ + 1) * (u + 1) * K = k₁ * (u + 1) * K + u * K + K := by ring
            omega
          have hb' : (k₁ + 1) * (u + 1) * K ≤ K * (u + 1) * K :=
            Nat.mul_le_mul_right K (Nat.mul_le_mul_right (u + 1) hk₁)
          rw [hcb_eq]; omega
        have ht2 : k₂ * (u + 1) * K + b₂ < cbW := by
          have ha : k₂ * (u + 1) * K + b₂ < (k₂ + 1) * (u + 1) * K := by
            have : (k₂ + 1) * (u + 1) * K = k₂ * (u + 1) * K + u * K + K := by ring
            omega
          have hb' : (k₂ + 1) * (u + 1) * K ≤ K * (u + 1) * K :=
            Nat.mul_le_mul_right K (Nat.mul_le_mul_right (u + 1) hk₂)
          rw [hcb_eq]; omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hne (hblk k₁ k₂ b₁ b₂ K hb₁ hb₂ (by omega))
        · dsimp only [tailSumBase, logW, cosetBankOnlineLogical]; omega
        · dsimp only [tailSumBase, logW, cosetBankOnlineLogical]; omega
        · intro heq
          have hb1' : b₁ < (u + 1) * K := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hb2' : b₂ < (u + 1) * K := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact hne (hblk k₁ k₂ b₁ b₂ ((u + 1) * K) hb1' hb2' (by rw [← mul_assoc, ← mul_assoc]; exact heq)))
  -- Assemble full program `p = pSeed ++ (pRepTree ++ (pSub ++ pRepTree))`!
  let pSeed : Program (Fin W) := pSeed0.map (Layer.rename (Fin.castLEEmb hcb_le_W))
  let pRepTree : Program (Fin W) := repProgram eTree heTree_disj pTree
  let p : Program (Fin W) := pSeed ++ (pRepTree ++ (pSub ++ pRepTree))
  have hp_read : read ((emitCosetBankOnline R_FIXED uQ bQ B_Q add2b zt2b addK).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hSeed_read
      (serialGen_read _ _ t W _ _ hRepTree_read (serialGen_read _ _ t W _ _ hpSub_read hRepTree_read))
  have hp_dep : depth p = 128 * R_FIXED * depth pAdd2b + 16 * R_FIXED * depth pZT2b +
      (4 * R_FIXED + 4) * depth pAddK + 1816 * R_FIXED + 34 := by
    simp only [p, pSeed, pRepTree, depth, List.length_append, List.length_map]
    have ds : pSeed0.length = 3 := hpSeed0_dep
    have dr : (repProgram eTree heTree_disj pTree).length = pTree.length := repProgram_depth eTree heTree_disj pTree
    have dt : pTree.length = 2 * R_FIXED * (32 * pAdd2b.length + 4 * pZT2b.length + pAddK.length + 454) + 1 := hpTree_dep
    have dsub : pSub.length = 4 * pAddK.length + 29 := hpSub_dep
    rw [ds, dr, dt, dsub]; ring
  refine ⟨p, hp_read, hp_dep, ?_⟩
  -- Semantic proof!
  -- Step 1: `pSeed` prepares `cosetBankSeedKet u` on `[0, cbW)` while preserving the `S_tot` supplied banks!
  let bankWire (s : Fin S_tot) (j : Fin bankW) : Fin W :=
    ⟨cbW + s.val * bankW + j.val, by
      have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right bankW s.isLt
      have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
      have hlw := cosetBankOnlineLogical_le_width R_FIXED u b B W_add2b W_zt2b W_addK
      dsimp only [W, cosetBankOnlineLogical, cbW, S_tot, bankW, uc] at hlw hs hj ⊢; omega⟩
  let ψSeed := catalyticInputKet uc S_tot cbW W (cosetBankOnlineLogical_le_width R_FIXED u b B W_add2b W_zt2b W_addK)
    (cosetBankSeedKet u)
  let ψSeedCore (x : Fin W → Bool) : ℂ :=
    if ∀ q : Fin W, logW ≤ q.val → x q = false then
      cosetBankSeedKet u (fun i : Fin cbW => x ⟨i.val, i.isLt.trans_le hcb_le_W⟩)
    else 0
  have hStep1 :
      run pSeed (catalyticInputKet uc S_tot cbW W (cosetBankOnlineLogical_le_width R_FIXED u b B W_add2b W_zt2b W_addK)
        (basis fun _ => false)) = ψSeed := by
    have hpre : run pSeed0 (basis fun _ => false) = cleanPrefix (le_refl cbW) (cosetBankSeedKet u) := by
      rw [hpSeed0_act]; funext x; simp [cleanPrefix, relabel, cleanInput]
      apply congrArg (cosetBankSeedKet u); funext q; exact congrArg x (Fin.ext (writePrefixLayout_left_val cbW cbW (le_refl cbW) q).symm)
    have hzero : ∀ x : Fin W → Bool, (∃ j : Fin cbW, x (Fin.castLEEmb hcb_le_W j) = true) →
        catalyticInputKet uc S_tot cbW W (cosetBankOnlineLogical_le_width R_FIXED u b B W_add2b W_zt2b W_addK)
          (basis fun _ => false) x = 0 := by
      intro x ⟨j, hjt⟩
      unfold catalyticInputKet
      split
      · have hne : (fun i : Fin cbW => x ⟨i.val, i.isLt.trans_le hcb_le_W⟩) ≠ (fun _ => false) := by
          intro heq; have := congrFun heq j; dsimp [Fin.castLEEmb, Fin.castLE] at hjt; rw [hjt] at this; cases this
        simp [basis, hne]
      · rfl
    rw [placed_cleanPrefix_prep (le_refl cbW) (Fin.castLEEmb hcb_le_W) pSeed0 (cosetBankSeedKet u) hpre _ hzero]
    funext x
    unfold ψSeed catalyticInputKet
    simp only [hlog_def]
    have hclean0 : cleanPrefix (le_refl cbW) (cosetBankSeedKet u) (x ∘ Fin.castLEEmb hcb_le_W) =
        cosetBankSeedKet u (fun i : Fin cbW => x ⟨i.val, i.isLt.trans_le hcb_le_W⟩) := by
      simp [cleanPrefix, relabel, cleanInput]
      apply congrArg (cosetBankSeedKet u); funext i
      have := writePrefixLayout_left_val cbW cbW (le_refl cbW) i
      exact congrArg x (Fin.ext this)
    rw [hclean0]
    have hnotRange (q : Fin W) (hq : cbW ≤ q.val) : q ∉ Set.range (Fin.castLEEmb hcb_le_W) := by
      rintro ⟨j, hj⟩; have := congrArg Fin.val hj; dsimp [Fin.castLEEmb, Fin.castLE] at this; omega
    have hsc_iff :
        (∀ q : Fin W, logW ≤ q.val → (if q ∈ Set.range (Fin.castLEEmb hcb_le_W) then false else x q) = false) ↔
        (∀ q : Fin W, logW ≤ q.val → x q = false) := by
      constructor
      · intro h q hq
        have hnr := hnotRange q (by dsimp only [logW, cosetBankOnlineLogical] at hq; omega)
        have h1 := h q hq; rw [ite_eq_right hnr] at h1; exact h1
      · intro h q hq
        have hnr := hnotRange q (by dsimp only [logW, cosetBankOnlineLogical] at hq; omega)
        rw [ite_eq_right hnr]; exact h q hq
    by_cases hsc : ∀ q : Fin W, logW ≤ q.val → x q = false
    · rw [ite_eq_left (hsc_iff.mpr hsc), ite_eq_left hsc]
      have hbasis_eq : (basis fun _ : Fin cbW => false)
          (fun i : Fin cbW => if (⟨i.val, i.isLt.trans_le hcb_le_W⟩ : Fin W) ∈ Set.range (Fin.castLEEmb hcb_le_W) then false else x ⟨i.val, i.isLt.trans_le hcb_le_W⟩) = 1 := by
        have hin : ∀ i : Fin cbW, (⟨i.val, i.isLt.trans_le hcb_le_W⟩ : Fin W) ∈ Set.range (Fin.castLEEmb hcb_le_W) :=
          fun i => ⟨i, Fin.ext rfl⟩
        simp [basis, hin]
      rw [hbasis_eq, one_mul]
      apply congrArg (_ * ·); apply Finset.prod_congr rfl; intro s _; apply congrArg (cosetBankKet uc); funext j
      have hnr := hnotRange (bankWire s j) (by dsimp [bankWire]; omega)
      change (if bankWire s j ∈ Set.range (Fin.castLEEmb hcb_le_W) then false else x (bankWire s j)) = x (bankWire s j)
      exact ite_eq_right hnr
    · rw [ite_eq_right (fun h => hsc (hsc_iff.mp h)), ite_eq_right hsc, mul_zero]
  -- Steps 2, 3, 4: `pRepTree ++ pSub ++ pRepTree`!
  have htreeData_le : treeDataW ≤ treeW := by
    have := htreeLog_le; dsimp only [treeLog, sumTreeLogical] at this; omega
  let fTree := repPlacedInvolutive htreeData_le eTree (sumTreeWord u K)
  have hfTree_other (x : Fin W → Bool) (q : Fin W) (hq : q.val < tailSumBase ∨ treeScrBase ≤ q.val) :
      fTree x q = x q := by
    dsimp only [fTree]
    by_cases hex : ∃ (k : Fin K) (i : Fin treeDataW), eTree k ⟨i.val, i.isLt.trans_le htreeData_le⟩ = q
    · obtain ⟨k, i, rfl⟩ := hex
      rw [repPlacedInvolutive_at_data htreeData_le eTree heTree_disj]
      have hi : i.val < u * K := by
        by_contra hge
        have hv : (eTree k ⟨i.val, i.isLt.trans_le htreeData_le⟩).val = tailSumBase + k.val * K + (i.val - u * K) := by
          rw [heTree_val]; dsimp only [treeAddr]; rw [ite_eq_right hge, ite_eq_left i.isLt]
        have htot : k.val * K + (i.val - u * K) < K * K :=
          calc k.val * K + (i.val - u * K) < k.val * K + K := Nat.add_lt_add_left (by have := i.isLt; dsimp only [treeDataW, sumTreeDataWidth] at this; omega) _
            _ = (k.val + 1) * K := by ring
            _ ≤ K * K := Nat.mul_le_mul_right K k.isLt
        dsimp only [treeScrBase] at hq; omega
      simp [sumTreeWord, show ¬ u * K ≤ i.val by omega]
    · exact repPlacedInvolutive_outside htreeData_le eTree (sumTreeWord u K) x q (fun k i hi => hex ⟨k, i, hi⟩)
  have hfTree_tail (x : Fin W → Bool) (k : Fin K) (b' : Fin K) :
      fTree x ⟨tailSumBase + k.val * K + b'.val, by
        have htot : k.val * K + b'.val < K * K :=
          calc k.val * K + b'.val < k.val * K + K := Nat.add_lt_add_left b'.isLt _
            _ = (k.val + 1) * K := by ring
            _ ≤ K * K := Nat.mul_le_mul_right K k.isLt
        rw [hW_eq]; dsimp only [subScrBase, treeScrBase]; omega⟩ =
      xor (x ⟨tailSumBase + k.val * K + b'.val, by
        have htot : k.val * K + b'.val < K * K :=
          calc k.val * K + b'.val < k.val * K + K := Nat.add_lt_add_left b'.isLt _
            _ = (k.val + 1) * K := by ring
            _ ≤ K * K := Nat.mul_le_mul_right K k.isLt
        rw [hW_eq]; dsimp only [subScrBase, treeScrBase]; omega⟩)
        ((∑ i : Fin u, wordVal (fun r : Fin K => x ⟨(cosetBankEquiv u (k, i.succ, r)).val,
          (cosetBankEquiv u (k, i.succ, r)).isLt.trans_le hcb_le_W⟩)).testBit b'.val) := by
    have he : eTree k ⟨u * K + b'.val, by have := htreeLog_le; dsimp only [treeLog, sumTreeLogical, treeDataW, sumTreeDataWidth] at this; omega⟩ =
        ⟨tailSumBase + k.val * K + b'.val, by
          have htot : k.val * K + b'.val < K * K :=
            calc k.val * K + b'.val < k.val * K + K := Nat.add_lt_add_left b'.isLt _
              _ = (k.val + 1) * K := by ring
              _ ≤ K * K := Nat.mul_le_mul_right K k.isLt
          rw [hW_eq]; dsimp only [subScrBase, treeScrBase]; omega⟩ := by
      apply Fin.ext; rw [heTree_val]; dsimp only [treeAddr]
      rw [ite_eq_right (by omega), ite_eq_left (by dsimp only [treeDataW, sumTreeDataWidth]; omega)]; omega
    dsimp only [fTree]
    rw [← he, repPlacedInvolutive_at_data htreeData_le eTree heTree_disj (sumTreeWord u K) x k
      ⟨u * K + b'.val, by show u * K + b'.val < u * K + K; omega⟩]
    simp only [sumTreeWord, show u * K ≤ u * K + b'.val by omega, ↓reduceDIte, Nat.add_sub_cancel_left, he]
    apply congrArg (xor _); apply congrArg (fun n : ℕ => n.testBit b'.val)
    apply Finset.sum_congr rfl; intro i _; apply congrArg wordVal; funext r
    apply congrArg x; apply Fin.ext
    have hlt : i.val * K + r.val < u * K := by
      have hi := Nat.mul_le_mul_right K i.isLt; rw [Nat.succ_mul] at hi; omega
    rw [heTree_val]; dsimp only [treeAddr]; rw [ite_eq_left hlt, cosetBankEquiv_val]
    simp only [Fin.val_succ]; ring
  -- Helper: `pRepTree` step via `run_repProgram_catalytic_perm`!
  have hpRepTree_step (ξ ξCore : Ket (Fin W))
      (hfac : ∀ x, ξ x = (∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j))) * ξCore x)
      (hind : ∀ x y, (∀ q : Fin W, (q.val < cbW ∨ logW ≤ q.val) → x q = y q) → ξCore x = ξCore y)
      (hcl : ∀ x, (∃ q : Fin W, treeScrBase ≤ q.val ∧ q.val < subScrBase ∧ x q = true) → ξCore x = 0) :
      run pRepTree ξ = ξ ∘ fTree := by
    let bankSlot (k : Fin K) (m : Fin treeBanks) : Fin S_tot :=
      ⟨k.val * treeBanks + m.val, by
        have htot : k.val * treeBanks + m.val < K * treeBanks :=
          calc k.val * treeBanks + m.val < k.val * treeBanks + treeBanks := Nat.add_lt_add_left m.isLt _
            _ = (k.val + 1) * treeBanks := by ring
            _ ≤ K * treeBanks := Nat.mul_le_mul_right treeBanks k.isLt
        exact htot⟩
    refine run_repProgram_catalytic_perm htreeLog_le eTree heTree_disj pTree (sumTreeWord u K) hpTree_act
      bankWire bankSlot
      (fun k m₁ m₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [bankSlot] at this; omega))
      (fun k m j => by
        apply Fin.ext; rw [heTree_val]; dsimp only [treeAddr, bankWire, bankSlot]
        have hm : (m.val + 1) * bankW ≤ treeBanks * bankW := Nat.mul_le_mul_right bankW m.isLt
        have hj : m.val * bankW + j.val < (m.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        have hmul : (k.val * treeBanks + m.val) * bankW = k.val * (treeBanks * bankW) + m.val * bankW := by ring
        rw [ite_eq_right (by dsimp only [treeDataW, sumTreeDataWidth]; omega),
            ite_eq_right (by omega),
            ite_eq_left (by dsimp only [treeLog, sumTreeLogical, treeDataW, treeBanks, bankW, uc] at hm hj ⊢; omega)]
        dsimp only [treeDataW, treeBanks, bankW, uc] at hmul ⊢; omega)
      (fun k i s j heq => by
        have hv := congrArg Fin.val heq; rw [heTree_val] at hv; dsimp only [treeAddr, bankWire] at hv
        have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right bankW s.isLt
        have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        by_cases h1 : i.val < u * K
        · simp only [h1, ite_true] at hv
          have hstep : (k.val * (u + 1) + 1) * K + i.val < (k.val + 1) * (u + 1) * K := by
            have : (k.val * (u + 1) + 1) * K + u * K = (k.val + 1) * (u + 1) * K := by ring
            omega
          have hK1 : (k.val + 1) * (u + 1) * K ≤ K * (u + 1) * K :=
            Nat.mul_le_mul_right K (Nat.mul_le_mul_right (u + 1) k.isLt)
          rw [hcb_eq] at hv; omega
        · have hi_lt : i.val < treeDataW := i.isLt
          simp only [h1, hi_lt, ite_false, ite_true] at hv
          dsimp only [tailSumBase, logW, cosetBankOnlineLogical, cbW, S_tot, bankW, uc] at hs hj hv ⊢; omega)
      (fun k s j hnot m hm heq => by
        have hv := congrArg Fin.val heq; rw [heTree_val] at hv; dsimp only [treeAddr, bankWire] at hv
        have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right bankW s.isLt
        have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        have h1 : ¬ m.val < u * K := by dsimp only [treeDataW, sumTreeDataWidth] at hm; omega
        have h2 : ¬ m.val < treeDataW := by omega
        by_cases h3 : m.val < treeLog
        · simp only [h1, h2, h3, ite_false, ite_true] at hv
          have hbw_pos : 0 < bankW := by dsimp only [bankW, uc]; rw [hbankW]; exact Nat.mul_pos (Nat.mul_pos (by omega) hB2_pos) (by omega)
          have ho : m.val - treeDataW < treeBanks * bankW := by
            dsimp only [treeLog, sumTreeLogical, treeDataW, treeBanks, bankW, uc] at h3 ⊢; omega
          let mVal := (m.val - treeDataW) / bankW
          have hm_lt : mVal < treeBanks := (Nat.div_lt_iff_lt_mul hbw_pos).mpr ho
          have hm_mod : (m.val - treeDataW) % bankW < bankW := Nat.mod_lt _ hbw_pos
          have hmul : k.val * (treeBanks * bankW) + (m.val - treeDataW) =
              (k.val * treeBanks + mVal) * bankW + (m.val - treeDataW) % bankW := by
            have hdm := Nat.div_add_mod (m.val - treeDataW) bankW
            rw [Nat.mul_comm] at hdm; dsimp only [mVal] at *; rw [Nat.add_mul, Nat.mul_assoc]; omega
          have hdiv_eq : k.val * treeBanks + mVal = s.val := by
            have hq : (k.val * treeBanks + mVal) * bankW + (m.val - treeDataW) % bankW = s.val * bankW + j.val := by omega
            have h1 := congrArg (· / bankW) hq
            rw [Nat.mul_comm _ bankW, Nat.mul_add_div hbw_pos, Nat.div_eq_of_lt hm_mod, Nat.add_zero,
                Nat.mul_comm _ bankW, Nat.mul_add_div hbw_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at h1
            exact h1
          exact hnot ⟨mVal, hm_lt⟩ (Fin.ext hdiv_eq)
        · simp only [h1, h2, h3, ite_false] at hv
          dsimp only [treeScrBase, tailSumBase, logW, cosetBankOnlineLogical, cbW, S_tot, bankW, uc] at *; omega)
      ξ ξCore hfac
      (fun x y hxy hsc => by
        apply hind x y; intro q hq
        by_cases hts : treeScrBase ≤ q.val ∧ q.val < subScrBase
        · have hscr_pos : 0 < treeScr := Nat.pos_of_ne_zero fun h0 => by
            dsimp only [subScrBase] at hts; simp [h0] at hts; omega
          let off := q.val - treeScrBase
          have hoff : off < K * treeScr := by dsimp only [subScrBase] at hts; omega
          let k : Fin K := ⟨off / treeScr, (Nat.div_lt_iff_lt_mul hscr_pos).mpr hoff⟩
          let m : Fin treeW := ⟨treeLog + off % treeScr, by
            have hmod := Nat.mod_lt off hscr_pos; have htl := htreeLog_le; dsimp only [treeScr] at hmod ⊢; omega⟩
          have heq : eTree k m = q := by
            apply Fin.ext; rw [heTree_val]; dsimp only [treeAddr, k, m]
            rw [ite_eq_right (by dsimp only [treeLog, sumTreeLogical, treeDataW, sumTreeDataWidth]; omega),
                ite_eq_right (by dsimp only [treeLog, sumTreeLogical, treeDataW]; omega),
                ite_eq_right (by omega), Nat.add_sub_cancel_left]
            have hdm := Nat.div_add_mod off treeScr; rw [Nat.mul_comm] at hdm; dsimp only [off] at *; omega
          rw [← heq]; exact hsc k m (by dsimp only [m, treeLog, sumTreeLogical, treeDataW, treeBanks, bankW, uc]; omega)
        · apply hxy q; intro k m hm heq
          have hv := congrArg Fin.val heq; rw [heTree_val] at hv; dsimp only [treeAddr] at hv
          have h1 : ¬ m.val < u * K := by dsimp only [treeDataW, sumTreeDataWidth] at hm; omega
          have h2 : ¬ m.val < treeDataW := by omega
          by_cases h3 : m.val < treeLog
          · simp only [h1, h2, h3, ite_false, ite_true] at hv
            have hsub : m.val - treeDataW < treeBanks * bankW := by
              dsimp only [treeLog, sumTreeLogical, treeDataW, treeBanks, bankW, uc] at h3 ⊢; omega
            have htot : k.val * (treeBanks * bankW) + (m.val - treeDataW) < S_tot * bankW :=
              calc k.val * (treeBanks * bankW) + (m.val - treeDataW)
                  < k.val * (treeBanks * bankW) + treeBanks * bankW := Nat.add_lt_add_left hsub _
                _ = (k.val + 1) * (treeBanks * bankW) := by ring
                _ ≤ K * (treeBanks * bankW) := Nat.mul_le_mul_right _ k.isLt
                _ = S_tot * bankW := by unfold S_tot cosetBankOnlineBanks treeBanks; ring
            dsimp only [logW, cosetBankOnlineLogical, cbW, S_tot, bankW, uc] at hq htot hv ⊢; omega
          · simp only [h1, h2, h3, ite_false] at hv
            have hsub : m.val - treeLog < treeScr := by dsimp only [treeScr]; have := m.isLt; omega
            have htot : k.val * treeScr + (m.val - treeLog) < K * treeScr :=
              calc k.val * treeScr + (m.val - treeLog) < k.val * treeScr + treeScr := Nat.add_lt_add_left hsub _
                _ = (k.val + 1) * treeScr := by ring
                _ ≤ K * treeScr := Nat.mul_le_mul_right treeScr k.isLt
            dsimp only [subScrBase] at hts; omega)
      (fun x ⟨k, m, hm, hxt⟩ => by
        apply hcl x; refine ⟨eTree k m, ?_, ?_, hxt⟩
        · rw [heTree_val]; dsimp only [treeAddr]
          have hcl' : treeLog ≤ m.val := hm
          rw [ite_eq_right (by dsimp only [treeLog, sumTreeLogical, treeDataW, sumTreeDataWidth] at hcl'; omega),
              ite_eq_right (by dsimp only [treeLog, sumTreeLogical, treeDataW] at hcl'; omega),
              ite_eq_right (by omega)]
          omega
        · rw [heTree_val]; dsimp only [treeAddr]
          have hcl' : treeLog ≤ m.val := hm
          rw [ite_eq_right (by dsimp only [treeLog, sumTreeLogical, treeDataW, sumTreeDataWidth] at hcl'; omega),
              ite_eq_right (by dsimp only [treeLog, sumTreeLogical, treeDataW] at hcl'; omega),
              ite_eq_right (by omega)]
          have hsub : m.val - treeLog < treeScr := by dsimp only [treeScr]; have := m.isLt; omega
          have htot : k.val * treeScr + (m.val - treeLog) < K * treeScr :=
            calc k.val * treeScr + (m.val - treeLog) < k.val * treeScr + treeScr := Nat.add_lt_add_left hsub _
              _ = (k.val + 1) * treeScr := by ring
              _ ≤ K * treeScr := Nat.mul_le_mul_right treeScr k.isLt
          dsimp only [subScrBase]; omega)
  have hψSeed_fac (x : Fin W → Bool) :
      ψSeed x = (∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j))) * ψSeedCore x := by
    unfold ψSeed catalyticInputKet ψSeedCore
    simp only [hlog_def]
    by_cases hsc : ∀ q : Fin W, logW ≤ q.val → x q = false
    · rw [ite_eq_left hsc, ite_eq_left hsc, mul_comm]
    · rw [ite_eq_right hsc, ite_eq_right hsc, mul_zero]
  -- Step 2: `run pRepTree ψSeed = ψSeed ∘ fTree`
  have hStep2 : run pRepTree ψSeed = ψSeed ∘ fTree :=
    hpRepTree_step ψSeed ψSeedCore hψSeed_fac
      (fun x y hxy => by
        dsimp only [ψSeedCore]
        have hiff : (∀ q : Fin W, logW ≤ q.val → x q = false) ↔ (∀ q : Fin W, logW ≤ q.val → y q = false) := by
          constructor <;> intro h q hq <;> [rw [← hxy q (Or.inr hq)]; rw [hxy q (Or.inr hq)]] <;> exact h q hq
        by_cases hx : ∀ q : Fin W, logW ≤ q.val → x q = false
        · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]; apply congrArg (cosetBankSeedKet u); funext i; exact hxy _ (Or.inl i.isLt)
        · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (hiff.mpr hy))])
      (fun x ⟨q, hq1, _, hxt⟩ => by
        dsimp only [ψSeedCore]
        have hno : ¬ ∀ q' : Fin W, logW ≤ q'.val → x q' = false := fun h => by
          have := h q (by dsimp only [treeScrBase, tailSumBase] at hq1; omega); rw [hxt] at this; cases this
        rw [ite_eq_right hno])
  -- Step 3: `run pSub (ψSeed ∘ fTree) = (ψSeed ∘ fTree) ∘ fSub`
  let fSub := modPow2BankSubInv (W := W) (K := K) (R := K)
    (fun k => tailSumBase + k * K) (fun k => k * (u + 1) * K) id
    (fun k hk => by
      have htot : k * K + K ≤ K * K := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K hk
      rw [hW_eq]; dsimp only [subScrBase, treeScrBase]; omega)
    (fun k hk => by
      have h1 : k * (u + 1) * K + K ≤ (k + 1) * (u + 1) * K := by
        have : (k + 1) * (u + 1) * K = k * (u + 1) * K + u * K + K := by ring
        omega
      have h2 : (k + 1) * (u + 1) * K ≤ K * (u + 1) * K :=
        Nat.mul_le_mul_right K (Nat.mul_le_mul_right (u + 1) hk)
      rw [hcb_eq] at hcb_le_W; omega)
    (fun k hk => hk)
  have hfSub_other (x : Fin W → Bool) (q : Fin W)
      (hq : ¬ ∃ (k : Fin K) (b' : Fin K), b'.val ≤ k.val ∧ k.val * (u + 1) * K + b'.val = q.val) :
      fSub x q = x q := by
    unfold fSub modPow2BankSubInv; exact dite_eq_right hq
  have hStep3 : run pSub (ψSeed ∘ fTree) = (ψSeed ∘ fTree) ∘ fSub := by
    apply hpSub_act (ψSeed ∘ fTree)
    intro x h
    simp only [Function.comp_apply, ψSeed]
    rcases h with ⟨q, hq1, _, hxt⟩ | ⟨k, b', hbk, hxt⟩
    · refine catalyticInputKet_eq_zero_of_scratch _ _ _ q
        (by rw [hlog_def]; dsimp only [subScrBase, treeScrBase, tailSumBase] at hq1; omega) ?_
      rw [hfTree_other x q (Or.inr (by dsimp only [subScrBase] at hq1; omega)), hxt]
    · -- High bit `b' > k` in row 0 of slice `k` is `true` → `cosetBankSeedKet u` vanishes!
      unfold catalyticInputKet
      split
      · have hseed0 : cosetBankSeedKet u (fun i : Fin cbW => fTree x ⟨i.val, i.isLt.trans_le hcb_le_W⟩) = 0 := by
          unfold cosetBankSeedKet
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          unfold ShorCountingSeed.paddedSeed
          have hno : ¬ ∀ (row : Fin (u + 1)) (b'' : Fin K), k.val < b''.val →
              fTree x ⟨(cosetBankEquiv u (k, row, b'')).val, (cosetBankEquiv u (k, row, b'')).isLt.trans_le hcb_le_W⟩ = false := by
            intro hall
            have h0 := hall 0 b' hbk
            have heq_q : (⟨(cosetBankEquiv u (k, 0, b')).val, (cosetBankEquiv u (k, 0, b')).isLt.trans_le hcb_le_W⟩ : Fin W) =
                ⟨k.val * (u + 1) * K + b'.val, by
                  have h1 : k.val * (u + 1) * K + b'.val < (k.val + 1) * (u + 1) * K := by
                    have : (k.val + 1) * (u + 1) * K = k.val * (u + 1) * K + u * K + K := by ring
                    omega
                  have h2 : (k.val + 1) * (u + 1) * K ≤ K * (u + 1) * K :=
                    Nat.mul_le_mul_right K (Nat.mul_le_mul_right (u + 1) k.isLt)
                  rw [hcb_eq] at hcb_le_W; omega⟩ := by
              apply Fin.ext; rw [cosetBankEquiv_val]; simp [K]
            rw [hfTree_other x _ (Or.inl (by
              have := (cosetBankEquiv u (k, 0, b')).isLt
              dsimp only [tailSumBase, logW, cosetBankOnlineLogical, cbW] at *; omega)), heq_q, hxt] at h0
            cases h0
          exact ite_eq_right hno
        rw [hseed0, zero_mul]
      · rfl
  -- Helper: `fSub` ONLY touches row 0 (`k * (u + 1) * K + b'`, `b' ≤ k`), NEVER banks, NEVER scratch, NEVER rows `1..u`!
  have hfSub_not_row0 (k : Fin K) (b' : Fin K) (hbk : b'.val ≤ k.val) :
      k.val * (u + 1) * K + b'.val < cbW := by
    have h1 : k.val * (u + 1) * K + b'.val < (k.val + 1) * (u + 1) * K := by
      have : (k.val + 1) * (u + 1) * K = k.val * (u + 1) * K + u * K + K := by ring
      omega
    have h2 : (k.val + 1) * (u + 1) * K ≤ K * (u + 1) * K :=
      Nat.mul_le_mul_right K (Nat.mul_le_mul_right (u + 1) k.isLt)
    rw [hcb_eq]; omega
  -- Step 4: `run pRepTree ((ψSeed ∘ fTree) ∘ fSub) = ((ψSeed ∘ fTree) ∘ fSub) ∘ fTree`!
  have hStep4 : run pRepTree ((ψSeed ∘ fTree) ∘ fSub) = ((ψSeed ∘ fTree) ∘ fSub) ∘ fTree := by
    refine hpRepTree_step ((ψSeed ∘ fTree) ∘ fSub) ((ψSeedCore ∘ fTree) ∘ fSub)
      (fun x => by
        simp only [Function.comp_apply, hψSeed_fac]
        apply congrArg (· * ψSeedCore (fTree (fSub x)))
        apply Finset.prod_congr rfl; intro s _; apply congrArg (cosetBankKet uc); funext j
        have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right bankW s.isLt
        have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        rw [hfTree_other _ _ (Or.inl (by dsimp only [bankWire, tailSumBase, logW, cosetBankOnlineLogical, cbW, S_tot, bankW, uc] at hs hj ⊢; omega)),
            hfSub_other x _ (by rintro ⟨k, b', hbk, heq⟩; have := hfSub_not_row0 k b' hbk; dsimp [bankWire] at heq; omega)])
      (fun x y hxy => by
        simp only [Function.comp_apply, ψSeedCore]
        have hSub (q : Fin W) (hq : q.val < cbW ∨ logW ≤ q.val) : fSub x q = fSub y q := by
          unfold fSub modPow2BankSubInv
          split
          · rename_i hex
            apply congrArg (fun n : ℕ => n.testBit hex.choose_spec.choose.val)
            apply congrArg₂ (· + ·)
            · apply congrArg wordVal; funext j; apply hxy; left
              have := hfSub_not_row0 hex.choose ⟨j.val, j.isLt.trans_le hex.choose.isLt⟩
                (by dsimp only; have h1 : j.val < hex.choose.val + 1 := j.isLt; dsimp only [id] at h1; omega)
              dsimp at this ⊢; exact this
            · apply congrArg wordVal; funext j; apply hxy; right; dsimp only [tailSumBase]; omega
          · exact hxy q hq
        have hTr (q : Fin W) (hq : q.val < cbW ∨ logW ≤ q.val) : fTree (fSub x) q = fTree (fSub y) q := by
          by_cases hts : tailSumBase ≤ q.val ∧ q.val < treeScrBase
          · have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by
              dsimp only [treeScrBase] at hts; simp [h0] at hts; omega
            let off := q.val - tailSumBase
            have hoff : off < K * K := by dsimp only [treeScrBase] at hts; omega
            let k : Fin K := ⟨off / K, (Nat.div_lt_iff_lt_mul hKpos).mpr hoff⟩
            let b' : Fin K := ⟨off % K, Nat.mod_lt _ hKpos⟩
            have hq_eq : q = ⟨tailSumBase + k.val * K + b'.val, by
              have htot : k.val * K + b'.val < K * K :=
                calc k.val * K + b'.val < k.val * K + K := Nat.add_lt_add_left b'.isLt _
                  _ = (k.val + 1) * K := by ring
                  _ ≤ K * K := Nat.mul_le_mul_right K k.isLt
              rw [hW_eq]; dsimp only [subScrBase, treeScrBase]; omega⟩ := by
              apply Fin.ext; dsimp only [k, b']; have hdm := Nat.div_add_mod off K; rw [Nat.mul_comm] at hdm; dsimp only [off] at *; omega
            rw [hq_eq, hfTree_tail (fSub x) k b', hfTree_tail (fSub y) k b',
                hSub _ (Or.inr (by dsimp only [tailSumBase]; omega))]
            apply congrArg (xor _); apply congrArg (fun n : ℕ => n.testBit b'.val)
            apply Finset.sum_congr rfl; intro i _; apply congrArg wordVal; funext r
            exact hSub _ (Or.inl (cosetBankEquiv u (k, i.succ, r)).isLt)
          · rw [hfTree_other (fSub x) q (by omega), hfTree_other (fSub y) q (by omega)]; exact hSub q hq
        have hiff : (∀ q : Fin W, logW ≤ q.val → fTree (fSub x) q = false) ↔
            (∀ q : Fin W, logW ≤ q.val → fTree (fSub y) q = false) := by
          constructor <;> intro h q hq <;> [rw [← hTr q (Or.inr hq)]; rw [hTr q (Or.inr hq)]] <;> exact h q hq
        by_cases hx : ∀ q : Fin W, logW ≤ q.val → fTree (fSub x) q = false
        · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
          apply congrArg (cosetBankSeedKet u); funext i; exact hTr _ (Or.inl i.isLt)
        · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (hiff.mpr hy))])
      (fun x ⟨q, hq1, _, hxt⟩ => by
        simp only [Function.comp_apply, ψSeedCore]
        have hno : ¬ ∀ q' : Fin W, logW ≤ q'.val → fTree (fSub x) q' = false := fun h => by
          have := h q (by dsimp only [treeScrBase, tailSumBase] at hq1; omega)
          rw [hfTree_other _ q (Or.inr hq1),
              hfSub_other x q (by rintro ⟨k, b', hbk, heq⟩; have := hfSub_not_row0 k b' hbk
                                  dsimp only [treeScrBase, tailSumBase, logW, cosetBankOnlineLogical] at hq1; omega),
              hxt] at this
          cases this
        rw [ite_eq_right hno])
  -- Chain Steps 1–4 and apply `cosetBankSeedKet_add_tail_eq`!
  change run p (catalyticInputKet uc S_tot cbW W (cosetBankOnlineLogical_le_width R_FIXED u b B W_add2b W_zt2b W_addK)
    (basis fun _ => false)) = _
  simp only [p, run_append, hStep1, hStep2, hStep3, hStep4]
  funext x; simp only [Function.comp_apply]
  let x1 := fTree x
  let x2 := fSub x1
  let x3 := fTree x2
  -- Show `fSub` never touches rows `1..u` (`cosetBankEquiv u (k, i.succ, r)`)!
  have hfSub_tail_row (y : Fin W → Bool) (k : Fin K) (i : Fin u) (r : Fin K) :
      fSub y ⟨(cosetBankEquiv u (k, i.succ, r)).val, (cosetBankEquiv u (k, i.succ, r)).isLt.trans_le hcb_le_W⟩ =
      y ⟨(cosetBankEquiv u (k, i.succ, r)).val, (cosetBankEquiv u (k, i.succ, r)).isLt.trans_le hcb_le_W⟩ := by
    apply hfSub_other
    rintro ⟨k', b', _, heq⟩
    rw [cosetBankEquiv_val] at heq
    simp only [Fin.val_succ] at heq
    have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := r.isLt; omega)
    let kv := k.val; let k'v := k'.val; let iv := i.val; let bv := b'.val; let rv := r.val
    have hbv : bv < K := b'.isLt
    have hrv : rv < K := r.isLt
    have hiv : iv + 1 < u + 1 := i.succ.isLt
    have heq' : k'v * (u + 1) * K + bv = (kv * (u + 1) + (iv + 1)) * K + rv := heq
    have hdiv := congrArg (· / K) heq'
    rw [Nat.mul_comm _ K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hbv,
        Nat.mul_comm _ K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hrv] at hdiv
    simp only [Nat.add_zero] at hdiv
    have hmod := congrArg (· % (u + 1)) hdiv
    rw [Nat.mul_comm k'v, Nat.mul_mod_right, Nat.mul_comm kv, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hiv] at hmod
    exact Nat.succ_ne_zero iv hmod.symm
  -- Therefore `x3` equals `x` everywhere outside row 0 (`[0, cbW)`), in particular on ALL scratch and banks!
  have hx3_ge_cbW (q : Fin W) (hq : cbW ≤ q.val) : x3 q = x q := by
    by_cases hts : tailSumBase ≤ q.val ∧ q.val < treeScrBase
    · have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by
        dsimp only [treeScrBase] at hts; simp [h0] at hts; omega
      let off := q.val - tailSumBase
      have hoff : off < K * K := by dsimp only [treeScrBase] at hts; omega
      let k : Fin K := ⟨off / K, (Nat.div_lt_iff_lt_mul hKpos).mpr hoff⟩
      let b' : Fin K := ⟨off % K, Nat.mod_lt _ hKpos⟩
      have hq_eq : q = ⟨tailSumBase + k.val * K + b'.val, by
        have htot : k.val * K + b'.val < K * K :=
          calc k.val * K + b'.val < k.val * K + K := Nat.add_lt_add_left b'.isLt _
            _ = (k.val + 1) * K := by ring
            _ ≤ K * K := Nat.mul_le_mul_right K k.isLt
        rw [hW_eq]; dsimp only [subScrBase, treeScrBase]; omega⟩ := by
        apply Fin.ext; dsimp only [k, b']; have hdm := Nat.div_add_mod off K; rw [Nat.mul_comm] at hdm; dsimp only [off] at *; omega
      rw [hq_eq]
      dsimp [x3, x2, x1]
      rw [hfTree_tail (fSub (fTree x)) k b',
          hfSub_other (fTree x) _ (by rintro ⟨k', b'', hbk, heq⟩; have := hfSub_not_row0 k' b'' hbk
                                      dsimp only [tailSumBase, logW, cosetBankOnlineLogical] at heq; omega),
          hfTree_tail x k b']
      have hrows (i : Fin u) (r : Fin K) :
          fSub (fTree x) ⟨(cosetBankEquiv u (k, i.succ, r)).val, (cosetBankEquiv u (k, i.succ, r)).isLt.trans_le hcb_le_W⟩ =
          x ⟨(cosetBankEquiv u (k, i.succ, r)).val, (cosetBankEquiv u (k, i.succ, r)).isLt.trans_le hcb_le_W⟩ := by
        rw [hfSub_tail_row (fTree x) k i r,
            hfTree_other x _ (Or.inl (by
              have := (cosetBankEquiv u (k, i.succ, r)).isLt
              dsimp only [tailSumBase, logW, cosetBankOnlineLogical, cbW] at *; omega))]
      simp_rw [hrows]
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp [x3, x2, x1]
      rw [hfTree_other _ q (by omega),
          hfSub_other _ q (by rintro ⟨k', b'', hbk, heq⟩; have := hfSub_not_row0 k' b'' hbk; omega),
          hfTree_other x q (by omega)]
  unfold ψSeed catalyticInputKet
  have hlog_def2 : cosetBankWidth u + cosetBankOnlineBanks R_FIXED u B * cosetBankWidth (B * B - 1) = logW := rfl
  simp only [hlog_def, hlog_def2]
  have hsc_iff : (∀ q : Fin W, logW ≤ q.val → x3 q = false) ↔ (∀ q : Fin W, logW ≤ q.val → x q = false) := by
    constructor <;> intro h q hq <;>
      [rw [← hx3_ge_cbW q (by dsimp only [logW, cosetBankOnlineLogical] at hq; omega)];
       rw [hx3_ge_cbW q (by dsimp only [logW, cosetBankOnlineLogical] at hq; omega)]] <;> exact h q hq
  by_cases hsc : ∀ q : Fin W, logW ≤ q.val → x q = false
  · rw [ite_eq_left (hsc_iff.mpr hsc), ite_eq_left hsc]
    have hbanks :
        (∏ s : Fin S_tot, cosetBankKet uc (fun j => x3 (bankWire s j))) =
        ∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j)) := by
      apply Finset.prod_congr rfl; intro s _; apply congrArg (cosetBankKet uc); funext j
      exact hx3_ge_cbW (bankWire s j) (by dsimp [bankWire]; omega)
    change _ * (∏ s : Fin S_tot, cosetBankKet uc (fun j => x3 (bankWire s j))) =
        _ * (∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j)))
    rw [hbanks]
    apply congrArg (· * _)
    -- Finally prove `cosetBankSeedKet u (x3 |_[0,cbW)) = cosetBankKet u (x |_[0,cbW))` via `cosetBankSeedKet_add_tail_eq`!
    let xCB : Fin cbW → Bool := fun i => x ⟨i.val, i.isLt.trans_le hcb_le_W⟩
    rw [← cosetBankSeedKet_add_tail_eq u xCB]
    -- Show that if any high bit `b' > k` in any slice `k` of `xCB` is true, BOTH sides are 0;
    -- otherwise `x3` on `[0, cbW)` equals the exact `add_tail` argument of `cosetBankSeedKet_add_tail_eq`!
    by_cases hpadAll : ∀ (k : Fin K) (row : Fin (u + 1)) (b' : Fin K), k.val < b'.val →
        xCB (cosetBankEquiv u (k, row, b')) = false
    · apply congrArg (cosetBankSeedKet u)
      funext q
      obtain ⟨⟨k, row, b'⟩, rfl⟩ := (cosetBankEquiv u).surjective q
      change _ = (fun idx : Fin K × Fin (u + 1) × Fin K =>
        if idx.2.1.val = 0 ∧ idx.2.2.val ≤ idx.1.val then
          ((wordVal fun j : Fin (idx.1.val + 1) =>
              xCB (cosetBankEquiv u (idx.1, 0, ⟨j.val, j.isLt.trans_le idx.1.isLt⟩))) +
           ∑ i : Fin u, wordVal fun j : Fin (idx.1.val + 1) =>
              xCB (cosetBankEquiv u (idx.1, i.succ, ⟨j.val, j.isLt.trans_le idx.1.isLt⟩))).testBit idx.2.2.val
        else xCB (cosetBankEquiv u (k, row, b'))) ((cosetBankEquiv u).symm (cosetBankEquiv u (k, row, b')))
      rw [Equiv.symm_apply_apply]
      dsimp only
      have hq_lt : (cosetBankEquiv u (k, row, b')).val < tailSumBase := by
        have := (cosetBankEquiv u (k, row, b')).isLt
        dsimp only [tailSumBase, logW, cosetBankOnlineLogical, cbW] at *; omega
      rw [hfTree_other _ _ (Or.inl hq_lt)]
      by_cases hr0 : row.val = 0 ∧ b'.val ≤ k.val
      · rw [ite_eq_left hr0]
        have hq_val : (cosetBankEquiv u (k, row, b')).val = k.val * (u + 1) * K + b'.val := by
          rw [cosetBankEquiv_val, hr0.1]; simp [K]
        have htgt_uniq : ∀ {k₁ k₂ : Fin K} {b₁ b₂ : Fin K},
            k₁.val * (u + 1) * K + b₁.val = k₂.val * (u + 1) * K + b₂.val → k₁ = k₂ ∧ b₁ = b₂ := by
          intro k₁ k₂ b₁ b₂ heq
          have h1 : k₁.val * ((u + 1) * K) + b₁.val = k₂.val * ((u + 1) * K) + b₂.val := by
            rw [← mul_assoc, ← mul_assoc]; exact heq
          have hb1 : b₁.val < (u + 1) * K := by have := b₁.isLt; rw [Nat.add_mul, Nat.one_mul]; omega
          have hb2 : b₂.val < (u + 1) * K := by have := b₂.isLt; rw [Nat.add_mul, Nat.one_mul]; omega
          have hk_eq : k₁.val = k₂.val := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := Nat.mul_le_mul_right ((u + 1) * K) hlt; rw [Nat.succ_mul] at this; omega
            · have := Nat.mul_le_mul_right ((u + 1) * K) hgt; rw [Nat.succ_mul] at this; omega
          exact ⟨Fin.ext hk_eq, Fin.ext (by rw [hk_eq] at h1; omega)⟩
        dsimp only [fSub]
        rw [modPow2BankSubInv_at _ _ _ _ _ _ htgt_uniq (fTree x) k b' hr0.2 _ hq_val.symm]
        dsimp only [id]
        have hbit_mod (a b'' : ℕ) (hmod : a % 2 ^ (k.val + 1) = b'' % 2 ^ (k.val + 1)) :
            a.testBit b'.val = b''.testBit b'.val := by
          have h1 := Nat.testBit_mod_two_pow a (k.val + 1) b'.val
          have h2 := Nat.testBit_mod_two_pow b'' (k.val + 1) b'.val
          simp only [show b'.val < k.val + 1 by omega, decide_true, Bool.true_and] at h1 h2
          rw [← h1, ← h2, hmod]
        apply hbit_mod
        -- First word: `fTree x` on row 0 of slice `k` equals `xCB` on row 0 of slice `k`!
        have hw1 : (fun j : Fin (k.val + 1) => fTree x ⟨k.val * (u + 1) * K + j.val, by
            have := hfSub_not_row0 k ⟨j.val, j.isLt.trans_le k.isLt⟩ (by dsimp only; have := j.isLt; omega); exact this.trans_le hcb_le_W⟩) =
            (fun j : Fin (k.val + 1) => xCB (cosetBankEquiv u (k, 0, ⟨j.val, j.isLt.trans_le k.isLt⟩))) := by
          funext j
          rw [hfTree_other x _ (Or.inl (by
            have := hfSub_not_row0 k ⟨j.val, j.isLt.trans_le k.isLt⟩ (by dsimp only; have := j.isLt; omega)
            dsimp only [tailSumBase, logW, cosetBankOnlineLogical] at *; omega))]
          apply congrArg x; apply Fin.ext; rw [cosetBankEquiv_val]; simp [K]
        -- Second word: `fTree x` on `tailSumBase + k * K + j` is bit `j` of the `K`-bit tail sum!
        have hw2 : wordVal (fun j : Fin (k.val + 1) => fTree x ⟨tailSumBase + k.val * K + j.val, by
            have htot : k.val * K + j.val < K * K :=
              calc k.val * K + j.val < k.val * K + K := Nat.add_lt_add_left (j.isLt.trans_le k.isLt) _
                _ = (k.val + 1) * K := by ring
                _ ≤ K * K := Nat.mul_le_mul_right K k.isLt
            rw [hW_eq]; dsimp only [subScrBase, treeScrBase]; omega⟩) =
            (∑ i : Fin u, wordVal (fun j : Fin (k.val + 1) =>
              xCB (cosetBankEquiv u (k, i.succ, ⟨j.val, j.isLt.trans_le k.isLt⟩)))) % 2 ^ (k.val + 1) := by
          rw [← wordVal_of_testBit]
          apply congrArg wordVal; funext j
          rw [hfTree_tail x k ⟨j.val, j.isLt.trans_le k.isLt⟩,
              hsc _ (by dsimp only [tailSumBase]; omega), Bool.false_xor]
          apply congrArg (fun n : ℕ => n.testBit j.val); apply Finset.sum_congr rfl; intro i _
          -- Since `hpadAll` says all bits `r > k` of row `i.succ` are `false`, full `K`-bit `wordVal` equals `(k + 1)`-bit `wordVal`!
          unfold wordVal
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin K => r.val < k.val + 1)]
          have hz : (∑ r ∈ Finset.univ.filter (fun r : Fin K => ¬ r.val < k.val + 1),
              (x ⟨(cosetBankEquiv u (k, i.succ, r)).val, (cosetBankEquiv u (k, i.succ, r)).isLt.trans_le hcb_le_W⟩).toNat * 2 ^ r.val) = 0 :=
            Finset.sum_eq_zero fun r hr => by
              have hgt : k.val < r.val := by have := (Finset.mem_filter.mp hr).2; omega
              have hf := hpadAll k i.succ r hgt
              dsimp [xCB] at hf; rw [hf]; simp
          rw [hz, Nat.add_zero]
          refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b'' _ h; exact Fin.ext (congrArg (Fin.val : Fin (k.val + 1) → ℕ) h)
          · intro j' _; exact ⟨⟨j'.val, j'.isLt.trans_le k.isLt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j'.isLt, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hw1, hw2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      · rw [ite_eq_right hr0]
        have hno : ¬ ∃ (k' : Fin K) (b'' : Fin K), b''.val ≤ k'.val ∧
            k'.val * (u + 1) * K + b''.val = (cosetBankEquiv u (k, row, b')).val := by
          rintro ⟨k', b'', hbk, heq⟩
          rw [cosetBankEquiv_val] at heq
          have h1 : k'.val * ((u + 1) * K) + b''.val = k.val * ((u + 1) * K) + (row.val * K + b'.val) := by
            rw [← mul_assoc, ← mul_assoc, ← add_assoc, ← add_mul]; exact heq
          have hlt1 : b''.val < (u + 1) * K := by have := b''.isLt; rw [Nat.add_mul, Nat.one_mul]; omega
          have hlt2 : row.val * K + b'.val < (u + 1) * K :=
            calc row.val * K + b'.val < row.val * K + K := Nat.add_lt_add_left b'.isLt _
              _ = (row.val + 1) * K := by ring
              _ ≤ (u + 1) * K := Nat.mul_le_mul_right K row.isLt
          have hk_eq : k'.val = k.val := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := Nat.mul_le_mul_right ((u + 1) * K) hlt; rw [Nat.succ_mul] at this; omega
            · have := Nat.mul_le_mul_right ((u + 1) * K) hgt; rw [Nat.succ_mul] at this; omega
          have hrb : b''.val = row.val * K + b'.val := by rw [hk_eq] at h1; omega
          have hr_zero : row.val = 0 := by
            by_contra hne; have : 1 * K ≤ row.val * K := Nat.mul_le_mul_right K (Nat.pos_of_ne_zero hne); omega
          exact hr0 ⟨hr_zero, by omega⟩
        rw [hfSub_other _ _ hno, hfTree_other x _ (Or.inl hq_lt)]
    · -- Some high bit `b' > k` in some slice `k` is `true` → BOTH sides equal `0`!
      have hpadEx : ∃ k row b', k.val < b'.val ∧ xCB (cosetBankEquiv u (k, row, b')) ≠ false := by
        by_contra hno
        exact hpadAll fun k row b' hgt => by
          by_contra hne; exact hno ⟨k, row, b', hgt, hne⟩
      obtain ⟨k, row, b', hgt, hne⟩ := hpadEx
      have hxt : xCB (cosetBankEquiv u (k, row, b')) = true := by
        cases h : xCB (cosetBankEquiv u (k, row, b'))
        · exact (hne h).elim
        · rfl
      have hno_sub : ¬ ∃ (k' : Fin K) (b'' : Fin K), b''.val ≤ k'.val ∧
          k'.val * (u + 1) * K + b''.val = (cosetBankEquiv u (k, row, b')).val := by
        rintro ⟨k', b'', hbk, heq⟩
        rw [cosetBankEquiv_val] at heq
        have h1 : k'.val * ((u + 1) * K) + b''.val = k.val * ((u + 1) * K) + (row.val * K + b'.val) := by
          rw [← mul_assoc, ← mul_assoc, ← add_assoc, ← add_mul]; exact heq
        have hlt1 : b''.val < (u + 1) * K := by have := b''.isLt; rw [Nat.add_mul, Nat.one_mul]; omega
        have hlt2 : row.val * K + b'.val < (u + 1) * K :=
          calc row.val * K + b'.val < row.val * K + K := Nat.add_lt_add_left b'.isLt _
            _ = (row.val + 1) * K := by ring
            _ ≤ (u + 1) * K := Nat.mul_le_mul_right K row.isLt
        have hk_eq : k'.val = k.val := by
          by_contra hne'; rcases lt_or_gt_of_ne hne' with hlt | hgt'
          · have := Nat.mul_le_mul_right ((u + 1) * K) hlt; rw [Nat.succ_mul] at this; omega
          · have := Nat.mul_le_mul_right ((u + 1) * K) hgt'; rw [Nat.succ_mul] at this; omega
        have hrb : b''.val = row.val * K + b'.val := by rw [hk_eq] at h1; omega
        omega
      have hlhs : cosetBankSeedKet u (fun i : Fin cbW => x3 ⟨i.val, i.isLt.trans_le hcb_le_W⟩) = 0 := by
        unfold cosetBankSeedKet
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        unfold ShorCountingSeed.paddedSeed
        have hno : ¬ ∀ (r : Fin (u + 1)) (b'' : Fin K), k.val < b''.val →
            x3 ⟨(cosetBankEquiv u (k, r, b'')).val, (cosetBankEquiv u (k, r, b'')).isLt.trans_le hcb_le_W⟩ = false := by
          intro hall; have h0 := hall row b' hgt
          have hq_lt : (cosetBankEquiv u (k, row, b')).val < tailSumBase := by
            have := (cosetBankEquiv u (k, row, b')).isLt
            dsimp only [tailSumBase, logW, cosetBankOnlineLogical, cbW] at *; omega
          dsimp [x3, x2, x1] at h0
          rw [hfTree_other _ _ (Or.inl hq_lt), hfSub_other _ _ hno_sub, hfTree_other x _ (Or.inl hq_lt)] at h0
          dsimp [xCB] at hxt; rw [hxt] at h0; cases h0
        exact ite_eq_right hno
      have hrhs : cosetBankSeedKet u (fun q =>
          let idx := (cosetBankEquiv u).symm q
          if idx.2.1.val = 0 ∧ idx.2.2.val ≤ idx.1.val then
            ((wordVal fun j : Fin (idx.1.val + 1) =>
                xCB (cosetBankEquiv u (idx.1, 0, ⟨j.val, j.isLt.trans_le idx.1.isLt⟩))) +
             ∑ i : Fin u, wordVal fun j : Fin (idx.1.val + 1) =>
                xCB (cosetBankEquiv u (idx.1, i.succ, ⟨j.val, j.isLt.trans_le idx.1.isLt⟩))).testBit idx.2.2.val
          else xCB q) = 0 := by
        unfold cosetBankSeedKet
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        unfold ShorCountingSeed.paddedSeed
        refine ite_eq_right fun hall => ?_
        have h0 := hall row b' hgt
        have hidx : (cosetBankEquiv u).symm (cosetBankEquiv u (k, row, b')) = (k, row, b') :=
          Equiv.symm_apply_apply _ _
        have hcond : ¬ (((cosetBankEquiv u).symm (cosetBankEquiv u (k, row, b'))).2.1.val = 0 ∧
            ((cosetBankEquiv u).symm (cosetBankEquiv u (k, row, b'))).2.2.val ≤
              ((cosetBankEquiv u).symm (cosetBankEquiv u (k, row, b'))).1.val) := by
          rw [hidx]; dsimp only; omega
        dsimp only at h0
        rw [ite_eq_right hcond, hxt] at h0; cases h0
      rw [hlhs, hrhs]
  · rw [ite_eq_right (fun h => hsc (hsc_iff.mp h)), ite_eq_right hsc]

end DepthReduction.Uniform.ArithmeticUniform
