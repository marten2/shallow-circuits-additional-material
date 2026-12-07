module

public import DepthReduction.Uniform.ArithmeticUniformRadixNode

/-! # Fixed-Depth Online `B`-ary Sum Tree (`emitSumTreeOnline`) -/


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


/-! ## Section 5: Fixed-Depth Online `B`-ary Sum Tree (`emitSumTreeOnline`) -/

/-- Logical data width of `emitSumTreeOnline`: `u` `K`-bit numbers plus `K`-bit output. -/
def sumTreeDataWidth (u K : ℕ) : ℕ := u * K + K

/-- Number of supplied `cosetBankKet (B^2 - 1)` banks needed by `emitSumTreeOnline R_FIXED`:
`B ^ (R_FIXED - 1) * (R_FIXED * B^2)`. -/
def sumTreeBanks (R_FIXED B : ℕ) : ℕ := B ^ (R_FIXED - 1) * radixNodeBanks R_FIXED B

/-- Logical prefix width of `emitSumTreeOnline` including its supplied banks. -/
def sumTreeLogical (R_FIXED u B K : ℕ) : ℕ :=
  sumTreeDataWidth u K + sumTreeBanks R_FIXED B * cosetBankWidth (B * B - 1)

/-- Total wire width of `emitSumTreeOnline R_FIXED`. -/
def sumTreeWidth (R_FIXED u b B K W_add2b W_zt2b W_addK : ℕ) : ℕ :=
  let nodeScr := radixNodeWidth R_FIXED b B K W_add2b W_zt2b W_addK - radixNodeLogical R_FIXED B K
  sumTreeLogical R_FIXED u B K +
    (B ^ R_FIXED - u) * K +
    R_FIXED * (B ^ (R_FIXED - 1) * K) +
    B ^ (R_FIXED - 1) * nodeScr

theorem sumTreeLogical_le_width (R_FIXED u b B K W_add2b W_zt2b W_addK : ℕ) :
    sumTreeLogical R_FIXED u B K ≤ sumTreeWidth R_FIXED u b B K W_add2b W_zt2b W_addK := by
  dsimp only [sumTreeWidth]; omega

/-- Logical XOR action of `emitSumTreeOnline`: sums `u` `K`-bit numbers mod `2^K` into output. -/
def sumTreeWord (u K : ℕ) (x : Fin (u * K + K) → Bool) : Fin (u * K + K) → Bool :=
  fun q =>
    if h : u * K ≤ q.val then
      let total := ∑ i : Fin u,
        wordVal (fun j : Fin K => x ⟨i.val * K + j.val, by
          have hi : (i.val + 1) * K ≤ u * K := Nat.mul_le_mul_right K i.isLt
          have hj : i.val * K + j.val < (i.val + 1) * K := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          omega⟩)
      xor (x q) (total.testBit (q.val - u * K))
    else x q

/-- Online `R_FIXED`-level `B`-ary sum tree summing `u ≤ B ^ R_FIXED` `K`-bit numbers mod `2^K`
in `2 * R_FIXED * (32 * depth(add2b) + 4 * depth(zt2b) + depth(addK) + 454) + 1` clocks! -/
@[no_expose] def emitSumTreeOnline (R_FIXED : ℕ) (uQ bQ B_Q K_Q : Query)
    (add2b zt2b addK : Transducer) : Transducer :=
  let u := constQ uQ
  let b := constQ bQ
  let B := constQ B_Q
  let K := constQ K_Q
  let B2 := mulQ B B
  let twoB := mulQ (smallQuery 2) b
  let bankW := mulQ (mulQ twoB B2) twoB
  let nodeBanks := mulQ (smallQuery R_FIXED) B2
  let BR := powQ B R_FIXED
  let BR1 := powQ B (R_FIXED - 1)
  let treeBanks := mulQ BR1 nodeBanks
  let dataW := addQ (mulQ u K) K
  let banksBase := dataW
  let logW := addQ dataW (mulQ treeBanks bankW)
  let padLeafBase := logW
  let levelBufBase := addQ padLeafBase (mulQ (subQ BR u) K)
  let levelStride := mulQ BR1 K
  let nodeScrBase := addQ levelBufBase (mulQ (smallQuery R_FIXED) levelStride)
  let nodeTrans := emitRadixNodeOnline R_FIXED bQ B_Q K_Q add2b zt2b addK
  let nodeDataW := addQ (mulQ B K) K
  let nodeLog := addQ nodeDataW (mulQ nodeBanks bankW)
  let nodeW := constQ (declaredCircuitWidth nodeTrans)
  let nodeScr := subQ nodeW nodeLog
  let W := addQ nodeScrBase (mulQ BR1 nodeScr)
  let emitLevel (l : ℕ) : Transducer :=
    let cnt := powQ B (R_FIXED - 1 - l)
    let port (s j : Query) : Query :=
      let BK := mulQ B K
      chooseLtQ j BK
        (let idx := addQ (mulQ s B) (divQ j K)
         let bit := modQ j K
         if l = 0 then
           chooseLtQ idx u
             (addQ (mulQ idx K) bit)
             (addQ padLeafBase (addQ (mulQ (subQ idx u) K) bit))
         else
           addQ (addQ levelBufBase (mulQ (smallQuery (l - 1)) levelStride))
             (addQ (mulQ idx K) bit))
        (chooseLtQ j nodeDataW
          (addQ (addQ levelBufBase (mulQ (smallQuery l) levelStride))
            (addQ (mulQ s K) (subQ j BK)))
          (chooseLtQ j nodeLog
            (addQ banksBase (addQ (mulQ s (mulQ nodeBanks bankW)) (subQ j nodeDataW)))
            (addQ nodeScrBase (addQ (mulQ s nodeScr) (subQ j nodeLog)))))
    replicateCircuit cnt nodeTrans W port
  let fwd := serialFold W R_FIXED emitLevel
  let rootBase := addQ levelBufBase (mulQ (smallQuery (R_FIXED - 1)) levelStride)
  let copyRoot := emitCNOTClock W K (fun j => addQ rootBase j) (fun j => addQ (mulQ u K) j)
    (fun _ => smallQuery 1)
  let rev := serialFold W R_FIXED (fun l => emitLevel (R_FIXED - 1 - l))
  serialGen fwd (serialGen copyRoot rev)

theorem emitSumTreeOnline_read (R_FIXED : ℕ) (uQ bQ B_Q K_Q : Query)
    (add2b zt2b addK : Transducer) (t : Input)
    {u b B K W_add2b W_zt2b W_addK : ℕ}
    (hR_pos : 1 ≤ R_FIXED) (hb : 1 ≤ b) (hB_pow : B = 2 ^ b)
    (hu_le : u ≤ B ^ R_FIXED) (hK_le : K ≤ R_FIXED * b)
    (fitsAdd2b : 3 * (2 * b) ≤ W_add2b) (fitsZT2b : 2 * b + 1 ≤ W_zt2b) (fitsAddK : 3 * K ≤ W_addK)
    (pAdd2b : Program (Fin W_add2b)) (pZT2b : Program (Fin W_zt2b)) (pAddK : Program (Fin W_addK))
    (huQ : uQ.eval t 0 = u) (hbQ : bQ.eval t 0 = b) (hBQ : B_Q.eval t 0 = B) (hKQ : K_Q.eval t 0 = K)
    (hAdd2b_read : read (add2b.output t).toList = some ⟨W_add2b, pAdd2b⟩)
    (hAdd2b_act : ∀ φ : Ket (Fin (3 * (2 * b))),
      run pAdd2b (cleanPrefix fitsAdd2b φ) = cleanPrefix fitsAdd2b (φ ∘ adderWord (2 * b)))
    (hZT2b_read : read (zt2b.output t).toList = some ⟨W_zt2b, pZT2b⟩)
    (hZT2b_act : ∀ φ : Ket (Fin (2 * b + 1)),
      run pZT2b (cleanPrefix fitsZT2b φ) = cleanPrefix fitsZT2b (φ ∘ zeroTestWord (2 * b)))
    (hAddK_read : read (addK.output t).toList = some ⟨W_addK, pAddK⟩)
    (hAddK_act : ∀ φ : Ket (Fin (3 * K)),
      run pAddK (cleanPrefix fitsAddK φ) = cleanPrefix fitsAddK (φ ∘ adderWord K)) :
    let W := sumTreeWidth R_FIXED u b B K W_add2b W_zt2b W_addK
    ∃ p : Program (Fin W),
      read ((emitSumTreeOnline R_FIXED uQ bQ B_Q K_Q add2b zt2b addK).output t).toList = some ⟨W, p⟩ ∧
      depth p = 2 * R_FIXED * (32 * depth pAdd2b + 4 * depth pZT2b + depth pAddK + 454) + 1 ∧
      ∀ ψ : Ket (Fin (sumTreeDataWidth u K)),
        run p (catalyticInputKet (B * B - 1) (sumTreeBanks R_FIXED B) (sumTreeDataWidth u K) W
            (sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK) ψ) =
          catalyticInputKet (B * B - 1) (sumTreeBanks R_FIXED B) (sumTreeDataWidth u K) W
            (sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK)
            (ψ ∘ sumTreeWord u K) := by
  intro W
  have hBpos : 0 < B := by subst hB_pow; exact Nat.two_pow_pos b
  have hB2_pos : 1 ≤ B * B := Nat.mul_pos hBpos hBpos
  have hKc : Nat.clog 2 ((B * B - 1) + 1) = 2 * b := by subst hB_pow; exact clog2_pow2_sq b hb
  have hbankW : cosetBankWidth (B * B - 1) = (2 * b) * (B * B) * (2 * b) := by
    unfold cosetBankWidth; rw [hKc, Nat.sub_add_cancel hB2_pos]
  let uc := B * B - 1
  let bankW := cosetBankWidth uc
  let nodeBanks := radixNodeBanks R_FIXED B
  let S_tot := sumTreeBanks R_FIXED B
  let dataW := sumTreeDataWidth u K
  let logW := sumTreeLogical R_FIXED u B K
  let padLeafBase := logW
  let levelBufBase := padLeafBase + (B ^ R_FIXED - u) * K
  let levelStride := B ^ (R_FIXED - 1) * K
  let nodeScrBase := levelBufBase + R_FIXED * levelStride
  let nodeW := radixNodeWidth R_FIXED b B K W_add2b W_zt2b W_addK
  let nodeLog := radixNodeLogical R_FIXED B K
  let nodeScr := nodeW - nodeLog
  let nodeDataW := radixNodeDataWidth B K
  have hnodeLog_le : nodeLog ≤ nodeW := radixNodeLogical_le_width R_FIXED b B K W_add2b W_zt2b W_addK
  have hW_eq : W = nodeScrBase + B ^ (R_FIXED - 1) * nodeScr := by unfold W sumTreeWidth; rfl
  -- Named queries matching `emitSumTreeOnline`
  let u_c := constQ uQ
  let b_c := constQ bQ
  let B_c := constQ B_Q
  let K_c := constQ K_Q
  let B2_c := mulQ B_c B_c
  let twoB_c := mulQ (smallQuery 2) b_c
  let bankW_c := mulQ (mulQ twoB_c B2_c) twoB_c
  let nodeBanks_c := mulQ (smallQuery R_FIXED) B2_c
  let BR_c := powQ B_c R_FIXED
  let BR1_c := powQ B_c (R_FIXED - 1)
  let treeBanks_c := mulQ BR1_c nodeBanks_c
  let dataW_c := addQ (mulQ u_c K_c) K_c
  let logW_c := addQ dataW_c (mulQ treeBanks_c bankW_c)
  let padLeafBase_c := logW_c
  let levelBufBase_c := addQ padLeafBase_c (mulQ (subQ BR_c u_c) K_c)
  let levelStride_c := mulQ BR1_c K_c
  let nodeScrBase_c := addQ levelBufBase_c (mulQ (smallQuery R_FIXED) levelStride_c)
  let nodeTrans := emitRadixNodeOnline R_FIXED bQ B_Q K_Q add2b zt2b addK
  let nodeDataW_c := addQ (mulQ B_c K_c) K_c
  let nodeLog_c := addQ nodeDataW_c (mulQ nodeBanks_c bankW_c)
  let nodeW_c := constQ (declaredCircuitWidth nodeTrans)
  let nodeScr_c := subQ nodeW_c nodeLog_c
  let W_c := addQ nodeScrBase_c (mulQ BR1_c nodeScr_c)
  -- Read `nodeTrans`
  obtain ⟨pNode, hpNode_read, hpNode_dep, hpNode_act⟩ :=
    emitRadixNodeOnline_read R_FIXED bQ B_Q K_Q add2b zt2b addK t hb hB_pow hK_le
      fitsAdd2b fitsZT2b fitsAddK pAdd2b pZT2b pAddK hbQ hBQ hKQ
      hAdd2b_read hAdd2b_act hZT2b_read hZT2b_act hAddK_read hAddK_act
  obtain ⟨clNode, hbytesNode, _⟩ := decodedWidthSource nodeTrans t pNode hpNode_read
  have hWnode_eval (i : ℕ) : nodeW_c.eval t i = nodeW := by
    rw [show nodeW_c = constQ (declaredCircuitWidth nodeTrans) from rfl, constQ_eval]
    exact declaredCircuitWidth_coded nodeTrans t ⟨nodeW, clNode⟩ hbytesNode 0
  have hW_eval (i : ℕ) : W_c.eval t i = W := by
    simp [W_c, nodeScr_c, nodeScrBase_c, levelStride_c, levelBufBase_c, padLeafBase_c, logW_c,
      treeBanks_c, BR1_c, BR_c, nodeBanks_c, bankW_c, dataW_c, twoB_c, B2_c, nodeLog_c, nodeDataW_c,
      u_c, b_c, B_c, K_c, addQ_eval, subQ_eval, mulQ_eval, powQ_eval, constQ_eval, smallQuery_eval,
      huQ, hbQ, hBQ, hKQ, hWnode_eval, hW_eq, nodeScr, nodeScrBase, levelStride, levelBufBase,
      padLeafBase, logW, sumTreeLogical, S_tot, sumTreeBanks, nodeBanks, radixNodeBanks, dataW,
      sumTreeDataWidth, bankW, hbankW, nodeLog, radixNodeLogical, nodeDataW, radixNodeDataWidth]
  -- Define each level's transducer, address function, and embedding `eLvl l : Fin (B ^ (R_FIXED - 1 - l)) → (Fin nodeW ↪ Fin W)`
  let levelPortQ (l : ℕ) (s j : Query) : Query :=
    let BK := mulQ B_c K_c
    chooseLtQ j BK
      (let idx := addQ (mulQ s B_c) (divQ j K_c)
       let bit := modQ j K_c
       if l = 0 then
         chooseLtQ idx u_c
           (addQ (mulQ idx K_c) bit)
           (addQ padLeafBase_c (addQ (mulQ (subQ idx u_c) K_c) bit))
       else
         addQ (addQ levelBufBase_c (mulQ (smallQuery (l - 1)) levelStride_c))
           (addQ (mulQ idx K_c) bit))
      (chooseLtQ j nodeDataW_c
        (addQ (addQ levelBufBase_c (mulQ (smallQuery l) levelStride_c))
          (addQ (mulQ s K_c) (subQ j BK)))
        (chooseLtQ j nodeLog_c
          (addQ dataW_c (addQ (mulQ s (mulQ nodeBanks_c bankW_c)) (subQ j nodeDataW_c)))
          (addQ nodeScrBase_c (addQ (mulQ s nodeScr_c) (subQ j nodeLog_c)))))
  let emitLevel (l : ℕ) : Transducer :=
    replicateCircuit (powQ B_c (R_FIXED - 1 - l)) nodeTrans W_c (levelPortQ l)
  let levelAddr (l s j : ℕ) : ℕ :=
    if j < B * K then
      let idx := s * B + j / K
      let bit := j % K
      if l = 0 then
        if idx < u then idx * K + bit
        else padLeafBase + (idx - u) * K + bit
      else
        levelBufBase + (l - 1) * levelStride + (idx * K + bit)
    else if j < nodeDataW then
      levelBufBase + l * levelStride + (s * K + (j - B * K))
    else if j < nodeLog then
      dataW + s * (nodeBanks * bankW) + (j - nodeDataW)
    else
      nodeScrBase + s * nodeScr + (j - nodeLog)
  have hpow_le_BR1 (l : ℕ) : B ^ (R_FIXED - 1 - l) ≤ B ^ (R_FIXED - 1) :=
    Nat.pow_le_pow_right hBpos (by omega)
  have hpow_mul_B (l : ℕ) (hl : l < R_FIXED) : B ^ (R_FIXED - 1 - l) * B = B ^ (R_FIXED - l) := by
    rw [← pow_succ, show R_FIXED - 1 - l + 1 = R_FIXED - l by omega]
  have hlevel_lt (l : ℕ) (hl : l < R_FIXED) (s : Fin (B ^ (R_FIXED - 1 - l))) (j : Fin nodeW) :
      levelAddr l s.val j.val < W := by
    have hs := s.isLt; have hj := j.isLt
    have hs1 : s.val < B ^ (R_FIXED - 1) := hs.trans_le (hpow_le_BR1 l)
    unfold levelAddr
    by_cases h1 : j.val < B * K
    · simp only [h1, ite_true]
      have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
      have hdm : j.val / K < B ∧ j.val % K < K := ⟨(Nat.div_lt_iff_lt_mul hKpos).mpr h1, Nat.mod_lt _ hKpos⟩
      have hidx_lt : s.val * B + j.val / K < B ^ (R_FIXED - l) :=
        calc s.val * B + j.val / K < s.val * B + B := Nat.add_lt_add_left hdm.1 _
          _ = (s.val + 1) * B := by ring
          _ ≤ B ^ (R_FIXED - 1 - l) * B := Nat.mul_le_mul_right B hs
          _ = B ^ (R_FIXED - l) := hpow_mul_B l hl
      by_cases hl0 : l = 0
      · simp only [hl0, ite_true]
        have hidx_BR : s.val * B + j.val / K < B ^ R_FIXED := by simpa [hl0] using hidx_lt
        split
        · rename_i hlt
          have htot : (s.val * B + j.val / K) * K + j.val % K < u * K :=
            calc (s.val * B + j.val / K) * K + j.val % K < (s.val * B + j.val / K) * K + K := Nat.add_lt_add_left hdm.2 _
              _ = (s.val * B + j.val / K + 1) * K := by ring
              _ ≤ u * K := Nat.mul_le_mul_right K hlt
          dsimp only [W, sumTreeWidth, sumTreeLogical, sumTreeDataWidth]; omega
        · rename_i hge
          have htot : (s.val * B + j.val / K - u) * K + j.val % K < (B ^ R_FIXED - u) * K :=
            calc (s.val * B + j.val / K - u) * K + j.val % K
                < (s.val * B + j.val / K - u) * K + K := Nat.add_lt_add_left hdm.2 _
              _ = (s.val * B + j.val / K - u + 1) * K := by ring
              _ ≤ (B ^ R_FIXED - u) * K := Nat.mul_le_mul_right K (by omega)
          dsimp only [W, sumTreeWidth, padLeafBase, logW]; omega
      · simp only [hl0, ite_false]
        have hidx_BR1 : s.val * B + j.val / K < B ^ (R_FIXED - 1) :=
          hidx_lt.trans_le (Nat.pow_le_pow_right hBpos (by omega))
        have htot : (s.val * B + j.val / K) * K + j.val % K < levelStride :=
          calc (s.val * B + j.val / K) * K + j.val % K < (s.val * B + j.val / K) * K + K := Nat.add_lt_add_left hdm.2 _
            _ = (s.val * B + j.val / K + 1) * K := by ring
            _ ≤ B ^ (R_FIXED - 1) * K := Nat.mul_le_mul_right K hidx_BR1
        have hlv : (l - 1) * levelStride + ((s.val * B + j.val / K) * K + j.val % K) < R_FIXED * levelStride :=
          calc (l - 1) * levelStride + ((s.val * B + j.val / K) * K + j.val % K)
              < (l - 1) * levelStride + levelStride := Nat.add_lt_add_left htot _
            _ = (l - 1 + 1) * levelStride := by ring
            _ ≤ R_FIXED * levelStride := Nat.mul_le_mul_right levelStride (by omega)
        dsimp only [W, sumTreeWidth, levelBufBase, padLeafBase, logW, levelStride] at *; omega
    · by_cases h2 : j.val < nodeDataW
      · simp only [h1, h2, ite_false, ite_true]
        have hsub : j.val - B * K < K := by dsimp [nodeDataW, radixNodeDataWidth] at h2; omega
        have htot : s.val * K + (j.val - B * K) < levelStride :=
          calc s.val * K + (j.val - B * K) < s.val * K + K := Nat.add_lt_add_left hsub _
            _ = (s.val + 1) * K := by ring
            _ ≤ B ^ (R_FIXED - 1) * K := Nat.mul_le_mul_right K hs1
        have hlv : l * levelStride + (s.val * K + (j.val - B * K)) < R_FIXED * levelStride :=
          calc l * levelStride + (s.val * K + (j.val - B * K))
              < l * levelStride + levelStride := Nat.add_lt_add_left htot _
            _ = (l + 1) * levelStride := by ring
            _ ≤ R_FIXED * levelStride := Nat.mul_le_mul_right levelStride hl
        dsimp only [W, sumTreeWidth, levelBufBase, padLeafBase, logW, levelStride] at *; omega
      · by_cases h3 : j.val < nodeLog
        · simp only [h1, h2, h3, ite_false, ite_true]
          have hsub : j.val - nodeDataW < nodeBanks * bankW := by
            dsimp only [nodeLog, radixNodeLogical, nodeDataW, nodeBanks, bankW, uc] at h3 ⊢; omega
          have htot : s.val * (nodeBanks * bankW) + (j.val - nodeDataW) < S_tot * bankW :=
            calc s.val * (nodeBanks * bankW) + (j.val - nodeDataW)
                < s.val * (nodeBanks * bankW) + nodeBanks * bankW := Nat.add_lt_add_left hsub _
              _ = (s.val + 1) * (nodeBanks * bankW) := by ring
              _ ≤ B ^ (R_FIXED - 1) * (nodeBanks * bankW) := Nat.mul_le_mul_right _ hs1
              _ = S_tot * bankW := by unfold S_tot sumTreeBanks nodeBanks; ring
          dsimp only [W, sumTreeWidth, sumTreeLogical, dataW, S_tot, bankW, uc] at *; omega
        · simp only [h1, h2, h3, ite_false]
          have hsub : j.val - nodeLog < nodeScr := by dsimp [nodeScr]; omega
          have htot : s.val * nodeScr + (j.val - nodeLog) < B ^ (R_FIXED - 1) * nodeScr :=
            calc s.val * nodeScr + (j.val - nodeLog) < s.val * nodeScr + nodeScr := Nat.add_lt_add_left hsub _
              _ = (s.val + 1) * nodeScr := by ring
              _ ≤ B ^ (R_FIXED - 1) * nodeScr := Nat.mul_le_mul_right nodeScr hs1
          have hnodeScrW : nodeScrBase + B ^ (R_FIXED - 1) * nodeScr = W := rfl
          omega
  -- Prove injectivity + cross-copy disjointness for each level `l < R_FIXED`
  have hlevel_inj (l : ℕ) (hl : l < R_FIXED)
      (s₁ s₂ : Fin (B ^ (R_FIXED - 1 - l))) (a b' : Fin nodeW)
      (heq : levelAddr l s₁.val a.val = levelAddr l s₂.val b'.val) : s₁ = s₂ ∧ a = b' := by
    have hblk (u₁ u₂ o₁ o₂ S_blk : ℕ) (ho₁ : o₁ < S_blk) (ho₂ : o₂ < S_blk)
        (h : u₁ * S_blk + o₁ = u₂ * S_blk + o₂) : u₁ = u₂ ∧ o₁ = o₂ := by
      have hu : u₁ = u₂ := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.mul_le_mul_right S_blk hlt; rw [Nat.succ_mul] at this; omega
        · have := Nat.mul_le_mul_right S_blk hgt; rw [Nat.succ_mul] at this; omega
      exact ⟨hu, by rw [hu] at h; omega⟩
    -- Region classification of `levelAddr l s j`!
    have hreg (s : Fin (B ^ (R_FIXED - 1 - l))) (j : Fin nodeW) :
        (j.val < B * K ∧ l = 0 ∧ s.val * B + j.val / K < u ∧ levelAddr l s.val j.val < u * K) ∨
        (j.val < B * K ∧ l = 0 ∧ ¬ s.val * B + j.val / K < u ∧ padLeafBase ≤ levelAddr l s.val j.val ∧ levelAddr l s.val j.val < levelBufBase) ∨
        (j.val < B * K ∧ l ≠ 0 ∧ levelBufBase + (l - 1) * levelStride ≤ levelAddr l s.val j.val ∧ levelAddr l s.val j.val < levelBufBase + l * levelStride) ∨
        (B * K ≤ j.val ∧ j.val < nodeDataW ∧ levelBufBase + l * levelStride ≤ levelAddr l s.val j.val ∧ levelAddr l s.val j.val < levelBufBase + (l + 1) * levelStride) ∨
        (nodeDataW ≤ j.val ∧ j.val < nodeLog ∧ dataW ≤ levelAddr l s.val j.val ∧ levelAddr l s.val j.val < padLeafBase) ∨
        (nodeLog ≤ j.val ∧ nodeScrBase ≤ levelAddr l s.val j.val) := by
      have hs1 : s.val < B ^ (R_FIXED - 1) := s.isLt.trans_le (hpow_le_BR1 l)
      unfold levelAddr
      by_cases h1 : j.val < B * K
      · have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
        have hdm : j.val / K < B ∧ j.val % K < K := ⟨(Nat.div_lt_iff_lt_mul hKpos).mpr h1, Nat.mod_lt _ hKpos⟩
        have hidx_lt : s.val * B + j.val / K < B ^ (R_FIXED - l) :=
          calc s.val * B + j.val / K < s.val * B + B := Nat.add_lt_add_left hdm.1 _
            _ = (s.val + 1) * B := by ring
            _ ≤ B ^ (R_FIXED - 1 - l) * B := Nat.mul_le_mul_right B s.isLt
            _ = B ^ (R_FIXED - l) := hpow_mul_B l hl
        by_cases hl0 : l = 0
        · by_cases hiu : s.val * B + j.val / K < u
          · left; refine ⟨h1, hl0, hiu, ?_⟩
            simp only [h1, hl0, hiu, ite_true]
            have := Nat.mul_le_mul_right K hiu; rw [Nat.succ_mul] at this; omega
          · right; left; refine ⟨h1, hl0, hiu, ?_, ?_⟩
            · simp only [h1, hl0, hiu, ite_true, ite_false]; omega
            · simp only [h1, hl0, hiu, ite_true, ite_false]
              have hidx_BR : s.val * B + j.val / K < B ^ R_FIXED := by simpa [hl0] using hidx_lt
              have htot : (s.val * B + j.val / K - u) * K + j.val % K < (B ^ R_FIXED - u) * K :=
                calc (s.val * B + j.val / K - u) * K + j.val % K < (s.val * B + j.val / K - u) * K + K := Nat.add_lt_add_left hdm.2 _
                  _ = (s.val * B + j.val / K - u + 1) * K := by ring
                  _ ≤ (B ^ R_FIXED - u) * K := Nat.mul_le_mul_right K (by omega)
              dsimp [levelBufBase]; omega
        · right; right; left; refine ⟨h1, hl0, ?_, ?_⟩
          · simp only [h1, hl0, ite_true, ite_false]; omega
          · simp only [h1, hl0, ite_true, ite_false]
            have hidx_BR1 : s.val * B + j.val / K < B ^ (R_FIXED - 1) :=
              hidx_lt.trans_le (Nat.pow_le_pow_right hBpos (by omega))
            have htot : (s.val * B + j.val / K) * K + j.val % K < levelStride :=
              calc (s.val * B + j.val / K) * K + j.val % K < (s.val * B + j.val / K) * K + K := Nat.add_lt_add_left hdm.2 _
                _ = (s.val * B + j.val / K + 1) * K := by ring
                _ ≤ B ^ (R_FIXED - 1) * K := Nat.mul_le_mul_right K hidx_BR1
            have hll : (l - 1) * levelStride + levelStride = l * levelStride := by
              cases l with | zero => exact absurd rfl hl0 | succ l' => simp [Nat.succ_mul]
            omega
      · by_cases h2 : j.val < nodeDataW
        · right; right; right; left; refine ⟨by omega, h2, ?_, ?_⟩
          · simp only [h1, h2, ite_false, ite_true]; omega
          · simp only [h1, h2, ite_false, ite_true]
            have hsub : j.val - B * K < K := by dsimp [nodeDataW, radixNodeDataWidth] at h2; omega
            have htot : s.val * K + (j.val - B * K) < levelStride :=
              calc s.val * K + (j.val - B * K) < s.val * K + K := Nat.add_lt_add_left hsub _
                _ = (s.val + 1) * K := by ring
                _ ≤ B ^ (R_FIXED - 1) * K := Nat.mul_le_mul_right K hs1
            rw [Nat.add_mul, Nat.one_mul]; omega
        · by_cases h3 : j.val < nodeLog
          · right; right; right; right; left; refine ⟨by omega, h3, ?_, ?_⟩
            · simp only [h1, h2, h3, ite_false, ite_true]; omega
            · simp only [h1, h2, h3, ite_false, ite_true]
              have hsub : j.val - nodeDataW < nodeBanks * bankW := by
                dsimp only [nodeLog, radixNodeLogical, nodeDataW, nodeBanks, bankW, uc] at h3 ⊢; omega
              have htot : s.val * (nodeBanks * bankW) + (j.val - nodeDataW) < S_tot * bankW :=
                calc s.val * (nodeBanks * bankW) + (j.val - nodeDataW)
                    < s.val * (nodeBanks * bankW) + nodeBanks * bankW := Nat.add_lt_add_left hsub _
                  _ = (s.val + 1) * (nodeBanks * bankW) := by ring
                  _ ≤ B ^ (R_FIXED - 1) * (nodeBanks * bankW) := Nat.mul_le_mul_right _ hs1
                  _ = S_tot * bankW := by unfold S_tot sumTreeBanks nodeBanks; ring
              dsimp only [padLeafBase, logW, sumTreeLogical, dataW, S_tot, bankW, uc] at htot ⊢; omega
          · right; right; right; right; right; refine ⟨by omega, ?_⟩
            simp only [h1, h2, h3, ite_false]; omega
    have hord1 : u * K ≤ dataW ∧ dataW ≤ padLeafBase ∧ padLeafBase ≤ levelBufBase ∧
        levelBufBase + (l + 1) * levelStride ≤ nodeScrBase := by
      have hll : (l + 1) * levelStride ≤ R_FIXED * levelStride := Nat.mul_le_mul_right levelStride hl
      dsimp [nodeScrBase, levelBufBase, padLeafBase, logW, sumTreeLogical, dataW, sumTreeDataWidth]; omega
    have hord2 : levelBufBase + (l - 1) * levelStride ≤ levelBufBase + l * levelStride := by
      have := Nat.mul_le_mul_right levelStride (Nat.sub_le l 1); omega
    have hord3 : levelBufBase + l * levelStride ≤ levelBufBase + (l + 1) * levelStride := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hBK_le_nd : B * K ≤ nodeDataW := by dsimp only [nodeDataW, radixNodeDataWidth]; omega
    have hnd_le_nl : nodeDataW ≤ nodeLog := by dsimp only [nodeLog, radixNodeLogical, nodeDataW]; omega
    rcases hreg s₁ a with ⟨ha1, ha0, hau, haR⟩ | ⟨ha1, ha0, hau, haL, haR⟩ | ⟨ha1, ha0, haL, haR⟩ | ⟨ha1, ha2, haL, haR⟩ | ⟨ha1, ha2, haL, haR⟩ | ⟨ha1, haL⟩ <;>
    rcases hreg s₂ b' with ⟨hb1, hb0, hbu, hbR⟩ | ⟨hb1, hb0, hbu, hbL, hbR⟩ | ⟨hb1, hb0, hbL, hbR⟩ | ⟨hb1, hb2, hbL, hbR⟩ | ⟨hb1, hb2, hbL, hbR⟩ | ⟨hb1, hbL⟩
    all_goals try exact absurd ha0 hb0
    all_goals try exact absurd hb0 ha0
    all_goals try omega
    · -- both leaf `< u`
      simp only [levelAddr, ha1, ha0, hau, hb1, hb0, hbu, ite_true] at heq
      have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ha1
      have ⟨hidx, hbit⟩ := hblk (s₁.val * B + a.val / K) (s₂.val * B + b'.val / K) (a.val % K) (b'.val % K) K (Nat.mod_lt _ hKpos) (Nat.mod_lt _ hKpos) heq
      have ⟨hs, hdiv⟩ := hblk s₁.val s₂.val (a.val / K) (b'.val / K) B
        ((Nat.div_lt_iff_lt_mul hKpos).mpr ha1) ((Nat.div_lt_iff_lt_mul hKpos).mpr hb1) hidx
      exact ⟨Fin.ext hs, Fin.ext (by rw [← Nat.div_add_mod a.val K, ← Nat.div_add_mod b'.val K, hdiv, hbit])⟩
    · -- both padLeaf `≥ u`
      simp only [levelAddr, ha1, ha0, hau, hb1, hb0, hbu, ite_true, ite_false] at heq
      have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ha1
      have ⟨hidx, hbit⟩ := hblk (s₁.val * B + a.val / K - u) (s₂.val * B + b'.val / K - u) (a.val % K) (b'.val % K) K (Nat.mod_lt _ hKpos) (Nat.mod_lt _ hKpos) (by omega)
      have hidx' : s₁.val * B + a.val / K = s₂.val * B + b'.val / K := by omega
      have ⟨hs, hdiv⟩ := hblk s₁.val s₂.val (a.val / K) (b'.val / K) B
        ((Nat.div_lt_iff_lt_mul hKpos).mpr ha1) ((Nat.div_lt_iff_lt_mul hKpos).mpr hb1) hidx'
      exact ⟨Fin.ext hs, Fin.ext (by rw [← Nat.div_add_mod a.val K, ← Nat.div_add_mod b'.val K, hdiv, hbit])⟩
    · -- both prev level buffer (`l ≠ 0`)
      simp only [levelAddr, ha1, ha0, hb1, hb0, ite_true, ite_false] at heq
      have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ha1
      have ⟨hidx, hbit⟩ := hblk (s₁.val * B + a.val / K) (s₂.val * B + b'.val / K) (a.val % K) (b'.val % K) K (Nat.mod_lt _ hKpos) (Nat.mod_lt _ hKpos) (by omega)
      have ⟨hs, hdiv⟩ := hblk s₁.val s₂.val (a.val / K) (b'.val / K) B
        ((Nat.div_lt_iff_lt_mul hKpos).mpr ha1) ((Nat.div_lt_iff_lt_mul hKpos).mpr hb1) hidx
      exact ⟨Fin.ext hs, Fin.ext (by rw [← Nat.div_add_mod a.val K, ← Nat.div_add_mod b'.val K, hdiv, hbit])⟩
    · -- both curr level output buffer
      simp only [levelAddr, show ¬ a.val < B * K by omega, ha2, show ¬ b'.val < B * K by omega, hb2, ite_false, ite_true] at heq
      have ⟨hs, ho⟩ := hblk s₁.val s₂.val (a.val - B * K) (b'.val - B * K) K
        (by dsimp [nodeDataW, radixNodeDataWidth] at ha2; omega)
        (by dsimp [nodeDataW, radixNodeDataWidth] at hb2; omega) (by omega)
      exact ⟨Fin.ext hs, Fin.ext (by omega)⟩
    · -- both banks
      simp only [levelAddr, show ¬ a.val < B * K by omega, show ¬ a.val < nodeDataW by omega, ha2,
        show ¬ b'.val < B * K by omega, show ¬ b'.val < nodeDataW by omega, hb2, ite_false, ite_true] at heq
      have ⟨hs, ho⟩ := hblk s₁.val s₂.val (a.val - nodeDataW) (b'.val - nodeDataW) (nodeBanks * bankW)
        (by dsimp only [nodeLog, radixNodeLogical, nodeDataW, nodeBanks, bankW, uc] at ha2 ⊢; omega)
        (by dsimp only [nodeLog, radixNodeLogical, nodeDataW, nodeBanks, bankW, uc] at hb2 ⊢; omega) (by omega)
      exact ⟨Fin.ext hs, Fin.ext (by omega)⟩
    · -- both nodeScr
      simp only [levelAddr, show ¬ a.val < B * K by omega, show ¬ a.val < nodeDataW by omega, show ¬ a.val < nodeLog by omega,
        show ¬ b'.val < B * K by omega, show ¬ b'.val < nodeDataW by omega, show ¬ b'.val < nodeLog by omega, ite_false] at heq
      have ⟨hs, ho⟩ := hblk s₁.val s₂.val (a.val - nodeLog) (b'.val - nodeLog) nodeScr
        (by dsimp [nodeScr]; have := a.isLt; omega) (by dsimp [nodeScr]; have := b'.isLt; omega) (by omega)
      exact ⟨Fin.ext hs, Fin.ext (by omega)⟩
  let eLvl (l : ℕ) (hl : l < R_FIXED) (s : Fin (B ^ (R_FIXED - 1 - l))) : Fin nodeW ↪ Fin W :=
    ⟨fun j => ⟨levelAddr l s.val j.val, hlevel_lt l hl s j⟩,
      fun a b' hab => (hlevel_inj l hl s s a b' (congrArg Fin.val hab)).2⟩
  have heLvl_val (l : ℕ) (hl : l < R_FIXED) (s : Fin (B ^ (R_FIXED - 1 - l))) (j : Fin nodeW) :
      (eLvl l hl s j).val = levelAddr l s.val j.val := rfl
  have heLvl_disj (l : ℕ) (hl : l < R_FIXED) :
      ∀ s₁ s₂ : Fin (B ^ (R_FIXED - 1 - l)), s₁ ≠ s₂ → ∀ a b', eLvl l hl s₁ a ≠ eLvl l hl s₂ b' :=
    fun s₁ s₂ hne a b' hab => hne (hlevel_inj l hl s₁ s₂ a b' (congrArg Fin.val hab)).1
  have hLvl_read (l : ℕ) (hl : l < R_FIXED) :
      read ((emitLevel l).output t).toList = some ⟨W, repProgram (eLvl l hl) (heLvl_disj l hl) pNode⟩ := by
    refine (replicateCircuit_read_of_read (powQ B_c (R_FIXED - 1 - l)) nodeTrans W_c (levelPortQ l) t
      (levelAddr l) pNode (eLvl l hl) (heLvl_disj l hl) hpNode_read
      (by simp [B_c, powQ_eval, constQ_eval, hBQ]) (hW_eval 0)
      (fun sQ jQ i _ => by
        by_cases hl0 : l = 0 <;>
        simp [levelPortQ, hl0, nodeScrBase_c, nodeScr_c, levelStride_c, levelBufBase_c, padLeafBase_c,
          logW_c, treeBanks_c, BR1_c, BR_c, nodeBanks_c, bankW_c, dataW_c, twoB_c, B2_c, nodeLog_c,
          nodeDataW_c, u_c, b_c, B_c, K_c, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, divQ_eval,
          modQ_eval, powQ_eval, constQ_eval, smallQuery_eval, huQ, hbQ, hBQ, hKQ, hWnode_eval,
          levelAddr, nodeScrBase, nodeScr, nodeW, levelStride, levelBufBase, padLeafBase, logW, sumTreeLogical,
          S_tot, sumTreeBanks, nodeBanks, radixNodeBanks, dataW, sumTreeDataWidth, bankW, hbankW, uc,
          nodeLog, radixNodeLogical, nodeDataW, radixNodeDataWidth, Nat.add_assoc])
      (fun _ _ => rfl)).1
  -- Read `fwd`, `copyRoot`, `rev`!
  let pLvl (l : ℕ) : Program (Fin W) :=
    if hl : l < R_FIXED then repProgram (eLvl l hl) (heLvl_disj l hl) pNode else []
  have hLvl_read' (l : ℕ) (hl : l < R_FIXED) :
      read ((emitLevel l).output t).toList = some ⟨W, pLvl l⟩ := by
    simp only [pLvl, hl, ↓reduceDIte]; exact hLvl_read l hl
  have hfinRange_eq (g : ℕ → Program (Fin W)) :
      (List.finRange R_FIXED).flatMap (fun j => g j.val) = (List.range R_FIXED).flatMap g := by
    have hm : (List.finRange R_FIXED).map Fin.val = List.range R_FIXED :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    rw [← hm, List.flatMap_map]
  have hFwd_read : read ((serialFold W_c R_FIXED emitLevel).output t).toList =
      some ⟨W, (List.range R_FIXED).flatMap pLvl⟩ := by
    rw [← hfinRange_eq pLvl]
    exact serialFold_read W_c R_FIXED emitLevel t (hW_eval 0) (fun l _ => pLvl l) hLvl_read'
  have hRev_read : read ((serialFold W_c R_FIXED (fun l => emitLevel (R_FIXED - 1 - l))).output t).toList =
      some ⟨W, (List.range R_FIXED).flatMap (fun l => pLvl (R_FIXED - 1 - l))⟩ := by
    rw [← hfinRange_eq (fun l => pLvl (R_FIXED - 1 - l))]
    exact serialFold_read W_c R_FIXED (fun l => emitLevel (R_FIXED - 1 - l)) t (hW_eval 0)
      (fun l _ => pLvl (R_FIXED - 1 - l)) (fun l hl => hLvl_read' (R_FIXED - 1 - l) (by omega))
  let rootBase := levelBufBase + (R_FIXED - 1) * levelStride
  let rootBase_c := addQ levelBufBase_c (mulQ (smallQuery (R_FIXED - 1)) levelStride_c)
  obtain ⟨pCopy, hpCopy_read, hpCopy_dep, _, hpCopy_act⟩ :=
    emitCNOTClock_action W_c K_c (fun j => addQ rootBase_c j) (fun j => addQ (mulQ u_c K_c) j)
      (fun _ => smallQuery 1) t (m := K) (fun j => rootBase + j) (fun j => u * K + j) (fun _ => true)
      (hW_eval 0) (by simp [K_c, constQ_eval, hKQ])
      (fun gQ i _ => by
        simp [rootBase_c, levelStride_c, levelBufBase_c, padLeafBase_c, logW_c, treeBanks_c,
          BR1_c, BR_c, nodeBanks_c, bankW_c, dataW_c, twoB_c, B2_c, u_c, b_c, B_c, K_c,
          addQ_eval, subQ_eval, mulQ_eval, powQ_eval, constQ_eval, smallQuery_eval, huQ, hbQ, hBQ, hKQ,
          rootBase, levelStride, levelBufBase, padLeafBase, logW, sumTreeLogical, S_tot, sumTreeBanks,
          nodeBanks, radixNodeBanks, dataW, sumTreeDataWidth, bankW, hbankW, uc])
      (fun gQ i _ => by simp [u_c, K_c, addQ_eval, mulQ_eval, constQ_eval, huQ, hKQ])
      (fun _ _ _ => smallQuery_eval 1 t _)
      (fun j hj => by
        have hpos : 1 ≤ B ^ (R_FIXED - 1) := Nat.one_le_pow _ _ hBpos
        have hK_ls : K ≤ levelStride := by dsimp [levelStride]; exact Nat.le_mul_of_pos_left K hpos
        have htot : (R_FIXED - 1) * levelStride + j < R_FIXED * levelStride :=
          calc (R_FIXED - 1) * levelStride + j < (R_FIXED - 1) * levelStride + levelStride := Nat.add_lt_add_left (hj.trans_le hK_ls) _
            _ = (R_FIXED - 1 + 1) * levelStride := by ring
            _ = R_FIXED * levelStride := by rw [Nat.sub_add_cancel hR_pos]
        dsimp only [W, sumTreeWidth, rootBase, levelBufBase, padLeafBase, logW, levelStride] at *; omega)
      (fun j hj => by dsimp only [W, sumTreeWidth, sumTreeLogical, sumTreeDataWidth]; omega)
      (fun j hj => by dsimp only [rootBase, levelBufBase, padLeafBase, logW, sumTreeLogical, dataW, sumTreeDataWidth]; omega)
      (fun j₁ j₂ h1 h2 hne => by
        dsimp only [rootBase, levelBufBase, padLeafBase, logW, sumTreeLogical, dataW, sumTreeDataWidth]; omega)
  -- Assemble full program `p`!
  let pFwd := (List.range R_FIXED).flatMap pLvl
  let pRev := (List.range R_FIXED).flatMap (fun l => pLvl (R_FIXED - 1 - l))
  let p := pFwd ++ (pCopy ++ pRev)
  have hp_read : read ((emitSumTreeOnline R_FIXED uQ bQ B_Q K_Q add2b zt2b addK).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hFwd_read (serialGen_read _ _ t W _ _ hpCopy_read hRev_read)
  have hpLvl_dep (l : ℕ) (hl : l < R_FIXED) : (pLvl l).length = pNode.length := by
    simp only [pLvl, hl, ↓reduceDIte]; exact repProgram_depth (eLvl l hl) (heLvl_disj l hl) pNode
  have hflat_len (f : ℕ → Program (Fin W)) (hf : ∀ l < R_FIXED, (f l).length = pNode.length) :
      ((List.range R_FIXED).flatMap f).length = R_FIXED * pNode.length := by
    have hrec : ∀ m ≤ R_FIXED, ((List.range m).flatMap f).length = m * pNode.length := by
      intro m hm
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, ih (by omega), hf m' (by omega), Nat.add_mul, Nat.one_mul]
    exact hrec R_FIXED le_rfl
  have hp_dep : depth p = 2 * R_FIXED * (32 * depth pAdd2b + 4 * depth pZT2b + depth pAddK + 454) + 1 := by
    simp only [p, pFwd, pRev, depth, List.length_append]
    rw [hflat_len pLvl hpLvl_dep, hflat_len (fun l => pLvl (R_FIXED - 1 - l)) (fun l hl => hpLvl_dep (R_FIXED - 1 - l) (by omega))]
    have dc : pCopy.length = 1 := hpCopy_dep
    have dn : pNode.length = 32 * pAdd2b.length + 4 * pZT2b.length + pAddK.length + 454 := hpNode_dep
    rw [dc, dn]; ring
  refine ⟨p, hp_read, hp_dep, fun ψ => ?_⟩
  -- Semantic proof! Each level `l` applies `fLvl l` (an involution flipping ONLY buffer `l`!).
  let bankWire (s : Fin S_tot) (j : Fin bankW) : Fin W :=
    ⟨dataW + s.val * bankW + j.val, by
      have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right _ s.isLt
      have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
      dsimp only [W, sumTreeWidth, sumTreeLogical, dataW, S_tot, bankW, uc] at *; omega⟩
  have hnodeData_le : nodeDataW ≤ nodeW := by
    have := hnodeLog_le; dsimp only [nodeLog, radixNodeLogical, nodeDataW] at this ⊢; omega
  let fLvl (l : ℕ) (hl : l < R_FIXED) : (Fin W → Bool) → (Fin W → Bool) :=
    repPlacedInvolutive hnodeData_le (eLvl l hl) (radixNodeWord B K)
  let fCopy (x : Fin W → Bool) : Fin W → Bool := fun q =>
    if h : ∃ j : Fin K, true = true ∧ u * K + j.val = q.val then
      xor (x q) (x ⟨rootBase + h.choose.val, by
        have hpos : 1 ≤ B ^ (R_FIXED - 1) := Nat.one_le_pow _ _ hBpos
        have hK_ls : K ≤ levelStride := by dsimp [levelStride]; exact Nat.le_mul_of_pos_left K hpos
        have htot : (R_FIXED - 1) * levelStride + h.choose.val < R_FIXED * levelStride :=
          calc (R_FIXED - 1) * levelStride + h.choose.val
              < (R_FIXED - 1) * levelStride + levelStride := Nat.add_lt_add_left (h.choose.isLt.trans_le hK_ls) _
            _ = (R_FIXED - 1 + 1) * levelStride := by ring
            _ = R_FIXED * levelStride := by rw [Nat.sub_add_cancel hR_pos]
        dsimp only [W, sumTreeWidth, rootBase, levelBufBase, padLeafBase, logW, levelStride] at *; omega⟩)
    else x q
  -- Helper: `fLvl l hl` ONLY modifies wires in `[levelBufBase + l * levelStride, levelBufBase + (l + 1) * levelStride)`!
  have hfLvl_other (l : ℕ) (hl : l < R_FIXED) (x : Fin W → Bool) (q : Fin W)
      (hq : q.val < levelBufBase + l * levelStride ∨ levelBufBase + (l + 1) * levelStride ≤ q.val) :
      fLvl l hl x q = x q := by
    dsimp only [fLvl]
    by_cases hex : ∃ (s : Fin (B ^ (R_FIXED - 1 - l))) (i : Fin nodeDataW),
        eLvl l hl s ⟨i.val, i.isLt.trans_le hnodeData_le⟩ = q
    · obtain ⟨s, i, rfl⟩ := hex
      rw [repPlacedInvolutive_at_data hnodeData_le (eLvl l hl) (heLvl_disj l hl)]
      have hi : i.val < B * K := by
        by_contra hge
        have hv : (eLvl l hl s ⟨i.val, i.isLt.trans_le hnodeData_le⟩).val = levelBufBase + l * levelStride + (s.val * K + (i.val - B * K)) := by
          rw [heLvl_val l hl]; dsimp only [levelAddr]; rw [ite_eq_right hge, ite_eq_left i.isLt]
        have hs1 : s.val < B ^ (R_FIXED - 1) := s.isLt.trans_le (hpow_le_BR1 l)
        have htot : s.val * K + (i.val - B * K) < levelStride :=
          calc s.val * K + (i.val - B * K) < s.val * K + K := Nat.add_lt_add_left (by have := i.isLt; dsimp only [nodeDataW, radixNodeDataWidth] at this; omega) _
            _ = (s.val + 1) * K := by ring
            _ ≤ B ^ (R_FIXED - 1) * K := Nat.mul_le_mul_right K hs1
        rw [Nat.add_mul, Nat.one_mul] at hq; omega
      simp [radixNodeWord, show ¬ B * K ≤ i.val by omega]
    · exact repPlacedInvolutive_outside hnodeData_le (eLvl l hl) (radixNodeWord B K) x q (fun s i hi => hex ⟨s, i, hi⟩)
  -- Helper: `fLvl l hl` is an involution!
  have hfLvl_invol (l : ℕ) (hl : l < R_FIXED) (x : Fin W → Bool) : fLvl l hl (fLvl l hl x) = x := by
    funext q; dsimp only [fLvl]
    by_cases hex : ∃ (s : Fin (B ^ (R_FIXED - 1 - l))) (i : Fin nodeDataW),
        eLvl l hl s ⟨i.val, i.isLt.trans_le hnodeData_le⟩ = q
    · obtain ⟨s, i, rfl⟩ := hex
      rw [repPlacedInvolutive_at_data hnodeData_le (eLvl l hl) (heLvl_disj l hl)]
      by_cases hi : B * K ≤ i.val
      · have hargs : (fun j : Fin nodeDataW => fLvl l hl x (eLvl l hl s ⟨j.val, j.isLt.trans_le hnodeData_le⟩)) =
            radixNodeWord B K (fun j : Fin nodeDataW => x (eLvl l hl s ⟨j.val, j.isLt.trans_le hnodeData_le⟩)) := by
          funext j; exact repPlacedInvolutive_at_data hnodeData_le (eLvl l hl) (heLvl_disj l hl) _ x s j
        change radixNodeWord B K (fun j : Fin nodeDataW => fLvl l hl x (eLvl l hl s ⟨j.val, j.isLt.trans_le hnodeData_le⟩)) i = _
        rw [hargs]
        have hinv : ∀ y : Fin nodeDataW → Bool, radixNodeWord B K (radixNodeWord B K y) i = y i := by
          intro y
          have hlo : ∀ (a : Fin B) (b' : Fin K),
              radixNodeWord B K y ⟨a.val * K + b'.val, by
                have ha : (a.val + 1) * K ≤ B * K := Nat.mul_le_mul_right K a.isLt
                have hb' : a.val * K + b'.val < B * K := by rw [Nat.add_mul, Nat.one_mul] at ha; omega
                omega⟩ =
              y ⟨a.val * K + b'.val, by
                have ha : (a.val + 1) * K ≤ B * K := Nat.mul_le_mul_right K a.isLt
                have hb' : a.val * K + b'.val < B * K := by rw [Nat.add_mul, Nat.one_mul] at ha; omega
                omega⟩ := by
            intro a b'
            have ha : (a.val + 1) * K ≤ B * K := Nat.mul_le_mul_right K a.isLt
            have hb' : a.val * K + b'.val < B * K := by rw [Nat.add_mul, Nat.one_mul] at ha; omega
            simp [radixNodeWord, show ¬ B * K ≤ a.val * K + b'.val by omega]
          change (if h : B * K ≤ i.val then xor (radixNodeWord B K y i) _ else radixNodeWord B K y i) = y i
          rw [dite_eq_left hi]
          simp_rw [hlo]
          unfold radixNodeWord; rw [dite_eq_left hi, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        exact hinv _
      · simp only [radixNodeWord, hi, ↓reduceDIte]
        rw [repPlacedInvolutive_at_data hnodeData_le (eLvl l hl) (heLvl_disj l hl)]
        simp only [radixNodeWord, hi, ↓reduceDIte]
    · rw [repPlacedInvolutive_outside hnodeData_le (eLvl l hl) _ _ q (fun s i hi => hex ⟨s, i, hi⟩),
          repPlacedInvolutive_outside hnodeData_le (eLvl l hl) _ _ q (fun s i hi => hex ⟨s, i, hi⟩)]
  -- Helper: any `pLvl l` acts as `ξ ∘ fLvl l hl` whenever `ξ` factors out the `S_tot` banks,
  -- is independent of banks, and vanishes when any `nodeScr` wire (`≥ nodeScrBase`) is true!
  have hpLvl_step (l : ℕ) (hl : l < R_FIXED) (ξ ξCore : Ket (Fin W))
      (hfac : ∀ x, ξ x = (∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j))) * ξCore x)
      (hind : ∀ x y, (∀ q : Fin W, (q.val < dataW ∨ logW ≤ q.val) → x q = y q) → ξCore x = ξCore y)
      (hcl : ∀ x, (∃ q : Fin W, nodeScrBase ≤ q.val ∧ x q = true) → ξCore x = 0) :
      run (pLvl l) ξ = ξ ∘ fLvl l hl := by
    simp only [pLvl, hl, ↓reduceDIte]
    let bankSlot (s : Fin (B ^ (R_FIXED - 1 - l))) (m : Fin nodeBanks) : Fin S_tot :=
      ⟨s.val * nodeBanks + m.val, by
        have hs1 : s.val < B ^ (R_FIXED - 1) := s.isLt.trans_le (hpow_le_BR1 l)
        have htot : s.val * nodeBanks + m.val < B ^ (R_FIXED - 1) * nodeBanks :=
          calc s.val * nodeBanks + m.val < s.val * nodeBanks + nodeBanks := Nat.add_lt_add_left m.isLt _
            _ = (s.val + 1) * nodeBanks := by ring
            _ ≤ B ^ (R_FIXED - 1) * nodeBanks := Nat.mul_le_mul_right nodeBanks hs1
        exact htot⟩
    refine run_repProgram_catalytic_perm hnodeLog_le (eLvl l hl) (heLvl_disj l hl) pNode
      (radixNodeWord B K) hpNode_act bankWire bankSlot
      (fun s m₁ m₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [bankSlot] at this; omega))
      (fun s m j => by
        apply Fin.ext; rw [heLvl_val l hl]; dsimp only [levelAddr, bankWire, bankSlot]
        have hm : (m.val + 1) * bankW ≤ nodeBanks * bankW := Nat.mul_le_mul_right bankW m.isLt
        have hj : m.val * bankW + j.val < (m.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        rw [ite_eq_right (by dsimp [nodeDataW, radixNodeDataWidth]; omega),
            ite_eq_right (by omega),
            ite_eq_left (by dsimp only [nodeLog, radixNodeLogical, nodeDataW, nodeBanks, bankW, uc] at hm hj ⊢; omega)]
        have hmul : (s.val * nodeBanks + m.val) * bankW = s.val * (nodeBanks * bankW) + m.val * bankW := by ring
        dsimp only [bankW, uc] at hmul ⊢; omega)
      (fun s i r j heq => by
        have hv := congrArg Fin.val heq; rw [heLvl_val l hl] at hv; dsimp only [levelAddr, bankWire] at hv
        have hr : (r.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right bankW r.isLt
        have hj : r.val * bankW + j.val < (r.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        by_cases h1 : i.val < B * K
        · simp only [h1, ite_true] at hv
          have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
          have hdm : i.val % K < K := Nat.mod_lt _ hKpos
          by_cases hl0 : l = 0
          · simp only [hl0, ite_true] at hv
            split at hv
            · rename_i hiu
              have htot := Nat.mul_le_mul_right K hiu; rw [Nat.succ_mul] at htot
              dsimp [dataW, sumTreeDataWidth] at *; omega
            · dsimp only [padLeafBase, logW, sumTreeLogical, dataW, S_tot, bankW, uc] at *; omega
          · simp only [hl0, ite_false] at hv
            dsimp only [levelBufBase, padLeafBase, logW, sumTreeLogical, dataW, S_tot, bankW, uc] at *; omega
        · have hi_lt : i.val < nodeDataW := i.isLt
          simp only [h1, hi_lt, ite_false, ite_true] at hv
          dsimp only [levelBufBase, padLeafBase, logW, sumTreeLogical, dataW, S_tot, bankW, uc] at hr hj hv ⊢; omega)
      (fun s r j hnot k hk heq => by
        have hv := congrArg Fin.val heq; rw [heLvl_val l hl] at hv; dsimp only [levelAddr, bankWire] at hv
        have hr : (r.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right bankW r.isLt
        have hj : r.val * bankW + j.val < (r.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        have h1 : ¬ k.val < B * K := by dsimp [nodeDataW, radixNodeDataWidth] at hk; omega
        have h2 : ¬ k.val < nodeDataW := by omega
        by_cases h3 : k.val < nodeLog
        · simp only [h1, h2, h3, ite_false, ite_true] at hv
          have hbw_pos : 0 < bankW := by dsimp only [bankW, uc]; rw [hbankW]; exact Nat.mul_pos (Nat.mul_pos (by omega) hB2_pos) (by omega)
          have ho : k.val - nodeDataW < nodeBanks * bankW := by
            dsimp only [nodeLog, radixNodeLogical, nodeDataW, nodeBanks, bankW, uc] at h3 ⊢; omega
          let mVal := (k.val - nodeDataW) / bankW
          have hm_lt : mVal < nodeBanks := (Nat.div_lt_iff_lt_mul hbw_pos).mpr ho
          have hm_mod : (k.val - nodeDataW) % bankW < bankW := Nat.mod_lt _ hbw_pos
          have hmul : s.val * (nodeBanks * bankW) + (k.val - nodeDataW) =
              (s.val * nodeBanks + mVal) * bankW + (k.val - nodeDataW) % bankW := by
            have hdm := Nat.div_add_mod (k.val - nodeDataW) bankW
            dsimp only [mVal]
            calc s.val * (nodeBanks * bankW) + (k.val - nodeDataW)
                = s.val * (nodeBanks * bankW) + (bankW * ((k.val - nodeDataW) / bankW) + (k.val - nodeDataW) % bankW) := by rw [hdm]
              _ = (s.val * nodeBanks + (k.val - nodeDataW) / bankW) * bankW + (k.val - nodeDataW) % bankW := by ring
          have hdiv_eq : s.val * nodeBanks + mVal = r.val := by
            have hq : (s.val * nodeBanks + mVal) * bankW + (k.val - nodeDataW) % bankW = r.val * bankW + j.val := by omega
            have h1 := congrArg (· / bankW) hq
            rw [Nat.mul_comm _ bankW, Nat.mul_add_div hbw_pos, Nat.div_eq_of_lt hm_mod, Nat.add_zero,
                Nat.mul_comm _ bankW, Nat.mul_add_div hbw_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at h1
            exact h1
          exact hnot ⟨mVal, hm_lt⟩ (Fin.ext hdiv_eq)
        · simp only [h1, h2, h3, ite_false] at hv
          dsimp only [nodeScrBase, levelBufBase, padLeafBase, logW, sumTreeLogical, dataW, S_tot, bankW, uc] at *; omega)
      ξ ξCore hfac
      (fun x y hxy hsc => by
        apply hind x y; intro q hq
        by_cases hns : nodeScrBase ≤ q.val ∧ q.val < nodeScrBase + B ^ (R_FIXED - 1 - l) * nodeScr
        · have hscr_pos : 0 < nodeScr := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, Nat.mul_zero, Nat.add_zero] at hns; omega
          let off := q.val - nodeScrBase
          have hoff : off < B ^ (R_FIXED - 1 - l) * nodeScr := by omega
          let s : Fin (B ^ (R_FIXED - 1 - l)) := ⟨off / nodeScr, (Nat.div_lt_iff_lt_mul hscr_pos).mpr hoff⟩
          let k : Fin nodeW := ⟨nodeLog + off % nodeScr, by
            have hmod := Nat.mod_lt off hscr_pos; have hnl := hnodeLog_le; dsimp only [nodeScr] at hmod ⊢; omega⟩
          have heq : eLvl l hl s k = q := by
            apply Fin.ext; rw [heLvl_val l hl]; dsimp only [levelAddr, s, k]
            rw [ite_eq_right (by dsimp [nodeLog, radixNodeLogical, nodeDataW, radixNodeDataWidth]; omega),
                ite_eq_right (by dsimp [nodeLog, radixNodeLogical, nodeDataW]; omega),
                ite_eq_right (by omega), Nat.add_sub_cancel_left]
            have hdm := Nat.div_add_mod off nodeScr; rw [Nat.mul_comm] at hdm; dsimp only [off] at *; omega
          rw [← heq]; exact hsc s k (by dsimp only [k, nodeLog, radixNodeLogical, nodeDataW, nodeBanks, bankW, uc]; omega)
        · apply hxy q; intro s k hk heq
          have hv := congrArg Fin.val heq; rw [heLvl_val l hl] at hv; dsimp only [levelAddr] at hv
          have h1 : ¬ k.val < B * K := by dsimp [nodeDataW, radixNodeDataWidth] at hk; omega
          have h2 : ¬ k.val < nodeDataW := by omega
          by_cases h3 : k.val < nodeLog
          · simp only [h1, h2, h3, ite_false, ite_true] at hv
            have hs1 : s.val < B ^ (R_FIXED - 1) := s.isLt.trans_le (hpow_le_BR1 l)
            have hsub : k.val - nodeDataW < nodeBanks * bankW := by
              dsimp only [nodeLog, radixNodeLogical, nodeDataW, nodeBanks, bankW, uc] at h3 ⊢; omega
            have htot : s.val * (nodeBanks * bankW) + (k.val - nodeDataW) < S_tot * bankW :=
              calc s.val * (nodeBanks * bankW) + (k.val - nodeDataW)
                  < s.val * (nodeBanks * bankW) + nodeBanks * bankW := Nat.add_lt_add_left hsub _
                _ = (s.val + 1) * (nodeBanks * bankW) := by ring
                _ ≤ B ^ (R_FIXED - 1) * (nodeBanks * bankW) := Nat.mul_le_mul_right _ hs1
                _ = S_tot * bankW := by unfold S_tot sumTreeBanks nodeBanks; ring
            dsimp only [logW, sumTreeLogical, dataW, S_tot, bankW, uc] at hq htot hv ⊢; omega
          · simp only [h1, h2, h3, ite_false] at hv
            have hsub : k.val - nodeLog < nodeScr := by dsimp [nodeScr]; have := k.isLt; omega
            have htot : s.val * nodeScr + (k.val - nodeLog) < B ^ (R_FIXED - 1 - l) * nodeScr :=
              calc s.val * nodeScr + (k.val - nodeLog) < s.val * nodeScr + nodeScr := Nat.add_lt_add_left hsub _
                _ = (s.val + 1) * nodeScr := by ring
                _ ≤ B ^ (R_FIXED - 1 - l) * nodeScr := Nat.mul_le_mul_right nodeScr s.isLt
            omega)
      (fun x ⟨s, k, hk, hxt⟩ => by
        apply hcl x; refine ⟨eLvl l hl s k, ?_, hxt⟩
        rw [heLvl_val l hl]; dsimp only [levelAddr]
        have hcl' : nodeLog ≤ k.val := hk
        rw [ite_eq_right (by dsimp [nodeLog, radixNodeLogical, nodeDataW, radixNodeDataWidth] at hcl'; omega),
            ite_eq_right (by dsimp [nodeLog, radixNodeLogical, nodeDataW] at hcl'; omega),
            ite_eq_right (by omega)]
        omega)
  -- Helper: track the composition of any sequence of `fLvl` / `fCopy` maps!
  -- Every map `g` that leaves banks (`[dataW, logW)`) and `nodeScr` (`≥ nodeScrBase`) fixed
  -- and depends only on non-bank wires preserves the `(hfac, hind, hcl)` invariant!
  let ψ0 := catalyticInputKet uc S_tot dataW W (sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK) ψ
  let ψ0Core (x : Fin W → Bool) : ℂ :=
    if ∀ q : Fin W, logW ≤ q.val → x q = false then
      ψ (fun i : Fin dataW => x ⟨i.val, i.isLt.trans_le (by dsimp only [W, sumTreeWidth, sumTreeLogical, dataW]; omega)⟩)
    else 0
  have hψ0_fac (x : Fin W → Bool) :
      ψ0 x = (∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j))) * ψ0Core x := by
    unfold ψ0 catalyticInputKet ψ0Core
    have hlog_def : dataW + S_tot * cosetBankWidth uc = logW := rfl
    simp only [hlog_def]
    by_cases hsc : ∀ q : Fin W, logW ≤ q.val → x q = false
    · rw [ite_eq_left hsc, ite_eq_left hsc, mul_comm]
    · rw [ite_eq_right hsc, ite_eq_right hsc, mul_zero]
  -- Define `compFwd m` = `fLvl 0 ∘ fLvl 1 ∘ ... ∘ fLvl (m - 1)` (corresponding to `run ((range m).flatMap pLvl)`)
  -- and `compRev m` = `fLvl (R_FIXED - 1) ∘ ... ∘ fLvl (R_FIXED - m)`!
  let stepF (l : ℕ) (x : Fin W → Bool) : Fin W → Bool :=
    if hl : l < R_FIXED then fLvl l hl x else x
  have hstepF_good (l : ℕ) :
      (∀ x q, (dataW ≤ q.val ∧ q.val < logW) ∨ nodeScrBase ≤ q.val → stepF l x q = x q) ∧
      (∀ x y, (∀ q : Fin W, (q.val < dataW ∨ logW ≤ q.val) → x q = y q) →
        ∀ q : Fin W, (q.val < dataW ∨ logW ≤ q.val) → stepF l x q = stepF l y q) := by
    constructor
    · intro x q hq
      unfold stepF; split
      · rename_i hl
        apply hfLvl_other l hl x q
        have hll : (l + 1) * levelStride ≤ R_FIXED * levelStride := Nat.mul_le_mul_right levelStride hl
        rcases hq with ⟨h1, h2⟩ | h3
        · left; dsimp [levelBufBase, padLeafBase]; omega
        · right; dsimp [nodeScrBase] at h3; omega
      · rfl
    · intro x y hxy q hq
      unfold stepF; split
      · rename_i hl
        by_cases hbuf : levelBufBase + l * levelStride ≤ q.val ∧ q.val < levelBufBase + (l + 1) * levelStride
        · dsimp only [fLvl]
          by_cases hex : ∃ (s : Fin (B ^ (R_FIXED - 1 - l))) (i : Fin nodeDataW),
              eLvl l hl s ⟨i.val, i.isLt.trans_le hnodeData_le⟩ = q
          · obtain ⟨s, i, rfl⟩ := hex
            rw [repPlacedInvolutive_at_data hnodeData_le (eLvl l hl) (heLvl_disj l hl),
                repPlacedInvolutive_at_data hnodeData_le (eLvl l hl) (heLvl_disj l hl)]
            apply congrArg (fun g => radixNodeWord B K g i); funext j; apply hxy
            rw [heLvl_val l hl]; dsimp only [levelAddr]
            by_cases h1 : j.val < B * K
            · simp only [h1, ite_true]
              have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
              have hdm : j.val % K < K := Nat.mod_lt _ hKpos
              by_cases hl0 : l = 0
              · simp only [hl0, ite_true]
                split
                · rename_i hiu; left
                  have := Nat.mul_le_mul_right K hiu; rw [Nat.succ_mul] at this
                  dsimp [dataW, sumTreeDataWidth]; omega
                · right; dsimp [padLeafBase]; omega
              · simp only [hl0, ite_false]; right; dsimp [levelBufBase, padLeafBase]; omega
            · simp only [h1, j.isLt, ite_false, ite_true]; right; dsimp [levelBufBase, padLeafBase]; omega
          · rw [repPlacedInvolutive_outside hnodeData_le (eLvl l hl) _ x q (fun s i hi => hex ⟨s, i, hi⟩),
                repPlacedInvolutive_outside hnodeData_le (eLvl l hl) _ y q (fun s i hi => hex ⟨s, i, hi⟩)]
            exact hxy q hq
        · rw [hfLvl_other l hl x q (by omega), hfLvl_other l hl y q (by omega)]; exact hxy q hq
      · exact hxy q hq
  -- General sequence runner for any list `ls : List ℕ` of levels `< R_FIXED`!
  let composeLevels (ls : List ℕ) (x : Fin W → Bool) : Fin W → Bool :=
    ls.foldl (fun acc l => stepF l acc) x
  have hcomp_nil (x : Fin W → Bool) : composeLevels [] x = x := rfl
  have hcomp_cons (l : ℕ) (ls : List ℕ) (x : Fin W → Bool) :
      composeLevels (l :: ls) x = composeLevels ls (stepF l x) := rfl
  have hcomp_app (as bs : List ℕ) (x : Fin W → Bool) :
      composeLevels (as ++ bs) x = composeLevels bs (composeLevels as x) :=
    List.foldl_append
  have hcomp_good (ls : List ℕ) :
      (∀ x q, (dataW ≤ q.val ∧ q.val < logW) ∨ nodeScrBase ≤ q.val → composeLevels ls x q = x q) ∧
      (∀ x y, (∀ q : Fin W, (q.val < dataW ∨ logW ≤ q.val) → x q = y q) →
        ∀ q : Fin W, (q.val < dataW ∨ logW ≤ q.val) → composeLevels ls x q = composeLevels ls y q) := by
    induction ls with
    | nil => exact ⟨fun _ _ _ => rfl, fun _ _ hxy q hq => hxy q hq⟩
    | cons l ls ih =>
      constructor
      · intro x q hq; rw [hcomp_cons, ih.1 _ q hq, (hstepF_good l).1 x q hq]
      · intro x y hxy q hq; rw [hcomp_cons, hcomp_cons]; exact ih.2 _ _ ((hstepF_good l).2 x y hxy) q hq
  have hrun_levels (ls : List ℕ) (hls : ∀ l ∈ ls, l < R_FIXED) (ξ ξCore : Ket (Fin W))
      (hfac : ∀ x, ξ x = (∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j))) * ξCore x)
      (hind : ∀ x y, (∀ q : Fin W, (q.val < dataW ∨ logW ≤ q.val) → x q = y q) → ξCore x = ξCore y)
      (hcl : ∀ x, (∃ q : Fin W, nodeScrBase ≤ q.val ∧ x q = true) → ξCore x = 0) :
      run (ls.flatMap pLvl) ξ = ξ ∘ composeLevels ls.reverse := by
    induction ls generalizing ξ ξCore with
    | nil => simp [run_nil]; rfl
    | cons l rest ih =>
      rw [List.flatMap_cons, run_append, List.reverse_cons]
      have hl : l < R_FIXED := hls l List.mem_cons_self
      rw [hpLvl_step l hl ξ ξCore hfac hind hcl]
      have hstep_eq : fLvl l hl = stepF l := by funext x; simp [stepF, hl]
      rw [hstep_eq]
      have hfac' (x : Fin W → Bool) :
          (ξ ∘ stepF l) x = (∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j))) * (ξCore ∘ stepF l) x := by
        simp only [Function.comp_apply, hfac (stepF l x)]
        apply congrArg (· * ξCore (stepF l x))
        apply Finset.prod_congr rfl; intro s _
        apply congrArg (cosetBankKet uc); funext j
        have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right bankW s.isLt
        have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        rw [(hstepF_good l).1 x (bankWire s j) (Or.inl ⟨by dsimp [bankWire]; omega, by dsimp only [bankWire, logW, sumTreeLogical, dataW, S_tot, bankW, uc] at *; omega⟩)]
      rw [ih (fun r hr => hls r (List.mem_cons_of_mem _ hr)) (ξ ∘ stepF l) (ξCore ∘ stepF l) hfac'
        (fun x y hxy => hind _ _ ((hstepF_good l).2 x y hxy))
        (fun x ⟨q, hq, hxt⟩ => hcl _ ⟨q, hq, by rw [(hstepF_good l).1 x q (Or.inr hq)]; exact hxt⟩)]
      funext x; simp only [Function.comp_apply, hcomp_app, hcomp_cons, hcomp_nil]
  -- Execute `pFwd`, `pCopy`, `pRev`!
  have hS1 : run pFwd ψ0 = ψ0 ∘ composeLevels (List.range R_FIXED).reverse :=
    hrun_levels (List.range R_FIXED) (fun l hl => List.mem_range.mp hl) ψ0 ψ0Core hψ0_fac
      (fun x y hxy => by
        dsimp only [ψ0Core]
        have hiff : (∀ q : Fin W, logW ≤ q.val → x q = false) ↔ (∀ q : Fin W, logW ≤ q.val → y q = false) := by
          constructor <;> intro h q hq <;> [rw [← hxy q (Or.inr hq)]; rw [hxy q (Or.inr hq)]] <;> exact h q hq
        by_cases hx : ∀ q : Fin W, logW ≤ q.val → x q = false
        · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]; apply congrArg ψ; funext i; exact hxy _ (Or.inl i.isLt)
        · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (hiff.mpr hy))])
      (fun x ⟨q, hq, hxt⟩ => by
        dsimp only [ψ0Core]
        have hno : ¬ ∀ q' : Fin W, logW ≤ q'.val → x q' = false := fun h => by
          have := h q (by dsimp [nodeScrBase, levelBufBase, padLeafBase] at hq; omega); rw [hxt] at this; cases this
        rw [ite_eq_right hno])
  have hS2 : run pCopy (ψ0 ∘ composeLevels (List.range R_FIXED).reverse) =
      (ψ0 ∘ composeLevels (List.range R_FIXED).reverse) ∘ fCopy := hpCopy_act _
  have hfCopy_other (x : Fin W → Bool) (q : Fin W) (hq : q.val < u * K ∨ dataW ≤ q.val) :
      fCopy x q = x q := by
    unfold fCopy
    have hno : ¬ ∃ j : Fin K, true = true ∧ u * K + j.val = q.val := by
      rintro ⟨j, _, heq⟩; dsimp [dataW, sumTreeDataWidth] at hq; omega
    exact dite_eq_right hno
  have hrev_list : ((List.range R_FIXED).map (fun l => R_FIXED - 1 - l)).reverse = List.range R_FIXED := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at h1 h2 ⊢
    omega
  have hpRev_eq : pRev = ((List.range R_FIXED).map (fun l => R_FIXED - 1 - l)).flatMap pLvl := by
    simp [pRev, List.flatMap_map]
  have hS3 : run pRev ((ψ0 ∘ composeLevels (List.range R_FIXED).reverse) ∘ fCopy) =
      ((ψ0 ∘ composeLevels (List.range R_FIXED).reverse) ∘ fCopy) ∘ composeLevels (List.range R_FIXED) := by
    rw [hpRev_eq]
    have hrun := hrun_levels ((List.range R_FIXED).map (fun l => R_FIXED - 1 - l))
      (fun l hl => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl; have := List.mem_range.mp ha; omega)
      ((ψ0 ∘ composeLevels (List.range R_FIXED).reverse) ∘ fCopy)
      ((ψ0Core ∘ composeLevels (List.range R_FIXED).reverse) ∘ fCopy)
      (fun x => by
        simp only [Function.comp_apply, hψ0_fac]
        apply congrArg (· * ψ0Core (composeLevels (List.range R_FIXED).reverse (fCopy x)))
        apply Finset.prod_congr rfl; intro s _
        apply congrArg (cosetBankKet uc); funext j
        have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right bankW s.isLt
        have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        have hqB : dataW ≤ (bankWire s j).val ∧ (bankWire s j).val < logW :=
          ⟨by dsimp [bankWire]; omega, by dsimp only [bankWire, logW, sumTreeLogical, dataW, S_tot, bankW, uc] at *; omega⟩
        rw [(hcomp_good _).1 _ (bankWire s j) (Or.inl hqB), hfCopy_other x (bankWire s j) (Or.inr hqB.1)])
      (fun x y hxy => by
        simp only [Function.comp_apply, ψ0Core]
        have hCp (q : Fin W) (hq : q.val < dataW ∨ logW ≤ q.val) : fCopy x q = fCopy y q := by
          unfold fCopy
          split
          · rw [hxy q hq, hxy _ (Or.inr (by dsimp [rootBase, levelBufBase, padLeafBase]; omega))]
          · exact hxy q hq
        have hCF := (hcomp_good (List.range R_FIXED).reverse).2 (fCopy x) (fCopy y) hCp
        have hiff : (∀ q : Fin W, logW ≤ q.val → composeLevels (List.range R_FIXED).reverse (fCopy x) q = false) ↔
            (∀ q : Fin W, logW ≤ q.val → composeLevels (List.range R_FIXED).reverse (fCopy y) q = false) := by
          constructor <;> intro h q hq <;> [rw [← hCF q (Or.inr hq)]; rw [hCF q (Or.inr hq)]] <;> exact h q hq
        by_cases hx : ∀ q : Fin W, logW ≤ q.val → composeLevels (List.range R_FIXED).reverse (fCopy x) q = false
        · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]; apply congrArg ψ; funext i; exact hCF _ (Or.inl i.isLt)
        · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (hiff.mpr hy))])
      (fun x ⟨q, hq, hxt⟩ => by
        simp only [Function.comp_apply, ψ0Core]
        have hno : ¬ ∀ q' : Fin W, logW ≤ q'.val → composeLevels (List.range R_FIXED).reverse (fCopy x) q' = false := fun h => by
          have := h q (by dsimp [nodeScrBase, levelBufBase, padLeafBase] at hq; omega)
          rw [(hcomp_good _).1 _ q (Or.inr hq),
              hfCopy_other x q (Or.inr (by dsimp [nodeScrBase, levelBufBase, padLeafBase, logW, sumTreeLogical] at hq; omega)),
              hxt] at this
          cases this
        rw [ite_eq_right hno])
    rw [hrev_list] at hrun
    exact hrun
  change run p ψ0 = _
  simp only [p, run_append, hS1, hS2, hS3]
  -- Now evaluate `x_fin := composeLevels (range R_FIXED).reverse (fCopy (composeLevels (range R_FIXED) x))`!
  -- Key observation: `fCopy` ONLY modifies `[u * K, dataW)` (output bits!), and NONE of `stepF l` ever reads OR writes `[u * K, dataW)`!
  have hstepF_comm_copy (l : ℕ) (x : Fin W → Bool) (q : Fin W) (hq : q.val < u * K ∨ dataW ≤ q.val) :
      stepF l (fCopy x) q = stepF l x q := by
    unfold stepF; split
    · rename_i hl
      dsimp only [fLvl]
      by_cases hex : ∃ (s : Fin (B ^ (R_FIXED - 1 - l))) (i : Fin nodeDataW),
          eLvl l hl s ⟨i.val, i.isLt.trans_le hnodeData_le⟩ = q
      · obtain ⟨s, i, rfl⟩ := hex
        rw [repPlacedInvolutive_at_data hnodeData_le (eLvl l hl) (heLvl_disj l hl),
            repPlacedInvolutive_at_data hnodeData_le (eLvl l hl) (heLvl_disj l hl)]
        apply congrArg (fun f => radixNodeWord B K f i); funext j; apply hfCopy_other
        rw [heLvl_val l hl]; dsimp only [levelAddr]
        by_cases h1 : j.val < B * K
        · simp only [h1, ite_true]
          have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
          have hdm : j.val % K < K := Nat.mod_lt _ hKpos
          by_cases hl0 : l = 0
          · simp only [hl0, ite_true]
            split
            · rename_i hiu; left; have := Nat.mul_le_mul_right K hiu; rw [Nat.succ_mul] at this; omega
            · right; dsimp [padLeafBase, logW, sumTreeLogical]; omega
          · simp only [hl0, ite_false]; right; dsimp [levelBufBase, padLeafBase, logW, sumTreeLogical]; omega
        · simp only [h1, j.isLt, ite_false, ite_true]; right; dsimp [levelBufBase, padLeafBase, logW, sumTreeLogical]; omega
      · rw [repPlacedInvolutive_outside hnodeData_le (eLvl l hl) _ _ q (fun s i hi => hex ⟨s, i, hi⟩),
            repPlacedInvolutive_outside hnodeData_le (eLvl l hl) _ _ q (fun s i hi => hex ⟨s, i, hi⟩)]
        exact hfCopy_other x q hq
    · exact hfCopy_other x q hq
  have hstepF_out (l : ℕ) (x : Fin W → Bool) (q : Fin W) (hq : u * K ≤ q.val ∧ q.val < dataW) :
      stepF l x q = x q := by
    unfold stepF; split
    · rename_i hl; exact hfLvl_other l hl x q (Or.inl (by dsimp [levelBufBase, padLeafBase, logW, sumTreeLogical]; omega))
    · rfl
  -- So `composeLevels ls` leaves `[u * K, dataW)` unchanged AND commutes with `fCopy` on all wires outside `[u * K, dataW)`!
  have hcomp_out (ls : List ℕ) (x : Fin W → Bool) (q : Fin W) (hq : u * K ≤ q.val ∧ q.val < dataW) :
      composeLevels ls x q = x q := by
    induction ls generalizing x with
    | nil => rfl
    | cons l ls ih => rw [hcomp_cons, ih, hstepF_out l x q hq]
  have hcomp_nonOut_copy (ls : List ℕ) (x y : Fin W → Bool)
      (hxy : ∀ q : Fin W, (q.val < u * K ∨ dataW ≤ q.val) → x q = y q) :
      ∀ q : Fin W, (q.val < u * K ∨ dataW ≤ q.val) → composeLevels ls x q = composeLevels ls y q := by
    induction ls generalizing x y with
    | nil => exact hxy
    | cons l ls ih =>
      intro q hq; rw [hcomp_cons, hcomp_cons]
      apply ih _ _ (fun q' hq' => ?_) q hq
      unfold stepF; split
      · rename_i hl
        dsimp only [fLvl]
        by_cases hex : ∃ (s : Fin (B ^ (R_FIXED - 1 - l))) (i : Fin nodeDataW),
            eLvl l hl s ⟨i.val, i.isLt.trans_le hnodeData_le⟩ = q'
        · obtain ⟨s, i, rfl⟩ := hex
          rw [repPlacedInvolutive_at_data hnodeData_le (eLvl l hl) (heLvl_disj l hl),
              repPlacedInvolutive_at_data hnodeData_le (eLvl l hl) (heLvl_disj l hl)]
          apply congrArg (fun f => radixNodeWord B K f i); funext j; apply hxy
          rw [heLvl_val l hl]; dsimp only [levelAddr]
          by_cases h1 : j.val < B * K
          · simp only [h1, ite_true]
            have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
            have hdm : j.val % K < K := Nat.mod_lt _ hKpos
            by_cases hl0 : l = 0
            · simp only [hl0, ite_true]
              split
              · rename_i hiu; left; have := Nat.mul_le_mul_right K hiu; rw [Nat.succ_mul] at this; omega
              · right; dsimp [padLeafBase, logW, sumTreeLogical]; omega
            · simp only [hl0, ite_false]; right; dsimp [levelBufBase, padLeafBase, logW, sumTreeLogical]; omega
          · simp only [h1, j.isLt, ite_false, ite_true]; right; dsimp [levelBufBase, padLeafBase, logW, sumTreeLogical]; omega
        · rw [repPlacedInvolutive_outside hnodeData_le (eLvl l hl) _ x q' (fun s i hi => hex ⟨s, i, hi⟩),
              repPlacedInvolutive_outside hnodeData_le (eLvl l hl) _ y q' (fun s i hi => hex ⟨s, i, hi⟩)]
          exact hxy q' hq'
      · exact hxy q' hq'
  -- And `composeLevels ls.reverse (composeLevels ls x) = x`!
  have hcomp_cancel (ls : List ℕ) (x : Fin W → Bool) :
      composeLevels ls.reverse (composeLevels ls x) = x := by
    induction ls generalizing x with
    | nil => rfl
    | cons l ls ih =>
      rw [List.reverse_cons, hcomp_app, hcomp_cons, hcomp_cons, hcomp_nil, ih (stepF l x)]
      unfold stepF; split
      · rename_i hl; exact hfLvl_invol l hl x
      · rfl
  -- Compute the value stored in `levelBuf l` after `composeLevels (List.range (l + 1)) x` on clean scratch!
  have hlevel_val (x : Fin W → Bool) (hsc : ∀ q : Fin W, logW ≤ q.val → x q = false) :
      ∀ (m : ℕ) (hm : m ≤ R_FIXED),
        let xm := composeLevels (List.range m) x
        (∀ (l : ℕ), m ≤ l → ∀ (hlR : l < R_FIXED), ∀ s : Fin (B ^ (R_FIXED - 1 - l)), ∀ j : Fin K,
          xm ⟨levelBufBase + l * levelStride + (s.val * K + j.val), by
            have hs1 : s.val < B ^ (R_FIXED - 1) := s.isLt.trans_le (hpow_le_BR1 l)
            have htot : s.val * K + j.val < levelStride :=
              calc s.val * K + j.val < s.val * K + K := Nat.add_lt_add_left j.isLt _
                _ = (s.val + 1) * K := by ring
                _ ≤ B ^ (R_FIXED - 1) * K := Nat.mul_le_mul_right K hs1
            have hlv : l * levelStride + (s.val * K + j.val) < R_FIXED * levelStride :=
              calc l * levelStride + (s.val * K + j.val) < l * levelStride + levelStride := Nat.add_lt_add_left htot _
                _ = (l + 1) * levelStride := by ring
                _ ≤ R_FIXED * levelStride := Nat.mul_le_mul_right levelStride hlR
            rw [hW_eq]; dsimp only [nodeScrBase]; omega⟩ = false) ∧
        (∀ q : Fin W, (q.val < u * K ∨ (padLeafBase ≤ q.val ∧ q.val < levelBufBase)) → xm q = x q) ∧
        (∀ (l : ℕ) (hlm : l < m), ∀ s : Fin (B ^ (R_FIXED - 1 - l)), ∀ j : Fin K,
          xm ⟨levelBufBase + l * levelStride + (s.val * K + j.val), by
            have hs1 : s.val < B ^ (R_FIXED - 1) := s.isLt.trans_le (hpow_le_BR1 l)
            have htot : s.val * K + j.val < levelStride :=
              calc s.val * K + j.val < s.val * K + K := Nat.add_lt_add_left j.isLt _
                _ = (s.val + 1) * K := by ring
                _ ≤ B ^ (R_FIXED - 1) * K := Nat.mul_le_mul_right K hs1
            have hlv : l * levelStride + (s.val * K + j.val) < R_FIXED * levelStride :=
              calc l * levelStride + (s.val * K + j.val) < l * levelStride + levelStride := Nat.add_lt_add_left htot _
                _ = (l + 1) * levelStride := by ring
                _ ≤ R_FIXED * levelStride := Nat.mul_le_mul_right levelStride (by omega)
            rw [hW_eq]; dsimp only [nodeScrBase]; omega⟩ =
          (∑ tIdx : Fin (B ^ (l + 1)),
            if ht : s.val * B ^ (l + 1) + tIdx.val < u then
              wordVal (fun r : Fin K => x ⟨(s.val * B ^ (l + 1) + tIdx.val) * K + r.val, by
                have h1 := Nat.mul_le_mul_right K ht; rw [Nat.succ_mul] at h1
                have hlw := sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK
                dsimp only [W, sumTreeLogical, sumTreeDataWidth] at hlw ⊢; omega⟩)
            else 0).testBit j.val) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun l _ _ s j => hsc _ (by dsimp only [levelBufBase, padLeafBase]; omega),
        fun _ _ => rfl, fun l hl => by omega⟩
    | succ m' ih =>
      have hm' : m' < R_FIXED := hm
      obtain ⟨hclean_m, hfix_m, hval_m⟩ := ih (by omega)
      have hstep_app : composeLevels (List.range (m' + 1)) x = stepF m' (composeLevels (List.range m') x) := by
        rw [List.range_succ, hcomp_app, hcomp_cons, hcomp_nil]
      dsimp only
      rw [hstep_app]
      let xm := composeLevels (List.range m') x
      have hst : stepF m' xm = fLvl m' hm' xm := by simp [stepF, hm']
      rw [hst]
      refine ⟨?_, ?_, ?_⟩
      · intro l hl hlR s j
        rw [hfLvl_other m' hm' xm _ (Or.inr (by
          have := Nat.mul_le_mul_right levelStride hl; dsimp only; omega))]
        exact hclean_m l (by omega) hlR s j
      · intro q hq
        rw [hfLvl_other m' hm' xm q (Or.inl (by
          rcases hq with h1 | ⟨_, h2⟩
          · dsimp only [levelBufBase, padLeafBase, logW, sumTreeLogical, dataW, sumTreeDataWidth]; omega
          · omega))]
        exact hfix_m q hq
      · intro l hl s j
        by_cases hlm : l < m'
        · rw [hfLvl_other m' hm' xm _ (Or.inl (by
            have hs1 : s.val < B ^ (R_FIXED - 1) := s.isLt.trans_le (hpow_le_BR1 l)
            have htot : s.val * K + j.val < levelStride :=
              calc s.val * K + j.val < s.val * K + K := Nat.add_lt_add_left j.isLt _
                _ = (s.val + 1) * K := by ring
                _ ≤ B ^ (R_FIXED - 1) * K := Nat.mul_le_mul_right K hs1
            have hll : (l + 1) * levelStride ≤ m' * levelStride := Nat.mul_le_mul_right levelStride hlm
            rw [Nat.add_mul, Nat.one_mul] at hll; dsimp only; omega))]
          exact hval_m l hlm s j
        · have heq_l : l = m' := by omega
          subst heq_l
          have he : eLvl l hm' s ⟨B * K + j.val, by have := hnodeLog_le; dsimp only [nodeLog, radixNodeLogical, nodeDataW, radixNodeDataWidth] at this; omega⟩ =
              ⟨levelBufBase + l * levelStride + (s.val * K + j.val), by
                have hs1 : s.val < B ^ (R_FIXED - 1) := s.isLt.trans_le (hpow_le_BR1 l)
                have htot : s.val * K + j.val < levelStride :=
                  calc s.val * K + j.val < s.val * K + K := Nat.add_lt_add_left j.isLt _
                    _ = (s.val + 1) * K := by ring
                    _ ≤ B ^ (R_FIXED - 1) * K := Nat.mul_le_mul_right K hs1
                have hlv : l * levelStride + (s.val * K + j.val) < R_FIXED * levelStride :=
                  calc l * levelStride + (s.val * K + j.val) < l * levelStride + levelStride := Nat.add_lt_add_left htot _
                    _ = (l + 1) * levelStride := by ring
                    _ ≤ R_FIXED * levelStride := Nat.mul_le_mul_right levelStride hm'
                rw [hW_eq]; dsimp only [nodeScrBase]; omega⟩ := by
            apply Fin.ext; rw [heLvl_val l hm']; dsimp only [levelAddr]
            rw [ite_eq_right (by omega), ite_eq_left (by dsimp only [nodeDataW, radixNodeDataWidth]; omega)]; omega
          dsimp only [fLvl]
          have hj_nd : B * K + j.val < nodeDataW := by
            dsimp only [nodeDataW, radixNodeDataWidth]; omega
          rw [← he, repPlacedInvolutive_at_data hnodeData_le (eLvl l hm') (heLvl_disj l hm') (radixNodeWord B K) xm s
            ⟨B * K + j.val, hj_nd⟩]
          change radixNodeWord B K (fun q => xm (eLvl l hm' s ⟨q.val, lt_of_lt_of_le q.isLt hnodeData_le⟩))
            ⟨B * K + j.val, by omega⟩ = _
          simp only [radixNodeWord, show B * K ≤ B * K + j.val by omega, ↓reduceDIte, Nat.add_sub_cancel_left, he]
          rw [show xm ⟨levelBufBase + l * levelStride + (s.val * K + j.val), _⟩ = false from
            hclean_m l le_rfl hm' s j, Bool.false_xor]
          -- Compute each child word `i : Fin B` mod `2^K`!
          have hbit_mod (a b' : ℕ) (hmod : a % 2 ^ K = b' % 2 ^ K) : a.testBit j.val = b'.testBit j.val := by
            have h1 := Nat.testBit_mod_two_pow a K j.val
            have h2 := Nat.testBit_mod_two_pow b' K j.val
            simp only [j.isLt, decide_true, Bool.true_and] at h1 h2; rw [← h1, ← h2, hmod]
          apply hbit_mod
          cases l with
          | zero =>
            apply congrArg (· % 2 ^ K)
            rw [← (finCongr (show B = B ^ (0 + 1) by simp)).sum_comp]
            apply Finset.sum_congr rfl; intro i _
            simp only [finCongr_apply, Fin.val_cast, Nat.zero_add, pow_one]
            by_cases hiu : s.val * B + i.val < u
            · rw [dite_eq_left hiu]; apply congrArg wordVal; funext r
              have hr_lt : i.val * K + r.val < B * K := by
                have hi := Nat.mul_le_mul_right K i.isLt; rw [Nat.succ_mul] at hi; omega
              have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := r.isLt; omega)
              have hdiv : (i.val * K + r.val) / K = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
              have hmod : (i.val * K + r.val) % K = r.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
              have hq_eq : eLvl 0 hm' s ⟨i.val * K + r.val, by
                  have := hnodeLog_le; dsimp only [nodeLog, radixNodeLogical, nodeDataW, radixNodeDataWidth] at this; omega⟩ =
                  ⟨(s.val * B + i.val) * K + r.val, by
                    have := Nat.mul_le_mul_right K hiu; rw [Nat.succ_mul] at this
                    have hlw := sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK
                    dsimp only [W, sumTreeLogical, sumTreeDataWidth] at hlw ⊢; omega⟩ := by
                apply Fin.ext; rw [heLvl_val 0 hm']; dsimp only [levelAddr]
                rw [ite_eq_left hr_lt, hdiv, hmod, ite_eq_left rfl, ite_eq_left hiu]
              rw [hq_eq]
              exact hfix_m _ (Or.inl (by
                dsimp only; have := Nat.mul_le_mul_right K hiu; rw [Nat.succ_mul] at this; have := r.isLt; omega))
            · rw [dite_eq_right hiu]
              have hall0 : ∀ r : Fin K, xm (eLvl 0 hm' s ⟨i.val * K + r.val, by
                  have hi := Nat.mul_le_mul_right K i.isLt; rw [Nat.succ_mul] at hi
                  have := hnodeLog_le; dsimp only [nodeLog, radixNodeLogical, nodeDataW, radixNodeDataWidth] at this; omega⟩) = false := by
                intro r
                have hr_lt : i.val * K + r.val < B * K := by
                  have hi := Nat.mul_le_mul_right K i.isLt; rw [Nat.succ_mul] at hi; omega
                have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := r.isLt; omega)
                have hdiv : (i.val * K + r.val) / K = i.val := by
                  rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
                have hmod : (i.val * K + r.val) % K = r.val := by
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
                have hidx_BR : s.val * B + i.val < B ^ R_FIXED :=
                  calc s.val * B + i.val < s.val * B + B := Nat.add_lt_add_left i.isLt _
                    _ = (s.val + 1) * B := by ring
                    _ ≤ B ^ (R_FIXED - 1) * B := Nat.mul_le_mul_right B s.isLt
                    _ = B ^ R_FIXED := by rw [← pow_succ, Nat.sub_add_cancel hR_pos]
                have htot : (s.val * B + i.val - u) * K + r.val < (B ^ R_FIXED - u) * K :=
                  calc (s.val * B + i.val - u) * K + r.val < (s.val * B + i.val - u) * K + K := Nat.add_lt_add_left r.isLt _
                    _ = (s.val * B + i.val - u + 1) * K := by ring
                    _ ≤ (B ^ R_FIXED - u) * K := Nat.mul_le_mul_right K (by omega)
                have hr_nw : i.val * K + r.val < nodeW := by
                  have := hnodeLog_le; dsimp only [nodeLog, radixNodeLogical, nodeDataW, radixNodeDataWidth] at this; omega
                have hq_range : padLeafBase ≤ (eLvl 0 hm' s ⟨i.val * K + r.val, hr_nw⟩).val ∧
                    (eLvl 0 hm' s ⟨i.val * K + r.val, hr_nw⟩).val < levelBufBase := by
                  rw [heLvl_val 0 hm']; dsimp only [levelAddr]
                  rw [ite_eq_left hr_lt, hdiv, hmod, ite_eq_left rfl, ite_eq_right hiu]
                  dsimp only [levelBufBase]; omega
                dsimp only [xm]
                rw [hfix_m _ (Or.inr hq_range)]
                exact hsc _ (by dsimp only [padLeafBase] at hq_range; omega)
              simp only [wordVal, hall0, Bool.toNat_false, zero_mul, Finset.sum_const_zero]
          | succ l' =>
            -- Level `l' + 1`: child `i : Fin B` reads `levelBuf l'` at slot `s * B + i`!
            have hchild_mod (i : Fin B) :
                wordVal (fun r : Fin K => xm (eLvl (l' + 1) hm' s ⟨i.val * K + r.val, by
                  have hi := Nat.mul_le_mul_right K i.isLt; rw [Nat.succ_mul] at hi
                  have := hnodeLog_le; dsimp only [nodeLog, radixNodeLogical, nodeDataW, radixNodeDataWidth] at this; omega⟩)) =
                (∑ cIdx : Fin (B ^ (l' + 1)),
                  if ht : (s.val * B + i.val) * B ^ (l' + 1) + cIdx.val < u then
                    wordVal (fun r : Fin K => x ⟨((s.val * B + i.val) * B ^ (l' + 1) + cIdx.val) * K + r.val, by
                      have h1 := Nat.mul_le_mul_right K ht; rw [Nat.succ_mul] at h1
                      have hlw := sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK
                      dsimp only [W, sumTreeLogical, sumTreeDataWidth] at hlw ⊢; omega⟩)
                  else 0) % 2 ^ K := by
              rw [← wordVal_of_testBit]
              apply congrArg wordVal; funext r
              have hr_lt : i.val * K + r.val < B * K := by
                have hi := Nat.mul_le_mul_right K i.isLt; rw [Nat.succ_mul] at hi; omega
              have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := r.isLt; omega)
              have hdiv : (i.val * K + r.val) / K = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
              have hmod : (i.val * K + r.val) % K = r.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
              have hslot_lt : s.val * B + i.val < B ^ (R_FIXED - 1 - l') :=
                calc s.val * B + i.val < s.val * B + B := Nat.add_lt_add_left i.isLt _
                  _ = (s.val + 1) * B := by ring
                  _ ≤ B ^ (R_FIXED - 1 - (l' + 1)) * B := Nat.mul_le_mul_right B s.isLt
                  _ = B ^ (R_FIXED - 1 - l') := by rw [← pow_succ, show R_FIXED - 1 - (l' + 1) + 1 = R_FIXED - 1 - l' by omega]
              have he_eq : eLvl (l' + 1) hm' s ⟨i.val * K + r.val, by
                  have := hnodeLog_le; dsimp only [nodeLog, radixNodeLogical, nodeDataW, radixNodeDataWidth] at this; omega⟩ =
                  ⟨levelBufBase + l' * levelStride + ((s.val * B + i.val) * K + r.val), by
                    have hs1 : s.val * B + i.val < B ^ (R_FIXED - 1) := hslot_lt.trans_le (hpow_le_BR1 l')
                    have htot : (s.val * B + i.val) * K + r.val < levelStride :=
                      calc (s.val * B + i.val) * K + r.val < (s.val * B + i.val) * K + K := Nat.add_lt_add_left r.isLt _
                        _ = (s.val * B + i.val + 1) * K := by ring
                        _ ≤ B ^ (R_FIXED - 1) * K := Nat.mul_le_mul_right K hs1
                    have hlv : l' * levelStride + ((s.val * B + i.val) * K + r.val) < R_FIXED * levelStride :=
                      calc l' * levelStride + ((s.val * B + i.val) * K + r.val) < l' * levelStride + levelStride := Nat.add_lt_add_left htot _
                        _ = (l' + 1) * levelStride := by ring
                        _ ≤ R_FIXED * levelStride := Nat.mul_le_mul_right levelStride (by omega)
                    rw [hW_eq]; dsimp only [nodeScrBase]; omega⟩ := by
                apply Fin.ext; rw [heLvl_val (l' + 1) hm']; dsimp only [levelAddr]
                rw [ite_eq_left hr_lt, hdiv, hmod, ite_eq_right (Nat.succ_ne_zero l'), Nat.add_sub_cancel]
              rw [he_eq]
              exact hval_m l' (by omega) ⟨s.val * B + i.val, hslot_lt⟩ r
            rw [Finset.sum_congr rfl (fun i _ => hchild_mod i), ← Finset.sum_nat_mod]
            apply congrArg (· % 2 ^ K)
            -- Reindex `∑ i : Fin B, ∑ cIdx : Fin (B ^ (l' + 1))` into `∑ tIdx : Fin (B ^ (l' + 2))`!
            have hpow_eq : B * B ^ (l' + 1) = B ^ (l' + 1 + 1) := by ring
            let equivT : Fin B × Fin (B ^ (l' + 1)) ≃ Fin (B ^ (l' + 1 + 1)) :=
              finProdFinEquiv.trans (finCongr hpow_eq)
            rw [← Fintype.sum_prod_type', ← equivT.sum_comp]
            apply Finset.sum_congr rfl; rintro ⟨i, cIdx⟩ _
            have hidx_eq : s.val * B ^ (l' + 1 + 1) + (equivT (i, cIdx)).val =
                (s.val * B + i.val) * B ^ (l' + 1) + cIdx.val := by
              have hv : (equivT (i, cIdx)).val = i.val * B ^ (l' + 1) + cIdx.val := by
                change (finProdFinEquiv (i, cIdx)).val = i.val * B ^ (l' + 1) + cIdx.val
                exact finProdFinEquiv_val i cIdx
              rw [hv, pow_succ]; ring
            simp only [hidx_eq]
  -- Now finish `x_fin`!
  funext x; simp only [Function.comp_apply]
  let xFwd := composeLevels (List.range R_FIXED) x
  let xMid := fCopy xFwd
  let xFin := composeLevels (List.range R_FIXED).reverse xMid
  have hxFin_nonOut (q : Fin W) (hq : q.val < u * K ∨ dataW ≤ q.val) : xFin q = x q := by
    dsimp [xFin, xMid, xFwd]
    rw [hcomp_nonOut_copy _ (fCopy (composeLevels (List.range R_FIXED) x)) (composeLevels (List.range R_FIXED) x)
        (fun q' hq' => hfCopy_other _ q' hq') q hq,
        hcomp_cancel (List.range R_FIXED) x]
  unfold ψ0 catalyticInputKet
  have hlog_def : dataW + S_tot * cosetBankWidth uc = logW := rfl
  have hlog_def2 : sumTreeDataWidth u K + sumTreeBanks R_FIXED B * cosetBankWidth (B * B - 1) = logW := rfl
  simp only [hlog_def, hlog_def2]
  have hsc_iff : (∀ q : Fin W, logW ≤ q.val → xFin q = false) ↔ (∀ q : Fin W, logW ≤ q.val → x q = false) := by
    constructor <;> intro h q hq <;>
      [rw [← hxFin_nonOut q (Or.inr (by dsimp only [logW, sumTreeLogical] at hq; omega))];
       rw [hxFin_nonOut q (Or.inr (by dsimp only [logW, sumTreeLogical] at hq; omega))]] <;> exact h q hq
  by_cases hsc : ∀ q : Fin W, logW ≤ q.val → x q = false
  · rw [ite_eq_left (hsc_iff.mpr hsc), ite_eq_left hsc]
    have hbanks :
        (∏ s : Fin S_tot, cosetBankKet uc (fun j => xFin (bankWire s j))) =
        ∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j)) := by
      apply Finset.prod_congr rfl; intro s _; apply congrArg (cosetBankKet uc); funext j
      exact hxFin_nonOut (bankWire s j) (Or.inr (by dsimp [bankWire]; omega))
    change _ * (∏ s : Fin S_tot, cosetBankKet uc (fun j => xFin (bankWire s j))) =
        _ * (∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j)))
    rw [hbanks]
    apply congrArg (· * _); apply congrArg ψ; funext q
    by_cases hqO : u * K ≤ q.val
    · have hj_lt : q.val - u * K < K := by have := q.isLt; dsimp only [dataW, sumTreeDataWidth] at this; omega
      have hqW : u * K ≤ (⟨q.val, q.isLt.trans_le (by have hlw := sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK; dsimp only [W, sumTreeLogical, dataW] at hlw ⊢; omega)⟩ : Fin W).val ∧
          (⟨q.val, q.isLt.trans_le (by have hlw := sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK; dsimp only [W, sumTreeLogical, dataW] at hlw ⊢; omega)⟩ : Fin W).val < dataW := ⟨hqO, q.isLt⟩
      rw [hcomp_out _ _ _ hqW]
      unfold fCopy
      have hex : ∃ j : Fin K, true = true ∧ u * K + j.val = q.val := ⟨⟨q.val - u * K, hj_lt⟩, rfl, by dsimp; omega⟩
      rw [dite_eq_left hex]
      rw [hcomp_out _ x _ hqW]
      -- Evaluate `composeLevels (List.range R_FIXED) x` at `rootBase + hex.choose.val` via `hlevel_val`!
      have hroot := (hlevel_val x hsc R_FIXED le_rfl).2.2 (R_FIXED - 1) (by omega)
        ⟨0, by simp [Nat.sub_self]⟩ ⟨q.val - u * K, hj_lt⟩
      have hroot_fin : (⟨rootBase + hex.choose.val, by
          have hpos : 1 ≤ B ^ (R_FIXED - 1) := Nat.one_le_pow _ _ hBpos
          have hK_ls : K ≤ levelStride := by dsimp [levelStride]; exact Nat.le_mul_of_pos_left K hpos
          have htot : (R_FIXED - 1) * levelStride + hex.choose.val < R_FIXED * levelStride :=
            calc (R_FIXED - 1) * levelStride + hex.choose.val
                < (R_FIXED - 1) * levelStride + levelStride := Nat.add_lt_add_left (hex.choose.isLt.trans_le hK_ls) _
              _ = (R_FIXED - 1 + 1) * levelStride := by ring
              _ = R_FIXED * levelStride := by rw [Nat.sub_add_cancel hR_pos]
          dsimp only [W, sumTreeWidth, rootBase, levelBufBase, padLeafBase, logW, levelStride] at *; omega⟩ : Fin W) =
          ⟨levelBufBase + (R_FIXED - 1) * levelStride + (0 * K + (q.val - u * K)), by
            have hpos : 1 ≤ B ^ (R_FIXED - 1) := Nat.one_le_pow _ _ hBpos
            have hK_ls : K ≤ levelStride := by dsimp [levelStride]; exact Nat.le_mul_of_pos_left K hpos
            have htot : (R_FIXED - 1) * levelStride + (q.val - u * K) < R_FIXED * levelStride :=
              calc (R_FIXED - 1) * levelStride + (q.val - u * K)
                  < (R_FIXED - 1) * levelStride + levelStride := Nat.add_lt_add_left (hj_lt.trans_le hK_ls) _
                _ = (R_FIXED - 1 + 1) * levelStride := by ring
                _ = R_FIXED * levelStride := by rw [Nat.sub_add_cancel hR_pos]
            rw [hW_eq]; dsimp only [nodeScrBase]; omega⟩ := by
        apply Fin.ext; dsimp only [rootBase]; have := hex.choose_spec.2; omega
      rw [hroot_fin, hroot]
      -- Collapse `∑ tIdx : Fin (B ^ R_FIXED), if tIdx < u then ... else 0` to `∑ i : Fin u, ...`!
      have hsum_u :
          (∑ tIdx : Fin (B ^ (R_FIXED - 1 + 1)),
            if ht : 0 * B ^ (R_FIXED - 1 + 1) + tIdx.val < u then
              wordVal (fun r : Fin K => x ⟨(0 * B ^ (R_FIXED - 1 + 1) + tIdx.val) * K + r.val, by
                have h1 := Nat.mul_le_mul_right K ht; rw [Nat.succ_mul] at h1
                have hlw := sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK
                dsimp only [W, sumTreeLogical, sumTreeDataWidth] at hlw ⊢; omega⟩)
            else 0) =
          ∑ i : Fin u, wordVal (fun r : Fin K => x ⟨i.val * K + r.val, by
            have hi := Nat.mul_le_mul_right K i.isLt; rw [Nat.succ_mul] at hi
            have hlw := sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK
            dsimp only [W, sumTreeLogical, sumTreeDataWidth] at hlw ⊢; omega⟩) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun tIdx : Fin (B ^ (R_FIXED - 1 + 1)) => tIdx.val < u)]
        have hz : (∑ tIdx ∈ Finset.univ.filter (fun tIdx : Fin (B ^ (R_FIXED - 1 + 1)) => ¬ tIdx.val < u),
            if ht : 0 * B ^ (R_FIXED - 1 + 1) + tIdx.val < u then
              wordVal (fun r : Fin K => x ⟨(0 * B ^ (R_FIXED - 1 + 1) + tIdx.val) * K + r.val, by
                have h1 := Nat.mul_le_mul_right K ht; rw [Nat.succ_mul] at h1
                have hlw := sumTreeLogical_le_width R_FIXED u b B K W_add2b W_zt2b W_addK
                dsimp only [W, sumTreeLogical, sumTreeDataWidth] at hlw ⊢; omega⟩)
            else 0) = 0 :=
          Finset.sum_eq_zero fun tIdx ht => by
            have hnot : ¬ tIdx.val < u := (Finset.mem_filter.mp ht).2
            simp [hnot]
        rw [hz, Nat.add_zero]
        refine Finset.sum_bij (fun tIdx ht => ⟨tIdx.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b' _ h; exact Fin.ext (congrArg (Fin.val : Fin u → ℕ) h)
        · intro i _
          have hlt : i.val < B ^ (R_FIXED - 1 + 1) := by rw [Nat.sub_add_cancel hR_pos]; exact i.isLt.trans_le hu_le
          exact ⟨⟨i.val, hlt⟩, by simp [i.isLt], Fin.ext rfl⟩
        · intro tIdx ht
          have hlt : tIdx.val < u := (Finset.mem_filter.mp ht).2
          simp [hlt]
      rw [hsum_u]
      simp only [sumTreeWord, hqO, ↓reduceDIte]
    · change xFin _ = _
      rw [hxFin_nonOut _ (Or.inl (by dsimp only; omega))]
      simp only [sumTreeWord, hqO, ↓reduceDIte]
  · rw [ite_eq_right (fun h => hsc (hsc_iff.mp h)), ite_eq_right hsc]


end DepthReduction.Uniform.ArithmeticUniform
