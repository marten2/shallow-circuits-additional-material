module

public import DepthReduction.Uniform.ArithmeticUniformCosetSeed

/-! # Site-parametric `R`-parallel mod-`2^(k_s + 1)` in-place add/sub bank emitters -/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- `R`-parallel site-parametric in-place modular `2^(k_s + 1)` addition bank using ONE `Add(K)`
circuit (`4 * depth(addK) + 21` clocks).
For each site `s < R`, `d_s` (`K` bits), `tgt_s` (`K` bits, upper bits `> k_s` clean `0`),
and contiguous clean scratch `[scratchBase + s * stride, ...)` of stride `2 * K + (W_add - 3 * K)`
are transformed by `|d_s, tgt_s⟩ ↦ |d_s, (tgt_s + d_s) mod 2^(k_s + 1)⟩` with all scratch restored! -/
@[no_expose] def emitInPlaceAddModPow2Bank (W_Q K_Q R_Q scratchBaseQ : Query) (addK : Transducer)
    (dBaseQ tgtBaseQ kQ : Query → Query) : Transducer :=
  let W := constQ W_Q
  let K := constQ K_Q
  let R := constQ R_Q
  let W_add := constQ (declaredCircuitWidth addK)
  let work := subQ W_add (mulQ (smallQuery 3) K)
  let stride := addQ (mulQ (smallQuery 2) K) work
  let sBase (s : Query) : Query := addQ (constQ scratchBaseQ) (mulQ s stride)
  let tmp1 (s b : Query) : Query := addQ (sBase s) b
  let tmp2 (s b : Query) : Query := addQ (addQ (sBase s) K) b
  let workW (s j : Query) : Query := addQ (addQ (sBase s) (mulQ (smallQuery 2) K)) j
  let port1 (s j : Query) : Query :=
    chooseLtQ j K (addQ (dBaseQ s) j)
      (chooseLtQ j (mulQ (smallQuery 2) K) (addQ (tgtBaseQ s) (subQ j K))
        (chooseLtQ j (mulQ (smallQuery 3) K) (tmp1 s (subQ j (mulQ (smallQuery 2) K)))
          (workW s (subQ j (mulQ (smallQuery 3) K)))))
  let port2 (s j : Query) : Query :=
    chooseLtQ j K (tmp2 s j)
      (chooseLtQ j (mulQ (smallQuery 2) K) (addQ (dBaseQ s) (subQ j K))
        (chooseLtQ j (mulQ (smallQuery 3) K) (tmp1 s (subQ j (mulQ (smallQuery 2) K)))
          (workW s (subQ j (mulQ (smallQuery 3) K)))))
  let repAdd1 := replicateCircuit R addK W port1
  let repAdd2 := replicateCircuit R addK W port2
  let RK := mulQ R K
  let cnot1 := emitCNOTClock W RK
    (fun g => tmp1 (divQ g K) (modQ g K))
    (fun g => tmp2 (divQ g K) (modQ g K))
    (fun g => chooseLtQ (kQ (divQ g K)) (modQ g K) (smallQuery 0) (smallQuery 1))
  let cnot2 := emitCNOTClock W RK
    (fun g => tmp1 (divQ g K) (modQ g K))
    (fun g => addQ (tgtBaseQ (divQ g K)) (modQ g K))
    (fun g => chooseLtQ (kQ (divQ g K)) (modQ g K) (smallQuery 0) (smallQuery 1))
  let maskTmp2 := emitMaskXIndexed W RK (fun g => tmp2 (divQ g K) (modQ g K)) (fun _ => smallQuery 1)
  let maskTmp12 := emitMaskXIndexed W (mulQ (smallQuery 2) RK)
    (fun g => chooseLtQ g RK (tmp1 (divQ g K) (modQ g K))
      (tmp2 (divQ (subQ g RK) K) (modQ (subQ g RK) K)))
    (fun _ => smallQuery 1)
  let subStep := serialGen maskTmp2 (serialGen repAdd2 maskTmp12)
  let swapStep := emitSwapBank W RK
    (fun g => addQ (tgtBaseQ (divQ g K)) (modQ g K))
    (fun g => tmp2 (divQ g K) (modQ g K))
    (fun _ => smallQuery 1)
  let stageA := serialGen repAdd1 (serialGen cnot1 repAdd1)
  let stageB := serialGen subStep (serialGen cnot2 subStep)
  serialGen stageA (serialGen stageB swapStep)

/-- `R`-parallel site-parametric in-place modular `2^(k_s + 1)` subtraction bank (`4 * depth(addK) + 29`). -/
@[no_expose] def emitInPlaceSubModPow2Bank (W_Q K_Q R_Q scratchBaseQ : Query) (addK : Transducer)
    (dBaseQ tgtBaseQ kQ : Query → Query) : Transducer :=
  let W := constQ W_Q
  let K := constQ K_Q
  let R := constQ R_Q
  let RK := mulQ R K
  let maskTgt := emitMaskXIndexed W RK
    (fun g => addQ (tgtBaseQ (divQ g K)) (modQ g K))
    (fun g => chooseLtQ (kQ (divQ g K)) (modQ g K) (smallQuery 0) (smallQuery 1))
  serialGen maskTgt
    (serialGen (emitInPlaceAddModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ) maskTgt)

/-- Inverse basis permutation for `emitInPlaceAddModPow2Bank` (subtracts `d_s` mod `2^(k_s + 1)` from `tgt_s`). -/
noncomputable def modPow2BankAddInv {W K R : ℕ} (dBase tgtBase kFn : ℕ → ℕ)
    (hdB : ∀ s < R, dBase s + K ≤ W) (htB : ∀ s < R, tgtBase s + K ≤ W)
    (hkB : ∀ s < R, kFn s < K) (x : Fin W → Bool) : Fin W → Bool :=
  fun q =>
    if h : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val then
      let s := h.choose
      let b := h.choose_spec.choose
      let ks := kFn s.val
      let dW : Fin (ks + 1) → Bool := fun j => x ⟨dBase s.val + j.val, by have := hdB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
      let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s.val + j.val, by have := htB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
      (((wordVal tW : ZMod (2 ^ (ks + 1))) - (wordVal dW : ZMod (2 ^ (ks + 1)))).val).testBit b.val
    else x q

/-- Inverse basis permutation for `emitInPlaceSubModPow2Bank` (adds `d_s` mod `2^(k_s + 1)` to `tgt_s`). -/
noncomputable def modPow2BankSubInv {W K R : ℕ} (dBase tgtBase kFn : ℕ → ℕ)
    (hdB : ∀ s < R, dBase s + K ≤ W) (htB : ∀ s < R, tgtBase s + K ≤ W)
    (hkB : ∀ s < R, kFn s < K) (x : Fin W → Bool) : Fin W → Bool :=
  fun q =>
    if h : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val then
      let s := h.choose
      let b := h.choose_spec.choose
      let ks := kFn s.val
      let dW : Fin (ks + 1) → Bool := fun j => x ⟨dBase s.val + j.val, by have := hdB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
      let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s.val + j.val, by have := htB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
      ((wordVal tW + wordVal dW)).testBit b.val
    else x q

theorem modPow2BankAddInv_at {W K R : ℕ} (dBase tgtBase kFn : ℕ → ℕ)
    (hdB : ∀ s < R, dBase s + K ≤ W) (htB : ∀ s < R, tgtBase s + K ≤ W)
    (hkB : ∀ s < R, kFn s < K)
    (htgt_uniq : ∀ {s₁ s₂ : Fin R} {b₁ b₂ : Fin K},
      tgtBase s₁.val + b₁.val = tgtBase s₂.val + b₂.val → s₁ = s₂ ∧ b₁ = b₂)
    (x : Fin W → Bool) (s : Fin R) (b : Fin K) (hbk : b.val ≤ kFn s.val)
    (q : Fin W) (hq : tgtBase s.val + b.val = q.val) :
    modPow2BankAddInv dBase tgtBase kFn hdB htB hkB x q =
      let ks := kFn s.val
      let dW : Fin (ks + 1) → Bool := fun j => x ⟨dBase s.val + j.val, by have := hdB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
      let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s.val + j.val, by have := htB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
      (((wordVal tW : ZMod (2 ^ (ks + 1))) - (wordVal dW : ZMod (2 ^ (ks + 1)))).val).testBit b.val := by
  have hex : ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val := ⟨s, b, hbk, hq⟩
  have hch := htgt_uniq (hex.choose_spec.choose_spec.2.trans hq.symm)
  unfold modPow2BankAddInv
  rw [dite_eq_left hex]
  have hsub (s' : Fin R) (b' : Fin K) (hs' : s' = s) (hb' : b' = b) :
      (let ks := kFn s'.val
       let dW : Fin (ks + 1) → Bool := fun j => x ⟨dBase s'.val + j.val, by have := hdB s'.val s'.isLt; have := hkB s'.val s'.isLt; omega⟩
       let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s'.val + j.val, by have := htB s'.val s'.isLt; have := hkB s'.val s'.isLt; omega⟩
       (((wordVal tW : ZMod (2 ^ (ks + 1))) - (wordVal dW : ZMod (2 ^ (ks + 1)))).val).testBit b'.val) =
      (let ks := kFn s.val
       let dW : Fin (ks + 1) → Bool := fun j => x ⟨dBase s.val + j.val, by have := hdB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
       let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s.val + j.val, by have := htB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
       (((wordVal tW : ZMod (2 ^ (ks + 1))) - (wordVal dW : ZMod (2 ^ (ks + 1)))).val).testBit b.val) := by
    subst s' b'; rfl
  exact hsub hex.choose hex.choose_spec.choose hch.1 hch.2

theorem modPow2BankSubInv_at {W K R : ℕ} (dBase tgtBase kFn : ℕ → ℕ)
    (hdB : ∀ s < R, dBase s + K ≤ W) (htB : ∀ s < R, tgtBase s + K ≤ W)
    (hkB : ∀ s < R, kFn s < K)
    (htgt_uniq : ∀ {s₁ s₂ : Fin R} {b₁ b₂ : Fin K},
      tgtBase s₁.val + b₁.val = tgtBase s₂.val + b₂.val → s₁ = s₂ ∧ b₁ = b₂)
    (x : Fin W → Bool) (s : Fin R) (b : Fin K) (hbk : b.val ≤ kFn s.val)
    (q : Fin W) (hq : tgtBase s.val + b.val = q.val) :
    modPow2BankSubInv dBase tgtBase kFn hdB htB hkB x q =
      let ks := kFn s.val
      let dW : Fin (ks + 1) → Bool := fun j => x ⟨dBase s.val + j.val, by have := hdB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
      let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s.val + j.val, by have := htB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
      ((wordVal tW + wordVal dW)).testBit b.val := by
  have hex : ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val := ⟨s, b, hbk, hq⟩
  have hch := htgt_uniq (hex.choose_spec.choose_spec.2.trans hq.symm)
  unfold modPow2BankSubInv
  rw [dite_eq_left hex]
  have hsub (s' : Fin R) (b' : Fin K) (hs' : s' = s) (hb' : b' = b) :
      (let ks := kFn s'.val
       let dW : Fin (ks + 1) → Bool := fun j => x ⟨dBase s'.val + j.val, by have := hdB s'.val s'.isLt; have := hkB s'.val s'.isLt; omega⟩
       let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s'.val + j.val, by have := htB s'.val s'.isLt; have := hkB s'.val s'.isLt; omega⟩
       ((wordVal tW + wordVal dW)).testBit b'.val) =
      (let ks := kFn s.val
       let dW : Fin (ks + 1) → Bool := fun j => x ⟨dBase s.val + j.val, by have := hdB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
       let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s.val + j.val, by have := htB s.val s.isLt; have := hkB s.val s.isLt; omega⟩
       ((wordVal tW + wordVal dW)).testBit b.val) := by
    subst s' b'; rfl
  exact hsub hex.choose hex.choose_spec.choose hch.1 hch.2

/-! ### Private modular helpers for `emitInPlaceAddModPow2Bank_read` -/

private def mp2SBase (scratchBase stride s : ℕ) : ℕ := scratchBase + s * stride
private def mp2Tmp1 (scratchBase stride s b : ℕ) : ℕ := mp2SBase scratchBase stride s + b
private def mp2Tmp2 (scratchBase stride K s b : ℕ) : ℕ := mp2SBase scratchBase stride s + K + b
private def mp2Work (scratchBase stride K s j : ℕ) : ℕ := mp2SBase scratchBase stride s + 2 * K + j
private def mp2Tmp12 (R K scratchBase stride g : ℕ) : ℕ :=
  if g < R * K then mp2Tmp1 scratchBase stride (g / K) (g % K)
  else mp2Tmp2 scratchBase stride K ((g - R * K) / K) ((g - R * K) % K)

private def mp2Addr1 (K scratchBase W_add : ℕ) (dBase tgtBase : ℕ → ℕ) (s j : ℕ) : ℕ :=
  let stride := 2 * K + (W_add - 3 * K)
  if j < K then dBase s + j
  else if j < 2 * K then tgtBase s + (j - K)
  else if j < 3 * K then mp2Tmp1 scratchBase stride s (j - 2 * K)
  else mp2Work scratchBase stride K s (j - 3 * K)

private def mp2Addr2 (K scratchBase W_add : ℕ) (dBase : ℕ → ℕ) (s j : ℕ) : ℕ :=
  let stride := 2 * K + (W_add - 3 * K)
  if j < K then mp2Tmp2 scratchBase stride K s j
  else if j < 2 * K then dBase s + (j - K)
  else if j < 3 * K then mp2Tmp1 scratchBase stride s (j - 2 * K)
  else mp2Work scratchBase stride K s (j - 3 * K)

private theorem mp2_sBase_lt {W K R scratchBase W_add : ℕ}
    (_hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W) (s : Fin R) :
    mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s.val + (2 * K + (W_add - 3 * K)) ≤
      scratchBase + R * (2 * K + (W_add - 3 * K)) := by
  let stride := 2 * K + (W_add - 3 * K)
  have h1 : s.val * stride + stride = (s.val + 1) * stride := by ring
  have h2 : (s.val + 1) * stride ≤ R * stride := Nat.mul_le_mul_right stride s.isLt
  dsimp [mp2SBase, stride] at *; omega

private theorem mp2_scratch_disj {K R scratchBase W_add : ℕ}
    (s₁ s₂ : Fin R) (o₁ o₂ : ℕ)
    (ho₁ : o₁ < 2 * K + (W_add - 3 * K)) (ho₂ : o₂ < 2 * K + (W_add - 3 * K))
    (heq : mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s₁.val + o₁ =
           mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s₂.val + o₂) :
    s₁ = s₂ ∧ o₁ = o₂ := by
  let stride := 2 * K + (W_add - 3 * K)
  have ho₁' : o₁ < stride := ho₁
  have ho₂' : o₂ < stride := ho₂
  have h1 : s₁.val * stride + o₁ = s₂.val * stride + o₂ := by dsimp [mp2SBase, stride] at heq ⊢; omega
  have hs_eq : s₁.val = s₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (s₁.val + 1) * stride ≤ s₂.val * stride := Nat.mul_le_mul_right stride hlt
      have : s₁.val * stride + stride ≤ s₂.val * stride := by linarith
      omega
    · have : (s₂.val + 1) * stride ≤ s₁.val * stride := Nat.mul_le_mul_right stride hgt
      have : s₂.val * stride + stride ≤ s₁.val * stride := by linarith
      omega
  exact ⟨Fin.ext hs_eq, by rw [hs_eq] at h1; omega⟩

private theorem mp2_tgt_uniq {K R : ℕ} {dBase tgtBase : ℕ → ℕ}
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂)
    {s₁ s₂ : Fin R} {b₁ b₂ : Fin K} (heq : tgtBase s₁.val + b₁.val = tgtBase s₂.val + b₂.val) :
    s₁ = s₂ ∧ b₁ = b₂ := by
  have hs : s₁ = s₂ := by
    by_contra hne
    exact (hsite_disj s₁.val s₂.val s₁.isLt s₂.isLt (fun e => hne (Fin.ext e)) b₁.val b₁.isLt b₂.val b₂.isLt).2.2.2 heq
  subst hs; exact ⟨rfl, Fin.ext (by omega)⟩

private theorem mp2_tmp2_uniq {K R scratchBase W_add : ℕ}
    {s₁ s₂ : Fin R} {b₁ b₂ : Fin K}
    (heq : mp2Tmp2 scratchBase (2 * K + (W_add - 3 * K)) K s₁.val b₁.val =
           mp2Tmp2 scratchBase (2 * K + (W_add - 3 * K)) K s₂.val b₂.val) :
    s₁ = s₂ ∧ b₁ = b₂ := by
  have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s₁ s₂ (K + b₁.val) (K + b₂.val)
    (by omega) (by omega) (by dsimp [mp2Tmp2, mp2SBase] at heq ⊢; omega)
  exact ⟨hs, Fin.ext (by omega)⟩

private theorem mp2_div_lt {R K g : ℕ} (hg : g < R * K) : g / K < R ∧ g % K < K := by
  have hKpos : 0 < K := repRow_nonempty hg
  exact ⟨(Nat.div_lt_iff_lt_mul hKpos).mpr hg, Nat.mod_lt _ hKpos⟩

private theorem mp2_addr1_lt {W K R scratchBase W_add : ℕ} {dBase tgtBase : ℕ → ℕ}
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (htB : ∀ s < R, tgtBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (s : Fin R) (j : Fin W_add) :
    mp2Addr1 K scratchBase W_add dBase tgtBase s.val j.val < W := by
  have := hdB s.val s.isLt; have := htB s.val s.isLt; have := mp2_sBase_lt hSB s; have := j.isLt
  dsimp [mp2Addr1, mp2Tmp1, mp2Work, mp2SBase] at *; split_ifs <;> omega

private theorem mp2_addr2_lt {W K R scratchBase W_add : ℕ} {dBase : ℕ → ℕ}
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (s : Fin R) (j : Fin W_add) :
    mp2Addr2 K scratchBase W_add dBase s.val j.val < W := by
  have := hdB s.val s.isLt; have := mp2_sBase_lt hSB s; have := j.isLt
  dsimp [mp2Addr2, mp2Tmp1, mp2Tmp2, mp2Work, mp2SBase] at *; split_ifs <;> omega

private def mp2Off1 (K j : ℕ) : ℕ := if j < 3 * K then j - 2 * K else 2 * K + (j - 3 * K)
private def mp2Off2 (K j : ℕ) : ℕ := if j < K then K + j else if j < 3 * K then j - 2 * K else 2 * K + (j - 3 * K)

private theorem mp2_addr1_scr {K scratchBase W_add : ℕ} (dBase tgtBase : ℕ → ℕ)
    (s j : ℕ) (h2 : ¬ j < 2 * K) (hj : j < W_add) :
    mp2Addr1 K scratchBase W_add dBase tgtBase s j =
      mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s + mp2Off1 K j ∧
    mp2Off1 K j < 2 * K + (W_add - 3 * K) := by
  have h1 : ¬ j < K := by omega
  by_cases h3 : j < 3 * K
  · exact ⟨by simp [mp2Addr1, mp2Off1, mp2Tmp1, h1, h2, h3], by simp [mp2Off1, h3]; omega⟩
  · exact ⟨by simp [mp2Addr1, mp2Off1, mp2Work, h1, h2, h3, Nat.add_assoc], by simp [mp2Off1, h3]; omega⟩

private theorem mp2_off1_inj {K a b : ℕ} (ha : ¬ a < 2 * K) (hb : ¬ b < 2 * K)
    (h : mp2Off1 K a = mp2Off1 K b) : a = b := by
  by_cases ha3 : a < 3 * K <;> by_cases hb3 : b < 3 * K <;> simp [mp2Off1, ha3, hb3] at h <;> omega

private theorem mp2_addr2_scr {K scratchBase W_add : ℕ} (dBase : ℕ → ℕ)
    (s j : ℕ) (hnot : j < K ∨ ¬ j < 2 * K) (hj : j < W_add) :
    mp2Addr2 K scratchBase W_add dBase s j =
      mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s + mp2Off2 K j ∧
    mp2Off2 K j < 2 * K + (W_add - 3 * K) := by
  rcases hnot with h1 | h2
  · exact ⟨by simp [mp2Addr2, mp2Off2, mp2Tmp2, h1, Nat.add_assoc], by simp [mp2Off2, h1]; omega⟩
  · have h1 : ¬ j < K := by omega
    by_cases h3 : j < 3 * K
    · exact ⟨by simp [mp2Addr2, mp2Off2, mp2Tmp1, h1, h2, h3], by simp [mp2Off2, h1, h3]; omega⟩
    · exact ⟨by simp [mp2Addr2, mp2Off2, mp2Work, h1, h2, h3, Nat.add_assoc], by simp [mp2Off2, h1, h3]; omega⟩

private theorem mp2_off2_inj {K a b : ℕ} (ha : a < K ∨ ¬ a < 2 * K) (hb : b < K ∨ ¬ b < 2 * K)
    (h : mp2Off2 K a = mp2Off2 K b) : a = b := by
  rcases ha with ha1 | ha2
  · rcases hb with hb1 | hb2
    · simp [mp2Off2, ha1, hb1] at h; omega
    · have hb1 : ¬ b < K := by omega
      by_cases hb3 : b < 3 * K <;> simp [mp2Off2, ha1, hb1, hb3] at h <;> omega
  · have ha1 : ¬ a < K := by omega
    rcases hb with hb1 | hb2
    · by_cases ha3 : a < 3 * K <;> simp [mp2Off2, ha1, ha3, hb1] at h <;> omega
    · have hb1 : ¬ b < K := by omega
      by_cases ha3 : a < 3 * K <;> by_cases hb3 : b < 3 * K <;>
        simp [mp2Off2, ha1, ha3, hb1, hb3] at h <;> omega

private theorem mp2_e1_inj {W K R scratchBase W_add : ℕ} {dBase tgtBase : ℕ → ℕ}
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (htB : ∀ s < R, tgtBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hdt_disj : ∀ s < R, ∀ b₁ < K, ∀ b₂ < K, dBase s + b₁ ≠ tgtBase s + b₂)
    (s : Fin R) :
    Function.Injective (fun j : Fin W_add =>
      (⟨mp2Addr1 K scratchBase W_add dBase tgtBase s.val j.val,
        mp2_addr1_lt hdB htB hSB s j⟩ : Fin W)) := by
  intro a b hab
  have h : mp2Addr1 K scratchBase W_add dBase tgtBase s.val a.val =
      mp2Addr1 K scratchBase W_add dBase tgtBase s.val b.val := congrArg Fin.val hab
  have hd := hdB s.val s.isLt; have ht := htB s.val s.isLt
  have hsge : scratchBase ≤ mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s.val := Nat.le_add_right _ _
  by_cases ha1 : a.val < K
  · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s.val a.val = dBase s.val + a.val by simp [mp2Addr1, ha1]] at h
    by_cases hb1 : b.val < K
    · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s.val b.val = dBase s.val + b.val by simp [mp2Addr1, hb1]] at h
      exact Fin.ext (by omega)
    · by_cases hb2 : b.val < 2 * K
      · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s.val b.val = tgtBase s.val + (b.val - K) by simp [mp2Addr1, hb1, hb2]] at h
        exact (hdt_disj s.val s.isLt a.val ha1 (b.val - K) (by omega) h).elim
      · obtain ⟨heq, _⟩ := mp2_addr1_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase tgtBase s.val b.val hb2 b.isLt; omega
  · by_cases ha2 : a.val < 2 * K
    · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s.val a.val = tgtBase s.val + (a.val - K) by simp [mp2Addr1, ha1, ha2]] at h
      by_cases hb1 : b.val < K
      · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s.val b.val = dBase s.val + b.val by simp [mp2Addr1, hb1]] at h
        exact (hdt_disj s.val s.isLt b.val hb1 (a.val - K) (by omega) h.symm).elim
      · by_cases hb2 : b.val < 2 * K
        · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s.val b.val = tgtBase s.val + (b.val - K) by simp [mp2Addr1, hb1, hb2]] at h
          exact Fin.ext (by omega)
        · obtain ⟨heq, _⟩ := mp2_addr1_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase tgtBase s.val b.val hb2 b.isLt; omega
    · obtain ⟨ha_eq, _⟩ := mp2_addr1_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase tgtBase s.val a.val ha2 a.isLt
      rw [ha_eq] at h
      by_cases hb1 : b.val < K
      · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s.val b.val = dBase s.val + b.val by simp [mp2Addr1, hb1]] at h; omega
      · by_cases hb2 : b.val < 2 * K
        · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s.val b.val = tgtBase s.val + (b.val - K) by simp [mp2Addr1, hb1, hb2]] at h; omega
        · obtain ⟨hb_eq, _⟩ := mp2_addr1_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase tgtBase s.val b.val hb2 b.isLt
          rw [hb_eq] at h; exact Fin.ext (mp2_off1_inj ha2 hb2 (by omega))

private theorem mp2_e2_inj {W K R scratchBase W_add : ℕ} {dBase : ℕ → ℕ}
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (s : Fin R) :
    Function.Injective (fun j : Fin W_add =>
      (⟨mp2Addr2 K scratchBase W_add dBase s.val j.val,
        mp2_addr2_lt hdB hSB s j⟩ : Fin W)) := by
  intro a b hab
  have h : mp2Addr2 K scratchBase W_add dBase s.val a.val =
      mp2Addr2 K scratchBase W_add dBase s.val b.val := congrArg Fin.val hab
  have hd := hdB s.val s.isLt
  have hsge : scratchBase ≤ mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s.val := Nat.le_add_right _ _
  by_cases ha : ¬ a.val < K ∧ a.val < 2 * K
  · rw [show mp2Addr2 K scratchBase W_add dBase s.val a.val = dBase s.val + (a.val - K) by simp [mp2Addr2, ha.1, ha.2]] at h
    by_cases hb : ¬ b.val < K ∧ b.val < 2 * K
    · rw [show mp2Addr2 K scratchBase W_add dBase s.val b.val = dBase s.val + (b.val - K) by simp [mp2Addr2, hb.1, hb.2]] at h
      exact Fin.ext (by omega)
    · have hb' : b.val < K ∨ ¬ b.val < 2 * K := by omega
      obtain ⟨hb_eq, _⟩ := mp2_addr2_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase s.val b.val hb' b.isLt; omega
  · have ha' : a.val < K ∨ ¬ a.val < 2 * K := by omega
    obtain ⟨ha_eq, _⟩ := mp2_addr2_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase s.val a.val ha' a.isLt
    rw [ha_eq] at h
    by_cases hb : ¬ b.val < K ∧ b.val < 2 * K
    · rw [show mp2Addr2 K scratchBase W_add dBase s.val b.val = dBase s.val + (b.val - K) by simp [mp2Addr2, hb.1, hb.2]] at h; omega
    · have hb' : b.val < K ∨ ¬ b.val < 2 * K := by omega
      obtain ⟨hb_eq, _⟩ := mp2_addr2_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase s.val b.val hb' b.isLt
      rw [hb_eq] at h; exact Fin.ext (mp2_off2_inj ha' hb' (by omega))

private def mp2E1 {W K R scratchBase W_add : ℕ} {dBase tgtBase : ℕ → ℕ}
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (htB : ∀ s < R, tgtBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hdt_disj : ∀ s < R, ∀ b₁ < K, ∀ b₂ < K, dBase s + b₁ ≠ tgtBase s + b₂)
    (s : Fin R) : Fin W_add ↪ Fin W :=
  ⟨fun j => ⟨mp2Addr1 K scratchBase W_add dBase tgtBase s.val j.val, mp2_addr1_lt hdB htB hSB s j⟩,
   mp2_e1_inj hdB htB hSB hdt_disj s⟩

private def mp2E2 {W K R scratchBase W_add : ℕ} {dBase : ℕ → ℕ}
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (s : Fin R) : Fin W_add ↪ Fin W :=
  ⟨fun j => ⟨mp2Addr2 K scratchBase W_add dBase s.val j.val, mp2_addr2_lt hdB hSB s j⟩,
   mp2_e2_inj hdB hSB s⟩

private theorem mp2_e1_disj {W K R scratchBase W_add : ℕ} {dBase tgtBase : ℕ → ℕ}
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (htB : ∀ s < R, tgtBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hdt_disj : ∀ s < R, ∀ b₁ < K, ∀ b₂ < K, dBase s + b₁ ≠ tgtBase s + b₂)
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂) :
    ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, mp2E1 hdB htB hSB hdt_disj s₁ a ≠ mp2E1 hdB htB hSB hdt_disj s₂ b := by
  intro s₁ s₂ hne a b hab
  have h : mp2Addr1 K scratchBase W_add dBase tgtBase s₁.val a.val =
      mp2Addr1 K scratchBase W_add dBase tgtBase s₂.val b.val := congrArg Fin.val hab
  have hd1 := hdB s₁.val s₁.isLt; have ht1 := htB s₁.val s₁.isLt
  have hd2 := hdB s₂.val s₂.isLt; have ht2 := htB s₂.val s₂.isLt
  have hs1 : scratchBase ≤ mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s₁.val := Nat.le_add_right _ _
  have hs2 : scratchBase ≤ mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s₂.val := Nat.le_add_right _ _
  have hsd := hsite_disj s₁.val s₂.val s₁.isLt s₂.isLt (fun e => hne (Fin.ext e))
  by_cases ha1 : a.val < K
  · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s₁.val a.val = dBase s₁.val + a.val by simp [mp2Addr1, ha1]] at h
    by_cases hb1 : b.val < K
    · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s₂.val b.val = dBase s₂.val + b.val by simp [mp2Addr1, hb1]] at h
      exact (hsd a.val ha1 b.val hb1).1 h
    · by_cases hb2 : b.val < 2 * K
      · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s₂.val b.val = tgtBase s₂.val + (b.val - K) by simp [mp2Addr1, hb1, hb2]] at h
        exact (hsd a.val ha1 (b.val - K) (by omega)).2.1 h
      · obtain ⟨hb_eq, _⟩ := mp2_addr1_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase tgtBase s₂.val b.val hb2 b.isLt; omega
  · by_cases ha2 : a.val < 2 * K
    · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s₁.val a.val = tgtBase s₁.val + (a.val - K) by simp [mp2Addr1, ha1, ha2]] at h
      by_cases hb1 : b.val < K
      · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s₂.val b.val = dBase s₂.val + b.val by simp [mp2Addr1, hb1]] at h
        exact (hsd (a.val - K) (by omega) b.val hb1).2.2.1 h
      · by_cases hb2 : b.val < 2 * K
        · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s₂.val b.val = tgtBase s₂.val + (b.val - K) by simp [mp2Addr1, hb1, hb2]] at h
          exact (hsd (a.val - K) (by omega) (b.val - K) (by omega)).2.2.2 h
        · obtain ⟨hb_eq, _⟩ := mp2_addr1_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase tgtBase s₂.val b.val hb2 b.isLt; omega
    · obtain ⟨ha_eq, ha_lt⟩ := mp2_addr1_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase tgtBase s₁.val a.val ha2 a.isLt
      rw [ha_eq] at h
      by_cases hb1 : b.val < K
      · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s₂.val b.val = dBase s₂.val + b.val by simp [mp2Addr1, hb1]] at h; omega
      · by_cases hb2 : b.val < 2 * K
        · rw [show mp2Addr1 K scratchBase W_add dBase tgtBase s₂.val b.val = tgtBase s₂.val + (b.val - K) by simp [mp2Addr1, hb1, hb2]] at h; omega
        · obtain ⟨hb_eq, hb_lt⟩ := mp2_addr1_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase tgtBase s₂.val b.val hb2 b.isLt
          rw [hb_eq] at h
          exact hne (mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s₁ s₂ (mp2Off1 K a.val) (mp2Off1 K b.val) ha_lt hb_lt h).1

private theorem mp2_e2_disj {W K R scratchBase W_add : ℕ} {dBase tgtBase : ℕ → ℕ}
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂) :
    ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, mp2E2 hdB hSB s₁ a ≠ mp2E2 hdB hSB s₂ b := by
  intro s₁ s₂ hne a b hab
  have h : mp2Addr2 K scratchBase W_add dBase s₁.val a.val =
      mp2Addr2 K scratchBase W_add dBase s₂.val b.val := congrArg Fin.val hab
  have hd1 := hdB s₁.val s₁.isLt; have hd2 := hdB s₂.val s₂.isLt
  have hs1 : scratchBase ≤ mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s₁.val := Nat.le_add_right _ _
  have hs2 : scratchBase ≤ mp2SBase scratchBase (2 * K + (W_add - 3 * K)) s₂.val := Nat.le_add_right _ _
  have hsd := hsite_disj s₁.val s₂.val s₁.isLt s₂.isLt (fun e => hne (Fin.ext e))
  by_cases ha : ¬ a.val < K ∧ a.val < 2 * K
  · rw [show mp2Addr2 K scratchBase W_add dBase s₁.val a.val = dBase s₁.val + (a.val - K) by simp [mp2Addr2, ha.1, ha.2]] at h
    by_cases hb : ¬ b.val < K ∧ b.val < 2 * K
    · rw [show mp2Addr2 K scratchBase W_add dBase s₂.val b.val = dBase s₂.val + (b.val - K) by simp [mp2Addr2, hb.1, hb.2]] at h
      exact (hsd (a.val - K) (by omega) (b.val - K) (by omega)).1 h
    · have hb' : b.val < K ∨ ¬ b.val < 2 * K := by omega
      obtain ⟨hb_eq, _⟩ := mp2_addr2_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase s₂.val b.val hb' b.isLt; omega
  · have ha' : a.val < K ∨ ¬ a.val < 2 * K := by omega
    obtain ⟨ha_eq, ha_lt⟩ := mp2_addr2_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase s₁.val a.val ha' a.isLt
    rw [ha_eq] at h
    by_cases hb : ¬ b.val < K ∧ b.val < 2 * K
    · rw [show mp2Addr2 K scratchBase W_add dBase s₂.val b.val = dBase s₂.val + (b.val - K) by simp [mp2Addr2, hb.1, hb.2]] at h; omega
    · have hb' : b.val < K ∨ ¬ b.val < 2 * K := by omega
      obtain ⟨hb_eq, hb_lt⟩ := mp2_addr2_scr (K := K) (scratchBase := scratchBase) (W_add := W_add) dBase s₂.val b.val hb' b.isLt
      rw [hb_eq] at h
      exact hne (mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s₁ s₂ (mp2Off2 K a.val) (mp2Off2 K b.val) ha_lt hb_lt h).1

private def mp2DWord {W K R : ℕ} (dBase : ℕ → ℕ) (hdBW : ∀ s < R, dBase s + K ≤ W)
    (x : Fin W → Bool) (s : Fin R) : Fin K → Bool :=
  fun b => x ⟨dBase s.val + b.val, by have := hdBW s.val s.isLt; omega⟩

private def mp2TWord {W K R : ℕ} (tgtBase : ℕ → ℕ) (htBW : ∀ s < R, tgtBase s + K ≤ W)
    (x : Fin W → Bool) (s : Fin R) : Fin K → Bool :=
  fun b => x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩

private def mp2Tmp2Word {W K R scratchBase W_add : ℕ}
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (x : Fin W → Bool) (s : Fin R) : Fin K → Bool :=
  fun b => x ⟨mp2Tmp2 scratchBase (2 * K + (W_add - 3 * K)) K s.val b.val, by
    have := mp2_sBase_lt hSB s; dsimp [mp2Tmp2, mp2SBase] at *; omega⟩

private noncomputable def mp2StageA {W K R scratchBase W_add : ℕ}
    (dBase tgtBase kFn : ℕ → ℕ)
    (hdBW : ∀ s < R, dBase s + K ≤ W) (htBW : ∀ s < R, tgtBase s + K ≤ W)
    (x : Fin W → Bool) : Fin W → Bool := fun q =>
  if h : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ mp2Tmp2 scratchBase (2 * K + (W_add - 3 * K)) K s.val b.val = q.val then
    xor (x q) ((wordVal (mp2DWord dBase hdBW x h.choose) + wordVal (mp2TWord tgtBase htBW x h.choose)).testBit h.choose_spec.choose.val)
  else x q

private noncomputable def mp2StepSub {W K R scratchBase W_add : ℕ}
    (dBase : ℕ → ℕ) (hdBW : ∀ s < R, dBase s + K ≤ W)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (x : Fin W → Bool) : Fin W → Bool := fun q =>
  if h : ∃ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase (2 * K + (W_add - 3 * K)) s.val b.val = q.val then
    xor (x q)
      (((wordVal (mp2Tmp2Word hSB x h.choose) : ZMod (2 ^ K)) - (wordVal (mp2DWord dBase hdBW x h.choose) : ZMod (2 ^ K))).val.testBit
        h.choose_spec.choose.val)
  else x q

private noncomputable def mp2StageB {W K R scratchBase W_add : ℕ}
    (dBase tgtBase kFn : ℕ → ℕ)
    (hdBW : ∀ s < R, dBase s + K ≤ W)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (x : Fin W → Bool) : Fin W → Bool := fun q =>
  if h : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val then
    xor (x q)
      (((wordVal (mp2Tmp2Word hSB x h.choose) : ZMod (2 ^ K)) - (wordVal (mp2DWord dBase hdBW x h.choose) : ZMod (2 ^ K))).val.testBit
        h.choose_spec.choose.val)
  else x q

private noncomputable def mp2SwapW {W K R scratchBase W_add : ℕ}
    (tgtBase : ℕ → ℕ) (htBW : ∀ s < R, tgtBase s + K ≤ W)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (x : Fin W → Bool) : Fin W → Bool := fun q =>
  if h : ∃ (s : Fin R) (b : Fin K), tgtBase s.val + b.val = q.val then
    x ⟨mp2Tmp2 scratchBase (2 * K + (W_add - 3 * K)) K h.choose.val h.choose_spec.choose.val,
      by have := mp2_sBase_lt hSB h.choose; dsimp [mp2Tmp2, mp2SBase] at *; omega⟩
  else if h' : ∃ (s : Fin R) (b : Fin K), mp2Tmp2 scratchBase (2 * K + (W_add - 3 * K)) K s.val b.val = q.val then
    x ⟨tgtBase h'.choose.val + h'.choose_spec.choose.val,
      by have := htBW h'.choose.val h'.choose.isLt; omega⟩
  else x q

private theorem mp2_stageA_act {W K R scratchBase W_add : ℕ}
    (fits3 : 3 * K ≤ W_add) (pAdd : Program (Fin W_add)) (pC1 : Program (Fin W))
    (dBase tgtBase kFn : ℕ → ℕ)
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (htB : ∀ s < R, tgtBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hdt_disj : ∀ s < R, ∀ b₁ < K, ∀ b₂ < K, dBase s + b₁ ≠ tgtBase s + b₂)
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂)
    (hAdd_act : ∀ φ : Ket (Fin (3 * K)),
      run pAdd (cleanPrefix fits3 φ) = cleanPrefix fits3 (φ ∘ adderWord K))
    (hpC1_act : ∀ ψ : Ket (Fin W), run pC1 ψ = fun x => ψ (fun q =>
      if h : ∃ j : Fin (R * K), decide (j.val % K ≤ kFn (j.val / K)) = true ∧
          mp2Tmp2 scratchBase (2 * K + (W_add - 3 * K)) K (j.val / K) (j.val % K) = q.val then
        xor (x q) (x ⟨mp2Tmp1 scratchBase (2 * K + (W_add - 3 * K)) (h.choose.val / K) (h.choose.val % K),
          by have dg := mp2_div_lt h.choose.isLt; have := mp2_sBase_lt hSB ⟨_, dg.1⟩; dsimp [mp2Tmp1, mp2SBase] at *; omega⟩)
      else x q))
    (ξ : Ket (Fin W))
    (hξ : ∀ x : Fin W → Bool,
      ((∃ (s : Fin R) (b : Fin K), x ⟨mp2Tmp1 scratchBase (2 * K + (W_add - 3 * K)) s.val b.val,
          by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase] at *; omega⟩ = true) ∨
       (∃ (s : Fin R) (j : Fin (W_add - 3 * K)), x ⟨mp2Work scratchBase (2 * K + (W_add - 3 * K)) K s.val j.val,
          by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase] at *; omega⟩ = true)) →
      ξ x = 0) :
    let hdBW : ∀ s < R, dBase s + K ≤ W := fun s hs => (hdB s hs).trans (by omega)
    let htBW : ∀ s < R, tgtBase s + K ≤ W := fun s hs => (htB s hs).trans (by omega)
    let pR1 := repProgram (mp2E1 hdB htB hSB hdt_disj) (mp2_e1_disj hdB htB hSB hdt_disj hsite_disj) pAdd
    run (pR1 ++ (pC1 ++ pR1)) ξ =
      ξ ∘ mp2StageA (W_add := W_add) (scratchBase := scratchBase) dBase tgtBase kFn hdBW htBW := by
  intro hdBW htBW pR1
  let stride := 2 * K + (W_add - 3 * K)
  let e1 := mp2E1 hdB htB hSB hdt_disj
  let he1_disj := mp2_e1_disj hdB htB hSB hdt_disj hsite_disj
  let stepR1 := repPlacedInvolutive fits3 e1 (adderWord K)
  have hwork1_clean (η : Ket (Fin W))
      (hη : ∀ x : Fin W → Bool, (∃ (s : Fin R) (j : Fin (W_add - 3 * K)),
        x ⟨mp2Work scratchBase stride K s.val j.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase, stride] at *; omega⟩ = true) → η x = 0) :
      ∀ x : Fin W → Bool, (∃ (s : Fin R) (j : Fin W_add), 3 * K ≤ j.val ∧ x (e1 s j) = true) → η x = 0 := by
    intro x ⟨s, j, hj, hxt⟩
    have he : e1 s j = ⟨mp2Work scratchBase stride K s.val (j.val - 3 * K), by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase, stride] at *; omega⟩ :=
      Fin.ext (by simp [e1, mp2E1, mp2Addr1, stride, show ¬ (j.val < K) by omega, show ¬ (j.val < 2 * K) by omega, show ¬ (j.val < 3 * K) by omega])
    exact hη x ⟨s, ⟨j.val - 3 * K, by omega⟩, he ▸ hxt⟩
  have hR1_at_tmp1 (x : Fin W → Bool) (s : Fin R) (b : Fin K) :
      stepR1 x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ =
        xor (x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩)
          ((wordVal (mp2DWord dBase hdBW x s) + wordVal (mp2TWord tgtBase htBW x s)).testBit b.val) := by
    have he : e1 s ⟨2 * K + b.val, by omega⟩ = ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ :=
      Fin.ext (by simp [e1, mp2E1, mp2Addr1, stride, show ¬ (2 * K + b.val < K) by omega, show ¬ (2 * K + b.val < 2 * K) by omega, show 2 * K + b.val < 3 * K by omega])
    dsimp only [stepR1]
    rw [← he, repPlacedInvolutive_at_data fits3 e1 he1_disj (adderWord K) x s ⟨2 * K + b.val, by omega⟩]
    have hA_eq : wordA (fun j : Fin (3 * K) => x (e1 s ⟨j.val, j.isLt.trans_le fits3⟩)) = mp2DWord dBase hdBW x s := by
      funext r; apply congrArg x; apply Fin.ext; simp [e1, mp2E1, mp2Addr1, r.isLt]
    have hB_eq : wordB (fun j : Fin (3 * K) => x (e1 s ⟨j.val, j.isLt.trans_le fits3⟩)) = mp2TWord tgtBase htBW x s := by
      funext r; apply congrArg x; apply Fin.ext
      simp [e1, mp2E1, mp2Addr1, show ¬ (K + r.val < K) by omega, show K + r.val < 2 * K by omega]
    simp [adderWord, show 2 * K ≤ 2 * K + b.val by omega, hA_eq, hB_eq, he]
  have hR1_outside_tmp1 (x : Fin W → Bool) (q : Fin W)
      (hq : ∀ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s.val b.val ≠ q.val) :
      stepR1 x q = x q := by
    dsimp only [stepR1]
    by_cases hex : ∃ (s : Fin R) (i : Fin (3 * K)), e1 s ⟨i.val, i.isLt.trans_le fits3⟩ = q
    · obtain ⟨s, i, rfl⟩ := hex
      rw [repPlacedInvolutive_at_data fits3 e1 he1_disj (adderWord K) x s i]
      have hi2 : ¬ (2 * K ≤ i.val) := by
        intro hge
        have : mp2Tmp1 scratchBase stride s.val (i.val - 2 * K) = (e1 s ⟨i.val, i.isLt.trans_le fits3⟩).val := by
          simp [e1, mp2E1, mp2Addr1, stride, show ¬ (i.val < K) by omega, show ¬ (i.val < 2 * K) by omega, i.isLt]
        exact hq s ⟨i.val - 2 * K, by omega⟩ this
      simp [adderWord, hi2]
    · exact repPlacedInvolutive_outside fits3 e1 (adderWord K) x q (fun s i h => hex ⟨s, i, h⟩)
  simp only [run_append]
  rw [show run pR1 ξ = ξ ∘ stepR1 from run_repProgram_cleanPrefix_perm fits3 e1 he1_disj pAdd (adderWord K) hAdd_act ξ
    (hwork1_clean ξ (fun x h => hξ x (Or.inr h)))]
  rw [hpC1_act]
  have hclean2 : ∀ x : Fin W → Bool,
      (∃ (s : Fin R) (j : Fin W_add), 3 * K ≤ j.val ∧ x (e1 s j) = true) →
      (fun x => (ξ ∘ stepR1) (fun q =>
        if h : ∃ j : Fin (R * K), decide (j.val % K ≤ kFn (j.val / K)) = true ∧
            mp2Tmp2 scratchBase stride K (j.val / K) (j.val % K) = q.val then
          xor (x q) (x ⟨mp2Tmp1 scratchBase stride (h.choose.val / K) (h.choose.val % K),
            by have dg := mp2_div_lt h.choose.isLt; have := mp2_sBase_lt hSB ⟨_, dg.1⟩; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩)
        else x q)) x = 0 := by
    intro x ⟨s, j, hj, hxt⟩
    apply hwork1_clean ξ (fun y h => hξ y (Or.inr h)) _ ⟨s, j, hj, ?_⟩
    have he : e1 s j = ⟨mp2Work scratchBase stride K s.val (j.val - 3 * K), by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase, stride] at *; omega⟩ :=
      Fin.ext (by simp [e1, mp2E1, mp2Addr1, stride, show ¬ (j.val < K) by omega, show ¬ (j.val < 2 * K) by omega, show ¬ (j.val < 3 * K) by omega])
    rw [hR1_outside_tmp1 _ _ (fun s' b heq => by
      rw [he] at heq; dsimp [mp2Tmp1, mp2Work, stride] at heq
      have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' s b.val (2 * K + (j.val - 3 * K)) (by omega) (by omega)
        (by dsimp [mp2SBase] at heq ⊢; omega)
      omega)]
    have hno : ¬ ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
        mp2Tmp2 scratchBase stride K (g.val / K) (g.val % K) = (e1 s j).val := by
      rintro ⟨g, _, heq⟩; have dg := mp2_div_lt g.isLt
      rw [he] at heq; dsimp [mp2Tmp2, mp2Work, stride] at heq
      have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨g.val / K, dg.1⟩ s (K + g.val % K) (2 * K + (j.val - 3 * K))
        (by omega) (by omega) (by dsimp [mp2SBase] at heq ⊢; omega)
      omega
    rw [dite_eq_right hno]; exact hxt
  rw [show run pR1 _ = _ ∘ stepR1 from run_repProgram_cleanPrefix_perm fits3 e1 he1_disj pAdd (adderWord K) hAdd_act _ hclean2]
  funext x; dsimp only [Function.comp_apply]
  let y1 := stepR1 x
  let y2 : Fin W → Bool := fun q' =>
    if h : ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
        mp2Tmp2 scratchBase stride K (g.val / K) (g.val % K) = q'.val then
      xor (y1 q') (y1 ⟨mp2Tmp1 scratchBase stride (h.choose.val / K) (h.choose.val % K),
        by have dg := mp2_div_lt h.choose.isLt; have := mp2_sBase_lt hSB ⟨_, dg.1⟩; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩)
    else y1 q'
  have hy2_d (s : Fin R) : mp2DWord dBase hdBW y2 s = mp2DWord dBase hdBW x s := by
    funext b
    have hno2 : ¬ ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
        mp2Tmp2 scratchBase stride K (g.val / K) (g.val % K) = dBase s.val + b.val := by
      rintro ⟨g, _, heq⟩; have := hdB s.val s.isLt; dsimp [mp2Tmp2, mp2SBase] at heq; omega
    have hno1 : ∀ (s' : Fin R) (b' : Fin K), mp2Tmp1 scratchBase stride s'.val b'.val ≠ dBase s.val + b.val := by
      intro s' b' heq; have := hdB s.val s.isLt; dsimp [mp2Tmp1, mp2SBase] at heq; omega
    change y2 ⟨dBase s.val + b.val, _⟩ = x ⟨dBase s.val + b.val, _⟩
    dsimp [y2]; rw [dite_eq_right hno2]; exact hR1_outside_tmp1 x _ hno1
  have hy2_t (s : Fin R) : mp2TWord tgtBase htBW y2 s = mp2TWord tgtBase htBW x s := by
    funext b
    have hno2 : ¬ ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
        mp2Tmp2 scratchBase stride K (g.val / K) (g.val % K) = tgtBase s.val + b.val := by
      rintro ⟨g, _, heq⟩; have := htB s.val s.isLt; dsimp [mp2Tmp2, mp2SBase] at heq; omega
    have hno1 : ∀ (s' : Fin R) (b' : Fin K), mp2Tmp1 scratchBase stride s'.val b'.val ≠ tgtBase s.val + b.val := by
      intro s' b' heq; have := htB s.val s.isLt; dsimp [mp2Tmp1, mp2SBase] at heq; omega
    change y2 ⟨tgtBase s.val + b.val, _⟩ = x ⟨tgtBase s.val + b.val, _⟩
    dsimp [y2]; rw [dite_eq_right hno2]; exact hR1_outside_tmp1 x _ hno1
  have hstep_at_tmp1 (s : Fin R) (b : Fin K) :
      stepR1 y2 ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ =
        x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ := by
    have hno2 : ¬ ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
        mp2Tmp2 scratchBase stride K (g.val / K) (g.val % K) = mp2Tmp1 scratchBase stride s.val b.val := by
      rintro ⟨g, _, heq⟩; have dg := mp2_div_lt g.isLt
      have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨g.val / K, dg.1⟩ s (K + g.val % K) b.val (by omega) (by omega)
        (by dsimp [mp2Tmp1, mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
      omega
    rw [hR1_at_tmp1 y2 s b, hy2_d, hy2_t]
    have hy2_at1 : y2 ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ =
        y1 ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ := dite_eq_right hno2
    rw [hy2_at1, show y1 ⟨mp2Tmp1 scratchBase stride s.val b.val, _⟩ = _ from hR1_at_tmp1 x s b,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  change ξ (stepR1 y2) = ξ (mp2StageA (W_add := W_add) (scratchBase := scratchBase) dBase tgtBase kFn hdBW htBW x)
  by_cases htmp1_dirty : ∃ (s : Fin R) (b : Fin K), x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ = true
  · obtain ⟨s, b, hsb⟩ := htmp1_dirty
    have h1 : ξ (stepR1 y2) = 0 := hξ _ (Or.inl ⟨s, b, by rw [hstep_at_tmp1 s b]; exact hsb⟩)
    have hnoA : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧
        mp2Tmp2 scratchBase stride K s'.val b'.val = mp2Tmp1 scratchBase stride s.val b.val := by
      rintro ⟨s', b', _, heq⟩
      have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' s (K + b'.val) b.val (by omega) (by omega)
        (by dsimp [mp2Tmp1, mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
      omega
    have h2 : ξ (mp2StageA (W_add := W_add) (scratchBase := scratchBase) dBase tgtBase kFn hdBW htBW x) = 0 :=
      hξ _ (Or.inl ⟨s, b, by unfold mp2StageA; rw [dite_eq_right hnoA]; exact hsb⟩)
    rw [h1, h2]
  · have htmp1_zero : ∀ (s : Fin R) (b : Fin K),
        x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ = false := by
      intro s b
      cases hx : x ⟨mp2Tmp1 scratchBase stride s.val b.val, _⟩
      · rfl
      · exact (htmp1_dirty ⟨s, b, hx⟩).elim
    exact congrArg ξ (funext fun q => by
      by_cases h1 : ∃ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s.val b.val = q.val
      · obtain ⟨s, b, hq1⟩ := h1
        have hq_fin : q = ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ := Fin.ext hq1.symm
        have hnoA : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ mp2Tmp2 scratchBase stride K s'.val b'.val = q.val := by
          rintro ⟨s', b', _, heq⟩; rw [← hq1] at heq
          have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' s (K + b'.val) b.val (by omega) (by omega)
            (by dsimp [mp2Tmp1, mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
          omega
        rw [hq_fin, hstep_at_tmp1 s b]
        unfold mp2StageA; rw [← hq_fin, dite_eq_right hnoA, hq_fin]
      · rw [hR1_outside_tmp1 y2 q (fun s b heq => h1 ⟨s, b, heq⟩)]
        by_cases h2 : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ mp2Tmp2 scratchBase stride K s.val b.val = q.val
        · obtain ⟨s, b, hbk, hq2⟩ := h2
          have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := b.isLt; omega)
          have hg_lt : s.val * K + b.val < R * K :=
            calc s.val * K + b.val < s.val * K + K := Nat.add_lt_add_left b.isLt _
              _ = (s.val + 1) * K := by ring
              _ ≤ R * K := Nat.mul_le_mul_right K s.isLt
          have hdiv_g : (s.val * K + b.val) / K = s.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
          have hmod_g : (s.val * K + b.val) % K = b.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
          have hexC : ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
              mp2Tmp2 scratchBase stride K (g.val / K) (g.val % K) = q.val :=
            ⟨⟨s.val * K + b.val, hg_lt⟩, by simp [hdiv_g, hmod_g, hbk], by simpa [hdiv_g, hmod_g] using hq2⟩
          have hexA : ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ mp2Tmp2 scratchBase stride K s'.val b'.val = q.val := ⟨s, b, hbk, hq2⟩
          have hchC_s : hexC.choose.val / K = s.val ∧ hexC.choose.val % K = b.val := by
            have dg := mp2_div_lt hexC.choose.isLt
            have heq := hexC.choose_spec.2.trans hq2.symm
            have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨hexC.choose.val / K, dg.1⟩ s
              (K + hexC.choose.val % K) (K + b.val) (by omega) (by omega)
              (by dsimp [mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
            exact ⟨congrArg Fin.val hs, by omega⟩
          have hchA_s : hexA.choose = s ∧ hexA.choose_spec.choose = b :=
            mp2_tmp2_uniq (hexA.choose_spec.choose_spec.2.trans hq2.symm)
          dsimp [y2, mp2StageA]
          rw [dite_eq_left hexC, dite_eq_left hexA, hchA_s.2, hchA_s.1]
          have hy1_q : y1 q = x q := hR1_outside_tmp1 x q (fun s' b' heq => h1 ⟨s', b', heq⟩)
          have hfin1 : (⟨mp2Tmp1 scratchBase stride (hexC.choose.val / K) (hexC.choose.val % K),
                by have dg := mp2_div_lt hexC.choose.isLt; have := mp2_sBase_lt hSB ⟨_, dg.1⟩; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ : Fin W) =
              ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ :=
            Fin.ext (by dsimp only [Fin.val_mk]; rw [hchC_s.1, hchC_s.2])
          rw [hy1_q, hfin1, show y1 ⟨mp2Tmp1 scratchBase stride s.val b.val, _⟩ = _ from hR1_at_tmp1 x s b,
            htmp1_zero s b, Bool.false_xor]
        · have hnoC : ¬ ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
              mp2Tmp2 scratchBase stride K (g.val / K) (g.val % K) = q.val := by
            rintro ⟨g, hdec, heq⟩; have dg := mp2_div_lt g.isLt
            exact h2 ⟨⟨g.val / K, dg.1⟩, ⟨g.val % K, dg.2⟩, of_decide_eq_true hdec, heq⟩
          dsimp [y2, mp2StageA]
          rw [dite_eq_right hnoC, dite_eq_right h2]
          exact hR1_outside_tmp1 x q (fun s' b' heq => h1 ⟨s', b', heq⟩))

private theorem mp2_sub_act {W K R scratchBase W_add : ℕ}
    (fits3 : 3 * K ≤ W_add) (pAdd : Program (Fin W_add)) (pM2 pM12 : Program (Fin W))
    (dBase tgtBase : ℕ → ℕ)
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂)
    (hAdd_act : ∀ φ : Ket (Fin (3 * K)),
      run pAdd (cleanPrefix fits3 φ) = cleanPrefix fits3 (φ ∘ adderWord K))
    (hpM2_act : ∀ ψ : Ket (Fin W), run pM2 ψ = fun x => ψ (fun q =>
      if ∃ j : Fin (R * K), true = true ∧
          mp2Tmp2 scratchBase (2 * K + (W_add - 3 * K)) K (j.val / K) (j.val % K) = q.val then !(x q) else x q))
    (hpM12_act : ∀ ψ : Ket (Fin W), run pM12 ψ = fun x => ψ (fun q =>
      if ∃ j : Fin (2 * (R * K)), true = true ∧
          mp2Tmp12 R K scratchBase (2 * K + (W_add - 3 * K)) j.val = q.val then !(x q) else x q))
    (ξ : Ket (Fin W))
    (hξ : ∀ x : Fin W → Bool,
      (∃ (s : Fin R) (j : Fin (W_add - 3 * K)), x ⟨mp2Work scratchBase (2 * K + (W_add - 3 * K)) K s.val j.val,
        by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase] at *; omega⟩ = true) → ξ x = 0) :
    let hdBW : ∀ s < R, dBase s + K ≤ W := fun s hs => (hdB s hs).trans (by omega)
    let pR2 := repProgram (mp2E2 hdB hSB) (mp2_e2_disj hdB hSB hsite_disj) pAdd
    run (pM2 ++ (pR2 ++ pM12)) ξ = ξ ∘ mp2StepSub dBase hdBW hSB := by
  intro hdBW pR2
  let stride := 2 * K + (W_add - 3 * K)
  let e2 := mp2E2 hdB hSB
  let he2_disj := mp2_e2_disj hdB hSB hsite_disj
  let stepR2 := repPlacedInvolutive fits3 e2 (adderWord K)
  have hwork2_clean (η : Ket (Fin W))
      (hη : ∀ x : Fin W → Bool, (∃ (s : Fin R) (j : Fin (W_add - 3 * K)),
        x ⟨mp2Work scratchBase stride K s.val j.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase, stride] at *; omega⟩ = true) → η x = 0) :
      ∀ x : Fin W → Bool, (∃ (s : Fin R) (j : Fin W_add), 3 * K ≤ j.val ∧ x (e2 s j) = true) → η x = 0 := by
    intro x ⟨s, j, hj, hxt⟩
    have he : e2 s j = ⟨mp2Work scratchBase stride K s.val (j.val - 3 * K), by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase, stride] at *; omega⟩ :=
      Fin.ext (by simp [e2, mp2E2, mp2Addr2, stride, show ¬ (j.val < K) by omega, show ¬ (j.val < 2 * K) by omega, show ¬ (j.val < 3 * K) by omega])
    exact hη x ⟨s, ⟨j.val - 3 * K, by omega⟩, he ▸ hxt⟩
  have hSub_at_tmp1 (x : Fin W → Bool) (s : Fin R) (b : Fin K) :
      mp2StepSub dBase hdBW hSB x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ =
        xor (x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩)
          (((wordVal (mp2Tmp2Word hSB x s) : ZMod (2 ^ K)) - (wordVal (mp2DWord dBase hdBW x s) : ZMod (2 ^ K))).val.testBit b.val) := by
    have hex : ∃ (s' : Fin R) (b' : Fin K), mp2Tmp1 scratchBase stride s'.val b'.val = mp2Tmp1 scratchBase stride s.val b.val := ⟨s, b, rfl⟩
    have hch : hex.choose = s ∧ hex.choose_spec.choose = b := by
      have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) hex.choose s hex.choose_spec.choose.val b.val (by omega) (by omega)
        (by have heq := hex.choose_spec.choose_spec; dsimp [mp2Tmp1, mp2SBase, stride] at heq ⊢; omega)
      exact ⟨hs, Fin.ext ho⟩
    unfold mp2StepSub; rw [dite_eq_left hex, hch.2, hch.1]
  have hSub_outside_tmp1 (x : Fin W → Bool) (q : Fin W)
      (hq : ∀ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s.val b.val ≠ q.val) :
      mp2StepSub dBase hdBW hSB x q = x q := by
    have hno : ¬ ∃ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s.val b.val = q.val := fun ⟨s, b, h⟩ => hq s b h
    unfold mp2StepSub; exact dite_eq_right hno
  have hR2_at_tmp1 (x : Fin W → Bool) (s : Fin R) (b : Fin K) :
      stepR2 x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ =
        xor (x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩)
          ((wordVal (mp2Tmp2Word hSB x s) + wordVal (mp2DWord dBase hdBW x s)).testBit b.val) := by
    have he : e2 s ⟨2 * K + b.val, by omega⟩ = ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ :=
      Fin.ext (by simp [e2, mp2E2, mp2Addr2, stride, show ¬ (2 * K + b.val < K) by omega, show ¬ (2 * K + b.val < 2 * K) by omega, show 2 * K + b.val < 3 * K by omega])
    dsimp only [stepR2]
    rw [← he, repPlacedInvolutive_at_data fits3 e2 he2_disj (adderWord K) x s ⟨2 * K + b.val, by omega⟩]
    have hA_eq : wordA (fun j : Fin (3 * K) => x (e2 s ⟨j.val, j.isLt.trans_le fits3⟩)) = mp2Tmp2Word hSB x s := by
      funext r; apply congrArg x; apply Fin.ext; simp [e2, mp2E2, mp2Addr2, r.isLt]
    have hB_eq : wordB (fun j : Fin (3 * K) => x (e2 s ⟨j.val, j.isLt.trans_le fits3⟩)) = mp2DWord dBase hdBW x s := by
      funext r; apply congrArg x; apply Fin.ext
      simp [e2, mp2E2, mp2Addr2, show ¬ (K + r.val < K) by omega, show K + r.val < 2 * K by omega]
    simp [adderWord, show 2 * K ≤ 2 * K + b.val by omega, hA_eq, hB_eq, he]
  have hR2_outside_tmp1 (x : Fin W → Bool) (q : Fin W)
      (hq : ∀ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s.val b.val ≠ q.val) :
      stepR2 x q = x q := by
    dsimp only [stepR2]
    by_cases hex : ∃ (s : Fin R) (i : Fin (3 * K)), e2 s ⟨i.val, i.isLt.trans_le fits3⟩ = q
    · obtain ⟨s, i, rfl⟩ := hex
      rw [repPlacedInvolutive_at_data fits3 e2 he2_disj (adderWord K) x s i]
      have hi2 : ¬ (2 * K ≤ i.val) := by
        intro hge
        have : mp2Tmp1 scratchBase stride s.val (i.val - 2 * K) = (e2 s ⟨i.val, i.isLt.trans_le fits3⟩).val := by
          simp [e2, mp2E2, mp2Addr2, stride, show ¬ (i.val < K) by omega, show ¬ (i.val < 2 * K) by omega, i.isLt]
        exact hq s ⟨i.val - 2 * K, by omega⟩ this
      simp [adderWord, hi2]
    · exact repPlacedInvolutive_outside fits3 e2 (adderWord K) x q (fun s i h => hex ⟨s, i, h⟩)
  let fM2 (x : Fin W → Bool) : Fin W → Bool := fun q =>
    if ∃ j : Fin (R * K), true = true ∧ mp2Tmp2 scratchBase stride K (j.val / K) (j.val % K) = q.val then !(x q) else x q
  let fM12 (x : Fin W → Bool) : Fin W → Bool := fun q =>
    if ∃ j : Fin (2 * (R * K)), true = true ∧ mp2Tmp12 R K scratchBase stride j.val = q.val then !(x q) else x q
  have hfM2_iff (q : Fin W) :
      (∃ j : Fin (R * K), true = true ∧ mp2Tmp2 scratchBase stride K (j.val / K) (j.val % K) = q.val) ↔
      (∃ (s : Fin R) (b : Fin K), mp2Tmp2 scratchBase stride K s.val b.val = q.val) := by
    constructor
    · rintro ⟨g, _, heq⟩; have dg := mp2_div_lt g.isLt; exact ⟨⟨g.val / K, dg.1⟩, ⟨g.val % K, dg.2⟩, heq⟩
    · rintro ⟨s, b, heq⟩
      have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := b.isLt; omega)
      have hg_lt : s.val * K + b.val < R * K :=
        calc s.val * K + b.val < s.val * K + K := Nat.add_lt_add_left b.isLt _
          _ = (s.val + 1) * K := by ring
          _ ≤ R * K := Nat.mul_le_mul_right K s.isLt
      refine ⟨⟨s.val * K + b.val, hg_lt⟩, rfl, ?_⟩
      dsimp only
      rw [Nat.mul_comm s.val K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]; exact heq
  have hfM12_iff (q : Fin W) :
      (∃ j : Fin (2 * (R * K)), true = true ∧ mp2Tmp12 R K scratchBase stride j.val = q.val) ↔
      ((∃ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s.val b.val = q.val) ∨
       (∃ (s : Fin R) (b : Fin K), mp2Tmp2 scratchBase stride K s.val b.val = q.val)) := by
    constructor
    · rintro ⟨g, _, heq⟩
      unfold mp2Tmp12 at heq
      by_cases hg : g.val < R * K
      · simp only [hg, ite_true] at heq
        have dg := mp2_div_lt hg; exact Or.inl ⟨⟨g.val / K, dg.1⟩, ⟨g.val % K, dg.2⟩, heq⟩
      · simp only [hg, ite_false] at heq
        have dg := mp2_div_lt (show g.val - R * K < R * K by omega)
        exact Or.inr ⟨⟨(g.val - R * K) / K, dg.1⟩, ⟨(g.val - R * K) % K, dg.2⟩, heq⟩
    · rintro (⟨s, b, heq⟩ | ⟨s, b, heq⟩)
      · have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := b.isLt; omega)
        have hg_lt : s.val * K + b.val < R * K :=
          calc s.val * K + b.val < s.val * K + K := Nat.add_lt_add_left b.isLt _
            _ = (s.val + 1) * K := by ring
            _ ≤ R * K := Nat.mul_le_mul_right K s.isLt
        refine ⟨⟨s.val * K + b.val, by omega⟩, rfl, ?_⟩
        dsimp only; simp only [mp2Tmp12, hg_lt, ite_true]
        rw [Nat.mul_comm s.val K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]; exact heq
      · have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := b.isLt; omega)
        have hg_lt : s.val * K + b.val < R * K :=
          calc s.val * K + b.val < s.val * K + K := Nat.add_lt_add_left b.isLt _
            _ = (s.val + 1) * K := by ring
            _ ≤ R * K := Nat.mul_le_mul_right K s.isLt
        refine ⟨⟨R * K + (s.val * K + b.val), by omega⟩, rfl, ?_⟩
        dsimp only; simp only [mp2Tmp12, show ¬ (R * K + (s.val * K + b.val) < R * K) by omega, ite_false,
          Nat.add_sub_cancel_left]
        rw [Nat.mul_comm s.val K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]; exact heq
  simp only [run_append]
  rw [hpM2_act]
  have hclean_M2 : ∀ x : Fin W → Bool,
      (∃ (s : Fin R) (j : Fin W_add), 3 * K ≤ j.val ∧ x (e2 s j) = true) →
      (fun x => ξ (fM2 x)) x = 0 := by
    intro x ⟨s, j, hj, hxt⟩
    apply hwork2_clean ξ hξ _ ⟨s, j, hj, ?_⟩
    have he : e2 s j = ⟨mp2Work scratchBase stride K s.val (j.val - 3 * K), by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase, stride] at *; omega⟩ :=
      Fin.ext (by simp [e2, mp2E2, mp2Addr2, stride, show ¬ (j.val < K) by omega, show ¬ (j.val < 2 * K) by omega, show ¬ (j.val < 3 * K) by omega])
    have hno2 : ¬ ∃ (s' : Fin R) (b' : Fin K), mp2Tmp2 scratchBase stride K s'.val b'.val = (e2 s j).val := by
      rintro ⟨s', b', heq⟩; rw [he] at heq
      have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' s (K + b'.val) (2 * K + (j.val - 3 * K)) (by omega) (by omega)
        (by dsimp [mp2Tmp2, mp2Work, mp2SBase, stride] at heq ⊢; omega)
      omega
    dsimp [fM2]; rw [ite_eq_right (fun h => hno2 ((hfM2_iff _).mp h))]; exact hxt
  rw [show run pR2 _ = _ ∘ stepR2 from run_repProgram_cleanPrefix_perm fits3 e2 he2_disj pAdd (adderWord K) hAdd_act _ hclean_M2]
  rw [hpM12_act]
  funext x; dsimp only [Function.comp_apply]
  exact congrArg ξ (funext fun q => by
    change fM2 (stepR2 (fM12 x)) q = mp2StepSub dBase hdBW hSB x q
    by_cases h1 : ∃ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s.val b.val = q.val
    · obtain ⟨s, b, hq1⟩ := h1
      have hq_fin : q = ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ := Fin.ext hq1.symm
      have hno2 : ¬ ∃ (s' : Fin R) (b' : Fin K), mp2Tmp2 scratchBase stride K s'.val b'.val = q.val := by
        rintro ⟨s', b', heq⟩; rw [← hq1] at heq
        have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' s (K + b'.val) b.val (by omega) (by omega)
          (by dsimp [mp2Tmp1, mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
        omega
      dsimp [fM2]; rw [ite_eq_right (fun h => hno2 ((hfM2_iff q).mp h)), hq_fin, hR2_at_tmp1, hSub_at_tmp1]
      have htmp1_flip : fM12 x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ =
          !(x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩) := by
        dsimp [fM12]
        exact ite_eq_left ((hfM12_iff ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩).mpr (Or.inl ⟨s, b, rfl⟩))
      have htmp2_flip : mp2Tmp2Word hSB (fM12 x) s = fun r => !(mp2Tmp2Word hSB x s r) := by
        funext r; dsimp [mp2Tmp2Word, fM12]
        exact ite_eq_left ((hfM12_iff ⟨mp2Tmp2 scratchBase stride K s.val r.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp2, mp2SBase, stride] at *; omega⟩).mpr (Or.inr ⟨s, r, rfl⟩))
      have hd_unch : mp2DWord dBase hdBW (fM12 x) s = mp2DWord dBase hdBW x s := by
        funext r; dsimp [mp2DWord, fM12]
        have hno : ¬ ((∃ (s' : Fin R) (b' : Fin K), mp2Tmp1 scratchBase stride s'.val b'.val = dBase s.val + r.val) ∨
            (∃ (s' : Fin R) (b' : Fin K), mp2Tmp2 scratchBase stride K s'.val b'.val = dBase s.val + r.val)) := by
          rintro (⟨s', b', heq⟩ | ⟨s', b', heq⟩) <;>
            (have := hdB s.val s.isLt; dsimp [mp2Tmp1, mp2Tmp2, mp2SBase] at heq; omega)
        exact ite_eq_right (fun h => hno ((hfM12_iff ⟨dBase s.val + r.val, by have := hdBW s.val s.isLt; omega⟩).mp h))
      rw [htmp1_flip, htmp2_flip, hd_unch]
      have hxor_not (u v : Bool) : xor (!u) v = xor u (!v) := by cases u <;> cases v <;> rfl
      rw [hxor_not, zmod_sub_testBit_complement]
    · rw [hSub_outside_tmp1 x q (fun s b heq => h1 ⟨s, b, heq⟩)]
      by_cases h2 : ∃ (s : Fin R) (b : Fin K), mp2Tmp2 scratchBase stride K s.val b.val = q.val
      · dsimp [fM2]; rw [ite_eq_left ((hfM2_iff q).mpr h2)]
        rw [hR2_outside_tmp1 (fM12 x) q (fun s b heq => h1 ⟨s, b, heq⟩)]
        dsimp [fM12]; rw [ite_eq_left ((hfM12_iff q).mpr (Or.inr h2)), Bool.not_not]
      · dsimp [fM2]; rw [ite_eq_right (fun h => h2 ((hfM2_iff q).mp h))]
        rw [hR2_outside_tmp1 (fM12 x) q (fun s b heq => h1 ⟨s, b, heq⟩)]
        dsimp [fM12]; rw [ite_eq_right (fun h => by rcases (hfM12_iff q).mp h with h' | h'; exact h1 h'; exact h2 h')])

private theorem mp2_stageB_act {W K R scratchBase W_add : ℕ}
    (pSub pC2 : Program (Fin W))
    (dBase tgtBase kFn : ℕ → ℕ)
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (htB : ∀ s < R, tgtBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hdt_disj : ∀ s < R, ∀ b₁ < K, ∀ b₂ < K, dBase s + b₁ ≠ tgtBase s + b₂)
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂)
    (hSub_act : ∀ η : Ket (Fin W),
      (∀ x : Fin W → Bool,
        (∃ (s : Fin R) (j : Fin (W_add - 3 * K)), x ⟨mp2Work scratchBase (2 * K + (W_add - 3 * K)) K s.val j.val,
          by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase] at *; omega⟩ = true) → η x = 0) →
      run pSub η = η ∘ mp2StepSub dBase (fun s hs => (hdB s hs).trans (by omega)) hSB)
    (hpC2_act : ∀ ψ : Ket (Fin W), run pC2 ψ = fun x => ψ (fun q =>
      if h : ∃ j : Fin (R * K), decide (j.val % K ≤ kFn (j.val / K)) = true ∧
          tgtBase (j.val / K) + j.val % K = q.val then
        xor (x q) (x ⟨mp2Tmp1 scratchBase (2 * K + (W_add - 3 * K)) (h.choose.val / K) (h.choose.val % K),
          by have dg := mp2_div_lt h.choose.isLt; have := mp2_sBase_lt hSB ⟨_, dg.1⟩; dsimp [mp2Tmp1, mp2SBase] at *; omega⟩)
      else x q))
    (ξ : Ket (Fin W))
    (hξ : ∀ x : Fin W → Bool,
      ((∃ (s : Fin R) (b : Fin K), x ⟨mp2Tmp1 scratchBase (2 * K + (W_add - 3 * K)) s.val b.val,
          by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase] at *; omega⟩ = true) ∨
       (∃ (s : Fin R) (j : Fin (W_add - 3 * K)), x ⟨mp2Work scratchBase (2 * K + (W_add - 3 * K)) K s.val j.val,
          by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase] at *; omega⟩ = true)) →
      ξ x = 0) :
    let hdBW : ∀ s < R, dBase s + K ≤ W := fun s hs => (hdB s hs).trans (by omega)
    run (pSub ++ (pC2 ++ pSub)) ξ = ξ ∘ mp2StageB dBase tgtBase kFn hdBW hSB := by
  intro hdBW
  let stride := 2 * K + (W_add - 3 * K)
  let stepSub := mp2StepSub dBase hdBW hSB
  have hSub_at_tmp1 (x : Fin W → Bool) (s : Fin R) (b : Fin K) :
      stepSub x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ =
        xor (x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩)
          (((wordVal (mp2Tmp2Word hSB x s) : ZMod (2 ^ K)) - (wordVal (mp2DWord dBase hdBW x s) : ZMod (2 ^ K))).val.testBit b.val) := by
    have hex : ∃ (s' : Fin R) (b' : Fin K), mp2Tmp1 scratchBase stride s'.val b'.val = mp2Tmp1 scratchBase stride s.val b.val := ⟨s, b, rfl⟩
    have hch : hex.choose = s ∧ hex.choose_spec.choose = b := by
      have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) hex.choose s hex.choose_spec.choose.val b.val (by omega) (by omega)
        (by have heq := hex.choose_spec.choose_spec; dsimp [mp2Tmp1, mp2SBase, stride] at heq ⊢; omega)
      exact ⟨hs, Fin.ext ho⟩
    unfold stepSub mp2StepSub; rw [dite_eq_left hex, hch.2, hch.1]
  have hSub_outside_tmp1 (x : Fin W → Bool) (q : Fin W)
      (hq : ∀ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s.val b.val ≠ q.val) :
      stepSub x q = x q := by
    have hno : ¬ ∃ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s.val b.val = q.val := fun ⟨s, b, h⟩ => hq s b h
    unfold stepSub mp2StepSub; exact dite_eq_right hno
  simp only [run_append]
  rw [hSub_act ξ (fun x h => hξ x (Or.inr h)), hpC2_act]
  have hclean2 : ∀ x : Fin W → Bool,
      (∃ (s : Fin R) (j : Fin (W_add - 3 * K)), x ⟨mp2Work scratchBase stride K s.val j.val,
        by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase, stride] at *; omega⟩ = true) →
      (fun x => (ξ ∘ stepSub) (fun q =>
        if h : ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧ tgtBase (g.val / K) + g.val % K = q.val then
          xor (x q) (x ⟨mp2Tmp1 scratchBase stride (h.choose.val / K) (h.choose.val % K),
            by have dg := mp2_div_lt h.choose.isLt; have := mp2_sBase_lt hSB ⟨_, dg.1⟩; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩)
        else x q)) x = 0 := by
    intro x ⟨s, j, hxt⟩
    apply hξ _ (Or.inr ⟨s, j, ?_⟩)
    have hne_tmp1 : ∀ (s' : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s'.val b.val ≠ mp2Work scratchBase stride K s.val j.val := by
      intro s' b heq
      have hdis := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' s b.val (2 * K + j.val)
        (by omega) (by omega) (by dsimp [mp2Tmp1, mp2Work, mp2SBase, stride] at heq ⊢; omega)
      omega
    have hno : ¬ ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
        tgtBase (g.val / K) + g.val % K = mp2Work scratchBase stride K s.val j.val := by
      rintro ⟨g, _, heq⟩; have dg := mp2_div_lt g.isLt; have := htB _ dg.1
      dsimp [mp2Work, mp2SBase] at heq; omega
    refine (hSub_outside_tmp1 _ _ hne_tmp1).trans ?_
    rw [dite_eq_right hno]; exact hxt
  rw [hSub_act _ hclean2]
  funext x; dsimp only [Function.comp_apply]
  let y1 := stepSub x
  let y2 : Fin W → Bool := fun q' =>
    if h : ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧ tgtBase (g.val / K) + g.val % K = q'.val then
      xor (y1 q') (y1 ⟨mp2Tmp1 scratchBase stride (h.choose.val / K) (h.choose.val % K),
        by have dg := mp2_div_lt h.choose.isLt; have := mp2_sBase_lt hSB ⟨_, dg.1⟩; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩)
    else y1 q'
  have hy2_tmp2 (s : Fin R) : mp2Tmp2Word hSB y2 s = mp2Tmp2Word hSB x s := by
    funext b
    have hno2 : ¬ ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
        tgtBase (g.val / K) + g.val % K = mp2Tmp2 scratchBase stride K s.val b.val := by
      rintro ⟨g, _, heq⟩; have dg := mp2_div_lt g.isLt; have := htB _ dg.1; dsimp [mp2Tmp2, mp2SBase] at heq; omega
    have hno1 : ∀ (s' : Fin R) (b' : Fin K), mp2Tmp1 scratchBase stride s'.val b'.val ≠ mp2Tmp2 scratchBase stride K s.val b.val := by
      intro s' b' heq
      have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' s b'.val (K + b.val) (by omega) (by omega)
        (by dsimp [mp2Tmp1, mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
      omega
    change y2 ⟨mp2Tmp2 scratchBase stride K s.val b.val, _⟩ = x ⟨mp2Tmp2 scratchBase stride K s.val b.val, _⟩
    dsimp [y2]; rw [dite_eq_right hno2]; exact hSub_outside_tmp1 x _ hno1
  have hy2_d (s : Fin R) : mp2DWord dBase hdBW y2 s = mp2DWord dBase hdBW x s := by
    funext b
    have hno2 : ¬ ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
        tgtBase (g.val / K) + g.val % K = dBase s.val + b.val := by
      rintro ⟨g, _, heq⟩; have dg := mp2_div_lt g.isLt
      by_cases hs : g.val / K = s.val
      · rw [hs] at heq; exact hdt_disj s.val s.isLt b.val b.isLt (g.val % K) dg.2 heq.symm
      · exact (hsite_disj _ _ dg.1 s.isLt hs _ dg.2 b.val b.isLt).2.2.1 heq
    have hno1 : ∀ (s' : Fin R) (b' : Fin K), mp2Tmp1 scratchBase stride s'.val b'.val ≠ dBase s.val + b.val := by
      intro s' b' heq; have := hdB s.val s.isLt; dsimp [mp2Tmp1, mp2SBase] at heq; omega
    change y2 ⟨dBase s.val + b.val, _⟩ = x ⟨dBase s.val + b.val, _⟩
    dsimp [y2]; rw [dite_eq_right hno2]; exact hSub_outside_tmp1 x _ hno1
  have hstep_at_tmp1 (s : Fin R) (b : Fin K) :
      stepSub y2 ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ =
        x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ := by
    have hno2 : ¬ ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
        tgtBase (g.val / K) + g.val % K = mp2Tmp1 scratchBase stride s.val b.val := by
      rintro ⟨g, _, heq⟩; have dg := mp2_div_lt g.isLt; have := htB _ dg.1; dsimp [mp2Tmp1, mp2SBase] at heq; omega
    rw [hSub_at_tmp1 y2 s b, hy2_tmp2, hy2_d]
    have hy2_at1 : y2 ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ =
        y1 ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ := dite_eq_right hno2
    rw [hy2_at1, show y1 ⟨mp2Tmp1 scratchBase stride s.val b.val, _⟩ = _ from hSub_at_tmp1 x s b,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  change ξ (stepSub y2) = ξ (mp2StageB dBase tgtBase kFn hdBW hSB x)
  by_cases htmp1_dirty : ∃ (s : Fin R) (b : Fin K), x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ = true
  · obtain ⟨s, b, hsb⟩ := htmp1_dirty
    have h1 : ξ (stepSub y2) = 0 := hξ _ (Or.inl ⟨s, b, by rw [hstep_at_tmp1 s b]; exact hsb⟩)
    have hnoB : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧
        tgtBase s'.val + b'.val = mp2Tmp1 scratchBase stride s.val b.val := by
      rintro ⟨s', b', _, heq⟩; have := htB s'.val s'.isLt; dsimp [mp2Tmp1, mp2SBase] at heq; omega
    have h2 : ξ (mp2StageB dBase tgtBase kFn hdBW hSB x) = 0 :=
      hξ _ (Or.inl ⟨s, b, by unfold mp2StageB; rw [dite_eq_right hnoB]; exact hsb⟩)
    rw [h1, h2]
  · have htmp1_zero : ∀ (s : Fin R) (b : Fin K),
        x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ = false := by
      intro s b
      cases hx : x ⟨mp2Tmp1 scratchBase stride s.val b.val, _⟩
      · rfl
      · exact (htmp1_dirty ⟨s, b, hx⟩).elim
    exact congrArg ξ (funext fun q => by
      by_cases h1 : ∃ (s : Fin R) (b : Fin K), mp2Tmp1 scratchBase stride s.val b.val = q.val
      · obtain ⟨s, b, hq1⟩ := h1
        have hq_fin : q = ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ := Fin.ext hq1.symm
        have hnoB : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val := by
          rintro ⟨s', b', _, heq⟩; rw [← hq1] at heq; have := htB s'.val s'.isLt; dsimp [mp2Tmp1, mp2SBase] at heq; omega
        rw [hq_fin, hstep_at_tmp1 s b]
        unfold mp2StageB; rw [← hq_fin, dite_eq_right hnoB, hq_fin]
      · rw [hSub_outside_tmp1 y2 q (fun s b heq => h1 ⟨s, b, heq⟩)]
        by_cases h2 : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val
        · obtain ⟨s, b, hbk, hq2⟩ := h2
          have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := b.isLt; omega)
          have hg_lt : s.val * K + b.val < R * K :=
            calc s.val * K + b.val < s.val * K + K := Nat.add_lt_add_left b.isLt _
              _ = (s.val + 1) * K := by ring
              _ ≤ R * K := Nat.mul_le_mul_right K s.isLt
          have hdiv_g : (s.val * K + b.val) / K = s.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
          have hmod_g : (s.val * K + b.val) % K = b.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
          have hexC : ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
              tgtBase (g.val / K) + g.val % K = q.val :=
            ⟨⟨s.val * K + b.val, hg_lt⟩, by simp [hdiv_g, hmod_g, hbk], by simpa [hdiv_g, hmod_g] using hq2⟩
          have hexB : ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val := ⟨s, b, hbk, hq2⟩
          have hchC_s : hexC.choose.val / K = s.val ∧ hexC.choose.val % K = b.val := by
            have dg := mp2_div_lt hexC.choose.isLt
            have ⟨hs, hb⟩ := mp2_tgt_uniq hsite_disj (s₁ := ⟨hexC.choose.val / K, dg.1⟩) (s₂ := s)
              (b₁ := ⟨hexC.choose.val % K, dg.2⟩) (b₂ := b) (hexC.choose_spec.2.trans hq2.symm)
            exact ⟨congrArg Fin.val hs, congrArg Fin.val hb⟩
          have hchB_s : hexB.choose = s ∧ hexB.choose_spec.choose = b :=
            mp2_tgt_uniq hsite_disj (hexB.choose_spec.choose_spec.2.trans hq2.symm)
          dsimp [y2, mp2StageB]
          rw [dite_eq_left hexC, dite_eq_left hexB, hchB_s.2, hchB_s.1]
          have hy1_q : y1 q = x q := hSub_outside_tmp1 x q (fun s' b' heq => h1 ⟨s', b', heq⟩)
          have hfin1 : (⟨mp2Tmp1 scratchBase stride (hexC.choose.val / K) (hexC.choose.val % K),
                by have dg := mp2_div_lt hexC.choose.isLt; have := mp2_sBase_lt hSB ⟨_, dg.1⟩; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ : Fin W) =
              ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ :=
            Fin.ext (by dsimp only [Fin.val_mk]; rw [hchC_s.1, hchC_s.2])
          rw [hy1_q, hfin1, show y1 ⟨mp2Tmp1 scratchBase stride s.val b.val, _⟩ = _ from hSub_at_tmp1 x s b,
            htmp1_zero s b, Bool.false_xor]
        · have hnoC : ¬ ∃ g : Fin (R * K), decide (g.val % K ≤ kFn (g.val / K)) = true ∧
              tgtBase (g.val / K) + g.val % K = q.val := by
            rintro ⟨g, hdec, heq⟩; have dg := mp2_div_lt g.isLt
            exact h2 ⟨⟨g.val / K, dg.1⟩, ⟨g.val % K, dg.2⟩, of_decide_eq_true hdec, heq⟩
          dsimp [y2, mp2StageB]
          rw [dite_eq_right hnoC, dite_eq_right h2]
          exact hSub_outside_tmp1 x q (fun s' b' heq => h1 ⟨s', b', heq⟩))

private theorem mp2_swap_eq {W K R scratchBase W_add : ℕ}
    (pSw : Program (Fin W)) (dBase tgtBase : ℕ → ℕ)
    (htB : ∀ s < R, tgtBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂)
    (hpSw_act : ∀ ψ : Ket (Fin W), run pSw ψ = fun x => ψ (fun q =>
      if h : ∃ j : Fin (R * K), true = true ∧ tgtBase (j.val / K) + j.val % K = q.val then
        x ⟨mp2Tmp2 scratchBase (2 * K + (W_add - 3 * K)) K (h.choose.val / K) (h.choose.val % K),
          by have dg := mp2_div_lt h.choose.isLt; have := mp2_sBase_lt hSB ⟨_, dg.1⟩; dsimp [mp2Tmp2, mp2SBase] at *; omega⟩
      else if h' : ∃ j : Fin (R * K), true = true ∧ mp2Tmp2 scratchBase (2 * K + (W_add - 3 * K)) K (j.val / K) (j.val % K) = q.val then
        x ⟨tgtBase (h'.choose.val / K) + h'.choose.val % K,
          by have dg := mp2_div_lt h'.choose.isLt; have := htB _ dg.1; omega⟩
      else x q))
    (ξ : Ket (Fin W)) :
    run pSw ξ = ξ ∘ mp2SwapW tgtBase (fun s hs => (htB s hs).trans (by omega)) hSB := by
  let stride := 2 * K + (W_add - 3 * K)
  rw [hpSw_act]
  funext x
  exact congrArg ξ (funext fun q => by
    by_cases hT : ∃ (s : Fin R) (b : Fin K), tgtBase s.val + b.val = q.val
    · obtain ⟨s, b, hqT⟩ := hT
      have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := b.isLt; omega)
      have hg_lt : s.val * K + b.val < R * K :=
        calc s.val * K + b.val < s.val * K + K := Nat.add_lt_add_left b.isLt _
          _ = (s.val + 1) * K := by ring
          _ ≤ R * K := Nat.mul_le_mul_right K s.isLt
      have hdiv_g : (s.val * K + b.val) / K = s.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
      have hmod_g : (s.val * K + b.val) % K = b.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      have hexG : ∃ j : Fin (R * K), true = true ∧ tgtBase (j.val / K) + j.val % K = q.val :=
        ⟨⟨s.val * K + b.val, hg_lt⟩, rfl, by simpa [hdiv_g, hmod_g] using hqT⟩
      have hexF : ∃ (s' : Fin R) (b' : Fin K), tgtBase s'.val + b'.val = q.val := ⟨s, b, hqT⟩
      have hchG : hexG.choose.val / K = s.val ∧ hexG.choose.val % K = b.val := by
        have dg := mp2_div_lt hexG.choose.isLt
        have ⟨hs, hb⟩ := mp2_tgt_uniq hsite_disj (s₁ := ⟨hexG.choose.val / K, dg.1⟩) (s₂ := s)
          (b₁ := ⟨hexG.choose.val % K, dg.2⟩) (b₂ := b) (hexG.choose_spec.2.trans hqT.symm)
        exact ⟨congrArg Fin.val hs, congrArg Fin.val hb⟩
      have hchF : hexF.choose = s ∧ hexF.choose_spec.choose = b :=
        mp2_tgt_uniq hsite_disj (hexF.choose_spec.choose_spec.trans hqT.symm)
      have hchF_v : hexF.choose.val = s.val ∧ hexF.choose_spec.choose.val = b.val :=
        ⟨congrArg Fin.val hchF.1, congrArg Fin.val hchF.2⟩
      dsimp [mp2SwapW]
      rw [dite_eq_left hexG, dite_eq_left hexF]
      exact congrArg x (Fin.ext (by dsimp [mp2Tmp2, mp2SBase]; rw [hchG.1, hchG.2, hchF_v.2, hchF_v.1]))
    · have hnoG : ¬ ∃ j : Fin (R * K), true = true ∧ tgtBase (j.val / K) + j.val % K = q.val := by
        rintro ⟨g, _, heq⟩; have dg := mp2_div_lt g.isLt
        exact hT ⟨⟨g.val / K, dg.1⟩, ⟨g.val % K, dg.2⟩, heq⟩
      dsimp [mp2SwapW]; rw [dite_eq_right hnoG, dite_eq_right hT]
      by_cases h2 : ∃ (s : Fin R) (b : Fin K), mp2Tmp2 scratchBase stride K s.val b.val = q.val
      · obtain ⟨s, b, hq2⟩ := h2
        have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := b.isLt; omega)
        have hg_lt : s.val * K + b.val < R * K :=
          calc s.val * K + b.val < s.val * K + K := Nat.add_lt_add_left b.isLt _
            _ = (s.val + 1) * K := by ring
            _ ≤ R * K := Nat.mul_le_mul_right K s.isLt
        have hdiv_g : (s.val * K + b.val) / K = s.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
        have hmod_g : (s.val * K + b.val) % K = b.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
        have hexG : ∃ j : Fin (R * K), true = true ∧ mp2Tmp2 scratchBase stride K (j.val / K) (j.val % K) = q.val :=
          ⟨⟨s.val * K + b.val, hg_lt⟩, rfl, by simpa [hdiv_g, hmod_g] using hq2⟩
        have hexF : ∃ (s' : Fin R) (b' : Fin K), mp2Tmp2 scratchBase stride K s'.val b'.val = q.val := ⟨s, b, hq2⟩
        have hchG : hexG.choose.val / K = s.val ∧ hexG.choose.val % K = b.val := by
          have dg := mp2_div_lt hexG.choose.isLt
          have ⟨hs, hb⟩ := mp2_tmp2_uniq (s₁ := ⟨hexG.choose.val / K, dg.1⟩) (s₂ := s)
            (b₁ := ⟨hexG.choose.val % K, dg.2⟩) (b₂ := b) (hexG.choose_spec.2.trans hq2.symm)
          exact ⟨congrArg Fin.val hs, congrArg Fin.val hb⟩
        have hchF : hexF.choose = s ∧ hexF.choose_spec.choose = b :=
          mp2_tmp2_uniq (hexF.choose_spec.choose_spec.trans hq2.symm)
        have hchF_v : hexF.choose.val = s.val ∧ hexF.choose_spec.choose.val = b.val :=
          ⟨congrArg Fin.val hchF.1, congrArg Fin.val hchF.2⟩
        rw [dite_eq_left hexG, dite_eq_left hexF]
        exact congrArg x (Fin.ext (by dsimp; rw [hchG.1, hchG.2, hchF_v.2, hchF_v.1]))
      · have hnoG2 : ¬ ∃ j : Fin (R * K), true = true ∧ mp2Tmp2 scratchBase stride K (j.val / K) (j.val % K) = q.val := by
          rintro ⟨g, _, heq⟩; have dg := mp2_div_lt g.isLt
          exact h2 ⟨⟨g.val / K, dg.1⟩, ⟨g.val % K, dg.2⟩, heq⟩
        rw [dite_eq_right hnoG2, dite_eq_right h2])

private theorem mp2_stage_eval {W K R scratchBase W_add : ℕ}
    (dBase tgtBase kFn : ℕ → ℕ)
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (htB : ∀ s < R, tgtBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hkB : ∀ s < R, kFn s < K)
    (hdt_disj : ∀ s < R, ∀ b₁ < K, ∀ b₂ < K, dBase s + b₁ ≠ tgtBase s + b₂)
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂)
    (ψ : Ket (Fin W))
    (hψ_clean : ∀ x : Fin W → Bool,
      ((∃ q : Fin W, scratchBase ≤ q.val ∧ q.val < scratchBase + R * (2 * K + (W_add - 3 * K)) ∧ x q = true) ∨
       (∃ (s : Fin R) (b : Fin K), kFn s.val < b.val ∧
         x ⟨tgtBase s.val + b.val, by have := htB s.val s.isLt; omega⟩ = true)) →
      ψ x = 0) :
    let hdBW : ∀ s < R, dBase s + K ≤ W := fun s hs => (hdB s hs).trans (by omega)
    let htBW : ∀ s < R, tgtBase s + K ≤ W := fun s hs => (htB s hs).trans (by omega)
    ((ψ ∘ mp2StageA (W_add := W_add) (scratchBase := scratchBase) dBase tgtBase kFn hdBW htBW) ∘
      mp2StageB dBase tgtBase kFn hdBW hSB) ∘ mp2SwapW tgtBase htBW hSB =
    ψ ∘ modPow2BankAddInv dBase tgtBase kFn hdBW htBW hkB := by
  intro hdBW htBW
  let stride := 2 * K + (W_add - 3 * K)
  let sBase (s : ℕ) : ℕ := mp2SBase scratchBase stride s
  let tmp2Fn (s b : ℕ) : ℕ := mp2Tmp2 scratchBase stride K s b
  have hsBase_lt (s : Fin R) : sBase s.val + (2 * K + (W_add - 3 * K)) ≤ scratchBase + R * (2 * K + (W_add - 3 * K)) :=
    mp2_sBase_lt hSB s
  have hsBase_bounds (s : Fin R) :
      scratchBase ≤ sBase s.val ∧ sBase s.val + stride ≤ scratchBase + R * stride ∧ sBase s.val + stride ≤ W := by
    have h1 := hsBase_lt s; dsimp [sBase, mp2SBase, stride] at *; omega
  let dWord := mp2DWord dBase hdBW
  let tWord := mp2TWord tgtBase htBW
  let fStageA := mp2StageA (W_add := W_add) (scratchBase := scratchBase) dBase tgtBase kFn hdBW htBW
  let fStageB := mp2StageB dBase tgtBase kFn hdBW hSB
  let fSwapW := mp2SwapW tgtBase htBW hSB
  funext x; dsimp only [Function.comp_apply]
  let xSw := fSwapW x
  let yB := fStageB xSw
  let zA := fStageA yB
  change ψ zA = ψ (modPow2BankAddInv dBase tgtBase kFn hdBW htBW hkB x)
  have hfSw_at_tgt (s : Fin R) (b : Fin K) :
      xSw ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ =
        x ⟨tmp2Fn s.val b.val, by have := hsBase_lt s; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩ := by
    have hex : ∃ (s' : Fin R) (b' : Fin K), tgtBase s'.val + b'.val = tgtBase s.val + b.val := ⟨s, b, rfl⟩
    have hch := mp2_tgt_uniq hsite_disj hex.choose_spec.choose_spec
    have hch_v : hex.choose.val = s.val ∧ hex.choose_spec.choose.val = b.val :=
      ⟨congrArg Fin.val hch.1, congrArg Fin.val hch.2⟩
    dsimp [xSw, fSwapW, mp2SwapW]; rw [dite_eq_left hex]
    exact congrArg x (Fin.ext (by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase]; rw [hch_v.2, hch_v.1]))
  have hfSw_at_tmp2 (s : Fin R) (b : Fin K) :
      xSw ⟨tmp2Fn s.val b.val, by have := hsBase_lt s; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩ =
        x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ := by
    have hnoT : ¬ ∃ (s' : Fin R) (b' : Fin K), tgtBase s'.val + b'.val = tmp2Fn s.val b.val := by
      rintro ⟨s', b', heq⟩; have := htB s'.val s'.isLt; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at heq; omega
    have hex : ∃ (s' : Fin R) (b' : Fin K), tmp2Fn s'.val b'.val = tmp2Fn s.val b.val := ⟨s, b, rfl⟩
    have hch := mp2_tmp2_uniq hex.choose_spec.choose_spec
    have hch_v : hex.choose.val = s.val ∧ hex.choose_spec.choose.val = b.val :=
      ⟨congrArg Fin.val hch.1, congrArg Fin.val hch.2⟩
    dsimp [xSw, fSwapW, mp2SwapW]; rw [dite_eq_right hnoT, dite_eq_left hex]
    exact congrArg x (Fin.ext (by dsimp; rw [hch_v.2, hch_v.1]))
  have hfSw_at_d (s : Fin R) : mp2DWord dBase hdBW xSw s = dWord x s := by
    funext b
    have hnoT : ¬ ∃ (s' : Fin R) (b' : Fin K), tgtBase s'.val + b'.val = dBase s.val + b.val := by
      rintro ⟨s', b', heq⟩
      by_cases hs : s' = s
      · subst s'; exact hdt_disj s.val s.isLt b.val b.isLt b'.val b'.isLt heq.symm
      · exact (hsite_disj s'.val s.val s'.isLt s.isLt (fun e => hs (Fin.ext e)) b'.val b'.isLt b.val b.isLt).2.2.1 heq
    have hno2 : ¬ ∃ (s' : Fin R) (b' : Fin K), tmp2Fn s'.val b'.val = dBase s.val + b.val := by
      rintro ⟨s', b', heq⟩; have := hdB s.val s.isLt; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at heq; omega
    dsimp [dWord, mp2DWord, xSw, fSwapW, mp2SwapW]; rw [dite_eq_right hnoT, dite_eq_right hno2]
  have hfB_at_tgt_le (s : Fin R) (b : Fin K) (hbk : b.val ≤ kFn s.val) :
      yB ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ =
        xor (x ⟨tmp2Fn s.val b.val, by have := hsBase_lt s; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩)
          (((wordVal (tWord x s) : ZMod (2 ^ K)) - (wordVal (dWord x s) : ZMod (2 ^ K))).val.testBit b.val) := by
    have hex : ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = tgtBase s.val + b.val :=
      ⟨s, b, hbk, rfl⟩
    have hch := mp2_tgt_uniq hsite_disj hex.choose_spec.choose_spec.2
    have htmp2_eq : mp2Tmp2Word hSB xSw s = tWord x s := funext fun r => hfSw_at_tmp2 s r
    dsimp [yB, fStageB, mp2StageB]; rw [dite_eq_left hex, hch.2, hch.1, hfSw_at_tgt s b, htmp2_eq, hfSw_at_d s]
  have hfB_at_tgt_gt (s : Fin R) (b : Fin K) (hbk : kFn s.val < b.val) :
      yB ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ =
        x ⟨tmp2Fn s.val b.val, by have := hsBase_lt s; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩ := by
    have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = tgtBase s.val + b.val := by
      rintro ⟨s', b', hle, heq⟩; have ⟨hs, hb⟩ := mp2_tgt_uniq hsite_disj heq; subst s' b'; omega
    dsimp [yB, fStageB, mp2StageB]; rw [dite_eq_right hno, hfSw_at_tgt s b]
  have hfB_at_tmp2 (s : Fin R) (b : Fin K) :
      yB ⟨tmp2Fn s.val b.val, by have := hsBase_lt s; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩ =
        x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ := by
    have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = tmp2Fn s.val b.val := by
      rintro ⟨s', b', _, heq⟩; have := htB s'.val s'.isLt; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at heq; omega
    dsimp [yB, fStageB, mp2StageB]; rw [dite_eq_right hno, hfSw_at_tmp2 s b]
  have hfB_at_d (s : Fin R) : mp2DWord dBase hdBW yB s = dWord x s := by
    funext b
    have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = dBase s.val + b.val := by
      rintro ⟨s', b', _, heq⟩
      by_cases hs : s' = s
      · subst s'; exact hdt_disj s.val s.isLt b.val b.isLt b'.val b'.isLt heq.symm
      · exact (hsite_disj s'.val s.val s'.isLt s.isLt (fun e => hs (Fin.ext e)) b'.val b'.isLt b.val b.isLt).2.2.1 heq
    dsimp [dWord, mp2DWord, yB, fStageB, mp2StageB]; rw [dite_eq_right hno]
    exact congrFun (hfSw_at_d s) b
  have hfA_at_tgt (s : Fin R) (b : Fin K) :
      zA ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ =
        yB ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ := by
    have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tmp2Fn s'.val b'.val = tgtBase s.val + b.val := by
      rintro ⟨s', b', _, heq⟩; have := htB s.val s.isLt; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at heq; omega
    dsimp [zA, fStageA, mp2StageA]; exact dite_eq_right hno
  have hfA_at_tmp2_le (s : Fin R) (b : Fin K) (hbk : b.val ≤ kFn s.val) :
      zA ⟨tmp2Fn s.val b.val, by have := hsBase_lt s; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩ =
        xor (x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩)
          ((wordVal (dWord x s) + wordVal (tWord yB s)).testBit b.val) := by
    have hex : ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tmp2Fn s'.val b'.val = tmp2Fn s.val b.val :=
      ⟨s, b, hbk, rfl⟩
    have hch := mp2_tmp2_uniq hex.choose_spec.choose_spec.2
    dsimp [zA, fStageA, mp2StageA]; rw [dite_eq_left hex, hch.2, hch.1, hfB_at_tmp2 s b, hfB_at_d s]
  have hfA_at_tmp2_gt (s : Fin R) (b : Fin K) (hbk : kFn s.val < b.val) :
      zA ⟨tmp2Fn s.val b.val, by have := hsBase_lt s; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩ =
        x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ := by
    have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tmp2Fn s'.val b'.val = tmp2Fn s.val b.val := by
      rintro ⟨s', b', hle, heq⟩; have ⟨hs, hb⟩ := mp2_tmp2_uniq heq; subst hs hb; omega
    dsimp [zA, fStageA, mp2StageA]; rw [dite_eq_right hno, hfB_at_tmp2 s b]
  by_cases hdirty :
      (∃ q : Fin W, scratchBase ≤ q.val ∧ q.val < scratchBase + R * stride ∧ x q = true) ∨
      (∃ (s : Fin R) (b : Fin K), kFn s.val < b.val ∧ x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ = true)
  · have hRHS0 : ψ (modPow2BankAddInv dBase tgtBase kFn hdBW htBW hkB x) = 0 := by
      rcases hdirty with ⟨q, hq1, hq2, hxq⟩ | ⟨s, b, hbk, hxq⟩
      · have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val := by
          rintro ⟨s', b', _, heq⟩; have := htB s'.val s'.isLt; omega
        exact hψ_clean _ (Or.inl ⟨q, hq1, hq2, by unfold modPow2BankAddInv; rw [dite_eq_right hno]; exact hxq⟩)
      · have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = tgtBase s.val + b.val := by
          rintro ⟨s', b', hle, heq⟩; have ⟨hs, hb⟩ := mp2_tgt_uniq hsite_disj heq; subst s' b'; omega
        exact hψ_clean _ (Or.inr ⟨s, b, hbk, by unfold modPow2BankAddInv; rw [dite_eq_right hno]; exact hxq⟩)
    have hLHS0 : ψ zA = 0 := by
      rcases hdirty with ⟨q, hq1, hq2, hxq⟩ | ⟨s, b, hbk, hxq⟩
      · have hstride_pos : 0 < stride := by
          rcases Nat.eq_zero_or_pos stride with h0 | hpos
          · rw [h0, Nat.mul_zero, Nat.add_zero] at hq2
            exact absurd (hq1.trans_lt hq2) (Nat.lt_irrefl _)
          · exact hpos
        let sVal := (q.val - scratchBase) / stride
        let oVal := (q.val - scratchBase) % stride
        have hq_sub_lt : q.val - scratchBase < R * stride :=
          Nat.sub_lt_left_of_lt_add hq1 (Nat.add_comm scratchBase (R * stride) ▸ hq2)
        have hs_lt : sVal < R := (Nat.div_lt_iff_lt_mul hstride_pos).mpr hq_sub_lt
        have ho_lt : oVal < stride := Nat.mod_lt _ hstride_pos
        have hq_eq : q.val = sBase sVal + oVal := by
          have hdm := Nat.div_add_mod (q.val - scratchBase) stride
          rw [Nat.mul_comm] at hdm
          dsimp only [sBase, mp2SBase, sVal, oVal]
          rw [Nat.add_assoc, hdm, Nat.add_sub_of_le hq1]
        by_cases ho1 : oVal < K
        · have hnoT : ¬ ∃ (s' : Fin R) (b' : Fin K), tgtBase s'.val + b'.val = q.val := by
            rintro ⟨s', b', heq⟩; have := htB s'.val s'.isLt; omega
          have hno2 : ¬ ∃ (s' : Fin R) (b' : Fin K), tmp2Fn s'.val b'.val = q.val := by
            rintro ⟨s', b', heq⟩
            have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' ⟨sVal, hs_lt⟩ (K + b'.val) oVal (by omega) ho_lt
              (by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at heq hq_eq ⊢; omega)
            omega
          have hnoA : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tmp2Fn s'.val b'.val = q.val :=
            fun ⟨s', b', _, h⟩ => hno2 ⟨s', b', h⟩
          have hnoB : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val :=
            fun ⟨s', b', _, h⟩ => hnoT ⟨s', b', h⟩
          have hz_eq : zA q = x q := by
            dsimp [zA, fStageA, mp2StageA]; rw [dite_eq_right hnoA]
            dsimp [yB, fStageB, mp2StageB]; rw [dite_eq_right hnoB]
            dsimp [xSw, fSwapW, mp2SwapW]; rw [dite_eq_right hnoT, dite_eq_right hno2]
          exact hψ_clean zA (Or.inl ⟨q, hq1, hq2, hz_eq.trans hxq⟩)
        · by_cases ho2 : oVal < 2 * K
          · let s : Fin R := ⟨sVal, hs_lt⟩
            let b : Fin K := ⟨oVal - K, by omega⟩
            have hq_fin : q = ⟨tmp2Fn s.val b.val, by have := hsBase_lt s; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩ :=
              Fin.ext (by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, s, b] at hq_eq ⊢; omega)
            by_cases hbk : kFn s.val < b.val
            · have hzt : zA ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ = true := by
                rw [hfA_at_tgt s b, hfB_at_tgt_gt s b hbk, ← hq_fin]; exact hxq
              exact hψ_clean zA (Or.inr ⟨s, b, hbk, hzt⟩)
            · by_contra hnz
              have hz_tmp2_zero : ∀ j : Fin (kFn s.val + 1),
                  zA ⟨tmp2Fn s.val j.val, by have := hsBase_lt s; have := hkB s.val s.isLt; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩ = false := by
                intro j
                cases hj : zA ⟨tmp2Fn s.val j.val, _⟩
                · rfl
                · exfalso
                  have ⟨hsb1, hsb2, hsbW⟩ := hsBase_bounds s; have := hkB s.val s.isLt
                  exact hnz (hψ_clean zA (Or.inl ⟨⟨tmp2Fn s.val j.val, by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at hsb1 hsb2 hsbW ⊢; omega⟩,
                    by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at hsb1 hsb2 hsbW ⊢; omega,
                    by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at hsb1 hsb2 hsbW ⊢; omega, hj⟩))
              let ks := kFn s.val
              have hks1 : ks + 1 ≤ K := hkB s.val s.isLt
              let dP : Fin (ks + 1) → Bool := fun j => dWord x s ⟨j.val, j.isLt.trans_le hks1⟩
              let tP : Fin (ks + 1) → Bool := fun j => tWord x s ⟨j.val, j.isLt.trans_le hks1⟩
              let vP : Fin (ks + 1) → Bool := fun j => tWord yB s ⟨j.val, j.isLt.trans_le hks1⟩
              have hxor_false : ∀ u v : Bool, xor u v = false → u = v := by decide
              have hteq (j : Fin (ks + 1)) : tP j = (wordVal dP + wordVal vP).testBit j.val := by
                have hz0 := hz_tmp2_zero j
                have hle : j.val ≤ kFn s.val := by omega
                rw [hfA_at_tmp2_le s ⟨j.val, j.isLt.trans_le hks1⟩ hle] at hz0
                have htr := wordVal_add_testBit_trunc hks1 (dWord x s) (tWord yB s) j
                rw [htr] at hz0
                have ht_eq : x ⟨tgtBase s.val + j.val, by have := htBW s.val s.isLt; omega⟩ = tP j := rfl
                rw [ht_eq] at hz0
                exact hxor_false _ _ hz0
              have ht_zmod : (wordVal tP : ZMod (2 ^ (ks + 1))) = (wordVal dP : ZMod (2 ^ (ks + 1))) + (wordVal vP : ZMod (2 ^ (ks + 1))) := by
                apply ZMod.val_injective
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (wordVal_lt tP), ← Nat.cast_add, ZMod.val_natCast]
                apply Nat.eq_of_testBit_eq; intro r
                by_cases hr : r < ks + 1
                · rw [wordVal_testBit tP ⟨r, hr⟩, hteq ⟨r, hr⟩, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and]
                · have h1 : wordVal tP < 2 ^ r := (wordVal_lt tP).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
                  have h2 : (wordVal dP + wordVal vP) % 2 ^ (ks + 1) < 2 ^ r :=
                    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
                  rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
              have hv_zmod : (wordVal vP : ZMod (2 ^ (ks + 1))) = (wordVal tP : ZMod (2 ^ (ks + 1))) - (wordVal dP : ZMod (2 ^ (ks + 1))) := by
                linear_combination -ht_zmod
              have hv_val : wordVal vP = ((wordVal tP : ZMod (2 ^ (ks + 1))) - (wordVal dP : ZMod (2 ^ (ks + 1)))).val := by
                rw [← hv_zmod, ZMod.val_natCast, Nat.mod_eq_of_lt (wordVal_lt vP)]
              have hb_le : b.val ≤ kFn s.val := by omega
              have hvb : vP ⟨b.val, by omega⟩ =
                  xor (x q) (((wordVal tP : ZMod (2 ^ (ks + 1))) - (wordVal dP : ZMod (2 ^ (ks + 1)))).val.testBit b.val) := by
                change yB ⟨tgtBase s.val + b.val, _⟩ = _
                rw [hfB_at_tgt_le s b hb_le, ← hq_fin, zmod_sub_testBit_trunc hks1 (tWord x s) (dWord x s) ⟨b.val, by omega⟩]
              have hvb2 : vP ⟨b.val, by omega⟩ =
                  (((wordVal tP : ZMod (2 ^ (ks + 1))) - (wordVal dP : ZMod (2 ^ (ks + 1)))).val).testBit b.val := by
                rw [← hv_val, ← wordVal_testBit vP ⟨b.val, by omega⟩]
              rw [hvb2, hxq, Bool.true_xor] at hvb
              cases h : (((wordVal tP : ZMod (2 ^ (ks + 1))) - (wordVal dP : ZMod (2 ^ (ks + 1)))).val).testBit b.val <;>
                simp [h] at hvb
          · have hnoT : ¬ ∃ (s' : Fin R) (b' : Fin K), tgtBase s'.val + b'.val = q.val := by
              rintro ⟨s', b', heq⟩; have := htB s'.val s'.isLt; omega
            have hno2 : ¬ ∃ (s' : Fin R) (b' : Fin K), tmp2Fn s'.val b'.val = q.val := by
              rintro ⟨s', b', heq⟩
              have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' ⟨sVal, hs_lt⟩ (K + b'.val) oVal (by omega) ho_lt
                (by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at heq hq_eq ⊢; omega)
              omega
            have hnoA : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tmp2Fn s'.val b'.val = q.val :=
              fun ⟨s', b', _, h⟩ => hno2 ⟨s', b', h⟩
            have hnoB : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val :=
              fun ⟨s', b', _, h⟩ => hnoT ⟨s', b', h⟩
            have hz_eq : zA q = x q := by
              dsimp [zA, fStageA, mp2StageA]; rw [dite_eq_right hnoA]
              dsimp [yB, fStageB, mp2StageB]; rw [dite_eq_right hnoB]
              dsimp [xSw, fSwapW, mp2SwapW]; rw [dite_eq_right hnoT, dite_eq_right hno2]
            exact hψ_clean zA (Or.inl ⟨q, hq1, hq2, hz_eq.trans hxq⟩)
      · have ⟨hsb1, hsb2, hsbW⟩ := hsBase_bounds s
        have hz2 : zA ⟨tmp2Fn s.val b.val, by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at hsb1 hsb2 hsbW ⊢; omega⟩ = true := by
          rw [hfA_at_tmp2_gt s b hbk]; exact hxq
        exact hψ_clean zA (Or.inl ⟨⟨tmp2Fn s.val b.val, by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at hsb1 hsb2 hsbW ⊢; omega⟩,
          by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at hsb1 hsb2 hsbW ⊢; omega,
          by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at hsb1 hsb2 hsbW ⊢; omega, hz2⟩)
    rw [hLHS0, hRHS0]
  · push_neg at hdirty
    obtain ⟨hclean_scr, hclean_hi⟩ := hdirty
    have hx_tmp2_zero (s : Fin R) (b : Fin K) :
        x ⟨tmp2Fn s.val b.val, by have := hsBase_lt s; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩ = false := by
      have ⟨hsb1, hsb2, hsbW⟩ := hsBase_bounds s
      have hne := hclean_scr ⟨tmp2Fn s.val b.val, by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at hsb1 hsb2 hsbW ⊢; omega⟩
        (by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at hsb1 hsb2 hsbW ⊢; omega)
        (by dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase, stride] at hsb1 hsb2 hsbW ⊢; omega)
      cases h : x ⟨tmp2Fn s.val b.val, _⟩
      · rfl
      · exact (hne h).elim
    have hx_tgt_hi_zero (s : Fin R) (b : Fin K) (hbk : kFn s.val < b.val) :
        x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ = false := by
      have hne := hclean_hi s b hbk
      cases h : x ⟨tgtBase s.val + b.val, _⟩
      · rfl
      · exact (hne h).elim
    exact congrArg ψ (funext fun q => by
      by_cases hT : ∃ (s : Fin R) (b : Fin K), tgtBase s.val + b.val = q.val
      · obtain ⟨s, b, hqT⟩ := hT
        have hq_fin : q = ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ := Fin.ext hqT.symm
        by_cases hbk : b.val ≤ kFn s.val
        · rw [modPow2BankAddInv_at dBase tgtBase kFn hdBW htBW hkB (mp2_tgt_uniq hsite_disj) x s b hbk q hqT,
            hq_fin, hfA_at_tgt s b, hfB_at_tgt_le s b hbk, hx_tmp2_zero s b, Bool.false_xor]
          exact zmod_sub_testBit_trunc (hkB s.val s.isLt) (tWord x s) (dWord x s) ⟨b.val, by omega⟩
        · have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val := by
            rintro ⟨s', b', hle, heq⟩; have ⟨hs, hb⟩ := mp2_tgt_uniq hsite_disj (heq.trans hqT.symm); subst s' b'; omega
          rw [hq_fin, hfA_at_tgt s b, hfB_at_tgt_gt s b (by omega), hx_tmp2_zero s b]
          unfold modPow2BankAddInv
          rw [← hq_fin, dite_eq_right hno, hq_fin, hx_tgt_hi_zero s b (by omega)]
      · have hnoInv : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val :=
          fun ⟨s', b', _, h⟩ => hT ⟨s', b', h⟩
        unfold modPow2BankAddInv; rw [dite_eq_right hnoInv]
        by_cases h2 : ∃ (s : Fin R) (b : Fin K), tmp2Fn s.val b.val = q.val
        · obtain ⟨s, b, hq2⟩ := h2
          have hq_fin : q = ⟨tmp2Fn s.val b.val, by have := hsBase_lt s; dsimp [tmp2Fn, mp2Tmp2, sBase, mp2SBase] at *; omega⟩ := Fin.ext hq2.symm
          rw [hq_fin, hx_tmp2_zero s b]
          by_cases hbk : b.val ≤ kFn s.val
          · rw [hfA_at_tmp2_le s b hbk]
            let ks := kFn s.val
            have hks1 : ks + 1 ≤ K := hkB s.val s.isLt
            let dP : Fin (ks + 1) → Bool := fun j => dWord x s ⟨j.val, j.isLt.trans_le hks1⟩
            let tP : Fin (ks + 1) → Bool := fun j => tWord x s ⟨j.val, j.isLt.trans_le hks1⟩
            let vP : Fin (ks + 1) → Bool := fun j => tWord yB s ⟨j.val, j.isLt.trans_le hks1⟩
            have hvP_eq : wordVal vP = ((wordVal tP : ZMod (2 ^ (ks + 1))) - (wordVal dP : ZMod (2 ^ (ks + 1)))).val := by
              apply Nat.eq_of_testBit_eq; intro r
              by_cases hr : r < ks + 1
              · rw [wordVal_testBit vP ⟨r, hr⟩]
                change yB ⟨tgtBase s.val + r, _⟩ = _
                rw [hfB_at_tgt_le s ⟨r, hr.trans_le hks1⟩ (by dsimp [ks] at hr ⊢; omega), hx_tmp2_zero s ⟨r, hr.trans_le hks1⟩,
                  Bool.false_xor, zmod_sub_testBit_trunc hks1 (tWord x s) (dWord x s) ⟨r, hr⟩]
              · have h1 : wordVal vP < 2 ^ r := (wordVal_lt vP).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
                have h2 : ((wordVal tP : ZMod (2 ^ (ks + 1))) - (wordVal dP : ZMod (2 ^ (ks + 1)))).val < 2 ^ r :=
                  (ZMod.val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
                rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
            have hsum_mod : (wordVal dP + wordVal vP) % 2 ^ (ks + 1) = wordVal tP := by
              have hcast : ((wordVal dP + wordVal vP : ℕ) : ZMod (2 ^ (ks + 1))) = (wordVal tP : ZMod (2 ^ (ks + 1))) := by
                push_cast; rw [hvP_eq, ZMod.natCast_zmod_val]; ring
              have hval := congrArg ZMod.val hcast
              simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (wordVal_lt tP)] at hval
              exact hval
            have hbit : (wordVal (dWord x s) + wordVal (tWord yB s)).testBit b.val =
                x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ := by
              rw [wordVal_add_testBit_trunc hks1 (dWord x s) (tWord yB s) ⟨b.val, by omega⟩]
              have hmod := Nat.testBit_mod_two_pow (wordVal dP + wordVal vP) (ks + 1) b.val
              simp only [show b.val < ks + 1 by omega, decide_true, Bool.true_and] at hmod
              rw [← hmod, hsum_mod, wordVal_testBit tP ⟨b.val, by omega⟩]; rfl
            rw [hbit, Bool.xor_self]
          · rw [hfA_at_tmp2_gt s b (by omega), hx_tgt_hi_zero s b (by omega)]
        · have hnoA : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tmp2Fn s'.val b'.val = q.val :=
            fun ⟨s', b', _, h⟩ => h2 ⟨s', b', h⟩
          dsimp [zA, fStageA, mp2StageA]; rw [dite_eq_right hnoA]
          dsimp [yB, fStageB, mp2StageB]; rw [dite_eq_right hnoInv]
          dsimp [xSw, fSwapW, mp2SwapW]; rw [dite_eq_right hT, dite_eq_right h2])

/-! ### Main theorems for `emitInPlaceAddModPow2Bank` and `emitInPlaceSubModPow2Bank` -/

theorem emitInPlaceAddModPow2Bank_read (W_Q K_Q R_Q scratchBaseQ : Query) (addK : Transducer)
    (dBaseQ tgtBaseQ kQ : Query → Query) (t : Input)
    {W K R scratchBase W_add : ℕ} (fits3 : 3 * K ≤ W_add) (pAdd : Program (Fin W_add))
    (dBase tgtBase kFn : ℕ → ℕ)
    (hW : W_Q.eval t 0 = W) (hK : K_Q.eval t 0 = K) (hR : R_Q.eval t 0 = R)
    (hS : scratchBaseQ.eval t 0 = scratchBase)
    (hAdd_read : read (addK.output t).toList = some ⟨W_add, pAdd⟩)
    (hAdd_act : ∀ φ : Ket (Fin (3 * K)),
      run pAdd (cleanPrefix fits3 φ) = cleanPrefix fits3 (φ ∘ adderWord K))
    (hdQ : ∀ (sQ : Query) (i : ℕ), sQ.eval t i < R → (dBaseQ sQ).eval t i = dBase (sQ.eval t i))
    (htQ : ∀ (sQ : Query) (i : ℕ), sQ.eval t i < R → (tgtBaseQ sQ).eval t i = tgtBase (sQ.eval t i))
    (hkQ : ∀ (sQ : Query) (i : ℕ), sQ.eval t i < R → (kQ sQ).eval t i = kFn (sQ.eval t i))
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (htB : ∀ s < R, tgtBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hkB : ∀ s < R, kFn s < K)
    (hdt_disj : ∀ s < R, ∀ b₁ < K, ∀ b₂ < K, dBase s + b₁ ≠ tgtBase s + b₂)
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂) :
    let stride := 2 * K + (W_add - 3 * K)
    let hdBW : ∀ s < R, dBase s + K ≤ W := fun s hs => (hdB s hs).trans (by omega)
    let htBW : ∀ s < R, tgtBase s + K ≤ W := fun s hs => (htB s hs).trans (by omega)
    ∃ p : Program (Fin W),
      read ((emitInPlaceAddModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).toList =
        some ⟨W, p⟩ ∧
      depth p = 4 * depth pAdd + 21 ∧
      ((emitInPlaceAddModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).length ≤
        4 * (W + 2 + (R + 1) * ((addK.output t).length + 1) * (W + (addK.output t).length + 1)) +
        5 * (W + 4 + (R * K) * (2 * W + 8)) +
        16 * (W + 4 + (2 * R * K) * (W + 8)) ∧
      ∀ ψ : Ket (Fin W),
        (∀ x : Fin W → Bool,
          ((∃ q : Fin W, scratchBase ≤ q.val ∧ q.val < scratchBase + R * stride ∧ x q = true) ∨
           (∃ (s : Fin R) (b : Fin K), kFn s.val < b.val ∧ x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ = true)) →
          ψ x = 0) →
        run p ψ = ψ ∘ modPow2BankAddInv dBase tgtBase kFn hdBW htBW hkB := by
  intro stride hdBW htBW
  obtain ⟨cl, hbytes, _⟩ := decodedWidthSource addK t pAdd hAdd_read
  have hWadd : (declaredCircuitWidth addK).eval t 0 = W_add :=
    declaredCircuitWidth_coded addK t ⟨W_add, cl⟩ hbytes 0
  let W_c := constQ W_Q
  let K_c := constQ K_Q
  let R_c := constQ R_Q
  let W_add_c := constQ (declaredCircuitWidth addK)
  let work_c := subQ W_add_c (mulQ (smallQuery 3) K_c)
  let stride_c := addQ (mulQ (smallQuery 2) K_c) work_c
  let sBase_c (s : Query) : Query := addQ (constQ scratchBaseQ) (mulQ s stride_c)
  let tmp1_c (s b : Query) : Query := addQ (sBase_c s) b
  let tmp2_c (s b : Query) : Query := addQ (addQ (sBase_c s) K_c) b
  let workW_c (s j : Query) : Query := addQ (addQ (sBase_c s) (mulQ (smallQuery 2) K_c)) j
  let port1 (s j : Query) : Query :=
    chooseLtQ j K_c (addQ (dBaseQ s) j)
      (chooseLtQ j (mulQ (smallQuery 2) K_c) (addQ (tgtBaseQ s) (subQ j K_c))
        (chooseLtQ j (mulQ (smallQuery 3) K_c) (tmp1_c s (subQ j (mulQ (smallQuery 2) K_c)))
          (workW_c s (subQ j (mulQ (smallQuery 3) K_c)))))
  let port2 (s j : Query) : Query :=
    chooseLtQ j K_c (tmp2_c s j)
      (chooseLtQ j (mulQ (smallQuery 2) K_c) (addQ (dBaseQ s) (subQ j K_c))
        (chooseLtQ j (mulQ (smallQuery 3) K_c) (tmp1_c s (subQ j (mulQ (smallQuery 2) K_c)))
          (workW_c s (subQ j (mulQ (smallQuery 3) K_c)))))
  let RK_c := mulQ R_c K_c
  let c1Ctrl (g : Query) : Query := tmp1_c (divQ g K_c) (modQ g K_c)
  let c1Tgt (g : Query) : Query := tmp2_c (divQ g K_c) (modQ g K_c)
  let cAct (g : Query) : Query := chooseLtQ (kQ (divQ g K_c)) (modQ g K_c) (smallQuery 0) (smallQuery 1)
  let c2Tgt (g : Query) : Query := addQ (tgtBaseQ (divQ g K_c)) (modQ g K_c)
  let m12W (g : Query) : Query :=
    chooseLtQ g RK_c (tmp1_c (divQ g K_c) (modQ g K_c))
      (tmp2_c (divQ (subQ g RK_c) K_c) (modQ (subQ g RK_c) K_c))
  obtain ⟨hRep1_read, hRep1_len⟩ := replicateCircuit_read_of_read R_c addK W_c port1 t
    (mp2Addr1 K scratchBase W_add dBase tgtBase) pAdd (mp2E1 hdB htB hSB hdt_disj)
    (mp2_e1_disj hdB htB hSB hdt_disj hsite_disj) hAdd_read
    (by rw [show R_c = constQ R_Q from rfl, constQ_eval, hR])
    (by rw [show W_c = constQ W_Q from rfl, constQ_eval, hW])
    (fun sQ jQ i hs => by
      simp [port1, tmp1_c, workW_c, sBase_c, stride_c, work_c, K_c, W_add_c,
        chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval,
        hK, hS, hWadd, hdQ sQ i hs, htQ sQ i hs, mp2Addr1, mp2Tmp1, mp2Work, mp2SBase])
    (fun _ _ => rfl)
  obtain ⟨hRep2_read, hRep2_len⟩ := replicateCircuit_read_of_read R_c addK W_c port2 t
    (mp2Addr2 K scratchBase W_add dBase) pAdd (mp2E2 hdB hSB)
    (mp2_e2_disj hdB hSB hsite_disj) hAdd_read
    (by rw [show R_c = constQ R_Q from rfl, constQ_eval, hR])
    (by rw [show W_c = constQ W_Q from rfl, constQ_eval, hW])
    (fun sQ jQ i hs => by
      simp [port2, tmp1_c, tmp2_c, workW_c, sBase_c, stride_c, work_c, K_c, W_add_c,
        chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval,
        hK, hS, hWadd, hdQ sQ i hs, mp2Addr2, mp2Tmp1, mp2Tmp2, mp2Work, mp2SBase])
    (fun _ _ => rfl)
  obtain ⟨pC1, hpC1_read, hpC1_dep, hpC1_len, hpC1_act⟩ :=
    emitCNOTClock_action W_c RK_c c1Ctrl c1Tgt cAct t (m := R * K)
      (fun g => mp2Tmp1 scratchBase stride (g / K) (g % K))
      (fun g => mp2Tmp2 scratchBase stride K (g / K) (g % K))
      (fun g => decide (g % K ≤ kFn (g / K)))
      (by rw [show W_c = constQ W_Q from rfl, constQ_eval, hW])
      (by simp [RK_c, R_c, K_c, mulQ_eval, constQ_eval, hR, hK])
      (fun gQ i _ => by simp [c1Ctrl, tmp1_c, sBase_c, stride_c, work_c, K_c, W_add_c,
        addQ_eval, mulQ_eval, subQ_eval, divQ_eval, modQ_eval, constQ_eval, smallQuery_eval,
        hK, hS, hWadd, mp2Tmp1, mp2SBase, stride])
      (fun gQ i _ => by simp [c1Tgt, tmp2_c, sBase_c, stride_c, work_c, K_c, W_add_c,
        addQ_eval, mulQ_eval, subQ_eval, divQ_eval, modQ_eval, constQ_eval, smallQuery_eval,
        hK, hS, hWadd, mp2Tmp2, mp2SBase, stride])
      (fun gQ i hlt => by
        have hdm := mp2_div_lt hlt
        have hdiv_lt' : (divQ gQ K_c).eval t i < R := by simpa [K_c, divQ_eval, constQ_eval, hK] using hdm.1
        simp only [cAct, chooseLtQ_eval, hkQ (divQ gQ K_c) i hdiv_lt', K_c, divQ_eval, modQ_eval,
          constQ_eval, smallQuery_eval, hK]
        split <;> [simp [show ¬ (gQ.eval t i % K ≤ kFn (gQ.eval t i / K)) by omega];
          simp [show gQ.eval t i % K ≤ kFn (gQ.eval t i / K) by omega]])
      (fun g hg => by have hdm := mp2_div_lt hg; have := mp2_sBase_lt hSB ⟨g / K, hdm.1⟩; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega)
      (fun g hg => by have hdm := mp2_div_lt hg; have := mp2_sBase_lt hSB ⟨g / K, hdm.1⟩; dsimp [mp2Tmp2, mp2SBase, stride] at *; omega)
      (fun g hg => by have hdm := mp2_div_lt hg; dsimp [mp2Tmp1, mp2Tmp2]; omega)
      (fun j₁ j₂ h1 h2 hne => by
        have d1 := mp2_div_lt h1; have d2 := mp2_div_lt h2
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq
          have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨j₁ / K, d1.1⟩ ⟨j₂ / K, d2.1⟩ (j₁ % K) (j₂ % K) (by omega) (by omega)
            (by dsimp [mp2Tmp1, mp2SBase, stride] at heq ⊢; omega)
          have hdiv_eq : j₁ / K = j₂ / K := congrArg Fin.val hs
          exact hne (by rw [← Nat.div_add_mod j₁ K, ← Nat.div_add_mod j₂ K, hdiv_eq]; omega)
        · intro heq
          have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨j₁ / K, d1.1⟩ ⟨j₂ / K, d2.1⟩ (j₁ % K) (K + j₂ % K) (by omega) (by omega)
            (by dsimp [mp2Tmp1, mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
          omega
        · intro heq
          have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨j₁ / K, d1.1⟩ ⟨j₂ / K, d2.1⟩ (K + j₁ % K) (j₂ % K) (by omega) (by omega)
            (by dsimp [mp2Tmp1, mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
          omega
        · intro heq
          have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨j₁ / K, d1.1⟩ ⟨j₂ / K, d2.1⟩ (K + j₁ % K) (K + j₂ % K) (by omega) (by omega)
            (by dsimp [mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
          have hdiv_eq : j₁ / K = j₂ / K := congrArg Fin.val hs
          exact hne (by rw [← Nat.div_add_mod j₁ K, ← Nat.div_add_mod j₂ K, hdiv_eq]; omega))
  obtain ⟨pC2, hpC2_read, hpC2_dep, hpC2_len, hpC2_act⟩ :=
    emitCNOTClock_action W_c RK_c c1Ctrl c2Tgt cAct t (m := R * K)
      (fun g => mp2Tmp1 scratchBase stride (g / K) (g % K)) (fun g => tgtBase (g / K) + g % K)
      (fun g => decide (g % K ≤ kFn (g / K)))
      (by rw [show W_c = constQ W_Q from rfl, constQ_eval, hW])
      (by simp [RK_c, R_c, K_c, mulQ_eval, constQ_eval, hR, hK])
      (fun gQ i _ => by simp [c1Ctrl, tmp1_c, sBase_c, stride_c, work_c, K_c, W_add_c,
        addQ_eval, mulQ_eval, subQ_eval, divQ_eval, modQ_eval, constQ_eval, smallQuery_eval,
        hK, hS, hWadd, mp2Tmp1, mp2SBase, stride])
      (fun gQ i hlt => by
        have hdm := mp2_div_lt hlt
        have hdiv_lt' : (divQ gQ K_c).eval t i < R := by simpa [K_c, divQ_eval, constQ_eval, hK] using hdm.1
        simp only [c2Tgt, addQ_eval, htQ (divQ gQ K_c) i hdiv_lt', K_c, divQ_eval, modQ_eval, constQ_eval, hK])
      (fun gQ i hlt => by
        have hdm := mp2_div_lt hlt
        have hdiv_lt' : (divQ gQ K_c).eval t i < R := by simpa [K_c, divQ_eval, constQ_eval, hK] using hdm.1
        simp only [cAct, chooseLtQ_eval, hkQ (divQ gQ K_c) i hdiv_lt', K_c, divQ_eval, modQ_eval,
          constQ_eval, smallQuery_eval, hK]
        split <;> [simp [show ¬ (gQ.eval t i % K ≤ kFn (gQ.eval t i / K)) by omega];
          simp [show gQ.eval t i % K ≤ kFn (gQ.eval t i / K) by omega]])
      (fun g hg => by have hdm := mp2_div_lt hg; have := mp2_sBase_lt hSB ⟨g / K, hdm.1⟩; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega)
      (fun g hg => by have hdm := mp2_div_lt hg; have := htB _ hdm.1; omega)
      (fun g hg => by have hdm := mp2_div_lt hg; have := htB _ hdm.1; dsimp [mp2Tmp1, mp2SBase]; omega)
      (fun j₁ j₂ h1 h2 hne => by
        have d1 := mp2_div_lt h1; have d2 := mp2_div_lt h2
        have ht1 := htB _ d1.1; have ht2 := htB _ d2.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq
          have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨j₁ / K, d1.1⟩ ⟨j₂ / K, d2.1⟩ (j₁ % K) (j₂ % K) (by omega) (by omega)
            (by dsimp [mp2Tmp1, mp2SBase, stride] at heq ⊢; omega)
          have hdiv_eq : j₁ / K = j₂ / K := congrArg Fin.val hs
          exact hne (by rw [← Nat.div_add_mod j₁ K, ← Nat.div_add_mod j₂ K, hdiv_eq]; omega)
        · dsimp [mp2Tmp1, mp2SBase]; omega
        · dsimp [mp2Tmp1, mp2SBase]; omega
        · intro heq
          by_cases hsd : j₁ / K = j₂ / K
          · rw [hsd] at heq
            exact hne (by rw [← Nat.div_add_mod j₁ K, ← Nat.div_add_mod j₂ K, hsd]; omega)
          · exact (hsite_disj _ _ d1.1 d2.1 hsd _ d1.2 _ d2.2).2.2.2 heq)
  obtain ⟨pM2, hpM2_read, hpM2_dep, hpM2_len, hpM2_act⟩ :=
    emitMaskXIndexed_read W_c RK_c c1Tgt (fun _ => smallQuery 1) t (m := R * K)
      (fun g => mp2Tmp2 scratchBase stride K (g / K) (g % K)) (fun _ => true)
      (by rw [show W_c = constQ W_Q from rfl, constQ_eval, hW])
      (by simp [RK_c, R_c, K_c, mulQ_eval, constQ_eval, hR, hK])
      (fun gQ i _ => by simp [c1Tgt, tmp2_c, sBase_c, stride_c, work_c, K_c, W_add_c,
        addQ_eval, mulQ_eval, subQ_eval, divQ_eval, modQ_eval, constQ_eval, smallQuery_eval,
        hK, hS, hWadd, mp2Tmp2, mp2SBase, stride])
      (fun _ _ _ => smallQuery_eval 1 t _)
      (fun g hg => by have hdm := mp2_div_lt hg; have := mp2_sBase_lt hSB ⟨g / K, hdm.1⟩; dsimp [mp2Tmp2, mp2SBase, stride] at *; omega)
      (fun j₁ j₂ h1 h2 heq => by
        have d1 := mp2_div_lt h1; have d2 := mp2_div_lt h2
        have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨j₁ / K, d1.1⟩ ⟨j₂ / K, d2.1⟩ (K + j₁ % K) (K + j₂ % K) (by omega) (by omega)
          (by dsimp [mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
        have hdiv_eq : j₁ / K = j₂ / K := congrArg Fin.val hs
        rw [← Nat.div_add_mod j₁ K, ← Nat.div_add_mod j₂ K, hdiv_eq]; omega)
  obtain ⟨pM12, hpM12_read, hpM12_dep, hpM12_len, hpM12_act⟩ :=
    emitMaskXIndexed_read W_c (mulQ (smallQuery 2) RK_c) m12W (fun _ => smallQuery 1) t (m := 2 * (R * K))
      (mp2Tmp12 R K scratchBase stride) (fun _ => true)
      (by rw [show W_c = constQ W_Q from rfl, constQ_eval, hW])
      (by simp [RK_c, R_c, K_c, mulQ_eval, constQ_eval, smallQuery_eval, hR, hK])
      (fun gQ i _ => by simp [m12W, RK_c, R_c, K_c, tmp1_c, tmp2_c, sBase_c, stride_c, work_c, W_add_c,
        chooseLtQ_eval, addQ_eval, mulQ_eval, subQ_eval, divQ_eval, modQ_eval,
        constQ_eval, smallQuery_eval, hR, hK, hS, hWadd, mp2Tmp12, mp2Tmp1, mp2Tmp2, mp2SBase, stride])
      (fun _ _ _ => smallQuery_eval 1 t _)
      (fun g hg => by
        unfold mp2Tmp12; split
        · rename_i hlt; have hdm := mp2_div_lt hlt; have := mp2_sBase_lt hSB ⟨g / K, hdm.1⟩; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega
        · rename_i hge; have hdm := mp2_div_lt (show g - R * K < R * K by omega); have := mp2_sBase_lt hSB ⟨(g - R * K) / K, hdm.1⟩; dsimp [mp2Tmp2, mp2SBase, stride] at *; omega)
      (fun j₁ j₂ h1 h2 heq => by
        unfold mp2Tmp12 at heq
        by_cases c1 : j₁ < R * K <;> by_cases c2 : j₂ < R * K <;> simp only [c1, c2, ite_true, ite_false] at heq
        · have d1 := mp2_div_lt c1; have d2 := mp2_div_lt c2
          have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨j₁ / K, d1.1⟩ ⟨j₂ / K, d2.1⟩ (j₁ % K) (j₂ % K) (by omega) (by omega)
            (by dsimp [mp2Tmp1, mp2SBase, stride] at heq ⊢; omega)
          have hdiv_eq : j₁ / K = j₂ / K := congrArg Fin.val hs
          rw [← Nat.div_add_mod j₁ K, ← Nat.div_add_mod j₂ K, hdiv_eq]; omega
        · have d1 := mp2_div_lt c1; have d2 := mp2_div_lt (show j₂ - R * K < R * K by omega)
          have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨j₁ / K, d1.1⟩ ⟨(j₂ - R * K) / K, d2.1⟩ (j₁ % K) (K + (j₂ - R * K) % K) (by omega) (by omega)
            (by dsimp [mp2Tmp1, mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
          omega
        · have d1 := mp2_div_lt (show j₁ - R * K < R * K by omega); have d2 := mp2_div_lt c2
          have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨(j₁ - R * K) / K, d1.1⟩ ⟨j₂ / K, d2.1⟩ (K + (j₁ - R * K) % K) (j₂ % K) (by omega) (by omega)
            (by dsimp [mp2Tmp1, mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
          omega
        · have d1 := mp2_div_lt (show j₁ - R * K < R * K by omega); have d2 := mp2_div_lt (show j₂ - R * K < R * K by omega)
          have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨(j₁ - R * K) / K, d1.1⟩ ⟨(j₂ - R * K) / K, d2.1⟩ (K + (j₁ - R * K) % K) (K + (j₂ - R * K) % K) (by omega) (by omega)
            (by dsimp [mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
          have hdiv_eq : (j₁ - R * K) / K = (j₂ - R * K) / K := congrArg Fin.val hs
          have hsub_eq : j₁ - R * K = j₂ - R * K := by
            rw [← Nat.div_add_mod (j₁ - R * K) K, ← Nat.div_add_mod (j₂ - R * K) K, hdiv_eq]; omega
          omega)
  obtain ⟨pSw, hpSw_read, hpSw_dep, hpSw_len, hpSw_act⟩ :=
    emitSwapBank_read W_c RK_c c2Tgt c1Tgt (fun _ => smallQuery 1) t (m := R * K)
      (fun g => tgtBase (g / K) + g % K) (fun g => mp2Tmp2 scratchBase stride K (g / K) (g % K)) (fun _ => true)
      (by rw [show W_c = constQ W_Q from rfl, constQ_eval, hW])
      (by simp [RK_c, R_c, K_c, mulQ_eval, constQ_eval, hR, hK])
      (fun gQ i hlt => by
        have hdm := mp2_div_lt hlt
        have hdiv_lt' : (divQ gQ K_c).eval t i < R := by simpa [K_c, divQ_eval, constQ_eval, hK] using hdm.1
        simp only [c2Tgt, addQ_eval, htQ (divQ gQ K_c) i hdiv_lt', K_c, divQ_eval, modQ_eval, constQ_eval, hK])
      (fun gQ i _ => by simp [c1Tgt, tmp2_c, sBase_c, stride_c, work_c, K_c, W_add_c,
        addQ_eval, mulQ_eval, subQ_eval, divQ_eval, modQ_eval, constQ_eval, smallQuery_eval,
        hK, hS, hWadd, mp2Tmp2, mp2SBase, stride])
      (fun _ _ _ => smallQuery_eval 1 t _)
      (fun g hg => by have hdm := mp2_div_lt hg; have := htB _ hdm.1; omega)
      (fun g hg => by have hdm := mp2_div_lt hg; have := mp2_sBase_lt hSB ⟨g / K, hdm.1⟩; dsimp [mp2Tmp2, mp2SBase, stride] at *; omega)
      (fun g hg => by have hdm := mp2_div_lt hg; have := htB _ hdm.1; dsimp [mp2Tmp2, mp2SBase]; omega)
      (fun j₁ j₂ h1 h2 hne => by
        have d1 := mp2_div_lt h1; have d2 := mp2_div_lt h2
        have ht1 := htB _ d1.1; have ht2 := htB _ d2.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq
          by_cases hsd : j₁ / K = j₂ / K
          · rw [hsd] at heq
            exact hne (by rw [← Nat.div_add_mod j₁ K, ← Nat.div_add_mod j₂ K, hsd]; omega)
          · exact (hsite_disj _ _ d1.1 d2.1 hsd _ d1.2 _ d2.2).2.2.2 heq
        · dsimp [mp2Tmp2, mp2SBase]; omega
        · dsimp [mp2Tmp2, mp2SBase]; omega
        · intro heq
          have ⟨hs, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) ⟨j₁ / K, d1.1⟩ ⟨j₂ / K, d2.1⟩ (K + j₁ % K) (K + j₂ % K) (by omega) (by omega)
            (by dsimp [mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
          have hdiv_eq : j₁ / K = j₂ / K := congrArg Fin.val hs
          exact hne (by rw [← Nat.div_add_mod j₁ K, ← Nat.div_add_mod j₂ K, hdiv_eq]; omega))
  let pR1 := repProgram (mp2E1 hdB htB hSB hdt_disj) (mp2_e1_disj hdB htB hSB hdt_disj hsite_disj) pAdd
  let pR2 := repProgram (mp2E2 hdB hSB) (mp2_e2_disj hdB hSB hsite_disj) pAdd
  let pSub := pM2 ++ (pR2 ++ pM12)
  let pA := pR1 ++ (pC1 ++ pR1)
  let pB := pSub ++ (pC2 ++ pSub)
  let p := pA ++ (pB ++ pSw)
  let tRep1 := replicateCircuit R_c addK W_c port1
  let tRep2 := replicateCircuit R_c addK W_c port2
  let tC1 := emitCNOTClock W_c RK_c c1Ctrl c1Tgt cAct
  let tC2 := emitCNOTClock W_c RK_c c1Ctrl c2Tgt cAct
  let tM2 := emitMaskXIndexed W_c RK_c c1Tgt (fun _ => smallQuery 1)
  let tM12 := emitMaskXIndexed W_c (mulQ (smallQuery 2) RK_c) m12W (fun _ => smallQuery 1)
  let tSub := serialGen tM2 (serialGen tRep2 tM12)
  let tA := serialGen tRep1 (serialGen tC1 tRep1)
  let tB := serialGen tSub (serialGen tC2 tSub)
  have hRead_pSub : read (tSub.output t).toList = some ⟨W, pSub⟩ :=
    serialGen_read _ _ t W _ _ hpM2_read (serialGen_read _ _ t W _ _ hRep2_read hpM12_read)
  have hRead_pA : read (tA.output t).toList = some ⟨W, pA⟩ :=
    serialGen_read _ _ t W _ _ hRep1_read (serialGen_read _ _ t W _ _ hpC1_read hRep1_read)
  have hRead_pB : read (tB.output t).toList = some ⟨W, pB⟩ :=
    serialGen_read _ _ t W _ _ hRead_pSub (serialGen_read _ _ t W _ _ hpC2_read hRead_pSub)
  have hRead_p : read ((emitInPlaceAddModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).toList =
      some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hRead_pA (serialGen_read _ _ t W _ _ hRead_pB hpSw_read)
  have hp_dep : depth p = 4 * depth pAdd + 21 := by
    simp only [p, pA, pB, pSub, depth, List.length_append]
    have dr1 : pR1.length = pAdd.length := repProgram_depth _ _ pAdd
    have dr2 : pR2.length = pAdd.length := repProgram_depth _ _ pAdd
    have dc1 : pC1.length = 1 := hpC1_dep
    have dc2 : pC2.length = 1 := hpC2_dep
    have dm2 : pM2.length = 4 := hpM2_dep
    have dm12 : pM12.length = 4 := hpM12_dep
    have dsw : pSw.length = 3 := hpSw_dep
    omega
  have hp_len : ((emitInPlaceAddModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).length ≤
      4 * (W + 2 + (R + 1) * ((addK.output t).length + 1) * (W + (addK.output t).length + 1)) +
      5 * (W + 4 + (R * K) * (2 * W + 8)) +
      16 * (W + 4 + (2 * R * K) * (W + 8)) := by
    have lsub1 : ((serialGen tRep2 tM12).output t).length ≤ (tRep2.output t).length + (tM12.output t).length :=
      serialGen_bits_length_le _ _ t _ _ hRep2_read hpM12_read
    have lsub : (tSub.output t).length ≤ (tM2.output t).length + ((tRep2.output t).length + (tM12.output t).length) :=
      (serialGen_bits_length_le _ _ t _ _ hpM2_read (serialGen_read _ _ t W _ _ hRep2_read hpM12_read)).trans
        (Nat.add_le_add_left lsub1 _)
    have lA1 : ((serialGen tC1 tRep1).output t).length ≤ (tC1.output t).length + (tRep1.output t).length :=
      serialGen_bits_length_le _ _ t _ _ hpC1_read hRep1_read
    have lA : (tA.output t).length ≤ (tRep1.output t).length + ((tC1.output t).length + (tRep1.output t).length) :=
      (serialGen_bits_length_le _ _ t _ _ hRep1_read (serialGen_read _ _ t W _ _ hpC1_read hRep1_read)).trans
        (Nat.add_le_add_left lA1 _)
    have lB1 : ((serialGen tC2 tSub).output t).length ≤ (tC2.output t).length + (tSub.output t).length :=
      serialGen_bits_length_le _ _ t _ _ hpC2_read hRead_pSub
    have lB : (tB.output t).length ≤ (tSub.output t).length + ((tC2.output t).length + (tSub.output t).length) :=
      (serialGen_bits_length_le _ _ t _ _ hRead_pSub (serialGen_read _ _ t W _ _ hpC2_read hRead_pSub)).trans
        (Nat.add_le_add_left lB1 _)
    have l2 : ((serialGen tB (emitSwapBank W_c RK_c c2Tgt c1Tgt (fun _ => smallQuery 1))).output t).length ≤
        (tB.output t).length + ((emitSwapBank W_c RK_c c2Tgt c1Tgt (fun _ => smallQuery 1)).output t).length :=
      serialGen_bits_length_le _ _ t _ _ hRead_pB hpSw_read
    have l1 : ((emitInPlaceAddModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).length ≤
        (tA.output t).length +
        ((tB.output t).length + ((emitSwapBank W_c RK_c c2Tgt c1Tgt (fun _ => smallQuery 1)).output t).length) :=
      (serialGen_bits_length_le _ _ t _ _ hRead_pA (serialGen_read _ _ t W _ _ hRead_pB hpSw_read)).trans
        (Nat.add_le_add_left l2 _)
    have hr1 : (tRep1.output t).length ≤ W + 2 + (R + 1) * ((addK.output t).length + 1) * (W + (addK.output t).length + 1) := hRep1_len
    have hr2 : (tRep2.output t).length ≤ W + 2 + (R + 1) * ((addK.output t).length + 1) * (W + (addK.output t).length + 1) := hRep2_len
    have hc1 : (tC1.output t).length ≤ W + 4 + (R * K) * (2 * W + 8) := hpC1_len
    have hc2 : (tC2.output t).length ≤ W + 4 + (R * K) * (2 * W + 8) := hpC2_len
    have hm2 : (tM2.output t).length ≤ 4 * (W + 4 + (R * K) * (W + 8)) := hpM2_len
    have hm12 : (tM12.output t).length ≤ 4 * (W + 4 + (2 * (R * K)) * (W + 8)) := hpM12_len
    have h2rk : 2 * (R * K) * (W + 8) = 2 * R * K * (W + 8) := by ring
    rw [h2rk] at hm12
    have hmle : R * K * (W + 8) ≤ 2 * R * K * (W + 8) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  refine ⟨p, hRead_p, hp_dep, hp_len, fun ψ hψ_clean => ?_⟩
  have hsBase_bounds (s : Fin R) :
      scratchBase ≤ mp2SBase scratchBase stride s.val ∧
      mp2SBase scratchBase stride s.val + stride ≤ scratchBase + R * stride ∧
      mp2SBase scratchBase stride s.val + stride ≤ W := by
    have h1 := mp2_sBase_lt hSB s; dsimp [mp2SBase, stride] at *; omega
  have hψ_tw : ∀ x : Fin W → Bool,
      ((∃ (s : Fin R) (b : Fin K), x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ = true) ∨
       (∃ (s : Fin R) (j : Fin (W_add - 3 * K)), x ⟨mp2Work scratchBase stride K s.val j.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase, stride] at *; omega⟩ = true)) →
      ψ x = 0 := by
    intro x h
    rcases h with ⟨s, b, hxt⟩ | ⟨s, j, hxt⟩
    · have ⟨hsb1, hsb2, hsbW⟩ := hsBase_bounds s
      exact hψ_clean x (Or.inl ⟨⟨mp2Tmp1 scratchBase stride s.val b.val, by dsimp [mp2Tmp1, stride] at *; omega⟩,
        by dsimp [mp2Tmp1, stride] at *; omega, by dsimp [mp2Tmp1, stride] at *; omega, hxt⟩)
    · have ⟨hsb1, hsb2, hsbW⟩ := hsBase_bounds s
      exact hψ_clean x (Or.inl ⟨⟨mp2Work scratchBase stride K s.val j.val, by dsimp [mp2Work, stride] at *; omega⟩,
        by dsimp [mp2Work, stride] at *; omega, by dsimp [mp2Work, stride] at *; omega, hxt⟩)
  have hψA_tw : ∀ x : Fin W → Bool,
      ((∃ (s : Fin R) (b : Fin K), x ⟨mp2Tmp1 scratchBase stride s.val b.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Tmp1, mp2SBase, stride] at *; omega⟩ = true) ∨
       (∃ (s : Fin R) (j : Fin (W_add - 3 * K)), x ⟨mp2Work scratchBase stride K s.val j.val, by have := mp2_sBase_lt hSB s; dsimp [mp2Work, mp2SBase, stride] at *; omega⟩ = true)) →
      (ψ ∘ mp2StageA (W_add := W_add) (scratchBase := scratchBase) dBase tgtBase kFn hdBW htBW) x = 0 := by
    intro x h
    rcases h with ⟨s, b, hxt⟩ | ⟨s, j, hxt⟩
    · have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧
          mp2Tmp2 scratchBase stride K s'.val b'.val = mp2Tmp1 scratchBase stride s.val b.val := by
        rintro ⟨s', b', _, heq⟩
        have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' s (K + b'.val) b.val (by omega) (by omega)
          (by dsimp [mp2Tmp1, mp2Tmp2, mp2SBase, stride] at heq ⊢; omega)
        omega
      exact hψ_tw _ (Or.inl ⟨s, b, by unfold mp2StageA; rw [dite_eq_right hno]; exact hxt⟩)
    · have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧
          mp2Tmp2 scratchBase stride K s'.val b'.val = mp2Work scratchBase stride K s.val j.val := by
        rintro ⟨s', b', _, heq⟩
        have ⟨_, ho⟩ := mp2_scratch_disj (K := K) (scratchBase := scratchBase) (W_add := W_add) s' s (K + b'.val) (2 * K + j.val) (by omega) (by omega)
          (by dsimp [mp2Tmp2, mp2Work, mp2SBase, stride] at heq ⊢; omega)
        omega
      exact hψ_tw _ (Or.inr ⟨s, j, by unfold mp2StageA; rw [dite_eq_right hno]; exact hxt⟩)
  simp only [p, run_append]
  rw [mp2_stageA_act fits3 pAdd pC1 dBase tgtBase kFn hdB htB hSB hdt_disj hsite_disj hAdd_act hpC1_act ψ hψ_tw]
  rw [mp2_stageB_act pSub pC2 dBase tgtBase kFn hdB htB hSB hdt_disj hsite_disj
    (fun η hη => mp2_sub_act fits3 pAdd pM2 pM12 dBase tgtBase hdB hSB hsite_disj hAdd_act hpM2_act hpM12_act η hη)
    hpC2_act _ hψA_tw]
  rw [mp2_swap_eq pSw dBase tgtBase htB hSB hsite_disj hpSw_act]
  exact mp2_stage_eval dBase tgtBase kFn hdB htB hSB hkB hdt_disj hsite_disj ψ hψ_clean

/-- Exact semantics of `emitInPlaceSubModPow2Bank` (`4 * depth pAdd + 29` clocks). -/
theorem emitInPlaceSubModPow2Bank_read (W_Q K_Q R_Q scratchBaseQ : Query) (addK : Transducer)
    (dBaseQ tgtBaseQ kQ : Query → Query) (t : Input)
    {W K R scratchBase W_add : ℕ} (fits3 : 3 * K ≤ W_add) (pAdd : Program (Fin W_add))
    (dBase tgtBase kFn : ℕ → ℕ)
    (hW : W_Q.eval t 0 = W) (hK : K_Q.eval t 0 = K) (hR : R_Q.eval t 0 = R)
    (hS : scratchBaseQ.eval t 0 = scratchBase)
    (hAdd_read : read (addK.output t).toList = some ⟨W_add, pAdd⟩)
    (hAdd_act : ∀ φ : Ket (Fin (3 * K)),
      run pAdd (cleanPrefix fits3 φ) = cleanPrefix fits3 (φ ∘ adderWord K))
    (hdQ : ∀ (sQ : Query) (i : ℕ), sQ.eval t i < R → (dBaseQ sQ).eval t i = dBase (sQ.eval t i))
    (htQ : ∀ (sQ : Query) (i : ℕ), sQ.eval t i < R → (tgtBaseQ sQ).eval t i = tgtBase (sQ.eval t i))
    (hkQ : ∀ (sQ : Query) (i : ℕ), sQ.eval t i < R → (kQ sQ).eval t i = kFn (sQ.eval t i))
    (hdB : ∀ s < R, dBase s + K ≤ scratchBase)
    (htB : ∀ s < R, tgtBase s + K ≤ scratchBase)
    (hSB : scratchBase + R * (2 * K + (W_add - 3 * K)) ≤ W)
    (hkB : ∀ s < R, kFn s < K)
    (hdt_disj : ∀ s < R, ∀ b₁ < K, ∀ b₂ < K, dBase s + b₁ ≠ tgtBase s + b₂)
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂) :
    let stride := 2 * K + (W_add - 3 * K)
    let hdBW : ∀ s < R, dBase s + K ≤ W := fun s hs => (hdB s hs).trans (by omega)
    let htBW : ∀ s < R, tgtBase s + K ≤ W := fun s hs => (htB s hs).trans (by omega)
    ∃ p : Program (Fin W),
      read ((emitInPlaceSubModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).toList =
        some ⟨W, p⟩ ∧
      depth p = 4 * depth pAdd + 29 ∧
      ((emitInPlaceSubModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).length ≤
        4 * (W + 2 + (R + 1) * ((addK.output t).length + 1) * (W + (addK.output t).length + 1)) +
        5 * (W + 4 + (R * K) * (2 * W + 8)) +
        24 * (W + 4 + (2 * R * K) * (W + 8)) ∧
      ∀ ψ : Ket (Fin W),
        (∀ x : Fin W → Bool,
          ((∃ q : Fin W, scratchBase ≤ q.val ∧ q.val < scratchBase + R * stride ∧ x q = true) ∨
           (∃ (s : Fin R) (b : Fin K), kFn s.val < b.val ∧ x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ = true)) →
          ψ x = 0) →
        run p ψ = ψ ∘ modPow2BankSubInv dBase tgtBase kFn hdBW htBW hkB := by
  intro stride hdBW htBW
  let W_c := constQ W_Q
  let K_c := constQ K_Q
  let R_c := constQ R_Q
  let mW (g : Query) : Query := addQ (tgtBaseQ (divQ g K_c)) (modQ g K_c)
  let mAct (g : Query) : Query := chooseLtQ (kQ (divQ g K_c)) (modQ g K_c) (smallQuery 0) (smallQuery 1)
  obtain ⟨pM, hpM_read, hpM_dep, hpM_len, hpM_act⟩ :=
    emitMaskXIndexed_read W_c (mulQ R_c K_c) mW mAct
      t (m := R * K) (fun g => tgtBase (g / K) + g % K) (fun g => decide (g % K ≤ kFn (g / K)))
      (by rw [show W_c = constQ W_Q from rfl, constQ_eval, hW])
      (by simp [R_c, K_c, mulQ_eval, constQ_eval, hR, hK])
      (fun gQ i hlt => by
        have hdm := mp2_div_lt hlt
        have hdiv_lt' : (divQ gQ K_c).eval t i < R := by simpa [K_c, divQ_eval, constQ_eval, hK] using hdm.1
        simp only [mW, addQ_eval, htQ (divQ gQ K_c) i hdiv_lt', K_c, divQ_eval, modQ_eval, constQ_eval, hK])
      (fun gQ i hlt => by
        have hdm := mp2_div_lt hlt
        have hdiv_lt' : (divQ gQ K_c).eval t i < R := by simpa [K_c, divQ_eval, constQ_eval, hK] using hdm.1
        simp only [mAct, chooseLtQ_eval, hkQ (divQ gQ K_c) i hdiv_lt', K_c, divQ_eval, modQ_eval,
          constQ_eval, smallQuery_eval, hK]
        split <;> [simp [show ¬ (gQ.eval t i % K ≤ kFn (gQ.eval t i / K)) by omega];
          simp [show gQ.eval t i % K ≤ kFn (gQ.eval t i / K) by omega]])
      (fun g hg => by have hdm := mp2_div_lt hg; have := htBW _ hdm.1; omega)
      (fun j₁ j₂ h1 h2 heq => by
        have d1 := mp2_div_lt h1; have d2 := mp2_div_lt h2
        have ⟨hs, hb⟩ := mp2_tgt_uniq hsite_disj (s₁ := ⟨j₁ / K, d1.1⟩) (s₂ := ⟨j₂ / K, d2.1⟩)
          (b₁ := ⟨j₁ % K, d1.2⟩) (b₂ := ⟨j₂ % K, d2.2⟩) heq
        have hd : j₁ / K = j₂ / K := congrArg Fin.val hs
        have hm : j₁ % K = j₂ % K := congrArg Fin.val hb
        rw [← Nat.div_add_mod j₁ K, ← Nat.div_add_mod j₂ K, hd, hm])
  obtain ⟨pAddB, hpAddB_read, hpAddB_dep, hpAddB_len, hpAddB_act⟩ :=
    emitInPlaceAddModPow2Bank_read W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ t
      fits3 pAdd dBase tgtBase kFn hW hK hR hS hAdd_read hAdd_act hdQ htQ hkQ hdB htB hSB hkB hdt_disj hsite_disj
  let p := pM ++ (pAddB ++ pM)
  have hp_read : read ((emitInPlaceSubModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).toList =
      some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hpM_read (serialGen_read _ _ t W _ _ hpAddB_read hpM_read)
  have hp_dep : depth p = 4 * depth pAdd + 29 := by
    simp only [p, depth, List.length_append]
    have d1 : pM.length = 4 := hpM_dep
    have d2 : pAddB.length = 4 * pAdd.length + 21 := hpAddB_dep
    omega
  have hp_len : ((emitInPlaceSubModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).length ≤
      4 * (W + 2 + (R + 1) * ((addK.output t).length + 1) * (W + (addK.output t).length + 1)) +
      5 * (W + 4 + (R * K) * (2 * W + 8)) +
      24 * (W + 4 + (2 * R * K) * (W + 8)) := by
    have l1 := serialGen_bits_length_le _ _ t _ _ hpAddB_read hpM_read
    have l2 := serialGen_bits_length_le _ _ t _ _ hpM_read (serialGen_read _ _ t W _ _ hpAddB_read hpM_read)
    have l3 : ((emitInPlaceSubModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).length ≤
        ((emitMaskXIndexed W_c (mulQ R_c K_c) mW mAct).output t).length +
        (((emitInPlaceAddModPow2Bank W_Q K_Q R_Q scratchBaseQ addK dBaseQ tgtBaseQ kQ).output t).length +
         ((emitMaskXIndexed W_c (mulQ R_c K_c) mW mAct).output t).length) :=
      l2.trans (Nat.add_le_add_left l1 _)
    have hmle : R * K * (W + 8) ≤ 2 * R * K * (W + 8) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  refine ⟨p, hp_read, hp_dep, hp_len, fun ψ hψ_clean => ?_⟩
  let fM (x : Fin W → Bool) : Fin W → Bool := fun q =>
    if ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val then !(x q) else x q
  have hpM_eq (ξ : Ket (Fin W)) : run pM ξ = ξ ∘ fM := by
    rw [hpM_act]
    funext x
    exact congrArg ξ (funext fun q => by
      have hiff : (∃ j : Fin (R * K), decide (j.val % K ≤ kFn (j.val / K)) = true ∧ tgtBase (j.val / K) + j.val % K = q.val) ↔
          (∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val) := by
        constructor
        · rintro ⟨g, hdec, heq⟩; have dg := mp2_div_lt g.isLt
          exact ⟨⟨g.val / K, dg.1⟩, ⟨g.val % K, dg.2⟩, of_decide_eq_true hdec, heq⟩
        · rintro ⟨s, b, hbk, heq⟩
          have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := b.isLt; omega)
          have hg_lt : s.val * K + b.val < R * K :=
            calc s.val * K + b.val < s.val * K + K := Nat.add_lt_add_left b.isLt _
              _ = (s.val + 1) * K := by ring
              _ ≤ R * K := Nat.mul_le_mul_right K s.isLt
          have hdiv_g : (s.val * K + b.val) / K = s.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
          have hmod_g : (s.val * K + b.val) % K = b.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
          exact ⟨⟨s.val * K + b.val, hg_lt⟩, by simp [hdiv_g, hmod_g, hbk], by simpa [hdiv_g, hmod_g] using heq⟩
      dsimp [fM]
      by_cases h : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hg => h (hiff.mp hg)), ite_eq_right h])
  have hclean_M : ∀ x : Fin W → Bool,
      ((∃ q : Fin W, scratchBase ≤ q.val ∧ q.val < scratchBase + R * stride ∧ x q = true) ∨
       (∃ (s : Fin R) (b : Fin K), kFn s.val < b.val ∧ x ⟨tgtBase s.val + b.val, by have := htBW s.val s.isLt; omega⟩ = true)) →
      (ψ ∘ fM) x = 0 := by
    intro x h
    rcases h with ⟨q, hq1, hq2, hxq⟩ | ⟨s, b, hbk, hxq⟩
    · have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val := by
        rintro ⟨s', b', _, heq⟩; have := htB s'.val s'.isLt; omega
      exact hψ_clean (fM x) (Or.inl ⟨q, hq1, hq2, by dsimp [fM]; rw [ite_eq_right hno]; exact hxq⟩)
    · have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = tgtBase s.val + b.val := by
        rintro ⟨s', b', hle, heq⟩; have ⟨hs, hb⟩ := mp2_tgt_uniq hsite_disj heq; subst s' b'; omega
      exact hψ_clean (fM x) (Or.inr ⟨s, b, hbk, by dsimp [fM]; rw [ite_eq_right hno]; exact hxq⟩)
  simp only [p, run_append]
  rw [hpM_eq ψ, hpAddB_act (ψ ∘ fM) hclean_M, hpM_eq]
  funext x; dsimp only [Function.comp_apply]
  exact congrArg ψ (funext fun q => by
    by_cases hT : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val
    · obtain ⟨s, b, hbk, hqT⟩ := hT
      have hex : ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val := ⟨s, b, hbk, hqT⟩
      change fM (modPow2BankAddInv dBase tgtBase kFn hdBW htBW hkB (fM x)) q =
        modPow2BankSubInv dBase tgtBase kFn hdBW htBW hkB x q
      dsimp only [fM]
      rw [ite_eq_left hex,
        modPow2BankAddInv_at dBase tgtBase kFn hdBW htBW hkB (mp2_tgt_uniq hsite_disj) _ s b hbk q hqT,
        modPow2BankSubInv_at dBase tgtBase kFn hdBW htBW hkB (mp2_tgt_uniq hsite_disj) x s b hbk q hqT]
      let ks := kFn s.val
      have hks1 : ks + 1 ≤ K := hkB s.val s.isLt
      let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s.val + j.val, by have := htBW s.val s.isLt; omega⟩
      let dW : Fin (ks + 1) → Bool := fun j => x ⟨dBase s.val + j.val, by have := hdBW s.val s.isLt; omega⟩
      have ht_flip : (fun j : Fin (ks + 1) =>
          (if ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = tgtBase s.val + j.val
           then !(x ⟨tgtBase s.val + j.val, by have := htBW s.val s.isLt; omega⟩)
           else x ⟨tgtBase s.val + j.val, by have := htBW s.val s.isLt; omega⟩)) = fun j => !(tW j) := by
        funext j
        exact ite_eq_left ⟨s, ⟨j.val, j.isLt.trans_le hks1⟩, Nat.lt_succ_iff.mp j.isLt, rfl⟩
      have hd_unch : (fun j : Fin (ks + 1) =>
          (if ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = dBase s.val + j.val
           then !(x ⟨dBase s.val + j.val, by have := hdBW s.val s.isLt; omega⟩)
           else x ⟨dBase s.val + j.val, by have := hdBW s.val s.isLt; omega⟩)) = dW := by
        funext j
        have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = dBase s.val + j.val := by
          rintro ⟨s', b', _, heq⟩
          by_cases hs : s' = s
          · subst s'; exact hdt_disj s.val s.isLt j.val (j.isLt.trans_le hks1) b'.val b'.isLt heq.symm
          · exact (hsite_disj s'.val s.val s'.isLt s.isLt (fun e => hs (Fin.ext e)) b'.val b'.isLt j.val (j.isLt.trans_le hks1)).2.2.1 heq
        exact ite_eq_right hno
      dsimp only [Fin.val_mk]
      rw [ht_flip, hd_unch]
      rw [← zmod_sub_testBit_complement (fun j => !(tW j)) dW ⟨b.val, by omega⟩, Bool.not_not]
      have hnot2 : (fun i : Fin (ks + 1) => !(!(tW i))) = tW := funext fun i => Bool.not_not (tW i)
      rw [hnot2]
    · dsimp [fM, modPow2BankAddInv, modPow2BankSubInv]
      rw [ite_eq_right hT, dite_eq_right hT, dite_eq_right hT, ite_eq_right hT])

end DepthReduction.Uniform.ArithmeticUniform
