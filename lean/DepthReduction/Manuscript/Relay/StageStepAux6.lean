module

public import DepthReduction.Manuscript.Relay.StageStepAux5

/-! # Gate teleportation and `T`-teleports of one stage

For a stage `j < d` of the relayed seed pass (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`)): the Bell connections of stage `j`
contract the live register with the Choi state of `C_{j+1}`
(`lem:gate-teleport`: `choi_contract`, `bell_pauli`, `pauli_product`,
`Spread.transport`), and, for every rotated qubit, the output half of the Choi
state with the input half of its `T`-Choi state (the sum over the Bell values
collapses onto `A₀ ⊕ tIn`, `tChoi_amp`). The result (`bell_closed`) is the
state `P_{M(b ⊕ f_j)} C_{j+1} ρ` read on the output halves, with the
`T`-teleported qubits read on `A₀ ⊕ tIn`, times the rotation `σ` and a
record-dependent coefficient.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget
open Seed.Native (Word bellBits character bellInput)

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

section Bell

variable (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth)

/-- The `X` records of the connections (on `choiIn`). -/
def muJ (u : Glob S → Bool) : Word N := fun q => u (gChoiIn S j q)

/-- The `Z` records of the connections (on the live wires). -/
def nuJ (u : Glob S → Bool) : Word N := fun q => u (entry S j q)

/-- The frame of the shifted input of `C_{j+1}`: the Bell records and `f_j`. -/
def vJ (u : Glob S → Bool) : Seed.PauliBits N :=
  fun i => xor (bellBits (muJ S j u) (nuJ S j u) i) (frameAt S j u i)

/-- The phase of `C_{j+1} P_v = η · P_{M v} C_{j+1}` (`Spread.transport`). -/
def etaJ (v : Seed.PauliBits N) : ℂ :=
  (Seed.Native.Spread.transport (S.cliff j) (S.cliff_ok j) v).choose

theorem etaJ_spec (v : Seed.PauliBits N) (ψ : Ket (Fin N)) :
    run (S.cliff j) (Seed.pauliAct v ψ) =
      etaJ S j v • Seed.pauliAct (Seed.rowBits (Seed.Native.Spread.transfers (S.cliff j)) v)
        (run (S.cliff j) ψ) :=
  (Seed.Native.Spread.transport (S.cliff j) (S.cliff_ok j) v).choose_spec.2 ψ

/-- `A₀` of the site of a rotated qubit. -/
abbrev a0 (r : Rot S j) : Glob S := vG S (site S r) (0, .A)

/-- The value of the `T`-teleported qubit `r` before the teleport correction:
`A₀ ⊕ tIn`. -/
def cJ (u : Glob S → Bool) (r : Rot S j) : Bool := xor (u (a0 S j r)) (u (gTIn S (site S r)))

/-- The output configuration of `C_{j+1}`: `A₀ ⊕ tIn` for the rotated qubits,
the output half of the Choi state for the others. -/
def oJ (u : Glob S → Bool) (q : Fin N) : Bool :=
  if h : rot S j q ≠ .identity then cJ S j u ⟨q, h⟩ else u (gChoiOut S j q)

/-- The other gadget vertices of site `r` are clean. -/
def CleanR (u : Glob S → Bool) (r : Rot S j) : Prop :=
  ∀ p, p ≠ (0, .A) → u (vG S (site S r) p) = false

open Classical in
/-- The factor of a `T`-teleported qubit. -/
def Tg (u : Glob S → Bool) (r : Rot S j) : ℂ :=
  Slots.scale * Slots.scale * (if CleanR S j u r then 1 else 0) *
    Seed.rotWeight (siteRotation S (site S r)) (u (a0 S j r)) *
    Slots.phase (u (gChoiOut S j r.1) && cJ S j u r)

open Classical in
/-- The coefficient after the Bell connections of stage `j`. -/
def KB (γ : (Glob S → Bool) → ℂ) (u : Glob S → Bool) : ℂ :=
  γ u * choiPhase S j * (if ∀ a, u (gChoi S j (.inr a)) = false then 1 else 0) * Slots.scale ^ N *
    (∏ _i : Seed.Coord N, Slots.scale) *
    (if (∀ i, u (gSource S j i) = false) ∧ ∀ e, u (gPort S j e) = false then 1 else 0) *
    pendingAmp S (nxt S j hj) u *
    (∏ _q : Fin N, Slots.scale) * character (muJ S j u) (nuJ S j u) *
    (∏ i, Slots.phase (frameAt S j u (i, .Z) && bellBits (muJ S j u) (nuJ S j u) (i, .X))) *
    etaJ S j (vJ S j u)

/-! ## The wires of the Bell connections -/

theorem bell_range {v : Glob S} (h : v ∈ Set.range (bellEmb S j)) :
    (∃ q, v = entry S j q) ∨ (∃ q, v = gChoiIn S j q) ∨ (∃ r : Rot S j, v = gChoiOut S j r.1) ∨
      ∃ r : Rot S j, v = gTIn S (site S r) := by
  obtain ⟨⟨q | r, b⟩, rfl⟩ := h <;> cases b
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr (Or.inl ⟨q, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))

theorem not_bell {v : Glob S} (h1 : ∀ q, v ≠ entry S j q) (h2 : ∀ q, v ≠ gChoiIn S j q)
    (h3 : ∀ r : Rot S j, v ≠ gChoiOut S j r.1) (h4 : ∀ r : Rot S j, v ≠ gTIn S (site S r)) :
    v ∉ Set.range (bellEmb S j) := by
  intro h
  rcases bell_range S j h with ⟨q, e⟩ | ⟨q, e⟩ | ⟨r, e⟩ | ⟨r, e⟩
  · exact h1 q e
  · exact h2 q e
  · exact h3 r e
  · exact h4 r e

theorem pending_nxt_not_bell {v : Glob S} (hv : Pending S (nxt S j hj) v) :
    v ∉ Set.range (bellEmb S j) := by
  intro h
  obtain ⟨k, hk, hle⟩ := hv
  simp only [nxt] at hle
  rcases bell_range S j h with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rcases stageOf_entry S j q with e | ⟨e, -⟩ <;> rw [e] at hk <;> cases hk; omega
  · cases hk; omega
  · cases hk; omega
  · change some (site S r).1.val = some k at hk
    cases hk; simp at hle

theorem vG_not_bell (r : Rot S j) (p : Fin 5 × Rail) :
    vG S (site S r) p ∉ Set.range (bellEmb S j) := by
  rintro ⟨⟨pr, b⟩, h⟩
  exact vG_ne_bitWire S j (site S r) (site_fst S r) (pairBit S pr b) p h.symm

/-- The configuration before the Bell connections of stage `j`. -/
theorem bellSet_vals (u : Glob S → Bool) (z' : Fin N → Bool) (zt : Rot S j → Bool) :
    let z := (Equiv.sumArrowEquivProdArrow (Fin N) (Rot S j) Bool).symm (z', zt)
    let w := bellSet (bellEmb S j) Finset.univ.toList z u
    (∀ q, w (entry S j q) = z' q) ∧
    (∀ q, w (gChoiIn S j q) = xor (z' q) (u (gChoiIn S j q))) ∧
    (∀ r : Rot S j, w (gChoiOut S j r.1) = zt r) ∧
    (∀ r : Rot S j, w (gTIn S (site S r)) = xor (zt r) (u (gTIn S (site S r)))) ∧
    (∀ v, v ∉ Set.range (bellEmb S j) → w v = u v) := by
  intro z w
  have hL : ∀ p, p ∈ (Finset.univ.toList : List (BellPair S j)) := fun p => by simp
  refine ⟨fun q => ?_, fun q => ?_, fun r => ?_, fun r => ?_, fun v hv => bellSet_off _ _ _ _ hv⟩
  · have := bellSet_place (bellEmb S j) Finset.univ.toList z u ⟨.inl q, false⟩
    simp only [hL, ite_true, Bool.false_eq_true, ite_false] at this
    exact this
  · have := bellSet_place (bellEmb S j) Finset.univ.toList z u ⟨.inl q, true⟩
    simp only [hL, ite_true] at this
    exact this
  · have := bellSet_place (bellEmb S j) Finset.univ.toList z u ⟨.inr r, false⟩
    simp only [hL, ite_true, Bool.false_eq_true, ite_false] at this
    exact this
  · have := bellSet_place (bellEmb S j) Finset.univ.toList z u ⟨.inr r, true⟩
    simp only [hL, ite_true] at this
    exact this

open Classical in
/-- The `T`-Choi factor of site `r` after undoing its teleport with value `b`. -/
def TCv (u : Glob S → Bool) (r : Rot S j) (b : Bool) : ℂ :=
  if xor b (u (gTIn S (site S r))) = u (a0 S j r) ∧ CleanR S j u r then
    Slots.scale * Seed.rotWeight (siteRotation S (site S r)) (u (a0 S j r)) else 0

/-- The output configuration of `C_{j+1}` for the Bell values `zt` of the
`T`-teleports. -/
def oZ (u : Glob S → Bool) (zt : Rot S j → Bool) (q : Fin N) : Bool :=
  if h : rot S j q ≠ .identity then zt ⟨q, h⟩ else u (gChoiOut S j q)

open Classical in
/-- The coefficient of one Bell branch that does not depend on the Bell values. -/
def Cst (γ : (Glob S → Bool) → ℂ) (u : Glob S → Bool) : ℂ :=
  γ u * choiPhase S j * (if ∀ a, u (gChoi S j (.inr a)) = false then 1 else 0) * Slots.scale ^ N *
    (∏ _i : Seed.Coord N, Slots.scale) *
    (if (∀ i, u (gSource S j i) = false) ∧ ∀ e, u (gPort S j e) = false then 1 else 0) *
    pendingAmp S (nxt S j hj) u * (∏ _q : Fin N, Slots.scale)

theorem rot_site (r : Rot S j) : siteRotation S (site S r) ≠ .identity := by
  unfold siteRotation
  rw [← rot_fin]; exact r.2

/-- One branch of the Bell connections of stage `j`. -/
theorem bell_term {γ : (Glob S → Bool) → ℂ}
    (hγ : ∀ x x', (∀ w, Processed S j w → x w = x' w) → γ x = γ x') (ρ : Ket (Fin N))
    (u : Glob S → Bool) (z' : Fin N → Bool) (zt : Rot S j → Bool) :
    (∏ p, Slots.scale * Slots.phase (u (bellEmb S j ⟨p, false⟩) &&
        (Equiv.sumArrowEquivProdArrow (Fin N) (Rot S j) Bool).symm (z', zt) p)) *
      phi0 S j hj γ ρ (bellSet (bellEmb S j) Finset.univ.toList
        ((Equiv.sumArrowEquivProdArrow (Fin N) (Rot S j) Bool).symm (z', zt)) u) =
    Cst S j hj γ u * (∏ r : Rot S j, Slots.scale *
        Slots.phase (u (gChoiOut S j r.1) && zt r) * TCv S j u r (zt r)) *
      (Seed.pauliAct (frameAt S j u) ρ z' * character z' (nuJ S j u) *
        run (S.cliff j) (NativeBank.basis (fun i => xor (z' i) (muJ S j u i))) (oZ S j u zt)) := by
  classical
  obtain ⟨k1, k2, k3, k4, k5⟩ := bellSet_vals S j u z' zt
  set w := bellSet (bellEmb S j) Finset.univ.toList
    ((Equiv.sumArrowEquivProdArrow (Fin N) (Rot S j) Bool).symm (z', zt)) u
  have hP : ∀ v, Processed S j v → w v = u v := fun v hv => k5 v (processed_not_bell S j hv)
  have e1 : (fun q => w (entry S j q)) = z' := funext k1
  have e2 : (fun q => w (gChoi S j (.inl (.inl q)))) = fun i => xor (z' i) (muJ S j u i) :=
    funext fun q => k2 q
  have e3 : (fun q => w (gChoi S j (.inl (.inr q)))) = oZ S j u zt := by
    funext q
    unfold oZ
    split_ifs with hq
    · exact k3 ⟨q, hq⟩
    · apply k5
      refine not_bell S j (fun q' h => entry_ne_choi S j q' _ h.symm) (fun q' => by
        simp [gChoi, gChoiIn, sChoi, sChoiIn, siteToGlob]) (fun r h => ?_) (fun r => by
        simp [gChoi, gTIn, sChoi, sTIn, siteToGlob])
      simp only [gChoi, gChoiOut, sChoi, sChoiOut, siteToGlob, Function.Embedding.coeFn_mk,
        Sum.elim_inr, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
      exact hq (h ▸ r.2)
  have e4 : ∀ a, w (gChoi S j (.inr a)) = u (gChoi S j (.inr a)) := fun a =>
    k5 _ (not_bell S j (fun q' h => entry_ne_choi S j q' _ h.symm)
      (fun q' => by simp [gChoi, gChoiIn, sChoi, sChoiIn, siteToGlob])
      (fun r => by simp [gChoi, gChoiOut, sChoi, sChoiOut, siteToGlob])
      (fun r => by simp [gChoi, gTIn, sChoi, sTIn, siteToGlob]))
  have e5 : ∀ i, w (gSource S j i) = u (gSource S j i) := fun i =>
    k5 _ (by rintro ⟨⟨p, b⟩, h⟩; exact bitWire_ne_source S j _ j i h)
  have e6 : ∀ e, w (gPort S j e) = u (gPort S j e) := fun e =>
    k5 _ (by rintro ⟨⟨p, b⟩, h⟩; exact bitWire_ne_port S j _ j e h)
  have e7 : pendingAmp S (nxt S j hj) w = pendingAmp S (nxt S j hj) u :=
    pendingAmp_congr S _ fun v hv => k5 v (pending_nxt_not_bell S j hj hv)
  have e8 : ∀ r : Rot S j, w ∘ eG S (site S r) =
      Function.update (u ∘ eG S (site S r)) none (xor (zt r) (u (gTIn S (site S r)))) := by
    intro r
    funext a
    rcases a with _ | p
    · simp only [Function.comp_apply, Function.update_self]
      exact k4 r
    · simp only [Function.comp_apply, Function.update_of_ne (show (some p : GW) ≠ none by simp)]
      exact k5 _ (vG_not_bell S j r p)
  have e9 : ∀ r : Rot S j, run (tChoiProg (siteRotation S (site S r)))
      (NativeBank.basis fun _ => false) (w ∘ eG S (site S r)) = TCv S j u r (zt r) := by
    intro r
    rw [e8, tChoi_amp _ (rot_site S j r)]
    simp only [Function.update_self, TCv, CleanR]
    rw [Function.update_of_ne (show (some ((0 : Fin 5), Rail.A) : GW) ≠ none by simp)]
    congr 1
  have e10 : (∏ p, Slots.scale * Slots.phase (u (bellEmb S j ⟨p, false⟩) &&
      (Equiv.sumArrowEquivProdArrow (Fin N) (Rot S j) Bool).symm (z', zt) p)) =
      ((∏ _q : Fin N, Slots.scale) * character z' (nuJ S j u)) *
        ∏ r : Rot S j, Slots.scale * Slots.phase (u (gChoiOut S j r.1) && zt r) := by
    rw [Fintype.prod_sum_type]
    congr 1
    · simp only [character, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl]
      rw [Bool.and_comm]
      rfl
  unfold phi0 Rst
  rw [hγ w u hP, frameAt_congr S j w u hP, e7, choi_amp, e1, e2, e3, e10]
  simp only [e4, e5, e6, e9]
  unfold Cst
  simp only [Finset.prod_mul_distrib]
  rw [ite_one_mul' (Slots.scale ^ N * _)]
  ring

theorem TCv_ne (u : Glob S → Bool) (r : Rot S j) (b : Bool) (hb : b ≠ cJ S j u r) :
    TCv S j u r b = 0 := by
  classical
  unfold TCv
  rw [if_neg]
  rintro ⟨h, -⟩
  apply hb
  unfold cJ
  rw [← h]
  cases b <;> cases u (gTIn S (site S r)) <;> rfl

theorem TCv_cJ (u : Glob S → Bool) (r : Rot S j) :
    Slots.scale * Slots.phase (u (gChoiOut S j r.1) && cJ S j u r) * TCv S j u r (cJ S j u r) =
      Tg S j u r := by
  classical
  unfold TCv Tg
  have h : xor (cJ S j u r) (u (gTIn S (site S r))) = u (a0 S j r) := by
    unfold cJ; cases u (a0 S j r) <;> cases u (gTIn S (site S r)) <;> rfl
  by_cases hc : CleanR S j u r
  · rw [if_pos ⟨h, hc⟩, if_pos hc]; ring
  · rw [if_neg (fun h' => hc h'.2), if_neg hc]; ring

theorem oZ_cJ (u : Glob S → Bool) : oZ S j u (cJ S j u) = oJ S j u := rfl

/-- P3 (a): the Bell connections of stage `j` on the state with bare `T`-Choi
states (`lem:gate-teleport` and the `T`-teleports). -/
theorem bell_closed {γ : (Glob S → Bool) → ℂ}
    (hγ : ∀ x x', (∀ w, Processed S j w → x w = x' w) → γ x = γ x') (ρ : Ket (Fin N))
    (u : Glob S → Bool) :
    run (bellStage S j) (phi0 S j hj γ ρ) u =
      Cst S j hj γ u * (∏ r : Rot S j, Tg S j u r) * character (muJ S j u) (nuJ S j u) *
        (∏ i, Slots.phase (frameAt S j u (i, .Z) && bellBits (muJ S j u) (nuJ S j u) (i, .X))) *
        etaJ S j (vJ S j u) *
        Seed.pauliAct (Seed.rowBits (Seed.Native.Spread.transfers (S.cliff j)) (vJ S j u))
          (run (S.cliff j) ρ) (oJ S j u) := by
  classical
  rw [bellStage_apply, ← (Equiv.sumArrowEquivProdArrow (Fin N) (Rot S j) Bool).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [bell_term S j hj hγ ρ u]
  rw [Finset.sum_comm]
  have hpull : ∀ zt : Rot S j → Bool, (∑ z' : Fin N → Bool, Cst S j hj γ u *
      (∏ r : Rot S j, Slots.scale * Slots.phase (u (gChoiOut S j r.1) && zt r) * TCv S j u r (zt r)) *
      (Seed.pauliAct (frameAt S j u) ρ z' * character z' (nuJ S j u) *
        run (S.cliff j) (NativeBank.basis (fun i => xor (z' i) (muJ S j u i))) (oZ S j u zt))) =
      Cst S j hj γ u *
        (∏ r : Rot S j, Slots.scale * Slots.phase (u (gChoiOut S j r.1) && zt r) * TCv S j u r (zt r)) *
        run (S.cliff j) (bellInput (muJ S j u) (nuJ S j u) (Seed.pauliAct (frameAt S j u) ρ))
          (oZ S j u zt) := by
    intro zt
    rw [← Finset.mul_sum, choi_contract]
  simp only [hpull]
  rw [Finset.sum_eq_single (cJ S j u)]
  · rw [oZ_cJ]
    simp only [TCv_cJ]
    rw [Seed.Native.bell_pauli, run_smul, Seed.pauli_product, run_smul, etaJ_spec]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show vJ S j u = fun i => xor (bellBits (muJ S j u) (nuJ S j u) i) (frameAt S j u i) from rfl]
    ring
  · intro zt _ hne
    obtain ⟨r, hr⟩ : ∃ r, zt r ≠ cJ S j u r := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by rw [TCv_ne S j u r _ hr, mul_zero])]
    ring
  · intro h; exact absurd (Finset.mem_univ _) h

end Bell

end DepthReduction.Manuscript.Relay

end
