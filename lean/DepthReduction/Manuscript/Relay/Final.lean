module

public import DepthReduction.Manuscript.Relay.StageAux3

/-! # The last stage of the relayed seed pass (P4)

The last stage of the relayed seed pass (`lem:relayed`, `construction.tex`,
`sec:compose`, `sec:relay`):
gate teleportation through the Choi state of `C_{d+1}`, the native shift
`s_{d+1} = M_{d+1} b^{conn}_d` (`rem:fanout-parity`), the write-only block
`D_{d+1}` with its readout `H_{Y_{d+1}}`, then `C_out`, which removes the
final frame `v_{d+1}` (`pauli_product`), and the output swap. The result is
`U|ψ⟩` on the data wires next to a state `η` independent of `ψ`.

* `final_bell`: the Bell connections into `Choi(C_{d+1})` contract the
  incoming state `P_{f_d} T_d C_d ⋯ ψ` (`choi_contract`, `bell_pauli`,
  `pauli_product`, `Spread.transport`);
* `final_pre`: after the native shift and `H_{Y_{d+1}} D_{d+1}`
  (`Seed.bank_write`), the output half of the Choi state holds
  `P_{t_{d+1}} C_{d+1} T_d ⋯ ψ`, with a coefficient that does not read it;
* `final_step`: `C_out` and the swap.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank Seed.Native

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

/-! ## The last stage has no rotations -/

/-- The last stage `d` (`C_{d+1}` and the write-only block). -/
abbrev lastSt : Fin (S.tDepth + 1) := Fin.last S.tDepth

instance rot_last_isEmpty : IsEmpty (Rot S (lastSt S).val) :=
  ⟨fun q => q.2 (rot_last S q.1)⟩

theorem stageRows_last (i : Seed.Coord N) :
    stageRows S (lastSt S) i = (Spread.transfers (S.cliff (lastSt S)) i).map Sum.inl := by
  unfold stageRows
  have : ¬ rot S (lastSt S).val i.1 ≠ .identity := fun h => h (rot_last S i.1)
  rw [dif_neg this, List.append_nil]

/-! ## Wires of a stage -/

/-- Every Bell record wire of stage `j` is a live wire entering stage `j` or a
resource of stage `j`. -/
theorem bitWire_entry_or_pending (j : Fin (S.tDepth + 1)) (b : StageBit S j) :
    (∃ q, bitWire S j b = entry S j q) ∨ Pending S j (bitWire S j b) := by
  rcases b with ⟨q, _ | _⟩ | ⟨q, _ | _⟩
  · exact Or.inr ⟨j, rfl, le_rfl⟩
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr ⟨j, rfl, le_rfl⟩
  · exact Or.inr ⟨j, rfl, le_rfl⟩

theorem processed_not_bell (j : Fin (S.tDepth + 1)) {w : Glob S} (hw : Processed S j w) :
    w ∉ Set.range (bellEmb S j) := by
  rintro ⟨⟨p, b⟩, rfl⟩
  rcases bitWire_entry_or_pending S j (pairBit S p b) with ⟨q, hq⟩ | hp
  · exact hw.2 q hq
  · exact hw.1 hp

theorem entry_ne_inl (j : Fin (S.tDepth + 1)) (q : Fin N) (c : ChainWire S) :
    entry S j q ≠ .inl c := by
  unfold entry
  split_ifs <;> simp [gData, gCol4, sCol4, gChoiOut, sChoiOut, sChoi, siteToGlob]

theorem entry_ne_choi (j : Fin (S.tDepth + 1)) (q : Fin N) (w : ChoiReg S j) :
    entry S j q ≠ gChoi S j w := by
  unfold entry
  split_ifs with h0 h1
  · simp [gData, gChoi, sChoi, siteToGlob]
  · simp [gCol4, sCol4, gChoi, sChoi, siteToGlob]
  · simp only [gChoiOut, sChoiOut, sChoi, gChoi, siteToGlob, Function.Embedding.coeFn_mk,
      Sum.elim_inr, ne_eq, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, not_and]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega

theorem entry_ne_port (j k : Fin (S.tDepth + 1)) (q : Fin N) (e : RowPorts S k) :
    entry S j q ≠ gPort S k e := by
  unfold entry
  split_ifs <;> simp [gData, gCol4, sCol4, gChoiOut, sChoiOut, sChoi, gPort, sPort, siteToGlob]

/-- The Bell wires of the last stage: its live wires and `choiIn`. -/
theorem bellEmb_last (σ : Σ _ : BellPair S (lastSt S), Bool) :
    (bellEmb S (lastSt S) σ = gChoiIn S (lastSt S) (σ.1.elim id (fun r => isEmptyElim r)) ∧
      σ.2 = true) ∨
    (bellEmb S (lastSt S) σ = entry S (lastSt S) (σ.1.elim id (fun r => isEmptyElim r)) ∧
      σ.2 = false) := by
  rcases σ with ⟨q | r, b⟩
  · cases b
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · exact isEmptyElim r

theorem not_bell_last {w : Glob S} (h1 : ∀ q, w ≠ gChoiIn S (lastSt S) q)
    (h2 : ∀ q, w ≠ entry S (lastSt S) q) : w ∉ Set.range (bellEmb S (lastSt S)) := by
  rintro ⟨σ, rfl⟩
  rcases bellEmb_last S σ with ⟨h, _⟩ | ⟨h, _⟩
  · exact h1 _ h
  · exact h2 _ h

/-! ## The pending resources of the last stage -/

theorem le_last_iff (k : Fin (S.tDepth + 1)) : lastSt S ≤ k ↔ k = lastSt S := by
  constructor
  · intro h; exact Fin.ext (le_antisymm (Nat.lt_succ_iff.mp k.isLt) h)
  · rintro rfl; exact le_rfl

open Classical in
/-- Before the last stage only its Choi state, its `|+⟩` label targets and
its clean native shift wires and ports are pending. -/
theorem pendingAmp_last (w : Glob S → Bool) :
    pendingAmp S (lastSt S) w =
      run (Spread.prepare (S.cliff (lastSt S)) (S.cliff_ok (lastSt S)))
        (NativeBank.basis fun _ => false) (fun v => w (gChoi S (lastSt S) v)) *
      (∏ _i : Seed.Coord N, Slots.scale) *
      (if (∀ i, w (gSource S (lastSt S) i) = false) ∧ ∀ e, w (gPort S (lastSt S) e) = false
        then 1 else 0) := by
  unfold pendingAmp
  have h1 : ∀ (F : Fin (S.tDepth + 1) → ℂ),
      (∏ k : Fin (S.tDepth + 1), if lastSt S ≤ k then F k else 1) = F (lastSt S) := by
    intro F
    rw [Finset.prod_eq_single (lastSt S)]
    · simp
    · intro k _ hk; rw [if_neg (fun h => hk ((le_last_iff S k).mp h))]
    · simp
  have h2 : (∏ g : S.TSite, if (lastSt S).val ≤ g.1.val then
      run (gadgetPrep (siteRotation S g)) (NativeBank.basis fun _ => false)
        (fun v => w (siteToGlob S (sGadget S g v))) else 1) = 1 := by
    refine Finset.prod_eq_one fun g _ => ?_
    have := g.1.isLt
    rw [if_neg (by simp only [lastSt, Fin.val_last]; omega)]
  have h3 : (∏ k : Fin (S.tDepth + 1), ∏ _i : Seed.Coord N, if lastSt S ≤ k then Slots.scale else 1) =
      ∏ _i : Seed.Coord N, Slots.scale := by
    rw [Finset.prod_eq_single (lastSt S)]
    · simp
    · intro k _ hk
      exact Finset.prod_eq_one fun _ _ => if_neg (fun h => hk ((le_last_iff S k).mp h))
    · simp
  rw [h1, h2, h3, mul_one]
  congr 2
  simp only [eq_iff_iff]
  constructor
  · intro h; exact h _ le_rfl
  · intro h k hk; rw [(le_last_iff S k).mp hk]; exact h

/-! ## The Bell connections into `Choi(C_{d+1})` -/

/-- The `X` records of the connections (on `choiIn`). -/
def muL (u : Glob S → Bool) : Word N := fun q => u (gChoiIn S (lastSt S) q)

/-- The `Z` records of the connections (on the live wires). -/
def nuL (u : Glob S → Bool) : Word N := fun q => u (entry S (lastSt S) q)

/-- The frame of the shifted input of `C_{d+1}`: the Bell records and `f_d`. -/
def vL (u : Glob S → Bool) : Seed.PauliBits N :=
  fun i => xor (bellBits (muL S u) (nuL S u) i) (frameAt S (lastSt S) u i)

/-- The phase of `C_{d+1} P_v = η · P_{M v} C_{d+1}` (`Spread.transport`). -/
def etaL (v : Seed.PauliBits N) : ℂ :=
  (Spread.transport (S.cliff (lastSt S)) (S.cliff_ok (lastSt S)) v).choose

theorem etaL_spec (v : Seed.PauliBits N) (ψ : Ket (Fin N)) :
    run (S.cliff (lastSt S)) (Seed.pauliAct v ψ) =
      etaL S v • Seed.pauliAct (Seed.rowBits (Spread.transfers (S.cliff (lastSt S))) v)
        (run (S.cliff (lastSt S)) ψ) :=
  (Spread.transport (S.cliff (lastSt S)) (S.cliff_ok (lastSt S)) v).choose_spec.2 ψ

open Classical in
/-- The coefficient after the Bell connections of the last stage. -/
def KbL (γ : (Glob S → Bool) → ℂ) (u : Glob S → Bool) : ℂ :=
  γ u * choiPhase S (lastSt S) *
    (if ∀ a, u (gChoi S (lastSt S) (.inr a)) = false then 1 else 0) * Slots.scale ^ N *
    (∏ _i : Seed.Coord N, Slots.scale) *
    (if (∀ i, u (gSource S (lastSt S) i) = false) ∧ ∀ e, u (gPort S (lastSt S) e) = false
      then 1 else 0) *
    (∏ _q : Fin N, Slots.scale) * character (muL S u) (nuL S u) *
    (∏ i, Slots.phase (frameAt S (lastSt S) u (i, .Z) && bellBits (muL S u) (nuL S u) (i, .X))) *
    etaL S (vL S u)

theorem ite_one_mul' {P : Prop} [Decidable P] (a : ℂ) :
    (if P then a else 0) = (if P then 1 else 0) * a := by
  split_ifs <;> simp

theorem run_smul {W : Type} [DecidableEq W] (p : Program W) (c : ℂ) (ψ : Ket W) :
    run p (c • ψ) = c • run p ψ := by
  rw [← linearRun_apply, map_smul, linearRun_apply]

/-- P4, Bell connections: contracting the live state with `Choi(C_{d+1})`. -/
theorem final_bell (γ : (Glob S → Bool) → ℂ)
    (hγ : ∀ x x', (∀ w, Processed S (lastSt S) w → x w = x' w) → γ x = γ x')
    (ρ : Ket (Fin N)) (Φ : Ket (Glob S))
    (hΦ : ∀ x, Φ x = γ x * pendingAmp S (lastSt S) x *
      Seed.pauliAct (frameAt S (lastSt S) x) ρ (fun q => x (entry S (lastSt S) q)))
    (u : Glob S → Bool) :
    run (bellStage S (lastSt S)) Φ u = KbL S γ u *
      Seed.pauliAct (Seed.rowBits (Spread.transfers (S.cliff (lastSt S))) (vL S u))
        (run (S.cliff (lastSt S)) ρ) (fun q => u (gChoiOut S (lastSt S) q)) := by
  classical
  rw [bellStage_apply]
  rw [← (Equiv.sumArrowEquivProdArrow (Fin N) (Rot S (lastSt S).val) Bool).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  -- the configuration after undoing the Bell connections
  set L := (Finset.univ.toList : List (BellPair S (lastSt S)))
  have hL : ∀ p, p ∈ L := fun p => by simp [L]
  have key : ∀ (z' : Fin N → Bool) (r : Rot S (lastSt S).val → Bool),
      let z := (Equiv.sumArrowEquivProdArrow (Fin N) (Rot S (lastSt S).val) Bool).symm (z', r)
      let w := bellSet (bellEmb S (lastSt S)) L z u
      (∀ q, w (entry S (lastSt S) q) = z' q) ∧
      (∀ q, w (gChoiIn S (lastSt S) q) = xor (z' q) (u (gChoiIn S (lastSt S) q))) ∧
      (∀ v, (∀ q, v ≠ gChoiIn S (lastSt S) q) → (∀ q, v ≠ entry S (lastSt S) q) → w v = u v) := by
    intro z' r z w
    refine ⟨fun q => ?_, fun q => ?_, fun v h1 h2 => ?_⟩
    · have := bellSet_place (bellEmb S (lastSt S)) L z u ⟨.inl q, false⟩
      simp only [hL, ite_true, Bool.false_eq_true, ite_false] at this
      exact this
    · have := bellSet_place (bellEmb S (lastSt S)) L z u ⟨.inl q, true⟩
      simp only [hL, ite_true] at this
      exact this
    · exact bellSet_off _ _ _ _ (not_bell_last S h1 h2)
  have choiIn_pending : ∀ v q, Processed S (lastSt S) v → v ≠ gChoiIn S (lastSt S) q := by
    rintro v q hv rfl
    exact hv.1 ⟨lastSt S, rfl, le_rfl⟩
  set μ := muL S u
  set ν := nuL S u
  set o : Fin N → Bool := fun q => u (gChoiOut S (lastSt S) q)
  set f := frameAt S (lastSt S) u
  set ind : ℂ := if (∀ i, u (gSource S (lastSt S) i) = false) ∧ ∀ e, u (gPort S (lastSt S) e) = false
      then 1 else 0
  set wk : ℂ := if ∀ a, u (gChoi S (lastSt S) (.inr a)) = false then 1 else 0
  set Cst : ℂ := γ u * choiPhase S (lastSt S) * wk * Slots.scale ^ N * (∏ _i : Seed.Coord N, Slots.scale) *
    ind * (∏ _q : Fin N, Slots.scale)
  have term : ∀ (z' : Fin N → Bool) (r : Rot S (lastSt S).val → Bool),
      (∏ p, Slots.scale * Slots.phase (u (bellEmb S (lastSt S) ⟨p, false⟩) &&
        (Equiv.sumArrowEquivProdArrow (Fin N) (Rot S (lastSt S).val) Bool).symm (z', r) p)) *
        Φ (bellSet (bellEmb S (lastSt S)) L
          ((Equiv.sumArrowEquivProdArrow (Fin N) (Rot S (lastSt S).val) Bool).symm (z', r)) u) =
      Cst * (Seed.pauliAct f ρ z' * character z' ν *
        run (S.cliff (lastSt S)) (NativeBank.basis (fun i => xor (z' i) (μ i))) o) := by
    intro z' r
    obtain ⟨k1, k2, k3⟩ := key z' r
    set w := bellSet (bellEmb S (lastSt S)) L
      ((Equiv.sumArrowEquivProdArrow (Fin N) (Rot S (lastSt S).val) Bool).symm (z', r)) u
    have hw : ∀ v, Processed S (lastSt S) v → w v = u v := fun v hv =>
      k3 v (fun q => choiIn_pending v q hv) (fun q => hv.2 q)
    rw [hΦ, hγ w u hw, frameAt_congr S (lastSt S) w u hw, pendingAmp_last, choi_amp]
    have e1 : (fun q => w (entry S (lastSt S) q)) = z' := funext k1
    have e2 : (fun q => w (gChoi S (lastSt S) (.inl (.inl q)))) = fun i => xor (z' i) (μ i) := by
      funext q; exact (k2 q).trans (by rfl)
    have e3 : (fun q => w (gChoi S (lastSt S) (.inl (.inr q)))) = o := by
      funext q
      exact k3 _ (fun q' => by simp [gChoi, gChoiIn, sChoi, sChoiIn, siteToGlob])
        (fun q' h => entry_ne_choi S (lastSt S) q' _ h.symm)
    have e4 : (∀ a, w (gChoi S (lastSt S) (.inr a)) = false) ↔ ∀ a, u (gChoi S (lastSt S) (.inr a)) = false := by
      have : ∀ a, w (gChoi S (lastSt S) (.inr a)) = u (gChoi S (lastSt S) (.inr a)) := fun a =>
        k3 _ (fun q' => by simp [gChoi, gChoiIn, sChoi, sChoiIn, siteToGlob])
          (fun q' h => entry_ne_choi S (lastSt S) q' _ h.symm)
      simp only [this]
    have e5 : ((∀ i, w (gSource S (lastSt S) i) = false) ∧ ∀ e, w (gPort S (lastSt S) e) = false) ↔
        ((∀ i, u (gSource S (lastSt S) i) = false) ∧ ∀ e, u (gPort S (lastSt S) e) = false) := by
      have h1 : ∀ i, w (gSource S (lastSt S) i) = u (gSource S (lastSt S) i) := fun i =>
        k3 _ (fun q' => by simp [gSource, sSource, gChoiIn, sChoi, sChoiIn, siteToGlob])
          (fun q' h => entry_ne_inl S (lastSt S) q' _ h.symm)
      have h2 : ∀ e, w (gPort S (lastSt S) e) = u (gPort S (lastSt S) e) := fun e =>
        k3 _ (fun q' => by simp [gPort, sPort, gChoiIn, sChoi, sChoiIn, siteToGlob])
          (fun q' h => entry_ne_port S (lastSt S) (lastSt S) q' e h.symm)
      simp only [h1, h2]
    have e6 : (∏ p, Slots.scale * Slots.phase (u (bellEmb S (lastSt S) ⟨p, false⟩) &&
        (Equiv.sumArrowEquivProdArrow (Fin N) (Rot S (lastSt S).val) Bool).symm (z', r) p)) =
        (∏ _q : Fin N, Slots.scale) * character z' ν := by
      rw [Fintype.prod_sum_type]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, character,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl]
      rw [Bool.and_comm]
      rfl
    simp only [e1, e2, e3, e4, e5, e6]
    rw [ite_one_mul' (Slots.scale ^ N * _)]
    simp only [Cst, ind, wk]
    ring
  rw [Finset.sum_congr rfl (fun z' _ => term z' _), ← Finset.mul_sum, choi_contract,
    Seed.Native.bell_pauli, run_smul, Seed.pauli_product, run_smul, etaL_spec]
  simp only [Pi.smul_apply, smul_eq_mul, KbL, Cst, ind, wk]
  rw [show vL S u = fun i => xor (bellBits μ ν i) (f i) from rfl]
  ring

/-! ## What the coefficient reads -/

/-- The wires read by the coefficient of the last stage: the records
processed before it, its live wires, `choiIn`, the Choi work wires, the
native shift wires and the ports. -/
def ReadL (w : Glob S) : Prop :=
  Processed S (lastSt S) w ∨ (∃ q, w = entry S (lastSt S) q) ∨ (∃ q, w = gChoiIn S (lastSt S) q) ∨
    (∃ a, w = gChoi S (lastSt S) (.inr a)) ∨ (∃ i, w = gSource S (lastSt S) i) ∨
    (∃ e, w = gPort S (lastSt S) e)

theorem vL_congr {u u' : Glob S → Bool} (h : ∀ w, ReadL S w → u w = u' w) :
    vL S u = vL S u' := by
  have hμ : muL S u = muL S u' := funext fun q => h _ (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩)))
  have hν : nuL S u = nuL S u' := funext fun q => h _ (Or.inr (Or.inl ⟨q, rfl⟩))
  have hf : frameAt S (lastSt S) u = frameAt S (lastSt S) u' :=
    frameAt_congr S _ u u' fun w hw => h w (Or.inl hw)
  unfold vL
  rw [hμ, hν, hf]

theorem KbL_congr (γ : (Glob S → Bool) → ℂ)
    (hγ : ∀ x x', (∀ w, Processed S (lastSt S) w → x w = x' w) → γ x = γ x')
    {u u' : Glob S → Bool} (h : ∀ w, ReadL S w → u w = u' w) : KbL S γ u = KbL S γ u' := by
  have hμ : muL S u = muL S u' := funext fun q => h _ (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩)))
  have hν : nuL S u = nuL S u' := funext fun q => h _ (Or.inr (Or.inl ⟨q, rfl⟩))
  have hf : frameAt S (lastSt S) u = frameAt S (lastSt S) u' :=
    frameAt_congr S _ u u' fun w hw => h w (Or.inl hw)
  have hg : γ u = γ u' := hγ u u' fun w hw => h w (Or.inl hw)
  have hwk : ∀ a, u (gChoi S (lastSt S) (.inr a)) = u' (gChoi S (lastSt S) (.inr a)) := fun a =>
    h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))))
  have hs : ∀ i, u (gSource S (lastSt S) i) = u' (gSource S (lastSt S) i) := fun i =>
    h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))
  have hp : ∀ e, u (gPort S (lastSt S) e) = u' (gPort S (lastSt S) e) := fun e =>
    h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩)))))
  unfold KbL
  rw [vL_congr S h, hμ, hν, hf, hg]
  simp only [hwk, hs, hp]

theorem write_not_readL (i : Seed.Coord N) : ¬ ReadL S (gWrite S (lastSt S) i) := by
  rintro (h | ⟨q, h⟩ | ⟨q, h⟩ | ⟨a, h⟩ | ⟨i', h⟩ | ⟨e, h⟩)
  · exact h.1 ⟨lastSt S, rfl, le_rfl⟩
  · exact entry_ne_inl S _ q _ h.symm
  all_goals simp [gWrite, sWrite, gChoiIn, sChoiIn, sChoi, gChoi, gSource, sSource, gPort, sPort,
    siteToGlob] at h

theorem choiOut_not_readL (q : Fin N) : ¬ ReadL S (gChoiOut S (lastSt S) q) := by
  rintro (h | ⟨q', h⟩ | ⟨q', h⟩ | ⟨a, h⟩ | ⟨i', h⟩ | ⟨e, h⟩)
  · exact h.1 ⟨lastSt S, rfl, le_rfl⟩
  · exact entry_ne_choi S _ q' _ h.symm
  all_goals simp [gChoiOut, sChoiOut, gChoiIn, sChoiIn, sChoi, gChoi, gSource, sSource, gPort, sPort,
    siteToGlob] at h

/-! ## The native shift and the write-only block -/

/-- The configuration before the native shift `s_{d+1}`. -/
def srcShift (x : Glob S → Bool) : Glob S → Bool :=
  glue (srcEmb S (lastSt S)) x (fun i => xor (x (gSource S (lastSt S) i))
    (LinearWriteFast.rowValues (stageRows S (lastSt S)) (fun b => x (bitWire S (lastSt S) b)) i))

theorem bitWire_ne_write (j k : Fin (S.tDepth + 1)) (b : StageBit S j) (i : Seed.Coord N) :
    bitWire S j b ≠ gWrite S k i := by
  rcases b with ⟨q, _ | _⟩ | ⟨q, _ | _⟩
  · simp [bitWire, gChoiIn, sChoiIn, sChoi, gWrite, sWrite, siteToGlob]
  · exact entry_ne_inl S j q _
  · simp [bitWire, gTIn, sTIn, gWrite, sWrite, siteToGlob]
  · simp [bitWire, gChoiOut, sChoiOut, sChoi, gWrite, sWrite, siteToGlob]

theorem srcShift_writes (x : Glob S → Bool) (a : Seed.Coord N → Bool) (w : Glob S)
    (hw : w ∉ Set.range (writeEmb S (lastSt S))) :
    srcShift S (glue (writeEmb S (lastSt S)) x a) w = srcShift S x w := by
  unfold srcShift
  by_cases hs : w ∈ Set.range (srcEmb S (lastSt S))
  · obtain ⟨i, rfl⟩ := hs
    rw [glue_apply, glue_apply]
    have h1 : glue (writeEmb S (lastSt S)) x a (gSource S (lastSt S) i) = x (gSource S (lastSt S) i) := by
      rw [glue_off]
      rintro ⟨i', hi⟩
      simp [writeEmb, gWrite, sWrite, gSource, sSource, siteToGlob] at hi
    have h2 : (fun b => glue (writeEmb S (lastSt S)) x a (bitWire S (lastSt S) b)) =
        fun b => x (bitWire S (lastSt S) b) := by
      funext b
      rw [glue_off]
      rintro ⟨i', hi⟩
      exact bitWire_ne_write S _ _ b i' hi.symm
    rw [h1, h2]
  · rw [glue_off _ _ _ hs, glue_off _ _ _ hs, glue_off _ _ _ hw]

theorem srcShift_readL (x : Glob S → Bool) (w : Glob S) (hw : ¬ ∃ i, w = gSource S (lastSt S) i) :
    srcShift S x w = x w := by
  unfold srcShift
  rw [glue_off]
  rintro ⟨i, rfl⟩
  exact hw ⟨i, rfl⟩

/-- `Y_{d+1}` is exactly the label targets `t_{d+1}` (there are no gadgets). -/
theorem cutG_last (w : Glob S) :
    cutG S (lastSt S).val w = true ↔ w ∈ Set.range (writeEmb S (lastSt S)) := by
  rcases w with c | v
  · rcases c with ⟨k, i⟩ | ⟨k, i⟩ | ⟨g, c, r⟩
    · simp [cutG, relayCut, ChainWire.toWire, Seed.cut, writeEmb, gWrite, sWrite, siteToGlob]
    · simp only [cutG, relayCut, ChainWire.toWire, Seed.cut, lastSt, Fin.val_last, le_refl,
        decide_true, Bool.and_true, beq_iff_eq, add_left_inj]
      constructor
      · intro h
        refine ⟨i, ?_⟩
        have : k = lastSt S := Fin.ext (by simp [h])
        subst this
        rfl
      · rintro ⟨i', hi⟩
        simp only [writeEmb, gWrite, sWrite, siteToGlob, Function.Embedding.coeFn_mk, Sum.elim_inl,
          Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hi
        rw [← hi.1]; simp
    · have := g.1.isLt
      simp only [cutG, relayCut, ChainWire.toWire, Seed.cut, lastSt, Fin.val_last, le_refl,
        decide_true, Bool.and_true, beq_iff_eq, add_left_inj]
      constructor
      · intro h; omega
      · rintro ⟨i', hi⟩
        simp [writeEmb, gWrite, sWrite, siteToGlob] at hi
  · simp only [cutG, Bool.false_eq_true, false_iff]
    rintro ⟨i', hi⟩
    simp [writeEmb, gWrite, sWrite, siteToGlob] at hi

theorem parity_map_xor {α : Type*} (l : List α) (g h : α → Bool) :
    Junction.parity (l.map fun k => xor (g k) (h k)) =
      xor (Junction.parity (l.map g)) (Junction.parity (l.map h)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, Junction.parity, List.foldr_cons] at ih ⊢
    rw [ih]
    cases g a <;> cases h a <;> simp

theorem rowBits_xor (rows : Seed.Coord N → List (Seed.Coord N)) (u v : Seed.PauliBits N)
    (i : Seed.Coord N) :
    Seed.rowBits rows (fun k => xor (u k) (v k)) i =
      xor (Seed.rowBits rows u i) (Seed.rowBits rows v i) :=
  parity_map_xor _ _ _

/-- The coefficient of `KbL` without the `|+⟩` normalization of `t_{d+1}`. -/
def KcL (γ : (Glob S → Bool) → ℂ) (u : Glob S → Bool) : ℂ :=
  (∏ _i : Seed.Coord N, Slots.scale)⁻¹ * KbL S γ u

theorem KbL_eq (γ : (Glob S → Bool) → ℂ) (u : Glob S → Bool) :
    KbL S γ u = (∏ _i : Seed.Coord N, Slots.scale) * KcL S γ u := by
  have : (∏ _i : Seed.Coord N, Slots.scale) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by simp [Slots.scale]
  unfold KcL
  rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]

theorem KbL_zero (γ : (Glob S → Bool) → ℂ) (u : Glob S → Bool)
    (h : ¬ ((∀ i, u (gSource S (lastSt S) i) = false) ∧ ∀ e, u (gPort S (lastSt S) e) = false)) :
    KbL S γ u = 0 := by
  classical
  unfold KbL
  rw [if_neg h]
  ring

theorem KcL_zero (γ : (Glob S → Bool) → ℂ) (u : Glob S → Bool)
    (h : ¬ ((∀ i, u (gSource S (lastSt S) i) = false) ∧ ∀ e, u (gPort S (lastSt S) e) = false)) :
    KcL S γ u = 0 := by
  unfold KcL; rw [KbL_zero S γ u h, mul_zero]

theorem vL_srcShift (x : Glob S → Bool) : vL S (srcShift S x) = vL S x := by
  have hμ : muL S (srcShift S x) = muL S x := funext fun q => srcShift_readL S x _ (by
    rintro ⟨i, hi⟩; simp [gChoiIn, sChoiIn, sChoi, gSource, sSource, siteToGlob] at hi)
  have hν : nuL S (srcShift S x) = nuL S x := funext fun q => srcShift_readL S x _ (by
    rintro ⟨i, hi⟩; exact entry_ne_inl S _ q _ hi)
  have hf : frameAt S (lastSt S) (srcShift S x) = frameAt S (lastSt S) x :=
    frameAt_congr S _ _ _ fun w hw => srcShift_readL S x w (by
      rintro ⟨i, rfl⟩; exact hw.1 ⟨lastSt S, rfl, le_rfl⟩)
  unfold vL; rw [hμ, hν, hf]

/-- The label written by the write-only block `D_{d+1}`:
`s_{d+1} + M_{d+1} f_d` (`Seed.correctedLabel`). -/
def corrL (x : Glob S → Bool) : Seed.Coord N → Bool :=
  Seed.correctedLabel (blockAt S S.tDepth) S.tDepth (seedVal S x)
    (prevAt (fun _ => []) 0 S.blocks S.tDepth)

open Classical in
/-- The coefficient of the live state after the last stage. -/
def kappaL (γ : (Glob S → Bool) → ℂ) (x : Glob S → Bool) : ℂ :=
  (if ∀ e, x (gPort S (lastSt S) e) = false then 1 else 0) * KcL S γ (srcShift S x) *
    (if (fun i => x (gWrite S (lastSt S) i)) = corrL S x then 1 else 0)

theorem difference_last (raw : Seed.Wire N → Bool) (i : Seed.Coord N) :
    Seed.difference (blockAt S S.tDepth) S.tDepth raw i = false := by
  unfold Seed.difference
  rw [blockAt_rotation, rot_last]
  simp

theorem corrL_eq (x : Glob S → Bool) (i : Seed.Coord N) :
    corrL S x i = xor (x (gSource S (lastSt S) i))
      (Seed.rowBits (Spread.transfers (S.cliff (lastSt S))) (frameAt S (lastSt S) x) i) := by
  unfold corrL Seed.correctedLabel Seed.rowBits frameAt
  have h1 := seedVal_source S (lastSt S) i x
  have h2 := blockAt_transfer S (lastSt S)
  simp only [lastSt, Fin.val_last] at h1 h2 ⊢
  rw [h1, h2]

theorem rowsStage_last (Φ : Ket (Glob S))
    (hΦ : ∀ y : Glob S → Bool, (∃ e, y (gPort S (lastSt S) e) = true) → Φ y = 0) (y : Glob S → Bool) :
    run (rowsStage S (lastSt S)) Φ y =
      if ∀ e, y (gPort S (lastSt S) e) = false then Φ (srcShift S y) else 0 :=
  rowsStage_apply S _ Φ hΦ y

theorem rowValues_last (x : Glob S → Bool) (i : Seed.Coord N) :
    LinearWriteFast.rowValues (stageRows S (lastSt S)) (fun b => x (bitWire S (lastSt S) b)) i =
      Seed.rowBits (Spread.transfers (S.cliff (lastSt S))) (bellBits (muL S x) (nuL S x)) i := by
  unfold LinearWriteFast.rowValues Seed.rowBits
  rw [stageRows_last, List.map_map]
  congr 2
  funext ⟨q, ax⟩
  cases ax <;> rfl

/-- P4 before `C_out`: after the last stage the output half of `Choi(C_{d+1})`
holds `P_{t_{d+1}} C_{d+1} T_d ⋯ T_1 C_1 ψ`, with a coefficient independent of
`ψ` that does not read it. -/
theorem final_pre {Φ : Ket (Fin N) → Ket (Glob S)} (h : Inv S (lastSt S) Φ) :
    ∃ κ : (Glob S → Bool) → ℂ,
      (∀ x x', (∀ w, (∀ q, w ≠ gChoiOut S (lastSt S) q) → x w = x' w) → κ x = κ x') ∧
      ∀ ψ x, stageGlob S (lastSt S) (Φ ψ) x = κ x *
        Seed.pauliAct (fun i => x (gWrite S (lastSt S) i))
          (run (S.cliff (lastSt S)) (prefixRun S S.tDepth ψ))
          (fun q => x (gChoiOut S (lastSt S) q)) := by
  classical
  obtain ⟨γ, hγ, hΦ⟩ := h
  refine ⟨kappaL S γ, ?_, fun ψ x => ?_⟩
  · -- the coefficient does not read the output half
    intro x x' hx
    have hR : ∀ w, ReadL S w → x w = x' w := fun w hw =>
      hx w fun q e => choiOut_not_readL S q (e ▸ hw)
    have hP : ∀ e, x (gPort S (lastSt S) e) = x' (gPort S (lastSt S) e) := fun e =>
      hR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩)))))
    have hW : (fun i => x (gWrite S (lastSt S) i)) = fun i => x' (gWrite S (lastSt S) i) := by
      funext i
      exact hx _ fun q e => by simp [gWrite, sWrite, gChoiOut, sChoiOut, sChoi, siteToGlob] at e
    have hC : corrL S x = corrL S x' := by
      funext i
      rw [corrL_eq, corrL_eq, frameAt_congr S _ x x' fun w hw => hR w (Or.inl hw),
        hR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))]
    have hK : KcL S γ (srcShift S x) = KcL S γ (srcShift S x') := by
      unfold KcL
      rw [KbL_congr S γ hγ (u := srcShift S x) (u' := srcShift S x')]
      intro w hw
      unfold srcShift
      by_cases hs : w ∈ Set.range (srcEmb S (lastSt S))
      · obtain ⟨i, rfl⟩ := hs
        rw [glue_apply, glue_apply]
        have hb : (fun b => x (bitWire S (lastSt S) b)) = fun b => x' (bitWire S (lastSt S) b) := by
          funext b
          rcases bitWire_entry_or_pending S (lastSt S) b with ⟨q, hq⟩ | hp
          · rw [hq]; exact hR _ (Or.inr (Or.inl ⟨q, rfl⟩))
          · rcases b with ⟨q, _ | _⟩ | ⟨q, _ | _⟩
            · exact hR _ (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩)))
            · exact hR _ (Or.inr (Or.inl ⟨q, rfl⟩))
            · exact isEmptyElim q
            · exact isEmptyElim q
        rw [hb, hR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))]
      · rw [glue_off _ _ _ hs, glue_off _ _ _ hs]
        exact hR w hw
    unfold kappaL
    simp only [hP, hW, hC, hK]
  · -- the amplitude
    have hΦψ : ∀ y, Φ ψ y = γ y * pendingAmp S (lastSt S) y *
        Seed.pauliAct (frameAt S (lastSt S) y) (prefixRun S S.tDepth ψ)
          (fun q => y (entry S (lastSt S) q)) := hΦ ψ
    set ρ := prefixRun S S.tDepth ψ
    have hB := final_bell S γ hγ ρ (Φ ψ) hΦψ
    have hB0 : ∀ y : Glob S → Bool, (∃ e, y (gPort S (lastSt S) e) = true) →
        run (bellStage S (lastSt S)) (Φ ψ) y = 0 := by
      rintro y ⟨e, he⟩
      rw [hB, KbL_zero S γ y (fun h => by rw [h.2 e] at he; exact absurd he (by simp)), zero_mul]
    unfold stageGlob
    rw [stepGlob_apply S _ (by simp) _ x, hKernel_sum (writeEmb S (lastSt S)) _ (cutG_last S) x]
    set M := Spread.transfers (S.cliff (lastSt S))
    set Pa := Seed.pauliAct (Seed.rowBits M (vL S x)) (run (S.cliff (lastSt S)) ρ)
      (fun q => x (gChoiOut S (lastSt S) q))
    set Pind : ℂ := if ∀ e, x (gPort S (lastSt S) e) = false then 1 else 0
    have term : ∀ a : Seed.Coord N → Bool,
        (∏ i, Slots.scale * Slots.phase (x (writeEmb S (lastSt S) i) && a i)) *
          (Slots.phase (eval (bankPoly S (lastSt S)) (seedVal S (glue (writeEmb S (lastSt S)) x a))) *
            run (beforeStage S (lastSt S)) (Φ ψ) (glue (writeEmb S (lastSt S)) x a)) =
        Pind * KcL S γ (srcShift S x) * Pa *
          (Seed.writeKernel a (fun i => x (gWrite S (lastSt S) i)) *
            Slots.phase (eval (Seed.bank (blockAt S S.tDepth) S.tDepth
              (prevAt (fun _ => []) 0 S.blocks S.tDepth)) (Seed.atTargets S.tDepth (seedVal S x) a))) := by
      intro a
      set y := glue (writeEmb S (lastSt S)) x a with hy
      have hports : (∀ e, y (gPort S (lastSt S) e) = false) ↔ ∀ e, x (gPort S (lastSt S) e) = false := by
        have : ∀ e, y (gPort S (lastSt S) e) = x (gPort S (lastSt S) e) := fun e => by
          rw [hy, glue_off]
          rintro ⟨i, hi⟩
          simp [writeEmb, gWrite, sWrite, gPort, sPort, siteToGlob] at hi
        simp only [this]
      have hRy : ∀ w, ReadL S w → srcShift S y w = srcShift S x w := fun w hw =>
        srcShift_writes S x a w (by rintro ⟨i, rfl⟩; exact write_not_readL S i hw)
      have hK : KbL S γ (srcShift S y) = KbL S γ (srcShift S x) := KbL_congr S γ hγ hRy
      have hv : vL S (srcShift S y) = vL S x := by rw [vL_srcShift]; exact vL_congr S (fun w hw => by
        rw [show y w = x w by rw [hy]; exact glue_off _ _ _ (by
          rintro ⟨i, rfl⟩; exact write_not_readL S i hw)])
      have ho : (fun q => srcShift S y (gChoiOut S (lastSt S) q)) =
          fun q => x (gChoiOut S (lastSt S) q) := by
        funext q
        rw [srcShift_readL S y _ (by
          rintro ⟨i, hi⟩; simp [gChoiOut, sChoiOut, sChoi, gSource, sSource, siteToGlob] at hi)]
        rw [hy]
        exact glue_off _ _ _ (by
          rintro ⟨i, hi⟩; simp [writeEmb, gWrite, sWrite, gChoiOut, sChoiOut, sChoi, siteToGlob] at hi)
      rw [beforeStage, run_append, rowsStage_last S _ hB0, hB, hK, hv, ho]
      have hbank : eval (bankPoly S (lastSt S)) (seedVal S y) =
          eval (Seed.bank (blockAt S S.tDepth) S.tDepth (prevAt (fun _ => []) 0 S.blocks S.tDepth))
            (Seed.atTargets S.tDepth (seedVal S x) a) := by
        rw [seedVal_writes]; rfl
      rw [hbank, KbL_eq]
      simp only [Seed.writeKernel, Pind]
      rw [show (∏ i, Slots.scale * Slots.scale * Slots.phase (x (gWrite S (lastSt S) i) && a i)) =
          (∏ _i : Seed.Coord N, Slots.scale) *
            ∏ i, Slots.scale * Slots.phase (x (writeEmb S (lastSt S) i) && a i) by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [mul_assoc]; rfl]
      by_cases hp : ∀ e, x (gPort S (lastSt S) e) = false
      · rw [if_pos (hports.mpr hp), if_pos hp]; ring
      · rw [if_neg (fun h => hp (hports.mp h)), if_neg hp]; ring
    rw [Finset.sum_congr rfl fun a _ => term a, ← Finset.mul_sum,
      Seed.bank_write _ _ _ (bank_independent S _)]
    simp only [difference_last, Bool.and_false]
    unfold kappaL
    have hph : (∏ _x : Seed.Coord N, Slots.phase false) = 1 := by simp [Slots.phase]
    rw [hph]
    by_cases hc : (fun i => x (gWrite S (lastSt S) i)) = corrL S x
    · have hc' : (fun i => x (gWrite S (lastSt S) i)) = Seed.correctedLabel (blockAt S S.tDepth)
          S.tDepth (seedVal S x) (prevAt (fun _ => []) 0 S.blocks S.tDepth) := hc
      rw [if_pos hc, if_pos hc']
      by_cases hi : (∀ i, srcShift S x (gSource S (lastSt S) i) = false) ∧
          ∀ e, srcShift S x (gPort S (lastSt S) e) = false
      · -- the frame `M (b ⊕ f_d)` is the written label `t_{d+1}`
        have hfr : Seed.rowBits M (vL S x) = fun i => x (gWrite S (lastSt S) i) := by
          funext i
          have h1 := hi.1 i
          unfold srcShift at h1
          rw [show gSource S (lastSt S) i = srcEmb S (lastSt S) i from rfl, glue_apply,
            rowValues_last] at h1
          have h2 := congrFun hc i
          rw [corrL_eq] at h2
          rw [h2]
          unfold vL
          rw [rowBits_xor]
          have h3 : Seed.rowBits M (bellBits (muL S x) (nuL S x)) i = x (gSource S (lastSt S) i) := by
            revert h1
            generalize x (gSource S (lastSt S) i) = c
            generalize Seed.rowBits M (bellBits (muL S x) (nuL S x)) i = b
            cases b <;> cases c <;> decide
          rw [h3]
        rw [show Pa = Seed.pauliAct (fun i => x (gWrite S (lastSt S) i)) (run (S.cliff (lastSt S)) ρ)
          (fun q => x (gChoiOut S (lastSt S) q)) by rw [← hfr]]
        ring
      · rw [KcL_zero S γ _ hi]; ring
    · have hc' : ¬ (fun i => x (gWrite S (lastSt S) i)) = Seed.correctedLabel (blockAt S S.tDepth)
          S.tDepth (seedVal S x) (prevAt (fun _ => []) 0 S.blocks S.tDepth) := hc
      rw [if_neg hc, if_neg hc']; ring

/-! ## `C_out` and the output swap -/

theorem permSet_place {P A W : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    [DecidableEq W] (place : (Σ _ : P, A) ↪ W) (π : (A → Bool) → A → Bool) (y : W → Bool)
    (p : P) (k : A) :
    permSet place π Finset.univ.toList y (place ⟨p, k⟩) = π (fun a => y (place ⟨p, a⟩)) k := by
  unfold permSet
  rw [glue_apply]
  simp

theorem permSet_off {P A W : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    [DecidableEq W] (place : (Σ _ : P, A) ↪ W) (π : (A → Bool) → A → Bool) (y : W → Bool)
    {w : W} (hw : w ∉ Set.range place) : permSet place π Finset.univ.toList y w = y w := by
  unfold permSet
  rw [glue_off _ _ _ hw]

theorem dataSite_inl (q : Fin N) : dataSite S (.inl q) = gData S q := rfl

theorem dataSite_inr (v : Site S) : dataSite S (.inr v) = siteToGlob S v := by
  rcases v with c | a <;> rfl

/-- The resource configuration read on all names, with the data wire `q`
reading the output half `choiOut_d q` (where the swap left the old data). -/
def swapBack (s : Site S → Bool) : Glob S → Bool :=
  fun w => Sum.elim (fun q => s (sChoiOut S (lastSt S) q)) s ((dataSite S).symm w)

/-- P4: the last stage followed by `C_out` and the output swap leaves `U ψ`
on the data wires, next to a state `η` independent of `ψ`. -/
theorem final_step {Φ : Ket (Fin N) → Ket (Glob S)} (h : Inv S (Fin.last _) Φ) :
    ∃ η : Ket (Site S), ∀ ψ,
      run (afterGlob S) (stageGlob S (Fin.last _) (Φ ψ)) =
        relabel (dataSite S) (tensor (S.run ψ) η) := by
  classical
  obtain ⟨κ, hκ, hst⟩ := final_pre S h
  refine ⟨fun s => κ (swapBack S s), fun ψ => ?_⟩
  funext x
  unfold afterGlob
  rw [perm_family (afterPlace S) afterMember afterC afterPi afterMember_apply, hst]
  set x' := permSet (afterPlace S) afterPi Finset.univ.toList x
  have hx0 : ∀ q, x' (gWrite S (lastSt S) (q, .Z)) = x (gWrite S (lastSt S) (q, .Z)) := fun q =>
    permSet_place (afterPlace S) afterPi x q 0
  have hx1 : ∀ q, x' (gWrite S (lastSt S) (q, .X)) = x (gWrite S (lastSt S) (q, .X)) := fun q =>
    permSet_place (afterPlace S) afterPi x q 1
  have hx2 : ∀ q, x' (gChoiOut S (lastSt S) q) =
      xor (x (gData S q)) (x (gWrite S (lastSt S) (q, .X))) := fun q =>
    permSet_place (afterPlace S) afterPi x q 2
  have hx3 : ∀ q, x' (gData S q) = x (gChoiOut S (lastSt S) q) := fun q =>
    permSet_place (afterPlace S) afterPi x q 3
  have ht : (fun i => x' (gWrite S (lastSt S) i)) = fun i => x (gWrite S (lastSt S) i) := by
    funext ⟨q, ax⟩; cases ax
    · exact hx1 q
    · exact hx0 q
  -- the coefficient
  have hk : κ x' = κ (swapBack S (fun v => x (siteToGlob S v))) := by
    apply hκ
    intro w hw
    obtain ⟨u, rfl⟩ := (dataSite S).surjective w
    rcases u with q | v
    · rw [dataSite_inl, hx3]
      simp [swapBack]
      rfl
    · rw [dataSite_inr]
      have hsw : swapBack S (fun v => x (siteToGlob S v)) (siteToGlob S v) = x (siteToGlob S v) := by
        simp only [swapBack, ← dataSite_inr, Equiv.symm_apply_apply, Sum.elim_inr]
      rw [hsw]
      by_cases hr : siteToGlob S v ∈ Set.range (afterPlace S)
      · obtain ⟨⟨q, k⟩, hk⟩ := hr
        rw [← hk]
        fin_cases k
        · exact permSet_place (afterPlace S) afterPi x q 0
        · exact permSet_place (afterPlace S) afterPi x q 1
        · exact absurd (by rw [dataSite_inr, ← hk]; rfl) (hw q)
        · exfalso
          have : siteToGlob S v = gData S q := hk.symm
          simp [siteToGlob, gData] at this
          rcases v with c | a <;> simp at this
      · exact permSet_off (afterPlace S) afterPi x hr
  have hy : (fun q => x' (gChoiOut S (lastSt S) q)) =
      fun q => xor (x (gData S q)) (x (gWrite S (lastSt S) (q, .X))) := funext hx2
  rw [ht, hk, hy]
  have hcl : S.cliff (Fin.last S.tDepth) = S.last := by
    unfold Source.cliff; simp
  simp only [relabel, tensor, Seed.pauliAct, Seed.signWeight, hcl, run_eq_prefixRun]
  have h1 : (fun i => xor (xor (x (gData S i)) (x (gWrite S (lastSt S) (i, .X))))
      (x (gWrite S (lastSt S) (i, .X)))) = ((x ∘ dataSite S) ∘ Sum.inl) := by
    funext i; simp [dataSite_inl]
  have h2 : (fun v => x (siteToGlob S v)) = ((x ∘ dataSite S) ∘ Sum.inr) := by
    funext v; simp [dataSite_inr]
  have h3 : ∀ q, afterC (fun a => x (afterPlace S ⟨q, a⟩)) *
      Slots.phase (x (gWrite S (lastSt S) (q, .Z)) &&
        xor (x (gData S q)) (x (gWrite S (lastSt S) (q, .X)))) = 1 := by
    intro q
    have e0 : afterPlace S ⟨q, 0⟩ = gWrite S (lastSt S) (q, .Z) := rfl
    have e1 : afterPlace S ⟨q, 1⟩ = gWrite S (lastSt S) (q, .X) := rfl
    have e3 : afterPlace S ⟨q, 3⟩ = gData S q := rfl
    simp only [afterC, e0, e1, e3]
    generalize (x (gWrite S (lastSt S) (q, .Z)) && xor (x (gData S q))
      (x (gWrite S (lastSt S) (q, .X)))) = b
    cases b <;> simp [Slots.phase]
  rw [← h1, ← h2]
  rw [show Seed.shiftedBits (fun i => x (gWrite S (lastSt S) i))
      (fun q => xor (x (gData S q)) (x (gWrite S (lastSt S) (q, .X)))) =
      fun i => xor (xor (x (gData S i)) (x (gWrite S (lastSt S) (i, .X))))
        (x (gWrite S (lastSt S) (i, .X))) from rfl]
  have h4 : (∏ q, afterC (fun a => x (afterPlace S ⟨q, a⟩))) *
      ∏ q, Slots.phase (x (gWrite S (lastSt S) (q, .Z)) &&
        xor (x (gData S q)) (x (gWrite S (lastSt S) (q, .X)))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun q _ => h3 q
  linear_combination (κ (swapBack S fun v => x (siteToGlob S v)) *
    run S.last (prefixRun S S.tDepth ψ) (fun i => xor (xor (x (gData S i))
      (x (gWrite S (lastSt S) (i, .X)))) (x (gWrite S (lastSt S) (i, .X))))) * h4

end DepthReduction.Manuscript.Relay

end
