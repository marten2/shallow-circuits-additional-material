module

public import DepthReduction.Manuscript.GeneralMergeAux2

/-! # Stages A and B of the branch of a pair (helper for `lem:general-merge`)

Helper for `Manuscript.GeneralMerge` (counting.tex, `lem:general-merge`). Moved out of `Manuscript.GeneralMerge`
so that the later helper files can use it.

* **Preparation past `𝓑`** (`attach_prepared`, `bellOp_liftOp_prepOp`):
  `P_res` is free on the measured inputs, the Bell ports and the label
  targets, so `Ψ ⊗ P_res|0⟩ = P_res (Ψ ⊗ U_tel|0⟩)` and `𝓑 P_res = P_res 𝓑`.
* **Stage A** (`circuit_stageA`): `U_F` commutes with `𝓑`, moves through the
  combined diagonal as `D_comb U_F = U_F D_orig` and pops out through the
  record Hadamards as the record switches `recPhase`.
* **Stage B** (`lem:shared-port`, `bell_attach_resState`, `teleState_eq`,
  `circuit_stageAB`): `𝓑 (Ψ ⊗ U_tel|0⟩)` in closed form.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

namespace PairData

variable (P : PairData)
/-! ## Fixing the preceding transcript -/

theorem eval_evalPrev (σ : P.Prev → Bool) (p : Poly (PairWire P ⊕ P.Prev))
    (y : PairWire P → Bool) :
    eval (P.evalPrev σ p) y = eval p (Sum.elim y σ) := by
  rw [evalPrev, eval_subst]
  congr 1
  funext v
  rcases v with w | q
  · simp [eval_lit]
  · cases h : σ q <;> simp [eval, h]


/-! ## Stage 1: the preparation commutes past the Bell measurement -/

section Prep

variable {E : Type} [Fintype E] [DecidableEq E]

/-- An operator on the pair wires, applied slice-wise with a reference `E`
(`O ⊗ I_E`). -/
def liftOp (O : Ket (PairWire P) → Ket (PairWire P)) (Φ : Ket (PairWire P ⊕ E)) :
    Ket (PairWire P ⊕ E) :=
  fun y => O (fun x => Φ (Sum.elim x fun e => y (.inr e))) fun w => y (.inl w)

omit [Fintype E] [DecidableEq E] in
/-- `P_res` never touches the measured inputs (`lem:general-merge`(a)): the
input attached to the prepared resource is the preparation applied to the
input attached to `U_tel |0⟩`. -/
theorem attach_prepared (Ψ : Ket (P.Y ⊕ E)) :
    P.attach Ψ P.prepared = P.liftOp P.prepOp (P.attach Ψ P.resState) := by
  have hF := P.prepOp_freeOn PairWire.isData PairWire.isData_spect
  funext y
  set yP : PairWire P → Bool := fun w => y (.inl w)
  set χ : Ket (PairWire P) := fun x => P.resState fun r => x r.1
  have hχ : ∀ x x', (∀ w, w.isData = false → x w = x' w) → χ x = χ x' := by
    intro x x' h
    simp only [χ]
    congr 1
    funext r
    exact h r.1 r.2
  have hR : P.liftOp P.prepOp (P.attach Ψ P.resState) y =
      Ψ (Sum.elim (fun a => y (.inl (.data a))) fun e => y (.inr e)) * P.prepOp χ yP := by
    simp only [liftOp, attach]
    rw [hF.loc _ yP]
    have e : (fun x => Ψ (Sum.elim (fun a => Sum.elim (mergeOn PairWire.isData yP x)
        (fun e => y (.inr e)) (.inl (.data a))) fun e => Sum.elim (mergeOn PairWire.isData yP x)
          (fun e => y (.inr e)) (.inr e)) *
        P.resState fun r => Sum.elim (mergeOn PairWire.isData yP x) (fun e => y (.inr e))
          (.inl r.1)) =
        Ψ (Sum.elim (fun a => y (.inl (.data a))) fun e => y (.inr e)) • χ := by
      funext x
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, χ]
      congr 2
      · funext r
        simp [mergeOn, r.2]
    rw [e, hF.smul]
    rfl
  rw [hR]
  simp only [attach, prepared, onRes]
  congr 1
  set y0 := P.withZeroData fun r : P.Res => y (.inl r.1)
  rw [hF.loc _ y0]
  have e : (fun x => if ∀ a, mergeOn PairWire.isData y0 x (.data a) = false then
      P.resState (fun r => mergeOn PairWire.isData y0 x r.1) else 0) = χ := by
    funext x
    have h0 : ∀ a, mergeOn PairWire.isData y0 x (.data a) = false := by
      intro a
      simp [mergeOn, y0, withZeroData, PairWire.isData, PairWire.dataY]
    simp only [h0, implies_true, ite_true, χ]
    congr 1
    funext r
    simp [mergeOn, r.2]
  rw [e]
  refine hF.offT χ hχ yP y0 fun w hw => ?_
  simp [y0, withZeroData, hw, yP]

omit [Fintype E] in
/-- `P_res` and the Bell measurement `𝓑` act on disjoint wires
(`lem:general-merge`(a): `P_res` never touches the inputs or the Bell ports). -/
theorem bellOp_liftOp_prepOp (Φ : Ket (PairWire P ⊕ E)) :
    P.bellOp (P.liftOp P.prepOp Φ) = P.liftOp P.prepOp (P.bellOp Φ) := by
  have hF := (P.prepOp_freeOn PairWire.isBell PairWire.isBell_spect).liftE (E := E)
  refine hF.run_comm P.bellProg ?_ Φ
  intro l hl g hg w hw
  obtain ⟨a, _, hl⟩ := List.mem_flatMap.mp hl
  simp only [Teleport.bellMeasure, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
    rcases hw with rfl | rfl <;> rfl

/-- The branch circuit with the preparation moved after the Bell measurement:
`H_read D_comb(σ) P_res 𝓑 (Ψ ⊗ U_tel|0⟩)`. -/
theorem circuit_eq_prep_after (σ : P.Prev → Bool) (Ψ : Ket (P.Y ⊕ E)) :
    P.circuit σ Ψ = P.hReadOp (NativeBank.action (rename Sum.inl (P.evalPrev σ P.dComb))
      (P.liftOp P.prepOp (P.bellOp (P.attach Ψ P.resState)))) := by
  rw [circuit, attach_prepared, bellOp_liftOp_prepOp]

end Prep

/-! ## Stage A: `U_F` to the end, and the record pop-out

`U_F` commutes with `𝓑` (it never touches the inputs or the Bell ports),
moves through the combined diagonal as the substitution `G = q ∘ F`
(`D_comb ∘ U_F = U_F ∘ D_orig`, counting.tex, proof of `lem:general-merge`,
"Fourth"), and pops out through the record Hadamards of `H_read` as the
record switches `(-1)^{ℓ Φ(κ_in)}` (`ZH = HX`, `sec:stage2`(d)). -/

section StageA

omit P in
/-- Hadamards on two disjoint sets of wires compose to the Hadamards on their
union. -/
theorem boundary_union {V : Type*} [Fintype V] [DecidableEq V] (s t : V → Bool)
    (hst : ∀ w, s w = true → t w = false) (ψ : Ket V) :
    run [TerminalChain.boundary (fun w => s w || t w)] ψ =
      run [TerminalChain.boundary t] (run [TerminalChain.boundary s] ψ) := by
  rw [boundary_sweep, boundary_sweep, boundary_sweep]
  funext x
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp only [hKernel, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun w b => hFactor (t w) (x w) b * hFactor (s w) b (y w))]
  refine Finset.prod_congr rfl fun w _ => ?_
  have := hst w
  cases hs : s w <;> cases ht : t w <;> simp_all <;>
    cases x w <;> cases y w <;> simp [hFactor, phase]

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The record targets of `U_F` (`W_1^{pre}`, `κ_1`), on `PairWire ⊕ E`. -/
def recSetE : PairWire P ⊕ E → Bool := Sum.elim PairWire.isRecTarget fun _ => false

/-- The other wires of `H_read` (`κ_2`, `κ_in`, `W_lab`). -/
def restSetE : PairWire P ⊕ E → Bool :=
  Sum.elim (fun w => w.readSet && !w.isRecTarget) fun _ => false

/-- The shifts `Φ` of `U_F`, on `PairWire ⊕ E`. -/
noncomputable def ΦE : PairWire P ⊕ E → (PairWire P ⊕ E → Bool) → Bool
  | .inl w, y => eval (P.Φ w) fun u => y (.inl u)
  | .inr _, _ => false

/-- `P_res` without `U_F`: `C_{Q_0} U_sw`. -/
noncomputable def prep0 (ψ : Ket (PairWire P)) : Ket (PairWire P) := P.cQ0Op (P.uSwOp ψ)

/-- The record switches `∏_{w ∈ W_1^{pre} ∪ κ_1} (-1)^{ℓ_w Φ_w(κ_in)}`
(`ℓ_w` read after the record Hadamard, `Φ_w` on `κ_in` before its readout
Hadamard). -/
noncomputable def recPhase (x : PairWire P ⊕ E → Bool) : ℂ :=
  ∏ v ∈ Finset.univ.filter (fun v => P.recSetE v), phase (x v && P.ΦE v x)

theorem hRead_split (Φ : Ket (PairWire P ⊕ E)) :
    P.hReadOp Φ = run [TerminalChain.boundary P.restSetE]
      (run [TerminalChain.boundary P.recSetE] Φ) := by
  have e : (Sum.elim PairWire.readSet fun _ => false : PairWire P ⊕ E → Bool) =
      fun v => P.recSetE v || P.restSetE v := by
    funext v
    rcases v with w | e
    · cases w <;> rfl
    · rfl
  rw [hReadOp, e, boundary_union]
  intro v hv
  rcases v with w | e
  · cases w <;> simp_all [recSetE, restSetE, PairWire.isRecTarget]
  · exact absurd hv (by simp [recSetE])

omit [Fintype E] [DecidableEq E] in
theorem ΦE_reads (v : PairWire P ⊕ E) : ReadsOutside P.recSetE (P.ΦE v) := by
  intro x x' h
  rcases v with w | e
  · simp only [ΦE]
    apply eval_congr
    intro t ht u hu
    apply h (.inl u)
    have := P.Φ_reads w t ht u hu
    cases u <;> simp_all [recSetE, PairWire.isInner, PairWire.isRecTarget]
  · rfl

omit [Fintype E] [DecidableEq E] in
/-- `U_F ⊗ I_E` is the shift map of `recSetE` and `ΦE`. -/
theorem liftE_uFOp (Φ : Ket (PairWire P ⊕ E)) :
    liftE P.uFOp Φ = permuteKet (shiftMap P.recSetE P.ΦE) Φ := by
  funext y
  simp only [liftE, uFOp, permuteKet]
  congr 1
  funext v
  rcases v with w | e
  · simp [uFMap, shiftMap, recSetE, ΦE]
  · simp [shiftMap, recSetE]

omit [Fintype E] [DecidableEq E] in
theorem shiftE_involutive : Function.Involutive (shiftMap (P.recSetE (E := E)) P.ΦE) :=
  shiftMap_involutive _ _ P.ΦE_reads

omit [Fintype E] in
/-- `U_F` commutes with the Bell measurement. -/
theorem bellOp_liftE_uFOp (Φ : Ket (PairWire P ⊕ E)) :
    P.bellOp (liftE P.uFOp Φ) = liftE P.uFOp (P.bellOp Φ) := by
  have hF : FreeOn PairWire.isBell P.uFOp :=
    FreeOn.ofPermuteS PairWire.isBell_spect P.uFMap P.uFMap_fix P.uFMap_read
  refine (hF.liftE (E := E)).run_comm P.bellProg ?_ Φ
  intro l hl g hg w hw
  obtain ⟨a, _, hl⟩ := List.mem_flatMap.mp hl
  simp only [Teleport.bellMeasure, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
    rcases hw with rfl | rfl <;> rfl

omit [Fintype E] [DecidableEq E] in
/-- `D_comb(σ) U_F = U_F D_orig(σ)`: `U_F` moves through the combined
diagonal as the substitution `G = q ∘ F` (`dComb_eq_orig`). -/
theorem dComb_uF (σ : P.Prev → Bool) (Φ : Ket (PairWire P ⊕ E)) :
    NativeBank.action (rename Sum.inl (P.evalPrev σ P.dComb))
        (permuteKet (shiftMap P.recSetE P.ΦE) Φ) =
      permuteKet (shiftMap P.recSetE P.ΦE)
        (NativeBank.action (rename Sum.inl (P.evalPrev σ P.dOrig)) Φ) := by
  funext y
  simp only [action_eq_phaseOp, phaseOp, permuteKet, eval_rename, Function.comp_def,
    eval_evalPrev]
  congr 2
  have hl : (fun w => shiftMap P.recSetE P.ΦE y (.inl w)) = P.uFMap fun w => y (.inl w) := by
    funext w
    simp [shiftMap, recSetE, ΦE, uFMap]
  rw [hl, ← P.dComb_eq_orig, P.uFMap_involutive]

/-- **Stage A.** The branch circuit with `U_F` moved to the end and popped
out through the record Hadamards:
`H_read D_comb(σ) 𝓑 P_res (Ψ ⊗ |0⟩) =
   H_rest (∏ (-1)^{ℓ Φ}) H_rec D_orig(σ) 𝓑 C_{Q_0} U_sw (Ψ ⊗ U_tel|0⟩)`. -/
theorem circuit_stageA (σ : P.Prev → Bool) (Ψ : Ket (P.Y ⊕ E)) :
    P.circuit σ Ψ = run [TerminalChain.boundary P.restSetE] (diagOp P.recPhase
      (run [TerminalChain.boundary P.recSetE]
        (NativeBank.action (rename Sum.inl (P.evalPrev σ P.dOrig))
          (P.bellOp (liftE P.prep0 (P.attach Ψ P.resState)))))) := by
  rw [circuit, attach_prepared, hRead_split]
  have e : P.liftOp P.prepOp (P.attach Ψ P.resState) =
      liftE P.uFOp (liftE P.prep0 (P.attach Ψ P.resState)) := rfl
  rw [e, bellOp_liftE_uFOp, liftE_uFOp, dComb_uF]
  congr 1
  exact (popout_boundary _ _ P.ΦE_reads _).symm

end StageA

/-! ## Stage B: the teleportation (`lem:shared-port`)

The Bell measurement `𝓑` of the inputs attached to `U_tel |0⟩`, in closed
form: on every branch `y` (Bell labels `β` on `data`, `α` on `port`) the input
is read at `x_a = w_a ⊕ α_a` (`w_a` the work wire for `Y_0`, `Y_2` and
`W_1^{pre}` for `Y_1`), with the amplitude `2^{-1/2} (-1)^{β_a x_a}` of the Bell
bra and the resource amplitude at the word where the Bell port `B_a` holds
`w_a` (`lem:shared-port`, proof: "the bra enforces `a = x ⊕ α`"). -/

section StageB

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The wire receiving the input of `a`: `W_1^{pre}` for `Y_1`, the work wire
for `Y_0`, `Y_2`. -/
def prepIn (a : P.Y) : PairWire P :=
  match h : P.side a with
  | .y1 => .pre ⟨a, h⟩
  | _ => .work a

theorem prepIn_y1 (a : P.Y) (h : P.side a = .y1) : P.prepIn a = .pre ⟨a, h⟩ := by
  unfold prepIn; split <;> simp_all

theorem prepIn_ne (a : P.Y) (h : P.side a ≠ .y1) : P.prepIn a = .work a := by
  unfold prepIn; split <;> simp_all

theorem portAmp_eq (a : P.Y) (y : PairWire P → Bool) :
    P.portAmp a y = if h : P.side a = .y1 then
      Teleport.omega (y (.port a)) (y (.work a)) (y (.pre ⟨a, h⟩))
    else Teleport.bellPair (y (.port a)) (y (.work a)) := by
  unfold portAmp; split <;> simp_all

/-- The teleported input bit of `a` on the branch `y`: `x_a = w_a ⊕ α_a`. -/
def inVal (y : PairWire P ⊕ E → Bool) (a : P.Y) : Bool :=
  xor (y (.inl (P.prepIn a))) (y (.inl (.port a)))

/-- The fresh-wire word seen by the resource on the branch `y`: the Bell port
`B_a` holds the value of `w_a`, the data wires `0`, all other wires their value
in `y`. -/
def teleWord (y : PairWire P ⊕ E → Bool) : PairWire P → Bool
  | .data _ => false
  | .port a => y (.inl (P.prepIn a))
  | w => y (.inl w)

omit [Fintype E] in
/-- **Stage B, `lem:shared-port` for all wires of the pair.** -/
theorem bell_attach_resState (Ψ : Ket (P.Y ⊕ E)) (y : PairWire P ⊕ E → Bool) :
    P.bellOp (P.attach Ψ P.resState) y =
      (∏ a, scale * phase (y (.inl (.data a)) && P.inVal y a)) *
        Ψ (Sum.elim (P.inVal y) fun e => y (.inr e)) * P.resAmp (P.teleWord y) := by
  have hu : Function.Injective
      (fun a : P.Y => (Sum.inl (PairWire.data a) : PairWire P ⊕ E)) := by
    intro a b h; simpa using h
  have hv : Function.Injective
      (fun a : P.Y => (Sum.inl (PairWire.port a) : PairWire P ⊕ E)) := by
    intro a b h; simpa using h
  have huv : ∀ a b : P.Y,
      (Sum.inl (PairWire.data a) : PairWire P ⊕ E) ≠ Sum.inl (PairWire.port b) := by
    intro a b h; simp at h
  have hl := Finset.nodup_toList (Finset.univ : Finset P.Y)
  refine (run_bellLayer hu hv huv _ hl (P.attach Ψ P.resState) y).trans ?_
  have hs : suppL (Finset.univ : Finset P.Y).toList = Finset.univ := by
    ext x; simp [suppL]
  simp only [attach, resState]
  set z := bellUpd (fun a : P.Y => (Sum.inl (PairWire.data a) : PairWire P ⊕ E))
    (fun a => Sum.inl (PairWire.port a)) (Finset.univ : Finset P.Y).toList y with hz
  have hzd : ∀ x a, z x (.inl (.data a)) = x a := fun x a =>
    (bellUpd_in hu hv huv _ hl y x a (by simp)).1
  have hzp : ∀ x a, z x (.inl (.port a)) = xor (x a) (y (.inl (.port a))) := fun x a =>
    (bellUpd_in hu hv huv _ hl y x a (by simp)).2
  have hzo : ∀ x w, (∀ a, (Sum.inl (PairWire.data a) : PairWire P ⊕ E) ≠ w ∧
      (Sum.inl (PairWire.port a) : PairWire P ⊕ E) ≠ w) → z x w = y w :=
    fun x w hw => bellUpd_other _ y x w hw
  rw [hs, Finset.sum_eq_single (P.inVal y)]
  · rw [Finset.prod_map_toList]
    have hΨ : (Sum.elim (fun a => z (P.inVal y) (.inl (.data a))) fun e => z (P.inVal y) (.inr e)) =
        Sum.elim (P.inVal y) fun e => y (.inr e) := by
      funext v
      rcases v with a | e
      · exact hzd _ a
      · exact hzo _ (.inr e) fun a => ⟨by simp, by simp⟩
    have hW : (P.withZeroData fun r => z (P.inVal y) (.inl r.1)) = P.teleWord y := by
      funext w
      simp only [withZeroData]
      cases w with
      | data a => simp [PairWire.isData, PairWire.dataY, teleWord]
      | port a =>
        simp only [PairWire.isData, PairWire.dataY, Option.isSome_none, teleWord]
        simp [hzp, inVal]
      | work a => exact hzo _ _ fun b => ⟨by simp, by simp⟩
      | pre a => exact hzo _ _ fun b => ⟨by simp, by simp⟩
      | lab a => exact hzo _ _ fun b => ⟨by simp, by simp⟩
      | outer1 i w => exact hzo _ _ fun b => ⟨by simp, by simp⟩
      | outer2 i w => exact hzo _ _ fun b => ⟨by simp, by simp⟩
      | inner i S t r w => exact hzo _ _ fun b => ⟨by simp, by simp⟩
    rw [hΨ, hW, mul_assoc]
  · intro x _ hx
    obtain ⟨a, ha⟩ : ∃ a, x a ≠ P.inVal y a := by
      by_contra h; exact hx (funext fun a => by simpa using (not_exists.mp h) a)
    simp only [resAmp]
    have h0 : P.portAmp a (P.withZeroData fun r => z x (.inl r.1)) = 0 := by
      have hp : P.withZeroData (fun r => z x (.inl r.1)) (.port a) =
          xor (x a) (y (.inl (.port a))) := by
        simp [withZeroData, PairWire.isData, PairWire.dataY, hzp]
      have hw : P.withZeroData (fun r => z x (.inl r.1)) (.work a) = y (.inl (.work a)) := by
        simp only [withZeroData, PairWire.isData, PairWire.dataY, Option.isSome_none]
        exact hzo _ _ fun b => ⟨by simp, by simp⟩
      rw [portAmp_eq, hp, hw]
      split
      · next h =>
        have hpre : P.withZeroData (fun r => z x (.inl r.1)) (.pre ⟨a, h⟩) =
            y (.inl (.pre ⟨a, h⟩)) := by
          simp only [withZeroData, PairWire.isData, PairWire.dataY, Option.isSome_none]
          exact hzo _ _ fun b => ⟨by simp, by simp⟩
        rw [hpre]
        simp only [Teleport.omega]
        refine ite_eq_right_iff.mpr fun e => absurd ?_ ha
        rw [inVal, prepIn_y1 P a h, e]
        simp
      · next h =>
        simp only [Teleport.bellPair]
        refine ite_eq_right_iff.mpr fun e => absurd ?_ ha
        rw [inVal, prepIn_ne P a h, ← e]
        simp
    rw [Finset.prod_eq_zero (Finset.mem_univ a) h0]
    simp
  · simp

omit [Fintype E] in
/-- `C_{Q_0} U_sw` commutes with the Bell measurement. -/
theorem bellOp_liftE_prep0 (Φ : Ket (PairWire P ⊕ E)) :
    P.bellOp (liftE P.prep0 Φ) = liftE P.prep0 (P.bellOp Φ) := by
  have hF : FreeOn PairWire.isBell P.prep0 := by
    have e : P.prep0 = fun ψ => P.cQ0Op (P.uSwOp ψ) := rfl
    rw [e]
    exact FreeOn.comp (P.cQ0Op_freeOn _ PairWire.isBell_spect)
      (P.uSwOp_freeOn _ PairWire.isBell_spect)
  refine (hF.liftE (E := E)).run_comm P.bellProg ?_ Φ
  intro l hl g hg w hw
  obtain ⟨a, _, hl⟩ := List.mem_flatMap.mp hl
  simp only [Teleport.bellMeasure, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
    rcases hw with rfl | rfl <;> rfl

/-- The teleported state `𝓑 (Ψ ⊗ U_tel |0⟩)` (Stage B, `bell_attach_resState`). -/
noncomputable def teleState (Ψ : Ket (P.Y ⊕ E)) : Ket (PairWire P ⊕ E) := fun y =>
  (∏ a, scale * phase (y (.inl (.data a)) && P.inVal y a)) *
    Ψ (Sum.elim (P.inVal y) fun e => y (.inr e)) * P.resAmp (P.teleWord y)

/-- The teleportation coefficient of the wire `a` on the branch `y`: the Bell
bra `2^{-1/2} (-1)^{β_a x_a}` times the resource amplitude, `2^{-1/2}` for a
Bell pair (`Y_0`, `Y_2`) and `½ (-1)^{c b}` for `|Ω⟩` with `c` on `W_1^{pre}`
and `b` on `W_1^{post}` (`Y_1`). -/
noncomputable def teleCoefA (y : PairWire P ⊕ E → Bool) (a : P.Y) : ℂ :=
  scale * phase (y (.inl (.data a)) && P.inVal y a) *
    if h : P.side a = .y1 then (1 / 2 : ℂ) * phase (y (.inl (.pre ⟨a, h⟩)) && y (.inl (.work a)))
    else scale

omit [Fintype E] [DecidableEq E] in
/-- The teleported state factors: the teleportation coefficients, the input
read at `x = w ⊕ α`, the `|+⟩` label targets and the catalyst states, all
untouched (`lem:shared-port`). -/
theorem teleState_eq (Ψ : Ket (P.Y ⊕ E)) (y : PairWire P ⊕ E → Bool) :
    P.teleState Ψ y = (∏ a, P.teleCoefA y a) * Ψ (Sum.elim (P.inVal y) fun e => y (.inr e)) *
      (scale ^ Fintype.card {a : P.Y // P.side a = .y0} *
        (∏ i : P.T1, CatalystSplitting.kappa (P.k1 i) fun w => y (.inl (.outer1 i w))) *
        (∏ i : P.T2, CatalystSplitting.kappa (P.k2 i) fun w => y (.inl (.outer2 i w))) *
        (∏ x : P.InnerIdx, CatalystSplitting.kappa (P.tOf x + 2)
          fun w => y (.inl (P.kinWire x w)))) := by
  have hp (a : P.Y) : P.portAmp a (P.teleWord y) =
      if h : P.side a = .y1 then (1 / 2 : ℂ) * phase (y (.inl (.pre ⟨a, h⟩)) && y (.inl (.work a)))
      else scale := by
    rw [portAmp_eq]
    split
    · next h =>
      simp only [teleWord, prepIn_y1 P a h, Teleport.omega, ite_true]
    · next h =>
      simp only [teleWord, prepIn_ne P a h, Teleport.bellPair, ite_true]
  simp only [teleState, resAmp, hp, teleCoefA, Finset.prod_mul_distrib]
  simp only [teleWord, kinWire]
  ring

/-- **Stages A and B together.** The branch circuit is the preparation
`C_{Q_0} U_sw` applied to the teleported state, then `D_orig(σ)`, the record
Hadamards, the record switches, and the other readout Hadamards. -/
theorem circuit_stageAB (σ : P.Prev → Bool) (Ψ : Ket (P.Y ⊕ E)) :
    P.circuit σ Ψ = run [TerminalChain.boundary P.restSetE] (diagOp P.recPhase
      (run [TerminalChain.boundary P.recSetE]
        (NativeBank.action (rename Sum.inl (P.evalPrev σ P.dOrig))
          (liftE P.prep0 (P.teleState Ψ))))) := by
  rw [circuit_stageA, bellOp_liftE_prep0]
  have e : P.bellOp (P.attach Ψ P.resState) = P.teleState Ψ :=
    funext fun y => P.bell_attach_resState Ψ y
  rw [e]

end StageB

end PairData

end DepthReduction.Manuscript.Pair
