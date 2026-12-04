module

public import DepthReduction.Manuscript.Popout
public import DepthReduction.Manuscript.Teleport
public import DepthReduction.FourierSlots
public import DepthReduction.NativeSlots
public import DepthReduction.Manuscript.MergeCore

/-! # Kernels of the general merge: adapters to the catalyst and teleportation lemmas

The local identities used by the proof of `lem:general-merge`
(counting.tex, `sec:catalyst`, `sec:shared-port`, `sec:stage2`,
`sec:full-merge`)
(K1–K10). None of them re-derives catalyst algebra: each is a thin adapter
around `Manuscript.Popout`, `Manuscript.SwitchedReadout`,
`Manuscript.CatalystSplitting`, `Manuscript.Teleport`, `Manuscript.Basic`
and `Slots`/`NativeSlots`.

* **K1** `popout_focus`: `lem:popout` (`Popout.popout_gate`) with every
  operator transported to a global wire type by an equivalence (`onW`);
  operators on the prepared part commute with the branch maps
  (`branchOut_dataOp`, `branchIn_dataOp`), and so do diagonals that read no
  catalyst wire (`branchOut_phaseOp`, `branchIn_phaseOp`).
* **K2** `kappaOne_site`: `lem:popout` for a gate of `D_1` (`sec:stage2`,
  "For `D_1`"), all of whose inputs are prepared wires shifted by labels:
  no `U_F`, no record Hadamards, and the frame `Z^{m}` with
  `m_S = q_{0,S}(β) ⊕ g_S Δq_S(β)` on the physical outcome `β`.
* **K3** `innerFactor_site`: `lem:popout` for an inner factor
  `(-1)^{b_r a_τ b_τ}` of `sec:stage2`(c): two prepared Bell-basis wires and
  `t ∈ {1,2,3}` literals (records or labels); its frame is
  `Z_{a_τ}^{δ_a} Z_{b_τ}^{δ_b}` (`zFrame_inner`).
* **K4** `bellSwap_conj`, `bellPauli_conj`: `sec:stage2`(b),
  `SWAP_τ = U_Bell† (-1)^{a_τ b_τ} U_Bell`, and the conjugation of
  `Z_{a}^{δ_a} Z_{b}^{δ_b}` into `(X X)^{δ_a} (Z Z)^{δ_b}` (`sec:stage2`(c)).
* **K5** `pauli_into_RB`: `sec:stage2`(d), a Pauli `X^a Z^b` on the outer
  catalyst `κ_2` commutes into the fixed Bell readout `R_B`, flipping the
  `ZZ` bit of a pair by the `X` labels and the `XX` bit by the `Z` labels.
* **K6** `kappaTwo_site`: the unswitched outer readout of `κ_2` with both
  swap layers `A^{p}` (prepared) and `A^{h'}` (shift) applied
  (`sec:stage2`(b)): the readout absorbs `B^{p ⊕ h'}` and the catalyst
  returns the gate sign.
* **K7** `hop_erase_diag`: a diagonal on `W_1^{pre}` moves through the hop
  and the `X`-basis erasure into the input (`sec:shared-port`, "The diagonals
  on the work registers").
* **K8** `teleport_all`: `lem:shared-port` (a)+(b) for a whole register of
  ports, as a closed form of the branch amplitude. Proof: the preparations of
  the other ports commute past each Bell measurement
  (`run_flatMap_interleave`), each port is then `bell_circuit` or
  `hop_circuit` (`port_step`), and the per-port monomial steps compose
  (`run_flatMap_mono`, `chainMap_in`, `chainCoef_eq`).
* **K9** `encode_branch`, `encode_agree`: the encoder
  `E_p = H^{⊗p} R_p H` of `lem:count` (invariant (a)).
* **K10** `label_write`, `label_write_register`: the label targets
  `W_lab` (`sec:full-merge`): `⟨w| H (-1)^{v t} H |0⟩ = [w = v]`.
* Regression lemmas `hop_teleport`, `lab_write`.

Conventions are those of `Manuscript.Basic` (amplitude functions),
`Manuscript.Popout` and `Manuscript.Teleport` (kernel form,
`X^α Z^β ψ` = first `Z^β`, then `X^α`).

Implementation notes:
* K5: an `X` on a pair of `B` flips the `ZZ` bit, read on the **odd** wire,
  and a `Z` flips the `XX` bit, read on the **even** wire (`RB_apply`).
  The sign is explicit (`rbSign`) and does not depend on the ket.
* K9: no factor `scale^{p-1}` appears; `E_p` followed by `H^{⊗p}` is unitary,
  and the branch is `R_p H D |f⟩` exactly (`Slots.slot_identity`).
* K2 is stated on the physical outcome `β` (the one `H_read` produces), with
  the raw outcome `β' = A^{g} β` only in the scalar.
-/


@[expose] public section

namespace DepthReduction.Manuscript.Kernels

open Circuit Slots

/-! ## Generic relabelling of kets -/

section Relabel

variable {A B : Type*}

theorem relabel_symm_relabel (e : A ≃ B) (ψ : Ket A) :
    Circuit.relabel e.symm (Circuit.relabel e ψ) = ψ := by
  funext x
  simp [Circuit.relabel, Function.comp_def]

theorem relabel_relabel_symm (e : A ≃ B) (ψ : Ket B) :
    Circuit.relabel e (Circuit.relabel e.symm ψ) = ψ := by
  funext x
  simp [Circuit.relabel, Function.comp_def]

end Relabel

/-! ## K1: the pop-out in a global register -/

section Focus

variable {k : ℕ} {P Q W : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- An operator on the pop-out wires `(P ⊕ Q) ⊕ Reg k`, transported to the
global wire type `W` along `e`. -/
def onW (e : W ≃ Popout.Wires P Q k)
    (O : Ket (Popout.Wires P Q k) → Ket (Popout.Wires P Q k)) (Φ : Ket W) : Ket W :=
  Circuit.relabel e.symm (O (Circuit.relabel e Φ))

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem onW_comp (e : W ≃ Popout.Wires P Q k)
    (O O' : Ket (Popout.Wires P Q k) → Ket (Popout.Wires P Q k)) (Φ : Ket W) :
    onW e O (onW e O' Φ) = onW e (O ∘ O') Φ := by
  simp only [onW, relabel_relabel_symm, Function.comp_apply]

/-- **K1, `lem:popout` in a global register.** `Popout.popout_gate` with all
pop-out operators (`prepStage`, `U_F`, `H_Q`, label switches) acting on the
global wires `W ≃ (P ⊕ Q) ⊕ Reg k` (`onW`). The prepared part `P` may contain
arbitrary spectator wires besides the prepared inputs. -/
theorem popout_focus (e : W ≃ Popout.Wires P Q k) (hk : 1 ≤ k)
    (I : Fin k → Popout.Input P Q) (ℓ : Q → Bool) (β' : CatalystSplitting.Reg k → Bool)
    (Ψ : Ket (P ⊕ Q)) :
    (Popout.cat0 hk).RB (CatalystSplitting.kappa k) β' •
        (fun z => Popout.gateOp I (Popout.HQD Ψ) (Sum.elim z ℓ)) =
      Popout.branchSign hk I ℓ β' • Popout.zFrame I (Popout.singletParity hk I ℓ β')
        (Popout.branchOut ℓ (Popout.bellString hk I ℓ β') (Circuit.relabel e
          (onW e (Popout.labelPhase hk I) (onW e Popout.HQ (onW e (Popout.UF hk I)
            (onW e (Popout.prepStage hk I)
              (Circuit.relabel e.symm (tensor Ψ (CatalystSplitting.kappa k))))))))) := by
  simp only [onW, relabel_relabel_symm]
  exact Popout.popout_gate hk I ℓ β' Ψ

/-- A linear map `L` on the prepared part `P`, applied with the record and
catalyst wires held fixed (`L ⊗ I`). -/
def dataOp (L : Ket P →ₗ[ℂ] Ket P) (Φ : Ket (Popout.Wires P Q k)) :
    Ket (Popout.Wires P Q k) :=
  fun y => L (fun z => Φ (Popout.pt z (fun q => y (.inl (.inr q))) (fun c => y (.inr c))))
    (fun p => y (.inl (.inl p)))

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- The output branch map `⟨ℓ|_Q ⟨β|_κ H_κ` is `I_P ⊗ (bra)`: it commutes with
every operator on the prepared part. -/
theorem branchOut_dataOp (L : Ket P →ₗ[ℂ] Ket P) (ℓ : Q → Bool)
    (β : CatalystSplitting.Reg k → Bool) (Φ : Ket (Popout.Wires P Q k)) :
    Popout.branchOut ℓ β (dataOp L Φ) = L (Popout.branchOut ℓ β Φ) := by
  have key (Ψ : Ket (Popout.Wires P Q k)) : Popout.branchOut ℓ β Ψ =
      ∑ c, hKernel (fun _ => true) β c • (fun z => Ψ (Popout.pt z ℓ c)) := by
    funext z
    simp only [Popout.branchOut, SwitchedReadout.Register.hAll, boundary_sweep, Popout.sl,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [key, key, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul]
  rfl

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- The input branch map `⟨ℓ|_Q ⟨β'|_κ R_B` commutes with every operator on
the prepared part. -/
theorem branchIn_dataOp (hk : 1 ≤ k) (L : Ket P →ₗ[ℂ] Ket P) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg k → Bool) (Φ : Ket (Popout.Wires P Q k)) :
    Popout.branchIn hk ℓ β' (dataOp L Φ) = L (Popout.branchIn hk ℓ β' Φ) := by
  have key (Ψ : Ket (Popout.Wires P Q k)) : Popout.branchIn hk ℓ β' Ψ =
      ∑ c, BellMatching.amplitude (Popout.cat0 hk).pairs (fun u => β' ((Popout.cat0 hk).B u.1))
        (fun u => β' u.1) c • (fun z => Ψ (Popout.pt z ℓ c)) := by
    funext z
    simp only [Popout.branchIn, SwitchedReadout.Register.RB_apply, Popout.sl,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [key, key, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul]
  rfl

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- A diagonal reading no catalyst wire commutes out of the output branch,
with its record wires fixed to the projected values `ℓ` (`slice_phaseOp`). -/
theorem branchOut_phaseOp (g : (Popout.Wires P Q k → Bool) → Bool)
    (hg : ∀ z r c c', g (Popout.pt z r c) = g (Popout.pt z r c'))
    (ℓ : Q → Bool) (β : CatalystSplitting.Reg k → Bool) (Φ : Ket (Popout.Wires P Q k)) :
    Popout.branchOut ℓ β (phaseOp g Φ) =
      phaseOp (fun z => g (Popout.pt z ℓ fun _ => false)) (Popout.branchOut ℓ β Φ) := by
  funext z
  have e : Popout.sl (phaseOp g Φ) z ℓ =
      phase (g (Popout.pt z ℓ fun _ => false)) • Popout.sl Φ z ℓ := by
    funext c
    simp only [Popout.sl, phaseOp, Pi.smul_apply, smul_eq_mul, hg z ℓ c (fun _ => false)]
  simp only [Popout.branchOut, phaseOp, e, Popout.hAll_smul, Pi.smul_apply, smul_eq_mul]

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- The same for the input branch. -/

theorem branchIn_phaseOp (hk : 1 ≤ k) (g : (Popout.Wires P Q k → Bool) → Bool)
    (hg : ∀ z r c c', g (Popout.pt z r c) = g (Popout.pt z r c'))
    (ℓ : Q → Bool) (β' : CatalystSplitting.Reg k → Bool) (Φ : Ket (Popout.Wires P Q k)) :
    Popout.branchIn hk ℓ β' (phaseOp g Φ) =
      phaseOp (fun z => g (Popout.pt z ℓ fun _ => false)) (Popout.branchIn hk ℓ β' Φ) := by
  funext z
  have e : Popout.sl (phaseOp g Φ) z ℓ =
      phase (g (Popout.pt z ℓ fun _ => false)) • Popout.sl Φ z ℓ := by
    funext c
    simp only [Popout.sl, phaseOp, Pi.smul_apply, smul_eq_mul, hg z ℓ c (fun _ => false)]
  simp only [Popout.branchIn, phaseOp, e, Popout.RB_smul, Pi.smul_apply, smul_eq_mul]

end Focus

/-! ## Inputs without records, and the Pauli frame of `lem:popout` -/

section NoRecord

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

omit [Fintype P] [DecidableEq P] [Fintype Q] in
/-- With no record input, `U_F` is the identity. -/
theorem UF_noRecord (hk : 1 ≤ k) (I : Fin k → Popout.Input P Q)
    (hI : ∀ i, (I i).recWire = none) (Φ : Ket (Popout.Wires P Q k)) :
    Popout.UF hk I Φ = Φ := by
  have h0 (q : Q) (c : CatalystSplitting.Reg k → Bool) : Popout.recFlip hk I q c = false := by
    simp [Popout.recFlip, hI]
  funext y
  simp only [Popout.UF, permuteKet]
  congr 1
  funext w
  rcases w with (p | q) | c <;> simp [shiftMap, Popout.flipMap, h0]

/-- Hadamards on no wire are the identity. -/
theorem boundary_none {V : Type*} [Fintype V] [DecidableEq V] (ψ : Ket V) :
    run [TerminalChain.boundary (fun _ : V => false)] ψ = ψ := by
  rw [boundary_sweep]
  funext x
  have hk (y : V → Bool) : hKernel (fun _ => false) x y = if y = x then 1 else 0 := by
    simp only [hKernel, hFactor, Bool.false_eq_true, ite_false]
    rw [Finset.prod_boole]
    simp [funext_iff]
  simp [hk]

/-- With no record wire, `H_Q` is the identity. -/
theorem HQ_empty (Φ : Ket (Popout.Wires P Empty k)) : Popout.HQ Φ = Φ := by
  have e : (Popout.recSet : Popout.Wires P Empty k → Bool) = fun _ => false := by
    funext w
    rcases w with (p | q) | c
    · rfl
    · exact q.elim
    · rfl
  rw [Popout.HQ, e, boundary_none]

theorem HQD_empty (Ψ : Ket (P ⊕ Empty)) : Popout.HQD Ψ = Ψ := by
  have e : (fun d : P ⊕ Empty => d.isRight) = fun _ => false := by
    funext d
    rcases d with p | q
    · rfl
    · exact q.elim
  rw [Popout.HQD, e, boundary_none]

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- `(-1)^b (-1)^b = 1`. -/
theorem phase_mul_self (b : Bool) : phase b * phase b = 1 := by
  cases b <;> simp [phase]

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- `Z^{m}` is linear. -/
theorem zFrame_smul (I : Fin k → Popout.Input P Q) (m : CatalystSplitting.Subsets k → Bool)
    (c : ℂ) (ψ : Ket P) : Popout.zFrame I m (c • ψ) = c • Popout.zFrame I m ψ := by
  funext z
  simp only [Popout.zFrame, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- `Z^{m} Z^{m} = I`. -/
theorem zFrame_zFrame (I : Fin k → Popout.Input P Q) (m : CatalystSplitting.Subsets k → Bool)
    (ψ : Ket P) : Popout.zFrame I m (Popout.zFrame I m ψ) = ψ := by
  funext z
  simp only [Popout.zFrame, ← mul_assoc, ← Finset.prod_mul_distrib, phase_mul_self,
    Finset.prod_const_one, one_mul]

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- The record-and-label sign is `±1`: its square is `1`. -/
theorem branchSign_sq (hk : 1 ≤ k) (I : Fin k → Popout.Input P Q) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg k → Bool) :
    Popout.branchSign hk I ℓ β' * Popout.branchSign hk I ℓ β' = 1 := by
  simp only [Popout.branchSign, ← Finset.prod_mul_distrib, phase_mul_self, Finset.prod_const_one]

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- The relabelling `β ↦ A^{h ⊕ g} β` of the Bell string is an involution. -/
theorem bellString_bellString (hk : 1 ≤ k) (I : Fin k → Popout.Input P Q) (ℓ : Q → Bool)
    (β : CatalystSplitting.Reg k → Bool) :
    Popout.bellString hk I ℓ (Popout.bellString hk I ℓ β) = β := by
  have hA (u : CatalystSplitting.Reg k) : (Popout.cat hk (Popout.switch I ℓ)).A.symm u =
      (Popout.cat hk (Popout.switch I ℓ)).A u :=
    (Equiv.symm_apply_eq _).mpr ((Popout.cat hk (Popout.switch I ℓ)).A_invol u).symm
  funext w
  simp only [Popout.bellString, SwitchedReadout.Register.relabelBits, Function.comp_apply, hA,
    (Popout.cat hk (Popout.switch I ℓ)).A_invol]

end NoRecord

/-! ## K2: the outer catalysts `κ_1` of `D_1` -/

section KappaOne

variable {k : ℕ} {P : Type} [Fintype P] [DecidableEq P]

/-- The inputs of a gate of `D_1`: the prepared work wire `pw i` (on `W_0` or
`W_1^{pre}`) shifted by the label `v i` (`α_0` combined with the incoming
frame, or `α_1`). -/
def labelInputs (pw : Fin k → P) (v : Fin k → Bool) : Fin k → Popout.Input P Empty :=
  fun i => .label (some (pw i)) (v i)

/-- The gate `(-1)^{∏_i (z_{pw i} ⊕ v_i)}` on the prepared wires. -/
def labelGate (pw : Fin k → P) (v : Fin k → Bool) (ψ : Ket P) : Ket P :=
  fun z => phase (decide (∀ i, xor (z (pw i)) (v i) = true)) * ψ z

/-- The empty record transcript. -/
def noRec : Empty → Bool := Empty.elim

/-- A ket on `P`, as a ket on `P ⊕ ∅`. -/
def inlKet (ψ : Ket P) : Ket (P ⊕ Empty) := fun d => ψ (d ∘ Sum.inl)

/-- The singlet parity of `κ_{1,S}` on the **physical** outcome `β` (post
`H_κ`): `m_S = q_{0,S}(β_S) ⊕ g_S(v) Δq_S(β_S)`, `g_S` the label parity
(`lem:switched-readout` with switch bit `g_S`). -/
def kappaOneParity (hk : 1 ≤ k) (v : Fin k → Bool) (β : CatalystSplitting.Reg k → Bool)
    (S : CatalystSplitting.Subsets k) : Bool :=
  xor ((Popout.catReg hk S).q0 (fun j => β (S, j)))
    (CatalystSplitting.parity v S.1 && (Popout.catReg hk S).dq (fun j => β (S, j)))

/-- **K2, `κ_1` site.** A gate of `D_1` whose inputs are prepared work wires
shifted by labels, replaced by its catalyst (`lem:popout` with label inputs
only, so `U_F = I` and `H_Q = I`). On the physical catalyst outcome `β`, the
branch of the preparation `(-1)^{q_0} H_odd ∏_S A_S^{p_S}` followed by the
label switches and `H_κ` is the gate itself on the prepared wires, up to the
frame `Z^{m}` (`kappaOneParity`) and the scalar `sign · ⟨β'|R_B|κ⟩`, where
`β' = A^{g} β` is the raw outcome. -/
theorem kappaOne_site (hk : 1 ≤ k) (pw : Fin k → P) (v : Fin k → Bool)
    (β : CatalystSplitting.Reg k → Bool) (ψ : Ket P) :
    Popout.branchOut noRec β (Popout.labelPhase hk (labelInputs pw v)
        (Popout.prepStage hk (labelInputs pw v) (tensor (inlKet ψ) (CatalystSplitting.kappa k)))) =
      (Popout.branchSign hk (labelInputs pw v) noRec
          (Popout.bellString hk (labelInputs pw v) noRec β) *
        (Popout.cat0 hk).RB (CatalystSplitting.kappa k)
          (Popout.bellString hk (labelInputs pw v) noRec β)) •
        Popout.zFrame (labelInputs pw v) (kappaOneParity hk v β) (labelGate pw v ψ) := by
  have h := Popout.popout_gate hk (labelInputs pw v) noRec
    (Popout.bellString hk (labelInputs pw v) noRec β) (inlKet ψ)
  rw [bellString_bellString, HQ_empty, UF_noRecord hk _ (fun _ => rfl), HQD_empty] at h
  have hsw (S : CatalystSplitting.Subsets k) :
      Popout.switch (labelInputs pw v) noRec S = CatalystSplitting.parity v S.1 := by
    simp [Popout.switch, Popout.hS, Popout.gS, labelInputs, Popout.Input.recWire,
      Popout.Input.labelBit, Popout.bit, CatalystSplitting.parity]
  have hm : Popout.singletParity hk (labelInputs pw v) noRec
      (Popout.bellString hk (labelInputs pw v) noRec β) = kappaOneParity hk v β := by
    funext S
    simp only [Popout.singletParity, bellString_bellString, kappaOneParity, hsw]
  have hg : (fun z => Popout.gateOp (labelInputs pw v) (inlKet ψ) (Sum.elim z noRec)) =
      labelGate pw v ψ := by
    funext z
    simp [Popout.gateOp, labelGate, inlKet, Popout.xIn, Popout.bit, labelInputs,
      Popout.Input.prepWire, Popout.Input.recWire, Popout.Input.labelBit]
  rw [hm, hg] at h
  have h2 := congrArg (fun φ => Popout.branchSign hk (labelInputs pw v) noRec
    (Popout.bellString hk (labelInputs pw v) noRec β) •
      Popout.zFrame (labelInputs pw v) (kappaOneParity hk v β) φ) h
  simp only [zFrame_smul, zFrame_zFrame, smul_smul, branchSign_sq, one_smul] at h2
  exact h2.symm

omit [Fintype P] [DecidableEq P] in
/-- The frame of `κ_1` on the prepared wires: `Z^{m_S}` on every wire `pw i`,
`i ∈ S`. -/
theorem zFrame_labelInputs (pw : Fin k → P) (v : Fin k → Bool)
    (m : CatalystSplitting.Subsets k → Bool) (ψ : Ket P) :
    Popout.zFrame (labelInputs pw v) m ψ =
      fun z => (∏ S, ∏ i ∈ S.1, phase (m S && z (pw i))) * ψ z := by
  rfl

end KappaOne

/-! ## K3: the inner catalysts `κ_in` -/

section Inner

variable {t : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

theorem inner_hk (t : ℕ) : 1 ≤ t + 2 := by omega

/-- The inputs of an inner factor `(-1)^{b_r a_τ b_τ}`: the two prepared
Bell-basis wires `a_τ`, `b_τ` (positions `0`, `1`), then the `t` literals of
`b_r` (records `e`, `β_{κ_1}` or labels `β_1`, `α_2`, `ℓ_3`). -/
def innerInputs (a b : P) (lits : Fin t → Popout.Input P Q) : Fin (t + 2) → Popout.Input P Q :=
  Fin.cons (.prepared a) (Fin.cons (.prepared b) lits)

/-- The value of a literal with no prepared part: its record or its label. -/
def litVal (J : Popout.Input P Q) (ℓ : Q → Bool) : Bool :=
  xor (Popout.bit J.recWire ℓ) J.labelBit

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- The inner factor gate is `(-1)^{a b ∏_j ℓ_j}`. -/
theorem innerGate_eq (a b : P) (lits : Fin t → Popout.Input P Q)
    (hlits : ∀ j, (lits j).prepWire = none) (Ψ : Ket (P ⊕ Q)) :
    Popout.gateOp (innerInputs a b lits) Ψ = fun d =>
      phase (d (.inl a) && d (.inl b) &&
        decide (∀ j, litVal (lits j) (fun q => d (.inr q)) = true)) * Ψ d := by
  funext d
  simp only [Popout.gateOp]
  congr 2
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Popout.xIn, innerInputs, Fin.cons_zero, Fin.cons_succ, hlits]
  simp [Popout.bit, Popout.Input.prepWire, Popout.Input.recWire, Popout.Input.labelBit, litVal,
    and_assoc]

/-- **K3, inner catalyst site.** `lem:popout` for one inner factor
`(-1)^{b_r a_τ b_τ}` (`sec:stage2`(c)): prepared inputs `a_τ, b_τ`, record
literals (`U_F` pops their switches out, `Popout.record_popout`) and label
literals (their switches stay diagonal). -/
theorem innerFactor_site (a b : P) (lits : Fin t → Popout.Input P Q)
    (hlits : ∀ j, (lits j).prepWire = none) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg (t + 2) → Bool) (Ψ : Ket (P ⊕ Q)) :
    (Popout.cat0 (inner_hk t)).RB (CatalystSplitting.kappa (t + 2)) β' •
        (fun z => phase (z a && z b && decide (∀ j, litVal (lits j) ℓ = true)) *
          Popout.HQD Ψ (Sum.elim z ℓ)) =
      Popout.branchSign (inner_hk t) (innerInputs a b lits) ℓ β' •
        Popout.zFrame (innerInputs a b lits) (Popout.singletParity (inner_hk t) (innerInputs a b lits) ℓ β')
          (Popout.branchOut ℓ (Popout.bellString (inner_hk t) (innerInputs a b lits) ℓ β')
            (Popout.labelPhase (inner_hk t) (innerInputs a b lits) (Popout.HQ
              (Popout.UF (inner_hk t) (innerInputs a b lits) (Popout.prepStage (inner_hk t)
                (innerInputs a b lits) (tensor Ψ (CatalystSplitting.kappa (t + 2)))))))) := by
  have h := Popout.popout_gate (inner_hk t) (innerInputs a b lits) ℓ β' Ψ
  rw [innerGate_eq a b lits hlits] at h
  exact h

/-- The `Z`-shift of input position `i`: `δ_i = Σ_{S ∋ i} m_S (mod 2)`. -/
def posShift {n : ℕ} (m : CatalystSplitting.Subsets n → Bool) (i : Fin n) : Bool :=
  Nat.bodd (∑ S, (decide (i ∈ S.1) && m S).toNat)

theorem phase_bodd_toNat {ι : Type*} (s : Finset ι) (c : ι → Bool) :
    phase (Nat.bodd (∑ i ∈ s, (c i).toNat)) = ∏ i ∈ s, phase (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Nat.bodd_add, Manuscript.phase_xor, ih]
    cases c a <;> simp

/-- `∏_S ∏_{i ∈ S} (-1)^{m_S c_i} = ∏_i (-1)^{δ_i c_i}`. -/
theorem prod_subsets_phase {n : ℕ} (m : CatalystSplitting.Subsets n → Bool) (c : Fin n → Bool) :
    ∏ S, ∏ i ∈ S.1, phase (m S && c i) = ∏ i, phase (posShift m i && c i) := by
  have h1 (S : CatalystSplitting.Subsets n) :
      ∏ i ∈ S.1, phase (m S && c i) = ∏ i, phase (decide (i ∈ S.1) && m S && c i) := by
    rw [← Finset.prod_subset (Finset.subset_univ S.1) (fun i _ hi => by simp [hi, phase])]
    exact Finset.prod_congr rfl fun i hi => by simp [hi]
  simp only [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hc : c i
  · simp [phase]
  · simp only [Bool.and_true, posShift]
    rw [phase_bodd_toNat]

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- The frame of an inner catalyst is `Z_{a_τ}^{δ_a} Z_{b_τ}^{δ_b}`, with
`δ_a`, `δ_b` the sums of the singlet parities over the subsets containing
position `0`, resp. `1`. -/
theorem zFrame_inner (a b : P) (lits : Fin t → Popout.Input P Q)
    (hlits : ∀ j, (lits j).prepWire = none)
    (m : CatalystSplitting.Subsets (t + 2) → Bool) (ψ : Ket P) :
    Popout.zFrame (innerInputs a b lits) m ψ = fun z =>
      phase (posShift m 0 && z a) * phase (posShift m 1 && z b) * ψ z := by
  funext z
  simp only [Popout.zFrame]
  rw [prod_subsets_phase, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [innerInputs, Fin.cons_zero, Fin.cons_succ, hlits, Fin.succ_zero_eq_one]
  simp [Popout.bit, Popout.Input.prepWire, phase]

end Inner

/-! ## K4: Bell-basis conjugation of a swap pair -/

/-- The two-wire computation behind `bellSwap_conj`. -/
theorem fin_swap (p q hb : Bool) (F : Bool → Bool → ℂ) :
    scale * ∑ b : Bool, phase (p && b) * (phase (hb && b && xor q p) *
      ∑ x : Bool, ∑ a : Bool, Teleportation.bra (xor q p) b x a * F x a) =
      if hb then F q p else F p q := by
  have hs : scale ^ 2 = 1 / 2 := by rw [sq, scale_sq]
  cases p <;> cases q <;> cases hb <;> simp [Teleportation.bra, phase] <;> ring_nf <;>
    simp only [hs] <;> ring

/-- The two-wire computation behind `bellPauli_conj`. -/
theorem fin_pauli (p q δa δb : Bool) (F : Bool → Bool → ℂ) :
    scale * ∑ b : Bool, phase (p && b) * (phase (xor (δa && b) (δb && xor q p)) *
      ∑ x : Bool, ∑ a : Bool, Teleportation.bra (xor q p) b x a * F x a) =
      phase (δb && xor p q) * F (xor p δa) (xor q δa) := by
  have hs : scale ^ 2 = 1 / 2 := by rw [sq, scale_sq]
  cases p <;> cases q <;> cases δa <;> cases δb <;> simp [Teleportation.bra, phase] <;> ring_nf <;>
    simp only [hs] <;> ring


section BellSwap

variable {W : Type*} [DecidableEq W]

/-- `U_{Bell,τ}` on the pair `(j₁, j₂)`: CNOT `j₁ → j₂`, then `H` on `j₁`.
Afterwards `j₁` carries the `X_{j₁}X_{j₂}` eigenbit `a_τ` and `j₂` the
`Z_{j₁}Z_{j₂}` eigenbit `b_τ` (the coherent Bell measurement
`Teleport.bellMeasure`). -/
def uBell (j1 j2 : W) (h : j1 ≠ j2) : Program W :=
  [⟨[.cnot j1 j2 h], by simp⟩, ⟨[.H j1], by simp⟩]

/-- `U_{Bell,τ}^†`: `H` on `j₁`, then CNOT `j₁ → j₂`. -/
def uBellInv (j1 j2 : W) (h : j1 ≠ j2) : Program W :=
  [⟨[.H j1], by simp⟩, ⟨[.cnot j1 j2 h], by simp⟩]

theorem uBell_eq_bellMeasure (j1 j2 : W) (h : j1 ≠ j2) :
    uBell j1 j2 h = Teleport.bellMeasure j1 j2 h := rfl

theorem H_act_twice (q : W) (χ : Ket W) : (Gate.H q).act ((Gate.H q).act χ) = χ := by
  funext x
  have := congrFun (Slots.H_twice (fun b => χ (Function.update x q b))) (x q)
  simpa [Gate.act, Function.update_self, Function.update_idem] using this

theorem cnot_act_twice (c q : W) (h : c ≠ q) (χ : Ket W) :
    (Gate.cnot c q h).act ((Gate.cnot c q h).act χ) = χ := by
  funext x
  exact congrArg χ (flipTargets_twice c {q} (by simpa using h) x)

theorem uBellInv_uBell (j1 j2 : W) (h : j1 ≠ j2) (ψ : Ket W) :
    run (uBellInv j1 j2 h) (run (uBell j1 j2 h) ψ) = ψ := by
  simp only [uBell, uBellInv, run_cons, run_nil, sweep_cons, sweep_nil, H_act_twice,
    cnot_act_twice]

theorem uBell_uBellInv (j1 j2 : W) (h : j1 ≠ j2) (ψ : Ket W) :
    run (uBell j1 j2 h) (run (uBellInv j1 j2 h) ψ) = ψ := by
  simp only [uBell, uBellInv, run_cons, run_nil, sweep_cons, sweep_nil, H_act_twice,
    cnot_act_twice]


/-- The basis word `y` with `j₁ := u`, `j₂ := v`. -/
def upd2 (j1 j2 : W) (y : W → Bool) (u v : Bool) : W → Bool :=
  Function.update (Function.update y j1 u) j2 v

theorem upd2_j1 (j1 j2 : W) (h : j1 ≠ j2) (y : W → Bool) (u v : Bool) :
    upd2 j1 j2 y u v j1 = u := by
  simp [upd2, Function.update_of_ne h]

theorem upd2_j2 (j1 j2 : W) (y : W → Bool) (u v : Bool) : upd2 j1 j2 y u v j2 = v := by
  simp [upd2]

theorem upd2_upd2 (j1 j2 : W) (y : W → Bool) (u v u' v' : Bool) :
    upd2 j1 j2 (upd2 j1 j2 y u v) u' v' = upd2 j1 j2 y u' v' := by
  funext w
  simp only [upd2, Function.update_apply]
  split_ifs <;> simp_all

theorem upd2_self (j1 j2 : W) (y : W → Bool) : upd2 j1 j2 y (y j1) (y j2) = y := by
  simp [upd2]

theorem run_uBell (j1 j2 : W) (h : j1 ≠ j2) (ψ : Ket W) (y : W → Bool) :
    run (uBell j1 j2 h) ψ y =
      ∑ x : Bool, ∑ a : Bool, Teleportation.bra (y j2) (y j1) x a * ψ (upd2 j1 j2 y x a) :=
  Teleport.bellMeasure_branch j1 j2 h ψ y

theorem run_uBellInv (j1 j2 : W) (h : j1 ≠ j2) (φ : Ket W) (y : W → Bool) :
    run (uBellInv j1 j2 h) φ y = scale * ∑ b : Bool,
      phase (y j1 && b) * φ (upd2 j1 j2 y b (xor (y j2) (y j1))) := by
  have e (b : Bool) : Function.update (flipTargets j1 {j2} y) j1 b =
      upd2 j1 j2 y b (xor (y j2) (y j1)) := by
    funext w
    simp only [upd2, flipTargets, Finset.mem_singleton, Function.update_apply]
    split_ifs <;> simp_all
  have e1 : flipTargets j1 {j2} y j1 = y j1 := by simp [flipTargets, h]
  simp only [uBellInv, run_cons, run_nil, sweep_cons, sweep_nil, Gate.act, Slots.H, e, e1,
    Fintype.sum_bool]
  cases y j1 <;> simp [phase, add_comm]

/-- Closed form of `U_Bell^† D U_Bell` for a diagonal `D = (-1)^{f}`. -/
theorem bell_conj (j1 j2 : W) (h : j1 ≠ j2) (f : (W → Bool) → Bool) (ψ : Ket W) (y : W → Bool) :
    run (uBellInv j1 j2 h) (phaseOp f (run (uBell j1 j2 h) ψ)) y =
      scale * ∑ b : Bool, phase (y j1 && b) * (phase (f (upd2 j1 j2 y b (xor (y j2) (y j1)))) *
        ∑ x : Bool, ∑ a : Bool, Teleportation.bra (xor (y j2) (y j1)) b x a *
          ψ (upd2 j1 j2 y x a)) := by
  rw [run_uBellInv]
  simp only [phaseOp, run_uBell, upd2_j1 j1 j2 h, upd2_j2, upd2_upd2 j1 j2]

/-- **K4, `sec:stage2`(b).** In the Bell basis of `τ = (j₁, j₂)` the swap is
the `CZ` phase `(-1)^{a_τ b_τ}` (`-1` on the singlet):
`U_Bell^† (-1)^{h a_τ b_τ} U_Bell = SWAP_τ^{h}`. -/
theorem bellSwap_conj (j1 j2 : W) (h : j1 ≠ j2) (hb : Bool) (ψ : Ket W) :
    run (uBellInv j1 j2 h) (phaseOp (fun y => hb && y j1 && y j2) (run (uBell j1 j2 h) ψ)) =
      if hb then Circuit.relabel (Equiv.swap j1 j2) ψ else ψ := by
  funext y
  rw [bell_conj]
  simp only [upd2_j1 j1 j2 h, upd2_j2]
  rw [fin_swap (y j1) (y j2) hb (fun x a => ψ (upd2 j1 j2 y x a))]
  have hs : y ∘ ⇑(Equiv.swap j1 j2) = upd2 j1 j2 y (y j2) (y j1) := by
    funext w
    simp only [Function.comp_apply, upd2, Function.update_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  cases hb
  · simp [upd2_self]
  · simp [Circuit.relabel, hs]

/-- The two-wire mask `{j₁, j₂}` switched by `δ`. -/
def pairMask (j1 j2 : W) (δ : Bool) : W → Bool :=
  fun w => δ && (decide (w = j1) || decide (w = j2))

/-- **K4, `sec:stage2`(c).** Conjugating the inner frame
`Z_{a_τ}^{δ_a} Z_{b_τ}^{δ_b}` back by `U_Bell^†` gives the Pauli
`(X_{j₁}X_{j₂})^{δ_a} (Z_{j₁}Z_{j₂})^{δ_b}` on the swap pair. -/
theorem bellPauli_conj (j1 j2 : W) (h : j1 ≠ j2) (δa δb : Bool) (ψ : Ket W) :
    run (uBellInv j1 j2 h)
        (phaseOp (fun y => xor (δa && y j1) (δb && y j2)) (run (uBell j1 j2 h) ψ)) =
      xOp (pairMask j1 j2 δa) (phaseOp (fun y => δb && xor (y j1) (y j2)) ψ) := by
  funext y
  rw [bell_conj]
  simp only [upd2_j1 j1 j2 h, upd2_j2]
  rw [fin_pauli (y j1) (y j2) δa δb (fun x a => ψ (upd2 j1 j2 y x a))]
  have hx : xorShift (pairMask j1 j2 δa) y = upd2 j1 j2 y (xor (y j1) δa) (xor (y j2) δa) := by
    funext w
    simp only [xorShift, pairMask, upd2, Function.update_apply]
    split_ifs <;> simp_all
  simp only [xOp, permuteKet, phaseOp, hx, upd2_j1 j1 j2 h, upd2_j2]
  congr 2
  cases y j1 <;> cases y j2 <;> cases δa <;> rfl

/-- Conjugation by `U_Bell` is multiplicative on diagonals. -/
theorem bell_conj_phase_xor (j1 j2 : W) (h : j1 ≠ j2) (f g : (W → Bool) → Bool) (ψ : Ket W) :
    run (uBellInv j1 j2 h) (phaseOp (fun y => xor (f y) (g y)) (run (uBell j1 j2 h) ψ)) =
      run (uBellInv j1 j2 h) (phaseOp f (run (uBell j1 j2 h)
        (run (uBellInv j1 j2 h) (phaseOp g (run (uBell j1 j2 h) ψ))))) := by
  rw [uBell_uBellInv]
  congr 1
  funext y
  simp only [phaseOp, ← mul_assoc, Manuscript.phase_xor]

end BellSwap

/-! ## K5: a Pauli on `κ_2` commutes into the fixed readout `R_B` -/

/-- One Bell pair of `R_B` under a Pauli `X^{a} Z^{b}` on its two wires. -/
theorem bra_pauli (α β xu xB au aB bu bB : Bool) :
    Teleportation.bra α β (xor xu au) (xor xB aB) * (phase (bu && xu) * phase (bB && xB)) =
      (phase (β && au) * phase (bB && xor α (xor au aB))) *
        Teleportation.bra (xor α (xor au aB)) (xor β (xor bu bB)) xu xB := by
  cases α <;> cases β <;> cases xu <;> cases xB <;> cases au <;> cases aB <;> cases bu <;>
    cases bB <;> simp [Teleportation.bra, phase]


section PauliRB

open SwitchedReadout

variable {R : Type} [Fintype R] [DecidableEq R] (K : Register R)

/-- The outcome flip of `R_B` by a Pauli `X^{a} Z^{b}`: on each pair
`(u, B u)` the `ZZ` bit (read on the odd wire) flips by `a_u ⊕ a_{B u}` and the
`XX` bit (read on the even wire) flips by `b_u ⊕ b_{B u}` (`sec:stage2`(d):
"any `X` flips its `ZZ` outcome, any `Z` flips its `XX` outcome"). -/
def flipRB (f : Frame R) (y : R → Bool) : R → Bool := fun r =>
  if K.odd r then xor (y r) (xor (f.x r) (f.x (K.B r)))
  else xor (y r) (xor (f.z r) (f.z (K.B r)))

/-- The sign picked up when `X^{a} Z^{b}` moves into `R_B`:
`∏_{u even} (-1)^{y_u a_u} (-1)^{b_{B u} y'_{B u}}` with `y' = flipRB y`. -/
noncomputable def rbSign (f : Frame R) (y : R → Bool) : ℂ :=
  ∏ u : K.Even, phase (y u.1 && f.x u.1) * phase (f.z (K.B u.1) && flipRB K f y (K.B u.1))

omit [DecidableEq R] in
theorem norm_rbSign (f : Frame R) (y : R → Bool) : ‖rbSign K f y‖ = 1 := by
  simp [rbSign, norm_phase]


/-- **K5, `sec:stage2`(d).** A Pauli `X^{a} Z^{b}` (`Frame.act`, on an
arbitrary ket, not only on one-hot words) right before the fixed Bell
readout `R_B` relabels the outcome: `⟨y| R_B X^a Z^b = s ⟨flipRB y| R_B` with
a sign `s` depending only on the labels and `y`. -/
theorem pauli_into_RB (f : Frame R) (y : R → Bool) (ψ : Ket R) :
    K.RB (f.act ψ) y = rbSign K f y * K.RB ψ (flipRB K f y) := by
  rw [Register.RB_apply, Register.RB_apply, Finset.mul_sum]
  let e : (R → Bool) ≃ (R → Bool) := (xorShift_involutive f.x).toPerm
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : xorShift f.x (e x) = x := xorShift_involutive f.x x
  rw [Frame.act_apply, hx, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [phase_dot, K.prod_pairs]
  simp only [BellMatching.amplitude, Register.pairs_false, Register.pairs_true, rbSign,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  have hu : K.odd u.1 = false := u.2
  have hBu : K.odd (K.B u.1) = true := K.odd_B_even u
  have ex (w : R) : e x w = xor (x w) (f.x w) := rfl
  simp only [ex, flipRB, hu, hBu, ite_true, ite_false, Bool.false_eq_true, K.B_invol]
  rw [bra_pauli, Bool.xor_comm (f.x (K.B u.1)) (f.x u.1)]

end PauliRB

/-! ## K6: the unswitched outer readout of `κ_2` -/

section KappaTwo

variable {k : ℕ}

/-- `B^{f}` on every register is an involution. -/
theorem blockB_twice (hk : 1 ≤ k) (f : CatalystSplitting.Subsets k → Bool)
    (ψ : Ket (CatalystSplitting.Reg k)) :
    Circuit.relabel (Popout.blockPerm fun S => (Popout.catReg hk S).B ^ (f S).toNat)
      (Circuit.relabel (Popout.blockPerm fun S => (Popout.catReg hk S).B ^ (f S).toNat) ψ) = ψ := by
  funext c
  simp only [Circuit.relabel]
  congr 1
  funext w
  obtain ⟨S, j⟩ := w
  rcases h : f S with _ | _ <;> simp [h, (Popout.catReg hk S).B_invol]

/-- `lem:catalyst`: the blocks `(B A_S)^{x_S}` return the catalyst with the gate
sign `(-1)^{x_1 ⋯ x_k}`. -/
theorem blockBA_kappa (hk : 1 ≤ k) (x : Fin k → Bool) :
    Circuit.relabel (Popout.blockPerm fun S =>
        ((Popout.catReg hk S).B * (Popout.catReg hk S).A) ^ (CatalystSplitting.parity x S.1).toNat)
      (CatalystSplitting.kappa k) =
      phase (decide (∀ i, x i = true)) • CatalystSplitting.kappa k := by
  let I : Fin k → Popout.Input (Fin k) Empty := fun i => .prepared i
  have hx : Popout.xIn I x Empty.elim = x := by
    funext i; simp [Popout.xIn, I, Popout.bit, Popout.Input.prepWire, Popout.Input.recWire,
      Popout.Input.labelBit]
  have hσ : (Popout.blockPerm fun S =>
      ((Popout.catReg hk S).B * (Popout.catReg hk S).A) ^ (CatalystSplitting.parity x S.1).toNat) =
      Popout.blockCtrl hk I x Empty.elim := by
    simp only [Popout.blockCtrl, hx]
  rw [hσ]
  funext c
  have hκ := CatalystSplitting.kappa_translate hk c (CatalystSplitting.signedShift x)
    (decide (∀ i, x i = true)) (by simpa using CatalystSplitting.sum_signedShift hk x)
  simp only [Circuit.relabel, Pi.smul_apply, smul_eq_mul]
  have e : c ∘ ⇑(Popout.blockCtrl hk I x Empty.elim) =
      fun w => c (w.1, w.2 + CatalystSplitting.signedShift x w.1) := by
    funext w
    simp only [Function.comp_apply, Popout.blockCtrl_shift, hx]
  rw [e, hκ]

/-- **K6, `sec:stage2`(b),(d).** For the prepared values `z` and the shifts
`s` (`h'`) of a gate of `D_2`, the catalyst after both swap layers
`A^{p_S(z)}` (preparation) and `A^{h'_S}` (Bell-basis inner catalysts), read
out by the fixed `R_B`, gives the gate sign `(-1)^{∏_i (z_i ⊕ s_i)}` and the
`B`-absorption sign `∏_S (-1)^{q_{0,S}(β_S) (p_S ⊕ h'_S)}` times the catalyst
overlap `⟨β|R_B|κ⟩`. -/
theorem kappaTwo_site (hk : 1 ≤ k) (z s : Fin k → Bool) (β : CatalystSplitting.Reg k → Bool) :
    (Popout.cat0 hk).RB
        (Circuit.relabel (Popout.blockPerm fun S =>
            (Popout.catReg hk S).A ^ (CatalystSplitting.parity s S.1).toNat)
          (Circuit.relabel (Popout.blockPerm fun S =>
              (Popout.catReg hk S).A ^ (CatalystSplitting.parity z S.1).toNat)
            (CatalystSplitting.kappa k))) β =
      (∏ S, phase ((Popout.catReg hk S).q0 (fun j => β (S, j)) &&
          CatalystSplitting.parity (fun i => xor (z i) (s i)) S.1)) *
        phase (decide (∀ i, xor (z i) (s i) = true)) *
        (Popout.cat0 hk).RB (CatalystSplitting.kappa k) β := by
  have h1 : Circuit.relabel (Popout.blockPerm fun S => (Popout.catReg hk S).B ^
      (CatalystSplitting.parity (fun i => xor (z i) (s i)) S.1).toNat)
      (Circuit.relabel (Popout.blockPerm fun S =>
            (Popout.catReg hk S).A ^ (CatalystSplitting.parity s S.1).toNat)
          (Circuit.relabel (Popout.blockPerm fun S =>
              (Popout.catReg hk S).A ^ (CatalystSplitting.parity z S.1).toNat)
            (CatalystSplitting.kappa k))) =
      phase (decide (∀ i, xor (z i) (s i) = true)) • CatalystSplitting.kappa k := by
    rw [← blockBA_kappa hk (fun i => xor (z i) (s i))]
    simp only [SwitchedReadout.Register.relabel_mul, Popout.blockPerm_mul]
    congr 2
    funext S
    rw [Popout.parity_xor, Popout.BA_pow]
  rw [← blockB_twice hk (fun S => CatalystSplitting.parity (fun i => xor (z i) (s i)) S.1)
    (Circuit.relabel _ _), h1]
  have e : Circuit.relabel (Popout.blockPerm fun S => (Popout.catReg hk S).B ^
      (CatalystSplitting.parity (fun i => xor (z i) (s i)) S.1).toNat)
      (phase (decide (∀ i, xor (z i) (s i) = true)) • CatalystSplitting.kappa k) =
      phase (decide (∀ i, xor (z i) (s i) = true)) • Circuit.relabel (Popout.blockPerm fun S =>
        (Popout.catReg hk S).B ^ (CatalystSplitting.parity (fun i => xor (z i) (s i)) S.1).toNat)
        (CatalystSplitting.kappa k) := rfl
  rw [e, Popout.RB_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Popout.RB_blockB]
  simp only [Bool.and_comm]
  ring

end KappaTwo

/-! ## K7: a diagonal on `W_1^{pre}` through the hop and the erasure -/

section HopErase

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A diagonal `d` on `W_1^{pre}` (second variable) of the hop branch is the
diagonal `d(x ⊕ α)` on the hop input. -/
theorem hopBranch_diag (α β : Bool) (d : Bool → ℂ) (ψ : Bool → V) :
    (fun b c => d c • Teleport.hopBranch α β ψ b c) =
      Teleport.hopBranch α β (fun x => d (xor x α) • ψ x) := by
  funext b c
  cases α <;> cases β <;> cases b <;> cases c <;>
    simp [Teleport.hopBranch, Teleport.hopIn, Teleport.omega, Teleportation.bra, smul_smul,
      mul_comm, mul_left_comm]

/-- **K7.** A diagonal `d` acting on `W_1^{pre}` before the `X`-basis erasure
moves through the hop into the input: the branch on `W_1^{post}` is
`(-1)^{αβ} 2^{-3/2} X^{β ⊕ e} Z^{α} H (d(· ⊕ α) ψ)`. -/
theorem hop_erase_diag (α β e : Bool) (d : Bool → ℂ) (ψ : Bool → V) :
    Teleport.erasePre e (fun b c => d c • Teleport.hopBranch α β ψ b c) =
      (phase (α && β) * (1 / 2 : ℂ) * scale) •
        Teleport.xOp (xor β e) (Teleport.zOp α (Teleport.hadamard (fun x => d (xor x α) • ψ x))) := by
  rw [hopBranch_diag, Teleport.shared_port_hop_erase]

end HopErase

/-! ## K8: `lem:shared-port` for a register of ports -/

section TeleportAll

/-! ### Chains of monomial steps on disjoint wires

Generic bookkeeping for `teleport_all`: programs supported on pairwise
disjoint wire sets can be interleaved, and a chain of steps each of which
acts as `Ψ ↦ c(y) Ψ(σ y)` on fresh inputs composes to a single such step. -/

section Chain

variable {W α : Type*} [DecidableEq W]

/-- All gates of `p` act inside the wire set `s`. -/
def SuppIn (p : Program W) (s : Set W) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, ∀ w ∈ g.support, w ∈ s

theorem SuppIn.append {p q : Program W} {s : Set W} (hp : SuppIn p s) (hq : SuppIn q s) :
    SuppIn (p ++ q) s := by
  intro l hl
  rcases List.mem_append.1 hl with h | h
  exacts [hp l h, hq l h]

theorem SuppIn.mono {p : Program W} {s t : Set W} (hp : SuppIn p s) (hst : s ⊆ t) :
    SuppIn p t := fun l hl g hg w hw => hst (hp l hl g hg w hw)

theorem SuppIn.flatMap {L : List α} {f : α → Program W} {s : Set W}
    (h : ∀ a ∈ L, SuppIn (f a) s) : SuppIn (L.flatMap f) s := by
  intro l hl
  obtain ⟨a, ha, hl⟩ := List.mem_flatMap.1 hl
  exact h a ha l hl

/-- Programs supported on disjoint wire sets commute. -/
theorem run_comm_of_suppIn {p q : Program W} {s t : Set W} (hp : SuppIn p s) (hq : SuppIn q t)
    (hst : Disjoint s t) (ψ : Ket W) : run (p ++ q) ψ = run (q ++ p) ψ :=
  run_comm_of_disjoint p q (fun l hl l' hl' g hg g' hg' =>
    Finset.disjoint_left.2 fun w hw hw' =>
      Set.disjoint_left.1 hst (hp l hl g hg w hw) (hq l' hl' g' hg' w hw')) ψ

/-- Interleaving: running all first stages, then all second stages, equals
running the two stages index by index, when the indices act on pairwise
disjoint wire sets. -/
theorem run_flatMap_interleave (L : List α) (P M : α → Program W) (S : α → Set W)
    (hP : ∀ a ∈ L, SuppIn (P a) (S a)) (hM : ∀ a ∈ L, SuppIn (M a) (S a))
    (hS : L.Pairwise fun a b => Disjoint (S a) (S b)) (ψ : Ket W) :
    run (L.flatMap P ++ L.flatMap M) ψ = run (L.flatMap fun a => P a ++ M a) ψ := by
  induction L generalizing ψ with
  | nil => rfl
  | cons a L ih =>
    rw [List.pairwise_cons] at hS
    have hPL : SuppIn (L.flatMap P) {w | ∃ b ∈ L, w ∈ S b} :=
      SuppIn.flatMap fun b hb => (hP b (List.mem_cons_of_mem _ hb)).mono fun w hw => ⟨b, hb, hw⟩
    have hdis : Disjoint {w | ∃ b ∈ L, w ∈ S b} (S a) :=
      Set.disjoint_left.2 fun w ⟨b, hb, hw⟩ hw' => Set.disjoint_left.1 (hS.1 b hb) hw' hw
    have hcomm := run_comm_of_suppIn hPL (hM a (by simp)) hdis
    simp only [List.flatMap_cons, List.append_assoc, run_append]
    rw [← run_append (L.flatMap P) (M a), hcomm, run_append (M a),
      ← run_append (L.flatMap P), ih (fun b hb => hP b (List.mem_cons_of_mem _ hb))
        (fun b hb => hM b (List.mem_cons_of_mem _ hb)) hS.2]

/-- The composed basis map of a chain of monomial steps. -/
def chainMap (σ : α → (W → Bool) → W → Bool) : List α → (W → Bool) → W → Bool
  | [], y => y
  | a :: L, y => σ a (chainMap σ L y)

/-- The composed coefficient of a chain of monomial steps. -/
noncomputable def chainCoef (c : α → (W → Bool) → ℂ) (σ : α → (W → Bool) → W → Bool) :
    List α → (W → Bool) → ℂ
  | [], _ => 1
  | a :: L, y => chainCoef c σ L y * c a (chainMap σ L y)

/-- A chain of steps, each acting as `Ψ ↦ c(y) Ψ(σ y)` on inputs fresh on its
resource wires `R a` and changing only its wires `S a`, acts as the composed
monomial on inputs fresh on all resource wires. -/
theorem run_flatMap_mono (L : List α) (p : α → Program W) (c : α → (W → Bool) → ℂ)
    (σ : α → (W → Bool) → W → Bool) (R S : α → Set W)
    (hstep : ∀ a ∈ L, ∀ Ψ : Ket W, (∀ q ∈ R a, Teleport.Fresh Ψ q) →
      ∀ y, run (p a) Ψ y = c a y * Ψ (σ a y))
    (hout : ∀ a ∈ L, ∀ y w, w ∉ S a → σ a y w = y w)
    (hRS : L.Pairwise fun a b => ∀ q ∈ R b, q ∉ S a)
    (Ψ : Ket W) (hΨ : ∀ a ∈ L, ∀ q ∈ R a, Teleport.Fresh Ψ q) (y : W → Bool) :
    run (L.flatMap p) Ψ y = chainCoef c σ L y * Ψ (chainMap σ L y) := by
  induction L generalizing Ψ y with
  | nil => simp [chainCoef, chainMap]
  | cons a L ih =>
    rw [List.pairwise_cons] at hRS
    have hfresh : ∀ b ∈ L, ∀ q ∈ R b, Teleport.Fresh (run (p a) Ψ) q := by
      intro b hb q hq y' hy'
      rw [hstep a (by simp) Ψ (hΨ a (by simp)) y',
        hΨ b (List.mem_cons_of_mem _ hb) q hq _ (by rw [hout a (by simp) y' q (hRS.1 b hb q hq), hy']),
        mul_zero]
    rw [List.flatMap_cons, run_append,
      ih (fun b hb => hstep b (List.mem_cons_of_mem _ hb))
        (fun b hb => hout b (List.mem_cons_of_mem _ hb)) hRS.2 _ hfresh,
      hstep a (by simp) Ψ (hΨ a (by simp))]
    simp only [chainCoef, chainMap, mul_assoc]

omit [DecidableEq W] in
theorem chainMap_out (σ : α → (W → Bool) → W → Bool) (S : α → Set W) (L : List α)
    (hout : ∀ a ∈ L, ∀ y w, w ∉ S a → σ a y w = y w) (y : W → Bool) (w : W)
    (hw : ∀ a ∈ L, w ∉ S a) : chainMap σ L y w = y w := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [chainMap]
    rw [hout a (by simp) _ w (hw a (by simp)),
      ih (fun b hb => hout b (List.mem_cons_of_mem _ hb)) (fun b hb => hw b (List.mem_cons_of_mem _ hb))]

omit [DecidableEq W] in
theorem chainMap_in (σ : α → (W → Bool) → W → Bool) (S : α → Set W) (L : List α)
    (hout : ∀ a ∈ L, ∀ y w, w ∉ S a → σ a y w = y w)
    (hloc : ∀ a ∈ L, ∀ y y' : W → Bool, (∀ w ∈ S a, y w = y' w) → ∀ w ∈ S a, σ a y w = σ a y' w)
    (hS : L.Pairwise fun a b => Disjoint (S a) (S b)) (y : W → Bool) (a : α) (ha : a ∈ L)
    (w : W) (hw : w ∈ S a) : chainMap σ L y w = σ a y w := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.pairwise_cons] at hS
    simp only [chainMap]
    rcases List.mem_cons.1 ha with rfl | ha
    · refine hloc a (by simp) _ _ (fun v hv => ?_) w hw
      exact chainMap_out σ S L (fun b hb => hout b (List.mem_cons_of_mem _ hb)) y v
        fun b hb hv' => Set.disjoint_left.1 (hS.1 b hb) hv hv'
    · rw [hout b (by simp) _ w (fun hw' => Set.disjoint_left.1 (hS.1 a ha) hw' hw)]
      exact ih (fun b hb => hout b (List.mem_cons_of_mem _ hb))
        (fun b hb => hloc b (List.mem_cons_of_mem _ hb)) hS.2 ha

omit [DecidableEq W] in
theorem chainCoef_eq (c : α → (W → Bool) → ℂ) (σ : α → (W → Bool) → W → Bool) (S : α → Set W)
    (L : List α) (hout : ∀ a ∈ L, ∀ y w, w ∉ S a → σ a y w = y w)
    (hcloc : ∀ a ∈ L, ∀ y y' : W → Bool, (∀ w ∈ S a, y w = y' w) → c a y = c a y')
    (hS : L.Pairwise fun a b => Disjoint (S a) (S b)) (y : W → Bool) :
    chainCoef c σ L y = (L.map fun a => c a y).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.pairwise_cons] at hS
    simp only [chainCoef, List.map_cons, List.prod_cons]
    rw [ih (fun b hb => hout b (List.mem_cons_of_mem _ hb))
        (fun b hb => hcloc b (List.mem_cons_of_mem _ hb)) hS.2,
      hcloc a (by simp) _ _ (fun v hv => chainMap_out σ S L
        (fun b hb => hout b (List.mem_cons_of_mem _ hb)) y v
        fun b hb hv' => Set.disjoint_left.1 (hS.1 b hb) hv hv'), mul_comm]

end Chain

/-- The named wires of the teleportation of one pair: for a `Y_0`/`Y_2` wire
`i`, the data wire `x`, the Bell port `B` and the work wire `W`; for a `Y_1`
wire `j`, the data wire `x`, the Bell port `B_1`, and the work wires
`W_1^{post}`, `W_1^{pre}`. -/
inductive PortName (ι₀ ι₁ : Type) where
  | x0 (i : ι₀)
  | b0 (i : ι₀)
  | w0 (i : ι₀)
  | x1 (j : ι₁)
  | b1 (j : ι₁)
  | post (j : ι₁)
  | pre (j : ι₁)
  deriving DecidableEq

/-- The resource (fresh) wires: all but the data wires. -/
def PortName.isResource {ι₀ ι₁ : Type} : PortName ι₀ ι₁ → Bool
  | .x0 _ | .x1 _ => false
  | _ => true

/-- The port a named wire belongs to: `inl i` for the `Y_0`/`Y_2` wire `i`,
`inr j` for the `Y_1` wire `j`. -/
def PortName.owner {ι₀ ι₁ : Type} : PortName ι₀ ι₁ → ι₀ ⊕ ι₁
  | .x0 i | .b0 i | .w0 i => .inl i
  | .x1 j | .b1 j | .post j | .pre j => .inr j

/-- All ports of a pair, `Y_0`/`Y_2` first. -/
noncomputable def portList (ι₀ ι₁ : Type) [Fintype ι₀] [Fintype ι₁] : List (ι₀ ⊕ ι₁) :=
  (Finset.univ : Finset ι₀).toList.map Sum.inl ++ (Finset.univ : Finset ι₁).toList.map Sum.inr

/-- An injective placement of the named wires into the ambient wires `W`. -/
structure Ports (W ι₀ ι₁ : Type) where
  wire : PortName ι₀ ι₁ → W
  inj : Function.Injective wire

namespace Ports

variable {W ι₀ ι₁ : Type} [DecidableEq W] [Fintype ι₀] [Fintype ι₁] (T : Ports W ι₀ ι₁)

omit [DecidableEq W] [Fintype ι₀] [Fintype ι₁] in
theorem ne {a b
 : PortName ι₀ ι₁} (h : a ≠ b) : T.wire a ≠ T.wire b := T.inj.ne h

/-- The resource preparation: `|Φ⟩` on every `(B, W)` and `|Ω⟩` on every
`(B_1, post, pre)`. -/
noncomputable def prep : Program W :=
  ((Finset.univ : Finset ι₀).toList.flatMap fun i =>
      Teleport.bellPrep (T.wire (.b0 i)) (T.wire (.w0 i)) (T.ne (by simp))) ++
    ((Finset.univ : Finset ι₁).toList.flatMap fun j =>
      Teleport.omegaPrep (T.wire (.b1 j)) (T.wire (.post j)) (T.wire (.pre j))
        (T.ne (by simp)) (T.ne (by simp)))

/-- The coherent Bell measurements of every data wire against its port. -/
noncomputable def measure : Program W :=
  ((Finset.univ : Finset ι₀).toList.flatMap fun i =>
      Teleport.bellMeasure (T.wire (.x0 i)) (T.wire (.b0 i)) (T.ne (by simp))) ++
    ((Finset.univ : Finset ι₁).toList.flatMap fun j =>
      Teleport.bellMeasure (T.wire (.x1 j)) (T.wire (.b1 j)) (T.ne (by simp)))

/-- The live input values read back from a branch `y`: the data of a `Y_0`/`Y_2`
wire is `w ⊕ α` (`w` on `W`, `α` on `B`), that of a `Y_1` wire is `c ⊕ α_1`
(`c` on `W_1^{pre}`); resource wires are `0`. -/
def inVal (y : W → Bool) : PortName ι₀ ι₁ → Bool
  | .x0 i => xor (y (T.wire (.w0 i))) (y (T.wire (.b0 i)))
  | .x1 j => xor (y (T.wire (.pre j))) (y (T.wire (.b1 j)))
  | _ => false

/-- The input basis word feeding the branch `y`: named wires carry `inVal`,
all other wires keep their value in `y`. -/
noncomputable def teleIn (y : W → Bool) : W → Bool := fun w => by
  classical exact if h : ∃ n, T.wire n = w then T.inVal y (Classical.choose h) else y w

/-- The branch amplitude of the teleportations: `½ (-1)^{β x}` per
`Y_0`/`Y_2` wire (`lem:shared-port`(a)) and
`(-1)^{αβ}/2 · (-1)^{α (b ⊕ β)} 2^{-1/2} (-1)^{x (b ⊕ β)}` per `Y_1` wire
(`lem:shared-port`(b): `X^β Z^α` on post, `X^α` on pre, then `V`). -/
noncomputable def teleCoef (y : W → Bool) : ℂ :=
  (∏ i : ι₀, (1 / 2 : ℂ) * phase (y (T.wire (.x0 i)) && T.inVal y (.x0 i))) *
    ∏ j : ι₁, (phase (y (T.wire (.b1 j)) && y (T.wire (.x1 j))) * (1 / 2 : ℂ)) *
      phase (y (T.wire (.b1 j)) && xor (y (T.wire (.post j))) (y (T.wire (.x1 j)))) * scale *
      phase (T.inVal y (.x1 j) && xor (y (T.wire (.post j))) (y (T.wire (.x1 j))))

omit [DecidableEq W] [Fintype ι₀] [Fintype ι₁] in
theorem teleIn_wire (y : W → Bool) (n : PortName ι₀ ι₁) :
    T.teleIn y (T.wire n) = T.inVal y n := by
  unfold teleIn
  split
  · next h => exact congrArg (T.inVal y) (T.inj (Classical.choose_spec h))
  · next h => exact absurd ⟨n, rfl⟩ h

/-! ### Proof of `teleport_all`: one port at a time -/

/-- The wires of the port `a`. -/
def portSet (a : ι₀ ⊕ ι₁) : Set W := {w | ∃ n : PortName ι₀ ι₁, n.owner = a ∧ T.wire n = w}

/-- The resource wires of the port `a`. -/
def resSet (a : ι₀ ⊕ ι₁) : Set W :=
  {w | ∃ n : PortName ι₀ ι₁, n.owner = a ∧ n.isResource = true ∧ T.wire n = w}

/-- The resource preparation of one port. -/
def portPrep : ι₀ ⊕ ι₁ → Program W
  | .inl i => Teleport.bellPrep (T.wire (.b0 i)) (T.wire (.w0 i)) (T.ne (by simp))
  | .inr j => Teleport.omegaPrep (T.wire (.b1 j)) (T.wire (.post j)) (T.wire (.pre j))
      (T.ne (by simp)) (T.ne (by simp))

/-- The coherent Bell measurement of one port. -/
def portMeasure : ι₀ ⊕ ι₁ → Program W
  | .inl i => Teleport.bellMeasure (T.wire (.x0 i)) (T.wire (.b0 i)) (T.ne (by simp))
  | .inr j => Teleport.bellMeasure (T.wire (.x1 j)) (T.wire (.b1 j)) (T.ne (by simp))

/-- The branch coefficient of one port (one factor of `teleCoef`). -/
noncomputable def portCoef : ι₀ ⊕ ι₁ → (W → Bool) → ℂ
  | .inl i, y => (1 / 2 : ℂ) * phase (y (T.wire (.x0 i)) && T.inVal y (.x0 i))
  | .inr j, y => (phase (y (T.wire (.b1 j)) && y (T.wire (.x1 j))) * (1 / 2 : ℂ)) *
      phase (y (T.wire (.b1 j)) && xor (y (T.wire (.post j))) (y (T.wire (.x1 j)))) * scale *
      phase (T.inVal y (.x1 j) && xor (y (T.wire (.post j))) (y (T.wire (.x1 j))))

/-- The input word of one port's branch. -/
def portMap : ι₀ ⊕ ι₁ → (W → Bool) → W → Bool
  | .inl i, y => Function.update (Function.update (Function.update y (T.wire (.b0 i)) false)
      (T.wire (.w0 i)) false) (T.wire (.x0 i)) (T.inVal y (.x0 i))
  | .inr j, y => Function.update
      (Teleport.zero3 (T.wire (.b1 j)) (T.wire (.post j)) (T.wire (.pre j)) y)
      (T.wire (.x1 j)) (T.inVal y (.x1 j))

theorem prep_eq : T.prep = (portList ι₀ ι₁).flatMap T.portPrep := by
  simp only [prep, portList, List.flatMap_append, List.flatMap_map]
  rfl

theorem measure_eq : T.measure = (portList ι₀ ι₁).flatMap T.portMeasure := by
  simp only [measure, portList, List.flatMap_append, List.flatMap_map]
  rfl

omit [DecidableEq W] in
theorem portList_pairwise : (portList ι₀ ι₁).Pairwise fun a b => a ≠ b := by
  have : (portList ι₀ ι₁).Nodup := by
    refine List.nodup_append.2 ⟨(Finset.nodup_toList _).map Sum.inl_injective,
      (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨j, -, rfl⟩ := hb
    simp
  exact this

omit [DecidableEq W] [Fintype ι₀] [Fintype ι₁] in
theorem portSet_disjoint {a b : ι₀ ⊕ ι₁} (h : a ≠ b) : Disjoint (T.portSet a) (T.portSet b) := by
  refine Set.disjoint_left.2 fun w ⟨n, hn, hw⟩ ⟨n', hn', hw'⟩ => h ?_
  rw [← hn, ← hn', T.inj (hw.trans hw'.symm)]

omit [DecidableEq W] [Fintype ι₀] [Fintype ι₁] in
theorem mem_portSet (n : PortName ι₀ ι₁) : T.wire n ∈ T.portSet n.owner := ⟨n, rfl, rfl⟩

omit [DecidableEq W] [Fintype ι₀] [Fintype ι₁] in
theorem resSet_sub (a : ι₀ ⊕ ι₁) : T.resSet a ⊆ T.portSet a :=
  fun _ ⟨n, hn, _, hw⟩ => ⟨n, hn, hw⟩

omit [Fintype ι₀] [Fintype ι₁] in
theorem portPrep_supp (a : ι₀ ⊕ ι₁) : SuppIn (T.portPrep a) (T.portSet a) := by
  intro l hl g hg w hw
  cases a with
  | inl i =>
    simp only [portPrep, Teleport.bellPrep, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
      rcases hw with rfl | rfl <;> first | exact T.mem_portSet (.b0 i) | exact T.mem_portSet (.w0 i)
  | inr j =>
    simp only [portPrep, Teleport.omegaPrep, czLayers, serial, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      rcases hg with rfl | rfl <;>
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
      rcases hw with rfl | rfl <;>
      first | exact T.mem_portSet (.b1 j) | exact T.mem_portSet (.post j) | exact T.mem_portSet (.pre j)

omit [Fintype ι₀] [Fintype ι₁] in
theorem portMeasure_supp (a : ι₀ ⊕ ι₁) : SuppIn (T.portMeasure a) (T.portSet a) := by
  intro l hl g hg w hw
  cases a with
  | inl i =>
    simp only [portMeasure, Teleport.bellMeasure, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
      rcases hw with rfl | rfl <;>
      first | exact T.mem_portSet (.x0 i) | exact T.mem_portSet (.b0 i)
  | inr j =>
    simp only [portMeasure, Teleport.bellMeasure, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
      rcases hw with rfl | rfl <;>
      first | exact T.mem_portSet (.x1 j) | exact T.mem_portSet (.b1 j)

omit [Fintype ι₀] [Fintype ι₁] in
/-- One port: `lem:shared-port`(a) (`bell_circuit`) or (b) (`hop_circuit`)
as a monomial step. -/
theorem port_step (a : ι₀ ⊕ ι₁) (Ψ : Ket W) (hR : ∀ q ∈ T.resSet a, Teleport.Fresh Ψ q)
    (y : W → Bool) :
    run (T.portPrep a ++ T.portMeasure a) Ψ y = T.portCoef a y * Ψ (T.portMap a y) := by
  cases a with
  | inl i =>
    have k := Teleport.bell_circuit (T.wire (.x0 i)) (T.wire (.b0 i)) (T.wire (.w0 i))
      (T.ne (by simp)) (T.ne (by simp)) (T.ne (by simp)) Ψ
      (hR _ ⟨.b0 i, rfl, rfl, rfl⟩) (hR _ ⟨.w0 i, rfl, rfl, rfl⟩) y
    simp only [Teleport.bellCircuit] at k
    simp only [portPrep, portMeasure, k, portCoef, portMap, inVal, Pi.smul_apply, Teleport.xOp,
      Teleport.zOp, smul_eq_mul, mul_assoc]
  | inr j =>
    have k := Teleport.hop_circuit (T.wire (.x1 j)) (T.wire (.b1 j)) (T.wire (.post j))
      (T.wire (.pre j)) (T.ne (by simp)) (T.ne (by simp)) (T.ne (by simp)) (T.ne (by simp))
      (T.ne (by simp)) (T.ne (by simp)) Ψ
      (hR _ ⟨.b1 j, rfl, rfl, rfl⟩) (hR _ ⟨.post j, rfl, rfl, rfl⟩) (hR _ ⟨.pre j, rfl, rfl, rfl⟩) y
    simp only [Teleport.hopCircuit] at k
    simp only [portPrep, portMeasure, k, portCoef, portMap, inVal, Pi.smul_apply, Teleport.xPost,
      Teleport.zPost, Teleport.xPre, Teleport.hopIso, Teleport.live, smul_eq_mul]
    ring

omit [Fintype ι₀] [Fintype ι₁] in
theorem portMap_out (a : ι₀ ⊕ ι₁) (y : W → Bool) (w : W) (hw : w ∉ T.portSet a) :
    T.portMap a y w = y w := by
  cases a with
  | inl i =>
    have h1 : w ≠ T.wire (.x0 i) := fun h => hw (h ▸ T.mem_portSet (.x0 i))
    have h2 : w ≠ T.wire (.b0 i) := fun h => hw (h ▸ T.mem_portSet (.b0 i))
    have h3 : w ≠ T.wire (.w0 i) := fun h => hw (h ▸ T.mem_portSet (.w0 i))
    simp [portMap, Function.update_of_ne, h1, h2, h3]
  | inr j =>
    have h1 : w ≠ T.wire (.x1 j) := fun h => hw (h ▸ T.mem_portSet (.x1 j))
    have h2 : w ≠ T.wire (.b1 j) := fun h => hw (h ▸ T.mem_portSet (.b1 j))
    have h3 : w ≠ T.wire (.post j) := fun h => hw (h ▸ T.mem_portSet (.post j))
    have h4 : w ≠ T.wire (.pre j) := fun h => hw (h ▸ T.mem_portSet (.pre j))
    simp [portMap, Teleport.zero3, Function.update_of_ne, h1, h2, h3, h4]

omit [Fintype ι₀] [Fintype ι₁] in
theorem portMap_loc (a : ι₀ ⊕ ι₁) (y y' : W → Bool) (h : ∀ w ∈ T.portSet a, y w = y' w)
    (w : W) (hw : w ∈ T.portSet a) : T.portMap a y w = T.portMap a y' w := by
  cases a with
  | inl i =>
    simp only [portMap, inVal, Function.update_apply,
      h _ (T.mem_portSet (.w0 i)), h _ (T.mem_portSet (.b0 i)), h w hw]
  | inr j =>
    simp only [portMap, inVal, Teleport.zero3, Function.update_apply,
      h _ (T.mem_portSet (.pre j)), h _ (T.mem_portSet (.b1 j)), h w hw]

omit [DecidableEq W] [Fintype ι₀] [Fintype ι₁] in
theorem portCoef_loc (a : ι₀ ⊕ ι₁) (y y' : W → Bool) (h : ∀ w ∈ T.portSet a, y w = y' w) :
    T.portCoef a y = T.portCoef a y' := by
  cases a with
  | inl i =>
    simp only [portCoef, inVal, h _ (T.mem_portSet (.x0 i)), h _ (T.mem_portSet (.w0 i)),
      h _ (T.mem_portSet (.b0 i))]
  | inr j =>
    simp only [portCoef, inVal, h _ (T.mem_portSet (.x1 j)), h _ (T.mem_portSet (.b1 j)),
      h _ (T.mem_portSet (.post j)), h _ (T.mem_portSet (.pre j))]

omit [Fintype ι₀] [Fintype ι₁] in
theorem portMap_wire (y : W → Bool) (n : PortName ι₀ ι₁) :
    T.portMap n.owner y (T.wire n) = T.inVal y n := by
  cases n <;>
    simp [portMap, PortName.owner, Teleport.zero3, T.inj.eq_iff, inVal]

omit [DecidableEq W] in
theorem mem_portList (a : ι₀ ⊕ ι₁) : a ∈ (portList ι₀ ι₁) := by
  cases a <;> simp [portList]

/-- **K8, `lem:shared-port` (a)+(b) for all ports of a pair.** Preparing all
resources on fresh wires and then Bell-measuring every data wire against its
port gives, on every branch `y` (raw bits `β = y x`, `α = y B`), the input
amplitude at `teleIn y` times `teleCoef y`: the data moved onto `W` with
frame `X^α Z^β` (`Y_0`, `Y_2`) and onto `(post, pre)` through `V` with frame
`X^β Z^α ⊗ X^α` (`Y_1`). -/
theorem teleport_all (Ψ : Ket W)
    (hfresh : ∀ n : PortName ι₀ ι₁, n.isResource = true → Teleport.Fresh Ψ (T.wire n))
    (y : W → Bool) :
    run (T.prep ++ T.measure) Ψ y = T.teleCoef y * Ψ (T.teleIn y) := by
  have hS : (portList ι₀ ι₁).Pairwise fun a b => Disjoint (T.portSet a) (T.portSet b) :=
    portList_pairwise.imp fun h => T.portSet_disjoint h
  have hRS : (portList ι₀ ι₁).Pairwise fun a b => ∀ q ∈ T.resSet b, q ∉ T.portSet a :=
    hS.imp fun h q hq hq' => Set.disjoint_left.1 h hq' (T.resSet_sub _ hq)
  rw [prep_eq, measure_eq, run_flatMap_interleave (portList ι₀ ι₁) T.portPrep T.portMeasure T.portSet
      (fun a _ => T.portPrep_supp a) (fun a _ => T.portMeasure_supp a) hS,
    run_flatMap_mono (portList ι₀ ι₁) _ T.portCoef T.portMap T.resSet T.portSet
      (fun a _ => T.port_step a) (fun a _ => T.portMap_out a) hRS Ψ
      (fun a _ q ⟨n, _, hn, hq⟩ => hq ▸ hfresh n hn) y,
    chainCoef_eq T.portCoef T.portMap T.portSet (portList ι₀ ι₁) (fun a _ => T.portMap_out a)
      (fun a _ => T.portCoef_loc a) hS]
  congr 1
  · simp only [portList, List.map_append, List.map_map, List.prod_append, Function.comp_def,
      Finset.prod_map_toList, teleCoef, portCoef]
  · congr 1
    funext w
    by_cases hw : ∃ n, T.wire n = w
    · obtain ⟨n, rfl⟩ := hw
      rw [chainMap_in T.portMap T.portSet (portList ι₀ ι₁) (fun a _ => T.portMap_out a)
        (fun a _ => T.portMap_loc a) hS y n.owner (mem_portList _) _ (T.mem_portSet n),
        portMap_wire, teleIn_wire]
    · rw [chainMap_out T.portMap T.portSet (portList ι₀ ι₁) (fun a _ => T.portMap_out a) y w
        (fun a _ ⟨n, _, hn⟩ => hw ⟨n, hn⟩)]
      unfold teleIn
      simp [hw]

end Ports

end TeleportAll

/-! ## K9: the copy encoder `E_p` -/

section Encode

open NativeSlots

/-- **K9, `lem:count` invariant (a).** A record wire read by `p = k + 1`
receivers is encoded early: `E_p = H^{⊗p} R_p H` (`NativeSlots.encode`) on the
live wire and `k` fresh copies, then a diagonal reading the parity of all
copies, then `H` on every copy. The result is `R_p H D |f⟩`: the branch with
no copies (`D` reading the live wire, `H`, projection) copied onto all `p`
wires. No scalar appears (`E_p` is unitary). -/
theorem encode_branch (k : ℕ) (g : Bool → Bool) (f : Bool → ℂ) :
    run (hadamards k)
        (phaseOp (fun x => g (Bank.eval (parityBank k) x)) (run (NativeSlots.encode k) (input k f))) =
      lift k (Slots.repeatBit k (Slots.H (Slots.diagonal g f))) := by
  rw [NativeSlots.encode_exact]
  have e1 : phaseOp (fun x => g (Bank.eval (parityBank k) x)) (lift k (Slots.encode k f)) =
      lift k (Slots.diagonal (g ∘ Slots.parity k) (Slots.encode k f)) := by
    funext x
    simp only [phaseOp, lift, Function.comp_apply, Slots.diagonal, parityBank_eval]
  rw [e1, hadamards_exact]
  have hd {α : Type} (F : α → ℂ) : Slots.diagonal (fun _ => false) F = F := by
    funext a; simp [Slots.diagonal, phase]
  have := Slots.slot_identity k g (fun _ => false) f
  have hc : ((fun _ => false) ∘ Slots.copies k : Bool → Bool) = fun _ => false := rfl
  rw [hc, hd, hd] at this
  rw [this]

theorem repeatBit_copies (k : ℕ) (F : Bool → ℂ) (b : Bool) :
    Slots.repeatBit k F (Slots.copies k b) = F b := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    change Slots.repeatBit k (fun c => if b = c then F c else 0) (Slots.copies k b) = F b
    rw [ih]
    simp

/-- **K9, `encode_agree`.** On a nonzero branch every copy carries the value
of its source. -/
theorem encode_agree (k : ℕ) (F : Bool → ℂ) (w : Slots.Word k)
    (h : Slots.repeatBit k F w ≠ 0) : ∃ b, w = Slots.copies k b := by
  induction k generalizing F with
  | zero => exact ⟨w, rfl⟩
  | succ k ih =>
    obtain ⟨b, w'⟩ := w
    change Slots.repeatBit k (fun c => if b = c then F c else 0) w' ≠ 0 at h
    obtain ⟨c, rfl⟩ := ih _ w' h
    rw [repeatBit_copies] at h
    by_cases e : b = c
    · subst e; exact ⟨b, rfl⟩
    · simp [e] at h

end Encode

/-! ## K10: label targets and regression checks -/

section Label

/-- **K10** (`sec:full-merge`, label targets): `⟨w| H (-1)^{v t} H |0⟩ = [w = v]`
on one target wire `t`. -/
theorem label_write (v w : Bool) :
    ∑ t : Bool, (scale * phase (v && t)) * (scale * phase (t && w)) = if w = v then 1 else 0 := by
  have h := scale_sq
  cases v <;> cases w <;> simp [phase] <;> linear_combination 2 * h

variable {A B : Type*} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
/-- **K10, register form** (`Basic.hadamard_write`)
: on the slice where the
targets read `w`, the written state is nonzero only if `w = v(a)`. -/
theorem label_write_register (v : (A → Bool) → B → Bool) (φ : Ket A) (a : A → Bool)
    (w : B → Bool) :
    written v φ (Sum.elim a w) = if w = v a then φ a else 0 := by
  unfold written
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  by_cases h : w = v a <;> simp [h]

/-- Regression: the label write on a computational-basis label `v`
(`lab_write`). -/
theorem lab_write (v : Bool) :
    ∑ t : Bool, (scale * phase (v && t)) * (scale * phase (t && v)) = 1 := by
  simpa using label_write v v

/-- Regression: the hop of `lem:shared-port`(b) on a basis input `|v⟩`
(`hop_teleport`): the pre copy holds `v ⊕ α`, and the sign is
`(-1)^{αβ} (-1)^{α (b ⊕ β)} (-1)^{v (b ⊕ β)}`. -/
theorem hop_teleport (α β v b c : Bool) :
    Teleport.hopBranch α β (fun x => if x = v then (1 : ℂ) else 0) b c =
      if c = xor v α then
        (1 / 2 : ℂ) * scale * phase (α && β) * phase (α && xor b β) * phase (v && xor b β)
      else 0 := by
  cases α <;> cases β <;> cases v <;> cases b <;> cases c <;>
    simp [Teleport.hopBranch, Teleport.hopIn, Teleport.omega, Teleportation.bra, phase] <;> ring

end Label

end DepthReduction.Manuscript.Kernels
