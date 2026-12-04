module

public import DepthReduction.Manuscript.Catalyst
public import DepthReduction.Manuscript.SwitchedReadout

/-! # The catalytic pop-out (`lem:popout`)

Formalization of `lem:popout` (counting.tex, `sec:catalyst`) for one
monomial gate `(-1)^{x_1 ⋯ x_k}` (`k ≥ 1`) whose inputs are of the three kinds
of the lemma (`Input`):

* prepared: `x_i = z_i`, a wire of `P` in the computational basis;
* record: `x_i = z_i ⊕ ℓ_i`, `ℓ_i` the record on a wire of `Q` read out right
  after its own Hadamard (`H_Q`), `z_i` a prepared wire or `0`;
* label: `x_i = z_i ⊕ v_i`, `v_i` a fixed classical bit.

The gate is replaced by its catalyst (`lem:catalyst`): one one-hot register
`κ_S` on the wires `e_j`, `j ∈ ℤ_{2^k}`, per nonempty `S ⊆ [k]` (`catReg`, a
`SwitchedReadout.Register` with `B(j) = 1 - j` and `A_S = A_±`), and the
blocks `(B A_S)^{x_S}` (`blocksOp`), consumed by the Bell readouts `R_B`.

Main results.
* `popout`: (a)–(d) as one fixed-transcript branch identity, for an arbitrary
  (entangled) state `Φ` of the prepared, pre-Hadamard record and catalyst
  wires, every record transcript `ℓ` and every raw Bell outcome `β'`.
* `prep_commute` (a), `record_popout` (b, `ZH = HX`), `labelPhase_UF` (c),
  `q0_raw`, `sign_singlet`, `branchSign_noLabel` (d).
* `blocks_tensor`: the blocks implement the gate on `Ψ ⊗ |κ⟩`
  (`lem:catalyst` for these inputs); `popout_gate`: the branch identity with
  the catalyst in place, whose scalar `⟨β'|R_B|κ⟩ · sign` is independent of the
  data.
* `catalyst_wires`, `card_switchEdges`, `card_subsets_mem`,
  `record_monomials`: the counts of (e).

Generic tools: `combined` puts registers side by side (with a per-register
switch of the swap layer), `phase_q0_combined`, `phase_dq_combined`, and the
selective Bell eigenbra identity `RB_blockB`.

Conventions and deviations. Kets are amplitude functions, operators act as in
`Manuscript.Basic` and `Manuscript.SwitchedReadout`; the wire type is
`(P ⊕ Q) ⊕ Reg k` (`Wires`). The Hadamards `H_Q` and the Bell readout `R_B`
are the native/`SwitchedReadout` ones; the controlled swaps, `U_F`, the
diagonal switches and the Pauli frame are operators on amplitude functions
(not compiled to the native gate set, which has no `CZ` or controlled swap).
Catalyst-side operators controlled by the prepared wires are applied slice by
slice (`catOp`: `I ⊗ O(z)` on each prepared basis state). Projections on the
records and Bell outcomes are evaluations of slices (`branchIn`,
`branchOut`), giving kets on the prepared wires. The paper's hypothesis that
the record wires are distinct is not needed (repeated wires just repeat the
flips); the arity `k ≥ 1` is an explicit hypothesis.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Popout

open Circuit Slots SwitchedReadout

/-! ## Registers side by side -/

section Combined

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- The block-diagonal permutation `(S, j) ↦ (S, σ_S j)` of `ι × R`. -/
def blockPerm (σ : ι → Equiv.Perm R) : Equiv.Perm (ι × R) where
  toFun u := (u.1, σ u.1 u.2)
  invFun u := (u.1, (σ u.1).symm u.2)
  left_inv u := by simp
  right_inv u := by simp

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
@[simp] theorem blockPerm_apply (σ : ι → Equiv.Perm R) (u : ι × R) :
    blockPerm σ u = (u.1, σ u.1 u.2) := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
@[simp] theorem blockPerm_symm_apply (σ : ι → Equiv.Perm R) (u : ι × R) :
    (blockPerm σ).symm u = (u.1, (σ u.1).symm u.2) := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
theorem blockPerm_mul (σ τ : ι → Equiv.Perm R) :
    blockPerm σ * blockPerm τ = blockPerm (fun S => σ S * τ S) := by
  ext u <;> rfl

/-- The registers `κ_S` (`S ∈ ι`) side by side as one register on `ι × R`:
the matching is `∏_S B_S` and the swap layer is `∏_S A_S^{c_S}` for a switch
vector `c`. -/
def combined (K : ι → Register R) (c : ι → Bool) : Register (ι × R) where
  odd u := (K u.1).odd u.2
  B := blockPerm fun S => (K S).B
  A := blockPerm fun S => (K S).A ^ (c S).toNat
  B_invol u := by simp [(K u.1).B_invol]
  A_invol u := by simp [(K u.1).A_pow_invol]
  B_odd u := by simp [(K u.1).B_odd]
  A_odd u := by simp [(K u.1).A_pow_odd]

/-- `(-1)^{q_0} = ∏_S (-1)^{q_{0,S}}` for registers side by side. -/
theorem phase_q0_combined (K : ι → Register R) (c : ι → Bool) (z : ι × R → Bool) :
    phase ((combined K c).q0 z) = ∏ S, phase ((K S).q0 (fun j => z (S, j))) := by
  simp only [Register.q0, Register.qEdges_matchEdges, CatalystSplitting.phase_bodd,
    Finset.sum_filter]
  rw [Fintype.sum_prod_type, ← Finset.prod_pow_eq_pow_sum]
  rfl

/-- `(-1)^{Δq} = ∏_S (-1)^{c_S Δq_S}` for registers side by side with switch
vector `c`. -/
theorem phase_dq_combined (K : ι → Register R) (c : ι → Bool) (z : ι × R → Bool) :
    phase ((combined K c).dq z) = ∏ S, phase (c S && (K S).dq (fun j => z (S, j))) := by
  rw [Register.dq, Manuscript.phase_xor, ← Register.q0_comp_A, phase_q0_combined,
    phase_q0_combined, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun S _ => ?_
  have h := (K S).q0_comp_A_pow (c S) (fun j => z (S, j))
  have e : (fun j => (z ∘ ⇑(combined K c).A) (S, j)) =
      (fun j => z (S, j)) ∘ ⇑((K S).A ^ (c S).toNat) := rfl
  rw [e, h, Manuscript.phase_xor]
  cases (K S).q0 (fun j => z (S, j)) <;> simp [phase]

private theorem prod_pairs_mask (K : ι → Register R) (c f : ι → Bool) (y : ι × R → Bool) :
    ∏ u : (combined K c).Even,
        (if f u.1.1 then phase (y ((combined K c).B u.1) && y u.1) else 1) =
      ∏ S, phase (f S && (K S).q0 (fun j => y (S, j))) := by
  have h := (combined K c).phase_q0 (fun u => f u.1 && y u)
  rw [phase_q0_combined] at h
  have lhs : ∀ u : (combined K c).Even,
      (if f u.1.1 then phase (y ((combined K c).B u.1) && y u.1) else 1) =
        phase ((f u.1.1 && y u.1) && (f ((combined K c).B u.1).1 &&
          y ((combined K c).B u.1))) := by
    intro u
    cases hf : f u.1.1
    · simp [phase]
    · simp [combined, hf, Bool.and_comm]
  rw [Finset.prod_congr rfl fun u _ => lhs u, ← h]
  refine Finset.prod_congr rfl fun S _ => ?_
  cases hf : f S
  · simp only [hf, Bool.false_and]
    simp [Register.q0, qEdges, phase]
  · simp [hf]

/-- **Selective Bell eigenbras.** Swapping the pairs of `B` on the registers
`S` with `f_S = 1` multiplies `⟨β'| R_B` by `∏_S (-1)^{f_S q_{0,S}(β'_S)}`
(the per-register form of `lem:catalyst-bell`). -/
theorem RB_blockB (K : ι → Register R) (c f : ι → Bool) (β' : ι × R → Bool)
    (ψ : Ket (ι × R)) :
    (combined K c).RB (relabel (blockPerm fun S => (K S).B ^ (f S).toNat) ψ) β' =
      (∏ S, phase (f S && (K S).q0 (fun j => β' (S, j)))) * (combined K c).RB ψ β' := by
  set σ := blockPerm fun S => (K S).B ^ (f S).toNat
  have σinv (u : ι × R) : σ (σ u) = u := by
    obtain ⟨S, j⟩ := u
    cases h : f S <;> simp [σ, h, (K S).B_invol]
  rw [Register.RB_apply, Register.RB_apply, Finset.mul_sum]
  let e : (ι × R → Bool) ≃ (ι × R → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  have he (x : ι × R → Bool) : e x = x ∘ σ := by
    funext r; simp [e, Equiv.arrowCongr_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [relabel, he]
  have hx : (x ∘ σ) ∘ σ = x := by funext r; simp [σinv]
  rw [hx, ← mul_assoc]
  refine congrArg (· * ψ x) ?_
  rw [← prod_pairs_mask K c f β']
  simp only [BellMatching.amplitude, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  obtain ⟨⟨S, j⟩, hu⟩ := u
  simp only [Register.pairs_false, Register.pairs_true, Function.comp_apply]
  cases hf : f S
  · simp [σ, hf, combined]
  · simp only [σ, combined, blockPerm_apply, hf, Bool.toNat_true, pow_one, ite_true,
      (K S).B_invol]
    exact Teleportation.swap_bra _ _ _ _

end Combined

/-! ## The catalyst registers `κ_S` -/

section CatalystRegister

variable {k : ℕ}

theorem two_dvd_pow (hk : 1 ≤ k) : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)

/-- The parity of a wire `e_j` of `κ_S` (`j ∈ ℤ_N`, `N = 2^k`): `j mod 2`. -/
def oddBit (hk : 1 ≤ k) (j : ZMod (2 ^ k)) : Bool :=
  decide (ZMod.castHom (two_dvd_pow hk) (ZMod 2) j = 1)

/-- The catalyst register `κ_S` of `lem:catalyst` as a register of
`lem:switched-readout`: wires `e_j`, `j ∈ ℤ_{2^k}`, with parity `j mod 2`,
the matching `B(j) = 1 - j` and the swap layer `A_S = A_±` (`A_+(j) = -j` for
`|S|` odd, `A_-(j) = 2 - j` for `|S|` even). -/
def catReg (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) : Register (ZMod (2 ^ k)) where
  odd := oddBit hk
  B := CatalystSplitting.Bperm
  A := CatalystSplitting.Aperm (decide (Odd S.1.card))
  B_invol := DepthReduction.Catalyst.B_involution
  A_invol := DepthReduction.Catalyst.A_involution _
  B_odd j := by
    change decide (ZMod.castHom _ (ZMod 2) (1 - j) = 1) = !decide (ZMod.castHom _ (ZMod 2) j = 1)
    rw [map_sub, map_one]
    generalize ZMod.castHom (two_dvd_pow hk) (ZMod 2) j = a
    revert a; decide
  A_odd j := by
    change decide (ZMod.castHom _ (ZMod 2) (DepthReduction.Catalyst.A _ j) = 1) =
      decide (ZMod.castHom _ (ZMod 2) j = 1)
    simp only [DepthReduction.Catalyst.A]
    split_ifs
    · rw [map_sub, map_zero]
      generalize ZMod.castHom (two_dvd_pow hk) (ZMod 2) j = a
      revert a; decide
    · rw [map_sub, map_ofNat]
      generalize ZMod.castHom (two_dvd_pow hk) (ZMod 2) j = a
      revert a; decide

theorem catReg_A_apply (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) (j : ZMod (2 ^ k)) :
    (catReg hk S).A j = CatalystSplitting.A_S S.1 j := rfl

theorem catReg_B_apply (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) (j : ZMod (2 ^ k)) :
    (catReg hk S).B j = DepthReduction.Catalyst.B j := rfl

/-- All `2^k - 1` catalyst registers side by side, on the catalyst wires
`Reg k = {S} × ℤ_{2^k}`, with switch vector `c` (the swap layer is
`∏_S A_S^{c_S}`). -/
abbrev cat (hk : 1 ≤ k) (c : CatalystSplitting.Subsets k → Bool) :
    Register (CatalystSplitting.Reg k) :=
  combined (catReg hk) c

/-- The catalyst registers without switch (`c = 0`); its Bell readout `R_B`,
`H_odd`, `q_0` do not depend on the switch (`RB_cat`). -/
abbrev cat0 (hk : 1 ≤ k) : Register (CatalystSplitting.Reg k) := cat hk fun _ => false

theorem RB_cat (hk : 1 ≤ k) (c : CatalystSplitting.Subsets k → Bool) :
    (cat hk c).RB = (cat0 hk).RB := rfl

theorem hOdd_cat (hk : 1 ≤ k) (c : CatalystSplitting.Subsets k → Bool) :
    (cat hk c).hOdd = (cat0 hk).hOdd := rfl

theorem q0_cat (hk : 1 ≤ k) (c : CatalystSplitting.Subsets k → Bool) :
    (cat hk c).q0 = (cat0 hk).q0 := rfl

end CatalystRegister

/-! ## The three kinds of inputs and their parities -/

/-- An input `x_i` of the monomial gate (`lem:popout`):
* `prepared p`: `x_i = z_p`, a prepared wire in the computational basis;
* `record z q`: `x_i = z_i ⊕ ℓ_q`, where `ℓ_q` is the record on the wire `q`
  (read out after its own Hadamard) and `z_i` is the prepared wire `z`
  (`some p`) or `0` (`none`);
* `label z v`: `x_i = z_i ⊕ v`, with a fixed classical label bit `v`. -/
inductive Input (P Q : Type) where
  | prepared (p : P)
  | record (z : Option P) (q : Q)
  | label (z : Option P) (v : Bool)

namespace Input

variable {P Q : Type}

/-- The prepared wire of an input, if any. -/
def prepWire : Input P Q → Option P
  | prepared p => some p
  | record z _ => z
  | label z _ => z

/-- The record wire of an input, if any. -/
def recWire : Input P Q → Option Q
  | record _ q => some q
  | _ => none

/-- The label bit of an input (`0` unless it is a label input). -/
def labelBit : Input P Q → Bool
  | label _ v => v
  | _ => false

end Input

/-- The value of an optional wire: `f a` for `some a`, `0` for `none`. -/
def bit {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | some a => f a
  | none => false

section Inputs

variable {k : ℕ} {P Q : Type}

/-- The gate input `x_i = z_i ⊕ ℓ_i ⊕ v_i` for prepared values `z` and record
values `ℓ`. -/
def xIn (I : Fin k → Input P Q) (z : P → Bool) (ℓ : Q → Bool) (i : Fin k) : Bool :=
  xor (xor (bit (I i).prepWire z) (bit (I i).recWire ℓ)) (I i).labelBit

/-- The prepared parity `p_S(z)`. -/
def pS (I : Fin k → Input P Q) (z : P → Bool) (S : CatalystSplitting.Subsets k) : Bool :=
  CatalystSplitting.parity (fun i => bit (I i).prepWire z) S.1

/-- The record parity `h_S(ℓ)`. -/
def hS (I : Fin k → Input P Q) (ℓ : Q → Bool) (S : CatalystSplitting.Subsets k) : Bool :=
  CatalystSplitting.parity (fun i => bit (I i).recWire ℓ) S.1

/-- The label parity `g_S(v)`. -/
def gS (I : Fin k → Input P Q) (S : CatalystSplitting.Subsets k) : Bool :=
  CatalystSplitting.parity (fun i => (I i).labelBit) S.1

/-- The switch bit `h_S(ℓ) ⊕ g_S(v)`. -/
def switch (I : Fin k → Input P Q) (ℓ : Q → Bool) (S : CatalystSplitting.Subsets k) : Bool :=
  xor (hS I ℓ S) (gS I S)

theorem parity_xor (a b : Fin k → Bool) (S : Finset (Fin k)) :
    CatalystSplitting.parity (fun i => xor (a i) (b i)) S =
      xor (CatalystSplitting.parity a S) (CatalystSplitting.parity b S) := by
  induction S using Finset.induction_on with
  | empty => simp [CatalystSplitting.parity_empty]
  | insert x S hx ih =>
    rw [CatalystSplitting.parity_insert _ hx, CatalystSplitting.parity_insert _ hx,
      CatalystSplitting.parity_insert _ hx, ih]
    cases a x <;> cases b x <;> simp

/-- `(-1)^{p_S(a) d} = ∏_{i ∈ S} (-1)^{a_i d}`. -/
theorem phase_parity_and (a : Fin k → Bool) (S : Finset (Fin k)) (d : Bool) :
    phase (CatalystSplitting.parity a S && d) = ∏ i ∈ S, phase (a i && d) := by
  induction S using Finset.induction_on with
  | empty => simp [CatalystSplitting.parity_empty, phase]
  | insert x S hx ih =>
    rw [CatalystSplitting.parity_insert _ hx, Finset.prod_insert hx, ← ih, ← Manuscript.phase_xor]
    cases a x <;> cases d <;> simp

/-- The control of the block `S` is `x_S = p_S(z) ⊕ h_S(ℓ) ⊕ g_S(v)`. -/
theorem parity_xIn (I : Fin k → Input P Q) (z : P → Bool) (ℓ : Q → Bool)
    (S : CatalystSplitting.Subsets k) :
    CatalystSplitting.parity (xIn I z ℓ) S.1 = xor (pS I z S) (switch I ℓ S) := by
  unfold xIn pS switch hS gS
  rw [parity_xor, parity_xor, Bool.xor_assoc]

end Inputs

/-! ## Hadamard kernels on sums of wire sets -/

section Kernel

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem sum_elim_sum (f : (A ⊕ B → Bool) → ℂ) :
    ∑ y, f y = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

omit [DecidableEq A] [DecidableEq B] in
theorem hKernel_elim (s : A ⊕ B → Bool) (a a' : A → Bool) (b b' : B → Bool) :
    hKernel s (Sum.elim a b) (Sum.elim a' b') =
      hKernel (s ∘ Sum.inl) a a' * hKernel (s ∘ Sum.inr) b b' := by
  simp only [hKernel, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]

theorem hKernel_off (x y : A → Bool) :
    hKernel (fun _ => false) x y = if y = x then 1 else 0 := by
  rw [hKernel_eq]
  simp [funext_iff]

/-- A Hadamard layer that leaves the `B` wires alone acts on the `A` part of
every slice. -/
theorem boundary_left (s : A ⊕ B → Bool) (hs : ∀ b, s (.inr b) = false) (Φ : Ket (A ⊕ B))
    (a : A → Bool) (b : B → Bool) :
    run [TerminalChain.boundary s] Φ (Sum.elim a b) =
      ∑ a', hKernel (s ∘ Sum.inl) a a' * Φ (Sum.elim a' b) := by
  have hr : s ∘ Sum.inr = fun _ => false := funext hs
  rw [boundary_sweep]
  dsimp only
  rw [sum_elim_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [hKernel_elim, hr, hKernel_off, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_ite_eq']
  simp

/-- `H_s (ψ ⊗ φ) = (H_s ψ) ⊗ φ` for Hadamards on `A` wires only. -/
theorem boundary_tensor (s : A → Bool) (ψ : Ket A) (φ : Ket B) :
    run [TerminalChain.boundary (Sum.elim s fun _ => false)] (tensor ψ φ) =
      tensor (run [TerminalChain.boundary s] ψ) φ := by
  funext y
  have hy : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := by
    funext w; cases w <;> rfl
  rw [hy, boundary_left _ (fun _ => rfl)]
  simp only [tensor, Sum.elim_comp_inl, Sum.elim_comp_inr, boundary_sweep, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [mul_assoc]

end Kernel

/-! ## Wires of the pop-out -/

section Wires

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- The wires: prepared wires `P`, (pre-Hadamard) record wires `Q`, and the
catalyst wires `Reg k` of all registers `κ_S`. -/
abbrev Wires (P Q : Type) (k : ℕ) := (P ⊕ Q) ⊕ CatalystSplitting.Reg k

/-- The basis state with prepared bits `z`, record-wire bits `r` and catalyst
bits `c`. -/
def pt (z : P → Bool) (r : Q → Bool) (c : CatalystSplitting.Reg k → Bool) :
    Wires P Q k → Bool :=
  Sum.elim (Sum.elim z r) c

/-- The catalyst slice of a ket at prepared bits `z` and record bits `r`. -/
def sl (Φ : Ket (Wires P Q k)) (z : P → Bool) (r : Q → Bool) : Ket (CatalystSplitting.Reg k) :=
  fun c => Φ (pt z r c)

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem pt_eta (y : Wires P Q k → Bool) :
    pt (fun p => y (.inl (.inl p))) (fun q => y (.inl (.inr q))) (fun w => y (.inr w)) = y := by
  funext w; rcases w with (p | q) | w <;> rfl

/-- The record wires. -/
def recSet : Wires P Q k → Bool := Sum.elim (fun d => d.isRight) fun _ => false

/-- `H_Q`: the Hadamards on the record wires (each record `ℓ_q` is read out
after its own Hadamard). -/
noncomputable def HQ (Φ : Ket (Wires P Q k)) : Ket (Wires P Q k) :=
  run [TerminalChain.boundary recSet] Φ

/-- The same Hadamards on the data wires `P ⊕ Q` alone. -/
noncomputable def HQD (Ψ : Ket (P ⊕ Q)) : Ket (P ⊕ Q) :=
  run [TerminalChain.boundary fun d : P ⊕ Q => d.isRight] Ψ

theorem HQ_tensor (Ψ : Ket (P ⊕ Q)) (φ : Ket (CatalystSplitting.Reg k)) :
    HQ (tensor Ψ φ) = tensor (HQD Ψ) φ :=
  boundary_tensor _ Ψ φ

/-- The slices of `H_Q Φ`: `H_Q` acts on the record bits only. -/
theorem HQ_pt (Φ : Ket (Wires P Q k)) (z : P → Bool) (r : Q → Bool)
    (c : CatalystSplitting.Reg k → Bool) :
    HQ Φ (pt z r c) = ∑ r', hKernel (fun _ => true) r r' * Φ (pt z r' c) := by
  unfold HQ pt
  rw [boundary_left _ (fun _ => rfl), sum_elim_sum]
  rw [Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun r' _ => ?_
    rw [hKernel_elim]
    have h1 : (recSet (P := P) (Q := Q) (k := k) ∘ Sum.inl) ∘ Sum.inl = fun _ => false := rfl
    have h2 : (recSet (P := P) (Q := Q) (k := k) ∘ Sum.inl) ∘ Sum.inr = fun _ => true := rfl
    rw [h1, h2, hKernel_off]
    simp
  · intro z' _ hz
    refine Finset.sum_eq_zero fun r' _ => ?_
    rw [hKernel_elim]
    have h1 : (recSet (P := P) (Q := Q) (k := k) ∘ Sum.inl) ∘ Sum.inl = fun _ => false := rfl
    rw [h1, hKernel_off]
    simp [hz]
  · simp

theorem sl_HQ (Φ : Ket (Wires P Q k)) (z : P → Bool) (r : Q → Bool) :
    sl (HQ Φ) z r = ∑ r', hKernel (fun _ => true) r r' • sl Φ z r' := by
  funext c
  simp only [sl, HQ_pt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- An operator on the catalyst wires controlled by the prepared wires:
`O(z)` acts on the catalyst slice at prepared bits `z` (it is `I ⊗ O(z)` on
each prepared basis state, and leaves the record wires alone). -/
def catOp (O : (P → Bool) → Ket (CatalystSplitting.Reg k) →ₗ[ℂ] Ket (CatalystSplitting.Reg k))
    (Φ : Ket (Wires P Q k)) : Ket (Wires P Q k) :=
  fun y => O (fun p => y (.inl (.inl p))) (fun c => Φ (Sum.elim (y ∘ Sum.inl) c)) (y ∘ Sum.inr)

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem catOp_pt (O : (P → Bool) → Ket (CatalystSplitting.Reg k) →ₗ[ℂ] Ket (CatalystSplitting.Reg k))
    (Φ : Ket (Wires P Q k)) (z : P → Bool) (r : Q → Bool) (c : CatalystSplitting.Reg k → Bool) :
    catOp O Φ (pt z r c) = O z (sl Φ z r) c := rfl

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem sl_catOp (O : (P → Bool) → Ket (CatalystSplitting.Reg k) →ₗ[ℂ] Ket (CatalystSplitting.Reg k))
    (Φ : Ket (Wires P Q k)) (z : P → Bool) (r : Q → Bool) :
    sl (catOp O Φ) z r = O z (sl Φ z r) := rfl

/-- Catalyst operators controlled by prepared wires commute with the record
Hadamards `H_Q`. -/
theorem HQ_catOp (O : (P → Bool) → Ket (CatalystSplitting.Reg k) →ₗ[ℂ] Ket (CatalystSplitting.Reg k))
    (Φ : Ket (Wires P Q k)) : HQ (catOp O Φ) = catOp O (HQ Φ) := by
  funext y
  rw [← pt_eta y, HQ_pt, catOp_pt, sl_HQ, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, catOp_pt]

end Wires

/-! ## Linear maps on the catalyst wires -/

section Linear

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The Boolean phase `(-1)^g` as a linear map. -/
def phaseL (g : (R → Bool) → Bool) : Ket R →ₗ[ℂ] Ket R where
  toFun := phaseOp g
  map_add' ψ φ := by funext x; simp only [phaseOp, Pi.add_apply]; ring
  map_smul' a ψ := by funext x; simp only [phaseOp, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- A wire permutation as a linear map. -/
def relabelL (σ : Equiv.Perm R) : Ket R →ₗ[ℂ] Ket R where
  toFun := relabel σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `H_odd` as a linear map. -/
noncomputable def hOddL (K : Register R) : Ket R →ₗ[ℂ] Ket R :=
  linearRun [TerminalChain.boundary K.odd]

theorem hOddL_apply (K : Register R) (ψ : Ket R) : hOddL K ψ = K.hOdd ψ :=
  linearRun_apply _ _

theorem hAll_smul (a : ℂ) (ψ : Ket R) : Register.hAll (a • ψ) = a • Register.hAll ψ :=
  Manuscript.run_smul _ a ψ

theorem RB_smul (K : Register R) (a : ℂ) (ψ : Ket R) : K.RB (a • ψ) = a • K.RB ψ := by
  simp only [Register.RB, Register.readout, Register.hOdd]
  rw [Manuscript.run_smul, ← hAll_smul]
  congr 1
  funext x
  simp only [phaseOp, Pi.smul_apply, smul_eq_mul]
  ring

end Linear

/-! ## The circuits of `lem:popout` -/

section Circuits

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- The controlled-swap blocks `∏_S V_S = ∏_S (B A_S)^{x_S}` of the catalyst
(`lem:catalyst`), with `x_S = p_S(z) ⊕ h_S(ℓ) ⊕ g_S(v)` read on the prepared
wires and on the record wires (after their Hadamards): the blocks act on
disjoint registers, so their product is the block-diagonal permutation. -/
def blockCtrl (hk : 1 ≤ k) (I : Fin k → Input P Q) (z : P → Bool) (ℓ : Q → Bool) :
    Equiv.Perm (CatalystSplitting.Reg k) :=
  blockPerm fun S =>
    ((catReg hk S).B * (catReg hk S).A) ^ (CatalystSplitting.parity (xIn I z ℓ) S.1).toNat

/-- The catalyst blocks as an operator on all wires: `(B A_S)^{x_S}` on every
`κ_S`, controlled by the prepared and record wires. -/
def blocksOp (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k)) :
    Ket (Wires P Q k) :=
  fun y => relabel (blockCtrl hk I (fun p => y (.inl (.inl p))) (fun q => y (.inl (.inr q))))
    (fun c => Φ (Sum.elim (y ∘ Sum.inl) c)) (y ∘ Sum.inr)

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem sl_blocksOp (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k))
    (z : P → Bool) (ℓ : Q → Bool) :
    sl (blocksOp hk I Φ) z ℓ = relabel (blockCtrl hk I z ℓ) (sl Φ z ℓ) := rfl

/-- (a) The prepared swaps `∏_S A_S^{p_S(z)}`. -/
def prepSwaps (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k)) :
    Ket (Wires P Q k) :=
  catOp (fun z => relabelL (cat hk (pS I z)).A) Φ

/-- (a) `H_odd` on all catalyst registers. -/
noncomputable def prepHadamard (hk : 1 ≤ k) (Φ : Ket (Wires P Q k)) : Ket (Wires P Q k) :=
  catOp (fun _ => hOddL (cat0 hk)) Φ

/-- (a) The fixed phase `∏_S (-1)^{q_{0,S}}`. -/
def prepPhase (hk : 1 ≤ k) (Φ : Ket (Wires P Q k)) : Ket (Wires P Q k) :=
  catOp (fun _ => phaseL (cat0 hk).q0) Φ

/-- (a) The preparation part of the pop-out: `(-1)^{q_0} H_odd ∏_S A_S^{p_S}`,
acting only on prepared and catalyst wires. -/
noncomputable def prepStage (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k)) :
    Ket (Wires P Q k) :=
  prepPhase hk (prepHadamard hk (prepSwaps hk I Φ))

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem sl_prepStage (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k))
    (z : P → Bool) (r : Q → Bool) :
    sl (prepStage hk I Φ) z r =
      phaseOp (cat0 hk).q0 ((cat0 hk).hOdd (relabel (cat hk (pS I z)).A (sl Φ z r))) := by
  simp only [prepStage, prepPhase, prepHadamard, prepSwaps, sl_catOp, hOddL_apply]
  rfl

/-- The record flip `Φ_q(z) = Σ_{S} Σ_{i ∈ S, ℓ_i = ℓ_q} Δq_S(z_S)`: one
controlled-`X` on the pre-Hadamard record wire `q` for every input `i` with
record `q` and every subset `S ∋ i`, conditioned on `Δq_S` of the catalyst
wires of `κ_S`. -/
def recFlip (hk : 1 ≤ k) (I : Fin k → Input P Q) (q : Q)
    (c : CatalystSplitting.Reg k → Bool) : Bool :=
  Nat.bodd (∑ S, ∑ i ∈ S.1,
    (decide ((I i).recWire = some q) && (catReg hk S).dq (fun j => c (S, j))).toNat)

/-- The flip pattern of `U_F` on all wires (only record wires are flipped). -/
def flipMap (hk : 1 ≤ k) (I : Fin k → Input P Q) :
    Wires P Q k → (Wires P Q k → Bool) → Bool
  | .inl (.inr q), y => recFlip hk I q (fun w => y (.inr w))
  | _, _ => false

omit [Fintype P] [DecidableEq P] [Fintype Q] in
theorem flipMap_reads (hk : 1 ≤ k) (I : Fin k → Input P Q) (w : Wires P Q k) :
    ReadsOutside recSet (flipMap hk I w) := by
  intro y y' h
  rcases w with (p | q) | w
  · rfl
  · simp only [flipMap]
    congr 1
    funext w
    exact h (.inr w) rfl
  · rfl

/-- (b) `U_F`: flip every pre-Hadamard record wire `q` by `Φ_q` of the
catalyst wires. -/
def UF (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k)) : Ket (Wires P Q k) :=
  permuteKet (shiftMap recSet (flipMap hk I)) Φ

omit [Fintype P] [DecidableEq P] [Fintype Q] in
theorem UF_involutive (hk : 1 ≤ k) (I : Fin k → Input P Q) :
    Function.Involutive (shiftMap recSet (flipMap (P := P) (Q := Q) hk I)) :=
  shiftMap_involutive _ _ (flipMap_reads hk I)

/-- (b) The record switches `∏_S ∏_{i ∈ S} (-1)^{ℓ_i Δq_S(z_S)}`, with `ℓ_i`
read on the record wires after their Hadamards. -/
def recordPhase (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k)) :
    Ket (Wires P Q k) :=
  diagOp (fun y => ∏ S, ∏ i ∈ S.1, phase (bit (I i).recWire (fun q => y (.inl (.inr q))) &&
    (catReg hk S).dq (fun j => y (.inr (S, j))))) Φ

/-- (c) The label switches `∏_S ∏_{i ∈ S} (-1)^{v_i Δq_S(z_S)}`. -/
def labelPhase (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k)) :
    Ket (Wires P Q k) :=
  diagOp (fun y => ∏ S, ∏ i ∈ S.1,
    phase ((I i).labelBit && (catReg hk S).dq (fun j => y (.inr (S, j))))) Φ

/-- (d) The Pauli byproduct: `Z^{m_S}` on every prepared wire `z_i`, `i ∈ S`. -/
def zFrame (I : Fin k → Input P Q) (m : CatalystSplitting.Subsets k → Bool) (ψ : Ket P) :
    Ket P :=
  fun z => (∏ S, ∏ i ∈ S.1, phase (m S && bit (I i).prepWire z)) * ψ z

/-- The input branch `⟨ℓ|_Q ⟨β'|_κ R_B Ψ`: the raw Bell outcome `β'` of the
Bell readouts `R_B` of all registers `κ_S`, and the records `ℓ`; a ket on the
prepared wires. -/
noncomputable def branchIn (hk : 1 ≤ k) (ℓ : Q → Bool) (β' : CatalystSplitting.Reg k → Bool)
    (Ψ : Ket (Wires P Q k)) : Ket P :=
  fun z => (cat0 hk).RB (sl Ψ z ℓ) β'

/-- The output branch `⟨ℓ|_Q ⟨β|_κ H_κ Ψ`: Hadamards on all catalyst wires,
then projection on the Bell string `β` and the records `ℓ`. -/
noncomputable def branchOut (ℓ : Q → Bool) (β : CatalystSplitting.Reg k → Bool)
    (Ψ : Ket (Wires P Q k)) : Ket P :=
  fun z => Register.hAll (sl Ψ z ℓ) β

/-- The Bell string `β = A^{h ⊕ g} β'`, i.e. `β_{κ_S} = A_S^{h_S ⊕ g_S} β'_{κ_S}`. -/
def bellString (hk : 1 ≤ k) (I : Fin k → Input P Q) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg k → Bool) : CatalystSplitting.Reg k → Bool :=
  Register.relabelBits (cat hk (switch I ℓ)).A β'

/-- The singlet parity
`m_S = q_{0,S}(β_{κ_S}) + (h_S ⊕ g_S) Δq_S(β_{κ_S}) (mod 2)`. -/
def singletParity (hk : 1 ≤ k) (I : Fin k → Input P Q) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg k → Bool) (S : CatalystSplitting.Subsets k) : Bool :=
  xor ((catReg hk S).q0 (fun j => bellString hk I ℓ β' (S, j)))
    (switch I ℓ S && (catReg hk S).dq (fun j => bellString hk I ℓ β' (S, j)))

/-- (d) The record-and-label sign
`∏_S (-1)^{(q_{0,S}(β_{κ_S}) + Δq_S(β_{κ_S})) (h_S ⊕ g_S)}`. -/
noncomputable def branchSign (hk : 1 ≤ k) (I : Fin k → Input P Q) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg k → Bool) : ℂ :=
  ∏ S, phase (xor ((catReg hk S).q0 (fun j => bellString hk I ℓ β' (S, j)))
    ((catReg hk S).dq (fun j => bellString hk I ℓ β' (S, j))) && switch I ℓ S)

end Circuits

/-! ## The parts of `lem:popout` -/

section Parts

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- **`lem:popout` (a), preparation.** The swaps `A_S^{p_S}`, `H_odd` and
`(-1)^{q_{0,S}}` act only on prepared and catalyst wires; in particular they
commute with the record Hadamards and join `U_prep`. -/
theorem prep_commute (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k)) :
    HQ (prepStage hk I Φ) = prepStage hk I (HQ Φ) := by
  simp only [prepStage, prepPhase, prepHadamard, prepSwaps, HQ_catOp]

private theorem phase_and_bodd (a : Bool) (n : ℕ) :
    phase (a && Nat.bodd n) = (-1 : ℂ) ^ (a.toNat * n) := by
  cases a
  · simp [phase]
  · simp only [Bool.true_and, Bool.toNat_true, one_mul]
    exact CatalystSplitting.phase_bodd n

private theorem phase_and_toNat (a b : Bool) :
    phase (a && b) = (-1 : ℂ) ^ (a.toNat * b.toNat) := by
  cases a <;> cases b <;> simp [phase]

omit [Fintype P] [DecidableEq P] in
/-- The record switches as a product over record wires:
`∏_S ∏_{i ∈ S} (-1)^{ℓ_i Δq_S} = ∏_q (-1)^{ℓ_q Φ_q}`. -/
theorem prod_record (hk : 1 ≤ k) (I : Fin k → Input P Q) (r : Q → Bool)
    (c : CatalystSplitting.Reg k → Bool) :
    ∏ q, phase (r q && recFlip hk I q c) =
      ∏ S, ∏ i ∈ S.1, phase (bit (I i).recWire r && (catReg hk S).dq (fun j => c (S, j))) := by
  simp only [recFlip, phase_and_bodd]
  simp only [phase_and_toNat, Finset.prod_pow_eq_pow_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h : (I i).recWire with _ | q0
  · simp [bit]
  · simp only [bit, Option.some.injEq]
    have (q : Q) : (decide (q0 = q) && (catReg hk S).dq (fun j => c (S, j))).toNat =
        if q0 = q then ((catReg hk S).dq (fun j => c (S, j))).toNat else 0 := by
      by_cases e : q0 = q <;> simp [e]
    simp only [this, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp

/-- **`lem:popout` (b), records.** The record switches
`(-1)^{ℓ_i Δq_S(z_S)}` (one control behind a Hadamard) move before the record
Hadamards as the controlled flips `U_F` of the pre-Hadamard record wires
(`ZH = HX`): `(∏_{S, i} (-1)^{ℓ_i Δq_S}) H_Q = H_Q U_F`. -/
theorem record_popout (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k)) :
    recordPhase hk I (HQ Φ) = HQ (UF hk I Φ) := by
  have key (y : Wires P Q k → Bool) :
      ∏ w ∈ Finset.univ.filter (fun w => recSet w), phase (y w && flipMap hk I w y) =
        ∏ S, ∏ i ∈ S.1, phase (bit (I i).recWire (fun q => y (.inl (.inr q))) &&
          (catReg hk S).dq (fun j => y (.inr (S, j)))) := by
    rw [Finset.prod_filter, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [recSet, Sum.elim_inl, Sum.elim_inr, Sum.isRight_inl, Sum.isRight_inr,
      Bool.false_eq_true, ite_false, ite_true, Finset.prod_const_one, one_mul, mul_one, flipMap]
    exact prod_record hk I _ _
  have h := popout_boundary recSet (flipMap hk I) (flipMap_reads hk I) Φ
  simp only [key] at h
  exact h

omit [Fintype P] [DecidableEq P] [Fintype Q] in
/-- **`lem:popout` (c), labels.** `U_F` writes only record wires, so it
commutes with the label switches `(-1)^{v_i Δq_S(z_S)}`, which read only
`κ_S`. -/
theorem labelPhase_UF (hk : 1 ≤ k) (I : Fin k → Input P Q) (Φ : Ket (Wires P Q k)) :
    labelPhase hk I (UF hk I Φ) = UF hk I (labelPhase hk I Φ) := by
  funext y
  simp only [labelPhase, UF, diagOp, permuteKet]
  congr 1
  simp only [shiftMap, recSet, Sum.elim_inr, Bool.false_and, Bool.xor_false]

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- The raw singlet parity of `κ_S` is `m_S`:
`q_{0,S}(β'_{κ_S}) = q_{0,S}(β_{κ_S}) + (h_S ⊕ g_S) Δq_S(β_{κ_S})`
(`lem:switched-readout` with switch bit `h_S ⊕ g_S`). -/
theorem q0_raw (hk : 1 ≤ k) (I : Fin k → Input P Q) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg k → Bool) (S : CatalystSplitting.Subsets k) :
    (catReg hk S).q0 (fun j => β' (S, j)) = singletParity hk I ℓ β' S := by
  have e : (fun j => β' (S, j)) = Register.relabelBits ((catReg hk S).A ^ (switch I ℓ S).toNat)
      (fun j => bellString hk I ℓ β' (S, j)) := by
    funext j
    simp [bellString, Register.relabelBits, Register.A_pow_symm, Register.A_pow_invol, combined]
  rw [e, Register.q0_relabel]
  rfl

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- **`lem:popout` (d)**, the sign: `(h_S ⊕ g_S) m_S = (h_S ⊕ g_S)(q_{0,S} + Δq_S)`
(as `(h ⊕ g)² = h ⊕ g`); in particular, when `g_S = 0` the record-and-label sign
is `(-1)^{m_S h_S(ℓ)}`. -/
theorem sign_singlet (hk : 1 ≤ k) (I : Fin k → Input P Q) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg k → Bool) (S : CatalystSplitting.Subsets k) :
    (singletParity hk I ℓ β' S && switch I ℓ S) =
      (xor ((catReg hk S).q0 (fun j => bellString hk I ℓ β' (S, j)))
        ((catReg hk S).dq (fun j => bellString hk I ℓ β' (S, j))) && switch I ℓ S) := by
  unfold singletParity
  cases switch I ℓ S <;> simp

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem branchSign_noLabel (hk : 1 ≤ k) (I : Fin k → Input P Q) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg k → Bool) (hg : ∀ S, gS I S = false) :
    branchSign hk I ℓ β' = ∏ S, phase (singletParity hk I ℓ β' S && hS I ℓ S) := by
  unfold branchSign
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [← sign_singlet]
  simp [switch, hg S]

end Parts

/-! ## The pop-out branch identity -/

section Main

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

theorem phase_xor_and (a b d : Bool) : phase (xor a b && d) = phase (a && d) * phase (b && d) := by
  rw [← Manuscript.phase_xor]; cases a <;> cases b <;> cases d <;> rfl

/-- `(BA)^{p ⊕ c} = B^{p ⊕ c} A^{c} A^{p}` (as `A² = I`). -/
theorem BA_pow {R : Type} (K : Register R) (p c : Bool) :
    (K.B * K.A) ^ (xor p c).toNat = K.B ^ (xor p c).toNat * (K.A ^ c.toNat * K.A ^ p.toNat) := by
  have AA : K.A * K.A = 1 := by ext r; simp [K.A_invol]
  cases p <;> cases c <;> simp [AA]

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- The blocks factor as `∏_S B^{x_S} · ∏_S A_S^{h_S ⊕ g_S} · ∏_S A_S^{p_S}`. -/
theorem blockCtrl_eq (hk : 1 ≤ k) (I : Fin k → Input P Q) (z : P → Bool) (ℓ : Q → Bool) :
    blockCtrl hk I z ℓ =
      blockPerm (fun S => (catReg hk S).B ^ (CatalystSplitting.parity (xIn I z ℓ) S.1).toNat) *
        ((cat hk (switch I ℓ)).A * (cat hk (pS I z)).A) := by
  simp only [blockCtrl, cat, combined, blockPerm_mul, parity_xIn]
  congr 1
  funext S
  exact BA_pow _ _ _

/-- **`lem:popout` (a)–(d), fixed-transcript branch identity.**

Let `(-1)^{x_1 ⋯ x_k}` be a monomial gate whose inputs `I i` are prepared,
record or label inputs, replaced by its catalyst blocks
`∏_S (B A_S)^{x_S}`, `x_S = p_S(z) ⊕ h_S(ℓ) ⊕ g_S(v)` (`blocksOp`), where the
records are read on the record wires right after their Hadamards `H_Q`, and
consumed by the Bell readouts `R_B` of all registers `κ_S`. For every state
`Φ` of prepared, (pre-Hadamard) record and catalyst wires, every record
transcript `ℓ` and every raw Bell outcome `β'`:
```
⟨ℓ|_Q ⟨β'|_κ R_B (∏_S (BA_S)^{x_S}) H_Q Φ
  = sign · Z^{m} ⟨ℓ|_Q ⟨β|_κ H_κ (∏_{S,i} (-1)^{v_i Δq_S}) H_Q U_F
        (-1)^{q_0} H_odd (∏_S A_S^{p_S}) Φ
```
where
* (a) `(-1)^{q_0} H_odd ∏_S A_S^{p_S}` (`prepStage`) acts only on prepared and
  catalyst wires (`prep_commute`);
* (b) `U_F` flips the pre-Hadamard record wire of `ℓ_i` conditioned on
  `Δq_S(z_S)` for every `S ∋ i` (`UF`, `record_popout`);
* (c) the label switches `(-1)^{v_i Δq_S(z_S)}` stay diagonal on `κ_S`
  (`labelPhase`, `labelPhase_UF`);
* (d) `β = A^{h ⊕ g} β'` is the Bell string, `Z^{m}` applies `Z^{m_S}` to every
  prepared wire `z_i`, `i ∈ S`, with
  `m_S = q_{0,S}(β_{κ_S}) + (h_S ⊕ g_S) Δq_S(β_{κ_S})` (`singletParity`,
  equal to the raw singlet parity `q_{0,S}(β'_{κ_S})` by `q0_raw`), and
  `sign = ∏_S (-1)^{(q_{0,S}(β_{κ_S}) + Δq_S(β_{κ_S}))(h_S ⊕ g_S)}`
  (`branchSign`) depends only on `(ℓ, v, β')`, not on the data.

Conventions: kets are amplitude functions; `⟨ℓ|_Q ⟨β'|_κ R_B Ψ` is
`branchIn` (the readout `R_B ⊗ I` evaluated at `β'` on the catalyst slice of
`Ψ` at records `ℓ`), `⟨ℓ|_Q ⟨β|_κ H_κ Ψ` is `branchOut`; both are kets on the
prepared wires. The paper's hypothesis that record wires are distinct is not
needed; prepared wires may also be shared between inputs. -/
theorem popout (hk : 1 ≤ k) (I : Fin k → Input P Q) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg k → Bool) (Φ : Ket (Wires P Q k)) :
    branchIn hk ℓ β' (blocksOp hk I (HQ Φ)) =
      branchSign hk I ℓ β' • zFrame I (singletParity hk I ℓ β')
        (branchOut ℓ (bellString hk I ℓ β')
          (labelPhase hk I (HQ (UF hk I (prepStage hk I Φ))))) := by
  funext z
  set c := switch I ℓ with hc
  have h1 : branchIn hk ℓ β' (blocksOp hk I (HQ Φ)) z =
      (∏ S, phase (CatalystSplitting.parity (xIn I z ℓ) S.1 &&
        (catReg hk S).q0 (fun j => β' (S, j)))) *
      (cat hk c).RB (relabel (cat hk c).A (relabel (cat hk (pS I z)).A (sl (HQ Φ) z ℓ))) β' := by
    simp only [branchIn, sl_blocksOp, blockCtrl_eq, ← Register.relabel_mul]
    rw [RB_blockB]
    rfl
  have h2 := (cat hk c).bra_switch true β' (relabel (cat hk (pS I z)).A (sl (HQ Φ) z ℓ))
  simp only [Bool.toNat_true, pow_one, Bool.true_and] at h2
  have h3 : phaseOp (cat hk c).q0 ((cat hk c).hOdd
      (relabel (cat hk (pS I z)).A (sl (HQ Φ) z ℓ))) = sl (HQ (prepStage hk I Φ)) z ℓ := by
    rw [prep_commute, sl_prepStage]
    rfl
  have h4 : phaseOp (cat hk c).dq (sl (HQ (prepStage hk I Φ)) z ℓ) =
      sl (labelPhase hk I (HQ (UF hk I (prepStage hk I Φ)))) z ℓ := by
    rw [← record_popout]
    funext cc
    simp only [phaseOp, sl, labelPhase, recordPhase, diagOp, phase_dq_combined, hc, switch,
      phase_xor_and, Finset.prod_mul_distrib, hS, gS, phase_parity_and]
    simp only [pt, Sum.elim_inl, Sum.elim_inr]
    ring
  rw [h1, h2, h3, h4]
  simp only [Pi.smul_apply, smul_eq_mul, zFrame, branchOut, branchSign, bellString]
  rw [← mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [parity_xIn, q0_raw hk I ℓ β' S, phase_xor_and, mul_comm, ← hc]
  congr 1
  · rw [Bool.and_comm, sign_singlet]
    rfl
  · rw [pS, phase_parity_and]
    simp only [Bool.and_comm]

end Main

/-! ## The catalyst implements the gate -/

section Gate

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- The monomial gate `(-1)^{x_1 ⋯ x_k}` on the data wires, with
`x_i = z_i ⊕ ℓ_i ⊕ v_i` read on the prepared and record wires. -/
def gateOp (I : Fin k → Input P Q) (Ψ : Ket (P ⊕ Q)) : Ket (P ⊕ Q) :=
  fun d => phase (decide (∀ i, xIn I (fun p => d (.inl p)) (fun q => d (.inr q)) i = true)) * Ψ d

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem blockCtrl_shift (hk : 1 ≤ k) (I : Fin k → Input P Q) (z : P → Bool) (ℓ : Q → Bool)
    (w : CatalystSplitting.Reg k) :
    blockCtrl hk I z ℓ w = (w.1, w.2 + CatalystSplitting.signedShift (xIn I z ℓ) w.1) := by
  obtain ⟨S, j⟩ := w
  simp only [blockCtrl, blockPerm_apply, Prod.mk.injEq, true_and]
  rcases h : CatalystSplitting.parity (xIn I z ℓ) S.1 with _ | _
  · simp [CatalystSplitting.signedShift, h]
  · simp only [Bool.toNat_true, pow_one, Equiv.Perm.mul_apply, catReg_A_apply, catReg_B_apply,
      CatalystSplitting.B_A_S S.2, CatalystSplitting.signedShift, h]
    simp

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- **`lem:catalyst` for the pop-out inputs.** The catalyst blocks, controlled
by `x_S = p_S(z) ⊕ h_S(ℓ) ⊕ g_S(v)`, act on `Ψ ⊗ |κ⟩` as the monomial gate
`(-1)^{x_1 ⋯ x_k}` and return the catalyst. -/
theorem blocks_tensor (hk : 1 ≤ k) (I : Fin k → Input P Q) (Ψ : Ket (P ⊕ Q)) :
    blocksOp hk I (tensor Ψ (CatalystSplitting.kappa k)) =
      tensor (gateOp I Ψ) (CatalystSplitting.kappa k) := by
  funext y
  set x := xIn I (fun p => y (.inl (.inl p))) (fun q => y (.inl (.inr q)))
  have hκ := CatalystSplitting.kappa_translate hk (y ∘ Sum.inr) (CatalystSplitting.signedShift x)
    (decide (∀ i, x i = true)) (by simpa using CatalystSplitting.sum_signedShift hk x)
  simp only [blocksOp, relabel, tensor, Sum.elim_comp_inl, Sum.elim_comp_inr, gateOp]
  have e : (y ∘ Sum.inr) ∘ ⇑(blockCtrl hk I (fun p => y (.inl (.inl p)))
      (fun q => y (.inl (.inr q)))) = fun w => (y ∘ Sum.inr) (w.1, w.2 +
        CatalystSplitting.signedShift x w.1) := by
    funext w
    simp only [Function.comp_apply, blockCtrl_shift]
    rfl
  rw [e, hκ]
  simp only [Function.comp_apply]
  ring

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem sl_tensor (F : Ket (P ⊕ Q)) (φ : Ket (CatalystSplitting.Reg k)) (z : P → Bool)
    (ℓ : Q → Bool) : sl (tensor F φ) z ℓ = F (Sum.elim z ℓ) • φ := by
  funext c
  rfl

/-- **`lem:popout` with the catalyst in place (fixed-transcript form).**
For data `Ψ` on the prepared and pre-Hadamard record wires and the catalyst
`|κ⟩` (`lem:catalyst`), the branch `(ℓ, β')` of the popped-out circuit is the
branch `⟨ℓ| (-1)^{x_1 ⋯ x_k} H_Q Ψ` of the original gate, up to the Pauli
frame `Z^{m}` and the scalar `⟨β'|R_B|κ⟩ · sign`, which depends only on the
transcript and the labels:
```
⟨β'|R_B|κ⟩ · ⟨ℓ| (-1)^{x_1⋯x_k} H_Q Ψ
  = sign · Z^{m} ⟨ℓ|_Q ⟨β|_κ H_κ (label switches) H_Q U_F (prep) (Ψ ⊗ |κ⟩).
``` -/
theorem popout_gate (hk : 1 ≤ k) (I : Fin k → Input P Q) (ℓ : Q → Bool)
    (β' : CatalystSplitting.Reg k → Bool) (Ψ : Ket (P ⊕ Q)) :
    (cat0 hk).RB (CatalystSplitting.kappa k) β' • (fun z => gateOp I (HQD Ψ) (Sum.elim z ℓ)) =
      branchSign hk I ℓ β' • zFrame I (singletParity hk I ℓ β')
        (branchOut ℓ (bellString hk I ℓ β')
          (labelPhase hk I (HQ (UF hk I (prepStage hk I
            (tensor Ψ (CatalystSplitting.kappa k))))))) := by
  rw [← popout, HQ_tensor, blocks_tensor]
  funext z
  simp only [branchIn, sl_tensor, RB_smul, Pi.smul_apply, smul_eq_mul]
  ring

end Gate

/-! ## Costs (`lem:popout` (e)) -/

section Cost

variable {k : ℕ}

/-- **`lem:popout` (e)**, wires: the catalyst uses `(2^k - 1) 2^k` fresh
wires. -/
theorem catalyst_wires : Fintype.card (CatalystSplitting.Reg k) = (2 ^ k - 1) * 2 ^ k :=
  CatalystSplitting.card_reg k

/-- The edge set `B △ A_S B A_S` of the switch `Δq_S`. -/
def switchEdges (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    Finset (ZMod (2 ^ k) × ZMod (2 ^ k)) :=
  symmDiff ((catReg hk S).matchEdges (catReg hk S).B)
    ((catReg hk S).matchEdges ((catReg hk S).A * (catReg hk S).B * (catReg hk S).A))

theorem dq_switchEdges (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) (z : ZMod (2 ^ k) → Bool) :
    (catReg hk S).dq z = qEdges (switchEdges hk S) z :=
  (catReg hk S).dq_eq_symmDiff z

theorem two_mul_card_even {R : Type} [Fintype R] [DecidableEq R] (K : Register R) :
    2 * (Finset.univ.filter (fun u => K.odd u = false)).card = Fintype.card R := by
  have hb : (Finset.univ.filter (fun u => K.odd u = false)).card =
      (Finset.univ.filter (fun u => ¬ K.odd u = false)).card := by
    apply Finset.card_nbij' K.B K.B
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      rw [K.B_odd, hu]; simp
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      rw [K.B_odd]; simpa using hu
    · intro u _; exact K.B_invol u
    · intro u _; exact K.B_invol u
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun u => K.odd u = false)
  rw [Finset.card_univ] at this
  omega

theorem card_matchEdges_le {R : Type} [Fintype R] [DecidableEq R] (K : Register R)
    (M : Equiv.Perm R) :
    2 * (K.matchEdges M).card ≤ Fintype.card R := by
  rw [← two_mul_card_even K]
  exact Nat.mul_le_mul_left 2 Finset.card_image_le

/-- Each switch `Δq_S` has `|B △ A_S B A_S| ≤ 2^k` edges. -/
theorem card_switchEdges (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    (switchEdges hk S).card ≤ 2 ^ k := by
  have h1 := card_matchEdges_le (catReg hk S) (catReg hk S).B
  have h2 := card_matchEdges_le (catReg hk S)
    ((catReg hk S).A * (catReg hk S).B * (catReg hk S).A)
  rw [ZMod.card] at h1 h2
  calc (switchEdges hk S).card
      ≤ (((catReg hk S).matchEdges (catReg hk S).B) ∪ ((catReg hk S).matchEdges
          ((catReg hk S).A * (catReg hk S).B * (catReg hk S).A))).card :=
        Finset.card_le_card symmDiff_le_sup
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 ^ k := by omega

/-- Each input lies in exactly `2^{k-1}` of the subsets `S`. -/
theorem card_subsets_mem (i : Fin k) :
    (Finset.univ.filter (fun S : CatalystSplitting.Subsets k => i ∈ S.1)).card = 2 ^ (k - 1) := by
  have hk : 1 ≤ k := by have := i.2; omega
  have e : (Finset.univ.filter (fun S : CatalystSplitting.Subsets k => i ∈ S.1)).card =
      (Finset.univ.filter (fun S : Finset (Fin k) => i ∈ S)).card := by
    apply Finset.card_bij (fun S _ => S.1)
    · intro S hS; simpa using hS
    · intro S _ T _ h; exact Subtype.ext h
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact ⟨⟨T, i, hT⟩, by simpa using hT, rfl⟩
  have hb : (Finset.univ.filter (fun S : Finset (Fin k) => i ∈ S)).card =
      (Finset.univ.filter (fun S : Finset (Fin k) => ¬ i ∈ S)).card := by
    apply Finset.card_nbij' (fun S => S.erase i) (fun S => insert i S)
    · intro S _; simp
    · intro S _; simp
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS
      exact Finset.insert_erase hS
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS
      exact Finset.erase_insert hS
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun S : Finset (Fin k) => i ∈ S)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
  have pk : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  omega

/-- **`lem:popout` (e)**, switch monomials per record: the flip of the record
wire of input `i` sums the switches `Δq_S` over the `2^{k-1}` subsets
`S ∋ i`, at most `2^{k-1} · 2^k = 2^{2k-1}` quadratic edge monomials. -/
theorem record_monomials (hk : 1 ≤ k) (i : Fin k) :
    ∑ S ∈ Finset.univ.filter (fun S : CatalystSplitting.Subsets k => i ∈ S.1),
        (switchEdges hk S).card ≤ 2 ^ (2 * k - 1) := by
  calc _ ≤ (Finset.univ.filter (fun S : CatalystSplitting.Subsets k => i ∈ S.1)).card * 2 ^ k :=
        Finset.sum_le_card_nsmul _ _ _ (fun S _ => card_switchEdges hk S)
    _ = 2 ^ (k - 1) * 2 ^ k := by rw [card_subsets_mem]
    _ = 2 ^ (2 * k - 1) := by rw [← pow_add]; congr 1; omega

end Cost

end DepthReduction.Manuscript.Popout
