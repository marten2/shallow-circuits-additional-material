module

public import DepthReduction.Manuscript.Relay.StageStepAux6

/-! # The native shift of one stage and the gadget input layers

For a stage `j < d` of the relayed seed pass (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`)): after the Bell connections
(`bell_closed`) the native shift `s_{j+1} = M_{j+1} b^{conn}_j + b^T_j`
(`rem:fanout-parity`) is written, so that the label polynomial
`a = s_{j+1} + M_{j+1} f_j` is the full incoming frame of the next block:
`a = M_{j+1}(b ⊕ f_j) + b^T` (`eval_fA_shift`). The state is then the input
layers `σ X^{a_X} Z^{a_Z}` of the gadgets of the stage applied to a state
`phiG` with clean gadget columns, which carries `P_{a} C_{j+1} ρ` on the
unrotated qubits and `C_{j+1} ρ` on the `A₀` of the rotated ones
(`before_inOp`).
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget
open Seed.Native (Word bellBits character bellInput)

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

section Shift

variable (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth)

/-- The frame map `M_{j+1}` of `C_{j+1}`. -/
abbrev MJ : Seed.Coord N → List (Seed.Coord N) := Seed.Native.Spread.transfers (S.cliff j)

/-- The records of the `T`-teleports: `(q, X)` on `tIn`, `(q, Z)` on `choiOut`. -/
def bT (y : Glob S → Bool) (i : Seed.Coord N) : Bool :=
  if h : rot S j i.1 ≠ .identity then
    (match i.2 with
      | .X => y (gTIn S (site S ⟨i.1, h⟩))
      | .Z => y (gChoiOut S j i.1))
  else false

/-- The native shift values written by `rowsStage j`. -/
def rvJ (y : Glob S → Bool) (i : Seed.Coord N) : Bool :=
  LinearWriteFast.rowValues (stageRows S j) (fun b => y (bitWire S j b)) i

theorem parity_append (l₁ l₂ : List Bool) :
    Junction.parity (l₁ ++ l₂) = xor (Junction.parity l₁) (Junction.parity l₂) := by
  induction l₁ with
  | nil => simp [Junction.parity]
  | cons a l ih =>
    simp only [List.cons_append, Junction.parity, List.foldr_cons] at ih ⊢
    rw [ih, Bool.xor_assoc]

theorem rvJ_eq (y : Glob S → Bool) (i : Seed.Coord N) :
    rvJ S j y i = xor (Seed.rowBits (MJ S j) (bellBits (muJ S j y) (nuJ S j y)) i) (bT S j y i) := by
  unfold rvJ LinearWriteFast.rowValues Seed.rowBits stageRows
  rw [List.map_append, parity_append, List.map_map]
  congr 1
  · congr 2
    funext ⟨q, ax⟩
    cases ax <;> rfl
  · obtain ⟨q, ax⟩ := i
    unfold bT
    split_ifs with h
    · cases ax <;> simp [Junction.parity, bitWire]
    · simp [Junction.parity]

theorem eval_fA_eq (y : Glob S → Bool) (i : Seed.Coord N) :
    eval (fA S j i) y = xor (y (gSource S j i)) (Seed.rowBits (MJ S j) (frameAt S j y) i) := by
  rw [eval_fA]
  unfold Seed.correctedLabel Seed.rowBits frameAt
  rw [seedVal_source, blockAt_transfer]

/-- After the native shift, the label polynomial is the full incoming frame:
`a = M_{j+1}(b ⊕ f_j) + b^T`. -/
theorem eval_fA_shift (y : Glob S → Bool) (hy : ∀ i, y (gSource S j i) = rvJ S j y i)
    (i : Seed.Coord N) :
    eval (fA S j i) y = xor (Seed.rowBits (MJ S j) (vJ S j y) i) (bT S j y i) := by
  rw [eval_fA_eq, hy, rvJ_eq]
  unfold vJ
  rw [rowBits_xor]
  cases Seed.rowBits (MJ S j) (bellBits (muJ S j y) (nuJ S j y)) i <;>
    cases bT S j y i <;> cases Seed.rowBits (MJ S j) (frameAt S j y) i <;> rfl

/-- The live wire of qubit `q` after the `T`-teleports of stage `j`: `A₀` if
`q` is rotated, the output half of the Choi state of `C_{j+1}` otherwise. -/
def liveW (q : Fin N) : Glob S :=
  if h : rot S j q ≠ .identity then a0 S j ⟨q, h⟩ else gChoiOut S j q

/-- The frame of the unrotated qubits (the rotated ones carry theirs in the
gadget input layers). -/
def Vu (u : Glob S → Bool) (i : Seed.Coord N) : Bool :=
  if rot S j i.1 ≠ .identity then false else eval (fA S j i) u

open Classical in
/-- The gadget columns of the sites of stage `j` other than `A₀` are clean. -/
def gclean (u : Glob S → Bool) : ℂ := if ∀ r : Rot S j, CleanR S j u r then 1 else 0

open Classical in
/-- The record-dependent coefficient after the Bell connections and the native
shift of stage `j`. -/
def KJ (γ : (Glob S → Bool) → ℂ) (y : Glob S → Bool) : ℂ :=
  (if ∀ e, y (gPort S j e) = false then 1 else 0) *
    (if ∀ i, y (gSource S j i) = rvJ S j y i then 1 else 0) *
    γ y * choiPhase S j * (if ∀ a, y (gChoi S j (.inr a)) = false then 1 else 0) *
    Slots.scale ^ N * (∏ _i : Seed.Coord N, Slots.scale) * (∏ _q : Fin N, Slots.scale) *
    character (muJ S j y) (nuJ S j y) *
    (∏ i, Slots.phase (frameAt S j y (i, .Z) && bellBits (muJ S j y) (nuJ S j y) (i, .X))) *
    etaJ S j (vJ S j y) *
    ∏ r : Rot S j, (Slots.scale * Slots.scale *
      Slots.phase (eval (fA S j (r.1, .Z)) y && Seed.rowBits (MJ S j) (vJ S j y) (r.1, .X)))

/-- The state whose gadget input layers give the state after the Bell
connections and the native shift of stage `j`. -/
def phiG (γ : (Glob S → Bool) → ℂ) (ρ : Ket (Fin N)) (u : Glob S → Bool) : ℂ :=
  KJ S j γ u * gclean S j u * pendingAmp S (nxt S j hj) u *
    Seed.pauliAct (Vu S j u) (run (S.cliff j) ρ) (fun q => u (liveW S j q))

/-! ## Products over the rotated qubits -/

theorem prod_rot (G : Rot S j → ℂ) :
    ∏ r : Rot S j, G r = ∏ q : Fin N, (if h : rot S j q ≠ .identity then G ⟨q, h⟩ else 1) := by
  classical
  rw [Finset.prod_dite, Finset.prod_const_one, mul_one]
  symm
  refine Finset.prod_bij (fun x _ => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : Rot S j))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    exact Subtype.ext (congrArg (fun r : Rot S j => r.1) h)
  · intro r _
    exact ⟨⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩, Finset.mem_univ _, rfl⟩

theorem prod_indicator {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∏ i, (if P i then (1 : ℂ) else 0)) = if ∀ i, P i then 1 else 0 := by
  classical
  by_cases h : ∀ i, P i
  · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (h i)
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-! ## Which wires the pieces read -/

theorem a0_ne_bitWire (r : Rot S j) (b : StageBit S j) : a0 S j r ≠ bitWire S j b :=
  vG_ne_bitWire S j _ (site_fst S r) b _

theorem processed_ne_vG {w : Glob S} (hw : Processed S j w) (r : Rot S j) (p : Fin 5 × Rail) :
    vG S (site S r) p ≠ w := by
  rintro rfl
  exact not_processed_of_stage S (stageOf_vG S _ p) (le_of_eq (site_fst S r).symm) hw

theorem processed_ne_source {w : Glob S} (hw : Processed S j w) (i : Seed.Coord N) :
    gSource S j i ≠ w := by
  rintro rfl
  exact not_processed_of_stage S (stageOf_gSource S j i) le_rfl hw

theorem src_ne_choi (i : Seed.Coord N) (k : Fin (S.tDepth + 1)) (w : ChoiReg S k) :
    gSource S j i ≠ gChoi S k w := by simp [gSource, sSource, gChoi, sChoi, siteToGlob]

theorem src_ne_tIn (i : Seed.Coord N) (g : S.TSite) : gSource S j i ≠ gTIn S g := by
  simp [gSource, sSource, gTIn, sTIn, siteToGlob]

theorem pending_nxt_ne_source {w : Glob S} (hw : Pending S (nxt S j hj) w) (i : Seed.Coord N) :
    gSource S j i ≠ w := by
  rintro rfl
  obtain ⟨k, hk, hle⟩ := hw
  rw [stageOf_gSource] at hk
  cases hk
  simp [nxt] at hle

theorem pending_nxt_ne_vG {w : Glob S} (hw : Pending S (nxt S j hj) w) (r : Rot S j)
    (p : Fin 5 × Rail) : vG S (site S r) p ≠ w := by
  rintro rfl
  obtain ⟨k, hk, hle⟩ := hw
  rw [stageOf_vG] at hk
  cases hk
  simp [nxt, site_fst] at hle

end Shift

end DepthReduction.Manuscript.Relay

end
