module

public import DepthReduction.Efficient.CatalystContraction
public import DepthReduction.Efficient.CubicStage
public import DepthReduction.Spectator

/-! # Unswitched catalyst readout Clifford and destination-copy encoder

Formalizes the unswitched-$D_1$ catalyst readout algebra on `Fin (2 ^ k)`:
- `uBell k odd`: disjoint two-qubit `CNOT(a → b), H(a)` on every transposition `(a, b)` of `A`,
  diagonalizing `permuteA k odd true` into the quadratic phase `(-1)^{q_A(z)}`.
- `rB k`: fixed `B`-Bell readout Clifford on `matching (2 ^ k) false false`.
- `cKappa k odd := uBellInv k odd ++ rB k`: fixed readout Clifford satisfying
  `⟨β'| cKappa · diag((-1)^{h q_A}) · uBell · A^p |κ⟩ = (-1)^{(p ⊕ h) q_0(β')} ⟨β'| rB (BA)^{p ⊕ h} |κ⟩`,
  connected directly to `Catalyst.lean` and `Efficient/CatalystContraction.lean`.
- Exact local Pauli conjugation table for `cKappa` (phase `+1`, disjoint X/Z supports,
  sparsity bounds `|a_w| ≤ 2`, row weights of `B_C ≤ 1`, `X`-conjugation weights `≤ 1`).
- Destination-copy Clifford encoder `copyEncoder` (`E_p^{(C)} := (cKappa† ⊗ H^{⊗ N m}) R_p (cKappa ⊗ I)`)
  and its exact diagonal conjugation `E_p^{(C)} (Z_u ⊗ I) (E_p^{(C)})† = Z_u ⊗ ∏_{w ∈ a_u} ∏_j Z_{w,j}`.
-/

@[expose] public section

namespace DepthReduction.Efficient.UnswitchedCatalyst

open Circuit NativeBank SiteCompiler Catalyst Encoding SignResource Seed.Native
open GeneralClifford (IsClifford)
open Slots (scale scale_sq phase)

noncomputable section

set_option maxHeartbeats 800000

/-! ## Generic disjoint-pair two-qubit Bell circuits -/

section DisjointPairs

variable {W : Type}

/-- A list of pairs of distinct wires that are pairwise vertex-disjoint. -/
def DisjointPairs (ps : List (W × W)) : Prop :=
  (∀ p ∈ ps, p.1 ≠ p.2) ∧
  ps.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

theorem DisjointPairs.nil : DisjointPairs ([] : List (W × W)) := ⟨by simp, List.Pairwise.nil⟩

theorem DisjointPairs.tail {p : W × W} {ps : List (W × W)} (h : DisjointPairs (p :: ps)) :
    DisjointPairs ps :=
  ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp h.2).2⟩

theorem DisjointPairs.head_ne {p : W × W} {ps : List (W × W)} (h : DisjointPairs (p :: ps)) :
    p.1 ≠ p.2 :=
  h.1 p List.mem_cons_self

theorem DisjointPairs.head_disj {p : W × W} {ps : List (W × W)} (h : DisjointPairs (p :: ps))
    {q : W × W} (hq : q ∈ ps) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 :=
  (List.pairwise_cons.mp h.2).1 q hq

variable [DecidableEq W]

def cnotGates : (ps : List (W × W)) → (∀ p ∈ ps, p.1 ≠ p.2) → List (Gate W)
  | [], _ => []
  | p :: ps, h =>
    Gate.cnot p.1 p.2 (h p List.mem_cons_self) ::
      cnotGates ps (fun q hq => h q (List.mem_cons_of_mem _ hq))

def hadGates (ps : List (W × W)) : List (Gate W) :=
  ps.map fun p => Gate.H p.1

private theorem cnotGates_mem {ps : List (W × W)} (h : ∀ p ∈ ps, p.1 ≠ p.2) {g : Gate W}
    (hg : g ∈ cnotGates ps h) :
    ∃ p ∈ ps, ∃ hne : p.1 ≠ p.2, g = Gate.cnot p.1 p.2 hne := by
  induction ps with
  | nil => simp [cnotGates] at hg
  | cons p ps ih =>
    simp only [cnotGates, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨p, List.mem_cons_self, _, rfl⟩
    · obtain ⟨q, hq, hne, rfl⟩ := ih _ hg
      exact ⟨q, List.mem_cons_of_mem _ hq, hne, rfl⟩

theorem cnotGates_pairwise {ps : List (W × W)} (h : DisjointPairs ps) :
    (cnotGates ps h.1).Pairwise (fun g₁ g₂ => Disjoint g₁.support g₂.support) := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih h.tail⟩
    intro g hg
    obtain ⟨q, hq, hne, rfl⟩ := cnotGates_mem _ hg
    obtain ⟨h1, h2, h3, h4⟩ := h.head_disj hq
    simp [Gate.support, Finset.disjoint_left, h1, h2, h3, h4]

theorem hadGates_pairwise {ps : List (W × W)} (h : DisjointPairs ps) :
    (hadGates ps).Pairwise (fun g₁ g₂ => Disjoint g₁.support g₂.support) := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih h.tail⟩
    intro g hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    obtain ⟨h1, _, _, _⟩ := h.head_disj hq
    simp [Gate.support, h1]

def cnotLayer (ps : List (W × W)) (h : DisjointPairs ps) : Layer W :=
  ⟨cnotGates ps h.1, cnotGates_pairwise h⟩

def hadLayer (ps : List (W × W)) (h : DisjointPairs ps) : Layer W :=
  ⟨hadGates ps, hadGates_pairwise h⟩

/-- Two-layer Bell-basis Clifford on a disjoint list of pairs: `CNOT(a → b)` then `H(a)`. -/
def pairBell (ps : List (W × W)) (h : DisjointPairs ps) : Program W :=
  [cnotLayer ps h, hadLayer ps h]

/-- Inverse of `pairBell`: `H(a)` then `CNOT(a → b)`. -/
def pairBellInv (ps : List (W × W)) (h : DisjointPairs ps) : Program W :=
  [hadLayer ps h, cnotLayer ps h]

theorem pairBell_clifford (ps : List (W × W)) (h : DisjointPairs ps) :
    IsClifford (pairBell ps h) := by
  intro l hl g hg i bad
  simp only [pairBell, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · obtain ⟨_, _, _, eq⟩ := cnotGates_mem _ hg
    rw [eq] at bad; cases bad
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp hg
    rw [← eq] at bad; cases bad

theorem pairBellInv_clifford (ps : List (W × W)) (h : DisjointPairs ps) :
    IsClifford (pairBellInv ps h) := by
  intro l hl g hg i bad
  simp only [pairBellInv, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp hg
    rw [← eq] at bad; cases bad
  · obtain ⟨_, _, _, eq⟩ := cnotGates_mem _ hg
    rw [eq] at bad; cases bad

/-! ### Elementary gate algebra -/

def pauliZ (w : W) (ψ : Ket W) : Ket W :=
  fun x => phase (x w) * ψ x

def pauliX (w : W) (ψ : Ket W) : Ket W :=
  fun x => ψ (Function.update x w (!x w))

def pauliXZ [Fintype W] (a b : W → Bool) (ψ : Ket W) : Ket W :=
  fun x => (∏ w, phase (b w && x w)) * ψ (fun w => xor (x w) (a w))

def czAct (a b : W) (ψ : Ket W) : Ket W :=
  fun x => phase (x a && x b) * ψ x

def swapKet (a b : W) (ψ : Ket W) : Ket W :=
  fun x => ψ (x ∘ Equiv.swap a b)

private theorem flip_cnot_update_other {a b c : W} (hca : c ≠ a) (hcb : c ≠ b)
    (x : W → Bool) (v : Bool) :
    flipTargets a {b} (Function.update x c v) = Function.update (flipTargets a {b} x) c v := by
  funext j
  by_cases hjc : j = c
  · subst j
    simp [flipTargets, hcb, Function.update_self]
  · by_cases hjb : j = b
    · subst j
      simp [flipTargets, hjc, Ne.symm hca]
    · simp [flipTargets, hjc, hjb]

private theorem cnot_self_inv (a b : W) (hne : a ≠ b) (ψ : Ket W) :
    (Gate.cnot a b hne).act ((Gate.cnot a b hne).act ψ) = ψ := by
  funext x
  exact congrArg ψ (flipTargets_twice a {b} (by simp [hne]) x)

private theorem had_self_inv (a : W) (ψ : Ket W) :
    (Gate.H a).act ((Gate.H a).act ψ) = ψ := by
  funext x
  simp only [Gate.act, Slots.H, phase, Function.update_idem, Function.update_self]
  have h0 : Function.update x a (x a) = x := Function.update_eq_self a x
  cases h : x a
  · rw [h] at h0
    simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, neg_one_mul, h0]
    linear_combination 2 * scale_sq * ψ x
  · rw [h] at h0
    simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, neg_one_mul, h0]
    linear_combination 2 * scale_sq * ψ x

private theorem cnot_comm {a b c d : W} (hab : a ≠ b) (hcd : c ≠ d)
    (_h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) (ψ : Ket W) :
    (Gate.cnot a b hab).act ((Gate.cnot c d hcd).act ψ) =
      (Gate.cnot c d hcd).act ((Gate.cnot a b hab).act ψ) := by
  funext x
  apply congrArg ψ
  funext j
  by_cases hjb : j = b <;> by_cases hjd : j = d <;>
    simp [flipTargets, hjb, hjd, h2, h4, Ne.symm h3, Ne.symm h4]

private theorem had_comm {a c : W} (hac : a ≠ c) (ψ : Ket W) :
    (Gate.H a).act ((Gate.H c).act ψ) = (Gate.H c).act ((Gate.H a).act ψ) := by
  funext x
  simp only [Gate.act, Slots.H, Function.update_of_ne hac, Function.update_of_ne hac.symm]
  have hsw (u v : Bool) : Function.update (Function.update x a u) c v =
      Function.update (Function.update x c v) a u := Function.update_comm hac u v x
  simp only [hsw]
  ring

private theorem cnot_had_comm {a b c : W} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (ψ : Ket W) :
    (Gate.cnot a b hab).act ((Gate.H c).act ψ) = (Gate.H c).act ((Gate.cnot a b hab).act ψ) := by
  funext x
  simp only [Gate.act, Slots.H, flip_cnot_update_other hca hcb]
  have hx : flipTargets a {b} x c = x c := by simp [flipTargets, hcb]
  rw [hx]

private theorem cz_comm_cnot {a b c d : W} (hcd : c ≠ d)
    (_h1 : a ≠ c) (h2 : a ≠ d) (_h3 : b ≠ c) (h4 : b ≠ d) (ψ : Ket W) :
    czAct a b ((Gate.cnot c d hcd).act ψ) = (Gate.cnot c d hcd).act (czAct a b ψ) := by
  funext x
  simp [czAct, Gate.act, flipTargets, h2, h4]

private theorem cz_comm_had {a b c : W} (hca : c ≠ a) (hcb : c ≠ b) (ψ : Ket W) :
    czAct a b ((Gate.H c).act ψ) = (Gate.H c).act (czAct a b ψ) := by
  funext x
  simp only [czAct, Gate.act, Slots.H, Function.update_of_ne hca.symm, Function.update_of_ne hcb.symm]
  ring

private theorem swapKet_comm_cnot {a b c d : W} (hcd : c ≠ d)
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) (ψ : Ket W) :
    swapKet a b ((Gate.cnot c d hcd).act ψ) = (Gate.cnot c d hcd).act (swapKet a b ψ) := by
  funext x
  apply congrArg ψ
  funext j
  by_cases hjd : j = d
  · subst j
    have ha : Equiv.swap a b d = d := Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm
    have hc : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm
    simp [flipTargets, Function.comp_apply, ha, hc]
  · have hneq : Equiv.swap a b j ≠ d := by
      intro heq
      have h' := congrArg (Equiv.swap a b) heq
      rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm] at h'
      exact hjd h'
    simp [flipTargets, Function.comp_apply, hjd, hneq]

private theorem swapKet_comm_had {a b c : W} (hca : c ≠ a) (hcb : c ≠ b) (ψ : Ket W) :
    swapKet a b ((Gate.H c).act ψ) = (Gate.H c).act (swapKet a b ψ) := by
  funext x
  have hc : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne hca hcb
  simp only [swapKet, Gate.act, Slots.H, Function.comp_apply, hc]
  have hupd (v : Bool) : Function.update (x ∘ Equiv.swap a b) c v =
      (Function.update x c v) ∘ Equiv.swap a b := by
    funext j
    by_cases hj : j = c
    · subst j; simp [hc]
    · have hneq : Equiv.swap a b j ≠ c := by
        intro heq
        have h' := congrArg (Equiv.swap a b) heq
        rw [Equiv.swap_apply_self, hc] at h'
        exact hj h'
      simp [hj, hneq]
  simp only [hupd]

private theorem sweep_cnotGates_comm_cnot {a b : W} (hab : a ≠ b) {ps : List (W × W)}
    (h : ∀ p ∈ ps, p.1 ≠ p.2) (hd : ∀ p ∈ ps, a ≠ p.1 ∧ a ≠ p.2 ∧ b ≠ p.1 ∧ b ≠ p.2) (ψ : Ket W) :
    sweep (cnotGates ps h) ((Gate.cnot a b hab).act ψ) =
      (Gate.cnot a b hab).act (sweep (cnotGates ps h) ψ) := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hd p List.mem_cons_self
    simp only [cnotGates, sweep_cons]
    rw [cnot_comm _ hab h1.symm h3.symm h2.symm h4.symm]
    exact ih _ (fun q hq => hd q (List.mem_cons_of_mem _ hq)) _

private theorem sweep_cnotGates_comm_had {a : W} {ps : List (W × W)}
    (h : ∀ p ∈ ps, p.1 ≠ p.2) (hd : ∀ p ∈ ps, a ≠ p.1 ∧ a ≠ p.2) (ψ : Ket W) :
    sweep (cnotGates ps h) ((Gate.H a).act ψ) =
      (Gate.H a).act (sweep (cnotGates ps h) ψ) := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := hd p List.mem_cons_self
    simp only [cnotGates, sweep_cons]
    rw [cnot_had_comm _ h1 h2]
    exact ih _ (fun q hq => hd q (List.mem_cons_of_mem _ hq)) _

private theorem sweep_hadGates_comm_cnot {a b : W} (hab : a ≠ b) {ps : List (W × W)}
    (hd : ∀ p ∈ ps, a ≠ p.1 ∧ b ≠ p.1) (ψ : Ket W) :
    sweep (hadGates ps) ((Gate.cnot a b hab).act ψ) =
      (Gate.cnot a b hab).act (sweep (hadGates ps) ψ) := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := hd p List.mem_cons_self
    simp only [hadGates, List.map_cons, sweep_cons]
    rw [← cnot_had_comm hab h1.symm h2.symm]
    exact ih (fun q hq => hd q (List.mem_cons_of_mem _ hq)) _

private theorem sweep_hadGates_comm_had {a : W} {ps : List (W × W)}
    (hd : ∀ p ∈ ps, a ≠ p.1) (ψ : Ket W) :
    sweep (hadGates ps) ((Gate.H a).act ψ) = (Gate.H a).act (sweep (hadGates ps) ψ) := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    have h1 := hd p List.mem_cons_self
    simp only [hadGates, List.map_cons, sweep_cons]
    rw [had_comm h1.symm]
    exact ih (fun q hq => hd q (List.mem_cons_of_mem _ hq)) _

private theorem hadGates_cons (a b : W) (ps : List (W × W)) :
    hadGates ((a, b) :: ps) = Gate.H a :: hadGates ps := rfl

private theorem pairBell_cons {a b : W} {ps : List (W × W)} (h : DisjointPairs ((a, b) :: ps))
    (ψ : Ket W) :
    run (pairBell ((a, b) :: ps) h) ψ =
      (Gate.H a).act ((Gate.cnot a b h.head_ne).act (run (pairBell ps h.tail) ψ)) := by
  have hd : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2 := fun q hq => h.head_disj hq
  simp only [pairBell, run_cons, run_nil, cnotLayer, hadLayer, cnotGates, hadGates_cons, sweep_cons]
  rw [sweep_cnotGates_comm_cnot h.head_ne _ hd,
    sweep_hadGates_comm_had (fun q hq => (hd q hq).1),
    sweep_hadGates_comm_cnot h.head_ne (fun q hq => ⟨(hd q hq).1, (hd q hq).2.2.1⟩)]

private theorem pairBellInv_cons {a b : W} {ps : List (W × W)} (h : DisjointPairs ((a, b) :: ps))
    (ψ : Ket W) :
    run (pairBellInv ((a, b) :: ps) h) ψ =
      (Gate.cnot a b h.head_ne).act ((Gate.H a).act (run (pairBellInv ps h.tail) ψ)) := by
  have hd : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2 := fun q hq => h.head_disj hq
  simp only [pairBellInv, run_cons, run_nil, cnotLayer, hadLayer, cnotGates, hadGates_cons, sweep_cons]
  rw [sweep_hadGates_comm_had (fun q hq => (hd q hq).1),
    sweep_cnotGates_comm_cnot h.head_ne _ hd,
    sweep_cnotGates_comm_had _ (fun q hq => ⟨(hd q hq).1, (hd q hq).2.1⟩)]

private theorem pairBell_comm_pairOp {a b : W} (hab : a ≠ b) {ps : List (W × W)} (h : DisjointPairs ps)
    (hd : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2) (ψ : Ket W) :
    run (pairBell ps h) ((Gate.cnot a b hab).act ((Gate.H a).act ψ)) =
      (Gate.cnot a b hab).act ((Gate.H a).act (run (pairBell ps h) ψ)) := by
  simp only [pairBell, run_cons, run_nil, cnotLayer, hadLayer]
  rw [sweep_cnotGates_comm_cnot hab _ hd,
    sweep_cnotGates_comm_had _ (fun q hq => ⟨(hd q hq).1, (hd q hq).2.1⟩),
    sweep_hadGates_comm_cnot hab (fun q hq => ⟨(hd q hq).1, (hd q hq).2.2.1⟩),
    sweep_hadGates_comm_had (fun q hq => (hd q hq).1)]

private theorem pairBellInv_comm_pairOp {a b : W} (hab : a ≠ b) {ps : List (W × W)} (h : DisjointPairs ps)
    (hd : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2) (ψ : Ket W) :
    run (pairBellInv ps h) ((Gate.H a).act ((Gate.cnot a b hab).act ψ)) =
      (Gate.H a).act ((Gate.cnot a b hab).act (run (pairBellInv ps h) ψ)) := by
  simp only [pairBellInv, run_cons, run_nil, cnotLayer, hadLayer]
  rw [sweep_hadGates_comm_had (fun q hq => (hd q hq).1),
    sweep_hadGates_comm_cnot hab (fun q hq => ⟨(hd q hq).1, (hd q hq).2.2.1⟩),
    sweep_cnotGates_comm_had _ (fun q hq => ⟨(hd q hq).1, (hd q hq).2.1⟩),
    sweep_cnotGates_comm_cnot hab _ hd]

theorem pairBell_cancel (ps : List (W × W)) (h : DisjointPairs ps) (ψ : Ket W) :
    run (pairBellInv ps h) (run (pairBell ps h) ψ) = ψ := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    rw [pairBell_cons, pairBellInv_cons,
      pairBellInv_comm_pairOp h.head_ne h.tail (fun q hq => h.head_disj hq),
      had_self_inv, cnot_self_inv, ih h.tail]

theorem pairBellInv_cancel (ps : List (W × W)) (h : DisjointPairs ps) (ψ : Ket W) :
    run (pairBell ps h) (run (pairBellInv ps h) ψ) = ψ := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    rw [pairBellInv_cons, pairBell_cons,
      pairBell_comm_pairOp h.head_ne h.tail (fun q hq => h.head_disj hq),
      cnot_self_inv, had_self_inv, ih h.tail]

/-! ### Exact SWAP diagonalization and Bell swap eigenvalue for disjoint pairs -/

def pairQuad (ps : List (W × W)) (z : W → Bool) : Bool :=
  ps.foldr (fun p acc => xor (z p.1 && z p.2) acc) false

def pairDiag (ps : List (W × W)) (ψ : Ket W) : Ket W :=
  fun z => phase (pairQuad ps z) * ψ z

def pairSwap : List (W × W) → W → W
  | [], w => w
  | (a, b) :: ps, w => if w = a then b else if w = b then a else pairSwap ps w

omit [DecidableEq W] in
private theorem pairDiag_cons (a b : W) (ps : List (W × W)) (ψ : Ket W) :
    pairDiag ((a, b) :: ps) ψ = czAct a b (pairDiag ps ψ) := by
  funext z
  simp only [pairDiag, czAct, pairQuad, List.foldr_cons]
  cases z a && z b <;> cases List.foldr (fun p acc => xor (z p.1 && z p.2) acc) false ps <;>
    simp [phase]

private theorem pairSwap_cons {a b : W} {ps : List (W × W)} (h : DisjointPairs ((a, b) :: ps)) :
    pairSwap ((a, b) :: ps) = Equiv.swap a b ∘ pairSwap ps := by
  have hfix : ∀ (qs : List (W × W)) (w : W), (∀ p ∈ qs, w ≠ p.1 ∧ w ≠ p.2) → pairSwap qs w = w := by
    intro qs
    induction qs with
    | nil => intro _ _; rfl
    | cons q qs ih =>
      intro w hw
      obtain ⟨h1, h2⟩ := hw q List.mem_cons_self
      simp [pairSwap, h1, h2, ih w (fun r hr => hw r (List.mem_cons_of_mem _ hr))]
  have havoid : ∀ (qs : List (W × W)) (x w : W),
      (∀ p ∈ qs, x ≠ p.1 ∧ x ≠ p.2) → w ≠ x → pairSwap qs w ≠ x := by
    intro qs
    induction qs with
    | nil => intro _ _ _ hwx; exact hwx
    | cons q qs ih =>
      intro x w hx hwx
      obtain ⟨hx1, hx2⟩ := hx q List.mem_cons_self
      rcases q with ⟨c, d⟩
      dsimp only [pairSwap]
      split_ifs with hwc hwd
      · exact hx2.symm
      · exact hx1.symm
      · exact ih x w (fun r hr => hx r (List.mem_cons_of_mem _ hr)) hwx
  have hda : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 := fun q hq => ⟨(h.head_disj hq).1, (h.head_disj hq).2.1⟩
  have hdb : ∀ q ∈ ps, b ≠ q.1 ∧ b ≠ q.2 := fun q hq => ⟨(h.head_disj hq).2.2.1, (h.head_disj hq).2.2.2⟩
  have ha : pairSwap ps a = a := hfix ps a hda
  have hb : pairSwap ps b = b := hfix ps b hdb
  funext w
  by_cases hwa : w = a
  · subst w; simp [pairSwap, ha, Equiv.swap_apply_left]
  · by_cases hwb : w = b
    · subst w; simp [pairSwap, hwa, hb, Equiv.swap_apply_right]
    · have hne_a : pairSwap ps w ≠ a := havoid ps a w hda hwa
      have hne_b : pairSwap ps w ≠ b := havoid ps b w hdb hwb
      simp [pairSwap, hwa, hwb, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]

private theorem cnot_had_cz_eq_swap {a b : W} (hab : a ≠ b) (ψ : Ket W) :
    (Gate.cnot a b hab).act ((Gate.H a).act (czAct a b ((Gate.H a).act ((Gate.cnot a b hab).act ψ)))) =
      swapKet a b ψ := by
  funext x
  simp only [Gate.act, czAct, Slots.H, swapKet]
  have hupdate (u : Bool) :
      flipTargets a {b} (Function.update (flipTargets a {b} x) a u) =
        Function.update (Function.update x a u) b (xor (x b) (xor (x a) u)) := by
    funext j
    by_cases hjb : j = b
    · subst j
      simp only [flipTargets, Finset.mem_singleton, ite_true, Function.update_of_ne hab.symm,
        Function.update_self]
      cases x b <;> cases x a <;> cases u <;> rfl
    · by_cases hja : j = a
      · subst j; simp [flipTargets, hab]
      · simp [flipTargets, hjb, hja]
  have hf_eq (u : Bool) :
      Function.update (flipTargets a {b} x) a u b = xor (x b) (x a) := by
    simp [flipTargets, hab.symm]
  have hfa : flipTargets a {b} x a = x a := by simp [flipTargets, hab]
  have hsw_eq : x ∘ Equiv.swap a b =
      Function.update (Function.update x a (x b)) b (x a) := by
    funext j
    by_cases hjb : j = b
    · subst j; simp [Equiv.swap_apply_right]
    · by_cases hja : j = a
      · subst j; simp [Equiv.swap_apply_left, hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hja hjb, hjb, hja]
  simp only [Function.update_idem, Function.update_self, hfa, hf_eq, hupdate, hsw_eq]
  cases ha : x a <;> cases hb : x b <;>
    simp only [Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, phase, ite_true, ite_false,
      Bool.false_eq_true, one_mul, neg_one_mul]
  · linear_combination 2 * scale_sq * ψ (Function.update (Function.update x a false) b false)
  · linear_combination 2 * scale_sq * ψ (Function.update (Function.update x a true) b false)
  · linear_combination 2 * scale_sq * ψ (Function.update (Function.update x a false) b true)
  · linear_combination 2 * scale_sq * ψ (Function.update (Function.update x a true) b true)

private theorem cnot_had_swap_eigen {a b : W} (hab : a ≠ b) (ψ : Ket W) (y : W → Bool) :
    ((Gate.H a).act ((Gate.cnot a b hab).act (swapKet a b ψ))) y =
      phase (y a && y b) * ((Gate.H a).act ((Gate.cnot a b hab).act ψ)) y := by
  simp only [Gate.act, Slots.H, swapKet]
  have hf (u : Bool) :
      flipTargets a {b} (Function.update y a u) =
        Function.update (Function.update y a u) b (xor (y b) u) := by
    funext j
    by_cases hjb : j = b
    · subst j; simp [flipTargets, hab.symm]
    · by_cases hja : j = a
      · subst j; simp [flipTargets, hab]
      · simp [flipTargets, hjb, hja]
  have hcomp (u v : Bool) :
      Function.update (Function.update y a u) b v ∘ Equiv.swap a b =
      Function.update (Function.update y a v) b u := by
    funext j
    by_cases hjb : j = b
    · subst j; simp [Equiv.swap_apply_right, hab]
    · by_cases hja : j = a
      · subst j; simp [Equiv.swap_apply_left, hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hja hjb, hjb, hja]
  simp only [hf, hcomp]
  cases ha : y a <;> cases hb : y b <;>
    simp only [phase, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      one_mul, neg_one_mul] <;> ring

private theorem pairBellInv_comm_cz_pair {a b : W} {ps : List (W × W)} (h : DisjointPairs ps)
    (hd : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2) (ψ : Ket W) :
    run (pairBellInv ps h) (czAct a b ψ) = czAct a b (run (pairBellInv ps h) ψ) := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨c, d⟩
    obtain ⟨h1, h2, h3, h4⟩ := hd (c, d) List.mem_cons_self
    rw [pairBellInv_cons, pairBellInv_cons,
      ih h.tail (fun r hr => hd r (List.mem_cons_of_mem _ hr)),
      ← cz_comm_had h1.symm h3.symm, ← cz_comm_cnot h.head_ne h1 h2 h3 h4]

private theorem swapKet_comm_pairBell {a b : W} {ps : List (W × W)} (h : DisjointPairs ps)
    (hd : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2) (ψ : Ket W) :
    swapKet a b (run (pairBell ps h) ψ) = run (pairBell ps h) (swapKet a b ψ) := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨c, d⟩
    obtain ⟨h1, h2, h3, h4⟩ := hd (c, d) List.mem_cons_self
    rw [pairBell_cons, pairBell_cons, swapKet_comm_had h1.symm h3.symm,
      swapKet_comm_cnot h.head_ne h1 h2 h3 h4,
      ih h.tail (fun r hr => hd r (List.mem_cons_of_mem _ hr))]

/-- Disjoint two-qubit Bell circuits diagonalize `pairSwap ps` into the quadratic phase `pairDiag ps`. -/
theorem pairBell_diag_eq_swap (ps : List (W × W)) (h : DisjointPairs ps) (ψ : Ket W) :
    run (pairBellInv ps h) (pairDiag ps (run (pairBell ps h) ψ)) =
      fun x => ψ (x ∘ pairSwap ps) := by
  have hdiag_nil : ∀ φ : Ket W, pairDiag [] φ = φ := by
    intro φ; funext z; simp [pairDiag, pairQuad, phase]
  have hdiag_comm : ∀ (a b : W) (hab : a ≠ b) (qs : List (W × W)),
      (∀ q ∈ qs, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2) →
      ∀ φ : Ket W, pairDiag qs ((Gate.H a).act ((Gate.cnot a b hab).act φ)) =
        (Gate.H a).act ((Gate.cnot a b hab).act (pairDiag qs φ)) := by
    intro a b hab qs
    induction qs with
    | nil => intro _ φ; simp only [hdiag_nil]
    | cons q qs ihq =>
      intro hd φ
      rcases q with ⟨c, d⟩
      obtain ⟨h1, h2, h3, h4⟩ := hd (c, d) List.mem_cons_self
      rw [pairDiag_cons, pairDiag_cons,
        ihq (fun r hr => hd r (List.mem_cons_of_mem _ hr)),
        cz_comm_had h1 h2, cz_comm_cnot hab h1.symm h3.symm h2.symm h4.symm]
  induction ps generalizing ψ with
  | nil =>
    funext x
    simp [pairBell, pairBellInv, cnotLayer, hadLayer, cnotGates, hadGates, pairSwap, hdiag_nil,
      run_cons, run_nil, sweep_nil, Function.comp_def]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    have hd : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2 := fun q hq => h.head_disj hq
    rw [pairBell_cons, pairDiag_cons, pairBellInv_cons,
      hdiag_comm a b h.head_ne ps hd, pairBellInv_comm_cz_pair h.tail hd,
      pairBellInv_comm_pairOp h.head_ne h.tail hd, ih h.tail, cnot_had_cz_eq_swap h.head_ne,
      pairSwap_cons h]
    rfl

/-- Swapping every pair in `ps` multiplies `run (pairBell ps h) ψ` at output `y` by `phase (pairQuad ps y)`. -/
theorem pairBell_swap_eigen (ps : List (W × W)) (h : DisjointPairs ps) (ψ : Ket W) (y : W → Bool) :
    run (pairBell ps h) (fun x => ψ (x ∘ pairSwap ps)) y =
      phase (pairQuad ps y) * run (pairBell ps h) ψ y := by
  have hupd : ∀ (a : W) (qs : List (W × W)), (∀ q ∈ qs, a ≠ q.1 ∧ a ≠ q.2) →
      ∀ (x : W → Bool) (u : Bool), pairQuad qs (Function.update x a u) = pairQuad qs x := by
    intro a qs
    induction qs with
    | nil => intro _ _ _; rfl
    | cons q qs ihq =>
      intro hd x u
      rcases q with ⟨c, d⟩
      obtain ⟨h1, h2⟩ := hd (c, d) List.mem_cons_self
      simp only [pairQuad, List.foldr_cons, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]
      exact congrArg (xor (x c && x d)) (ihq (fun r hr => hd r (List.mem_cons_of_mem _ hr)) x u)
  have hflip : ∀ (a b : W) (qs : List (W × W)), (∀ q ∈ qs, b ≠ q.1 ∧ b ≠ q.2) →
      ∀ (x : W → Bool), pairQuad qs (flipTargets a {b} x) = pairQuad qs x := by
    intro a b qs
    induction qs with
    | nil => intro _ _; rfl
    | cons q qs ihq =>
      intro hd x
      rcases q with ⟨c, d⟩
      obtain ⟨h3, h4⟩ := hd (c, d) List.mem_cons_self
      change xor (flipTargets a {b} x c && flipTargets a {b} x d) (pairQuad qs (flipTargets a {b} x)) =
        xor (x c && x d) (pairQuad qs x)
      have hc : flipTargets a {b} x c = x c := by simp [flipTargets, h3.symm]
      have hd' : flipTargets a {b} x d = x d := by simp [flipTargets, h4.symm]
      rw [hc, hd', ihq (fun r hr => hd r (List.mem_cons_of_mem _ hr)) x]
  induction ps generalizing ψ y with
  | nil =>
    simp [pairBell, pairSwap, pairQuad, phase, run_cons, run_nil, cnotLayer, hadLayer,
      cnotGates, hadGates]
    rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    have hd : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2 := fun q hq => h.head_disj hq
    rw [pairSwap_cons h, pairBell_cons, pairBell_cons]
    have hstep : (fun x => ψ (x ∘ (Equiv.swap a b ∘ pairSwap ps))) =
        swapKet a b (fun x => ψ (x ∘ pairSwap ps)) := rfl
    rw [hstep, ← swapKet_comm_pairBell h.tail hd, cnot_had_swap_eigen h.head_ne]
    have hpull : ((Gate.H a).act ((Gate.cnot a b h.head_ne).act
        (run (pairBell ps h.tail) (fun x => ψ (x ∘ pairSwap ps))))) y =
        phase (pairQuad ps y) *
          ((Gate.H a).act ((Gate.cnot a b h.head_ne).act (run (pairBell ps h.tail) ψ))) y := by
      simp only [Gate.act, Slots.H]
      rw [ih h.tail ψ (flipTargets a {b} (Function.update y a false)),
        ih h.tail ψ (flipTargets a {b} (Function.update y a true)),
        hflip a b ps (fun q hq => ⟨(hd q hq).2.2.1, (hd q hq).2.2.2⟩),
        hflip a b ps (fun q hq => ⟨(hd q hq).2.2.1, (hd q hq).2.2.2⟩),
        hupd a ps (fun q hq => ⟨(hd q hq).1, (hd q hq).2.1⟩),
        hupd a ps (fun q hq => ⟨(hd q hq).1, (hd q hq).2.1⟩)]
      ring
    rw [hpull, ← mul_assoc]
    congr 1
    simp only [pairQuad, List.foldr_cons]
    cases y a && y b <;> cases List.foldr (fun p acc => xor (y p.1 && y p.2) acc) false ps <;>
      simp [phase]

/-! ### Exact single-qubit Pauli conjugations of `pairBell` and `pairBellInv` -/

private theorem had_conj_Z (a : W) (ψ : Ket W) :
    (Gate.H a).act (pauliZ a ((Gate.H a).act ψ)) = pauliX a ψ := by
  funext x
  simp only [Gate.act, pauliZ, pauliX, Slots.H, Function.update_idem, Function.update_self]
  cases ha : x a <;> simp only [phase, ite_true, ite_false, Bool.false_eq_true, one_mul, neg_one_mul,
    Bool.not_false, Bool.not_true]
  · linear_combination 2 * scale_sq * ψ (Function.update x a true)
  · linear_combination 2 * scale_sq * ψ (Function.update x a false)

private theorem had_conj_X (a : W) (ψ : Ket W) :
    (Gate.H a).act (pauliX a ((Gate.H a).act ψ)) = pauliZ a ψ := by
  have h := congrArg (Gate.H a).act (had_conj_Z a ((Gate.H a).act ψ))
  rw [had_self_inv, had_self_inv] at h
  exact h.symm

private theorem had_comm_Z_other {a c : W} (hca : c ≠ a) (ψ : Ket W) :
    (Gate.H a).act (pauliZ c ψ) = pauliZ c ((Gate.H a).act ψ) := by
  funext x
  simp only [Gate.act, pauliZ, Slots.H, Function.update_of_ne hca]
  ring

private theorem had_comm_X_other {a c : W} (hca : c ≠ a) (ψ : Ket W) :
    (Gate.H a).act (pauliX c ψ) = pauliX c ((Gate.H a).act ψ) := by
  funext x
  simp only [Gate.act, pauliX, Slots.H, Function.update_of_ne hca, Function.update_of_ne hca.symm]
  have hsw (u : Bool) : Function.update (Function.update x a u) c (!x c) =
      Function.update (Function.update x c (!x c)) a u := Function.update_comm hca.symm u (!x c) x
  simp only [hsw]

private theorem cnot_conj_Z_ctrl {a b : W} (hab : a ≠ b) (ψ : Ket W) :
    (Gate.cnot a b hab).act (pauliZ a ((Gate.cnot a b hab).act ψ)) = pauliZ a ψ := by
  funext x
  simp only [Gate.act, pauliZ]
  rw [flipTargets_twice a {b} (by simp [hab])]
  simp [flipTargets, hab]

private theorem cnot_conj_Z_tgt {a b : W} (hab : a ≠ b) (ψ : Ket W) :
    (Gate.cnot a b hab).act (pauliZ b ((Gate.cnot a b hab).act ψ)) = pauliZ a (pauliZ b ψ) := by
  funext x
  simp only [Gate.act, pauliZ]
  rw [flipTargets_twice a {b} (by simp [hab])]
  simp only [flipTargets, Finset.mem_singleton, ite_true]
  cases x a <;> cases x b <;> simp [phase]

private theorem cnot_conj_X_ctrl {a b : W} (hab : a ≠ b) (ψ : Ket W) :
    (Gate.cnot a b hab).act (pauliX a ((Gate.cnot a b hab).act ψ)) = pauliX a (pauliX b ψ) := by
  funext x
  simp only [Gate.act, pauliX]
  apply congrArg ψ
  funext j
  by_cases hjb : j = b
  · subst j
    simp only [flipTargets, Finset.mem_singleton, ite_true, Function.update_of_ne hab.symm,
      Function.update_self, hab, ite_false]
    cases x a <;> cases x b <;> rfl
  · by_cases hja : j = a
    · subst j; simp [flipTargets, hab]
    · simp [flipTargets, hjb, hja]

private theorem cnot_conj_X_tgt {a b : W} (hab : a ≠ b) (ψ : Ket W) :
    (Gate.cnot a b hab).act (pauliX b ((Gate.cnot a b hab).act ψ)) = pauliX b ψ := by
  funext x
  simp only [Gate.act, pauliX]
  apply congrArg ψ
  funext j
  by_cases hjb : j = b
  · subst j
    simp only [flipTargets, Finset.mem_singleton, ite_true, Function.update_of_ne hab,
      Function.update_self, hab, ite_false]
    cases x a <;> cases x b <;> rfl
  · simp [flipTargets, hjb]

private theorem cnot_comm_Z_other {a b c : W} (hab : a ≠ b) (_hca : c ≠ a) (hcb : c ≠ b) (ψ : Ket W) :
    (Gate.cnot a b hab).act (pauliZ c ψ) = pauliZ c ((Gate.cnot a b hab).act ψ) := by
  funext x
  simp [Gate.act, pauliZ, flipTargets, hcb]

private theorem cnot_comm_X_other {a b c : W} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (ψ : Ket W) :
    (Gate.cnot a b hab).act (pauliX c ψ) = pauliX c ((Gate.cnot a b hab).act ψ) := by
  funext x
  simp only [Gate.act, pauliX]
  have hx : flipTargets a {b} x c = x c := by simp [flipTargets, hcb]
  rw [hx, flip_cnot_update_other hca hcb]

private theorem pauliZ_pauliX_comm {a b : W} (hab : a ≠ b) (ψ : Ket W) :
    pauliZ a (pauliX b ψ) = pauliX b (pauliZ a ψ) := by
  funext x
  simp only [pauliZ, pauliX, Function.update_of_ne hab]

private theorem pairBell_comm_Z_outside {ps : List (W × W)} (h : DisjointPairs ps) {w : W}
    (hw : ∀ p ∈ ps, w ≠ p.1 ∧ w ≠ p.2) (ψ : Ket W) :
    run (pairBell ps h) (pauliZ w ψ) = pauliZ w (run (pairBell ps h) ψ) := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    obtain ⟨h1, h2⟩ := hw (a, b) List.mem_cons_self
    rw [pairBell_cons, pairBell_cons, ih h.tail (fun q hq => hw q (List.mem_cons_of_mem _ hq)),
      cnot_comm_Z_other h.head_ne h1 h2, had_comm_Z_other h1]

private theorem pairBell_comm_X_outside {ps : List (W × W)} (h : DisjointPairs ps) {w : W}
    (hw : ∀ p ∈ ps, w ≠ p.1 ∧ w ≠ p.2) (ψ : Ket W) :
    run (pairBell ps h) (pauliX w ψ) = pauliX w (run (pairBell ps h) ψ) := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    obtain ⟨h1, h2⟩ := hw (a, b) List.mem_cons_self
    rw [pairBell_cons, pairBell_cons, ih h.tail (fun q hq => hw q (List.mem_cons_of_mem _ hq)),
      cnot_comm_X_other h.head_ne h1 h2, had_comm_X_other h1]

private theorem pairBellInv_comm_Z_outside {ps : List (W × W)} (h : DisjointPairs ps) {w : W}
    (hw : ∀ p ∈ ps, w ≠ p.1 ∧ w ≠ p.2) (ψ : Ket W) :
    run (pairBellInv ps h) (pauliZ w ψ) = pauliZ w (run (pairBellInv ps h) ψ) := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    obtain ⟨h1, h2⟩ := hw (a, b) List.mem_cons_self
    rw [pairBellInv_cons, pairBellInv_cons, ih h.tail (fun q hq => hw q (List.mem_cons_of_mem _ hq)),
      had_comm_Z_other h1, cnot_comm_Z_other h.head_ne h1 h2]

private theorem pairBellInv_comm_X_outside {ps : List (W × W)} (h : DisjointPairs ps) {w : W}
    (hw : ∀ p ∈ ps, w ≠ p.1 ∧ w ≠ p.2) (ψ : Ket W) :
    run (pairBellInv ps h) (pauliX w ψ) = pauliX w (run (pairBellInv ps h) ψ) := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    obtain ⟨h1, h2⟩ := hw (a, b) List.mem_cons_self
    rw [pairBellInv_cons, pairBellInv_cons, ih h.tail (fun q hq => hw q (List.mem_cons_of_mem _ hq)),
      had_comm_X_other h1, cnot_comm_X_other h.head_ne h1 h2]

/-- Generic local-conjugation lifting for `pairBell ps h`: any operator `P` supported on
`(a, b) ∈ ps` conjugates by `pairBell` exactly as it conjugates by `H(a) ∘ CNOT(a → b)`. -/
private theorem pairBell_conj_mem {ps : List (W × W)} (h : DisjointPairs ps) {a b : W}
    (hab : (a, b) ∈ ps) (P Q : Ket W → Ket W)
    (hcommCnot : ∀ c d (hcd : c ≠ d), a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ∀ φ, (Gate.cnot c d hcd).act (P φ) = P ((Gate.cnot c d hcd).act φ))
    (hcommHad : ∀ c, a ≠ c → b ≠ c → ∀ φ, (Gate.H c).act (P φ) = P ((Gate.H c).act φ))
    (hlocal : ∀ (hne : a ≠ b) (φ : Ket W),
      (Gate.H a).act ((Gate.cnot a b hne).act (P ((Gate.cnot a b hne).act ((Gate.H a).act φ)))) = Q φ)
    (ψ : Ket W) :
    run (pairBell ps h) (P (run (pairBellInv ps h) ψ)) = Q ψ := by
  have hcommTail : ∀ (qs : List (W × W)) (hq : DisjointPairs qs),
      (∀ q ∈ qs, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2) →
      ∀ φ, run (pairBell qs hq) (P φ) = P (run (pairBell qs hq) φ) := by
    intro qs hq hd
    induction qs with
    | nil => intro φ; rfl
    | cons q qs ih =>
      rcases q with ⟨c, d⟩
      obtain ⟨h1, h2, h3, h4⟩ := hd (c, d) List.mem_cons_self
      intro φ
      rw [pairBell_cons, pairBell_cons, ih hq.tail (fun r hr => hd r (List.mem_cons_of_mem _ hr)),
        hcommCnot c d hq.head_ne h1 h2 h3 h4, hcommHad c h1 h3]
  induction ps generalizing ψ with
  | nil => simp at hab
  | cons p ps ih =>
    rcases p with ⟨c, d⟩
    rcases List.mem_cons.mp hab with eq | hmem
    · cases eq
      have hd : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2 := fun q hq => h.head_disj hq
      rw [pairBellInv_cons, pairBell_cons, hcommTail ps h.tail hd,
        pairBell_comm_pairOp h.head_ne h.tail hd, pairBellInv_cancel, hlocal h.head_ne]
    · obtain ⟨h1, h2, h3, h4⟩ := h.head_disj hmem
      have hd : ∀ q ∈ ps, c ≠ q.1 ∧ c ≠ q.2 ∧ d ≠ q.1 ∧ d ≠ q.2 := fun q hq => h.head_disj hq
      rw [pairBellInv_cons, pairBell_cons,
        ← hcommCnot c d h.head_ne h1.symm h3.symm h2.symm h4.symm,
        ← hcommHad c h1.symm h2.symm,
        pairBell_comm_pairOp h.head_ne h.tail hd,
        cnot_self_inv, had_self_inv, ih h.tail hmem]

/-- Generic local-conjugation lifting for `pairBellInv ps h`: any operator `P` supported on
`(a, b) ∈ ps` conjugates by `pairBellInv` exactly as it conjugates by `CNOT(a → b) ∘ H(a)`. -/
private theorem pairBellInv_conj_mem {ps : List (W × W)} (h : DisjointPairs ps) {a b : W}
    (hab : (a, b) ∈ ps) (P Q : Ket W → Ket W)
    (hcommCnot : ∀ c d (hcd : c ≠ d), a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ∀ φ, (Gate.cnot c d hcd).act (P φ) = P ((Gate.cnot c d hcd).act φ))
    (hcommHad : ∀ c, a ≠ c → b ≠ c → ∀ φ, (Gate.H c).act (P φ) = P ((Gate.H c).act φ))
    (hlocal : ∀ (hne : a ≠ b) (φ : Ket W),
      (Gate.cnot a b hne).act ((Gate.H a).act (P ((Gate.H a).act ((Gate.cnot a b hne).act φ)))) = Q φ)
    (ψ : Ket W) :
    run (pairBellInv ps h) (P (run (pairBell ps h) ψ)) = Q ψ := by
  have hcommTail : ∀ (qs : List (W × W)) (hq : DisjointPairs qs),
      (∀ q ∈ qs, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2) →
      ∀ φ, run (pairBellInv qs hq) (P φ) = P (run (pairBellInv qs hq) φ) := by
    intro qs hq hd
    induction qs with
    | nil => intro φ; rfl
    | cons q qs ih =>
      rcases q with ⟨c, d⟩
      obtain ⟨h1, h2, h3, h4⟩ := hd (c, d) List.mem_cons_self
      intro φ
      rw [pairBellInv_cons, pairBellInv_cons, ih hq.tail (fun r hr => hd r (List.mem_cons_of_mem _ hr)),
        hcommHad c h1 h3, hcommCnot c d hq.head_ne h1 h2 h3 h4]
  induction ps generalizing ψ with
  | nil => simp at hab
  | cons p ps ih =>
    rcases p with ⟨c, d⟩
    rcases List.mem_cons.mp hab with eq | hmem
    · cases eq
      have hd : ∀ q ∈ ps, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2 := fun q hq => h.head_disj hq
      rw [pairBell_cons, pairBellInv_cons, hcommTail ps h.tail hd,
        pairBellInv_comm_pairOp h.head_ne h.tail hd, pairBell_cancel, hlocal h.head_ne]
    · obtain ⟨h1, h2, h3, h4⟩ := h.head_disj hmem
      have hd : ∀ q ∈ ps, c ≠ q.1 ∧ c ≠ q.2 ∧ d ≠ q.1 ∧ d ≠ q.2 := fun q hq => h.head_disj hq
      rw [pairBell_cons, pairBellInv_cons,
        ← hcommHad c h1.symm h2.symm,
        ← hcommCnot c d h.head_ne h1.symm h3.symm h2.symm h4.symm,
        pairBellInv_comm_pairOp h.head_ne h.tail hd,
        had_self_inv, cnot_self_inv, ih h.tail hmem]

theorem pairBell_conj_Z_left {ps : List (W × W)} (h : DisjointPairs ps) {a b : W}
    (hab : (a, b) ∈ ps) (ψ : Ket W) :
    run (pairBell ps h) (pauliZ a (run (pairBellInv ps h) ψ)) = pauliX a ψ :=
  pairBell_conj_mem h hab (pauliZ a) (pauliX a)
    (fun _ _ hcd h1 h2 _ _ φ => cnot_comm_Z_other hcd h1 h2 φ)
    (fun _ h1 _ φ => had_comm_Z_other h1 φ)
    (fun hne φ => by rw [cnot_conj_Z_ctrl hne, had_conj_Z]) ψ

theorem pairBell_conj_Z_right {ps : List (W × W)} (h : DisjointPairs ps) {a b : W}
    (hab : (a, b) ∈ ps) (ψ : Ket W) :
    run (pairBell ps h) (pauliZ b (run (pairBellInv ps h) ψ)) = pauliX a (pauliZ b ψ) :=
  pairBell_conj_mem h hab (pauliZ b) (fun φ => pauliX a (pauliZ b φ))
    (fun _ _ hcd _ _ h3 h4 φ => cnot_comm_Z_other hcd h3 h4 φ)
    (fun _ _ h3 φ => had_comm_Z_other h3 φ)
    (fun hne φ => by
      rw [cnot_conj_Z_tgt hne]
      have hz : pauliZ a (pauliZ b ((Gate.H a).act φ)) = pauliZ b (pauliZ a ((Gate.H a).act φ)) := by
        funext x; simp only [pauliZ]; ring
      rw [hz, had_comm_Z_other hne.symm, had_conj_Z, pauliZ_pauliX_comm hne.symm]) ψ

theorem pairBell_conj_X_left {ps : List (W × W)} (h : DisjointPairs ps) {a b : W}
    (hab : (a, b) ∈ ps) (ψ : Ket W) :
    run (pairBell ps h) (pauliX a (run (pairBellInv ps h) ψ)) = pauliX b (pauliZ a ψ) :=
  pairBell_conj_mem h hab (pauliX a) (fun φ => pauliX b (pauliZ a φ))
    (fun _ _ hcd h1 h2 _ _ φ => cnot_comm_X_other hcd h1 h2 φ)
    (fun _ h1 _ φ => had_comm_X_other h1 φ)
    (fun hne φ => by rw [cnot_conj_X_ctrl hne, ← had_comm_X_other hne.symm, had_conj_X,
      pauliZ_pauliX_comm hne]) ψ

theorem pairBell_conj_X_right {ps : List (W × W)} (h : DisjointPairs ps) {a b : W}
    (hab : (a, b) ∈ ps) (ψ : Ket W) :
    run (pairBell ps h) (pauliX b (run (pairBellInv ps h) ψ)) = pauliX b ψ :=
  pairBell_conj_mem h hab (pauliX b) (pauliX b)
    (fun _ _ hcd _ _ h3 h4 φ => cnot_comm_X_other hcd h3 h4 φ)
    (fun _ _ h3 φ => had_comm_X_other h3 φ)
    (fun hne φ => by rw [cnot_conj_X_tgt hne, had_comm_X_other hne.symm, had_self_inv]) ψ

theorem pairBellInv_conj_Z_left {ps : List (W × W)} (h : DisjointPairs ps) {a b : W}
    (hab : (a, b) ∈ ps) (ψ : Ket W) :
    run (pairBellInv ps h) (pauliZ a (run (pairBell ps h) ψ)) = pauliX a (pauliX b ψ) :=
  pairBellInv_conj_mem h hab (pauliZ a) (fun φ => pauliX a (pauliX b φ))
    (fun _ _ hcd h1 h2 _ _ φ => cnot_comm_Z_other hcd h1 h2 φ)
    (fun _ h1 _ φ => had_comm_Z_other h1 φ)
    (fun hne φ => by rw [had_conj_Z, cnot_conj_X_ctrl hne]) ψ

theorem pairBellInv_conj_Z_right {ps : List (W × W)} (h : DisjointPairs ps) {a b : W}
    (hab : (a, b) ∈ ps) (ψ : Ket W) :
    run (pairBellInv ps h) (pauliZ b (run (pairBell ps h) ψ)) = pauliZ a (pauliZ b ψ) :=
  pairBellInv_conj_mem h hab (pauliZ b) (fun φ => pauliZ a (pauliZ b φ))
    (fun _ _ hcd _ _ h3 h4 φ => cnot_comm_Z_other hcd h3 h4 φ)
    (fun _ _ h3 φ => had_comm_Z_other h3 φ)
    (fun hne φ => by rw [had_comm_Z_other hne.symm, had_self_inv, cnot_conj_Z_tgt hne]) ψ

theorem pairBellInv_conj_X_left {ps : List (W × W)} (h : DisjointPairs ps) {a b : W}
    (hab : (a, b) ∈ ps) (ψ : Ket W) :
    run (pairBellInv ps h) (pauliX a (run (pairBell ps h) ψ)) = pauliZ a ψ :=
  pairBellInv_conj_mem h hab (pauliX a) (pauliZ a)
    (fun _ _ hcd h1 h2 _ _ φ => cnot_comm_X_other hcd h1 h2 φ)
    (fun _ h1 _ φ => had_comm_X_other h1 φ)
    (fun hne φ => by rw [had_conj_X, cnot_conj_Z_ctrl hne]) ψ

theorem pairBellInv_conj_X_right {ps : List (W × W)} (h : DisjointPairs ps) {a b : W}
    (hab : (a, b) ∈ ps) (ψ : Ket W) :
    run (pairBellInv ps h) (pauliX b (run (pairBell ps h) ψ)) = pauliX b ψ :=
  pairBellInv_conj_mem h hab (pauliX b) (pauliX b)
    (fun _ _ hcd _ _ h3 h4 φ => cnot_comm_X_other hcd h3 h4 φ)
    (fun _ _ h3 φ => had_comm_X_other h3 φ)
    (fun hne φ => by rw [had_comm_X_other hne.symm, had_self_inv, cnot_conj_X_tgt hne]) ψ

end DisjointPairs

/-! ## Unswitched catalyst Cliffords `uBell`, `rB`, and `cKappa` on `Fin (2 ^ k)` -/

section CatalystCliffords

/-- First involution `A` on `Fin (2 ^ k)`, matching `SiteCompiler.A (2 ^ k) odd`. -/
def permA (k : ℕ) (odd : Bool) (j : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨SiteCompiler.A (2 ^ k) odd j.val, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-- Second involution `B` on `Fin (2 ^ k)`, matching `SiteCompiler.B (2 ^ k)`. -/
def permB (k : ℕ) (j : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨SiteCompiler.B (2 ^ k) j.val, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

theorem permA_involutive (k : ℕ) (odd : Bool) : Function.Involutive (permA k odd) := by
  intro j
  apply Fin.ext
  change (2 ^ k + (if odd then 0 else 2) - ((2 ^ k + (if odd then 0 else 2) - j.val) % 2 ^ k)) % 2 ^ k = j.val
  have hlt := j.isLt
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  let c := 2 ^ k + (if odd then 0 else 2)
  have hmod : (c - j.val) % 2 ^ k + j.val ≡ c [MOD 2 ^ k] := by
    have h := (Nat.mod_modEq (c - j.val) (2 ^ k)).add_right j.val
    simpa only [Nat.sub_add_cancel (show j.val ≤ c by dsimp [c]; omega)] using h
  have hmod2 : (c - ((c - j.val) % 2 ^ k)) % 2 ^ k + ((c - j.val) % 2 ^ k) ≡ c [MOD 2 ^ k] := by
    have h1 := Nat.mod_lt (c - j.val) hpos
    have h := (Nat.mod_modEq (c - ((c - j.val) % 2 ^ k)) (2 ^ k)).add_right ((c - j.val) % 2 ^ k)
    simpa only [Nat.sub_add_cancel (show (c - j.val) % 2 ^ k ≤ c by dsimp [c]; omega)] using h
  have hsame := hmod2.trans hmod.symm
  rw [Nat.add_comm ((c - j.val) % 2 ^ k) j.val] at hsame
  exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hsame).eq_of_lt_of_lt (Nat.mod_lt _ hpos) hlt

theorem permB_involutive (k : ℕ) : Function.Involutive (permB k) := by
  intro j
  apply Fin.ext
  change (2 ^ k + 1 - ((2 ^ k + 1 - j.val) % 2 ^ k)) % 2 ^ k = j.val
  have hlt := j.isLt
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  let c := 2 ^ k + 1
  have hmod : (c - j.val) % 2 ^ k + j.val ≡ c [MOD 2 ^ k] := by
    have h := (Nat.mod_modEq (c - j.val) (2 ^ k)).add_right j.val
    simpa only [Nat.sub_add_cancel (show j.val ≤ c by dsimp [c]; omega)] using h
  have hmod2 : (c - ((c - j.val) % 2 ^ k)) % 2 ^ k + ((c - j.val) % 2 ^ k) ≡ c [MOD 2 ^ k] := by
    have h1 := Nat.mod_lt (c - j.val) hpos
    have h := (Nat.mod_modEq (c - ((c - j.val) % 2 ^ k)) (2 ^ k)).add_right ((c - j.val) % 2 ^ k)
    simpa only [Nat.sub_add_cancel (show (c - j.val) % 2 ^ k ≤ c by dsimp [c]; omega)] using h
  have hsame := hmod2.trans hmod.symm
  rw [Nat.add_comm ((c - j.val) % 2 ^ k) j.val] at hsame
  exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hsame).eq_of_lt_of_lt (Nat.mod_lt _ hpos) hlt

theorem permA_permA (k : ℕ) (odd : Bool) (j : Fin (2 ^ k)) :
    permA k odd (permA k odd j) = j :=
  permA_involutive k odd j

theorem permB_permB (k : ℕ) (j : Fin (2 ^ k)) :
    permB k (permB k j) = j :=
  permB_involutive k j

theorem permA_parity {k : ℕ} (hk : 1 ≤ k) (odd : Bool) (j : Fin (2 ^ k)) :
    (permA k odd j).val % 2 = j.val % 2 := by
  have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  change ((2 ^ k + (if odd then 0 else 2) - j.val) % 2 ^ k) % 2 = j.val % 2
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have hlt := j.isLt
  have heven : 2 ^ k % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  cases odd <;> simp <;> omega

theorem permB_parity {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 ^ k)) :
    (permB k j).val % 2 = 1 - j.val % 2 := by
  have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  change ((2 ^ k + 1 - j.val) % 2 ^ k) % 2 = 1 - j.val % 2
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have hlt := j.isLt
  have heven : 2 ^ k % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  omega

theorem permB_ne_self {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 ^ k)) : permB k j ≠ j := by
  intro h
  have hp := permB_parity hk j
  rw [h] at hp
  omega

private theorem range_eq_map_val_finRange (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- Disjoint transposition pairs `(a, A(a))` with `a < A(a)`, matching `SiteCompiler.transpositions`. -/
def transpositionPairs (k : ℕ) (odd : Bool) : List (Fin (2 ^ k) × Fin (2 ^ k)) :=
  ((List.finRange (2 ^ k)).filter fun j => decide (j.val < (permA k odd j).val)).map
    fun j => (j, permA k odd j)

theorem transpositionPairs_eq_siteCompiler (k : ℕ) (odd : Bool) :
    (transpositionPairs k odd).map (fun p => (p.1.val, p.2.val)) =
      SiteCompiler.transpositions (2 ^ k) odd := by
  unfold transpositionPairs SiteCompiler.transpositions
  rw [List.map_map, range_eq_map_val_finRange (2 ^ k), List.filter_map, List.map_map]
  rfl

theorem transpositionPairs_disjoint (k : ℕ) (odd : Bool) :
    DisjointPairs (transpositionPairs k odd) := by
  constructor
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hlt : j.val < (permA k odd j).val := of_decide_eq_true (List.mem_filter.mp hj).2
    intro eq
    dsimp only at eq
    rw [← eq] at hlt
    exact Nat.lt_irrefl _ hlt
  · unfold transpositionPairs
    have hfilt : ((List.finRange (2 ^ k)).filter fun j => decide (j.val < (permA k odd j).val)).Pairwise
        (fun a b => a ≠ b ∧ a ≠ permA k odd b ∧ permA k odd a ≠ b ∧ permA k odd a ≠ permA k odd b) := by
      apply List.Pairwise.imp_of_mem _ ((List.nodup_finRange (2 ^ k)).filter _)
      intro a b ha hb hne
      have hla : a.val < (permA k odd a).val := of_decide_eq_true (List.mem_filter.mp ha).2
      have hlb : b.val < (permA k odd b).val := of_decide_eq_true (List.mem_filter.mp hb).2
      refine ⟨hne, ?_, ?_, ?_⟩
      · intro eq
        have eq' : permA k odd a = b := by rw [eq, permA_involutive]
        have : a.val < (permA k odd b).val := by omega
        rw [← eq] at this; omega
      · intro eq
        have eq' : a = permA k odd b := by rw [← eq, permA_involutive]
        have : b.val < (permA k odd a).val := by omega
        rw [eq] at this; omega
      · intro eq
        have h := congrArg (permA k odd) eq
        rw [permA_involutive, permA_involutive] at h
        exact hne h
    exact List.Pairwise.map _ (fun _ _ h => h) hfilt

/-- Disjoint `B`-matching pairs `(e, B(e))` with `e` even, matching `SiteCompiler.matching (2 ^ k) false false`. -/
def matchingPairs (k : ℕ) : List (Fin (2 ^ k) × Fin (2 ^ k)) :=
  (List.finRange (2 ^ k / 2)).map fun i =>
    let e : Fin (2 ^ k) := ⟨2 * i.val, by omega⟩
    (e, permB k e)

theorem matchingPairs_eq_siteCompiler (k : ℕ) :
    (matchingPairs k).map (fun p => (p.1.val, p.2.val)) =
      SiteCompiler.matching (2 ^ k) false false := by
  unfold matchingPairs SiteCompiler.matching
  rw [List.map_map, range_eq_map_val_finRange (2 ^ k / 2), List.map_map]
  rfl

theorem matchingPairs_disjoint (k : ℕ) : DisjointPairs (matchingPairs k) := by
  cases k with
  | zero =>
    change DisjointPairs []
    exact DisjointPairs.nil
  | succ k =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    constructor
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact (permB_ne_self hk _).symm
    · unfold matchingPairs
      apply List.Pairwise.map _ _ (List.nodup_finRange (2 ^ (k + 1) / 2))
      intro i j hne
      let ei : Fin (2 ^ (k + 1)) := ⟨2 * i.val, by omega⟩
      let ej : Fin (2 ^ (k + 1)) := ⟨2 * j.val, by omega⟩
      have heij : ei ≠ ej := fun eq => hne (Fin.ext (by
        have hval := congrArg Fin.val eq
        dsimp [ei, ej] at hval
        omega))
      have hpi : (permB (k + 1) ei).val % 2 = 1 := by
        simpa [ei] using permB_parity hk ei
      have hpj : (permB (k + 1) ej).val % 2 = 1 := by
        simpa [ej] using permB_parity hk ej
      refine ⟨heij, ?_, ?_, ?_⟩
      · intro eq
        change ei = permB (k + 1) ej at eq
        have hval := congrArg Fin.val eq
        dsimp only [ei] at hval
        omega
      · intro eq
        change permB (k + 1) ei = ej at eq
        have hval := congrArg Fin.val eq
        dsimp only [ej] at hval
        omega
      · intro eq
        change permB (k + 1) ei = permB (k + 1) ej at eq
        have h := congrArg (permB (k + 1)) eq
        rw [permB_involutive, permB_involutive] at h
        exact heij h

private theorem pairSwap_mem_left {W : Type} [DecidableEq W] {ps : List (W × W)}
    (h : DisjointPairs ps) {a b : W} (hab : (a, b) ∈ ps) : pairSwap ps a = b := by
  induction ps with
  | nil => simp at hab
  | cons p ps ih =>
    rcases p with ⟨c, d⟩
    rcases List.mem_cons.mp hab with eq | hmem
    · cases eq; simp [pairSwap]
    · obtain ⟨h1, _, h3, _⟩ := h.head_disj hmem
      simp [pairSwap, h1.symm, h3.symm, ih h.tail hmem]

private theorem pairSwap_mem_right {W : Type} [DecidableEq W] {ps : List (W × W)}
    (h : DisjointPairs ps) {a b : W} (hab : (a, b) ∈ ps) : pairSwap ps b = a := by
  induction ps with
  | nil => simp at hab
  | cons p ps ih =>
    rcases p with ⟨c, d⟩
    rcases List.mem_cons.mp hab with eq | hmem
    · cases eq; simp [pairSwap, h.head_ne.symm]
    · obtain ⟨_, h2, _, h4⟩ := h.head_disj hmem
      simp [pairSwap, h2.symm, h4.symm, ih h.tail hmem]

private theorem pairSwap_not_mem {W : Type} [DecidableEq W] {ps : List (W × W)} {w : W}
    (hw : ∀ p ∈ ps, w ≠ p.1 ∧ w ≠ p.2) : pairSwap ps w = w := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨c, d⟩
    obtain ⟨h1, h2⟩ := hw (c, d) List.mem_cons_self
    simp [pairSwap, h1, h2, ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))]

theorem mem_transpositionPairs {k : ℕ} {odd : Bool} {a b : Fin (2 ^ k)} :
    (a, b) ∈ transpositionPairs k odd ↔ a.val < b.val ∧ b = permA k odd a := by
  unfold transpositionPairs
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hlt, rfl, rfl⟩
    exact ⟨hlt, rfl⟩
  · rintro ⟨hlt, rfl⟩
    exact ⟨a, hlt, rfl, rfl⟩

theorem mem_matchingPairs {k : ℕ} (hk : 1 ≤ k) {a b : Fin (2 ^ k)} :
    (a, b) ∈ matchingPairs k ↔ a.val % 2 = 0 ∧ b = permB k a := by
  unfold matchingPairs
  simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  constructor
  · rintro ⟨i, ha, rfl⟩
    subst ha
    exact ⟨by simp, rfl⟩
  · rintro ⟨heven, rfl⟩
    refine ⟨⟨a.val / 2, by have := a.isLt; omega⟩, ?_, ?_⟩
    · apply Fin.ext; dsimp; omega
    · congr 1; apply Fin.ext; dsimp; omega

theorem pairSwap_transpositionPairs (k : ℕ) (odd : Bool) (w : Fin (2 ^ k)) :
    pairSwap (transpositionPairs k odd) w = permA k odd w := by
  rcases lt_trichotomy w.val (permA k odd w).val with hlt | heq | hgt
  · exact pairSwap_mem_left (transpositionPairs_disjoint k odd)
      (mem_transpositionPairs.mpr ⟨hlt, rfl⟩)
  · have hfix : permA k odd w = w := Fin.ext heq.symm
    rw [hfix]
    apply pairSwap_not_mem
    intro p hp
    rcases p with ⟨a, b⟩
    obtain ⟨hlt, rfl⟩ := mem_transpositionPairs.mp hp
    constructor
    · intro hwa; dsimp only at hwa; subst hwa; rw [hfix] at hlt; omega
    · intro hwb; dsimp only at hwb; subst hwb
      have : a = permA k odd (permA k odd a) := (permA_involutive k odd a).symm
      rw [hfix] at this; rw [← this] at hlt; omega
  · have hmem : (permA k odd w, w) ∈ transpositionPairs k odd :=
      mem_transpositionPairs.mpr ⟨hgt, (permA_involutive k odd w).symm⟩
    exact pairSwap_mem_right (transpositionPairs_disjoint k odd) hmem

theorem pairSwap_matchingPairs {k : ℕ} (hk : 1 ≤ k) (w : Fin (2 ^ k)) :
    pairSwap (matchingPairs k) w = permB k w := by
  by_cases he : w.val % 2 = 0
  · exact pairSwap_mem_left (matchingPairs_disjoint k) ((mem_matchingPairs hk).mpr ⟨he, rfl⟩)
  · have hbe : (permB k w).val % 2 = 0 := by
      have := permB_parity hk w
      omega
    have hmem : (permB k w, w) ∈ matchingPairs k :=
      (mem_matchingPairs hk).mpr ⟨hbe, (permB_involutive k w).symm⟩
    exact pairSwap_mem_right (matchingPairs_disjoint k) hmem

/-- Disjoint two-qubit `CNOT(a → b), H(a)` Clifford diagonalizing `permuteA` into `CZ_A`. -/
def uBell (k : ℕ) (odd : Bool) : Program (Fin (2 ^ k)) :=
  pairBell (transpositionPairs k odd) (transpositionPairs_disjoint k odd)

/-- Inverse of `uBell k odd`: `H(a), CNOT(a → b)` on each transposition of `A`. -/
def uBellInv (k : ℕ) (odd : Bool) : Program (Fin (2 ^ k)) :=
  pairBellInv (transpositionPairs k odd) (transpositionPairs_disjoint k odd)

/-- Fixed `B`-Bell readout Clifford on `matching (2 ^ k) false false`. -/
def rB (k : ℕ) : Program (Fin (2 ^ k)) :=
  pairBell (matchingPairs k) (matchingPairs_disjoint k)

/-- Inverse of `rB k`. -/
def rBInv (k : ℕ) : Program (Fin (2 ^ k)) :=
  pairBellInv (matchingPairs k) (matchingPairs_disjoint k)

/-- Fixed unswitched catalyst readout Clifford `cKappa = rB ∘ uBell†` (circuit order `uBellInv ++ rB`). -/
def cKappa (k : ℕ) (odd : Bool) : Program (Fin (2 ^ k)) :=
  uBellInv k odd ++ rB k

/-- Inverse of `cKappa k odd`: `uBell ∘ rB†` (circuit order `rBInv ++ uBell`). -/
def cKappaInv (k : ℕ) (odd : Bool) : Program (Fin (2 ^ k)) :=
  rBInv k ++ uBell k odd

theorem uBell_clifford (k : ℕ) (odd : Bool) : IsClifford (uBell k odd) :=
  pairBell_clifford _ _

theorem uBellInv_clifford (k : ℕ) (odd : Bool) : IsClifford (uBellInv k odd) :=
  pairBellInv_clifford _ _

theorem rB_clifford (k : ℕ) : IsClifford (rB k) :=
  pairBell_clifford _ _

theorem rBInv_clifford (k : ℕ) : IsClifford (rBInv k) :=
  pairBellInv_clifford _ _

theorem cKappa_clifford (k : ℕ) (odd : Bool) : IsClifford (cKappa k odd) :=
  CubicStage.clifford_append (uBellInv_clifford k odd) (rB_clifford k)

theorem cKappaInv_clifford (k : ℕ) (odd : Bool) : IsClifford (cKappaInv k odd) :=
  CubicStage.clifford_append (rBInv_clifford k) (uBell_clifford k odd)

theorem uBell_cancel (k : ℕ) (odd : Bool) (ψ : Ket (Fin (2 ^ k))) :
    run (uBellInv k odd) (run (uBell k odd) ψ) = ψ :=
  pairBell_cancel _ _ ψ

theorem uBellInv_cancel (k : ℕ) (odd : Bool) (ψ : Ket (Fin (2 ^ k))) :
    run (uBell k odd) (run (uBellInv k odd) ψ) = ψ :=
  pairBellInv_cancel _ _ ψ

theorem rB_cancel (k : ℕ) (ψ : Ket (Fin (2 ^ k))) :
    run (rBInv k) (run (rB k) ψ) = ψ :=
  pairBell_cancel _ _ ψ

theorem rBInv_cancel (k : ℕ) (ψ : Ket (Fin (2 ^ k))) :
    run (rB k) (run (rBInv k) ψ) = ψ :=
  pairBellInv_cancel _ _ ψ

theorem cKappa_cancel (k : ℕ) (odd : Bool) (ψ : Ket (Fin (2 ^ k))) :
    run (cKappaInv k odd) (run (cKappa k odd) ψ) = ψ := by
  simp only [cKappa, cKappaInv, run_append, rB_cancel, uBellInv_cancel]

theorem cKappaInv_cancel (k : ℕ) (odd : Bool) (ψ : Ket (Fin (2 ^ k))) :
    run (cKappa k odd) (run (cKappaInv k odd) ψ) = ψ := by
  simp only [cKappa, cKappaInv, run_append, uBell_cancel, rBInv_cancel]

/-! ### Exact operator diagonalization and unswitched readout contraction -/

/-- Quadratic form `q_A(z) = ⊕_{(a,b) ∈ transpositions} (z a ∧ z b)`. -/
def qA (k : ℕ) (odd : Bool) (z : Fin (2 ^ k) → Bool) : Bool :=
  pairQuad (transpositionPairs k odd) z

/-- Controlled diagonal `CZ_A^h` phase operator `(-1)^{h q_A(z)}`. -/
def diagQA (k : ℕ) (odd h : Bool) (ψ : Ket (Fin (2 ^ k))) : Ket (Fin (2 ^ k)) :=
  if h then pairDiag (transpositionPairs k odd) ψ else ψ

/-- Bell singlet quadratic form `q_0(β') = ⊕_{(e,o) ∈ matching} (β' e ∧ β' o)`. -/
def q0 (k : ℕ) (β : Fin (2 ^ k) → Bool) : Bool :=
  pairQuad (matchingPairs k) β

/-- Controlled qubit-permutation operator `A^p`. -/
def permuteA (k : ℕ) (odd p : Bool) (ψ : Ket (Fin (2 ^ k))) : Ket (Fin (2 ^ k)) :=
  if p then fun x => ψ (x ∘ permA k odd) else ψ

/-- Qubit-permutation operator `B`. -/
def permuteB (k : ℕ) (ψ : Ket (Fin (2 ^ k))) : Ket (Fin (2 ^ k)) :=
  fun x => ψ (x ∘ permB k)

theorem permuteA_comp (k : ℕ) (odd p h : Bool) (ψ : Ket (Fin (2 ^ k))) :
    permuteA k odd h (permuteA k odd p ψ) = permuteA k odd (xor p h) ψ := by
  cases p <;> cases h
  · rfl
  · rfl
  · rfl
  · funext x
    apply congrArg ψ
    funext j
    exact congrArg x (permA_involutive k odd j)

theorem permuteB_involutive (k : ℕ) (ψ : Ket (Fin (2 ^ k))) :
    permuteB k (permuteB k ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext j
  exact congrArg x (permB_involutive k j)

/-- Exact operator identity: `uBell† · diag((-1)^{q_A}) · uBell = permute A`. -/
theorem uBell_diag_eq_permuteA (k : ℕ) (odd : Bool) (ψ : Ket (Fin (2 ^ k))) :
    run (uBellInv k odd) (diagQA k odd true (run (uBell k odd) ψ)) = permuteA k odd true ψ := by
  change run (pairBellInv (transpositionPairs k odd) _)
    (pairDiag (transpositionPairs k odd) (run (pairBell (transpositionPairs k odd) _) ψ)) = _
  rw [pairBell_diag_eq_swap]
  funext x
  apply congrArg ψ
  funext j
  exact congrArg x (pairSwap_transpositionPairs k odd j)

theorem diagQA_uBell (k : ℕ) (odd h : Bool) (ψ : Ket (Fin (2 ^ k))) :
    diagQA k odd h (run (uBell k odd) ψ) = run (uBell k odd) (permuteA k odd h ψ) := by
  cases h
  · rfl
  · have := congrArg (run (uBell k odd)) (uBell_diag_eq_permuteA k odd ψ)
    rwa [uBellInv_cancel] at this

theorem rB_permuteB {k : ℕ} (hk : 1 ≤ k) (ψ : Ket (Fin (2 ^ k))) (β' : Fin (2 ^ k) → Bool) :
    run (rB k) (permuteB k ψ) β' = phase (q0 k β') * run (rB k) ψ β' := by
  have heq : permuteB k ψ = fun x => ψ (x ∘ pairSwap (matchingPairs k)) := by
    funext x
    apply congrArg ψ
    funext j
    exact congrArg x (pairSwap_matchingPairs hk j).symm
  rw [heq]
  exact pairBell_swap_eigen (matchingPairs k) (matchingPairs_disjoint k) ψ β'

/-- Core unswitched readout identity on arbitrary `κ : Ket (Fin (2 ^ k))`:
`⟨β'| cKappa · (-1)^{h q_A} · uBell · A^p |κ⟩ = (-1)^{(p ⊕ h) q_0(β')} ⟨β'| rB (BA)^{p ⊕ h} |κ⟩`. -/
theorem unswitched_readout_exact (k : ℕ) (hk : 1 ≤ k) (odd p h : Bool)
    (κ : Ket (Fin (2 ^ k))) (β' : Fin (2 ^ k) → Bool) :
    run (cKappa k odd) (diagQA k odd h (run (uBell k odd) (permuteA k odd p κ))) β' =
      phase (xor p h && q0 k β') *
        run (rB k) (if xor p h then permuteB k (permuteA k odd true κ) else κ) β' := by
  rw [diagQA_uBell, permuteA_comp, cKappa, run_append, uBell_cancel]
  cases xor p h
  · simp [permuteA, phase]
  · simp only [Bool.true_and, ite_true]
    have hpb := rB_permuteB hk (permuteB k (permuteA k odd true κ)) β'
    rw [permuteB_involutive] at hpb
    exact hpb

/-! ### Connection to `Catalyst.lean` and `Efficient/CatalystContraction.lean` -/

/-- One-hot computational basis ket at position `q : ZMod (2 ^ (k + 1))`. -/
def oneHotKet {k : ℕ} (q : ZMod (2 ^ (k + 1))) : Ket (Fin (2 ^ (k + 1))) :=
  NativeBank.basis fun j => decide ((j.val : ZMod (2 ^ (k + 1))) = q)

private theorem permA_zmod (k : ℕ) (odd : Bool) (j : Fin (2 ^ (k + 1))) :
    ((permA (k + 1) odd j).val : ZMod (2 ^ (k + 1))) =
      Catalyst.A odd (j.val : ZMod (2 ^ (k + 1))) := by
  change (((2 ^ (k + 1) + (if odd then 0 else 2) - j.val) % 2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) =
    (if odd then 0 else 2) - (j.val : ZMod (2 ^ (k + 1)))
  rw [ZMod.natCast_mod]
  have hle : j.val ≤ 2 ^ (k + 1) + (if odd then 0 else 2) := by
    have := j.isLt; omega
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add]
  cases odd <;> simp

private theorem permB_zmod (k : ℕ) (j : Fin (2 ^ (k + 1))) :
    ((permB (k + 1) j).val : ZMod (2 ^ (k + 1))) =
      Catalyst.B (j.val : ZMod (2 ^ (k + 1))) := by
  change (((2 ^ (k + 1) + 1 - j.val) % 2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) =
    1 - (j.val : ZMod (2 ^ (k + 1)))
  rw [ZMod.natCast_mod]
  have hle : j.val ≤ 2 ^ (k + 1) + 1 := by
    have := j.isLt; omega
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

theorem permuteA_oneHotKet (k : ℕ) (odd p : Bool) (q : ZMod (2 ^ (k + 1))) :
    permuteA (k + 1) odd p (oneHotKet q) = oneHotKet (if p then Catalyst.A odd q else q) := by
  cases p
  · rfl
  · funext x
    simp only [permuteA, oneHotKet, NativeBank.basis, ite_true]
    have hiff : (x ∘ permA (k + 1) odd = fun j => decide ((j.val : ZMod (2 ^ (k + 1))) = q)) ↔
        (x = fun j => decide ((j.val : ZMod (2 ^ (k + 1))) = Catalyst.A odd q)) := by
      constructor
      · intro h
        funext j
        have hj := congrFun h (permA (k + 1) odd j)
        rw [Function.comp_apply, permA_involutive, permA_zmod] at hj
        rw [hj]
        apply decide_eq_decide.mpr
        constructor
        · intro heq; rw [← heq, Catalyst.A_involution]
        · intro heq; rw [heq, Catalyst.A_involution]
      · intro h
        funext j
        have hj := congrFun h (permA (k + 1) odd j)
        rw [Function.comp_apply]
        rw [hj, permA_zmod]
        apply decide_eq_decide.mpr
        constructor
        · intro heq
          have h' := congrArg (Catalyst.A odd) heq
          rw [Catalyst.A_involution, Catalyst.A_involution] at h'
          exact h'
        · intro heq; rw [heq]
    simp [hiff]

theorem permuteB_oneHotKet (k : ℕ) (q : ZMod (2 ^ (k + 1))) :
    permuteB (k + 1) (oneHotKet q) = oneHotKet (Catalyst.B q) := by
  funext x
  simp only [permuteB, oneHotKet, NativeBank.basis]
  have hiff : (x ∘ permB (k + 1) = fun j => decide ((j.val : ZMod (2 ^ (k + 1))) = q)) ↔
      (x = fun j => decide ((j.val : ZMod (2 ^ (k + 1))) = Catalyst.B q)) := by
    constructor
    · intro h
      funext j
      have hj := congrFun h (permB (k + 1) j)
      rw [Function.comp_apply, permB_involutive, permB_zmod] at hj
      rw [hj]
      apply decide_eq_decide.mpr
      constructor
      · intro heq; rw [← heq, Catalyst.B_involution]
      · intro heq; rw [heq, Catalyst.B_involution]
    · intro h
      funext j
      have hj := congrFun h (permB (k + 1) j)
      rw [Function.comp_apply]
      rw [hj, permB_zmod]
      apply decide_eq_decide.mpr
      constructor
      · intro heq
        have h' := congrArg Catalyst.B heq
        rw [Catalyst.B_involution, Catalyst.B_involution] at h'
        exact h'
      · intro heq; rw [heq]
  simp [hiff]

/-- Single-subset `B`-Bell readout amplitude on a one-hot position `q : ZMod (2 ^ (k + 1))`. -/
def rBBra (k : ℕ) (β' : Fin (2 ^ (k + 1)) → Bool) (q : ZMod (2 ^ (k + 1))) : ℂ :=
  run (rB (k + 1)) (oneHotKet q) β'

theorem rBBra_eigen (k : ℕ) (β' : Fin (2 ^ (k + 1)) → Bool) (q : ZMod (2 ^ (k + 1))) :
    rBBra k β' (Catalyst.B q) = phase (q0 (k + 1) β') * rBBra k β' q := by
  unfold rBBra
  rw [← permuteB_oneHotKet]
  exact rB_permuteB (Nat.succ_le_succ (Nat.zero_le k)) (oneHotKet q) β'

theorem unswitched_one_hot (k : ℕ) (odd p h : Bool)
    (q : ZMod (2 ^ (k + 1))) (β' : Fin (2 ^ (k + 1)) → Bool) :
    run (cKappa (k + 1) odd)
        (diagQA (k + 1) odd h (run (uBell (k + 1) odd) (permuteA (k + 1) odd p (oneHotKet q)))) β' =
      rBBra k β' (if xor p h then Catalyst.A odd q else q) := by
  rw [diagQA_uBell, permuteA_comp, cKappa, run_append, uBell_cancel, permuteA_oneHotKet]
  rfl

private theorem controlWord_flipWord (n : ℕ) (x off : Seed.Native.Word n) (m : BitMask n)
    (odd b1 b2 : Bool) :
    (controlWord n (flipWord x off) odd b1 m).1 =
      (controlWord n x odd b2 m).1 ∧
    xor (controlWord n (flipWord x off) odd b1 m).2
      (controlWord n off odd b2 m).2 =
    (controlWord n x odd (xor b1 b2) m).2 := by
  induction n generalizing odd b1 b2 with
  | zero => simp [controlWord]
  | succ n ih =>
    obtain ⟨pick, m⟩ := m
    cases pick
    · exact ih (fun i => x i.succ) (fun i => off i.succ) m odd b1 b2
    · have hx : flipWord x off 0 = xor (x 0) (off 0) := rfl
      simp only [controlWord, ite_true, hx]
      have hcomp : flipWord x off ∘ Fin.succ = flipWord (x ∘ Fin.succ) (off ∘ Fin.succ) := rfl
      rw [hcomp]
      have h1 := (ih (x ∘ Fin.succ) (off ∘ Fin.succ) m (!odd)
        (xor b1 (xor (x 0) (off 0))) (xor b2 (x 0))).1
      have h2 := (ih (x ∘ Fin.succ) (off ∘ Fin.succ) m (!odd)
        (xor b1 (xor (x 0) (off 0))) (xor b2 (off 0))).2
      have hbits : xor (xor b1 (xor (x 0) (off 0))) (xor b2 (off 0)) = xor (xor b1 b2) (x 0) := by
        cases b1 <;> cases b2 <;> cases x 0 <;> cases off 0 <;> rfl
      rw [hbits] at h2
      exact ⟨h1, h2⟩

/-- Full multi-subset unswitched catalyst contraction connected directly to
`Efficient/CatalystContraction.lean` (`Factory.ShiftEigen`, `Factory.contract`,
`SiteCompiler.liveReadSign`, `Factory.overlap`): for any incoming Pauli-X offset `off`,
applying the diagonal phase `diagQA` controlled by `off`'s subset parity cancels
`off` completely and reproduces the exact logical sign `(-1)^{∧(b::bs)}` times the
fixed `B`-Bell readout signs `q0 (β' m)`. -/
theorem unswitched_catalyst_contract (b : Bool) (bs : List Bool)
    (κ : Factory.SiteAmplitude bs.length) (hκ : Factory.ShiftEigen κ)
    (off : Seed.Native.Word (bs.length + 1))
    (β' : Rows bs.length → Fin (2 ^ (bs.length + 1)) → Bool) :
    let bits := b :: bs
    let x := bits.get
    (∑ q : Factory.SiteTuple bs.length,
      (∏ m : Rows bs.length,
        let odd := (controlWord (bs.length + 1) x false false m.val).1
        let p := (controlWord (bs.length + 1) (flipWord x off) false false m.val).2
        let h := (controlWord (bs.length + 1) off false false m.val).2
        run (cKappa (bs.length + 1) odd)
          (diagQA (bs.length + 1) odd h
            (run (uBell (bs.length + 1) odd)
              (permuteA (bs.length + 1) odd p (oneHotKet (q m))))) (β' m)) * κ q) =
      phase (bits.all id) *
        liveReadSign bits (fun m => q0 (bs.length + 1) (β' m)) *
        Factory.overlap κ (fun m q => rBBra bs.length (β' m) q) := by
  intro bits x
  let bra : Rows bs.length → Position bs.length → ℂ :=
    fun m q => rBBra bs.length (β' m) q
  have hterm : ∀ (q : Factory.SiteTuple bs.length) (m : Rows bs.length),
      let odd := (controlWord (bs.length + 1) x false false m.val).1
      let p := (controlWord (bs.length + 1) (flipWord x off) false false m.val).2
      let h := (controlWord (bs.length + 1) off false false m.val).2
      run (cKappa (bs.length + 1) odd)
        (diagQA (bs.length + 1) odd h
          (run (uBell (bs.length + 1) odd)
            (permuteA (bs.length + 1) odd p (oneHotKet (q m))))) (β' m) =
        bra m (Factory.siteReflect x q m) := by
    intro q m
    dsimp only
    rw [unswitched_one_hot]
    have hxor := (controlWord_flipWord (bs.length + 1) x off m.val false false false).2
    simp only [Bool.xor_false] at hxor
    rw [hxor]
    rfl
  have hsum :
      (∑ q : Factory.SiteTuple bs.length,
        (∏ m : Rows bs.length,
          let odd := (controlWord (bs.length + 1) x false false m.val).1
          let p := (controlWord (bs.length + 1) (flipWord x off) false false m.val).2
          let h := (controlWord (bs.length + 1) off false false m.val).2
          run (cKappa (bs.length + 1) odd)
            (diagQA (bs.length + 1) odd h
              (run (uBell (bs.length + 1) odd)
                (permuteA (bs.length + 1) odd p (oneHotKet (q m))))) (β' m)) * κ q) =
      Factory.reflectedOverlap κ x bra := by
    unfold Factory.reflectedOverlap
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    apply Finset.prod_congr rfl
    intro m _
    exact hterm q m
  rw [hsum]
  exact Factory.contract b bs κ hκ bra (fun m => q0 (bs.length + 1) (β' m))
    (fun m q => rBBra_eigen bs.length (β' m) q)

/-! ## Exact local Pauli conjugation table for `cKappa` -/

/-- X-support `a_w` of `cKappa Z_w cKappa† = X^{a_w} Z^{b_w}` (column `w` of `A_C`). -/
def cKappaZX (k : ℕ) (odd : Bool) (w v : Fin (2 ^ k)) : Bool :=
  let a := permA k odd w
  if w.val < a.val then
    if w.val % 2 = 0 then decide (v = permB k w ∨ v = permB k a)
    else decide (v = w ∨ v = a)
  else if a.val < w.val then
    if w.val % 2 = 0 then decide (v = a ∨ v = w)
    else decide (v = permB k a ∨ v = permB k w)
  else
    if w.val % 2 = 0 then decide (v = w) else decide (v = permB k w)

/-- Z-support `b_w` of `cKappa Z_w cKappa† = X^{a_w} Z^{b_w}` (column `w` of `B_C`). -/
def cKappaZZ (k : ℕ) (odd : Bool) (w v : Fin (2 ^ k)) : Bool :=
  let a := permA k odd w
  if w.val < a.val then
    if w.val % 2 = 0 then decide (v = w ∨ v = a) else false
  else if a.val < w.val then
    if w.val % 2 = 0 then false else decide (v = a ∨ v = w)
  else
    if w.val % 2 = 0 then false else decide (v = w)

/-- X-support `u_w` of `cKappa X_w cKappa† = X^{u_w} Z^{v_w}`. -/
def cKappaXX (k : ℕ) (odd : Bool) (w v : Fin (2 ^ k)) : Bool :=
  if xor (decide (w.val % 2 = 0)) (decide (w.val < (permA k odd w).val)) then
    decide (v = permB k w)
  else decide (v = w)

/-- Z-support `v_w` of `cKappa X_w cKappa† = X^{u_w} Z^{v_w}`. -/
def cKappaXZ (k : ℕ) (odd : Bool) (w v : Fin (2 ^ k)) : Bool :=
  if xor (decide (w.val % 2 = 0)) (decide (w.val < (permA k odd w).val)) then
    decide (v = w)
  else false

private theorem pauliXZ_single_X {W : Type} [Fintype W] [DecidableEq W] (u : W) (ψ : Ket W) :
    pauliXZ (fun v => decide (v = u)) (fun _ => false) ψ = pauliX u ψ := by
  funext x
  simp only [pauliXZ, pauliX, Bool.false_and, phase, Bool.false_eq_true, ite_false,
    Finset.prod_const_one, one_mul]
  apply congrArg ψ
  funext v
  by_cases hv : v = u
  · subst v; simp
  · simp [hv]

private theorem pauliXZ_single_XZ {W : Type} [Fintype W] [DecidableEq W] {u z : W}
    (ψ : Ket W) :
    pauliXZ (fun v => decide (v = u)) (fun v => decide (v = z)) ψ = pauliZ z (pauliX u ψ) := by
  funext x
  simp only [pauliXZ, pauliZ, pauliX]
  congr 1
  · rw [Finset.prod_eq_single z]
    · simp
    · intro v _ hv; simp [hv, phase]
    · simp
  · apply congrArg ψ
    funext v
    by_cases hv : v = u
    · subst v; simp
    · simp [hv]

private theorem pauliXZ_pair_X {W : Type} [Fintype W] [DecidableEq W] {u₁ u₂ : W} (hne : u₁ ≠ u₂)
    (ψ : Ket W) :
    pauliXZ (fun v => decide (v = u₁ ∨ v = u₂)) (fun _ => false) ψ = pauliX u₁ (pauliX u₂ ψ) := by
  funext x
  simp only [pauliXZ, pauliX, Bool.false_and, phase, Bool.false_eq_true, ite_false,
    Finset.prod_const_one, one_mul]
  apply congrArg ψ
  funext v
  by_cases h1 : v = u₁
  · subst v; simp [hne]
  · by_cases h2 : v = u₂
    · subst v; simp [h1]
    · simp [h1, h2]

private theorem pauliXZ_pair_XZ {W : Type} [Fintype W] [DecidableEq W] {u₁ u₂ z₁ z₂ : W}
    (hu : u₁ ≠ u₂) (hz : z₁ ≠ z₂) (ψ : Ket W) :
    pauliXZ (fun v => decide (v = u₁ ∨ v = u₂)) (fun v => decide (v = z₁ ∨ v = z₂)) ψ =
      pauliZ z₁ (pauliZ z₂ (pauliX u₁ (pauliX u₂ ψ))) := by
  funext x
  simp only [pauliXZ, pauliZ, pauliX]
  have hprod : (∏ v : W, phase (decide (v = z₁ ∨ v = z₂) && x v)) =
      phase (x z₁) * phase (x z₂) := by
    have hsub : ({z₁, z₂} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_pair hz]
      simp
    · intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hv.1, hv.2, phase]
  rw [hprod, mul_assoc]
  congr 2
  apply congrArg ψ
  funext v
  by_cases h1 : v = u₁
  · subst v; simp [hu]
  · by_cases h2 : v = u₂
    · subst v; simp [h1]
    · simp [h1, h2]

private theorem rB_conj_Z {k : ℕ} (hk : 1 ≤ k) (w : Fin (2 ^ k)) (ψ : Ket (Fin (2 ^ k))) :
    run (rB k) (pauliZ w (run (rBInv k) ψ)) =
      if w.val % 2 = 0 then pauliX w ψ else pauliZ w (pauliX (permB k w) ψ) := by
  unfold rB rBInv
  by_cases he : w.val % 2 = 0
  · simp only [he, ite_true]
    exact pairBell_conj_Z_left (matchingPairs_disjoint k) ((mem_matchingPairs hk).mpr ⟨he, rfl⟩) ψ
  · simp only [he, ite_false]
    have hbe : (permB k w).val % 2 = 0 := by have := permB_parity hk w; omega
    have hmem : (permB k w, w) ∈ matchingPairs k :=
      (mem_matchingPairs hk).mpr ⟨hbe, (permB_involutive k w).symm⟩
    rw [pairBell_conj_Z_right (matchingPairs_disjoint k) hmem,
      pauliZ_pauliX_comm (permB_ne_self hk w).symm]

private theorem rB_conj_X {k : ℕ} (hk : 1 ≤ k) (w : Fin (2 ^ k)) (ψ : Ket (Fin (2 ^ k))) :
    run (rB k) (pauliX w (run (rBInv k) ψ)) =
      if w.val % 2 = 0 then pauliZ w (pauliX (permB k w) ψ) else pauliX w ψ := by
  unfold rB rBInv
  by_cases he : w.val % 2 = 0
  · simp only [he, ite_true]
    rw [pairBell_conj_X_left (matchingPairs_disjoint k) ((mem_matchingPairs hk).mpr ⟨he, rfl⟩),
      pauliZ_pauliX_comm (permB_ne_self hk w).symm]
  · simp only [he, ite_false]
    have hbe : (permB k w).val % 2 = 0 := by have := permB_parity hk w; omega
    have hmem : (permB k w, w) ∈ matchingPairs k :=
      (mem_matchingPairs hk).mpr ⟨hbe, (permB_involutive k w).symm⟩
    exact pairBell_conj_X_right (matchingPairs_disjoint k) hmem ψ

private theorem rB_conj_pair {k : ℕ} (P Q P' Q' : Ket (Fin (2 ^ k)) → Ket (Fin (2 ^ k)))
    (hP : ∀ φ, run (rB k) (P (run (rBInv k) φ)) = P' φ)
    (hQ : ∀ φ, run (rB k) (Q (run (rBInv k) φ)) = Q' φ) (ψ : Ket (Fin (2 ^ k))) :
    run (rB k) (P (Q (run (rBInv k) ψ))) = P' (Q' ψ) := by
  have h1 : Q (run (rBInv k) ψ) = run (rBInv k) (Q' ψ) := by
    rw [← hQ ψ, rB_cancel]
  rw [h1, hP]

/-- Exact local `Z`-conjugation of `cKappa`: `cKappa Z_w cKappa† = + X^{a_w} Z^{b_w}` (phase `+1`). -/
theorem cKappa_conj_Z {k : ℕ} (hk : 1 ≤ k) (odd : Bool) (w : Fin (2 ^ k))
    (ψ : Ket (Fin (2 ^ k))) :
    run (cKappa k odd) (pauliZ w (run (cKappaInv k odd) ψ)) =
      pauliXZ (cKappaZX k odd w) (cKappaZZ k odd w) ψ := by
  simp only [cKappa, cKappaInv, run_append]
  let a := permA k odd w
  have ha_par : a.val % 2 = w.val % 2 := permA_parity hk odd w
  rcases lt_trichotomy w.val a.val with hlt | heq | hgt
  · have hne : w ≠ a := fun eq => by rw [eq] at hlt; omega
    have hbne : permB k w ≠ permB k a := fun eq => by
      have h := congrArg (permB k) eq
      rw [permB_involutive, permB_involutive] at h
      exact hne h
    have hmem : (w, a) ∈ transpositionPairs k odd := mem_transpositionPairs.mpr ⟨hlt, rfl⟩
    have hinner : run (uBellInv k odd) (pauliZ w (run (uBell k odd) (run (rBInv k) ψ))) =
        pauliX w (pauliX a (run (rBInv k) ψ)) :=
      pairBellInv_conj_Z_left (transpositionPairs_disjoint k odd) hmem (run (rBInv k) ψ)
    rw [hinner]
    by_cases he : w.val % 2 = 0
    · have hae : a.val % 2 = 0 := ha_par.trans he
      have hwb : permB k w ≠ a := fun eq => by
        have := permB_parity hk w; rw [eq] at this; omega
      rw [rB_conj_pair (pauliX w) (pauliX a)
          (fun φ => pauliZ w (pauliX (permB k w) φ))
          (fun φ => pauliZ a (pauliX (permB k a) φ))
          (fun φ => by simpa [he] using rB_conj_X hk w φ)
          (fun φ => by simpa [hae] using rB_conj_X hk a φ)]
      have hcomm : pauliZ w (pauliX (permB k w) (pauliZ a (pauliX (permB k a) ψ))) =
          pauliZ w (pauliZ a (pauliX (permB k w) (pauliX (permB k a) ψ))) := by
        rw [pauliZ_pauliX_comm hwb.symm]
      rw [hcomm, ← pauliXZ_pair_XZ hbne hne]
      have hx : (fun v => decide (v = permB k w ∨ v = permB k a)) = cKappaZX k odd w := by
        funext v; simp [cKappaZX, a, hlt, he]
      have hz : (fun v => decide (v = w ∨ v = a)) = cKappaZZ k odd w := by
        funext v; simp [cKappaZZ, a, hlt, he]
      rw [hx, hz]
    · have hae : a.val % 2 ≠ 0 := by omega
      rw [rB_conj_pair (pauliX w) (pauliX a) (pauliX w) (pauliX a)
          (fun φ => by simpa [he] using rB_conj_X hk w φ)
          (fun φ => by simpa [hae] using rB_conj_X hk a φ),
        ← pauliXZ_pair_X hne]
      have hx : (fun v => decide (v = w ∨ v = a)) = cKappaZX k odd w := by
        funext v; simp [cKappaZX, a, hlt, he]
      have hz : (fun _ => false) = cKappaZZ k odd w := by
        funext v; simp [cKappaZZ, a, hlt, he]
      rw [hx, hz]
  · have hfix : a = w := Fin.ext heq.symm
    have hout : ∀ p ∈ transpositionPairs k odd, w ≠ p.1 ∧ w ≠ p.2 := by
      intro p hp
      rcases p with ⟨x, y⟩
      obtain ⟨hl, rfl⟩ := mem_transpositionPairs.mp hp
      constructor
      · intro h; dsimp only at h; subst h; rw [show permA k odd w = w from hfix] at hl; omega
      · intro h; dsimp only at h; subst h
        have : x = permA k odd (permA k odd x) := (permA_involutive k odd x).symm
        rw [show permA k odd (permA k odd x) = permA k odd x from hfix] at this
        rw [← this] at hl; omega
    have hinner : run (uBellInv k odd) (pauliZ w (run (uBell k odd) (run (rBInv k) ψ))) =
        pauliZ w (run (rBInv k) ψ) := by
      change run (pairBellInv _ _) (pauliZ w (run (pairBell _ _) (run (rBInv k) ψ))) = _
      rw [pairBellInv_comm_Z_outside (transpositionPairs_disjoint k odd) hout, pairBell_cancel]
    rw [hinner, rB_conj_Z hk w]
    by_cases he : w.val % 2 = 0
    · simp only [he, ite_true, ← pauliXZ_single_X w]
      have hx : (fun v => decide (v = w)) = cKappaZX k odd w := by
        funext v; simp [cKappaZX, a, hfix, he]
      have hz : (fun _ => false) = cKappaZZ k odd w := by
        funext v; simp [cKappaZZ, a, hfix, he]
      rw [hx, hz]
    · simp only [he, ite_false, ← pauliXZ_single_XZ (u := permB k w) (z := w)]
      have hx : (fun v => decide (v = permB k w)) = cKappaZX k odd w := by
        funext v; simp [cKappaZX, a, hfix, he]
      have hz : (fun v => decide (v = w)) = cKappaZZ k odd w := by
        funext v; simp [cKappaZZ, a, hfix, he]
      rw [hx, hz]
  · have hne : a ≠ w := fun eq => by rw [eq] at hgt; omega
    have hbne : permB k a ≠ permB k w := fun eq => by
      have h := congrArg (permB k) eq
      rw [permB_involutive, permB_involutive] at h
      exact hne h
    have hmem : (a, w) ∈ transpositionPairs k odd :=
      mem_transpositionPairs.mpr ⟨hgt, (permA_involutive k odd w).symm⟩
    have hinner : run (uBellInv k odd) (pauliZ w (run (uBell k odd) (run (rBInv k) ψ))) =
        pauliZ a (pauliZ w (run (rBInv k) ψ)) :=
      pairBellInv_conj_Z_right (transpositionPairs_disjoint k odd) hmem (run (rBInv k) ψ)
    rw [hinner]
    have hnlt : ¬w.val < a.val := by omega
    by_cases he : w.val % 2 = 0
    · have hae : a.val % 2 = 0 := ha_par.trans he
      rw [rB_conj_pair (pauliZ a) (pauliZ w) (pauliX a) (pauliX w)
          (fun φ => by simpa [hae] using rB_conj_Z hk a φ)
          (fun φ => by simpa [he] using rB_conj_Z hk w φ),
        ← pauliXZ_pair_X hne]
      have hx : (fun v => decide (v = a ∨ v = w)) = cKappaZX k odd w := by
        funext v; simp [cKappaZX, a, hnlt, hgt, he]
      have hz : (fun _ => false) = cKappaZZ k odd w := by
        funext v; simp [cKappaZZ, a, hnlt, hgt, he]
      rw [hx, hz]
    · have hae : a.val % 2 ≠ 0 := by omega
      have hab : permB k a ≠ w := fun eq => by
        have := permB_parity hk a; rw [eq] at this; omega
      rw [rB_conj_pair (pauliZ a) (pauliZ w)
          (fun φ => pauliZ a (pauliX (permB k a) φ))
          (fun φ => pauliZ w (pauliX (permB k w) φ))
          (fun φ => by simpa [hae] using rB_conj_Z hk a φ)
          (fun φ => by simpa [he] using rB_conj_Z hk w φ)]
      have hcomm : pauliZ a (pauliX (permB k a) (pauliZ w (pauliX (permB k w) ψ))) =
          pauliZ a (pauliZ w (pauliX (permB k a) (pauliX (permB k w) ψ))) := by
        rw [pauliZ_pauliX_comm hab.symm]
      rw [hcomm, ← pauliXZ_pair_XZ hbne hne]
      have hx : (fun v => decide (v = permB k a ∨ v = permB k w)) = cKappaZX k odd w := by
        funext v; simp [cKappaZX, a, hnlt, hgt, he]
      have hz : (fun v => decide (v = a ∨ v = w)) = cKappaZZ k odd w := by
        funext v; simp [cKappaZZ, a, hnlt, hgt, he]
      rw [hx, hz]

/-- Exact local `X`-conjugation of `cKappa`: `cKappa X_w cKappa† = + X^{u_w} Z^{v_w}` (phase `+1`). -/
theorem cKappa_conj_X {k : ℕ} (hk : 1 ≤ k) (odd : Bool) (w : Fin (2 ^ k))
    (ψ : Ket (Fin (2 ^ k))) :
    run (cKappa k odd) (pauliX w (run (cKappaInv k odd) ψ)) =
      pauliXZ (cKappaXX k odd w) (cKappaXZ k odd w) ψ := by
  simp only [cKappa, cKappaInv, run_append]
  let a := permA k odd w
  rcases lt_trichotomy w.val a.val with hlt | heq | hgt
  · have hmem : (w, a) ∈ transpositionPairs k odd := mem_transpositionPairs.mpr ⟨hlt, rfl⟩
    have hinner : run (uBellInv k odd) (pauliX w (run (uBell k odd) (run (rBInv k) ψ))) =
        pauliZ w (run (rBInv k) ψ) :=
      pairBellInv_conj_X_left (transpositionPairs_disjoint k odd) hmem (run (rBInv k) ψ)
    rw [hinner, rB_conj_Z hk w]
    by_cases he : w.val % 2 = 0
    · simp only [he, ite_true, ← pauliXZ_single_X w]
      have hx : (fun v => decide (v = w)) = cKappaXX k odd w := by
        funext v; simp [cKappaXX, a, hlt, he]
      have hz : (fun _ => false) = cKappaXZ k odd w := by
        funext v; simp [cKappaXZ, a, hlt, he]
      rw [hx, hz]
    · simp only [he, ite_false, ← pauliXZ_single_XZ (u := permB k w) (z := w)]
      have hx : (fun v => decide (v = permB k w)) = cKappaXX k odd w := by
        funext v; simp [cKappaXX, a, hlt, he]
      have hz : (fun v => decide (v = w)) = cKappaXZ k odd w := by
        funext v; simp [cKappaXZ, a, hlt, he]
      rw [hx, hz]
  · have hfix : a = w := Fin.ext heq.symm
    have hout : ∀ p ∈ transpositionPairs k odd, w ≠ p.1 ∧ w ≠ p.2 := by
      intro p hp
      rcases p with ⟨x, y⟩
      obtain ⟨hl, rfl⟩ := mem_transpositionPairs.mp hp
      constructor
      · intro h; dsimp only at h; subst h; rw [show permA k odd w = w from hfix] at hl; omega
      · intro h; dsimp only at h; subst h
        have : x = permA k odd (permA k odd x) := (permA_involutive k odd x).symm
        rw [show permA k odd (permA k odd x) = permA k odd x from hfix] at this
        rw [← this] at hl; omega
    have hinner : run (uBellInv k odd) (pauliX w (run (uBell k odd) (run (rBInv k) ψ))) =
        pauliX w (run (rBInv k) ψ) := by
      change run (pairBellInv _ _) (pauliX w (run (pairBell _ _) (run (rBInv k) ψ))) = _
      rw [pairBellInv_comm_X_outside (transpositionPairs_disjoint k odd) hout, pairBell_cancel]
    rw [hinner, rB_conj_X hk w]
    have hnlt : ¬w.val < a.val := by omega
    by_cases he : w.val % 2 = 0
    · simp only [he, ite_true, ← pauliXZ_single_XZ (u := permB k w) (z := w)]
      have hx : (fun v => decide (v = permB k w)) = cKappaXX k odd w := by
        funext v; simp [cKappaXX, a, hnlt, he]
      have hz : (fun v => decide (v = w)) = cKappaXZ k odd w := by
        funext v; simp [cKappaXZ, a, hnlt, he]
      rw [hx, hz]
    · simp only [he, ite_false, ← pauliXZ_single_X w]
      have hx : (fun v => decide (v = w)) = cKappaXX k odd w := by
        funext v; simp [cKappaXX, a, hnlt, he]
      have hz : (fun _ => false) = cKappaXZ k odd w := by
        funext v; simp [cKappaXZ, a, hnlt, he]
      rw [hx, hz]
  · have hmem : (a, w) ∈ transpositionPairs k odd :=
      mem_transpositionPairs.mpr ⟨hgt, (permA_involutive k odd w).symm⟩
    have hinner : run (uBellInv k odd) (pauliX w (run (uBell k odd) (run (rBInv k) ψ))) =
        pauliX w (run (rBInv k) ψ) :=
      pairBellInv_conj_X_right (transpositionPairs_disjoint k odd) hmem (run (rBInv k) ψ)
    rw [hinner, rB_conj_X hk w]
    have hnlt : ¬w.val < a.val := by omega
    by_cases he : w.val % 2 = 0
    · simp only [he, ite_true, ← pauliXZ_single_XZ (u := permB k w) (z := w)]
      have hx : (fun v => decide (v = permB k w)) = cKappaXX k odd w := by
        funext v; simp [cKappaXX, a, hnlt, he]
      have hz : (fun v => decide (v = w)) = cKappaXZ k odd w := by
        funext v; simp [cKappaXZ, a, hnlt, he]
      rw [hx, hz]
    · simp only [he, ite_false, ← pauliXZ_single_X w]
      have hx : (fun v => decide (v = w)) = cKappaXX k odd w := by
        funext v; simp [cKappaXX, a, hnlt, he]
      have hz : (fun _ => false) = cKappaXZ k odd w := by
        funext v; simp [cKappaXZ, a, hnlt, he]
      rw [hx, hz]

/-! ### Disjoint X/Z supports and sparsity bounds for `cKappa` -/

theorem cKappaZ_disjoint {k : ℕ} (hk : 1 ≤ k) (odd : Bool) (w v : Fin (2 ^ k)) :
    ¬(cKappaZX k odd w v = true ∧ cKappaZZ k odd w v = true) := by
  intro ⟨hx, hz⟩
  unfold cKappaZX at hx
  unfold cKappaZZ at hz
  dsimp only at hx hz
  have hpa := permA_parity hk odd w
  have hpbw := permB_parity hk w
  have hpba := permB_parity hk (permA k odd w)
  split_ifs at hx hz <;> simp at hx hz
  · rcases hx with rfl | rfl <;> rcases hz with h | h <;>
      (have hv := congrArg Fin.val h; omega)
  · rcases hx with rfl | rfl <;> rcases hz with h | h <;>
      (have hv := congrArg Fin.val h; omega)
  · have hv := congrArg Fin.val (hx.symm.trans hz); omega

theorem cKappaX_disjoint {k : ℕ} (hk : 1 ≤ k) (odd : Bool) (w v : Fin (2 ^ k)) :
    ¬(cKappaXX k odd w v = true ∧ cKappaXZ k odd w v = true) := by
  intro ⟨hx, hz⟩
  unfold cKappaXX at hx
  unfold cKappaXZ at hz
  split_ifs at hx hz
  simp at hx hz
  exact permB_ne_self hk w (hx.symm.trans hz)

private theorem card_filter_eq_le_one {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    (Finset.univ.filter fun v => decide (v = a)).card = 1 := by
  have h : Finset.univ.filter (fun v => decide (v = a)) = {a} := by
    ext v; simp
  rw [h, Finset.card_singleton]

private theorem card_filter_or_le_two {α : Type} [Fintype α] [DecidableEq α] (a b : α) :
    (Finset.univ.filter fun v => decide (v = a ∨ v = b)).card ≤ 2 := by
  have h : Finset.univ.filter (fun v => decide (v = a ∨ v = b)) ⊆ {a, b} := by
    intro v hv; simp at hv ⊢; exact hv
  exact (Finset.card_le_card h).trans (Finset.card_le_two)

/-- Every column of `A_C` (`cKappaZX`) has Hamming weight at most 2. -/
theorem cKappaZX_col_weight (k : ℕ) (odd : Bool) (w : Fin (2 ^ k)) :
    (Finset.univ.filter fun v => cKappaZX k odd w v = true).card ≤ 2 := by
  unfold cKappaZX
  dsimp only
  split_ifs
  · exact card_filter_or_le_two _ _
  · exact card_filter_or_le_two _ _
  · exact card_filter_or_le_two _ _
  · exact card_filter_or_le_two _ _
  · exact (card_filter_eq_le_one _).le.trans (by decide)
  · exact (card_filter_eq_le_one _).le.trans (by decide)

/-- Every row of `A_C` (`cKappaZX`) has Hamming weight at most 2. -/
theorem cKappaZX_row_weight {k : ℕ} (hk : 1 ≤ k) (odd : Bool) (v : Fin (2 ^ k)) :
    (Finset.univ.filter fun w => cKappaZX k odd w v = true).card ≤ 2 := by
  have hA : ∀ x, permA k odd (permA k odd x) = x := permA_involutive k odd
  have hB : ∀ x, permB k (permB k x) = x := permB_involutive k
  let w₁ : Fin (2 ^ k) :=
    if v.val % 2 = 0 then
      (if (permA k odd v).val < v.val then v else permA k odd v)
    else
      (if v.val < (permA k odd v).val then v else permA k odd v)
  let w₂ : Fin (2 ^ k) :=
    let b := permB k v
    if v.val % 2 = 0 then
      (if (permA k odd b).val < b.val then b else permA k odd b)
    else
      (if b.val < (permA k odd b).val then b else permA k odd b)
  have hsub : (Finset.univ.filter fun w => cKappaZX k odd w v = true) ⊆ {w₁, w₂} := by
    intro w hw
    have hzx := (Finset.mem_filter.mp hw).2
    unfold cKappaZX at hzx
    dsimp only at hzx
    have hpar := permA_parity hk odd w
    have hpbw := permB_parity hk w
    have hpba := permB_parity hk (permA k odd w)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hzx with hlt he hgt he2 he3 <;> simp at hzx
    · right
      rcases hzx with rfl | rfl
      · have hvo : (permB k w).val % 2 ≠ 0 := by omega
        simp [w₂, hvo, hB, hlt]
      · have hvo : (permB k (permA k odd w)).val % 2 ≠ 0 := by omega
        simp [w₂, hvo, hB, hA]
        intro hbad
        have : (permA k odd w).val < w.val := hbad
        omega
    · left
      rcases hzx with rfl | rfl
      · simp [w₁, he, hlt]
      · have ho' : (permA k odd w).val % 2 ≠ 0 := by omega
        simp [w₁, ho', hA]
        intro hbad
        have : (permA k odd w).val < w.val := hbad
        omega
    · left
      rcases hzx with rfl | rfl
      · have he' : (permA k odd w).val % 2 = 0 := hpar.trans he2
        simp [w₁, he', hA]
        intro hbad
        have : w.val < (permA k odd w).val := hbad
        omega
      · simp [w₁, he2, hgt]
    · right
      rcases hzx with rfl | rfl
      · have hve : (permB k (permA k odd w)).val % 2 = 0 := by omega
        simp [w₂, hve, hB, hA]
        intro hbad
        have : w.val < (permA k odd w).val := hbad
        omega
      · have hve : (permB k w).val % 2 = 0 := by omega
        simp [w₂, hve, hB, hgt]
    · left
      rcases hzx with rfl
      have hfix : permA k odd v = v := Fin.ext (by omega)
      simp [w₁, he3, hfix]
    · right
      rcases hzx with rfl
      have hfix : permA k odd w = w := Fin.ext (by omega)
      have hve : (permB k w).val % 2 = 0 := by omega
      simp [w₂, hve, hB, hfix]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Every column of `B_C` (`cKappaZZ`) has Hamming weight at most 2. -/
theorem cKappaZZ_col_weight (k : ℕ) (odd : Bool) (w : Fin (2 ^ k)) :
    (Finset.univ.filter fun v => cKappaZZ k odd w v = true).card ≤ 2 := by
  unfold cKappaZZ
  dsimp only
  split_ifs
  · exact card_filter_or_le_two _ _
  · simp
  · simp
  · exact card_filter_or_le_two _ _
  · simp
  · exact (card_filter_eq_le_one _).le.trans (by decide)

/-- Every row of `B_C` (`cKappaZZ`) has Hamming weight at most 1 (supports `{b_w}` are pairwise disjoint). -/
theorem cKappaZZ_row_weight {k : ℕ} (hk : 1 ≤ k) (odd : Bool) (v : Fin (2 ^ k)) :
    (Finset.univ.filter fun w => cKappaZZ k odd w v = true).card ≤ 1 := by
  have hA : ∀ x, permA k odd (permA k odd x) = x := permA_involutive k odd
  apply Finset.card_le_one.mpr
  intro w₁ hw₁ w₂ hw₂
  have h1 := (Finset.mem_filter.mp hw₁).2
  have h2 := (Finset.mem_filter.mp hw₂).2
  have huniq : ∀ w, cKappaZZ k odd w v = true →
      w = if v.val % 2 = 0 then
            (if v.val < (permA k odd v).val then v else permA k odd v)
          else
            (if (permA k odd v).val < v.val then v else permA k odd v) := by
    intro w hw
    unfold cKappaZZ at hw
    dsimp only at hw
    have hpar := permA_parity hk odd w
    split_ifs at hw with hlt he hgt he2 he3 <;> simp at hw
    · rcases hw with rfl | rfl
      · simp [he, hlt]
      · have he' : (permA k odd w).val % 2 = 0 := hpar.trans he
        simp [he', hA]
        intro hbad
        have : (permA k odd w).val < w.val := hbad
        omega
    · rcases hw with rfl | rfl
      · have ho' : (permA k odd w).val % 2 ≠ 0 := by omega
        simp [ho', hA]
        intro hbad
        have : w.val < (permA k odd w).val := hbad
        omega
      · simp [he2, hgt]
    · rcases hw with rfl
      have hfix : permA k odd v = v := Fin.ext (by omega)
      simp [he3, hfix]
  rw [huniq w₁ h1, huniq w₂ h2]

/-- Every column of `cKappaXX` has Hamming weight exactly 1. -/
theorem cKappaXX_col_weight (k : ℕ) (odd : Bool) (w : Fin (2 ^ k)) :
    (Finset.univ.filter fun v => cKappaXX k odd w v = true).card = 1 := by
  unfold cKappaXX
  split_ifs <;> exact card_filter_eq_le_one _

/-- Every column of `cKappaXZ` has Hamming weight at most 1. -/
theorem cKappaXZ_col_weight (k : ℕ) (odd : Bool) (w : Fin (2 ^ k)) :
    (Finset.univ.filter fun v => cKappaXZ k odd w v = true).card ≤ 1 := by
  unfold cKappaXZ
  split_ifs
  · exact (card_filter_eq_le_one _).le
  · simp

/-! ## Destination-copy Clifford encoder `E_p^{(C)}` -/

/-- Wire space for primary register plus `m` copy registers (`m = p - 1`). -/
abbrev CopyWire (k m : ℕ) := Fin (2 ^ k) ⊕ (Fin (2 ^ k) × Fin m)

/-- Single-layer fanout `R_p` copying each primary wire `w` onto all copies `(w, j)`. -/
def fanoutCopiesLayer (k m : ℕ) : Layer (CopyWire k m) where
  gates := (List.finRange (2 ^ k)).map fun w =>
    Gate.fanout (.inl w) (Finset.univ.image fun j : Fin m => .inr (w, j)) (by simp)
  disjoint := by
    apply List.Pairwise.map _ _ (List.nodup_finRange (2 ^ k))
    intro w₁ w₂ hne
    simp only [Gate.support, Finset.disjoint_left, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and]
    rintro x (rfl | ⟨j₁, rfl⟩) (h | ⟨j₂, h⟩)
    · exact hne (Sum.inl.inj h)
    · cases h
    · cases h
    · exact hne (Prod.mk.inj (Sum.inr.inj h)).1.symm

/-- Single-layer Hadamard `H^{⊗ N m}` on all copy wires. -/
def allCopiesHLayer (k m : ℕ) : Layer (Fin (2 ^ k) × Fin m) where
  gates := (Finset.univ : Finset (Fin (2 ^ k) × Fin m)).toList.map Gate.H
  disjoint := by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro p q hne
    simpa [Gate.support] using hne

/-- Destination-copy Clifford encoder `E_p^{(C)} := (cKappa† ⊗ H^{⊗ N m}) R_p (cKappa ⊗ I)`. -/
def copyEncoder (k : ℕ) (odd : Bool) (m : ℕ) : Program (CopyWire k m) :=
  parallel (cKappa k odd) ([] : Program (Fin (2 ^ k) × Fin m)) ++
    [fanoutCopiesLayer k m] ++
    parallel (cKappaInv k odd) [allCopiesHLayer k m]

/-- Inverse of `copyEncoder`: `(cKappa† ⊗ I) R_p (cKappa ⊗ H^{⊗ N m})`. -/
def copyEncoderInv (k : ℕ) (odd : Bool) (m : ℕ) : Program (CopyWire k m) :=
  parallel (cKappa k odd) [allCopiesHLayer k m] ++
    [fanoutCopiesLayer k m] ++
    parallel (cKappaInv k odd) ([] : Program (Fin (2 ^ k) × Fin m))

theorem fanoutCopiesLayer_clifford (k m : ℕ) : IsClifford [fanoutCopiesLayer k m] := by
  intro l hl g hg i bad
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  cases bad

theorem allCopiesHLayer_clifford (k m : ℕ) : IsClifford [allCopiesHLayer k m] := by
  intro l hl g hg i bad
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
  cases bad

theorem copyEncoder_clifford (k : ℕ) (odd : Bool) (m : ℕ) : IsClifford (copyEncoder k odd m) :=
  CubicStage.clifford_append
    (CubicStage.clifford_append
      (CubicStage.clifford_parallel _ _ (cKappa_clifford k odd) (by simp [IsClifford]))
      (fanoutCopiesLayer_clifford k m))
    (CubicStage.clifford_parallel _ _ (cKappaInv_clifford k odd) (allCopiesHLayer_clifford k m))

theorem copyEncoderInv_clifford (k : ℕ) (odd : Bool) (m : ℕ) : IsClifford (copyEncoderInv k odd m) :=
  CubicStage.clifford_append
    (CubicStage.clifford_append
      (CubicStage.clifford_parallel _ _ (cKappa_clifford k odd) (allCopiesHLayer_clifford k m))
      (fanoutCopiesLayer_clifford k m))
    (CubicStage.clifford_parallel _ _ (cKappaInv_clifford k odd) (by simp [IsClifford]))

private def fanoutFlip (k m : ℕ) (x : CopyWire k m → Bool) : CopyWire k m → Bool
  | .inl w => x (.inl w)
  | .inr (w, j) => xor (x (.inr (w, j))) (x (.inl w))

private theorem fanoutCopies_action (k m : ℕ) (ψ : Ket (CopyWire k m)) :
    run [fanoutCopiesLayer k m] ψ = fun x => ψ (fanoutFlip k m x) := by
  have haux : ∀ (ws : List (Fin (2 ^ k))) (hnd : ws.Nodup) (φ : Ket (CopyWire k m)),
      sweep (ws.map fun w =>
        Gate.fanout (.inl w) (Finset.univ.image fun j : Fin m => .inr (w, j)) (by simp)) φ =
      fun x => φ (fun i => match i with
        | .inl w => x (.inl w)
        | .inr (w, j) => if w ∈ ws then xor (x (.inr (w, j))) (x (.inl w)) else x (.inr (w, j))) := by
    intro ws
    induction ws with
    | nil =>
      intro _ φ
      funext x
      apply congrArg φ
      funext i
      rcases i with w | ⟨w, j⟩ <;> simp
    | cons w ws ih =>
      intro hnd φ
      obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, sweep_cons]
      rw [ih hnd']
      funext x
      simp only [Gate.act]
      apply congrArg φ
      funext i
      rcases i with u | ⟨u, j⟩
      · simp [flipTargets]
      · by_cases huw : u = w
        · subst u
          simp [flipTargets, hnotin]
        · simp [flipTargets, huw, Ne.symm huw]
  rw [run_singleton, fanoutCopiesLayer, haux _ (List.nodup_finRange (2 ^ k))]
  funext x
  apply congrArg ψ
  funext i
  rcases i with w | ⟨w, j⟩ <;> simp [fanoutFlip]

private theorem fanoutCopies_self_inv (k m : ℕ) (ψ : Ket (CopyWire k m)) :
    run [fanoutCopiesLayer k m] (run [fanoutCopiesLayer k m] ψ) = ψ := by
  rw [fanoutCopies_action, fanoutCopies_action]
  funext x
  apply congrArg ψ
  funext i
  rcases i with w | ⟨w, j⟩ <;> simp [fanoutFlip]

private theorem allH_sweep_action {I : Type} [DecidableEq I] (gs : List I) (hnd : gs.Nodup)
    (ψ : Ket I) :
    sweep (gs.map Gate.H) (sweep (gs.map Gate.H) ψ) = ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons a gs ih =>
    obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.mp hnd
    have hcomm : ∀ φ, sweep (gs.map Gate.H) ((Gate.H a).act φ) =
        (Gate.H a).act (sweep (gs.map Gate.H) φ) := by
      intro φ
      clear ih hnd hnd'
      induction gs generalizing φ with
      | nil => rfl
      | cons b bs ihb =>
        have hne : a ≠ b := fun eq => hnotin (eq ▸ List.mem_cons_self)
        simp only [List.map_cons, sweep_cons]
        rw [had_comm hne.symm]
        exact ihb (fun h => hnotin (List.mem_cons_of_mem _ h)) _
    simp only [List.map_cons, sweep_cons]
    rw [hcomm, ih hnd', had_self_inv]

private theorem allH_conj_X_prod {I : Type} [Fintype I] [DecidableEq I] (mask : I → Bool)
    (ψ : Ket I) :
    let Xm : Ket I → Ket I := fun φ x => φ (fun i => xor (x i) (mask i))
    let Zm : Ket I → Ket I := fun φ x => (∏ i : I, phase (mask i && x i)) * φ x
    sweep ((Finset.univ : Finset I).toList.map Gate.H) (Xm ψ) =
      Zm (sweep ((Finset.univ : Finset I).toList.map Gate.H) ψ) := by
  intro Xm Zm
  have hlist : ∀ (ls : List I) (hnd : ls.Nodup) (φ : Ket I),
      sweep (ls.map Gate.H) (fun x => φ (fun i => if i ∈ ls then xor (x i) (mask i) else x i)) =
      fun x => (ls.map fun i => phase (mask i && x i)).prod * sweep (ls.map Gate.H) φ x := by
    intro ls
    induction ls with
    | nil =>
      intro _ φ; funext x; simp [sweep]
    | cons a ls ih =>
      intro hnd φ
      obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, sweep_cons, List.prod_cons]
      have hH : (Gate.H a).act (fun x => φ (fun i => if i ∈ a :: ls then xor (x i) (mask i) else x i)) =
          fun x => phase (mask a && x a) *
            ((Gate.H a).act (fun y => φ (fun i => if i ∈ ls then xor (y i) (mask i) else y i))) x := by
        funext x
        simp only [Gate.act, Slots.H]
        have hupd (u : Bool) :
            (fun i => if i ∈ a :: ls then xor (Function.update x a u i) (mask i) else Function.update x a u i) =
            (fun i => if i ∈ ls then xor (Function.update x a (xor u (mask a)) i) (mask i)
              else Function.update x a (xor u (mask a)) i) := by
          funext i
          by_cases hia : i = a
          · subst i; simp [hnotin]
          · simp [hia]
        simp only [hupd]
        cases hm : mask a <;> cases hx : x a <;>
          simp only [phase, Bool.true_and, Bool.false_and, Bool.xor_true, Bool.xor_false,
            Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] <;> ring
      rw [hH]
      have hpull : ∀ (ψ' : Ket I),
          sweep (ls.map Gate.H) (fun x => phase (mask a && x a) * ψ' x) =
            fun x => phase (mask a && x a) * sweep (ls.map Gate.H) ψ' x := by
        intro ψ'
        clear ih hH hnd hnd'
        induction ls generalizing ψ' with
        | nil => rfl
        | cons b bs ihb =>
          have hne : a ≠ b := fun eq => hnotin (eq ▸ List.mem_cons_self)
          simp only [List.map_cons, sweep_cons]
          have hstep : (Gate.H b).act (fun x => phase (mask a && x a) * ψ' x) =
              fun x => phase (mask a && x a) * (Gate.H b).act ψ' x := by
            funext x
            simp only [Gate.act, Slots.H, Function.update_of_ne hne]
            ring
          rw [hstep]
          exact ihb (fun h => hnotin (List.mem_cons_of_mem _ h)) _
      rw [hpull]
      have hcommH : (Gate.H a).act (fun y => φ (fun i => if i ∈ ls then xor (y i) (mask i) else y i)) =
          fun y => ((Gate.H a).act φ) (fun i => if i ∈ ls then xor (y i) (mask i) else y i) := by
        funext y
        simp only [Gate.act, Slots.H, ite_eq_right hnotin]
        congr 1
        · congr 1
          · apply congrArg φ; funext i
            by_cases hia : i = a
            · subst i; simp [hnotin]
            · simp [hia]
          · congr 1; apply congrArg φ; funext i
            by_cases hia : i = a
            · subst i; simp [hnotin]
            · simp [hia]
      rw [hcommH, ih hnd' ((Gate.H a).act φ)]
      funext x
      ring
  have hfin : (fun x => ψ (fun i => if i ∈ (Finset.univ : Finset I).toList then xor (x i) (mask i) else x i)) =
      Xm ψ := by
    funext x; apply congrArg ψ; funext i; simp
  rw [← hfin, hlist _ (Finset.nodup_toList _) ψ]
  funext x
  dsimp only [Zm]
  congr 1
  exact Finset.prod_map_toList (Finset.univ : Finset I) (fun i => phase (mask i && x i))

private theorem parallel_split_run {I J : Type} [DecidableEq I] [DecidableEq J]
    [Fintype I] [Fintype J] (p : Program I) (q : Program J) (ψ : Ket (I ⊕ J)) :
    run (parallel p q) ψ = run (parallel ([] : Program I) q) (run (parallel p ([] : Program J)) ψ) := by
  classical
  have split : ψ = ∑ t : J → Bool, tensor (Spectator.slice ψ t) (NativeBank.basis t) := by
    funext v
    have recover : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    simp [Finset.sum_apply, tensor, NativeBank.basis, Spectator.slice, mul_ite, recover]
  conv_lhs => rw [← linearRun_apply, split, map_sum]
  conv_rhs => rw [← linearRun_apply, ← linearRun_apply, split, map_sum, map_sum]
  simp only [linearRun_apply, parallel_run, run_nil]

private theorem parallel_comm_run {I J : Type} [DecidableEq I] [DecidableEq J]
    [Fintype I] [Fintype J] (p : Program I) (q : Program J) (ψ : Ket (I ⊕ J)) :
    run (parallel p ([] : Program J)) (run (parallel ([] : Program I) q) ψ) =
      run (parallel ([] : Program I) q) (run (parallel p ([] : Program J)) ψ) := by
  classical
  have split : ψ = ∑ t : J → Bool, tensor (Spectator.slice ψ t) (NativeBank.basis t) := by
    funext v
    have recover : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    simp [Finset.sum_apply, tensor, NativeBank.basis, Spectator.slice, mul_ite, recover]
  conv_lhs => rw [← linearRun_apply, ← linearRun_apply, split, map_sum, map_sum]
  conv_rhs => rw [← linearRun_apply, ← linearRun_apply, split, map_sum, map_sum]
  simp only [linearRun_apply, parallel_run, run_nil]

private theorem run_parallel_left_eval {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]
    (p : Program I) (ψ : Ket (I ⊕ J)) (x : I ⊕ J → Bool) :
    run (parallel p ([] : Program J)) ψ x =
      run p (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) := by
  have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  rw [← hrec]
  exact congrFun (Spectator.parallel_slice p ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

private theorem run_parallel_right_eval {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I]
    (q : Program J) (ψ : Ket (I ⊕ J)) (x : I ⊕ J → Bool) :
    run (parallel ([] : Program I) q) ψ x =
      run q (Spectator.rightSlice ψ (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  rw [← hrec]
  exact congrFun (Spectator.parallel_right_slice q ψ (x ∘ Sum.inl)) (x ∘ Sum.inr)

theorem copyEncoder_cancel (k : ℕ) (odd : Bool) (m : ℕ) (ψ : Ket (CopyWire k m)) :
    run (copyEncoderInv k odd m) (run (copyEncoder k odd m) ψ) = ψ := by
  simp only [copyEncoder, copyEncoderInv, run_append]
  have h1 : ∀ φ, run (parallel (cKappa k odd) [allCopiesHLayer k m])
      (run (parallel (cKappaInv k odd) [allCopiesHLayer k m]) φ) = φ := by
    intro φ
    rw [parallel_split_run (cKappa k odd), parallel_split_run (cKappaInv k odd),
      ← parallel_comm_run (cKappa k odd)]
    have hH : ∀ χ, run (parallel ([] : Program (Fin (2 ^ k))) [allCopiesHLayer k m])
        (run (parallel ([] : Program (Fin (2 ^ k))) [allCopiesHLayer k m]) χ) = χ := by
      intro χ
      funext x
      rw [run_parallel_right_eval, Spectator.parallel_right_slice,
        run_singleton, run_singleton, allCopiesHLayer, allH_sweep_action _ (Finset.nodup_toList _)]
      simp [Spectator.rightSlice]
    have hC : ∀ χ, run (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k) × Fin m)))
        (run (parallel (cKappaInv k odd) ([] : Program (Fin (2 ^ k) × Fin m))) χ) = χ := by
      intro χ
      funext x
      rw [run_parallel_left_eval, Spectator.parallel_slice, cKappaInv_cancel]
      simp [Spectator.slice]
    rw [hH, hC]
  have h2 : ∀ χ, run (parallel (cKappaInv k odd) ([] : Program (Fin (2 ^ k) × Fin m)))
      (run (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k) × Fin m))) χ) = χ := by
    intro χ
    funext x
    rw [run_parallel_left_eval, Spectator.parallel_slice, cKappa_cancel]
    simp [Spectator.slice]
  rw [h1, fanoutCopies_self_inv, h2]

theorem copyEncoderInv_cancel (k : ℕ) (odd : Bool) (m : ℕ) (ψ : Ket (CopyWire k m)) :
    run (copyEncoder k odd m) (run (copyEncoderInv k odd m) ψ) = ψ := by
  simp only [copyEncoder, copyEncoderInv, run_append]
  have h1 : ∀ φ, run (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k) × Fin m)))
      (run (parallel (cKappaInv k odd) ([] : Program (Fin (2 ^ k) × Fin m))) φ) = φ := by
    intro φ
    funext x
    rw [run_parallel_left_eval, Spectator.parallel_slice, cKappaInv_cancel]
    simp [Spectator.slice]
  have h2 : ∀ φ, run (parallel (cKappaInv k odd) [allCopiesHLayer k m])
      (run (parallel (cKappa k odd) [allCopiesHLayer k m]) φ) = φ := by
    intro φ
    rw [parallel_split_run (cKappaInv k odd), parallel_split_run (cKappa k odd),
      ← parallel_comm_run (cKappaInv k odd)]
    have hH : ∀ χ, run (parallel ([] : Program (Fin (2 ^ k))) [allCopiesHLayer k m])
        (run (parallel ([] : Program (Fin (2 ^ k))) [allCopiesHLayer k m]) χ) = χ := by
      intro χ
      funext x
      rw [run_parallel_right_eval, Spectator.parallel_right_slice,
        run_singleton, run_singleton, allCopiesHLayer, allH_sweep_action _ (Finset.nodup_toList _)]
      simp [Spectator.rightSlice]
    have hC : ∀ χ, run (parallel (cKappaInv k odd) ([] : Program (Fin (2 ^ k) × Fin m)))
        (run (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k) × Fin m))) χ) = χ := by
      intro χ
      funext x
      rw [run_parallel_left_eval, Spectator.parallel_slice, cKappa_cancel]
      simp [Spectator.slice]
    rw [hH, hC]
  rw [h1, fanoutCopies_self_inv, h2]

/-- Exact diagonal commutation of `copyEncoder` (`E_p^{(C)}`) with `Z_u ⊗ I`:
`E_p^{(C)} (Z_u ⊗ I) = (Z_u ⊗ ∏_{w ∈ a_u} ∏_j Z_{w,j}) E_p^{(C)}`. -/
theorem copyEncoder_comm_Z {k : ℕ} (hk : 1 ≤ k) (odd : Bool) (m : ℕ) (u : Fin (2 ^ k))
    (ψ : Ket (CopyWire k m)) :
    run (copyEncoder k odd m) (pauliZ (.inl u) ψ) =
      fun x =>
        phase (x (.inl u)) *
          (∏ w : Fin (2 ^ k), ∏ j : Fin m, phase (cKappaZX k odd u w && x (.inr (w, j)))) *
          run (copyEncoder k odd m) ψ x := by
  let a := cKappaZX k odd u
  let b := cKappaZZ k odd u
  let liftLeft : (Ket (Fin (2 ^ k)) → Ket (Fin (2 ^ k))) → Ket (CopyWire k m) → Ket (CopyWire k m) :=
    fun F φ x => F (Spectator.slice φ (x ∘ Sum.inr)) (x ∘ Sum.inl)
  let liftRight : (Ket (Fin (2 ^ k) × Fin m) → Ket (Fin (2 ^ k) × Fin m)) →
      Ket (CopyWire k m) → Ket (CopyWire k m) :=
    fun G φ x => G (Spectator.rightSlice φ (x ∘ Sum.inl)) (x ∘ Sum.inr)
  let Xcopies : Ket (Fin (2 ^ k) × Fin m) → Ket (Fin (2 ^ k) × Fin m) :=
    fun φ y => φ (fun p => xor (y p) (a p.1))
  let Zcopies : Ket (Fin (2 ^ k) × Fin m) → Ket (Fin (2 ^ k) × Fin m) :=
    fun φ y => (∏ p : Fin (2 ^ k) × Fin m, phase (a p.1 && y p)) * φ y
  have h1 : run (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k) × Fin m))) (pauliZ (.inl u) ψ) =
      liftLeft (pauliXZ a b)
        (run (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k) × Fin m))) ψ) := by
    funext x
    dsimp only [liftLeft]
    rw [run_parallel_left_eval, Spectator.parallel_slice]
    have hslice : Spectator.slice (pauliZ (.inl u) ψ) (x ∘ Sum.inr) =
        pauliZ u (Spectator.slice ψ (x ∘ Sum.inr)) := rfl
    rw [hslice]
    have hconj := cKappa_conj_Z hk odd u (run (cKappa k odd) (Spectator.slice ψ (x ∘ Sum.inr)))
    rw [cKappa_cancel] at hconj
    exact congrFun hconj (x ∘ Sum.inl)
  have h2 : ∀ φ : Ket (CopyWire k m),
      run [fanoutCopiesLayer k m] (liftLeft (pauliXZ a b) φ) =
        liftRight Xcopies (liftLeft (pauliXZ a b) (run [fanoutCopiesLayer k m] φ)) := by
    intro φ
    rw [fanoutCopies_action, fanoutCopies_action]
    funext x
    simp only [liftLeft, liftRight, Xcopies, pauliXZ, Spectator.slice, Spectator.rightSlice]
    congr 1
    apply congrArg φ
    funext i
    rcases i with w | ⟨w, j⟩
    · rfl
    · simp only [fanoutFlip, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
      cases x (.inr (w, j)) <;> cases x (.inl w) <;> cases a w <;> rfl
  have h3 : ∀ φ : Ket (CopyWire k m),
      run (parallel ([] : Program (Fin (2 ^ k))) [allCopiesHLayer k m])
          (liftRight Xcopies (liftLeft (pauliXZ a b) φ)) =
        liftRight Zcopies
          (liftLeft (pauliXZ a b)
            (run (parallel ([] : Program (Fin (2 ^ k))) [allCopiesHLayer k m]) φ)) := by
    intro φ
    have hleft_comm : ∀ χ : Ket (CopyWire k m),
        run (parallel ([] : Program (Fin (2 ^ k))) [allCopiesHLayer k m]) (liftLeft (pauliXZ a b) χ) =
          liftLeft (pauliXZ a b) (run (parallel ([] : Program (Fin (2 ^ k))) [allCopiesHLayer k m]) χ) := by
      intro χ
      funext x
      rw [run_parallel_right_eval]
      have hrs : Spectator.rightSlice (liftLeft (pauliXZ a b) χ) (x ∘ Sum.inl) =
          (∏ w, phase (b w && x (.inl w))) •
            Spectator.rightSlice χ (fun w => xor (x (.inl w)) (a w)) := by
        funext y
        simp [Spectator.rightSlice, Spectator.slice, liftLeft, pauliXZ, Function.comp_def]
      rw [hrs, ← linearRun_apply, map_smul, linearRun_apply]
      dsimp only [liftLeft, pauliXZ, Spectator.slice, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hpr := congrFun (Spectator.parallel_right_slice [allCopiesHLayer k m] χ
        (fun w => xor (x (.inl w)) (a w))) (x ∘ Sum.inr)
      exact hpr.symm
    have hX : ∀ χ : Ket (CopyWire k m),
        run (parallel ([] : Program (Fin (2 ^ k))) [allCopiesHLayer k m]) (liftRight Xcopies χ) =
          liftRight Zcopies (run (parallel ([] : Program (Fin (2 ^ k))) [allCopiesHLayer k m]) χ) := by
      intro χ
      funext x
      dsimp only [liftRight]
      rw [run_parallel_right_eval, Spectator.parallel_right_slice]
      have hrs : Spectator.rightSlice (liftRight Xcopies χ) (x ∘ Sum.inl) =
          Xcopies (Spectator.rightSlice χ (x ∘ Sum.inl)) := rfl
      rw [hrs, run_singleton, run_singleton, allCopiesHLayer]
      exact congrFun (allH_conj_X_prod (fun p : Fin (2 ^ k) × Fin m => a p.1)
        (Spectator.rightSlice χ (x ∘ Sum.inl))) (x ∘ Sum.inr)
    rw [hX, hleft_comm]
  have h4 : ∀ φ : Ket (CopyWire k m),
      run (parallel (cKappaInv k odd) ([] : Program (Fin (2 ^ k) × Fin m)))
          (liftRight Zcopies (liftLeft (pauliXZ a b) φ)) =
        liftRight Zcopies (liftLeft (pauliZ u)
          (run (parallel (cKappaInv k odd) ([] : Program (Fin (2 ^ k) × Fin m))) φ)) := by
    intro φ
    funext x
    rw [run_parallel_left_eval]
    have hsc : Spectator.slice (liftRight Zcopies (liftLeft (pauliXZ a b) φ)) (x ∘ Sum.inr) =
        (∏ p : Fin (2 ^ k) × Fin m, phase (a p.1 && x (.inr p))) •
          pauliXZ a b (Spectator.slice φ (x ∘ Sum.inr)) := by
      funext y
      simp [Spectator.slice, Spectator.rightSlice, liftRight, liftLeft, Zcopies, pauliXZ, Function.comp_def]
    rw [hsc, ← linearRun_apply, map_smul, linearRun_apply]
    have hinv : run (cKappaInv k odd) (pauliXZ a b (Spectator.slice φ (x ∘ Sum.inr))) =
        pauliZ u (run (cKappaInv k odd) (Spectator.slice φ (x ∘ Sum.inr))) := by
      have hc := congrArg (run (cKappaInv k odd)) (cKappa_conj_Z hk odd u (Spectator.slice φ (x ∘ Sum.inr)))
      rw [cKappa_cancel] at hc
      exact hc.symm
    rw [hinv]
    dsimp only [liftRight, liftLeft, Zcopies, pauliZ, Spectator.rightSlice, Spectator.slice,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
    simp only [hrec]
    rw [run_parallel_left_eval]
  simp only [copyEncoder, run_append]
  rw [h1, h2, parallel_split_run, ← parallel_comm_run (cKappaInv k odd),
    h3, h4, parallel_comm_run, ← parallel_split_run]
  funext x
  simp only [liftRight, liftLeft, Zcopies, pauliZ, Spectator.slice, Spectator.rightSlice,
    Fintype.prod_prod_type, a, Function.comp_apply]
  have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  simp only [hrec]
  ring

/-- Exact diagonal conjugation of `Z_u ⊗ I` by the destination-copy Clifford encoder:
`E_p^{(C)} (Z_u ⊗ I) (E_p^{(C)})† = Z_u ⊗ ∏_{w ∈ a_u} ∏_j Z_{w,j}`. -/
theorem copyEncoder_conj_Z {k : ℕ} (hk : 1 ≤ k) (odd : Bool) (m : ℕ) (u : Fin (2 ^ k))
    (ψ : Ket (CopyWire k m)) :
    run (copyEncoder k odd m) (pauliZ (.inl u) (run (copyEncoderInv k odd m) ψ)) =
      fun x =>
        phase (x (.inl u)) *
          (∏ w : Fin (2 ^ k), ∏ j : Fin m, phase (cKappaZX k odd u w && x (.inr (w, j)))) *
          ψ x := by
  rw [copyEncoder_comm_Z hk odd m u, copyEncoderInv_cancel]

end CatalystCliffords

end
end DepthReduction.Efficient.UnswitchedCatalyst

