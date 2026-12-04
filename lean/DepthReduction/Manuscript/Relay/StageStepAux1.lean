module

public import DepthReduction.Manuscript.Relay.Final
public import DepthReduction.Manuscript.Relay.GadgetMulti

/-! # The block `D_{j+1}` split into label write and gadget switches

For a stage `j < d` of the relayed seed pass (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`)): the phase of the seed bank
`D_{j+1} = Σ_i a_i (t_i + [i = (q, X) rotated] G_sw,q)` with the label
polynomials `a_i = s_{j+1,i} + Σ_{k ∈ row_i(M_{j+1})} f_{j,k}` factors into
the label write `∏_i (-1)^{a_i t_i}` and the gadget switches
`∏_q (-1)^{a_{(q,X)} G_sw,q}` (`bank_split`), with every polynomial read on the
explicit wire names (`liftPoly`).
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

/-! ## Seed polynomials on the explicit names -/

open Classical in
/-- A monomial of seed names on the explicit names (`none` if it reads a seed
name outside the chain register, where `seedVal` is `0`). -/
def liftMono (t : List (Seed.Wire N)) : Option (List (Glob S)) :=
  if h : ∀ w ∈ t, w ∈ (relayChain S).wires then
    some (t.attach.map fun w => .inl ((chainEquiv S).symm ⟨w.1, h w.1 w.2⟩))
  else none

/-- A seed polynomial on the explicit names. -/
def liftPoly (p : Poly (Seed.Wire N)) : Poly (Glob S) := p.filterMap (liftMono S)

theorem seedVal_mem (y : Glob S → Bool) (w : Seed.Wire N) (h : w ∈ (relayChain S).wires) :
    seedVal S y w = y (.inl ((chainEquiv S).symm ⟨w, h⟩)) := by
  simp only [seedVal]
  split
  · rfl
  · exact absurd h ‹_›

theorem seedVal_not_mem (y : Glob S → Bool) (w : Seed.Wire N) (h : w ∉ (relayChain S).wires) :
    seedVal S y w = false := by
  simp only [seedVal]
  split
  · exact absurd ‹_› h
  · rfl

theorem liftMono_all (t : List (Seed.Wire N)) (y : Glob S → Bool) :
    (match liftMono S t with
      | some t' => t'.all y
      | none => false) = t.all (seedVal S y) := by
  classical
  unfold liftMono
  split_ifs with h
  · dsimp only
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_map, List.mem_attach, true_and,
      forall_exists_index, Subtype.forall]
    constructor
    · intro H w hw
      rw [seedVal_mem S y w (h w hw)]
      exact H _ w hw rfl
    · rintro H _ w hw rfl
      rw [← seedVal_mem S y w (h w hw)]
      exact H w hw
  · obtain ⟨w, hw, hn⟩ : ∃ w ∈ t, w ∉ (relayChain S).wires := by
      by_contra hc
      exact h fun w hw => by_contra fun hn => hc ⟨w, hw, hn⟩
    symm
    rw [Bool.eq_false_iff]
    intro H
    have := List.all_eq_true.mp H w hw
    rw [seedVal_not_mem S y w hn] at this
    exact absurd this (by simp)

theorem eval_liftPoly (p : Poly (Seed.Wire N)) (y : Glob S → Bool) :
    eval (liftPoly S p) y = eval p (seedVal S y) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have h := liftMono_all S t y
    simp only [liftPoly, List.filterMap_cons] at ih ⊢
    revert h
    cases liftMono S t with
    | none =>
      intro h
      simp only at h ⊢
      change _ = xor (t.all (seedVal S y)) (eval p (seedVal S y))
      rw [← h, ih, Bool.false_xor]
    | some t' =>
      intro h
      simp only at h ⊢
      change xor (t'.all y) (eval (List.filterMap (liftMono S) p) y) =
        xor (t.all (seedVal S y)) (eval p (seedVal S y))
      rw [← h, ih]

/-- Every wire read by a lifted polynomial is a chain wire named by a wire of
the seed polynomial. -/
theorem polyW_liftPoly (p : Poly (Seed.Wire N)) (w : Glob S) (h : polyW (liftPoly S p) w) :
    ∃ c : ChainWire S, w = .inl c ∧ ∃ t ∈ p, ChainWire.toWire S c ∈ t := by
  classical
  obtain ⟨t', ht', hw⟩ := h
  obtain ⟨t, ht, he⟩ := List.mem_filterMap.mp ht'
  unfold liftMono at he
  split_ifs at he with hh
  cases he
  obtain ⟨⟨u, hu⟩, -, rfl⟩ := List.mem_map.mp hw
  refine ⟨(chainEquiv S).symm ⟨u, hh u hu⟩, rfl, t, ht, ?_⟩
  have : ChainWire.toWire S ((chainEquiv S).symm ⟨u, hh u hu⟩) = u := by
    exact congrArg Subtype.val ((chainEquiv S).apply_symm_apply ⟨u, hh u hu⟩)
  rw [this]; exact hu

/-! ## The bank of a stage -/

/-- The label polynomial `a_i = s_{j+1,i} + Σ_{k ∈ row_i(M_{j+1})} f_{j,k}` of
block `j` (the factor of `t_{j+1,i}` in `D_{j+1}`). -/
def labelPoly (j : ℕ) (i : Seed.Coord N) : Poly (Seed.Wire N) :=
  lit (.source j i) ++ sum (((blockAt S j).transfer i).map (prevAt (fun _ => []) 0 S.blocks j))

/-- The label polynomial on the explicit names. -/
def fA (j : ℕ) (i : Seed.Coord N) : Poly (Glob S) := liftPoly S (labelPoly S j i)

theorem eval_fA (j : ℕ) (i : Seed.Coord N) (y : Glob S → Bool) :
    eval (fA S j i) y = Seed.correctedLabel (blockAt S j) j (seedVal S y)
      (prevAt (fun _ => []) 0 S.blocks j) i := by
  rw [fA, eval_liftPoly]
  simp [labelPoly, Seed.correctedLabel, eval_add, eval_lit, Junction.eval_sum, List.map_map,
    Function.comp_def]

theorem atTargets_self (j : ℕ) (raw : Seed.Wire N → Bool) :
    Seed.atTargets j raw (fun i => raw (.write j i)) = raw := by
  funext w
  cases w with
  | write k i =>
    simp only [Seed.atTargets]
    split
    · subst_vars; rfl
    · rfl
  | _ => rfl

theorem phase_and_xor (a d t : Bool) :
    Slots.phase (a && xor d t) = Slots.phase (a && t) * Slots.phase (a && d) := by
  cases a <;> cases d <;> cases t <;> simp [Slots.phase]

/-- `D_{j+1}` is the label write times the gadget switches
`(-1)^{a_{(q,X)} G_sw,q}` of the rotated qubits. -/
theorem bank_split (j : Fin (S.tDepth + 1)) (y : Glob S → Bool) :
    Slots.phase (eval (bankPoly S j) (seedVal S y)) =
      (∏ i, Slots.phase (eval (fA S j i) y && y (gWrite S j i))) *
        ∏ r : Rot S j, Slots.phase (eval (fA S j (r.1, .X)) y &&
          eval (gsw (vG S (site S r))) y) := by
  classical
  have h := Seed.bank_phase (blockAt S j) j (prevAt (fun _ => []) 0 S.blocks j)
    (bank_independent S j) (seedVal S y) (fun i => seedVal S y (.write j i))
  rw [atTargets_self] at h
  rw [bankPoly, h]
  simp only [phase_and_xor, Finset.prod_mul_distrib, ← eval_fA, seedVal_write]
  congr 1
  rw [Fintype.prod_prod_type]
  have hax : ∀ q : Fin N, (∏ ax : Seed.Axis, Slots.phase (eval (fA S j (q, ax)) y &&
      Seed.difference (blockAt S j) j (seedVal S y) (q, ax))) =
      if h : rot S j q ≠ .identity then
        Slots.phase (eval (fA S j (q, .X)) y && eval (gsw (vG S (site S ⟨q, h⟩))) y) else 1 := by
    intro q
    have hu : (Finset.univ : Finset Seed.Axis) = {.X, .Z} := by
      ext a; cases a <;> simp
    rw [hu, Finset.prod_insert (by simp), Finset.prod_singleton]
    have dZ : Seed.difference (blockAt S j) j (seedVal S y) (q, .Z) = false := by
      simp [Seed.difference]
    have dX : Seed.difference (blockAt S j) j (seedVal S y) (q, .X) =
        if rot S j q ≠ .identity then eval (Seed.switchPhase j q) (seedVal S y) else false := by
      simp only [Seed.difference, blockAt_rotation, true_and, Seed.switchPhase_eval]
    rw [dZ, dX, Bool.and_false]
    by_cases hr : rot S j q ≠ .identity
    · rw [if_pos hr, dif_pos hr]
      have hs := switch_paper S (site S ⟨q, hr⟩) y
      simp only [site_fst, site_snd] at hs
      rw [hs]
      simp [Slots.phase]
    · rw [if_neg hr, dif_neg hr]
      simp [Slots.phase]
  simp only [hax]
  rw [Finset.prod_dite, Finset.prod_const_one, mul_one]
  refine Finset.prod_bij (fun x _ => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : Rot S j))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    have h2 := congrArg (fun r : Rot S j => r.1) h
    exact Subtype.ext h2
  · intro r _
    exact ⟨⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩, Finset.mem_univ _, rfl⟩

end DepthReduction.Manuscript.Relay

end
