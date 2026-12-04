module

public import DepthReduction.Manuscript.MergePassAuxF

/-! # Tools for one stage of the merge pass

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:count` invariant (a), `lem:general-merge`, `lem:pass-compose`(d)
`merge_branches`, step 3 = `inv_step` of `Manuscript.MergePassAux3`).

* `copy_collapse` (`lem:count` invariant (a), `Kernels.encode_branch` in
  amplitude form): Hadamards on the heads and copies of encoded record wires
  (`E_p = H^{⊗p} R_p H` on `|y⟩|0⟩^{p-1}`, amplitude `2^{-(p-1)/2}[parity = y]`)
  give the indicator that every copy agrees with its head, times Hadamards on
  the heads alone of the unencoded state;
* `freeOn_mul`: an operator that never touches the wires `T` commutes with
  the multiplication by an amplitude reading only `T`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

/-! ## The parity sum of one encoded group -/

section Group

theorem ind_eq_phase (q p : Bool) :
    (if q = p then (1 : ℂ) else 0) = (1 + Slots.phase q * Slots.phase p) / 2 := by
  cases q <;> cases p <;> simp [Slots.phase]

theorem phase_parity_finRange {n : ℕ} (u : Fin n → Bool) :
    Slots.phase (Junction.parity ((List.finRange n).map u)) = ∏ i, Slots.phase (u i) := by
  rw [Fin.prod_univ_def, Junction.parity, List.foldr_map, phase_foldr_xor']

theorem sum_phase_and (b : Bool) : ∑ t : Bool, Slots.phase (b && t) = if b then 0 else 2 := by
  cases b <;> simp [Slots.phase]

theorem sum_phase_and' (b : Bool) :
    ∑ t : Bool, Slots.phase t * Slots.phase (b && t) = if b then 2 else 0 := by
  cases b <;> simp [Slots.phase]; norm_num

theorem prod_ite_two {n : ℕ} (f : Fin n → Bool) (v : Bool) :
    (∏ i, (if f i = v then (0 : ℂ) else 2)) = if ∀ i, f i ≠ v then 2 ^ n else 0 := by
  split_ifs with h
  · rw [Finset.prod_congr rfl fun i _ => ite_eq_right (h i)]; simp
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_left hi)

/-- **The parity sum of one encoded group** of `k+1` wires: summing the
Hadamard kernel over the words of parity `p` gives `2^k` times the indicator
that all wires agree, with the sign of the head. -/
theorem grp_sum (k : ℕ) (zz : Fin (k + 1) → Bool) (p : Bool) :
    ∑ u : Fin (k + 1) → Bool, (if Junction.parity ((List.finRange (k + 1)).map u) = p then (1 : ℂ) else 0) *
        ∏ i, Slots.phase (zz i && u i) =
      2 ^ k * ((∏ i, if zz i = zz 0 then (1 : ℂ) else 0) * Slots.phase (zz 0 && p)) := by
  have e1 : ∀ u : Fin (k + 1) → Bool,
      (if Junction.parity ((List.finRange (k + 1)).map u) = p then (1 : ℂ) else 0) *
          ∏ i, Slots.phase (zz i && u i) =
        (1 / 2) * ∏ i, Slots.phase (zz i && u i) +
          (Slots.phase p / 2) * ∏ i, (Slots.phase (u i) * Slots.phase (zz i && u i)) := by
    intro u
    rw [ind_eq_phase, phase_parity_finRange, Finset.prod_mul_distrib]
    ring
  simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i t => Slots.phase (zz i && t)),
    ← Fintype.prod_sum (fun i t => Slots.phase t * Slots.phase (zz i && t))]
  simp only [sum_phase_and, sum_phase_and']
  have h1 : (∏ i, (if zz i = true then (0 : ℂ) else 2)) = if ∀ i, zz i ≠ true then 2 ^ (k + 1) else 0 :=
    prod_ite_two zz true
  have h2 : (∏ i, (if zz i = true then (2 : ℂ) else 0)) = if ∀ i, zz i ≠ false then 2 ^ (k + 1) else 0 := by
    rw [← prod_ite_two zz false]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases zz i <;> simp
  rw [h1, h2]
  cases h0 : zz 0
  · have hne : ¬ ∀ i, zz i ≠ false := fun h => h 0 h0
    rw [ite_eq_right hne]
    by_cases hall : ∀ i, zz i ≠ true
    · rw [ite_eq_left hall, Finset.prod_congr rfl fun i _ => ite_eq_left (by simpa using hall i)]
      simp [Slots.phase, pow_succ]
      ring
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (by rw [hi]; simp))]
      simp
  · have hne : ¬ ∀ i, zz i ≠ true := fun h => h 0 h0
    rw [ite_eq_right hne]
    by_cases hall : ∀ i, zz i ≠ false
    · rw [ite_eq_left hall, Finset.prod_congr rfl fun i _ => ite_eq_left (by simpa using hall i)]
      cases p <;> simp [Slots.phase, pow_succ] <;> ring
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (by rw [hi]; simp))]
      simp

end Group

/-! ## Hadamards on encoded groups -/

section Collapse

variable {W G : Type*} [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G] (k : G → ℕ)
  (e : (Σ g, Fin (k g + 1)) → W)

/-- The parity of the group `g` (its head `e ⟨g, 0⟩` and copies `e ⟨g, i+1⟩`). -/
def grpPar (z : W → Bool) (g : G) : Bool :=
  Junction.parity ((List.finRange (k g + 1)).map fun i => z (e ⟨g, i⟩))

/-- The parities of the groups of a word of the family. -/
def grpParV (v : (Σ g, Fin (k g + 1)) → Bool) (g : G) : Bool :=
  Junction.parity ((List.finRange (k g + 1)).map fun i => v ⟨g, i⟩)

theorem scale_pow_two (k : ℕ) : Slots.scale ^ (2 * k + 1) * 2 ^ k = Slots.scale := by
  rw [pow_succ, pow_mul, sq, Slots.scale_sq, mul_right_comm, ← mul_pow]
  norm_num

/-- **Copy collapse** (`lem:count` invariant (a), `Kernels.encode_branch` in
amplitude form). Hadamards on every head and copy of the encoded groups,
applied to `2^{-Σ k_g/2} Ψ(heads := parities)` (`Ψ` reading no copy), give
the indicator that every copy agrees with its head times Hadamards on the
heads alone applied to `Ψ`. -/
theorem copy_collapse (he : Function.Injective e) (s : W → Bool) (hs : ∀ w, s w = true ↔ ∃ x, e x = w)
    (sH : W → Bool) (hsH : ∀ w, sH w = true ↔ ∃ g, e ⟨g, 0⟩ = w) (Ψ : Ket W)
    (hΨ : ∀ z z', (∀ w, (∀ (g : G) (i : Fin (k g)), e ⟨g, i.succ⟩ ≠ w) → z w = z' w) → Ψ z = Ψ z')
    (z : W → Bool) :
    run [boundary s] (fun y => Slots.scale ^ (∑ g, k g) *
        Ψ (mergeE (fun g => e ⟨g, 0⟩) y (grpPar k e y))) z =
      (∏ g, ∏ i : Fin (k g + 1), if z (e ⟨g, i⟩) = z (e ⟨g, 0⟩) then (1 : ℂ) else 0) *
        run [boundary sH] Ψ z := by
  set hd : G → W := fun g => e ⟨g, 0⟩ with hhd
  have hdi : Function.Injective hd := fun g g' h => by
    have := he h
    simp only [Sigma.mk.injEq] at this
    exact this.1
  rw [boundary_sweep, boundary_sweep]
  simp only
  rw [sum_hKernel_fam he s (fun w h => (hs w).mp h), sum_hKernel_fam hdi sH (fun w h => (hsH w).mp h)]
  -- the parities of a merged word
  have hP : ∀ v : (Σ g, Fin (k g + 1)) → Bool, grpPar k e (mergeE e z v) = grpParV k v := by
    intro v; funext g
    simp only [grpPar, grpParV, mergeE_e he]
  have hΨv : ∀ v : (Σ g, Fin (k g + 1)) → Bool,
      Ψ (mergeE hd (mergeE e z v) (grpPar k e (mergeE e z v))) =
        Ψ (mergeE hd z (grpPar k e (mergeE e z v))) := by
    intro v
    apply hΨ
    intro w hw
    by_cases hh : ∃ g, hd g = w
    · obtain ⟨g, rfl⟩ := hh
      rw [mergeE_e hdi, mergeE_e hdi]
    · push Not at hh
      rw [mergeE_out _ _ _ w hh, mergeE_out _ _ _ w hh]
      refine mergeE_out e z v w ?_
      rintro ⟨g, i⟩ e'
      cases i using Fin.cases with
      | zero => exact hh g e'
      | succ i => exact hw g i e'
  simp only [hΨv]
  simp only [hP]
  have hs' : ∀ x, s (e x) = true := fun x => (hs _).mpr ⟨x, rfl⟩
  have hsH' : ∀ g, sH (hd g) = true := fun g => (hsH _).mpr ⟨g, rfl⟩
  simp only [hs', hsH']
  -- insert the parity as a summation variable
  have hins : ∀ v : (Σ g, Fin (k g + 1)) → Bool,
      (∏ x, hFactor true (z (e x)) (v x)) * (Slots.scale ^ (∑ g, k g) * Ψ (mergeE hd z (grpParV k v))) =
        ∑ p : G → Bool, (if grpParV k v = p then (∏ x, hFactor true (z (e x)) (v x)) *
          Slots.scale ^ (∑ g, k g) else 0) * Ψ (mergeE hd z p) := by
    intro v
    rw [Finset.sum_eq_single (grpParV k v)]
    · rw [ite_eq_left rfl]; ring
    · intro p _ hp; rw [ite_eq_right (Ne.symm hp), zero_mul]
    · simp
  simp only [hins]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  -- the coefficient of one parity pattern factors over the groups
  have hsplit : ∀ v : (Σ g, Fin (k g + 1)) → Bool,
      (if grpParV k v = p then (∏ x, hFactor true (z (e x)) (v x)) * Slots.scale ^ (∑ g, k g) else 0) =
        ∏ g, ((if Junction.parity ((List.finRange (k g + 1)).map fun i => v ⟨g, i⟩) = p g then
          (1 : ℂ) else 0) * ((Slots.scale ^ (k g + 1) * Slots.scale ^ k g) *
            ∏ i, Slots.phase (z (e ⟨g, i⟩) && v ⟨g, i⟩))) := by
    intro v
    rw [Finset.prod_mul_distrib, Fintype.prod_boole]
    have e1 : (grpParV k v = p) ↔ ∀ g, Junction.parity ((List.finRange (k g + 1)).map fun i => v ⟨g, i⟩) = p g :=
      ⟨fun h g => by rw [← h]; rfl, fun h => funext h⟩
    by_cases hpv : grpParV k v = p
    · rw [ite_eq_left hpv, ite_eq_left (e1.mp hpv), one_mul, Fintype.prod_sigma, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp only [hFactor, ite_true, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    · rw [ite_eq_right hpv, ite_eq_right (fun h => hpv (e1.mpr h)), zero_mul]
  simp only [hsplit]
  rw [sum_sigma_prod (R := fun g => Fin (k g + 1))
    (fun g u => (if Junction.parity ((List.finRange (k g + 1)).map u) = p g then (1 : ℂ) else 0) *
      ((Slots.scale ^ (k g + 1) * Slots.scale ^ k g) * ∏ i, Slots.phase (z (e ⟨g, i⟩) && u i)))]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ => ?_
  have e2 : ∀ u : Fin (k g + 1) → Bool,
      (if Junction.parity ((List.finRange (k g + 1)).map u) = p g then (1 : ℂ) else 0) *
        ((Slots.scale ^ (k g + 1) * Slots.scale ^ k g) * ∏ i, Slots.phase (z (e ⟨g, i⟩) && u i)) =
      (Slots.scale ^ (k g + 1) * Slots.scale ^ k g) *
        ((if Junction.parity ((List.finRange (k g + 1)).map u) = p g then (1 : ℂ) else 0) *
          ∏ i, Slots.phase (z (e ⟨g, i⟩) && u i)) := fun u => by ring
  simp only [e2]
  rw [← Finset.mul_sum, grp_sum (k g) (fun i => z (e ⟨g, i⟩)) (p g)]
  simp only [hFactor, ite_true, hhd]
  have e3 : Slots.scale ^ (k g + 1) * Slots.scale ^ k g * 2 ^ k g = Slots.scale := by
    rw [← pow_add, show k g + 1 + k g = 2 * k g + 1 by ring, scale_pow_two]
  linear_combination ((∏ i : Fin (k g + 1), if z (e ⟨g, i⟩) = z (e ⟨g, 0⟩) then (1 : ℂ) else 0) *
    Slots.phase (z (e ⟨g, 0⟩) && p g)) * e3

end Collapse

/-! ## Operators that never touch a set of wires -/

section Free

theorem freeOn_mul {W : Type*} [DecidableEq W] {T : W → Bool} {O : Ket W → Ket W} (h : FreeOn T O)
    (A : (W → Bool) → ℂ) (hA : ∀ x x', (∀ w, T w = true → x w = x' w) → A x = A x') (ψ : Ket W) :
    O (fun x => A x * ψ x) = fun y => A y * O ψ y := by
  funext y
  rw [h.loc]
  have e : (fun x => A (mergeOn T y x) * ψ (mergeOn T y x)) = A y • fun x => ψ (mergeOn T y x) := by
    funext x
    rw [hA (mergeOn T y x) y fun w hw => by simp [mergeOn, hw]]
    rfl
  rw [e, h.smul, Pi.smul_apply, smul_eq_mul, ← h.loc]

end Free

/-! ## The pending resources of one stage -/

section Pend

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem pend_succ (J : Fin (nPairs c)) (z : Wl c V → Bool) :
    pend J.1 z = pairAmp J z * (∏ x : RetT c, if x.1.1 + 1 = J.1 then Slots.scale else 1) *
      pend (J.1 + 1) z := by
  unfold pend
  have e1 : ∀ K : Fin (nPairs c), (if J.1 ≤ K.1 then pairAmp K z else 1) =
      (if K = J then pairAmp K z else 1) * (if J.1 + 1 ≤ K.1 then pairAmp K z else 1) := by
    intro K
    by_cases hK : K = J
    · subst hK; simp
    · have : K.1 ≠ J.1 := fun e => hK (Fin.ext e)
      by_cases hl : J.1 ≤ K.1
      · rw [ite_eq_left hl, ite_eq_right hK, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right hl, ite_eq_right hK, ite_eq_right (by omega)]; ring
  have e2 : ∀ x : RetT c, (if J.1 ≤ x.1.1 + 1 then Slots.scale else 1) =
      (if x.1.1 + 1 = J.1 then Slots.scale else 1) * (if J.1 + 1 ≤ x.1.1 + 1 then Slots.scale else 1) := by
    intro x
    by_cases hx : x.1.1 + 1 = J.1
    · rw [ite_eq_left (by omega), ite_eq_left hx, ite_eq_right (by omega)]; ring
    · by_cases hl : J.1 ≤ x.1.1 + 1
      · rw [ite_eq_left hl, ite_eq_right hx, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right hl, ite_eq_right hx, ite_eq_right (by omega)]; ring
  simp only [e1, e2, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  ring

end Pend

/-! ## The steps of the old chain -/

section Logical

variable (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]

/-- An assignment of the old register, extended by `0` to all names. -/
def extOld (y : c.Register ⊕ V → Bool) : c.Name → Bool :=
  fun a => if h : a ∈ c.wires then y (.inl ⟨a, h⟩) else false

/-- The cut `Y_b` on the old register with spectators. -/
def cutL (b : ℕ) : c.Register ⊕ V → Bool
  | .inl a => c.cut b a.1
  | .inr _ => false

/-- **Step `i` of the old chain** on the old register: `H_{Y_{i+1}} D_{i+1}`. -/
def logOp (i : ℕ) (ψ : Ket (c.Register ⊕ V)) : Ket (c.Register ⊕ V) :=
  run [boundary (cutL c V (i + 1))]
    (fun y => Slots.phase (eval (bankAt c i) (extOld c V y)) * ψ y)

theorem execute_append' {W : Type} [DecidableEq W] (l₁ l₂ : List (Step W)) (ψ : Ket W) :
    execute (l₁ ++ l₂) ψ = execute l₂ (execute l₁ ψ) := List.foldl_append

theorem action_step (s : RoundState) (i : ℕ) (hi : i < s.steps.length) (ψ : Ket s.old.Wire) :
    action s.steps[i] ψ = logOp s.chain s.spectators.Wire i ψ := by
  have hi' : i < s.chain.banks.length := by simpa [RoundState.steps, ActiveChain.steps_length] using hi
  have e : s.steps[i] = retain s.spectators
      ⟨s.chain.restrictBank ⟨s.chain.banks[i], List.getElem_mem hi'⟩,
        boundary (fun a => s.chain.cut (i + 1) a.val)⟩ := by
    simp [RoundState.steps, ActiveChain.steps]
  rw [e]
  unfold action logOp
  have hb : NativeBank.action (retain s.spectators
      ⟨s.chain.restrictBank ⟨s.chain.banks[i], List.getElem_mem hi'⟩,
        boundary (fun a => s.chain.cut (i + 1) a.val)⟩).bank ψ =
      fun y => Slots.phase (eval (bankAt s.chain i) (extOld s.chain s.spectators.Wire y)) * ψ y := by
    funext y
    simp only [NativeBank.action, retain]
    congr 2
    have e1 := s.chain.restrict_eval ⟨s.chain.banks[i], List.getElem_mem hi'⟩
      (extOld s.chain s.spectators.Wire y)
    have e2 := eval_rename (Sum.inl (β := s.spectators.Wire))
      (s.chain.restrictBank ⟨s.chain.banks[i], List.getElem_mem hi'⟩) y
    have e3 : extOld s.chain s.spectators.Wire y ∘ Subtype.val = y ∘ Sum.inl := by
      funext a; simp [extOld, a.2]
    rw [e3] at e1
    have e4 : bankAt s.chain i = s.chain.banks[i] := by
      unfold bankAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    rw [e4]
    exact e2.trans e1
  rw [hb]
  apply run_H_list _ ((Finset.univ.filter fun a : s.chain.Register => s.chain.cut (i + 1) a.val).toList.map
    Sum.inl)
  · simp only [retain, parallelLayer, idle, Layer.rename, boundary, List.map_nil,
      List.append_nil, List.map_map]
    rfl
  · exact (Finset.nodup_toList _).map Sum.inl_injective
  · intro w
    rcases w with a | v
    · simp [cutL]
    · simp [cutL]

theorem logOp_of_ge (h : IsHD c) {i : ℕ} (hi : c.banks.length ≤ i) (ψ : Ket (c.Register ⊕ V)) :
    logOp c V i ψ = ψ := by
  unfold logOp
  rw [run_boundary_none]
  · funext y
    have : bankAt c i = [] := bankAt_of_le i hi
    simp [this, eval, Slots.phase]
  · intro w
    rcases w with a | v
    · cases e : c.cut (i + 1) a.1
      · exact e
      · have := (h.inRange _ _ e).2; omega
    · rfl

/-- **One more step of the old chain.** -/
theorem execute_take_succ (s : RoundState) (h : IsHD s.chain) (i : ℕ) (ψ : Ket s.old.Wire) :
    execute (s.steps.take (i + 1)) ψ =
      logOp s.chain s.spectators.Wire i (execute (s.steps.take i) ψ) := by
  rcases Nat.lt_or_ge i s.steps.length with hi | hi
  · rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, execute_append']
    exact action_step s i hi _
  · rw [List.take_of_length_le (by omega), List.take_of_length_le hi,
      logOp_of_ge _ _ h (by simpa [RoundState.steps, ActiveChain.steps_length] using hi)]

theorem logicalAt_succ (s : RoundState) (h : IsHD s.chain) (J : ℕ) (x : s.old.Wire → Bool) :
    logicalAt s (J + 1) x = logOp s.chain s.spectators.Wire (2 * J + 1)
      (logOp s.chain s.spectators.Wire (2 * J) (logicalAt s J x)) := by
  unfold logicalAt
  rw [show 2 * (J + 1) = 2 * J + 1 + 1 by ring, execute_take_succ s h, execute_take_succ s h]

end Logical

/-! ## Pulling kets back along an injective map of wires -/

section Pull

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The ket `ψ` on `A`, read on `B` through `L` (constant on the other wires). -/
def pull (L : A → B) (ψ : Ket A) : Ket B := fun y => ψ (y ∘ L)

/-- A frame on `A` pushed to `B` along `L` (identity off the image). -/
def pushF (L : A → B) (f : Frame A) : Frame B :=
  ⟨Function.extend L f.x fun _ => false, Function.extend L f.z fun _ => false⟩

theorem pushF_apply {L : A → B} (hL : Function.Injective L) (f : Frame A) (a : A) :
    (pushF L f).x (L a) = f.x a ∧ (pushF L f).z (L a) = f.z a :=
  ⟨hL.extend_apply f.x (fun _ => false) a, hL.extend_apply f.z (fun _ => false) a⟩

theorem pushF_out (L : A → B) (f : Frame A) {b : B} (hb : ∀ a, L a ≠ b) :
    (pushF L f).x b = false ∧ (pushF L f).z b = false :=
  ⟨Function.extend_apply' f.x (fun _ => false) b fun ⟨a, h⟩ => hb a h,
    Function.extend_apply' f.z (fun _ => false) b fun ⟨a, h⟩ => hb a h⟩

theorem prod_pushed {L : A → B} (hL : Function.Injective L) (g : B → ℂ) (hg : ∀ b, (∀ a, L a ≠ b) → g b = 1) :
    ∏ b, g b = ∏ a, g (L a) := by
  rw [← Finset.prod_image (s := Finset.univ) (fun a _ a' _ h => hL h)]
  refine (Finset.prod_subset (Finset.subset_univ _) fun b _ hb => hg b fun a e => hb ?_).symm
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, e⟩

/-- Frames commute with pulling back. -/
theorem pull_act {L : A → B} (hL : Function.Injective L) (f : Frame A) (ψ : Ket A) :
    pull L (f.act ψ) = (pushF L f).act (pull L ψ) := by
  funext y
  simp only [pull, Frame.act_apply]
  have e1 : xorShift (pushF L f).x y ∘ L = xorShift f.x (y ∘ L) := by
    funext a; simp [xorShift, (pushF_apply hL f a).1]
  rw [e1, phase_dot, phase_dot]
  congr 1
  rw [prod_pushed hL]
  · refine Finset.prod_congr rfl fun a _ => ?_
    simp [xorShift, (pushF_apply hL f a).1, (pushF_apply hL f a).2]
  · intro b hb
    simp [(pushF_out L f hb).2, Slots.phase]

/-- Hadamards on wires in the image commute with pulling back. -/
theorem pull_boundary {L : A → B} (hL : Function.Injective L) (s : B → Bool)
    (hs : ∀ b, s b = true → ∃ a, L a = b) (ψ : Ket A) :
    run [boundary s] (pull L ψ) = pull L (run [boundary (s ∘ L)] ψ) := by
  rw [boundary_sweep, boundary_sweep]
  funext y
  simp only [pull]
  rw [sum_hKernel_fam hL s hs]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : mergeE L y v ∘ L = v := funext fun a => mergeE_e hL y v a
  rw [e]
  rfl

end Pull

end

end DepthReduction.Manuscript.Merge
