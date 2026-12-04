module

public import DepthReduction.Exact.SelectContinuous

/-! # Exact continuous linear-combination block encoding -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank SmallRegister
open SmallRegister.IntervalSelect (dispatch)
open Paper.Composition (Register)
open ObliviousAA (RegisterKet)
open scoped InnerProductSpace

noncomputable section

variable {V A R : Type} [Fintype V] [Fintype A] [Fintype R]
  [DecidableEq V] [DecidableEq A] [DecidableEq R]

/-- Conjugate of the prepared column, for any checked ambient inverse. -/
theorem continuous_inverse_zero_row (p r : CProgram A) (po : NativePhase p)
    (cancel : ∀ ψ, crun r (crun p ψ) = ψ) (φ : Ket A) :
    crun r φ (fun _ => false) =
      ∑ a : A → Bool, star (crun p (basis (fun _ => false)) a) * φ a := by
  let e : RegisterKet A := WithLp.toLp 2 (basis (fun _ => false))
  let v : RegisterKet A := WithLp.toLp 2 (crun r φ)
  let U := continuousUnitary p po
  have recovered : crun p (crun r φ) = φ := by
    obtain ⟨w,hw⟩ := U.surjective (WithLp.toLp 2 φ)
    have hw' : crun p w.ofLp = φ := by
      simpa only [U,continuousUnitary_apply,WithLp.ofLp_toLp] using congrArg WithLp.ofLp hw
    rw [← hw',cancel]
  have h := (U.inner_map_map e v).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at h
  have h' : (∑ a, crun r φ a * star (basis (fun _ : A => false) a)) =
      ∑ a, φ a * star (crun p (basis (fun _ : A => false)) a) := by
    change (∑ a, v.ofLp a * star (e.ofLp a)) = ∑ a, (U v).ofLp a * star ((U e).ofLp a) at h
    simpa only [U,e,v,continuousUnitary_apply,WithLp.ofLp_toLp,recovered] using h
  calc
    _ = ∑ a : A → Bool, crun r φ a * star (basis (fun _ : A => false) a) := by
      simp [basis,mul_ite]
    _ = _ := h'.trans (Finset.sum_congr rfl (fun _ _ => mul_comm ..))

def addressSplit (V A R : Type) : A ⊕ (V ⊕ R) ≃ (V ⊕ A) ⊕ R :=
  (Equiv.sumAssoc A V R).symm.trans (Equiv.sumCongr (Equiv.sumComm A V) (Equiv.refl R))

/-- Prepare or unprepare the address, carrying through both data and
the old SELECT workspace on arbitrary joint inputs. -/
def liftAddress (p : CProgram A) : CProgram ((V ⊕ A) ⊕ R) :=
  cplace (Function.Embedding.inl.trans (addressSplit V A R).toEmbedding) p

omit [Fintype A] in
private theorem liftAddress_action (p : CProgram A) (po : NativePhase p)
    (ψ : Ket ((V ⊕ A) ⊕ R)) (x : V → Bool) (a : A → Bool) (r : R → Bool) :
    crun (liftAddress p) ψ (Sum.elim (Sum.elim x a) r) =
      crun p (fun a' => ψ (Sum.elim (Sum.elim x a') r)) a := by
  have coords (a' : A → Bool) : Sum.elim a' (Sum.elim x r) ∘ (addressSplit V A R).symm =
      Sum.elim (Sum.elim x a') r := by
    funext i
    rcases i with (i|i)|i <;> rfl
  unfold liftAddress
  simpa only [coords] using
    crun_place_slice_equiv p po (addressSplit V A R) ψ a (Sum.elim x r)

/-- Keep all old address and SELECT wires in this full unitary.
Only the block formula specializes their preparation and projection. -/
def continuousLCU (p : CProgram A) (s : CProgram ((V ⊕ A) ⊕ R)) (r : CProgram A) : CProgram (V ⊕ (A ⊕ R)) :=
  cplace (Equiv.sumAssoc V A R).toEmbedding (liftAddress p ++ s ++ liftAddress r)

/-- Exact block identity, allowing complex branch coefficients. -/
theorem continuous_lcu_block {m : ℕ} (p r : CProgram (Fin m)) (s : CProgram ((V ⊕ Fin m) ⊕ R))
    (po : NativePhase p) (ro : NativePhase r) (so : NativePhase s)
    (cancel : ∀ ψ, crun r (crun p ψ) = ψ)
    (branches : (Fin m → Bool) → Ket V →ₗ[ℂ] Ket V)
    (sel : ∀ ψ, crun s (cleanInput ψ) = cleanInput (dispatch branches ψ)) :
    let χ := crun p (basis (fun _ => false))
    NativePhase (continuousLCU p s r) ∧
    cdepth (continuousLCU p s r) = cdepth p+cdepth s+cdepth r ∧
    ∀ ψ : Ket V, FreshBlocks.block (crun (continuousLCU p s r)) ψ =
      ∑ a : Fin m → Bool, (star (χ a)*χ a) • branches a ψ := by
  let χ := crun p (basis (fun _ => false))
  let e := Equiv.sumAssoc V (Fin m) R
  have ho : NativePhase (liftAddress p ++ s ++ liftAddress r) :=
    nativePhase_append (nativePhase_append (nativePhase_place _ po) so) (nativePhase_place _ ro)
  refine ⟨nativePhase_place _ ho,?_,fun ψ => ?_⟩
  · unfold continuousLCU liftAddress
    rw [cplace_depth]
    simp only [cdepth,cplace,List.length_append,List.length_map]
  have prep :
      crun (liftAddress p) (cleanInput (A := R) (cleanInput (A := Fin m) ψ)) =
        cleanInput (tensor ψ χ) := by
    funext y
    have eq : Sum.elim (Sum.elim (y ∘ Sum.inl ∘ Sum.inl) (y ∘ Sum.inl ∘ Sum.inr)) (y ∘ Sum.inr) = y := by
      funext i
      rcases i with (i|i)|i <;> rfl
    rw [← eq,liftAddress_action _ po]
    by_cases hr : ∀ i : R, y (.inr i) = false
    · have input (a : Fin m → Bool) :
          cleanInput (A := R) (cleanInput (A := Fin m) ψ)
            (Sum.elim (Sum.elim (y ∘ Sum.inl ∘ Sum.inl) a) (y ∘ Sum.inr)) =
            ψ (y ∘ Sum.inl ∘ Sum.inl) • basis (fun _ => false) a := by
        have ha : a = (fun _ => false) ↔ ∀ i, a i = false := funext_iff
        simp [cleanInput,Function.comp_def,hr,basis,ha,mul_ite]
      rw [show (fun a => cleanInput _ _) = ψ (y ∘ Sum.inl ∘ Sum.inl) • basis (fun _ : Fin m => false) from funext input]
      rw [← crunLinear_apply,map_smul,crunLinear_apply]
      simp [χ,cleanInput,tensor,Function.comp_def,hr,Pi.smul_apply,smul_eq_mul]
    · have input : (fun a : Fin m → Bool => cleanInput (A := R) (cleanInput (A := Fin m) ψ)
          (Sum.elim (Sum.elim (y ∘ Sum.inl ∘ Sum.inl) a) (y ∘ Sum.inr))) = 0 := by
        funext a
        simp [cleanInput,Function.comp_def,hr]
      rw [input,← crunLinear_apply,map_zero]
      simp [cleanInput,Function.comp_def,hr]
  have slice (a : Fin m → Bool) : Spectator.slice (tensor ψ χ) a = χ a • ψ := by
    funext x
    simp [Spectator.slice,tensor,Pi.smul_apply,smul_eq_mul,mul_comm]
  funext x
  change crun (continuousLCU p s r) (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
  rw [← nested_input (A := Fin m) (B := R) ψ]
  unfold continuousLCU
  rw [crun_place_equiv _ _ ho,crun_append,crun_append,prep,sel]
  have coord : Sum.elim x (fun _ : Fin m ⊕ R => false) ∘ e =
      Sum.elim (Sum.elim x (fun _ : Fin m => false)) (fun _ : R => false) := by
    funext i
    rcases i with (i|i)|i <;> rfl
  change crun (liftAddress r) (cleanInput (dispatch branches (tensor ψ χ)))
    (Sum.elim x (fun _ : Fin m ⊕ R => false) ∘ e) = _
  rw [coord,liftAddress_action _ ro,continuous_inverse_zero_row p r po cancel]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  have hterm :
      cleanInput (A := R) (dispatch branches (tensor ψ χ)) (Sum.elim (Sum.elim x a) (fun _ => false)) =
        χ a * branches a ψ x := by
    have ea : Sum.elim x a ∘ Sum.inr = a := rfl
    have ex : Sum.elim x a ∘ Sum.inl = x := rfl
    rw [cleanInput]
    have chart : Sum.elim (Sum.elim x a) (fun _ : R => false) ∘ Sum.inl = Sum.elim x a := rfl
    simp [Sum.elim_inr,dispatch,chart,ea,ex,slice,Pi.smul_apply,smul_eq_mul]
  rw [hterm,mul_assoc]

open GeneralizedParallel

/-- Encode a scalar as a zero-port local unitary. It multiplies the
whole ket, including the empty data register case. -/
def scalarClock (z : ℂ) (hz : ‖z‖ = 1) : CLayer V :=
  ⟨[.local 0 ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ (AbsoluteCollapse.phaseIsometry z hz)],by simp⟩

omit [Fintype V] in
theorem scalarClock_action (z : ℂ) (hz : ‖z‖ = 1) (ψ : Ket V) :
    crun [scalarClock z hz] ψ = z • ψ := by
  funext x
  change z * ψ (overwrite (⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ : Fin 0 ↪ V)
    x (fun i => Fin.elim0 i)) = z * ψ x
  have eq (b : Fin 0 → Bool) : overwrite (⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ : Fin 0 ↪ V) x b = x := by
    funext i
    exact overwrite_off _ _ _ _ (fun ⟨j,_⟩ => Fin.elim0 j)
  rw [eq]

/-- Absorb the coefficient phase into its own arm before SELECT. -/
def phaseTagged (p : CProgram V) (α : ℂ) : CProgram V :=
  p ++ [scalarClock (Complex.exp (Complex.I*(Complex.arg α : ℂ))) (by simp [Complex.norm_exp])]

theorem phaseTagged_resources (p : CProgram V) (α : ℂ) (ok : Generalized p) :
    Generalized (phaseTagged p α) ∧ cdepth (phaseTagged p α) = cdepth p+1 := by
  refine ⟨fun l hl => ?_,by simp [phaseTagged,cdepth]⟩
  rcases List.mem_append.mp hl with h | h
  · exact ok _ h
  · obtain rfl := List.mem_singleton.mp h
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    simp [GeneralizedGate]

theorem phaseTagged_action (p : CProgram V) (α : ℂ) (ψ : Ket V) :
    crun (phaseTagged p α) ψ = Complex.exp (Complex.I*(Complex.arg α : ℂ)) • crun p ψ := by
  rw [phaseTagged,crun_append,scalarClock_action]

omit [Fintype V] [DecidableEq V] in
private theorem sum_padded {M N : ℕ} (h : M ≤ N) (f : Fin M → Ket V) :
    (∑ i : Fin N, if hi : i.val < M then f ⟨i.val,hi⟩ else 0) = ∑ i : Fin M, f i := by
  let f' (i : ℕ) := if hi : i < M then f ⟨i,hi⟩ else 0
  calc
    _ = ∑ i ∈ Finset.range N, f' i := Fin.sum_univ_eq_sum_range f' N
    _ = ∑ i ∈ Finset.range M, f' i := by
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro i hi hm
      have no : ¬ i < M := fun h => hm (Finset.mem_range.mpr h)
      simp [f',no]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp [f',i.isLt]

/-- Continuous Corollary 2.8(1), LCU part. Exact PREP is supplied with
the squared magnitudes of the desired address column and zero mass on
padding. The sum has the original complex coefficients. -/
theorem exact_lcu_generalized (d e : ℕ) :
    ∃ C E : ℕ, ∀ {I : Type} [DecidableEq I] [Fintype I]
      {M : ℕ} (p : Fin M → CProgram I) (α : Fin M → ℂ),
      0 < M → (∀ j, Generalized (p j)) → (∀ j, cdepth (p j) ≤ d) →
      let m := Nat.clog 2 M
      let norm₁ := ∑ j, ‖α j‖
      0 < norm₁ → ∀ prep : CProgram (Fin m), NativePhase prep → cdepth prep ≤ e →
      (∀ a : Fin m → Bool,
        let j := IntervalFlags.addressEquiv m a
        let χ := crun prep (basis (fun _ => false))
        star (χ a)*χ a =
          if hj : j.val < M then (↑(‖α ⟨j.val,hj⟩‖/norm₁) : ℂ) else 0) →
      ∃ (R : Register) (q : CProgram (I ⊕ (Fin m ⊕ R.Wire))),
        NativePhase q ∧ cdepth q ≤ 736+10*e ∧
        Fintype.card (I ⊕ (Fin m ⊕ R.Wire)) ≤ C*(Fintype.card I+M+4)^E ∧
        ∀ ψ, FreshBlocks.block (crun q) ψ = ∑ j, (α j / (norm₁ : ℂ)) • crun (p j) ψ := by
  obtain ⟨C,E,sel⟩ := exact_select_generalized_phase_one_736 (d+1)
  refine ⟨C,E,fun {I} _ _ {M} p α pos po dp _hs prep prepo dep weights => ?_⟩
  let m := Nat.clog 2 M
  let norm₁ : ℝ := ∑ j, ‖α j‖
  let arms (j : Fin M) := phaseTagged (p j) (α j)
  have ao (j : Fin M) : Generalized (arms j) := (phaseTagged_resources _ _ (po j)).1
  have ad (j : Fin M) : cdepth (arms j) ≤ d+1 := by
    rw [(phaseTagged_resources _ _ (po j)).2]
    exact Nat.add_le_add_right (dp j) 1
  obtain ⟨R,s,so,sd,_,sw,sa⟩ := sel arms pos ao ad
  obtain ⟨u,uo,ud,ua⟩ := PhaseHoist.separate prep prepo
  obtain ⟨v,vo,vd,va⟩ := inverse_separated u uo
  let B (a : Fin m → Bool) := crunLinear (padContinuous arms (IntervalFlags.addressEquiv m a))
  obtain ⟨qo,qd,qa⟩ := continuous_lcu_block u v s (separated_nativePhase uo)
    (separated_nativePhase vo) so va B sa
  refine ⟨R,continuousLCU u s v,qo,?_,?_,fun ψ => ?_⟩
  · have udp := ud.trans (Nat.mul_le_mul_left _ dep)
    omega
  · rw [← Fintype.card_congr (Equiv.sumAssoc I (Fin m) R.Wire)]
    exact sw
  rw [qa ψ]
  let term (j : Fin (2^m)) := if hj : j.val < M then
    (α ⟨j.val,hj⟩ / (norm₁ : ℂ)) • crun (p ⟨j.val,hj⟩) ψ else 0
  calc
    _ = ∑ a : Fin m → Bool, term (IntervalFlags.addressEquiv m a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [ua,weights a]
      simp only [B,term,crunLinear_apply,padContinuous]
      split
      · simp only [arms]
        rw [phaseTagged_action,smul_smul,Complex.ofReal_div,div_mul_eq_mul_div,
          mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]
      · exact zero_smul _ _
    _ = ∑ j, term j := Equiv.sum_comp (IntervalFlags.addressEquiv m) term
    _ = _ := sum_padded (Nat.le_pow_clog (by decide : 1 < 2) M)
      (fun j => (α j / (norm₁ : ℂ)) • crun (p j) ψ)

end
end DepthReduction.Exact.Select
