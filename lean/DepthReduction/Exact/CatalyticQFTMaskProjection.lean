module

public import DepthReduction.Exact.CatalyticQFTCRTQuotient
public import DepthReduction.Exact.CatalyticQFTMaskContraction
public import DepthReduction.Spectator

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis

noncomputable section

theorem mask_wordResidue_injective (n : ℕ) :
    Function.Injective (wordResidue (k := n)) := by
  intro u v eq
  apply BitVec.eq_of_toNat_eq
  have h := congrArg ZMod.val eq
  simpa [wordResidue,ZMod.val_natCast,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] using h

theorem mask_unit_iff_oddBit (n : ℕ) (u : BitVec (n+1)) :
    IsUnit (wordResidue u) ↔ u.getLsbD 0 = true := by
  rw [wordResidue,ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff (by omega),
    Nat.coprime_two_right,Nat.odd_iff]
  change u.toNat % 2 = 1 ↔ u.toNat.testBit 0 = true
  simp [Nat.testBit_eq_decide_div_mod_eq]

def maskAcceptsWords (n : ℕ) (x : QuotientInput n → Bool) (z : Fin n → Bool) : Prop :=
  ∃ b : (ZMod (2^n))ˣ, wordResidue (wordValue (x ∘ Sum.inl)) = (b : ZMod (2^n)) ∧
    wordResidue (wordValue (x ∘ Sum.inr)) = (b : ZMod (2^n))*wordResidue (wordValue z)

local instance (n : ℕ) (x : QuotientInput n → Bool) (z : Fin n → Bool) :
    Decidable (maskAcceptsWords n x z) := Classical.propDecidable _

/-- The computational zero target selects exactly the wanted unit
transcript pairs. This uses the physical guarded quotient's specification,
including the rejection flag. -/
theorem mask_quotient_zero_iff (k : ℕ) (x : QuotientInput (k+1) → Bool) (z : Fin (k+1) → Bool) :
    writeMove (guardedMaskQuotient (k+1))
      (Sum.elim x (fun _ => false)) = Sum.elim x (Sum.elim z (fun _ : Unit => false)) ↔
      maskAcceptsWords (k+1) x z := by
  let n := k+1
  let b := wordValue (x ∘ Sum.inl)
  let c := wordValue (x ∘ Sum.inr)
  let v := guardedMaskQuotient n x
  have row : writeMove (guardedMaskQuotient n) (Sum.elim x (fun _ => false)) = Sum.elim x v := by
    funext j
    rcases j with j|j
    · rfl
    · have h : (Sum.elim x (fun _ : QuotientOutput n => false) ∘ Sum.inl) = x := rfl
      simp only [writeMove,Sum.elim_inr,h,Bool.false_xor]
      rfl
  change _ ↔ maskAcceptsWords n x z
  rw [row]
  constructor
  · intro h
    have flag : v (.inr ()) = false := congrFun h (.inr (.inr ()))
    have bits : v ∘ Sum.inl = z := funext fun j => congrFun h (.inr (.inl j))
    have odd : b.getLsbD 0 = true := by
      by_contra hn
      have even := guardedMaskQuotient_even n x (Bool.eq_false_of_not_eq_true hn)
      exact Bool.false_ne_true (flag.symm.trans even.1)
    have ⟨u,eu⟩ := (mask_unit_iff_oddBit k b).mpr odd
    refine ⟨u,eu.symm,?_⟩
    rw [eu]
    exact ((guardedMaskQuotient_odd n x odd).2 _).mp (by rw [bits])
  · rintro ⟨u,eu,hu⟩
    have odd : b.getLsbD 0 = true := (mask_unit_iff_oddBit k b).mp ⟨u,eu.symm⟩
    have accept := guardedMaskQuotient_odd n x odd
    have residue : wordResidue (wordValue (v ∘ Sum.inl)) = wordResidue (wordValue z) := by
      apply (accept.2 _).mpr
      rw [eu]
      exact hu
    have bits : v ∘ Sum.inl = z := (wordEquiv n).symm.injective (mask_wordResidue_injective n residue)
    funext j
    rcases j with j|(j|⟨⟩)
    · rfl
    · exact congrFun bits j
    · exact accept.1

theorem maskQuotient_involutive (n : ℕ) : Function.Involutive (writeMove (guardedMaskQuotient n)) := by
  intro x
  funext j
  rcases j with j|j
  · rfl
  · change xor (xor (x (.inr j)) (guardedMaskQuotient n (x ∘ Sum.inl) j))
      (guardedMaskQuotient n (x ∘ Sum.inl) j) = _
    cases x (.inr j) <;> cases guardedMaskQuotient n (x ∘ Sum.inl) j <;> rfl

/-- The placed quotient supplies the acceptance projector in both
directions. The amplitude is exactly one on accepted basis columns. -/
theorem native_mask_quotient_projection :
    ∃ (D : ℕ) (work : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth work ∧
      ∀ k, ∃ (R : Paper.Composition.Register)
        (p : Program ((QuotientInput (k+1) ⊕ QuotientOutput (k+1)) ⊕ R.Wire)),
        depth p ≤ D ∧ Fintype.card R.Wire ≤ work (k+1) ∧
        ∀ (ψ : Ket (QuotientInput (k+1))) x z,
          let input := cleanInput (A := R.Wire)
            (tensor ψ (NativeBank.basis (Sum.elim z (fun _ : Unit => false))))
          let output := Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R.Wire => false)
          let a := if maskAcceptsWords (k+1) x z then ψ x else 0
          run p input output = a ∧ run (Inverse.compact p) input output = a := by
  classical
  obtain ⟨D,w,poly,H⟩ := mask_quotient_clean
  refine ⟨D,w,poly,fun k => ?_⟩
  obtain ⟨R,p,d,s,act⟩ := H k
  have undo (ψ : Ket (QuotientInput (k+1) ⊕ QuotientOutput (k+1))) :
      run (Inverse.compact p) (cleanInput ψ) =
        cleanInput (ψ ∘ writeMove (guardedMaskQuotient (k+1))) := by
    let f := writeMove (guardedMaskQuotient (k+1))
    have hi : ψ ∘ f ∘ f = ψ := by
      funext x
      exact congrArg ψ (maskQuotient_involutive (k+1) x)
    have u := act (ψ ∘ f)
    change run p (cleanInput (ψ ∘ f)) = cleanInput (ψ ∘ f ∘ f) at u
    rw [hi] at u
    rw [← u,Inverse.compact_cancel]
  refine ⟨R,p,d,s,fun ψ x z => ?_⟩
  dsimp only
  rw [act,undo]
  have term :
      cleanInput
          ((tensor ψ (NativeBank.basis (Sum.elim z (fun _ : Unit => false)))) ∘
            writeMove (guardedMaskQuotient (k+1)))
          (Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R.Wire => false)) =
        if maskAcceptsWords (k+1) x z then ψ x else 0 := by
    let y := writeMove (guardedMaskQuotient (k+1)) (Sum.elim x (fun _ => false))
    have left : y ∘ Sum.inl = x := rfl
    have right : (y ∘ Sum.inr = Sum.elim z (fun _ : Unit => false)) ↔ maskAcceptsWords (k+1) x z := by
      rw [← mask_quotient_zero_iff]
      constructor
      · intro h
        funext i
        cases i with
        | inl i => exact congrFun left i
        | inr i => exact congrFun h i
      · intro h
        exact congrArg (fun w => w ∘ Sum.inr) h
    change (if ∀ a : R.Wire, (fun _ : R.Wire => false) a = false then
      ψ (y ∘ Sum.inl) * NativeBank.basis (Sum.elim z (fun _ : Unit => false)) (y ∘ Sum.inr)
      else 0) = _
    simp [left,right,NativeBank.basis,mul_ite]

  exact ⟨term,term⟩


/-- Place the quotient between a native computation and its compact
inverse. Projecting the quotient target to zero after the inverse
is exactly the diagonal accept operation on the intermediate ket.
The computation can include both estimators and arbitrary spectators. -/
theorem native_mask_accept_sandwich :
    ∃ (D : ℕ) (work : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth work ∧
      ∀ k {W : Type} [Fintype W] [DecidableEq W]
        (ports : QuotientInput (k+1) ↪ W) (p : Program W),
      ∃ (R : Paper.Composition.Register) (q : Program ((W ⊕ QuotientOutput (k+1)) ⊕ R.Wire)),
        depth q ≤ 5*depth p+D ∧ Fintype.card R.Wire ≤ work (k+1) ∧
        ∀ (ψ : Ket W) (z : Fin (k+1) → Bool) (x : W → Bool),
          let input := cleanInput (A := R.Wire)
            (tensor ψ (NativeBank.basis (Sum.elim z (fun _ : Unit => false))))
          let output := Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R.Wire => false)
          run q input output =
            run (Inverse.compact p)
              (fun y => if maskAcceptsWords (k+1) (y ∘ ports) z then run p ψ y else 0) x := by
  obtain ⟨D,w,poly,H⟩ := mask_quotient_clean
  refine ⟨D,w,poly,fun k {W} _ _ ports p => ?_⟩
  let O := QuotientOutput (k+1)
  obtain ⟨R,g,d,wg,act⟩ := H k
  let j := Function.Embedding.sumMap ports (Function.Embedding.refl O)
  obtain ⟨g',G,dg,onG,offG,action⟩ :=
    Manuscript.Classical.place_phased j g (writeMove (guardedMaskQuotient (k+1))) 1
      (fun ψ => by simpa only [one_smul] using act ψ)
  let pre := parallel (parallel p ([] : Program O)) ([] : Program R.Wire)
  let post := parallel (parallel (Inverse.compact p) ([] : Program O)) ([] : Program R.Wire)
  let q := pre ++ g' ++ post
  have padding (p₁ : Program W) :
      depth (parallel (parallel p₁ ([] : Program O)) ([] : Program R.Wire)) = depth p₁ := by
    exact (parallel_depth _ _).trans ((max_zero _).trans ((parallel_depth _ _).trans (max_zero _)))
  refine ⟨R,q,?_,wg,fun ψ z x => ?_⟩
  · have total : depth q = depth pre + depth g' + depth post := by simp [q,depth,Nat.add_assoc]
    have ep : depth pre = depth p := padding p
    have eq : depth post = depth (Inverse.compact p) := padding (Inverse.compact p)
    have inv := Inverse.compact_depth_le p
    rw [total,ep,eq,dg]
    omega
  · dsimp only [q,pre]
    rw [run_append,run_append,logical_action,parallel_run,run_nil,action,one_smul]
    let φ := tensor (run p ψ) (NativeBank.basis (Sum.elim z (fun _ : Unit => false)))
    let t := cleanInput (A := R.Wire) (φ ∘ G)
    let inv := Inverse.compact p
    change Spectator.slice (run post t) (fun _ : R.Wire => false) (Sum.elim x (fun _ : O => false)) = _
    rw [show Spectator.slice (run post t) (fun _ : R.Wire => false) =
        run (parallel inv ([] : Program O)) (Spectator.slice t (fun _ : R.Wire => false)) from
        Spectator.parallel_slice _ _ _]
    change Spectator.slice (run (parallel inv ([] : Program O))
      (Spectator.slice t (fun _ : R.Wire => false))) (fun _ : O => false) x = _
    rw [Spectator.parallel_slice]
    congr 1
    funext y
    let u : W ⊕ O → Bool := Sum.elim y (fun _ => false)
    have left : G u ∘ Sum.inl = y := by
      funext i
      by_cases h : i ∈ Set.range ports
      · obtain ⟨i,rfl⟩ := h
        exact congrFun (onG u) (.inl i)
      · exact offG u _ (by
          rintro ⟨l|l,e⟩
          · exact h ⟨l,Sum.inl.inj e⟩
          · cases e)
    have right : (G u ∘ Sum.inr = Sum.elim z (fun _ : Unit => false)) ↔
        maskAcceptsWords (k+1) (y ∘ ports) z := by
      rw [← mask_quotient_zero_iff]
      have word : G u ∘ j =
          writeMove (guardedMaskQuotient (k+1)) (Sum.elim (y ∘ ports) (fun _ : O => false)) :=
        onG u
      rw [← word]
      constructor
      · intro h
        funext i
        cases i with
        | inl i => exact congrFun left (ports i)
        | inr i => exact congrFun h i
      · intro h
        funext i
        exact congrFun h (.inr i)
    have e : Sum.elim (Sum.elim y (fun _ : O => false)) (fun _ : R.Wire => false) ∘ Sum.inl = u := rfl
    simp [Spectator.slice,t,cleanInput,e,Function.comp_apply,φ,tensor,left,NativeBank.basis,right,mul_ite]


open scoped InnerProductSpace
open ObliviousAA (RegisterKet)

/-- On a coherent input, the postselected native sandwich returns the
accepted output mass in the overlap with its original input. -/
theorem native_mask_accept_overlap :
    ∃ (D : ℕ) (work : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth work ∧
      ∀ k {W : Type} [Fintype W] [DecidableEq W]
        (ports : QuotientInput (k+1) ↪ W) (p : Program W),
      ∃ (R : Paper.Composition.Register) (q : Program ((W ⊕ QuotientOutput (k+1)) ⊕ R.Wire)),
        depth q ≤ 5*depth p+D ∧ Fintype.card R.Wire ≤ work (k+1) ∧
        ∀ (ψ : RegisterKet W) (z : Fin (k+1) → Bool),
          let input := cleanInput (A := R.Wire)
            (tensor ψ.ofLp (NativeBank.basis (Sum.elim z (fun _ : Unit => false))))
          let result : RegisterKet W := WithLp.toLp 2 (fun x =>
            run q input (Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R.Wire => false)))
          ⟪ψ,result⟫_ℂ = ↑(∑ y : W → Bool,
            if maskAcceptsWords (k+1) (y ∘ ports) z then ‖run p ψ.ofLp y‖^2 else 0) := by
  obtain ⟨D,w,poly,H⟩ := native_mask_accept_sandwich
  refine ⟨D,w,poly,fun k {W} _ _ ports p => ?_⟩
  obtain ⟨R,q,d,mem,act⟩ := H k ports p
  refine ⟨R,q,d,mem,fun ψ z => ?_⟩
  let input := cleanInput (A := R.Wire)
    (tensor ψ.ofLp (NativeBank.basis (Sum.elim z (fun _ : Unit => false))))
  let accept (y : W → Bool) := maskAcceptsWords (k+1) (y ∘ ports) z
  let projected : RegisterKet W := WithLp.toLp 2
    (fun y => if accept y then Manuscript.nativeIsometry p ψ y else 0)
  have out : (WithLp.toLp 2 (fun x =>
      run q input (Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R.Wire => false))) : RegisterKet W) =
        Manuscript.nativeIsometry (Inverse.compact p) projected := by
    ext x
    change run q input _ = _
    rw [act ψ.ofLp z x,Manuscript.nativeIsometry_apply]
    have eq : projected.ofLp = fun y => if accept y then run p ψ.ofLp y else 0 := by
      funext y
      change (if accept y then Manuscript.nativeIsometry p ψ y else 0) = _
      rw [Manuscript.nativeIsometry_apply]
    rw [eq]
  change ⟪ψ,(WithLp.toLp 2 (fun x =>
    run q input (Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R.Wire => false))) : RegisterKet W)⟫_ℂ = _
  rw [out]
  simpa only [projected,accept,Manuscript.nativeIsometry_apply] using mask_native_projected_overlap p ψ accept

end

end DepthReduction.Exact.CatalyticQFT
