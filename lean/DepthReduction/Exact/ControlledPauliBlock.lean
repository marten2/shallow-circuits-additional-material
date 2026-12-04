module

public import DepthReduction.Exact.OrdinarySelect

/-! # A controlled Pauli block with a phase-one inactive branch -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.ControlledPauliBlock

open Circuit IntervalSelect

noncomputable section

theorem address_snoc (n : ℕ) (a : Fin n → Bool) (b : Bool) :
    IntervalFlags.addressValue (n+1) (Fin.snoc a b) =
      IntervalFlags.addressValue n a + 2^n*b.toNat := by
  induction n with
  | zero =>
    simp [IntervalFlags.addressValue,Fin.snoc_zero]
  | succ n ih =>
    have tail : (fun i : Fin (n+1) => Fin.snoc (α := fun _ => Bool) a b i.succ) =
        Fin.snoc (α := fun _ => Bool) (fun i : Fin n => a i.succ) b := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change Fin.snoc (α := fun _ => Bool) a b (Fin.last (n+1)) = _
        rw [Fin.snoc_last,Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        exact Fin.snoc_castSucc (α := fun _ => Bool) b a j.succ
    change 2 * IntervalFlags.addressValue (n+1) (fun i => Fin.snoc (α := fun _ => Bool) a b i.succ) +
      (Fin.snoc (α := fun _ => Bool) a b 0).toNat = (2 * IntervalFlags.addressValue n (fun i => a i.succ) +
      (a 0).toNat) + 2^(n+1)*b.toNat
    rw [tail,Fin.snoc_apply_zero,ih,pow_succ]
    ring

def addressOrder (n : ℕ) : Fin (n+1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.lastCases (.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => Fin.last n) Fin.castSucc
  left_inv := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv := by
    rintro (i|i)
    · have h : i = 0 := Subsingleton.elim _ _
      subst i
      simp
    · simp

theorem addressOrder_word {n : ℕ} (a : Fin n → Bool) (c : Fin 1 → Bool) :
    Sum.elim c a ∘ addressOrder n = Fin.snoc a (c 0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [addressOrder]

def identityPauli (L : Type) : FlagDispatch.RealPauli L :=
  ⟨false,fun _ => false,fun _ => false⟩

theorem identityPauli_map {L : Type} [Fintype L] :
    OrdinarySelect.pauliMap (identityPauli L) = LinearMap.id := by
  apply LinearMap.ext
  intro ψ
  funext x
  have shift : (fun l => xor (x l) false) = x := by funext l; simp
  change Slots.phase (Bank.eval ((identityPauli L).signRow id) (fun l => xor (x l) false))
    * ψ (fun l => xor (x l) false) = ψ x
  rw [shift]
  simp [identityPauli,FlagDispatch.RealPauli.signRow,Bank.eval,Slots.phase]

def controlledMap {L : Type} (T : Ket L →ₗ[ℂ] Ket L) :
    Ket (L ⊕ Fin 1) →ₗ[ℂ] Ket (L ⊕ Fin 1) := by
  let f (ψ : Ket (L ⊕ Fin 1)) (x : L ⊕ Fin 1 → Bool) : ℂ :=
    if x (.inr 0) then T (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) else ψ x
  refine { toFun := f, map_add' := ?_, map_smul' := ?_ }
  · intro ψ φ
    funext x
    by_cases h : x (.inr 0)
    · change f (ψ + φ) x = f ψ x + f φ x
      simp only [f,h,ite_true]
      exact congrFun (T.map_add (Spectator.slice ψ (x ∘ Sum.inr))
        (Spectator.slice φ (x ∘ Sum.inr))) (x ∘ Sum.inl)
    · simp [f,h]
  · intro z ψ
    funext x
    by_cases h : x (.inr 0)
    · change f (z • ψ) x = z • f ψ x
      simp only [f,h,ite_true]
      exact congrFun (T.map_smul z (Spectator.slice ψ (x ∘ Sum.inr))) (x ∘ Sum.inl)
    · simp [f,h]

/-- Reclassify the highest address bit as a retained control and
project only the lower address. The inactive word acts exactly as identity. -/
theorem project_high_control {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (n : ℕ)
    (p : Program ((L ⊕ Fin (n+1)) ⊕ R))
    (full : (Fin (n+1) → Bool) → (Ket L →ₗ[ℂ] Ket L))
    (branches : (Fin n → Bool) → (Ket L →ₗ[ℂ] Ket L))
    (pe : ∀ ψ, run p (cleanInput ψ) = cleanInput (dispatch full ψ))
    (high : ∀ w b, full (Fin.snoc w b) = if b then branches w else LinearMap.id) :
    ∃ r : Program ((L ⊕ Fin 1) ⊕ (Fin n ⊕ R)), depth r = depth p + 2 ∧
      ∀ ψ x, FreshBlocks.block (run r) ψ x =
        if x (.inr 0) then ((2 : ℂ)^n)⁻¹ * ∑ w : Fin n → Bool,
          branches w (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
        else ψ x := by
  let reg := (Equiv.sumCongr (Equiv.refl L) (addressOrder n)).trans (Equiv.sumAssoc L (Fin 1) (Fin n)).symm
  let e := Equiv.sumCongr reg (Equiv.refl R)
  let q := p.map (Layer.rename e.toEmbedding)
  let branch (w : Fin n → Bool) := controlledMap (branches w)
  refine ⟨projectedProgram q,?_,?_⟩
  · rw [projectedProgram_depth]
    simp [q,depth]
  have clean (φ : Ket ((L ⊕ Fin 1) ⊕ Fin n)) : run q (cleanInput φ) =
      cleanInput (dispatch branch φ) := by
    have pack (v : Ket (L ⊕ Fin (n+1))) :
        relabel e (cleanInput v) = cleanInput (relabel reg v) := by
      funext t
      rfl
    let v := relabel reg.symm φ
    have vv : relabel reg v = φ := by
      funext x
      apply congrArg φ
      funext j
      exact congrArg x (reg.apply_symm_apply j)
    rw [← vv,← pack,show q = p.map (Layer.rename e.toEmbedding) from rfl,rename_run,pe,pack]
    apply congrArg cleanInput
    rw [vv]
    funext x
    let c := fun j : Fin 1 => x (.inl (.inr j))
    let w := x ∘ Sum.inr
    let data := fun l : L => x (.inl (.inl l))
    have cfg : (x ∘ reg) ∘ Sum.inr = Fin.snoc w (c 0) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [reg,addressOrder,c,w]
    have dat : (x ∘ reg) ∘ Sum.inl = data := rfl
    have sl : Spectator.slice v ((x ∘ reg) ∘ Sum.inr) = Spectator.slice (Spectator.slice φ w) c := by
      funext y
      apply congrArg φ
      funext j
      rcases j with (l|i)|i
      · rfl
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simp [reg,addressOrder,c,Spectator.slice]
      · simp [reg,addressOrder,w,Spectator.slice]
    change full ((x ∘ reg) ∘ Sum.inr)
        (Spectator.slice v ((x ∘ reg) ∘ Sum.inr)) ((x ∘ reg) ∘ Sum.inl) =
      (if c 0 then branches w (Spectator.slice (Spectator.slice φ w) c) data
        else Spectator.slice φ w (x ∘ Sum.inl))
    rw [dat,sl,cfg,high]
    cases hc : c 0
    · simp only [hc,Bool.false_eq_true,ite_false,LinearMap.id_apply]
      apply congrArg (Spectator.slice φ w)
      funext j
      cases j <;> rfl
    · simp [hc]
  intro ψ x
  rw [projectedProgram_block q branch clean]
  by_cases h : x (.inr 0)
  · simp [branch,controlledMap,h]
  · have nz : (2 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [branch,controlledMap,LinearMap.coe_mk,AddHom.coe_mk,h,ite_false,
      Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    simp [nz,Bool.false_eq_true]

/-- The extra high address bit selects between a full identity bank and
the real Pauli bank. The Hadamards project only the low address bits. -/
theorem native_controlled_pauli_block :
    ∃ K C E M : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L] (n : ℕ)
      (bank : List (ℕ × FlagDispatch.RealPauli L))
      (_ : IntervalSelect.length bank = 2^n),
      ∃ (R : Paper.Composition.Register)
        (p : Program ((L ⊕ Fin 1) ⊕ (Fin n ⊕ R.Wire))),
        depth p ≤ 420 * Manuscript.depthBound + 1476 ∧
        Fintype.card R.Wire ≤ K*(n+1) + (bank.length+1) +
          (bank.length+1)*(2*(n+2))*(C*(n+7)^E) + (bank.length+1)*(1+2*Fintype.card L)*M ∧
        ∀ ψ x, FreshBlocks.block (run p) ψ x =
          if x (.inr 0) then
            ((2 : ℂ)^n)⁻¹ * ∑ w : Fin n → Bool,
              OrdinarySelect.pauliMap (select (identityPauli L) bank (IntervalFlags.addressValue n w))
                (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
          else ψ x := by
  obtain ⟨K,C,E,M,H⟩ := OrdinarySelect.native_ordered_pauli_select
  refine ⟨K,C,E,M,?_⟩
  intro L _ _ n bank total
  let full := (2^n,identityPauli L)::bank
  have len : IntervalSelect.length full = 2^(n+1) := by
    change 2^n+IntervalSelect.length bank = _
    rw [total,pow_succ]
    omega
  obtain ⟨R,p,pd,pw,pe⟩ := H (n+1) full (identityPauli L) len
  let f := fun w => OrdinarySelect.pauliMap
    (select (identityPauli L) full (IntervalFlags.addressValue (n+1) w))
  let g := fun w => OrdinarySelect.pauliMap
    (select (identityPauli L) bank (IntervalFlags.addressValue n w))
  have hi (w : Fin n → Bool) (c : Bool) : f (Fin.snoc w c) = if c then g w else LinearMap.id := by
    have bound := IntervalFlags.addressValue_lt n w
    dsimp only [f,g]
    rw [address_snoc]
    cases c
    · simp [full,select,bound,identityPauli_map]
    · have no : ¬ IntervalFlags.addressValue n w + 2^n < 2^n := by omega
      simp [full,select,no]
  obtain ⟨q,dep,act⟩ := project_high_control n p f g pe hi
  exact ⟨R,q,by omega,by simpa only [full,List.length_cons,show n+1+6 = n+7 by omega] using pw,act⟩

private theorem map_select {V W : Type} (f : V → W) (fallback : V)
    (bank : List (ℕ × V)) (a : ℕ) :
    select (f fallback) (bank.map (Prod.map id f)) a = f (select fallback bank a) := by
  induction bank generalizing a with
  | nil => rfl
  | cons entry bank ih =>
    obtain ⟨size,v⟩ := entry
    by_cases h : a < size <;> simp [select,h,ih]

/-- Controlled dyadic signed Pauli sum. Control zero is exactly the
identity, and control one is the weighted sum on the zero-work block. -/
theorem native_controlled_padded_block :
    ∃ K C E M : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L] (n : ℕ)
      (entries : List (ℤ × FlagDispatch.RealPauli L)) (_ : signedMass entries ≤ 2^n),
      ∃ (R : Paper.Composition.Register)
        (p : Program ((L ⊕ Fin 1) ⊕ (Fin (n+1) ⊕ R.Wire))),
        depth p ≤ 420 * Manuscript.depthBound + 1476 ∧
        Fintype.card R.Wire ≤ K*(n+2) + (entries.length+3) +
          (entries.length+3)*(2*(n+3))*(C*(n+8)^E) + (entries.length+3)*(1+2*Fintype.card L)*M ∧
        ∀ ψ, FreshBlocks.block (run p) ψ =
          controlledMap (((2 : ℂ)^n)⁻¹ • (entries.map (fun e => e.1 • OrdinarySelect.pauliMap e.2)).sum) ψ := by
  obtain ⟨K,C,E,M,H⟩ := native_controlled_pauli_block
  refine ⟨K,C,E,M,?_⟩
  intro L _ _ n entries fits
  let I := identityPauli L
  let bank := paddedBank entries n I
  have total : IntervalSelect.length bank = 2^(n+1) := by
    have app (a b : List (ℕ × FlagDispatch.RealPauli L)) :
        IntervalSelect.length (a++b) = IntervalSelect.length a+IntervalSelect.length b := by
      simp [IntervalSelect.length]
    unfold bank paddedBank
    rw [app,signedBank_length]
    simpa [IntervalSelect.length,add_assoc] using residual_padding (signedMass entries) n fits
  have size : bank.length = entries.length+2 := by simp [bank,paddedBank,signedBank]
  obtain ⟨R,p,d,w,act⟩ := H (n+1) bank total
  refine ⟨R,p,d,by simpa only [size,show n+1+7 = n+8 by omega] using w,?_⟩
  intro ψ
  funext x
  rw [act]
  let es := entries.map (Prod.map id OrdinarySelect.pauliMap)
  have mass : signedMass es = signedMass entries := by
    simp [es,signedMass,List.map_map,Function.comp_def]
  have banks : paddedBank es n (OrdinarySelect.pauliMap I) =
      bank.map (Prod.map id OrdinarySelect.pauliMap) := by
    simp only [es,bank,paddedBank,List.map_append,List.map_cons,List.map_nil,
      mass,Prod.map_apply,id_eq,OrdinarySelect.pauliMap_neg]
    congr 1
    simp only [signedBank,List.map_map,Function.comp_def,Prod.map_apply,id_eq]
    apply List.map_congr_left
    intro e _
    by_cases he : 0 ≤ e.1 <;> simp [he,OrdinarySelect.pauliMap_neg]
  by_cases h : x (.inr 0)
  · let f := fun T : Ket L →ₗ[ℂ] Ket L => T (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
    have avg := congrArg f (signed_address_average es n (OrdinarySelect.pauliMap I) (mass.symm ▸ fits))
    simp only [banks,map_select] at avg
    have reindex : (∑ w : Fin (n+1) → Bool, f (OrdinarySelect.pauliMap
        (select I bank (IntervalFlags.addressValue _ w)))) =
        ∑ i ∈ Finset.range (2^(n+1)), f (OrdinarySelect.pauliMap (select I bank i)) :=
      (Equiv.sum_comp (IntervalFlags.addressEquiv (n+1)) (fun i => f
        (OrdinarySelect.pauliMap (select I bank i.val)))).trans
        (Fin.sum_univ_eq_sum_range (fun i => f (OrdinarySelect.pauliMap (select I bank i))) (2^(n+1)))
    simp only [f,LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul] at avg
    simp only [h,ite_true,controlledMap,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,
      Pi.smul_apply,smul_eq_mul]
    rw [show (∑ w : Fin (n+1) → Bool, _ ) = _ from reindex]
    simpa [f,es,List.map_map,Function.comp_def] using avg
  · simp [controlledMap,h]

/-- Conjugate a controlled native operation by an unconditional native
basis change. The inactive arm cancels exactly, including its phase,
regardless of the accuracy of the basis change. -/
theorem native_controlled_conjugation {L : Type} [DecidableEq L]
    (v : Program L) (q : Program (L ⊕ Fin 1)) (D : Ket L →ₗ[ℂ] Ket L)
    (hq : ∀ ψ, run q ψ = controlledMap D ψ) :
    ∃ r : Program (L ⊕ Fin 1), depth r ≤ 5*depth v+depth q ∧
      ∀ ψ, run r ψ = controlledMap
        ((linearRun (Inverse.program v)).comp (D.comp (linearRun v))) ψ := by
  let pre := parallel v ([] : Program (Fin 1))
  let post := parallel (Inverse.program v) ([] : Program (Fin 1))
  refine ⟨pre++q++post,?_,?_⟩
  · have d₁ := parallel_depth v ([] : Program (Fin 1))
    have d₂ := parallel_depth (Inverse.program v) ([] : Program (Fin 1))
    have d₃ := Inverse.depth_program v
    simp only [pre,post,depth,List.length_append,List.length_nil,Nat.max_zero] at *
    omega
  · intro ψ
    rw [run_append,run_append,hq]
    funext x
    let c := x ∘ Sum.inr
    let d := x ∘ Sum.inl
    have coord : Sum.elim d c = x := by funext j; cases j <;> rfl
    have ex := congrFun (Spectator.parallel_slice (Inverse.program v)
      (controlledMap D (run pre ψ)) c) d
    change run post (controlledMap D (run pre ψ)) (Sum.elim d c) =
      run (Inverse.program v) (Spectator.slice (controlledMap D (run pre ψ)) c) d at ex
    rw [← coord,ex]
    have mid : Spectator.slice (controlledMap D (run pre ψ)) c =
        if c 0 then D (run v (Spectator.slice ψ c)) else run v (Spectator.slice ψ c) := by
      have ep : Spectator.slice (run pre ψ) c = run v (Spectator.slice ψ c) :=
        Spectator.parallel_slice v ψ c
      funext y
      change (if c 0 then D (Spectator.slice (run pre ψ) c) y
        else Spectator.slice (run pre ψ) c y) = _
      rw [ep]
      split <;> rfl
    rw [mid]
    have cl : Sum.elim d c ∘ Sum.inl = d := rfl
    have cr : Sum.elim d c ∘ Sum.inr = c := rfl
    simp only [controlledMap,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inr,cl,cr,
      LinearMap.comp_apply,linearRun_apply]
    cases h : c 0 <;> simp [h,Inverse.cancel,Spectator.slice]

/-- OAA with a physical dyadic real Pauli residual. The approximation
arm is supplied separately and can have leakage on its active branch. -/
theorem amplify_with_real_residual :
    ∃ K C E M Q F : ℕ, ∀ {L A : Type} [Fintype L] [Fintype A]
      [DecidableEq L] [DecidableEq A] (n : ℕ)
      (entries : List (ℤ × FlagDispatch.RealPauli L)) (_ : signedMass entries ≤ 2^n)
      (p : Program ((L ⊕ Fin 1) ⊕ A))
      (U : ObliviousAA.RegisterKet L ≃ₗᵢ[ℂ] ObliviousAA.RegisterKet L)
      (T : Ket L →ₗ[ℂ] Ket L),
      (((2 : ℂ)^n)⁻¹ • (entries.map (fun e => e.1 • OrdinarySelect.pauliMap e.2)).sum =
        unitaryKetMap U - T) →
      (∀ ψ, FreshBlocks.block (run p) ψ =
        dispatch (fun w => if w 0 then LinearMap.id else T) ψ) →
      ∃ (R S : Paper.Composition.Register)
        (out : CProgram (L ⊕ ((Fin 1 ⊕ (A ⊕ (Fin (n+1) ⊕ R.Wire))) ⊕ S.Wire))),
        SeparatedClocks out ∧ CClean out (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) ∧
        cdepth out ≤ 6*(depth p+(420 * Manuscript.depthBound + 1476)+2)+
          2*(70*Manuscript.depthBound+256) ∧
        Fintype.card R.Wire ≤ K*(n+2) + (entries.length+3) +
          (entries.length+3)*(2*(n+3))*(C*(n+8)^E) + (entries.length+3)*(1+2*Fintype.card L)*M ∧
        Fintype.card S.Wire ≤ Q*(Fintype.card A+(n+1)+Fintype.card R.Wire+6)^F := by
  obtain ⟨K,C,E,M,H⟩ := native_controlled_padded_block
  obtain ⟨Q,F,J⟩ := OrdinarySelect.amplify_projected_arms
  refine ⟨K,C,E,M,Q,F,?_⟩
  intro L A _ _ _ _ n entries fits p U T residual hp
  obtain ⟨R,q,qd,qw,qe⟩ := H n entries fits
  have act (ψ : Ket (L ⊕ Fin 1)) : FreshBlocks.block (run q) ψ =
      dispatch (fun w => if w 0 then unitaryKetMap U - T else LinearMap.id) ψ := by
    rw [qe,residual]
    funext x
    have coord : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext j
      cases j <;> rfl
    by_cases h : x (.inr 0)
    · simp [controlledMap,dispatch,h,Function.comp_def]
    · simpa [controlledMap,dispatch,h,Function.comp_def,Spectator.slice] using congrArg ψ coord.symm
  obtain ⟨S,out,sep,clean,d,w⟩ := J p q U T hp act
  refine ⟨R,S,out,sep,clean,?_,qw,?_⟩
  · exact d.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 6 (Nat.add_le_add_right (Nat.add_le_add_left qd _) 2)) _)
  · simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_assoc] using w

end
end DepthReduction.Exact.SmallRegister.ControlledPauliBlock
