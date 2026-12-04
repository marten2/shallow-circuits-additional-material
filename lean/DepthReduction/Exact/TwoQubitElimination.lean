module

public import DepthReduction.Exact.SelectedPair

/-! # Elimination primitives on the four-dimensional computational basis -/

@[expose] public section

namespace DepthReduction.Exact.TwoQubitElimination

open Circuit NativeBank ObliviousAA LocalSynthesis ControlledSynthesis SelectedPair
open scoped BigOperators ComplexConjugate

noncomputable section

abbrev PairUnitary := RegisterKet PairWires ≃ₗᵢ[ℂ] RegisterKet PairWires

def basisWord (x : Word) : RegisterKet PairWires := WithLp.toLp 2 (basis (word x))

theorem basisWord_eval (x y : Word) : basisWord x (word y) = if y = x then 1 else 0 := by
  have eq : word y = word x ↔ y = x :=
    ⟨fun h => by simpa only [read_word] using congrArg read h,fun h => congrArg word h⟩
  simp only [basisWord,WithLp.ofLp_toLp,basis,eq]

private def wordEquiv : (PairWires → Bool) ≃ Word :=
  ⟨read,word,word_read,read_word⟩

theorem norm_sq_words (v : RegisterKet PairWires) :
    ‖v‖^2 = ∑ x : Word, ‖v (word x)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← wordEquiv.symm.sum_comp]
  rfl

theorem basisWord_norm (x : Word) : ‖basisWord x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_words,one_pow]
  simp [basisWord_eval,apply_ite]

theorem basisWord_inner (x : Word) (v : RegisterKet PairWires) :
    inner ℂ (basisWord x) v = v (word x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,← wordEquiv.symm.sum_comp]
  change (∑ y : Word, v (word y) * conj (basisWord x (word y))) = _
  simp [basisWord_eval,mul_ite]

theorem basisWord_expand (v : RegisterKet PairWires) :
    v = ∑ x : Word, v (word x) • basisWord x := by
  apply WithLp.ofLp_injective 2
  funext y
  rw [← word_read y]
  change v (word (read y)) = (∑ x : Word, v (word x) • basis (word x)) (word (read y))
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← show
    ∀ x w : Word, basisWord x (word w) = basis (word x) (word w) from fun _ _ => rfl,
    basisWord_eval,mul_ite,eq_comm]

def pairSlice (a b : Word) (v : RegisterKet PairWires) : RegisterKet (Fin 1) :=
  WithLp.toLp 2 (fun y => if y 0 then v (word b) else v (word a))

private theorem zero_second (v : RegisterKet (Fin 1)) :
    ∃ U : LocalUnitary 1, U v (label true) = 0 := by
  by_cases hv : v = 0
  · exact ⟨LinearIsometryEquiv.refl ℂ _,by simp [hv]⟩
  · let c : ℂ := ‖v‖
    have hc : c ≠ 0 := by
      change (↑‖v‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.mpr hv
    let u := c⁻¹ • v
    have normu : ‖u‖ = 1 := by
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    obtain ⟨q,ok,z,hz,_,e⟩ := first_column u normu
    let Q := continuousUnitary q ok
    have hz' : z ≠ 0 := by intro h; simp [h] at hz
    refine ⟨Q.symm,?_⟩
    have hv' : v = (c*z⁻¹) • Q (ket false) := by
      rw [show Q (ket false) = z • u from e,smul_smul,show c*z⁻¹*z = c by field_simp,
        show u = c⁻¹ • v from rfl,smul_smul,mul_inv_cancel₀ hc,one_smul]
    rw [hv',map_smul,Q.symm_apply_apply]
    change (c*z⁻¹)*ket false (label true) = _
    simp [ket_eval]

/-- An elimination step includes an independently synthesized inverse.
The common phase is allowed to change when reversing the step. -/
structure Step (a b : Word) (v : RegisterKet PairWires) where
  forward : CProgram PairWires
  backward : CProgram PairWires
  ok : NativePhase forward
  backwardOK : NativePhase backward
  forwardDepth : cdepth forward ≤ 38
  backwardDepth : cdepth backward ≤ 38
  phase : ℂ
  normPhase : ‖phase‖ = 1
  inversePhase : ℂ
  normInversePhase : ‖inversePhase‖ = 1
  kills : continuousUnitary forward ok v (word b) = 0
  outside : ∀ (u : RegisterKet PairWires) x, x ≠ a → x ≠ b →
    continuousUnitary forward ok u (word x) = phase*u (word x)
  keepsZero : ∀ (u : RegisterKet PairWires), u (word a) = 0 → u (word b) = 0 →
    continuousUnitary forward ok u = phase • u
  undo : ∀ (u : RegisterKet PairWires),
    continuousUnitary backward backwardOK (continuousUnitary forward ok u) = inversePhase • u

theorem exists_step (a b : Word) (h : a ≠ b) (v : RegisterKet PairWires) :
    Nonempty (Step a b v) := by
  obtain ⟨U,kill⟩ := zero_second (pairSlice a b v)
  obtain ⟨p,z,ok,hz,d,f⟩ := selected_pair U a b h
  obtain ⟨q,w,ok',hw,d',g⟩ := selected_pair U.symm a b h
  let P := continuousUnitary p ok
  let Q := continuousUnitary q ok'
  have act (u : RegisterKet PairWires) (x : Word) :
      P u (word x) = z * pairAction U a b u.ofLp x := by
    rw [continuousUnitary_apply]
    exact f _ _
  have act' (u : RegisterKet PairWires) (x : Word) :
      Q u (word x) = w * pairAction U.symm a b u.ofLp x := by
    rw [continuousUnitary_apply]
    exact g _ _
  have left (u : RegisterKet PairWires) : P u (word a) = z * U (pairSlice a b u) (label false) := by
    rw [act]
    simp only [pairAction,ite_true,pairSlice]
  have right (u : RegisterKet PairWires) : P u (word b) = z * U (pairSlice a b u) (label true) := by
    rw [act]
    simp only [pairAction,Ne.symm h,ite_false,ite_true,pairSlice]
  have hslice (u : RegisterKet PairWires) : pairSlice a b (P u) = z • U (pairSlice a b u) := by
    apply WithLp.ofLp_injective 2
    funext x
    change (if x 0 then P u (word b) else P u (word a)) = z * U (pairSlice a b u) x
    rw [left,right,show x = label (x 0) from (labelEquiv.symm_apply_apply x).symm]
    cases x 0 <;> rfl
  have out (u : RegisterKet PairWires) (x : Word) (xa : x ≠ a) (xb : x ≠ b) :
      P u (word x) = z * u (word x) := by rw [act]; simp [pairAction,xa,xb]
  refine ⟨⟨p,q,ok,ok',d,d',z,hz,w*z,by rw [norm_mul,hw,hz,mul_one],?_,out,?_,?_⟩⟩
  · rw [right,kill,mul_zero]
  · intro u ua ub
    have empty : pairSlice a b u = 0 := by
      apply WithLp.ofLp_injective 2
      funext x
      simp [pairSlice,ua,ub]
    apply WithLp.ofLp_injective 2
    funext x
    rw [← word_read x]
    by_cases xa : read x = a
    · change P u (word (read x)) = z * u (word (read x))
      rw [xa,left,empty,map_zero,ua]
      rfl
    · by_cases xb : read x = b
      · change P u (word (read x)) = z * u (word (read x))
        rw [xb,right,empty,map_zero,ub]
        rfl
      · exact out u _ xa xb
  · intro u
    apply WithLp.ofLp_injective 2
    funext x
    rw [← word_read x]
    change Q (P u) (word (read x)) = (w*z)*u (word (read x))
    rw [act']
    by_cases xa : read x = a
    · rw [xa]
      simp only [pairAction,ite_true]
      change w * U.symm (pairSlice a b (P u)) (label false) = _
      rw [hslice,map_smul,U.symm_apply_apply]
      change w * (z * u (word a)) = _
      ring
    · by_cases xb : read x = b
      · rw [xb]
        have ne : b ≠ a := h.symm
        simp only [pairAction,ne,ite_false,ite_true]
        change w * U.symm (pairSlice a b (P u)) (label true) = _
        rw [hslice,map_smul,U.symm_apply_apply]
        change w * (z * u (word b)) = _
        ring
      · simp only [pairAction,xa,xb,ite_false]
        rw [out u _ xa xb]
        ring

def DiagAt (V : PairUnitary) (a : Word) : Prop :=
  ∀ x, x ≠ a → V (basisWord a) (word x) = 0

theorem scalar_of_diagAt (V : PairUnitary) (a : Word) (h : DiagAt V a) :
    V (basisWord a) = V (basisWord a) (word a) • basisWord a := by
  apply WithLp.ofLp_injective 2
  funext x
  rw [← word_read x]
  change V (basisWord a) (word (read x)) =
    V (basisWord a) (word a)*basisWord a (word (read x))
  rw [basisWord_eval]
  by_cases hx : read x = a
  · rw [hx,ite_eq_left rfl,mul_one]
  · rw [ite_eq_right hx,mul_zero,h _ hx]

theorem norm_diagAt (V : PairUnitary) (a : Word) (h : DiagAt V a) :
    ‖V (basisWord a) (word a)‖ = 1 := by
  have e := V.norm_map (basisWord a)
  rw [basisWord_norm,scalar_of_diagAt V a h,norm_smul,basisWord_norm,mul_one] at e
  exact e

theorem zero_on_fixed_row (V : PairUnitary) (a b : Word) (h : DiagAt V a) (hne : a ≠ b) :
    V (basisWord b) (word a) = 0 := by
  have e := V.inner_map_map (basisWord a) (basisWord b)
  rw [scalar_of_diagAt V a h,inner_smul_left,basisWord_inner,basisWord_inner,basisWord_eval,
    ite_eq_right hne] at e
  have ne : V (basisWord a) (word a) ≠ 0 := by
    intro eq
    have H := norm_diagAt V a h
    simp [eq] at H
  exact (mul_eq_zero.mp e).resolve_left (by simpa using ne)

structure ColumnResult (V : PairUnitary) (a : Word) (todo : List Word) where
  residual : PairUnitary
  undoProgram : CProgram PairWires
  ok : NativePhase undoProgram
  depthBound : cdepth undoProgram ≤ 38*todo.length
  phase : ℂ
  normPhase : ‖phase‖ = 1
  undo : ∀ ψ : RegisterKet PairWires, crun undoProgram (residual ψ).ofLp = phase • (V ψ).ofLp
  zero : ∀ x, x ≠ a → (x ∈ todo ∨ V (basisWord a) (word x) = 0) →
    residual (basisWord a) (word x) = 0
  preserve : ∀ x, x ≠ a → x ∉ todo → DiagAt V x → DiagAt residual x

/-- Eliminate a list of off-diagonal entries in one column. The
backward circuit recovers the original unitary up to a common phase. -/
theorem eliminate_column (V : PairUnitary) (a : Word) (todo : List Word)
    (nodup : (a::todo).Nodup) : Nonempty (ColumnResult V a todo) := by
  induction todo generalizing V with
  | nil =>
    refine ⟨⟨V,[],nativePhase_ofNative [],by decide,1,by simp,fun _ => by simp [crun],
      fun x _ hx => ?_,fun _ _ _ h => h⟩⟩
    exact hx.resolve_left (List.not_mem_nil)
  | cons b tail ih =>
    have dup := List.nodup_cons.mp nodup
    have ne : a ≠ b := fun h => dup.1 (h ▸ List.mem_cons_self)
    have nd : (a::tail).Nodup :=
      List.nodup_cons.mpr ⟨fun h => dup.1 (List.mem_cons_of_mem _ h),(List.nodup_cons.mp dup.2).2⟩
    obtain ⟨s⟩ := exists_step a b ne (V (basisWord a))
    let G := continuousUnitary s.forward s.ok
    let W := V.trans G
    obtain ⟨r⟩ := ih W nd
    refine ⟨⟨r.residual,r.undoProgram++s.backward,nativePhase_append r.ok s.backwardOK,?_,
      r.phase*s.inversePhase,by rw [norm_mul,r.normPhase,s.normInversePhase,mul_one],?_,?_,?_⟩⟩
    · have eq : cdepth (r.undoProgram++s.backward) = cdepth r.undoProgram+cdepth s.backward :=
        List.length_append
      rw [eq,List.length_cons,Nat.mul_succ]
      exact Nat.add_le_add r.depthBound s.backwardDepth
    · intro ψ
      rw [crun_append,r.undo,← crunLinear_apply,map_smul,crunLinear_apply]
      have h := congrArg (fun x : RegisterKet PairWires => x.ofLp) (s.undo (V ψ))
      change (continuousUnitary s.backward s.backwardOK (W ψ)).ofLp = _ at h
      rw [continuousUnitary_apply] at h
      rw [h]
      change r.phase • (s.inversePhase • (V ψ).ofLp) = _
      rw [smul_smul]
    · intro x xa hx
      apply r.zero x xa
      by_cases xb : x = b
      · right
        rw [xb]
        exact s.kills
      · rcases hx with hx | hx
        · exact Or.inl ((List.mem_cons.mp hx).resolve_left xb)
        · exact Or.inr (by change G (V (basisWord a)) (word x) = _
                           rw [s.outside _ _ xa xb,hx,mul_zero])
    · intro x xa hx hd
      apply r.preserve x xa (fun hm => hx (List.mem_cons_of_mem _ hm))
      have xb : x ≠ b := fun e => hx (e ▸ List.mem_cons_self)
      have eq : W (basisWord x) = s.phase • V (basisWord x) :=
        s.keepsZero _ (hd a (Ne.symm xa)) (hd b (Ne.symm xb))
      intro y hy
      rw [eq]
      change s.phase * V (basisWord x) (word y) = _
      rw [hd y hy,mul_zero]

def layout : PairWires ≃ Fin 2 := finSumFinEquiv

private theorem layout_left : layout (.inl 0) = 0 := rfl
private theorem layout_right : layout (.inr 0) = 1 := rfl

theorem compile_diagonal (V : PairUnitary) (h : ∀ x, DiagAt V x) :
    ∃ (p : CProgram PairWires) (z : ℂ), NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ 5 ∧
      ∀ ψ : RegisterKet PairWires, crun p ψ.ofLp = z • (V ψ).ofLp := by
  let c (x : Word) : ℂ := V (basisWord x) (word x)
  let α (l r : Bool) := Complex.arg (c (l,r))
  obtain ⟨p,z,ok,hz,d,act⟩ := two_qubit_diagonal α
  let q := cplace layout.symm.toEmbedding p
  refine ⟨q,z,nativePhase_place _ ok,hz,by rw [cplace_depth]; exact d,?_⟩
  intro ψ
  let χ := relabel layout ψ.ofLp
  have eq : relabel layout.symm χ = ψ.ofLp := by
    funext x
    simp [χ,relabel,Function.comp_def]
  rw [← eq,crun_place_equiv layout.symm p ok]
  funext x
  change crun p χ (x ∘ layout.symm) = z * V ψ x
  rw [act]
  have k : Complex.exp (((α ((x ∘ layout.symm) 0) ((x ∘ layout.symm) 1) : ℝ) : ℂ)*Complex.I) =
      c (read x) := by
    have e0 : layout.symm 0 = .inl 0 := layout.symm_apply_eq.mpr layout_left.symm
    have e1 : layout.symm 1 = .inr 0 := layout.symm_apply_eq.mpr layout_right.symm
    change Complex.exp ((α (x (layout.symm 0)) (x (layout.symm 1)) : ℂ)*Complex.I) = _
    rw [e0,e1]
    have hn : ‖c (read x)‖ = 1 := norm_diagAt V _ (h _)
    change Complex.exp ((Complex.arg (c (read x)) : ℂ)*Complex.I) = _
    simpa [hn] using Complex.norm_mul_exp_arg_mul_I (c (read x))
  rw [k]
  have r : V ψ x = c (read x)*ψ x := by
    have out := congrArg V (basisWord_expand ψ)
    simp only [map_sum,map_smul] at out
    have atx := congrArg (fun v : RegisterKet PairWires => v x) out
    rw [← word_read x] at atx ⊢
    change _ = _ at atx
    calc
      _ = ∑ j : Word, ψ (word j) * V (basisWord j) (word (read x)) := by
        simpa [Finset.sum_apply] using atx
      _ = _ := by
        have entry (j : Word) : V (basisWord j) (word (read x)) =
           if read x = j then c (read x) else 0 := by
          by_cases hj : read x = j
          · rw [ite_eq_left hj,hj]
          · rw [ite_eq_right hj,h j _ hj]
        simp [entry,mul_ite,mul_comm,read_word]
  rw [r]
  change z * c (read x) * ψ ((x ∘ layout.symm) ∘ layout) = _
  have xx : (x ∘ layout.symm) ∘ layout = x := by funext j; simp
  rw [xx,mul_assoc]

private abbrev w0 : Word := (false,false)
private abbrev w1 : Word := (true,false)
private abbrev w2 : Word := (false,true)
private abbrev w3 : Word := (true,true)

private theorem word_cases (x : Word) : x = w0 ∨ x = w1 ∨ x = w2 ∨ x = w3 := by
  rcases x with ⟨l,r⟩
  cases l <;> cases r <;> decide

/-- Six two-level steps reduce a four-dimensional unitary to a
diagonal unitary. The five-clock diagonal and six 38-clock inverse
steps give an explicit 233-clock certificate. -/
theorem synthesize_pair_wires (V : PairUnitary) :
    ∃ (p : CProgram PairWires) (z : ℂ), NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ 233 ∧
      ∀ ψ : RegisterKet PairWires, crun p ψ.ofLp = z • (V ψ).ofLp := by
  obtain ⟨r0⟩ := eliminate_column V w0 [w1,w2,w3] (by decide)
  have f0 : DiagAt r0.residual w0 := by
    intro x h
    rcases word_cases x with e|e|e|e
    · exact (h e).elim
    all_goals subst x; exact r0.zero _ (by decide) (Or.inl (by decide))
  obtain ⟨r1⟩ := eliminate_column r0.residual w1 [w2,w3] (by decide)
  have f10 := r1.preserve w0 (by decide) (by decide) f0
  have f11 : DiagAt r1.residual w1 := by
    intro x h
    rcases word_cases x with e|e|e|e
    · subst x; exact zero_on_fixed_row _ _ _ f10 (by decide)
    · exact (h e).elim
    all_goals subst x; exact r1.zero _ (by decide) (Or.inl (by decide))
  obtain ⟨r2⟩ := eliminate_column r1.residual w2 [w3] (by decide)
  have f20 := r2.preserve w0 (by decide) (by decide) f10
  have f21 := r2.preserve w1 (by decide) (by decide) f11
  have f22 : DiagAt r2.residual w2 := by
    intro x h
    rcases word_cases x with e|e|e|e
    · subst x; exact zero_on_fixed_row _ _ _ f20 (by decide)
    · subst x; exact zero_on_fixed_row _ _ _ f21 (by decide)
    · exact (h e).elim
    · subst x; exact r2.zero _ (by decide) (Or.inl (by decide))
  have f23 : DiagAt r2.residual w3 := by
    intro x h
    rcases word_cases x with e|e|e|e
    · subst x; exact zero_on_fixed_row _ _ _ f20 (by decide)
    · subst x; exact zero_on_fixed_row _ _ _ f21 (by decide)
    · subst x; exact zero_on_fixed_row _ _ _ f22 (by decide)
    · exact (h e).elim
  have all (x : Word) : DiagAt r2.residual x := by
    rcases word_cases x with rfl|rfl|rfl|rfl
    · exact f20
    · exact f21
    · exact f22
    · exact f23
  obtain ⟨p,z,ok,hz,d,e⟩ := compile_diagonal r2.residual all
  refine ⟨p++r2.undoProgram++r1.undoProgram++r0.undoProgram,z*r2.phase*r1.phase*r0.phase,
    nativePhase_append (nativePhase_append (nativePhase_append ok r2.ok) r1.ok) r0.ok,?_,?_,?_⟩
  · rw [norm_mul,norm_mul,norm_mul,hz,r0.normPhase,r1.normPhase,r2.normPhase]
    simp
  · have eq (p q : CProgram PairWires) : cdepth (p++q) = cdepth p+cdepth q := List.length_append
    rw [eq,eq,eq]
    have d0 := r0.depthBound
    have d1 := r1.depthBound
    have d2 := r2.depthBound
    simp only [List.length_cons,List.length_nil] at d0 d1 d2
    omega
  · intro ψ
    have sm (q : CProgram PairWires) (a : ℂ) (v : Ket PairWires) :
        crun q (a • v) = a • crun q v := by rw [← crunLinear_apply,map_smul,crunLinear_apply]
    rw [crun_append,crun_append,crun_append,e,sm,r2.undo,smul_smul,sm,r1.undo,smul_smul,sm,r0.undo,smul_smul]

private def ketLayout : RegisterKet PairWires ≃ₗᵢ[ℂ] RegisterKet (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (layout.arrowCongr (Equiv.refl Bool))

private theorem ketLayout_apply (ψ : RegisterKet PairWires) :
    (ketLayout ψ).ofLp = relabel layout ψ.ofLp := rfl

/-- Uniform, ancilla-free exact synthesis of a two-qubit unitary up to
one unit-modulus global phase. -/
theorem two_qubit (U : LocalUnitary 2) :
    ∃ (p : CProgram (Fin 2)) (z : ℂ), NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ 233 ∧
      ∀ ψ : Ket (Fin 2), crun p ψ = z • (U (WithLp.toLp 2 ψ)).ofLp := by
  let V := ketLayout.trans (U.trans ketLayout.symm)
  obtain ⟨p,z,ok,hz,d,h⟩ := synthesize_pair_wires V
  refine ⟨cplace layout.toEmbedding p,z,nativePhase_place _ ok,hz,
    by rw [cplace_depth]; exact d,fun ψ => ?_⟩
  let χ := ketLayout.symm (WithLp.toLp 2 ψ)
  have e : relabel layout χ.ofLp = ψ := by rw [← ketLayout_apply,ketLayout.apply_symm_apply]
  rw [← e,crun_place_equiv layout p ok,h]
  change z • relabel layout (V χ).ofLp = z • (U (WithLp.toLp 2 (relabel layout χ.ofLp))).ofLp
  rw [e,← ketLayout_apply]
  change _ • (ketLayout (ketLayout.symm (U (ketLayout χ)))).ofLp = _
  rw [ketLayout.apply_symm_apply,ketLayout.apply_symm_apply]

theorem arity_le_two {k : ℕ} (hk : k ≤ 2) (U : LocalUnitary k) :
    ∃ (p : CProgram (Fin k)) (z : ℂ), NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ 233 ∧
      ∀ ψ : Ket (Fin k), crun p ψ = z • (U (WithLp.toLp 2 ψ)).ofLp := by
  by_cases h : k ≤ 1
  · obtain ⟨p,z,ok,hz,d,act⟩ := arity_le_one h U
    exact ⟨p,z,ok,hz,d.trans (by decide),act⟩
  · have e : k = 2 := by omega
    subst k
    exact two_qubit U

/-- Local normalization commutes with every injective port placement. -/
theorem normalize_local {W : Type} [DecidableEq W] [Fintype W] {k : ℕ} (hk : k ≤ 2)
    (ports : Fin k ↪ W) (U : LocalUnitary k) :
    ∃ (p : CProgram (Fin k)) (z : ℂ), NativePhase p ∧ NativePhase (cplace ports p) ∧
      ‖z‖ = 1 ∧ cdepth (cplace ports p) ≤ 233 ∧
      ∀ ψ : Ket W, crun (cplace ports p) ψ = z • (CGate.local k ports U).act ψ := by
  obtain ⟨p,z,ok,hz,d,action⟩ := arity_le_two hk U
  exact ⟨p,z,ok,nativePhase_place _ ok,hz,by rw [cplace_depth]; exact d,
    local_synthesis_place ports U p ok z action⟩

end
end DepthReduction.Exact.TwoQubitElimination
