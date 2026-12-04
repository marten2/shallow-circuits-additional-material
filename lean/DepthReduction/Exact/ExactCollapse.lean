module

public import DepthReduction.Exact.ContinuousInverse
public import DepthReduction.Exact.ZeroReflection
public import DepthReduction.Exact.PhaseGradientSchedule

/-! # Exact amplification of a physical native/phase block -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit ObliviousAA
open PhaseGradientBlock
open Paper.Composition (Register)

noncomputable section

variable {W S : Type} [Fintype W] [Fintype S] [DecidableEq W] [DecidableEq S]

/-- Idle work is preserved pointwise by a placed native/phase circuit. -/
theorem crun_idle_clean (p : CProgram W) (ok : NativePhase p) (ψ : Ket W) :
    crun (cplace (Function.Embedding.inl : W ↪ W ⊕ S) p) (cleanInput ψ) =
      cleanInput (crun p ψ) := by
  funext v
  let f := v ∘ Sum.inl
  let s := v ∘ Sum.inr
  have he : Sum.elim f s = v := by
    funext j
    cases j <;> rfl
  have act := congrFun (crun_place_slice p ok (cleanInput (A := S) ψ) s) f
  change crun _ _ (Sum.elim f s) = crun p _ f at act
  rw [he] at act
  rw [act]
  by_cases zero : ∀ a : S, s a = false
  · have eq : Spectator.slice (cleanInput (A := S) ψ) s = ψ := by
      funext x
      change (if ∀ a : S, s a = false then ψ x else 0) = _
      rw [ite_eq_left zero]
    rw [eq]
    change _ = if ∀ a : S, s a = false then _ else 0
    rw [ite_eq_left zero]
  · have eq : Spectator.slice (cleanInput (A := S) ψ) s = 0 := by
      funext x
      change (if ∀ a : S, s a = false then ψ x else 0) = _
      rw [ite_eq_right zero]
      rfl
    rw [eq]
    have hz : crun p (0 : Ket W) = 0 := by rw [← crunLinear_apply, map_zero]
    rw [hz]
    change _ = if ∀ a : S, s a = false then _ else 0
    rw [ite_eq_right zero]
    rfl

variable {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]

private theorem inverse_unitary_action (q r : CProgram W) (ok : NativePhase q)
    (inv : ∀ ψ, crun r (crun q ψ) = ψ) (x : RegisterKet W) :
    crun r x.ofLp = ((continuousUnitary q ok).symm x).ofLp := by
  let y := (continuousUnitary q ok).symm x
  have eq : crun q y.ofLp = x.ofLp := by
    rw [← continuousUnitary_apply q ok]
    change (continuousUnitary q ok ((continuousUnitary q ok).symm x)).ofLp = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [← eq, inv]

theorem amplify_ket (q r : CProgram (L ⊕ A)) (ok : NativePhase q)
    (inv : ∀ ψ, crun r (crun q ψ) = ψ)
    (U : RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L)
    (block : ∀ ψ : RegisterKet L,
      FreshBlocks.block (crun q) ψ.ofLp = (2⁻¹ : ℂ) • (U ψ).ofLp)
    (ψ : Ket L) :
    crun q (zeroReflection (crun r (zeroReflection (crun q (cleanInput ψ))))) =
      (-1 : ℂ) • cleanInput (U (WithLp.toLp 2 ψ)).ofLp := by
  let Q := continuousUnitary q ok
  let J := cleanEmbedding L A
  let x : RegisterKet L := WithLp.toLp 2 ψ
  have bx (v : RegisterKet L) (y : L → Bool) :
      Q (J v) (Sum.elim y fun _ => false) = (2⁻¹ : ℂ) * U v y := by
    have e : (J v).ofLp = cleanInput v.ofLp := funext (cleanEmbedding_apply v)
    change (Q (J v)).ofLp _ = _
    rw [continuousUnitary_apply,e]
    exact congrFun (block v) y
  have aa := amplify_register Q U bx x
  have out := congrArg (fun y : RegisterKet (L ⊕ A) => y.ofLp) aa
  have start : (J x).ofLp = cleanInput ψ := funext (cleanEmbedding_apply x)
  have last : (J (U x)).ofLp = cleanInput (U x).ofLp := funext (cleanEmbedding_apply (U x))
  change -((Q (reflect J (Q.symm (reflect J (Q (J x)))))).ofLp) = _ at out
  rw [continuousUnitary_apply,← zeroReflection_is_reflect,← inverse_unitary_action q r ok inv,
    ← zeroReflection_is_reflect,continuousUnitary_apply,start,last] at out
  rw [neg_one_smul,← out,neg_neg]

/-- A native half block can be amplified using only native clocks.
A third zero reflection corrects the global minus sign on the cleaned output. -/
theorem amplify_native_exact :
    ∃ C E, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
      (q : Program (L ⊕ A)) (U : RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L),
      (∀ ψ : RegisterKet L, FreshBlocks.block (run q) ψ.ofLp = (2⁻¹ : ℂ) • (U ψ).ofLp) →
      ∃ (R : Register) (p : Program (L ⊕ (A ⊕ R.Wire))),
        (∀ ψ, run p (cleanInput ψ) = cleanInput (U (WithLp.toLp 2 ψ)).ofLp) ∧
        depth p ≤ 6*depth q+3*(70*Manuscript.depthBound+256) ∧
        Fintype.card (L ⊕ (A ⊕ R.Wire)) ≤ Fintype.card (L ⊕ A)+C*(Fintype.card A+5)^E := by
  obtain ⟨C,E,H⟩ := zeroReflection_native
  refine ⟨C,E,fun {L A} _ _ _ _ q U block => ?_⟩
  obtain ⟨R,r,dr,wr,er⟩ := H (L := L) (A := A)
  let e := Equiv.sumAssoc L A R.Wire
  let Q : Program ((L ⊕ A) ⊕ R.Wire) := q.map (Layer.rename Function.Embedding.inl)
  let I : Program ((L ⊕ A) ⊕ R.Wire) := (Inverse.program q).map (Layer.rename Function.Embedding.inl)
  let core := Q++r++I++r++Q++r
  have placement (v : Program (L ⊕ A)) (ψ : Ket (L ⊕ A)) :
      run (v.map (Layer.rename (Function.Embedding.inl : (L ⊕ A) ↪ (L ⊕ A) ⊕ R.Wire)))
        (cleanInput ψ) = cleanInput (run v ψ) := by
    have eq : ofNative (v.map (Layer.rename (Function.Embedding.inl : (L ⊕ A) ↪ (L ⊕ A) ⊕ R.Wire))) =
        cplace Function.Embedding.inl (ofNative v) := by
      simp only [ofNative,cplace,List.map_map]
      apply List.map_congr_left
      intro l _
      change CLayer.ofNative (l.rename _) = (CLayer.ofNative l).rename _
      simp only [CLayer.ofNative,CLayer.rename,Layer.rename,CLayer.mk.injEq,List.map_map]
      rfl
    rw [← crun_ofNative,eq,crun_idle_clean _ (nativePhase_ofNative v),crun_ofNative]
  have aa (ψ : Ket L) : run q (zeroReflection (run (Inverse.program q)
      (zeroReflection (run q (cleanInput ψ))))) = (-1 : ℂ) • cleanInput (U (WithLp.toLp 2 ψ)).ofLp := by
    have h := amplify_ket (ofNative q) (ofNative (Inverse.program q)) (nativePhase_ofNative q)
      (fun χ => by rw [crun_ofNative,crun_ofNative,Inverse.cancel]) U
      (fun χ => by rw [show crun (ofNative q) = run q from funext (crun_ofNative q)]; exact block χ) ψ
    simpa only [crun_ofNative] using h
  have correction (φ : Ket L) : zeroReflection ((-1 : ℂ) • cleanInput (A := A) φ) = cleanInput φ := by
    funext x
    by_cases h : ∀ a : A, x (.inr a) = false <;>
      simp [zeroReflection,cleanInput,h,smul_eq_mul]
  refine ⟨R,core.map (Layer.rename e.toEmbedding),?_,?_,?_⟩
  · intro ψ
    rw [← nested_input (A := A) (B := R.Wire) ψ,rename_run]
    dsimp only [core,Q,I]
    rw [run_append,run_append,run_append,run_append,run_append,
      placement,er,placement,er,placement,aa,er,correction,nested_input]
  · have inv := Inverse.depth_program q
    simp only [core,Q,I,depth,List.length_map,List.length_append] at inv dr ⊢
    omega
  · rw [← Fintype.card_congr e]
    exact wr

/-- A native/phase schedule with a half-amplitude block can be
amplified by actual clocks. The inverse is synthesized by reversing
the separated clocks. The zero reflection uses exact fixed-basis threshold arithmetic. -/
theorem amplify_separated :
    ∃ C E, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
      (q : CProgram (L ⊕ A)) (ok : SeparatedClocks q)
      (U : RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L),
      (∀ ψ : RegisterKet L, FreshBlocks.block (crun q) ψ.ofLp = (2⁻¹ : ℂ) • (U ψ).ofLp) →
      ∃ (R : Register) (p : CProgram (L ⊕ (A ⊕ R.Wire))),
        SeparatedClocks p ∧
        CClean p (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) ∧
        cdepth p ≤ 6*cdepth q+2*(70*Manuscript.depthBound+256) ∧
        Fintype.card (L ⊕ (A ⊕ R.Wire)) ≤ Fintype.card (L ⊕ A)+C*(Fintype.card A+5)^E := by
  obtain ⟨C,E,H⟩ := zeroReflection_native
  refine ⟨C,E,fun {L A} _ _ _ _ q ok U block => ?_⟩
  obtain ⟨inv,si,di,ei⟩ := inverse_separated q ok
  obtain ⟨R,r,dr,wr,er⟩ := H (L := L) (A := A)
  let e := Equiv.sumAssoc L A R.Wire
  let z := ofNative r
  let Q : CProgram ((L ⊕ A) ⊕ R.Wire) := cplace Function.Embedding.inl q
  let I : CProgram ((L ⊕ A) ⊕ R.Wire) := cplace Function.Embedding.inl inv
  let core := Q++z++I++z++Q
  have hc : SeparatedClocks core :=
    separated_append (separated_append (separated_append (separated_append
      (separated_place _ ok) (separated_ofNative _)) (separated_place _ si))
      (separated_ofNative _)) (separated_place _ ok)
  refine ⟨R,cplace e.toEmbedding core,separated_place _ hc,?_,?_,?_⟩
  · refine ⟨-1,by simp,fun ψ => ?_⟩
    rw [← nested_input (A := A) (B := R.Wire) ψ,
      crun_place_equiv _ _ (separated_nativePhase hc)]
    dsimp only [core,Q,I,z]
    have zr (χ : Ket (L ⊕ A)) : crun (ofNative r) (cleanInput χ) =
        cleanInput (zeroReflection χ) := by rw [crun_ofNative,er]
    rw [crun_append,crun_append,crun_append,crun_append,crun_idle_clean _ (separated_nativePhase ok),
      zr,crun_idle_clean _ (separated_nativePhase si),zr,
      crun_idle_clean _ (separated_nativePhase ok),amplify_ket q inv (separated_nativePhase ok) ei U block]
    have neg {X Y : Type} [Fintype Y] (χ : Ket X) :
        cleanInput (A := Y) ((-1 : ℂ) • χ) = (-1 : ℂ) • cleanInput χ := by
      funext x
      simp [cleanInput,Pi.smul_apply,smul_eq_mul,mul_ite]
    rw [neg]
    change (-1 : ℂ) • relabel e (cleanInput (cleanInput _)) = _
    rw [nested_input]
  · have dz : cdepth z = depth r := cdepth_ofNative r
    have dQ : cdepth Q = cdepth q := cplace_depth _ _
    have dI : cdepth I = cdepth inv := cplace_depth _ _
    rw [cplace_depth]
    have append {X : Type} [DecidableEq X] (g h : CProgram X) :
        cdepth (g++h) = cdepth g+cdepth h := List.length_append
    simp only [core,append,dz,dQ,dI]
    omega
  · rw [← Fintype.card_congr e]
    exact wr


/-- The order-two endpoint block has amplitude exactly one half. Its
physical amplification implements any single-wire phase, up to a common
phase, with zero work at the output and angle-independent resources. -/
theorem exact_endpoint_phase :
    ∃ D N : ℕ, ∀ θ : ℝ,
      ∃ (R : Register) (p : CProgram (Unit ⊕ R.Wire)),
        SeparatedClocks p ∧ CClean p (crun (PhaseGradientBlock.unitPhase θ)) ∧
        cdepth p ≤ D ∧ Fintype.card (Unit ⊕ R.Wire) ≤ N := by
  obtain ⟨C,E,A,B,H⟩ := physical_gadget
  obtain ⟨R,q,w,h⟩ := H 1
  obtain ⟨C',E',amp⟩ := amplify_separated
  let W : Register := ⟨Workspace 1 R.Wire,inferInstance,inferInstance⟩
  refine ⟨6*(35*Manuscript.depthBound+123+Arithmetic.incrementDepth)+
    2*(70*Manuscript.depthBound+256),Fintype.card (Unit ⊕ W.Wire)+
    C'*(Fintype.card W.Wire+5)^E',fun θ => ?_⟩
  have ok : NativePhase (unitPhase θ) := by
    intro l hl g hg
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp hg
    trivial
  let U := continuousUnitary (unitPhase θ) ok
  have b (ψ : RegisterKet Unit) : FreshBlocks.block (crun (physical θ q)) ψ.ofLp =
      (2⁻¹ : ℂ) • (U ψ).ofLp := by
    funext x
    have e : x = (fun _ => x ()) := by funext u; cases u; rfl
    rw [e,(h θ).2,Pi.smul_apply,smul_eq_mul,continuousUnitary_apply,unitPhase_action]
    have half : (1-((2 : ℂ)^1)⁻¹) = 2⁻¹ := by norm_num
    rw [half,mul_assoc]
  obtain ⟨S,p,sp,cl,d,wp⟩ := amp (physical θ q) (physical_separated θ q) U b
  refine ⟨⟨W.Wire ⊕ S.Wire,inferInstance,inferInstance⟩,p,sp,?_,?_,wp⟩
  · simpa only [U,continuousUnitary_apply,WithLp.ofLp_toLp] using cl
  · exact d.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (h θ).1) _)

end
end DepthReduction.Exact
