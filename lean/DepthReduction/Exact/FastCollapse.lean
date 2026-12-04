module

public import DepthReduction.Exact.CompilerConsequences

/-! # Independent middle and reflection compression for exact amplification -/

@[expose] public section

namespace DepthReduction.Exact.FastCollapse

open Circuit LocalParallel PhaseHoist Manuscript GeneralizedParallel
open ObliviousAA (RegisterKet)
open Paper.Composition (Register)
open AbsoluteCollapse (PolynomialWidth)

noncomputable section

/-- Compress a native middle on the whole original register. -/
theorem compile_middle (C : DepthCompiler) (D : ℕ) :
    ∃ B E : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : Program W),
      depth p ≤ D → ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Clean q (run p) ∧ depth q ≤ C.hStar ∧
        Fintype.card (W ⊕ R.Wire) ≤ B*(Fintype.card W+4)^E := by
  obtain ⟨B,E,width⟩ := native_spread_width_polynomial C D
  refine ⟨B,E,fun {W} _ _ p dp => ?_⟩
  let A : Register := ⟨Empty,inferInstance,inferInstance⟩
  let body := parallel p ([] : Program Empty)
  have len : depth body ≤ D := by
    rw [show body = parallel p [] from rfl,parallel_depth]
    exact max_le dp (Nat.zero_le _)
  have size : Fintype.card (W ⊕ A.Wire) ≤ Fintype.card W := by
    change Fintype.card (W ⊕ Empty) ≤ _
    rw [Fintype.card_sum,Fintype.card_empty,Nat.add_zero]
  obtain ⟨R,q,h,d,w⟩ := CompilerCompression.native C A body _ (Fintype.card W) D size len (logical_action p)
  exact ⟨R,q,h,d,w.trans (width _)⟩

private theorem stay_clean {X S : Type} [DecidableEq X] [DecidableEq S]
    [Fintype X] [Fintype S] (p : CProgram X) (ok : NativePhase p) :
    CClean (cplace (Function.Embedding.inl : X ↪ X ⊕ S) p) (crun p) :=
  ⟨1,by simp,fun ψ => by rw [one_smul,crun_idle_clean p ok]⟩

private theorem clean_place_wrap {X S : Type} [DecidableEq X] [DecidableEq S]
    [Fintype X] [Fintype S] (before : CProgram X) (middle : CProgram (X ⊕ S))
    (after : CProgram X) (f : Ket X → Ket X)
    (beforeOk : NativePhase before) (afterOk : NativePhase after)
    (hc : CClean middle f) :
    CClean (cplace Function.Embedding.inl before ++ middle ++ cplace Function.Embedding.inl after)
      (crun after ∘ f ∘ crun before) := by
  exact GeneralizedCollapse.clean_shared_append _ _
    (GeneralizedCollapse.clean_shared_append _ _ (stay_clean before beforeOk) hc)
    (stay_clean after afterOk)

/-- Amplification of a hoisted half block. Only three middle calls and
two work-only reflections are compressed. The short exteriors and their
inverses stay outside the compression. -/
theorem amplify_hoisted (C : DepthCompiler) (D : ℕ) :
    ∃ B E : ℕ, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
      (pre post : CProgram (L ⊕ A)) (mid : Program (L ⊕ A)),
      ShortExterior pre → ShortExterior post →
      cdepth pre ≤ 2 → cdepth post ≤ 2 → depth mid ≤ D →
      ∀ (U : RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L),
      (∀ ψ : RegisterKet L, FreshBlocks.block (crun (pre ++ ofNative mid ++ post)) ψ.ofLp =
        (2⁻¹ : ℂ) • (U ψ).ofLp) →
      ∃ (R : Register) (p : CProgram (L ⊕ R.Wire)), NativePhase p ∧
        CClean p (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) ∧ cdepth p ≤ 5*C.hStar+12 ∧
        Fintype.card (L ⊕ R.Wire) ≤ B*(Fintype.card (L ⊕ A)+4)^E := by
  obtain ⟨B,E,compile⟩ := compile_middle C (4*D)
  obtain ⟨G,F,reflection⟩ := zeroReflection_at_compiler_depth C
  let bank (n : ℕ) := B*(n+4)^E+G*(n+4)^F
  have polynomial : PolynomialWidth (fun n => n+bank n) :=
    PolynomialWidth.identity.add
      ((show PolynomialWidth (fun n => B*(n+4)^E) from ⟨B,E,fun _ => le_rfl⟩).add
      (show PolynomialWidth (fun n => G*(n+4)^F) from ⟨G,F,fun _ => le_rfl⟩))
  obtain ⟨B',E',budget⟩ := polynomial
  refine ⟨B',E',fun {L A} _ _ _ _ pre post mid preS postS preD postD md U block => ?_⟩
  let X := L ⊕ A
  let n := Fintype.card X
  let S := Fin (bank n)
  have mcap : depth mid ≤ 4*D := md.trans (by omega)
  have invCap : depth (Inverse.program mid) ≤ 4*D := by
    rw [Inverse.depth_program]
    exact Nat.mul_le_mul_left _ md
  obtain ⟨R,a,ca,da,wa⟩ := compile mid mcap
  obtain ⟨T,b,cb,db,wb⟩ := compile (Inverse.program mid) invCap
  obtain ⟨V,r,dr,cr,wr⟩ := reflection (L := L) (A := A)
  have ar : Fintype.card R.Wire ≤ bank n := by
    rw [Fintype.card_sum (α := L ⊕ A)] at wa
    exact (Nat.le_add_left _ _).trans (wa.trans (Nat.le_add_right ..))
  have br : Fintype.card T.Wire ≤ bank n := by
    rw [Fintype.card_sum (α := L ⊕ A)] at wb
    exact (Nat.le_add_left _ _).trans (wb.trans (Nat.le_add_right ..))
  have rr : Fintype.card V.Wire ≤ bank n := by
    rw [Fintype.card_sum (α := L ⊕ A)] at wr
    exact (Nat.le_add_left _ _).trans (wr.trans (Nat.le_add_left ..))
  obtain ⟨f,fo,fc,fd⟩ := GeneralizedCollapse.fixed_workspace (ofNative a) (nativePhase_ofNative a)
    ((cclean_ofNative a (run mid)).mpr ca) (bank n) ar
  obtain ⟨g,go,gc,gd⟩ := GeneralizedCollapse.fixed_workspace (ofNative b) (nativePhase_ofNative b)
    ((cclean_ofNative b (run (Inverse.program mid))).mpr cb) (bank n) br
  obtain ⟨z,zo,zc,zd⟩ := GeneralizedCollapse.fixed_workspace (ofNative r) (nativePhase_ofNative r)
    ((cclean_ofNative r zeroReflection).mpr cr) (bank n) rr
  let e : X ↪ X ⊕ S := Function.Embedding.inl
  let base := pre ++ ofNative mid ++ post
  let inv := exteriorInverse post ++ ofNative (Inverse.program mid) ++ exteriorInverse pre
  let Fw := cplace e pre ++ f ++ cplace e post
  let Bw := cplace e (exteriorInverse post) ++ g ++ cplace e (exteriorInverse pre)
  have preOk := shortExterior_nativePhase preS
  have postOk := shortExterior_nativePhase postS
  have ipreOk := shortExterior_nativePhase (exteriorInverse_short preS)
  have ipostOk := shortExterior_nativePhase (exteriorInverse_short postS)
  have baseOk : NativePhase base := nativePhase_append
    (nativePhase_append preOk (nativePhase_ofNative mid)) postOk
  have fOk : NativePhase Fw := nativePhase_append (nativePhase_append (nativePhase_place e preOk) fo)
    (nativePhase_place e postOk)
  have bOk : NativePhase Bw := nativePhase_append (nativePhase_append (nativePhase_place e ipostOk) go)
    (nativePhase_place e ipreOk)
  have cf : CClean Fw (crun base) := by
    have action : crun base = crun post ∘ run mid ∘ crun pre := by
      funext ψ; simp only [base,crun_append,crun_ofNative,Function.comp_apply]
    rw [action]
    exact clean_place_wrap _ _ _ _ preOk postOk fc
  have cb' : CClean Bw (crun inv) := by
    have action : crun inv = crun (exteriorInverse pre) ∘ run (Inverse.program mid) ∘ crun (exteriorInverse post) := by
      funext ψ; simp only [inv,crun_append,crun_ofNative,Function.comp_apply]
    rw [action]
    exact clean_place_wrap _ _ _ _ ipostOk ipreOk gc
  have cancel (ψ : Ket X) : crun inv (crun base ψ) = ψ := by
    simp only [inv,base,crun_append,crun_ofNative]
    rw [exteriorInverse_cancel post postS,Inverse.cancel,exteriorInverse_cancel pre preS]
  let core := Fw++z++Bw++z++Fw
  let layout := Equiv.sumAssoc L A S
  let out := cplace layout.toEmbedding core
  let R' : Register := ⟨A ⊕ S,inferInstance,inferInstance⟩
  have coreOk : NativePhase core := nativePhase_append
    (nativePhase_append (nativePhase_append (nativePhase_append fOk zo) bOk) zo) fOk
  have exactCore := GeneralizedCollapse.clean_shared_append _ _
    (GeneralizedCollapse.clean_shared_append _ _
      (GeneralizedCollapse.clean_shared_append _ _
        (GeneralizedCollapse.clean_shared_append _ _ cf zc) cb') zc) cf
  obtain ⟨phase,hphase,action⟩ := exactCore
  refine ⟨R',out,nativePhase_place _ coreOk,?_,?_,?_⟩
  · refine ⟨phase*(-1),by simp [hphase],fun ψ => ?_⟩
    rw [← nested_input (A := A) (B := S) ψ,crun_place_equiv _ _ coreOk,action]
    simp only [Function.comp_apply]
    rw [amplify_ket base inv baseOk cancel U block,Manuscript.cleanInput_smul]
    change phase • ((-1 : ℂ) • relabel layout (cleanInput (cleanInput _))) = _
    rw [nested_input,smul_smul]
  · have fd' : cdepth f ≤ C.hStar := fd.le.trans (by rw [cdepth_ofNative]; exact da)
    have gd' : cdepth g ≤ C.hStar := gd.le.trans (by rw [cdepth_ofNative]; exact db)
    have zd' : cdepth z ≤ C.hStar := zd.le.trans (by rw [cdepth_ofNative]; exact dr)
    have app {I : Type} [DecidableEq I] (a b : CProgram I) : cdepth (a++b) = cdepth a+cdepth b :=
      List.length_append
    simp only [out,core,Fw,Bw,app,cplace_depth,exteriorInverse_depth]
    omega
  · change Fintype.card (L ⊕ (A ⊕ S)) ≤ _
    rw [← Fintype.card_congr layout,Fintype.card_sum (α := X),Fintype.card_fin]
    exact budget n

/-- Split the one-wire attenuation so its trailing Hadamard belongs to
the native middle. The leading Hadamard and the phase retain their
clock positions when zipped with the hoisted private exteriors. -/
theorem attenuation_block {W : Type} [Fintype W] [DecidableEq W]
    (p : ℝ) (hp : (1/2 : ℝ) ≤ p) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∃ b : Block (∅ : Finset W) LinearMap.id (z*((1/(2*p) : ℝ) : ℂ)),
        Fintype.card b.work.Wire = 1 ∧ cdepth b.parts.mid = 1 := by
  obtain ⟨t,z,hz,coeff⟩ := attenuation_coefficient p hp
  let R : Register := ⟨Fin 1,inferInstance,inferInstance⟩
  let e : Fin 1 ↪ W ⊕ Fin 1 := Function.Embedding.inr
  let pre := PhaseGradientBlock.prepare 1 (-t)
  let mid := ofNative ([SignedCube.uniformLayer] : Program (Fin 1))
  have on (q : CProgram (Fin 1)) : OnWires (cplace e q) (workspace ∅ R.Wire) := by
    intro l hl g hg
    apply (onWires_place e q l hl g hg).trans
    intro j hj
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    exact workspace_inr ∅ j
  let parts : Pieces (∅ : Finset W) R :=
    ⟨cplace e pre,cplace e mid,[],on _,on _,by simp [OnWires],
      nativePhase_place _ (shortExterior_nativePhase (prepare_short 1 (-t))),
      test_place _ (test_ofNative _),nativePhase_ofNative [],
      by rw [cplace_depth,PhaseGradientBlock.prepare_depth],
      by simp [cdepth],shortExterior_place _ (prepare_short 1 (-t)),by simp [ShortExterior]⟩
  refine ⟨z,hz,⟨R,parts,?_⟩,?_,?_⟩
  · intro ψ
    have eq : parts.program = Attenuation.onWork (L := W) t := by
      unfold Pieces.program Attenuation.onWork Attenuation.sandwich
      have ee : Function.Embedding.inl.trans (Equiv.sumComm (Fin 1) W).toEmbedding = e :=
        Function.Embedding.ext (fun _ => rfl)
      rw [ee,place_append]
      rfl
    rw [eq,Attenuation.onWork_block,coeff]
    rfl
  · simp [R]
  · change cdepth (cplace e mid) = 1
    rw [cplace_depth]
    rfl

open AbsoluteCollapse in
/-- Native/phase collapse at the shared compiler cap with one
attenuation work bit and polynomial total workspace at each source
depth. The physical output is allowed one common phase. -/
theorem native_phase_fast (C : DepthCompiler) (d : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W), NativePhase p → cdepth p ≤ d →
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)), NativePhase q ∧
        CClean q (crun p) ∧ cdepth q ≤ 5*C.hStar+12 ∧
        MagicNormalization.nativeTDepth q ≤ 5*C.hStar+12 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P*(Fintype.card W+4)^Q := by
  obtain ⟨A,B,S,T,hoist⟩ := hoist_program_uniform
  obtain ⟨F,G,amp⟩ := amplify_hoisted C (max 1 (middleDepth*d))
  let work (n : ℕ) := n + d*n*gadgetWidth A B S T (d*n+1)+1
  let dim := PolynomialWidth.identity
  let const := PolynomialWidth.constant
  have prod : PolynomialWidth (fun n => d*n) := (const d).mul dim
  have workPol : PolynomialWidth work :=
    (dim.add (prod.mul ((gadgetWidth_polynomial A B S T).comp (prod.add (const 1))))).add (const 1)
  have finalPol : PolynomialWidth (fun n => F*(n+4)^G) := ⟨F,G,fun _ => le_rfl⟩
  obtain ⟨P,Q,hPQ⟩ := finalPol.comp workPol
  refine ⟨P,Q,fun {W} _ _ p ok hd => ?_⟩
  let n := Fintype.card W
  let k := d*n+1
  let s := circuitPhases p
  have hs : s ≤ d*n := (circuitPhases_le p ok).trans (Nat.mul_le_mul_right _ hd)
  have hk : 2*s ≤ 2^k := by
    change 2*s ≤ 2^(d*n+1)
    rw [pow_succ,Nat.mul_comm (2^(d*n))]
    exact Nat.mul_le_mul_left _ (hs.trans Nat.lt_two_pow_self.le)
  let prob : ℝ := (1-((2 : ℝ)^k)⁻¹)^s
  have half : (1/2 : ℝ) ≤ prob := by
    have hh := PhaseGradientBlock.success_amplitude_ge_half (M := 2^k) (by positivity) hk
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh
  have aEq : (prob : ℂ) = amplitude k ^ circuitPhases p := by
    simp only [prob,s,amplitude,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_inv,Complex.ofReal_ofNat]
  obtain ⟨b,bw,bd⟩ := hoist k p ok
  obtain ⟨z,hz,t,tw,td⟩ := attenuation_block (W := W) prob half
  obtain ⟨r,rw,rd⟩ := b.combine t true (by simp)
  let U := (continuousUnitary p ok).trans (phaseIsometry z hz)
  have target (ψ : RegisterKet W) : (U ψ).ofLp = z • crun p ψ.ofLp := by
    change z • (continuousUnitary p ok ψ).ofLp = _
    rw [continuousUnitary_apply]
  have rSize : Fintype.card (W ⊕ r.work.Wire) ≤ work n := by
    rw [Fintype.card_sum,rw,tw]
    unfold work
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (bw.trans (Nat.mul_le_mul_right _ hs)) _) 1
  have rdepth : cdepth r.parts.mid ≤ max 1 (middleDepth*d) := by
    apply rd.trans
    simp only [ite_true]
    rw [td]
    exact (max_le_max_right 1 (bd.trans (Nat.mul_le_mul_left _ hd))).trans_eq (max_comm ..)
  obtain ⟨m,hm⟩ := native_extract r.parts.mid r.parts.midOK
  have md : depth m ≤ max 1 (middleDepth*d) := by
    rw [← cdepth_ofNative,hm]
    exact rdepth
  have block (ψ : RegisterKet W) : FreshBlocks.block (crun (r.parts.pre++ofNative m++r.parts.post)) ψ.ofLp =
      (2⁻¹ : ℂ) • (U ψ).ofLp := by
    rw [hm,← Pieces.program,r.zero,target,LinearMap.comp_apply,LinearMap.id_apply,smul_smul,← aEq,
      crunLinear_apply]
    congr 1
    have neq : (prob : ℂ) ≠ 0 := by exact_mod_cast (by linarith : prob ≠ 0)
    push_cast
    field_simp
  obtain ⟨R,q,qo,hq,dq,wq⟩ := amp r.parts.pre r.parts.post m r.parts.preShort r.parts.postShort
    r.parts.preDepth r.parts.postDepth md U block
  have h : CClean q (crun p) := by
    obtain ⟨u,hu,act⟩ := hq
    refine ⟨u*z,by rw [norm_mul,hu,hz,mul_one],fun ψ => ?_⟩
    rw [act]
    change u • cleanInput (U (WithLp.toLp 2 ψ)).ofLp = _
    rw [target,WithLp.ofLp_toLp,Manuscript.cleanInput_smul,smul_smul]
  exact ⟨R,q,qo,h,dq,(MagicNormalization.nativeTDepth_le _).trans dq,
    wq.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right rSize 4) _)).trans (hPQ n))⟩

/-- The optimized native/phase collapse achieves the 736-clock
depth cap (5 * 144 + 16), with a matching native T-clock bound. -/
theorem native_phase_736 (d : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W), NativePhase p → cdepth p ≤ d →
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)), NativePhase q ∧
        CClean q (crun p) ∧ cdepth q ≤ 736 ∧ MagicNormalization.nativeTDepth q ≤ 736 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P*(Fintype.card W+4)^Q := by
  obtain ⟨P,Q,build⟩ := native_phase_fast DepthCompiler.direct144 d
  refine ⟨P,Q,fun p ok dp => ?_⟩
  obtain ⟨R,q,qo,h,d,t,w⟩ := build p ok dp
  have cap : 5*DepthCompiler.direct144.hStar+12 ≤ 736 := by decide
  exact ⟨R,q,qo,h,d.trans cap,t.trans cap,w⟩

open AbsoluteCollapse in
/-- Normalize arbitrary exact two-port and generalized control gates
before the fast collapse. The normalization depth enters only the
polynomial width exponent. -/
theorem generalized_736 (d : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W), Generalized p → cdepth p ≤ d →
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)), NativePhase q ∧
        CClean q (crun p) ∧ cdepth q ≤ 736 ∧ MagicNormalization.nativeTDepth q ≤ 736 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P*(Fintype.card W+4)^Q := by
  obtain ⟨C,E,normalize⟩ := GeneralizedCollapse.compile_generalized_uniform
  obtain ⟨P',Q',fast⟩ := native_phase_736 (generalizedDepth*d)
  let width (n : ℕ) := n+n*(C*(n+4)^E)
  let v := PolynomialWidth.identity
  let const := PolynomialWidth.constant
  have widthPol : PolynomialWidth width :=
    v.add (v.mul ((const C).mul ((v.add (const 4)).pow E)))
  have fastPol : PolynomialWidth (fun n => P'*(n+4)^Q') := ⟨P',Q',fun _ => le_rfl⟩
  obtain ⟨P,Q,cap⟩ := fastPol.comp widthPol
  refine ⟨P,Q,fun {W} _ _ p ok hd => ?_⟩
  let S : Register := ⟨Fin (Fintype.card W*(C*(Fintype.card W+4)^E)),inferInstance,inferInstance⟩
  obtain ⟨m,mo,mc,md⟩ := normalize p ok
  obtain ⟨R,q,qo,qc,qd,_,qw⟩ := fast m mo (md.trans (Nat.mul_le_mul_left _ hd))
  let e := Equiv.sumAssoc W S.Wire R.Wire
  let out := cplace e.toEmbedding q
  have od : cdepth out ≤ 736 := (cplace_depth _ _).le.trans qd
  refine ⟨S.sum R,out,nativePhase_place _ qo,nested_clean m q qo mc qc,od,
    (MagicNormalization.nativeTDepth_le out).trans od,?_⟩
  change Fintype.card (W ⊕ (S.Wire ⊕ R.Wire)) ≤ _
  rw [← Fintype.card_congr e]
  exact qw.trans (by simpa only [S,Fintype.card_sum (α := W),Fintype.card_fin,width] using cap (Fintype.card W))

open AbsoluteCollapse in
/-- Arbitrarily long Clifford separators are lowered before the fast
collapse. The width constants depend on the input magic level alone. -/
theorem magic_736 (k : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W), MagicLevel p k →
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)), NativePhase q ∧
        CClean q (crun p) ∧ cdepth q ≤ 736 ∧ MagicNormalization.nativeTDepth q ≤ 736 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P*(Fintype.card W+4)^Q := by
  obtain ⟨P',Q',fast⟩ := native_phase_736 (2*MagicExactCollapse.depthEnvelope k)
  let width (n : ℕ) := n+(k+1)*MagicExactCollapse.cliffordWidth n
  let v := PolynomialWidth.identity
  let const := PolynomialWidth.constant
  have widthPol : PolynomialWidth width :=
    v.add ((const (k+1)).mul (((const 69).mul v).add ((const 86).mul (v.pow 2))))
  have fastPol : PolynomialWidth (fun n => P'*(n+4)^Q') := ⟨P',Q',fun _ => le_rfl⟩
  obtain ⟨P,Q,cap⟩ := fastPol.comp widthPol
  refine ⟨P,Q,fun {W} _ _ p h => ?_⟩
  obtain ⟨S,m,mo,mc,_,md,_,mw⟩ := MagicExactCollapse.exact_magic_collapse p k h
  obtain ⟨R,q,qo,qc,qd,_,qw⟩ := fast m mo md
  let e := Equiv.sumAssoc W S.Wire R.Wire
  let out := cplace e.toEmbedding q
  have od : cdepth out ≤ 736 := (cplace_depth _ _).le.trans qd
  refine ⟨S.sum R,out,nativePhase_place _ qo,nested_clean m q qo mc qc,od,
    (MagicNormalization.nativeTDepth_le out).trans od,?_⟩
  change Fintype.card (W ⊕ (S.Wire ⊕ R.Wire)) ≤ _
  rw [← Fintype.card_congr e]
  exact qw.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right mw 4) _)).trans (cap _))

/-- A physical circuit of depth 736 has an exact separated presentation
at magic level 736, at the cost of up to two clocks per original clock. -/
theorem separated_magic_736 {W : Type} [DecidableEq W]
    (p : CProgram W) (ok : NativePhase p) (dep : cdepth p ≤ 736) :
    ∃ q : CProgram W, NativePhase q ∧ MagicLevel q 736 ∧ cdepth q ≤ 1472 ∧
      ∀ ψ, crun q ψ = crun p ψ := by
  obtain ⟨q,qo,⟨m,st,eq⟩,d,act⟩ := MagicNormalization.magic_of_nativePhase p ok
  exact ⟨q,qo,⟨m,st.trans dep,eq⟩,d.trans (Nat.mul_le_mul_left 2 dep),act⟩

/-- The work bank is reused after each exact source block. The serial
coefficient stays 736 for every fixed source block-depth bound. -/
theorem serial_736 (c : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : CProgram W),
      Generalized p → ∀ f : ℕ, cdepth p ≤ c*f →
      ∃ q : CProgram (W ⊕ Fin (P*(Fintype.card W+4)^Q)),
        NativePhase q ∧ CClean q (crun p) ∧ cdepth q ≤ 736*f := by
  obtain ⟨P,Q,build⟩ := generalized_736 c
  refine ⟨P,Q,fun {W} _ _ p ok f len => ?_⟩
  let w := P*(Fintype.card W+4)^Q
  induction f generalizing p with
  | zero =>
    have eq : p = [] := List.length_eq_zero_iff.mp (by simpa [cdepth] using len)
    subst p
    exact ⟨[],nativePhase_ofNative [],⟨1,by simp,fun ψ => by simp [crun]⟩,Nat.zero_le _⟩
  | succ f ih =>
    have takeOk : Generalized (p.take c) := fun l hl => ok l (List.mem_of_mem_take hl)
    have dropOk : Generalized (p.drop c) := fun l hl => ok l (List.mem_of_mem_drop hl)
    have takeD : cdepth (p.take c) ≤ c := by simp [cdepth]
    have dropD : cdepth (p.drop c) ≤ c*f := by
      simp only [cdepth,List.length_drop] at *
      rw [Nat.mul_succ] at len
      omega
    obtain ⟨R,a,ao,ac,ad,_,aw⟩ := build (p.take c) takeOk takeD
    have fit : Fintype.card R.Wire ≤ w := by
      rw [Fintype.card_sum] at aw
      exact (Nat.le_add_left ..).trans aw
    obtain ⟨q,qo,qc,qd⟩ := GeneralizedCollapse.fixed_workspace a ao ac w fit
    obtain ⟨r,ro,rc,rd⟩ := ih (p.drop c) dropOk dropD
    refine ⟨q++r,nativePhase_append qo ro,?_,?_⟩
    · have sem : crun p = crun (p.drop c) ∘ crun (p.take c) := by
        funext ψ
        change crun p ψ = crun (p.drop c) (crun (p.take c) ψ)
        rw [← crun_append,List.take_append_drop]
      rw [sem]
      exact GeneralizedCollapse.clean_shared_append q r qc rc
    · rw [show cdepth (q++r) = cdepth q+cdepth r from List.length_append,qd,Nat.mul_succ]
      omega

end
end DepthReduction.Exact.FastCollapse
