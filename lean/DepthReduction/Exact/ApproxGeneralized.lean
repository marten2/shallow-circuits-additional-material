module

public import DepthReduction.Exact.ApproxFamilies
public import DepthReduction.Exact.AbsoluteCollapse
public import DepthReduction.Manuscript.BoundedCollapse
public import DepthReduction.Exact.MagicExactCollapse

/-! # Approximate collapse with fresh work for each source block -/

@[expose] public section

namespace DepthReduction.Exact.ApproxGeneralized

open Circuit Manuscript ObliviousAA ApproxFamilies LocalNormalization
open GeneralizedParallel (Generalized generalizedDepth)
open Paper.Composition (Register)

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

private def sourceLinear (p : CProgram W) : RegisterKet W →ₗ[ℂ] RegisterKet W :=
  let e := WithLp.linearEquiv 2 ℂ (Ket W)
  e.symm.toLinearMap.comp ((crunLinear p).comp e.toLinearMap)

omit [Fintype W] in
private theorem sourceLinear_apply (p : CProgram W) (x : RegisterKet W) :
    (sourceLinear p x).ofLp = crun p x.ofLp := crunLinear_apply _ _

/-- Adjoin the exact normalizer's zero register to the approximate
block's workspace and restrict its input and target to the original
logical wires. The normalizer contributes only one common phase. -/
theorem restrict_block {A : Type} [Fintype A] [DecidableEq A]
    (p : CProgram W) (m : CProgram (W ⊕ A))
    (exactm : CClean m (crun p)) (b : FreshBlock (W ⊕ A))
    (target : ∀ x, (b.ideal x).ofLp = crun m x.ofLp) :
    ∃ b' : FreshBlock W, (∀ x, (b'.ideal x).ofLp = crun p x.ofLp) ∧
      b'.error = b.error ∧ depth b'.program = depth b.program ∧
      Fintype.card b'.work.Wire = Fintype.card A + Fintype.card b.work.Wire := by
  obtain ⟨z,hz,act⟩ := exactm
  let J := cleanEmbedding W A
  have carry (x : RegisterKet W) : b.ideal (J x) = z • J (sourceLinear p x) := by
    apply WithLp.ofLp_injective
    change (b.ideal (J x)).ofLp = z • (J (sourceLinear p x)).ofLp
    rw [target,show (J x).ofLp = cleanInput x.ofLp from funext (cleanEmbedding_apply x),act]
    rw [show (J (sourceLinear p x)).ofLp = cleanInput (sourceLinear p x).ofLp from
      funext (cleanEmbedding_apply _),sourceLinear_apply]
  let U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W :=
    ⟨sourceLinear p,fun x => by
      have h := congrArg norm (carry x)
      rw [b.ideal.norm_map,J.norm_map,norm_smul,hz,one_mul,J.norm_map] at h
      exact h.symm⟩
  let B := b.work.Wire
  have h : ApproxOn ((cleanEmbedding (W ⊕ A) B).comp J)
      b.program U.toContinuousLinearMap b.error := by
    obtain ⟨w,hw,err⟩ := b.approximate.pointwise
    refine ⟨w*z,by rw [norm_mul,hw,hz,mul_one],?_⟩
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans b.approximate.choose_spec.2)
    intro x
    let K := cleanEmbedding (W ⊕ A) B
    change ‖nativeIsometry b.program (K (J x)) - (w*z) • K (J (sourceLinear p x))‖ ≤ b.error * ‖x‖
    have e := err (J x)
    change ‖nativeIsometry b.program (K (J x)) - w • K (b.ideal (J x))‖ ≤ b.error * ‖J x‖ at e
    rw [carry,map_smul,smul_smul,J.norm_map] at e
    exact e
  let R : Register := ⟨A,inferInstance,inferInstance⟩
  let e := (Equiv.sumCongr (Equiv.refl (W ⊕ A)) (Equiv.refl B)).trans (Equiv.sumAssoc W A B)
  have he : ApproxOn ((cleanEmbedding (W ⊕ A) B).comp
      ((wireIsometry (Equiv.refl (W ⊕ A))).comp J)) b.program U.toContinuousLinearMap b.error := h
  refine ⟨⟨R.sum b.work,b.program.map (Layer.rename e.toEmbedding),U,b.error,
    he.unindex_work (Equiv.refl (W ⊕ A))⟩,sourceLinear_apply p,rfl,List.length_map _,Fintype.card_sum⟩

/-- Compress one generalized block through the exact native/phase
normalizer, followed by bounded synthesis and the (h_*) compiler. -/
theorem collapse_normalized_block {A : Type} [Fintype A] [DecidableEq A]
    (vas : VasconcelosBounded) (p : CProgram W) (m : CProgram (W ⊕ A))
    (ok : NativePhase m) (exactm : CClean m (crun p))
    (s d : ℕ) (hs : d*Fintype.card (W ⊕ A) ≤ s) (hd : cdepth m ≤ d)
    (δ : ℝ) (pos : 0 < δ) (small : δ < 1) :
    ∃ b : FreshBlock W, (∀ x, (b.ideal x).ofLp = crun p x.ofLp) ∧
      b.error ≤ s*δ ∧ depth b.program ≤ Assembly.depthBound ∧
      Fintype.card b.work.Wire ≤ Fintype.card A +
        vas.blockWidth s d δ (Fintype.card (W ⊕ A)) := by
  have support := asSites_bounded m ok
  have depthm : cdepth (asSites m) ≤ d := (List.length_map _).le.trans hd
  have sites : synthesisSites (asSites m) ≤ s :=
    support.sites_le.trans ((Nat.mul_le_mul_right _ depthm).trans hs)
  obtain ⟨b,be,ee,bd,bw⟩ := support.collapse_clean vas δ pos small sites depthm
  obtain ⟨b',he,es,ds,ws⟩ := restrict_block p m exactm b
    (fun x => (be x).trans (asSites_exact m x.ofLp))
  refine ⟨b',he,?_,ds.trans_le bd,ws.trans_le (Nat.add_le_add_left bw _)⟩
  rw [es,ee]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sites) pos.le


open AbsoluteCollapse (PolynomialWidth nativeWidth_polynomial)

private theorem pure_power {f : ℕ → ℕ} (h : PolynomialWidth f) :
    ∃ b : ℕ, ∀ n : ℕ, f n+1 ≤ (n+2)^b := by
  obtain ⟨C,E,hf⟩ := h.add (PolynomialWidth.constant 1)
  refine ⟨C+2*E,fun n => (hf n).trans ?_⟩
  have two : 2 ≤ n+2 := by omega
  have shift : n+4 ≤ (n+2)^2 := by nlinarith
  calc
    _ ≤ (n+2)^C*((n+2)^2)^E :=
      Nat.mul_le_mul ((Nat.lt_two_pow_self (n := C)).le.trans (Nat.pow_le_pow_left two C))
        (Nat.pow_le_pow_left shift E)
    _ = _ := by rw [pow_add,pow_mul]

private theorem build_blocks (vas : VasconcelosBounded) (ps : List (CProgram W))
    (d N s : ℕ) (site : d*N ≤ s) (δ : ℝ) (pos : 0 < δ) (small : δ < 1)
    (norm : ∀ p ∈ ps, ∃ (R : Register) (m : CProgram (W ⊕ R.Wire)),
      NativePhase m ∧ CClean m (crun p) ∧ cdepth m ≤ d ∧ Fintype.card (W ⊕ R.Wire) ≤ N) :
    ∃ bs : List (FreshBlock W), bs.length = ps.length ∧
      (∀ x, (FreshBlock.idealRun bs x).ofLp = crun ps.flatten x.ofLp) ∧
      (∀ b ∈ bs, b.error ≤ s*δ ∧ depth b.program ≤ Assembly.depthBound ∧
        Fintype.card b.work.Wire ≤ N+vas.blockWidth s d δ N) := by
  induction ps with
  | nil => exact ⟨[],rfl,fun _ => rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨R,m,mo,mc,md,mw⟩ := norm p List.mem_cons_self
    obtain ⟨b,be,bd,bl,bw⟩ := collapse_normalized_block vas p m mo mc s d
      ((Nat.mul_le_mul_left d mw).trans site) md δ pos small
    obtain ⟨bs,len,eq,rest⟩ := ih (fun q hq => norm q (List.mem_cons_of_mem _ hq))
    refine ⟨b::bs,by simp [len],?_,?_⟩
    · intro x
      change (FreshBlock.idealRun bs (b.ideal x)).ofLp = crun (p++ps.flatten) x.ofLp
      rw [eq,be]; exact (List.foldl_append ..).symm
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hh
      · refine ⟨bd,bl,bw.trans (Nat.add_le_add ?_ ?_)⟩
        · exact (by simp [Fintype.card_sum] : Fintype.card R.Wire ≤ Fintype.card (W ⊕ R.Wire)).trans mw
        · unfold VasconcelosBounded.blockWidth Assembly.mainPolynomial
          dsimp only
          gcongr
      · exact rest q hh

/-- Uniform compilation for bounded-depth blocks with exact polynomial
width native/phase normalizers. Approximate blocks have distinct work
registers, including those introduced by their normalizers. -/
theorem normalized_blocks_family (vas : VasconcelosBounded) (a b w d : ℕ)
    (N : ℕ → ℕ) (widthN : PolynomialWidth N) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (ps : List (CProgram W)) (ε : ℝ), 0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a →
      ps.length ≤ (n+2)^b → Fintype.card W ≤ (n+2)^w →
      (∀ p ∈ ps, ∃ (R : Register) (m : CProgram (W ⊕ R.Wire)),
        NativePhase m ∧ CClean m (crun p) ∧ cdepth m ≤ d ∧ Fintype.card (W ⊕ R.Wire) ≤ N n) →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
        (∀ x, (U x).ofLp = crun ps.flatten x.ofLp) ∧
        CleanApprox q U.toContinuousLinearMap (ε/2) ∧ CleanChannelApprox q U ε ∧
        depth q ≤ ps.length*Assembly.depthBound ∧ Fintype.card (W ⊕ R.Wire) ≤ C*(n+4)^E := by
  let f (n : ℕ) := (n+2)^b
  let s (n : ℕ) := d*N n
  let v := PolynomialWidth.identity
  let const := PolynomialWidth.constant
  have polyf : PolynomialWidth f := (v.add (const 2)).pow b
  have polys : PolynomialWidth s := (const d).mul widthN
  obtain ⟨B,hB⟩ := pure_power (polyf.mul polys)
  obtain ⟨M,F,modwidth⟩ := vas.moduleWidth_of_inversePolynomial (a+B+1)
  let m (n : ℕ) := M*(n+2)^F
  have polym : PolynomialWidth m := (const M).mul ((v.add (const 2)).pow F)
  let width (n : ℕ) := N n + AbsoluteBlock.nativeWidth (N n+s n*m n) (d*Assembly.depthBound)
  have polyWidth : PolynomialWidth width :=
    widthN.add ((nativeWidth_polynomial (d*Assembly.depthBound)).comp (widthN.add (polys.mul polym)))
  obtain ⟨C,E,cap⟩ := ((v.add (const 2)).pow w).add (polyf.mul polyWidth)
  refine ⟨C,E,?_⟩
  intro n W _ _ ps ε ep es ei len logical norm
  let count := f n*s n
  let δ := synthesisTolerance count ε
  obtain ⟨pos,small,err⟩ := synthesisTolerance_bounds count ep es
  have casts : (count : ℝ)+1 ≤ ((n : ℝ)+2)^B := by exact_mod_cast hB n
  have hm := modwidth n δ pos (synthesisTolerance_inv_bound n count a B ep ei casts)
  obtain ⟨bs,bn,act,hbs⟩ := build_blocks vas ps d (N n) (s n) le_rfl δ pos small norm
  have bw : ∀ x ∈ bs, Fintype.card x.work.Wire ≤ width n := by
    intro x hx
    apply (hbs x hx).2.2.trans
    apply Nat.add_le_add_left
    apply AbsoluteBlock.nativeWidth_mono _ le_rfl
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _
  obtain ⟨R,q,h,dep,work⟩ := FreshBlock.fixed_depth_schedule bs (width n)
    (fun x hx => (hbs x hx).2.1) bw
  have total : (bs.map FreshBlock.error).sum ≤ ε/2 := by
    have every : ∀ t ∈ bs.map FreshBlock.error, t ≤ (s n : ℝ)*δ := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact (hbs x hx).1
    have e := List.sum_le_length_nsmul _ _ every
    rw [List.length_map,bn,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul] at e
    exact e.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right (s n) len) pos.le).trans err)
  have app := h.mono total
  refine ⟨R,q,FreshBlock.idealRun bs,act,app,cleanApprox_channels q _ _ ε app (by linarith),bn ▸ dep,?_⟩
  rw [Fintype.card_sum]
  exact (Nat.add_le_add logical (work.trans (Nat.mul_le_mul_right _ (bn.trans_le len)))).trans (cap n)

omit [Fintype W] in
private theorem cut (p : CProgram W) (c f : ℕ) (h : cdepth p ≤ c*f) :
    ∃ ps : List (CProgram W), ps.flatten = p ∧ ps.length = f ∧
      ∀ q ∈ ps, cdepth q ≤ c ∧ ∀ l ∈ q, l ∈ p := by
  induction f generalizing p with
  | zero =>
    have hp : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (by simpa only [Nat.mul_zero,cdepth] using h))
    exact ⟨[],hp.symm,rfl,by simp⟩
  | succ f ih =>
    have d : cdepth (p.drop c) ≤ c*f := by
      change p.length ≤ c*(f+1) at h
      rw [cdepth,List.length_drop]
      rw [Nat.mul_succ] at h
      omega
    obtain ⟨ps,flat,len,small⟩ := ih (p.drop c) d
    refine ⟨p.take c::ps,by simp only [List.flatten_cons,flat,List.take_append_drop],
      by simp [len],?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨by simp [cdepth],fun _ hl => List.mem_of_mem_take hl⟩
    · exact ⟨(small q hq).1,fun l hl => List.mem_of_mem_drop ((small q hq).2 l hl)⟩

/-- Manuscript cor:general-collapse. The width constants may depend on
the fixed block cap. The output depth multiplier is the manuscript's
absolute constant, and each approximate block has its own work. -/
theorem general_collapse_family (vas : VasconcelosBounded) (a b w c : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (f : ℕ) (ε : ℝ), Generalized p → cdepth p ≤ c*f →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → f ≤ (n+2)^b → Fintype.card W ≤ (n+2)^w →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
        (∀ x, (U x).ofLp = crun p x.ofLp) ∧
        CleanApprox q U.toContinuousLinearMap (ε/2) ∧ CleanChannelApprox q U ε ∧
        depth q ≤ f*Assembly.depthBound ∧ Fintype.card (W ⊕ R.Wire) ≤ C*(n+4)^E := by
  obtain ⟨C₀,E₀,normalize⟩ := GeneralizedCollapse.compile_generalized_uniform
  let L (n : ℕ) := (n+2)^w
  let N (n : ℕ) := L n + L n*(C₀*(L n+4)^E₀)
  let cst := PolynomialWidth.constant
  have pL : PolynomialWidth L := (PolynomialWidth.identity.add (cst 2)).pow w
  have pn : PolynomialWidth N := pL.add (pL.mul ((cst C₀).mul ((pL.add (cst 4)).pow E₀)))
  obtain ⟨C,E,H⟩ := normalized_blocks_family vas a b w (generalizedDepth*c) N pn
  refine ⟨C,E,?_⟩
  intro n W _ _ p f ε ok small ep es ei hf hw
  obtain ⟨ps,flat,len,block⟩ := cut p c f small
  have localNorm : ∀ u ∈ ps, ∃ (R : Register) (m : CProgram (W ⊕ R.Wire)),
      NativePhase m ∧ CClean m (crun u) ∧ cdepth m ≤ generalizedDepth*c ∧
        Fintype.card (W ⊕ R.Wire) ≤ N n := by
    intro u hu
    obtain ⟨m,mo,mc,md⟩ := normalize u (fun l hl => ok l ((block u hu).2 l hl))
    let R : Register := ⟨Fin (Fintype.card W*(C₀*(Fintype.card W+4)^E₀)),inferInstance,inferInstance⟩
    refine ⟨R,m,mo,mc,md.trans (Nat.mul_le_mul_left _ (block u hu).1),?_⟩
    change Fintype.card (W ⊕ Fin _) ≤ _
    rw [Fintype.card_sum,Fintype.card_fin]
    unfold N
    gcongr
  rw [← flat,← len]
  exact H n ps ε ep es ei (len.trans_le hf) hw localNorm


/-- The constant-depth generalized-gate part of the magic-hierarchy
corollary is the single-block case of the serial theorem. -/
theorem approximate_qac_family (vas : VasconcelosBounded) (a w c : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), Generalized p → cdepth p ≤ c →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → Fintype.card W ≤ (n+2)^w →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
        (∀ x, (U x).ofLp = crun p x.ofLp) ∧ CleanApprox q U.toContinuousLinearMap (ε/2) ∧
        CleanChannelApprox q U ε ∧ depth q ≤ Assembly.depthBound ∧
        Fintype.card (W ⊕ R.Wire) ≤ C*(n+4)^E := by
  obtain ⟨C,E,H⟩ := general_collapse_family vas a 0 w c
  refine ⟨C,E,?_⟩
  intro n W _ _ p ε hp dep ep es inv hw
  simpa only [one_mul] using H n p 1 ε hp (by rwa [Nat.mul_one]) ep es inv (by simp) hw

/-- Collapse any fixed two-local magic level, including sources with
arbitrarily long Clifford prefixes. The native output has at most
(h_*) clocks containing T gates. -/
theorem approximate_magic_family (vas : VasconcelosBounded) (a w k : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), MagicLevel p k →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → Fintype.card W ≤ (n+2)^w →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
        (∀ x, (U x).ofLp = crun p x.ofLp) ∧ CleanApprox q U.toContinuousLinearMap (ε/2) ∧
        CleanChannelApprox q U ε ∧ depth q ≤ Assembly.depthBound ∧
        MagicNormalization.nativeTDepth (ofNative q) ≤ Assembly.depthBound ∧
        Fintype.card (W ⊕ R.Wire) ≤ C*(n+4)^E := by
  let L (n : ℕ) := (n+2)^w
  let N (n : ℕ) := L n + (k+1)*MagicExactCollapse.cliffordWidth (L n)
  let cst := PolynomialWidth.constant
  have pL : PolynomialWidth L := (PolynomialWidth.identity.add (cst 2)).pow w
  have pn : PolynomialWidth N := pL.add ((cst (k+1)).mul
    (((cst 69).mul pL).add ((cst 86).mul (pL.pow 2))))
  obtain ⟨C,E,H⟩ := normalized_blocks_family vas a 0 w (2*MagicExactCollapse.depthEnvelope k) N pn
  refine ⟨C,E,?_⟩
  intro n W _ _ p ε hp ep es inv hw
  have normalizer : ∀ u ∈ [p], ∃ (R : Register) (m : CProgram (W ⊕ R.Wire)),
      NativePhase m ∧ CClean m (crun u) ∧ cdepth m ≤ 2*MagicExactCollapse.depthEnvelope k ∧
        Fintype.card (W ⊕ R.Wire) ≤ N n := by
    intro u hu
    have eq : u = p := List.mem_singleton.mp hu
    subst u
    obtain ⟨R,m,mo,mc,_,md,_,mw⟩ := MagicExactCollapse.exact_magic_collapse p k hp
    refine ⟨R,m,mo,mc,md,mw.trans ?_⟩
    unfold N MagicExactCollapse.cliffordWidth
    gcongr
  obtain ⟨R,q,U,act,h,ch,d,c⟩ := H n [p] ε ep es inv (by simp) hw normalizer
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at act
  simp only [List.length_singleton,one_mul] at d
  exact ⟨R,q,U,act,h,ch,d,(MagicNormalization.nativeTDepth_le _).trans ((List.length_map _).le.trans d),c⟩


/-- The exact clause of the magic-hierarchy corollary for shallow
native local blocks separated by arbitrary Clifford circuits. -/
theorem exact_native_magic_family (k d : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ (bs : List (Source.MagicBlock n)) (last : Program (Fin n)),
      GeneralClifford.IsClifford last → bs.length ≤ k →
      (∀ b ∈ bs, depth b.localProgram ≤ d) →
      ∃ (R : Register) (q : Program (Fin n ⊕ R.Wire)),
        Clean q (run (Source.MagicBlock.join bs last)) ∧ depth q ≤ Assembly.depthBound ∧
        MagicNormalization.nativeTDepth (ofNative q) ≤ Assembly.depthBound ∧
        Fintype.card (Fin n ⊕ R.Wire) ≤ C*(n+4)^E := by
  obtain ⟨C,E,h⟩ := nativeWidth_polynomial (k*d)
  refine ⟨C,E,?_⟩
  intro n bs last ok len localDepth
  let S := Source.magicSchedule bs last ok
  have ds : S.tDepth ≤ k*d := by
    rw [Source.magicSchedule_tDepth]
    have bound : ∀ t ∈ bs.map (fun b => depth b.localProgram), t ≤ d := by
      intro t ht
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
      exact localDepth b hb
    have e := List.sum_le_length_nsmul _ _ bound
    rw [List.length_map,nsmul_eq_mul] at e
    exact e.trans (Nat.mul_le_mul_right _ len)
  obtain ⟨R,q,hq,dq,wq⟩ := const_t_fanout S ds
  obtain ⟨z,hz,act⟩ := hq
  refine ⟨R,q,⟨z,hz,fun x => ?_⟩,dq,?_,wq.trans (h n)⟩
  · rw [act,Source.program_run,Source.magicSchedule_run]
  · exact (MagicNormalization.nativeTDepth_le _).trans ((cdepth_ofNative q).le.trans dq)

end
end DepthReduction.Exact.ApproxGeneralized
