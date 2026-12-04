module

public import DepthReduction.Exact.AbsoluteBlock
public import DepthReduction.Exact.GeneralizedCollapse

/-! # Exact absolute-depth collapse of native/phase blocks -/

@[expose] public section

namespace DepthReduction.Exact.AbsoluteCollapse

open Circuit LocalParallel PhaseHoist AbsoluteBlock MagicNormalization GeneralizedParallel
open Paper.Composition (Register)
open ObliviousAA (RegisterKet)

noncomputable section

variable {W : Type} [DecidableEq W] [Fintype W]

def absoluteMagic : ℕ :=
  6*(Manuscript.depthBound+8+6)+2*(70*Manuscript.depthBound+256)

def absoluteDepth : ℕ := 2*absoluteMagic

def gadgetWidth (C E A B k : ℕ) : ℕ :=
  2+k+(k+C*(k+5)^E)+Arithmetic.incrementWidth A B k

def blockWidth (C E A B n d : ℕ) : ℕ :=
  nativeWidth (n + d*n*gadgetWidth C E A B (d*n+1)) (middleDepth*d)

def finalWidth (C E A B F G n d : ℕ) : ℕ :=
  let N := blockWidth C E A B n d
  N+2+F*(N+7)^G

def phaseIsometry (z : ℂ) (hz : ‖z‖ = 1) :
    RegisterKet W ≃ₗᵢ[ℂ] RegisterKet W where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℂ _ z (by
    intro h
    simp [h] at hz)
  norm_map' v := by
    change ‖z • v‖ = _
    rw [norm_smul,hz,one_mul]

/-- The output depth and magic level are absolute. The input depth cap
only enters the width function, which is an explicit polynomial in the
input width for every fixed cap. -/
theorem native_phase_absolute :
    ∃ C E A B F G : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W]
      (p : CProgram W) (ok : NativePhase p) (d : ℕ) (hd : cdepth p ≤ d),
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ CClean q (crun p) ∧ cdepth q ≤ absoluteDepth ∧ MagicLevel q absoluteMagic ∧
        nativeTDepth q ≤ absoluteMagic ∧ Fintype.card (W ⊕ R.Wire) ≤ finalWidth C E A B F G (Fintype.card W) d := by
  -- Uniform gadget constants are independent of the ambient register.
  obtain ⟨C,E,A,B,H⟩ := hoist_program_uniform
  obtain ⟨F,G,amp⟩ := Attenuation.amplify_real_block
  refine ⟨C,E,A,B,F,G,fun {W} _ _ p ok d hd => ?_⟩
  let n := Fintype.card W
  let s := circuitPhases p
  let k := d*n+1
  have hs : s ≤ d*n := (circuitPhases_le p ok).trans (Nat.mul_le_mul_right _ hd)
  have hk : 2*s ≤ 2^k := by
    have e : (d*n) ≤ 2^(d*n) := Nat.lt_two_pow_self.le
    rw [show k = d*n+1 from rfl,pow_succ,Nat.mul_comm (2^(d*n))]
    exact Nat.mul_le_mul_left _ (hs.trans e)
  obtain ⟨b,bw,bd⟩ := H k p ok
  have bwidth : Fintype.card (W ⊕ b.work.Wire) ≤ n+d*n*gadgetWidth C E A B k := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add_left (bw.trans (Nat.mul_le_mul_right _ hs)) _
  obtain ⟨R,r,z,rs,hz,rd,rw,block⟩ := compress_block b (middleDepth*d)
    (bd.trans (Nat.mul_le_mul_left _ hd))
  have N : Fintype.card (W ⊕ R.Wire) ≤ blockWidth C E A B n d :=
    rw.trans (nativeWidth_mono bwidth (Nat.le_refl _))
  let prob : ℝ := (1-((2 : ℝ)^k)⁻¹)^s
  have half : (1/2 : ℝ) ≤ prob := by
    have hh := PhaseGradientBlock.success_amplitude_ge_half (M := 2^k) (by positivity) hk
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh
  let U := (continuousUnitary p ok).trans (phaseIsometry z hz)
  have target (ψ : RegisterKet W) : (U ψ).ofLp = z • crun p ψ.ofLp := by
    change z • (continuousUnitary p ok ψ).ofLp = _
    rw [continuousUnitary_apply]
  have block' (ψ : RegisterKet W) :
      FreshBlocks.block (crun r) ψ.ofLp = (prob : ℂ) • (U ψ).ofLp := by
    rw [block,target,smul_smul,crunLinear_apply,mul_comm]
    have eq : (prob : ℂ) = amplitude k ^ circuitPhases p := by
      simp only [prob,s,amplitude,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.ofReal_inv,Complex.ofReal_ofNat]
    rw [eq]
  obtain ⟨T,t,ts,tc,td,tw⟩ := amp r rs U prob half block'
  obtain ⟨q,qo,qm,qd,eq⟩ := magic_of_nativePhase t (separated_nativePhase ts)
  have dd : cdepth t ≤ absoluteMagic :=
    td.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add_right rd 6)) _)
  have mag : MagicLevel q absoluteMagic := by
    obtain ⟨m,hm,e⟩ := qm
    exact ⟨m,hm.trans dd,e⟩
  refine ⟨T,q,qo,?_,qd.trans (Nat.mul_le_mul_left 2 dd),mag,nativeTDepth_le_magicLevel _ _ mag,?_⟩
  · obtain ⟨c,hc,ct⟩ := tc
    refine ⟨c*z,by rw [norm_mul,hc,hz,mul_one],fun ψ => ?_⟩
    rw [eq,ct]
    change c • cleanInput (U (WithLp.toLp 2 ψ)).ofLp = _
    rw [target,WithLp.ofLp_toLp,Manuscript.cleanInput_smul,smul_smul]
  · have hR : Fintype.card R.Wire ≤ blockWidth C E A B n d := by
      rw [Fintype.card_sum] at N
      omega
    exact tw.trans (Nat.add_le_add (Nat.add_le_add_right N 2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hR 7) _)))

theorem magic_place {X Y : Type} [DecidableEq X] [DecidableEq Y] (e : X ↪ Y)
    (p : CProgram X) (k : ℕ) (h : MagicLevel p k) : MagicLevel (cplace e p) k := by
  obtain ⟨m,hm,rfl⟩ := h
  let f (s : Program X × CLayer X) : Program Y × CLayer Y :=
    (s.1.map (Layer.rename e),s.2.rename e)
  have hc (p : Program X) (ok : GeneralClifford.IsClifford p) :
      GeneralClifford.IsClifford (p.map (Layer.rename e)) := by
    intro l hl g hg i
    obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
    obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
    cases g with
    | T j => exact False.elim (ok l hl' _ hg' j rfl)
    | _ => intro h; cases h
  let m' : MagicPresentation Y :=
    ⟨m.stages.map f,m.tail.map (Layer.rename e),by
      intro s hs
      change s ∈ m.stages.map f at hs
      obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hs
      exact hc _ (m.clifford s hs'),
      by
        intro s hs g hg
        change s ∈ m.stages.map f at hs
        obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hs
        change g ∈ s.2.gates.map (CGate.rename e) at hg
        obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
        rw [CGate.support_rename,Finset.card_map]
        exact m.localLayer s hs' g hg',
      hc _ m.tailClifford⟩
  refine ⟨m',by simpa [m'] using hm,?_⟩
  have nat (p : Program X) : ofNative (p.map (Layer.rename e)) = cplace e (ofNative p) := by
    simp only [ofNative,cplace,List.map_map]
    apply List.map_congr_left
    intro l _
    change CLayer.ofNative (l.rename e) = (CLayer.ofNative l).rename e
    unfold CLayer.ofNative CLayer.rename Layer.rename
    congr 1
    simp only [List.map_map,Function.comp_def,CGate.rename]
  have list (ls : List (Program X × CLayer X)) :
      (ls.map f).flatMap (fun x => ofNative x.1 ++ [x.2]) =
        cplace e (ls.flatMap (fun x => ofNative x.1 ++ [x.2])) := by
    induction ls with
    | nil => rfl
    | cons s ls ih =>
      simp only [List.map_cons,List.flatMap_cons,place_append]
      rw [ih]
      simp only [f,nat]
      rfl
  change (m.stages.map f).flatMap (fun x => ofNative x.1 ++ [x.2]) ++
    ofNative (m.tail.map (Layer.rename e)) =
      cplace e (m.stages.flatMap (fun x => ofNative x.1 ++ [x.2]) ++ ofNative m.tail)
  rw [place_append,nat,list]

/-- Lift an exact clean implementation of the normalized circuit back
through its original clean encoding, retaining one common phase. -/
theorem nested_clean {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype A] [Fintype R]
    (p : CProgram (W ⊕ A)) (q : CProgram ((W ⊕ A) ⊕ R))
    (ok : NativePhase q) {u : Ket W → Ket W} (hp : CClean p u) (hq : CClean q (crun p)) :
    CClean (cplace (Equiv.sumAssoc W A R).toEmbedding q) u := by
  obtain ⟨z,hz,pc⟩ := hp
  obtain ⟨w,hw,qc⟩ := hq
  refine ⟨w*z,by rw [norm_mul,hw,hz,mul_one],fun ψ => ?_⟩
  rw [← nested_input (A := A) (B := R) ψ,crun_place_equiv _ _ ok,qc,pc,Manuscript.cleanInput_smul,smul_smul]
  change (w*z) • relabel (Equiv.sumAssoc W A R) (cleanInput (cleanInput (u ψ))) = _
  rw [nested_input]

def generalizedWidth (C0 E0 C E A B F G n d : ℕ) : ℕ :=
  finalWidth C E A B F G (n+n*(C0*(n+4)^E0)) (generalizedDepth*d)

/-- Absolute-depth exact synthesis for all generalized-gate inputs
with two-port arbitrary local unitaries. Only the width depends on
the fixed source depth bound. -/
theorem generalized_absolute :
    ∃ C0 E0 C E A B F G : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W]
      (p : CProgram W), Generalized p → ∀ d : ℕ, cdepth p ≤ d →
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ CClean q (crun p) ∧ cdepth q ≤ absoluteDepth ∧ MagicLevel q absoluteMagic ∧
        nativeTDepth q ≤ absoluteMagic ∧
        Fintype.card (W ⊕ R.Wire) ≤ generalizedWidth C0 E0 C E A B F G (Fintype.card W) d := by
  obtain ⟨C0,E0,H0⟩ := GeneralizedCollapse.compile_generalized_uniform
  obtain ⟨C,E,A,B,F,G,H⟩ := native_phase_absolute
  refine ⟨C0,E0,C,E,A,B,F,G,fun {W} _ _ p h d hd => ?_⟩
  obtain ⟨m,mo,mc,md⟩ := H0 p h
  let S : Register := ⟨Fin (Fintype.card W*(C0*(Fintype.card W+4)^E0)),inferInstance,inferInstance⟩
  obtain ⟨R,q,qo,qc,qd,qm,_,qw⟩ :=
    H m mo (generalizedDepth*d) (md.trans (Nat.mul_le_mul_left _ hd))
  let e := Equiv.sumAssoc W S.Wire R.Wire
  have mag := magic_place e.toEmbedding q _ qm
  refine ⟨S.sum R,cplace e.toEmbedding q,nativePhase_place _ qo,nested_clean m q qo mc qc,
    by rw [cplace_depth]; exact qd,mag,nativeTDepth_le_magicLevel _ _ mag,?_⟩
  rw [← Fintype.card_congr e]
  simpa only [generalizedWidth,Fintype.card_sum,Fintype.card_fin,S] using qw

/-- Compile each depth-c block once and reuse the same clean work.
The output depth coefficient is the absolute constant, independent
of both the serial length and the input block depth cap. -/
theorem serial_absolute :
    ∃ C0 E0 C E A B F G : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W]
      (p : CProgram W), Generalized p → ∀ c f : ℕ, cdepth p ≤ c*f →
      ∃ q : CProgram (W ⊕ Fin (generalizedWidth C0 E0 C E A B F G (Fintype.card W) c)),
        NativePhase q ∧ CClean q (crun p) ∧ cdepth q ≤ absoluteDepth*f := by
  obtain ⟨C0,E0,C,E,A,B,F,G,H⟩ := generalized_absolute
  refine ⟨C0,E0,C,E,A,B,F,G,fun {W} _ _ p ok c f d => ?_⟩
  let M := generalizedWidth C0 E0 C E A B F G (Fintype.card W) c
  induction f generalizing p with
  | zero =>
    have ep : p = [] := List.length_eq_zero_iff.mp (by simpa [cdepth] using d)
    subst p
    exact ⟨[],nativePhase_ofNative [],⟨1,by simp,fun ψ => by simp [crun]⟩,Nat.zero_le _⟩
  | succ f ih =>
    have a (l : CLayer W) (hl : l ∈ p.take c) := ok l (List.mem_of_mem_take hl)
    have b (l : CLayer W) (hl : l ∈ p.drop c) := ok l (List.mem_of_mem_drop hl)
    have dt : cdepth (p.take c) ≤ c := by simp [cdepth]
    have dd : cdepth (p.drop c) ≤ c*f := by
      simp only [cdepth,List.length_drop] at *
      rw [Nat.mul_succ] at d
      omega
    obtain ⟨R,r,ro,rc,rd,_,_,wr⟩ := H (p.take c) a c dt
    have work : Fintype.card R.Wire ≤ M := by
      rw [Fintype.card_sum] at wr
      exact (Nat.le_add_left _ _).trans wr
    obtain ⟨q,qo,qc,qd⟩ := GeneralizedCollapse.fixed_workspace r ro rc M work
    obtain ⟨s,so,sc,sd⟩ := ih (p.drop c) b dd
    refine ⟨q++s,nativePhase_append qo so,?_,?_⟩
    · have act : crun p = crun (p.drop c) ∘ crun (p.take c) :=
        funext fun ψ => by
          change crun p ψ = crun (p.drop c) (crun (p.take c) ψ)
          rw [← crun_append,List.take_append_drop]
      rw [act]
      exact GeneralizedCollapse.clean_shared_append q s qc sc
    · rw [show cdepth (q++s) = cdepth q+cdepth s from List.length_append,qd,Nat.mul_succ]
      omega

theorem finalWidth_mono_n (C E A B F G d : ℕ) {n N : ℕ} (h : n ≤ N) :
    finalWidth C E A B F G n d ≤ finalWidth C E A B F G N d := by
  have em (a b : ℕ) (h : a ≤ b) : gadgetWidth C E A B a ≤ gadgetWidth C E A B b := by
    unfold gadgetWidth Arithmetic.incrementWidth
    gcongr
  have bm : blockWidth C E A B n d ≤ blockWidth C E A B N d := by
    apply nativeWidth_mono _ (Nat.le_refl _)
    have hdn := Nat.mul_le_mul_left d h
    exact Nat.add_le_add h (Nat.mul_le_mul hdn (em _ _ (Nat.add_le_add_right hdn _)))
  exact Nat.add_le_add (Nat.add_le_add_right bm 2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right bm 7) _))

/-- The same absolute output bound holds for every finite input magic
level, with no bound on the lengths of its Clifford prefixes. -/
theorem absolute_from_magic :
    ∃ C E A B F G : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W]
      (p : CProgram W) (k : ℕ), MagicLevel p k →
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ CClean q (crun p) ∧ cdepth q ≤ absoluteDepth ∧ MagicLevel q absoluteMagic ∧
        nativeTDepth q ≤ absoluteMagic ∧
        Fintype.card (W ⊕ R.Wire) ≤ finalWidth C E A B F G
          (Fintype.card W+(k+1)*MagicExactCollapse.cliffordWidth (Fintype.card W))
          (2*MagicExactCollapse.depthEnvelope k) := by
  obtain ⟨C,E,A,B,F,G,H⟩ := native_phase_absolute
  refine ⟨C,E,A,B,F,G,fun {W} _ _ p k h => ?_⟩
  obtain ⟨S,m,mo,mc,_,md,_,mw⟩ := MagicExactCollapse.exact_magic_collapse p k h
  obtain ⟨R,q,qo,qc,qd,qm,_,qw⟩ := H m mo _ md
  let e := Equiv.sumAssoc W S.Wire R.Wire
  have mag := magic_place e.toEmbedding q _ qm
  refine ⟨S.sum R,cplace e.toEmbedding q,nativePhase_place _ qo,nested_clean m q qo mc qc,
    by rw [cplace_depth]; exact qd,mag,nativeTDepth_le_magicLevel _ _ mag,?_⟩
  rw [← Fintype.card_congr e]
  exact qw.trans (finalWidth_mono_n C E A B F G _ mw)

/-- A uniform monomial upper bound, with constants independent of the
wire count. -/
def PolynomialWidth (f : ℕ → ℕ) : Prop :=
  ∃ C E : ℕ, ∀ n : ℕ, f n ≤ C*(n+4)^E

namespace PolynomialWidth

theorem constant (c : ℕ) : PolynomialWidth (fun _ => c) :=
  ⟨c,0,by simp⟩

theorem identity : PolynomialWidth id :=
  ⟨1,1,fun n => by simp⟩

theorem add {f g : ℕ → ℕ} (hf : PolynomialWidth f) (hg : PolynomialWidth g) :
    PolynomialWidth (fun n => f n+g n) := by
  obtain ⟨A,E,ha⟩ := hf
  obtain ⟨B,F,hb⟩ := hg
  refine ⟨A+B,max E F,fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((ha n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    ((hb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

theorem mul {f g : ℕ → ℕ} (hf : PolynomialWidth f) (hg : PolynomialWidth g) :
    PolynomialWidth (fun n => f n*g n) := by
  obtain ⟨A,E,ha⟩ := hf
  obtain ⟨B,F,hb⟩ := hg
  refine ⟨A*B,E+F,fun n => (Nat.mul_le_mul (ha n) (hb n)).trans ?_⟩
  rw [pow_add]
  exact (by ac_rfl : A*(n+4)^E*(B*(n+4)^F) = A*B*((n+4)^E*(n+4)^F)).le

theorem pow {f : ℕ → ℕ} (hf : PolynomialWidth f) (k : ℕ) :
    PolynomialWidth (fun n => f n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using constant 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem comp {f g : ℕ → ℕ} (hf : PolynomialWidth f) (hg : PolynomialWidth g) :
    PolynomialWidth (fun n => f (g n)) := by
  obtain ⟨A,E,ha⟩ := hf
  obtain ⟨B,F,hb⟩ := hg
  refine ⟨A*(B+4)^E,F*E,fun n => (ha _).trans ?_⟩
  have h : g n+4 ≤ (B+4)*(n+4)^F := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (hb n)
      (by have hp : 1 ≤ (n+4)^F := Nat.succ_le_of_lt (by positivity)
          simpa using Nat.mul_le_mul_left 4 hp)
  exact (Nat.mul_le_mul_left A (Nat.pow_le_pow_left h E)).trans (by rw [Nat.mul_pow,pow_mul,mul_assoc])

end PolynomialWidth

theorem gadgetWidth_polynomial (C E A B : ℕ) : PolynomialWidth (gadgetWidth C E A B) := by
  let v := PolynomialWidth.identity
  have atom (a : ℕ) : PolynomialWidth (fun n => n+a) := v.add (PolynomialWidth.constant a)
  have term (a c e : ℕ) : PolynomialWidth (fun n => c*(n+a)^e) :=
    (PolynomialWidth.constant c).mul ((atom a).pow e)
  have inc : PolynomialWidth (Arithmetic.incrementWidth A B) :=
    ((PolynomialWidth.constant 2).mul (atom 1)).add
      ((PolynomialWidth.constant 2).mul (((atom 1).mul (atom 3)).mul (term 7 A B)))
  exact (((PolynomialWidth.constant 2).add v).add (v.add (term 5 C E))).add inc

theorem nativeWidth_polynomial (d : ℕ) : PolynomialWidth (fun n => nativeWidth n d) := by
  let v := PolynomialWidth.identity
  let const := PolynomialWidth.constant
  have a : PolynomialWidth (fun n => Manuscript.Assembly.mainPolynomial n d) :=
    (const Manuscript.Assembly.widthConstant).mul (((v.add (const 1)).mul (const (d+1))).pow 8)
  have b : PolynomialWidth (fun n => 2*n+2) := ((const 2).mul v).add (const 2)
  exact a.mul (b.pow (Manuscript.Assembly.mainExponent*(d+1)^2))

theorem finalWidth_polynomial (C E A B F G d : ℕ) :
    PolynomialWidth (fun n => finalWidth C E A B F G n d) := by
  let v := PolynomialWidth.identity
  let const := PolynomialWidth.constant
  have b : PolynomialWidth (fun n => d*n) := (const d).mul v
  have g : PolynomialWidth (fun n => gadgetWidth C E A B (d*n+1)) :=
    (gadgetWidth_polynomial C E A B).comp (b.add (const 1))
  have N : PolynomialWidth (fun n => blockWidth C E A B n d) :=
    (nativeWidth_polynomial (middleDepth*d)).comp (v.add (b.mul g))
  exact (N.add (const 2)).add ((const F).mul ((N.add (const 7)).pow G))

theorem generalizedWidth_polynomial (C0 E0 C E A B F G d : ℕ) :
    PolynomialWidth (fun n => generalizedWidth C0 E0 C E A B F G n d) := by
  let v := PolynomialWidth.identity
  let const := PolynomialWidth.constant
  have M : PolynomialWidth (fun n => n+n*(C0*(n+4)^E0)) :=
    v.add (v.mul ((const C0).mul ((v.add (const 4)).pow E0)))
  exact (finalWidth_polynomial C E A B F G (generalizedDepth*d)).comp M

end
end DepthReduction.Exact.AbsoluteCollapse
