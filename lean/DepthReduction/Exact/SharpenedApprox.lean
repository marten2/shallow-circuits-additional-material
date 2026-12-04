module

public import DepthReduction.Manuscript.Vasconcelos
public import DepthReduction.Exact.GeneralizedCollapse
public import DepthReduction.Manuscript.Main
public import DepthReduction.Manuscript.Consequences
public import DepthReduction.Manuscript.ApproxCompilation
public import DepthReduction.Manuscript.BoundedSynthesis
public import DepthReduction.Exact.LocalNormalization

/-! # Per-site resources for wide synthesis with exact control replacement -/

@[expose] public section

namespace DepthReduction.Exact.SharpenedApprox

open Circuit Manuscript ObliviousAA GeneralizedCollapse GeneralizedParallel
open LocalParallel (OnWires replacementDepth)
open scoped Nat

noncomputable section

/-- The two explicit phases in the wide alphabet use only native S
gates, with exact action on arbitrary ambient kets. -/
theorem lower_wide_phase {W : Type} [DecidableEq W] (q : W) (θ : ℝ)
    (h : θ = Real.pi ∨ θ = -(Real.pi / 2)) :
    ∃ p : Program W, depth p ≤ 3 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, g.support ⊆ {q}) ∧
      ∀ ψ, run p ψ = (CGate.phase q θ).act ψ := by
  rcases h with rfl | rfl
  · refine ⟨serial [Gate.S q,Gate.S q],by simp [depth,serial],?_,?_⟩
    · simp [serial,Gate.support]
    · intro ψ
      funext x
      rw [run_serial]
      change sweep (zGate q) ψ x = _
      rw [zGate_act]
      cases h : x q <;>
        simp [CGate.act,h,Slots.phase,mul_comm Complex.I,Complex.exp_pi_mul_I]
  · refine ⟨serial [Gate.S q,Gate.S q,Gate.S q],by simp [depth,serial],?_,?_⟩
    · simp [serial,Gate.support]
    · intro ψ
      rw [run_serial,RailSwap.sweep_sss]
      funext x
      have exp : Complex.exp (Complex.I * (↑(-(Real.pi / 2)) : ℂ)) = -Complex.I := by
        rw [Complex.ofReal_neg,mul_neg,Complex.exp_neg,
          mul_comm Complex.I,Complex.ofReal_div,Complex.ofReal_ofNat,
          Complex.exp_pi_div_two_mul_I]
        simp
      cases h : x q <;> simp only [CGate.act,RailSwap.sDagAt,RailSwap.negI,h,
        Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false, if_true, exp]

/-- The gate alphabet after exact wide-control replacement, before
the two fixed Clifford phases are lowered. -/
def FixedPhaseGate {W : Type} [DecidableEq W] : CGate W → Prop
  | .native _ => True
  | .phase _ θ => θ = Real.pi ∨ θ = -(Real.pi / 2)
  | _ => False

private def IsNative {W : Type} [DecidableEq W] : CGate W → Prop
  | .native _ => True
  | _ => False

private theorem native_gatewise {W : Type} [DecidableEq W] (p : Program W) :
    LocalParallel.Gatewise IsNative (ofNative p) := by
  intro l hl g hg
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
  trivial

private theorem native_list {W : Type} [DecidableEq W] (gs : List (CGate W))
    (h : ∀ g ∈ gs, IsNative g) :
    ∃ ns : List (Gate W), ns.map CGate.native = gs := by
  induction gs with
  | nil => exact ⟨[],rfl⟩
  | cons g gs ih =>
    obtain ⟨ns,eq⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have hg := h g List.mem_cons_self
    cases g with
    | native g => exact ⟨g::ns,by simp [eq]⟩
    | phase | «local» | mcx | cnz => exact False.elim hg

private theorem native_program {W : Type} [DecidableEq W] (q : CProgram W)
    (h : LocalParallel.Gatewise IsNative q) :
    ∃ p : Program W, ofNative p = q := by
  induction q with
  | nil => exact ⟨[],rfl⟩
  | cons l q ih =>
    obtain ⟨gs,eq⟩ := native_list l.gates (h l List.mem_cons_self)
    obtain ⟨p,hp⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have dis : gs.Pairwise (fun a b => Disjoint a.support b.support) := by
      have hd := l.disjoint
      rw [← eq,List.pairwise_map] at hd
      exact hd
    refine ⟨⟨gs,dis⟩::p,?_⟩
    change CLayer.ofNative ⟨gs,dis⟩ :: ofNative p = l::q
    rw [hp]
    congr 1
    cases l
    cases eq
    rfl

/-- Lower the fixed phases in an entire disjoint schedule. Each input
clock expands to at most three native clocks, regardless of site count. -/
theorem lower_fixed_phase_program {W : Type} [DecidableEq W] (q : CProgram W)
    (hq : LocalParallel.Gatewise FixedPhaseGate q) :
    ∃ p : Program W, depth p ≤ 3*cdepth q ∧ ∀ ψ, run p ψ = crun q ψ := by
  let wires (gs : List (CGate W)) := gateWires gs
  have clock (gs : List (CGate W))
      (dis : gs.Pairwise (fun a b => Disjoint a.support b.support))
      (ok : ∀ g ∈ gs, FixedPhaseGate g) :
      ∃ (p : CProgram W), OnWires p (wires gs) ∧ NativePhase p ∧
        LocalParallel.Gatewise IsNative p ∧ cdepth p ≤ 3 ∧ ∀ ψ, crun p ψ = csweep gs ψ := by
    induction gs with
    | nil => exact ⟨[],(by intro l hl; cases hl),nativePhase_ofNative [],
        native_gatewise [],by simp [cdepth],fun _ => rfl⟩
    | cons g gs ih =>
      have single : ∃ p : Program W, depth p ≤ 3 ∧
          (∀ l ∈ p, ∀ b ∈ l.gates, b.support ⊆ g.support) ∧
          ∀ ψ, run p ψ = g.act ψ := by
        have hg := ok g List.mem_cons_self
        cases g with
        | native g =>
          refine ⟨serial [g],by simp [serial,depth],?_,fun _ => by rw [run_serial]; rfl⟩
          simp [serial,CGate.support]
        | phase w θ => exact lower_wide_phase w θ hg
        | «local» | mcx | cnz => exact False.elim hg
      obtain ⟨p,pd,ps,pe⟩ := single
      obtain ⟨hd,hs⟩ := List.pairwise_cons.mp dis
      obtain ⟨r,rs,ro,rt,rd,re⟩ := ih hs (fun b hb => ok b (List.mem_cons_of_mem _ hb))
      have pp : OnWires (ofNative p) g.support := by
        intro l hl b hb
        obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
        obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hb
        exact ps l hl' b hb'
      have disjoint : Disjoint g.support (wires gs) := LocalParallel.disjoint_foldr g gs hd
      obtain ⟨s,ss,so,st,sd,se⟩ := LocalParallel.zip_gatewise IsNative _ _ _ _
        pp rs disjoint (nativePhase_ofNative p) ro (native_gatewise p) rt
      refine ⟨s,ss,so,st,?_,fun ψ => ?_⟩
      · rw [sd,cdepth_ofNative]
        exact max_le pd rd
      · rw [se,crun_ofNative,pe,re]
        rfl
  induction q with
  | nil => exact ⟨[],by simp [depth,cdepth],fun _ => rfl⟩
  | cons l q ih =>
    obtain ⟨r,_,_,rt,rd,re⟩ := clock l.gates l.disjoint (hq l List.mem_cons_self)
    obtain ⟨p,rfl⟩ := native_program r rt
    obtain ⟨s,sd,se⟩ := ih (fun l hl => hq l (List.mem_cons_of_mem _ hl))
    refine ⟨p++s,?_,fun ψ => ?_⟩
    · rw [cdepth_ofNative] at rd
      simp only [depth,cdepth,List.length_append,List.length_cons] at *
      omega
    · rw [run_append,se,← crun_ofNative,re]
      rfl

private theorem wide_generalized {W : Type} [DecidableEq W] (p : CProgram W)
    (fan cap : ℝ) (h : ∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) :
    ∀ l ∈ p, ∀ g ∈ l.gates, GeneralizedGate g ∧
      AllowedAngle (fun θ => θ = Real.pi ∨ θ = -(Real.pi / 2)) g := by
  intro l hl g hg
  have ok := h l hl g hg
  cases g with
  | «local» => exact False.elim ok
  | phase => exact ⟨trivial,ok⟩
  | native | mcx | cnz => exact ⟨trivial,trivial⟩

/-- Each parametric synthesis module admits exact replacement of its
generalized controls. The approximation certificate includes the new workspace initialized to zero.
The output phase angles remain in the original wide alphabet. -/
theorem wide_module_resources {γ : ℝ} (vas : VasconcelosWide γ) :
    ∃ C E : ℕ, ∀ (U : LocalUnitary 1) (η : ℝ), 0 < η → η < 1 →
      ∃ (A : Paper.Composition.Register) (p : CProgram (Fin 1 ⊕ A.Wire))
        (B : ℕ) (q : CProgram ((Fin 1 ⊕ A.Wire) ⊕ Fin B)),
        (∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : RegisterKet (Fin 1),
          ‖WithLp.toLp 2 (crun q (cleanEmbedding (Fin 1 ⊕ A.Wire) (Fin B)
            (cleanEmbedding (Fin 1) A.Wire ψ)).ofLp) -
            z • cleanEmbedding (Fin 1 ⊕ A.Wire) (Fin B) (cleanEmbedding (Fin 1) A.Wire (U ψ))‖ ≤ η*‖ψ‖) ∧
        CClean q (crun p) ∧ NativePhase q ∧ LocalParallel.Gatewise FixedPhaseGate q ∧ cdepth q ≤ generalizedDepth*vas.depthConstant ∧
        let L := synthesisPrecision η+1
        let m := 1 + ⌈vas.ancillaryConstant⌉₊*L^2
        Fintype.card ((Fin 1 ⊕ A.Wire) ⊕ Fin B) ≤ m + m*(C*(m+4)^E) := by
  obtain ⟨C,E,H⟩ := compile_generalized_angles (fun θ => θ = Real.pi ∨ θ = -(Real.pi / 2))
  refine ⟨C,E,fun U η hη hη' => ?_⟩
  obtain ⟨A,p,approx,wide,aw,pd,_⟩ := vas.synthesize U η hη hη'
  obtain ⟨q,qo,qa,qc,qd⟩ := H p (wide_generalized p _ _ wide)
  refine ⟨A,p,_,q,?_,qc,qo,?_,qd.trans (Nat.mul_le_mul_left _ pd),?_⟩
  · obtain ⟨z,hz,err⟩ := approx
    obtain ⟨w,hw,eq⟩ := qc
    refine ⟨w*z,by rw [norm_mul,hw,hz,mul_one],fun ψ => ?_⟩
    let B := Fintype.card (Fin 1 ⊕ A.Wire)*(C*(Fintype.card (Fin 1 ⊕ A.Wire)+4)^E)
    let J := cleanEmbedding (Fin 1 ⊕ A.Wire) (Fin B)
    let v := cleanEmbedding (Fin 1) A.Wire ψ
    let ideal := cleanEmbedding (Fin 1) A.Wire (U ψ)
    have hrun : WithLp.toLp 2 (crun q (J v).ofLp) =
        w • J (WithLp.toLp 2 (crun p v.ofLp)) := by
      apply WithLp.ofLp_injective 2
      have enc (x : RegisterKet (Fin 1 ⊕ A.Wire)) : (J x).ofLp = cleanInput x.ofLp :=
        funext (cleanEmbedding_apply x)
      change crun q (J v).ofLp = w • (J (WithLp.toLp 2 (crun p v.ofLp))).ofLp
      rw [enc,eq,enc]
    change ‖WithLp.toLp 2 (crun q (J v).ofLp) - (w*z) • J ideal‖ ≤ η*‖ψ‖
    rw [hrun,← smul_smul,← smul_sub,norm_smul,hw,one_mul,← map_smul,← map_sub,J.norm_map]
    exact err ψ
  · intro l hl g hg
    have ho := qo l hl g hg
    have ha := qa l hl g hg
    cases g with
    | «local» | mcx | cnz => exact False.elim ho
    | native => trivial
    | phase => exact ha
  let L := synthesisPrecision η+1
  have lpos : (1 : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (show 1 ≤ L by dsimp [L]; omega)
  have powBound : (L : ℝ) ^ (1+γ) ≤ (L : ℝ)^2 := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le lpos (show 1+γ ≤ (2 : ℕ) by
        push_cast
        linarith [vas.gammaSmall])
  have anc : Fintype.card A.Wire ≤ ⌈vas.ancillaryConstant⌉₊*L^2 := by
    exact_mod_cast (show (Fintype.card A.Wire : ℝ) ≤
      ((⌈vas.ancillaryConstant⌉₊*L^2 : ℕ) : ℝ) from aw.trans (by
        rw [Nat.cast_mul,Nat.cast_pow]
        change vas.ancillaryConstant * (L : ℝ) ^ (1+γ) ≤
          (↑⌈vas.ancillaryConstant⌉₊ : ℝ) * (L : ℝ)^2
        exact mul_le_mul (Nat.le_ceil _) powBound (Real.rpow_nonneg (by positivity) _) (by positivity)))
  have mBound : Fintype.card (Fin 1 ⊕ A.Wire) ≤ 1 + ⌈vas.ancillaryConstant⌉₊*L^2 := by
    simpa using Nat.add_le_add_left anc 1
  rw [Fintype.card_sum,Fintype.card_fin]
  gcongr


/-- The arithmetic width envelope for a synthesis module after accounting
for the exact generalized-control workspace. -/
def wideModuleWidth (a C E L : ℕ) : ℕ :=
  let m := 1+a*L^2
  m + m*(C*(m+4)^E)

/-- Compile a wide-synthesis site to the finite native basis. The
private synthesis and control work are regrouped into a single register. -/
theorem wide_native_module {γ : ℝ} (vas : VasconcelosWide γ) :
    ∃ C E : ℕ, ∀ (U : LocalUnitary 1) (η : ℝ), 0 < η → η < 1 →
      ∃ (R : Paper.Composition.Register) (p : Program (Fin 1 ⊕ R.Wire)),
        CleanApprox p U.toLinearIsometry.toContinuousLinearMap η ∧
        depth p ≤ 3*(generalizedDepth*vas.depthConstant) ∧
        Fintype.card (Fin 1 ⊕ R.Wire) ≤ wideModuleWidth ⌈vas.ancillaryConstant⌉₊ C E
          (synthesisPrecision η+1) := by
  obtain ⟨C,E,H⟩ := wide_module_resources vas
  refine ⟨C,E,fun U η hη hη' => ?_⟩
  obtain ⟨A,_,B,q,err,_,_,fixed,qd,width⟩ := H U η hη hη'
  obtain ⟨p,pd,exactly⟩ := lower_fixed_phase_program q fixed
  let R : Paper.Composition.Register := A.sum ⟨Fin B,inferInstance,inferInstance⟩
  let e := Equiv.sumAssoc (Fin 1) A.Wire (Fin B)
  let J := (cleanEmbedding (Fin 1 ⊕ A.Wire) (Fin B)).comp (cleanEmbedding (Fin 1) A.Wire)
  have approx : ApproxOn J p U.toLinearIsometry.toContinuousLinearMap η := by
    obtain ⟨z,hz,h⟩ := err
    refine ⟨z,hz,ContinuousLinearMap.opNorm_le_bound _ hη.le fun ψ => ?_⟩
    have act : nativeIsometry p (J ψ) = WithLp.toLp 2 (crun q (J ψ).ofLp) := by
      ext x
      rw [nativeIsometry_apply,exactly]
    change ‖nativeIsometry p (J ψ) - z • J (U ψ)‖ ≤ η*‖ψ‖
    rw [act]
    exact h ψ
  have layout : (wireIsometry e).comp J = cleanEmbedding (Fin 1) R.Wire := by
    ext ψ x
    change relabel e (J ψ).ofLp x = _
    have enc (v : RegisterKet (Fin 1)) : (J v).ofLp = cleanInput (A := Fin B)
        (cleanInput (A := A.Wire) v.ofLp) := by
      calc
        _ = cleanInput (A := Fin B) (cleanEmbedding (Fin 1) A.Wire v).ofLp :=
          funext (cleanEmbedding_apply _)
        _ = _ := congrArg (cleanInput (A := Fin B)) (funext (cleanEmbedding_apply v))
    rw [enc,nested_input]
    exact (cleanEmbedding_apply ψ x).symm
  have placed := approx.rename e
  rw [layout] at placed
  refine ⟨R,p.map (Layer.rename e.toEmbedding),placed,?_,?_⟩
  · simpa only [depth,List.length_map] using pd.trans (Nat.mul_le_mul_left 3 qd)
  · rw [← Fintype.card_congr e]
    exact width

/-- The uniform per-site tolerance costs at most three extra bits
over the ceiling of the logarithm in Corollary 2.4. The zero-site
case needs no synthesis and is excluded from this precision estimate. -/
theorem wide_precision (s : ℕ) (hs : 1 ≤ s) (ε : ℝ) (hp : 0 < ε) :
    synthesisPrecision (synthesisTolerance s ε)+1 ≤
      ⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3 := by
  let L := 2+(s : ℝ)/ε
  have lp : 0 < L := by dsimp [L]; positivity
  have pos : 0 < synthesisTolerance s ε := div_pos hp (by positivity)
  have bound : (synthesisTolerance s ε)⁻¹ ≤ 4*L := by
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [synthesisTolerance,inv_div]
    dsimp [L]
    field_simp [hp.ne']
    linarith
  have logBound : Real.logb 2 (synthesisTolerance s ε)⁻¹ ≤ Real.logb 2 L + 2 := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (inv_pos.mpr pos) bound
    have logFour : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num [Real.rpow_natCast]]
      exact Real.logb_rpow (by norm_num) (by norm_num)
    rw [Real.logb_mul (by norm_num) lp.ne',logFour] at h
    linarith
  have ceilBound : synthesisPrecision (synthesisTolerance s ε) ≤ ⌈Real.logb 2 L⌉₊+2 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact logBound.trans (add_le_add (Nat.le_ceil _) le_rfl)
  exact Nat.add_le_add_right ceilBound 1

/-- Parallel placement never adds the widths of its disjoint modules
to the arity of an individual gate. This applies also to the padded
clocks when one module finishes early. -/
theorem parallel_arity {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) (m : ℕ)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ m)
    (hq : ∀ l ∈ q, ∀ g ∈ l.gates, g.support.card ≤ m) :
    ∀ l ∈ parallel p q, ∀ g ∈ l.gates, g.support.card ≤ m := by
  have layer {l : Layer A} {r : Layer B}
      (hl : ∀ g ∈ l.gates, g.support.card ≤ m) (hr : ∀ g ∈ r.gates, g.support.card ≤ m) :
      ∀ g ∈ (parallelLayer l r).gates, g.support.card ≤ m := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      simpa only [Gate.support_rename,Finset.card_map] using hl f hf
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      simpa only [Gate.support_rename,Finset.card_map] using hr f hf
  induction p generalizing q with
  | nil =>
    intro l hl
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
    exact layer (by simp [idle]) (hq r hr)
  | cons a p ih =>
    cases q with
    | nil =>
      intro l hl
      change l ∈ (a :: p).map (parallelLayer · idle) at hl
      obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
      exact layer (hp l hl') (by simp [idle])
    | cons b q =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact layer (hp a List.mem_cons_self) (hq b List.mem_cons_self)
      · exact ih q (fun l hl => hp l (List.mem_cons_of_mem _ hl))
          (fun l hl => hq l (List.mem_cons_of_mem _ hl)) l hl

/-- Bound the support size of every gate of a program. -/
def ArityAtMost (m : ℕ) {W : Type} [DecidableEq W] (p : Program W) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ m

theorem arity_rename (m : ℕ) {W V : Type} [DecidableEq W] [DecidableEq V] (f : W ↪ V)
    (p : Program W) (h : ArityAtMost m p) : ArityAtMost m (p.map (Layer.rename f)) := by
  intro l hl g hg
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
  simpa only [Gate.support_rename,Finset.card_map] using h l hl' g hg'

/-- The placed native clock retains the maximum individual module
arity, while all single-site work starts in zero. -/
theorem wide_partitioned_clock {γ : ℝ} (vas : VasconcelosWide γ) :
    ∃ C E : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (b : PartitionedLayer L) (η : ℝ), 0 < η → η < 1 →
      let m := wideModuleWidth ⌈vas.ancillaryConstant⌉₊ C E (synthesisPrecision η+1) + 2
      (∀ l ∈ b.native, ∀ g ∈ l.gates, g.support.card ≤ m) →
      ∃ c : FreshBlock L, c.ideal = b.ideal ∧ c.error = b.singles*η ∧
        depth c.program ≤ max (3*(generalizedDepth*vas.depthConstant)) 1 ∧
        Fintype.card c.work.Wire ≤ b.singles*m ∧
        (∀ l ∈ c.program, ∀ g ∈ l.gates, g.support.card ≤ m) := by
  obtain ⟨C,E,H⟩ := wide_native_module vas
  refine ⟨C,E,?_⟩
  intro L _ _ b η hp hs m native
  let cap := 3*(generalizedDepth*vas.depthConstant)
  obtain ⟨R,p,approx,arity,width,clocks⟩ :=
    assemble_partitioned_layer_with b.native b.singles b.unitary η m cap (@ArityAtMost m)
      (by simp [ArityAtMost]) (fun p q => parallel_arity p q m) (arity_rename m) native (fun i => by
        obtain ⟨R,p,h,d,w⟩ := H (b.unitary i) η hp hs
        have width : Fintype.card (Fin 1 ⊕ R.Wire) ≤ m := w.trans (Nat.le_add_right _ _)
        refine ⟨R,p,h,fun l hl g hg => (Finset.card_le_univ g.support).trans width,?_,d⟩
        exact (Nat.le_add_left _ _).trans (by simpa only [Fintype.card_sum] using width))
  let e := (Equiv.sumCongr b.layout (Equiv.refl R.Wire)).toEmbedding
  refine ⟨⟨R,p.map (Layer.rename e),b.ideal,b.singles*η,approx.rename_logical b.layout⟩,
    rfl,rfl,?_,?_,arity_rename m e p arity⟩
  · have hh : depth (p.map (Layer.rename e)) = depth p := List.length_map _
    exact hh.le.trans (clocks.trans (max_le_max le_rfl b.nativeDepth))
  · change Fintype.card R.Wire ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,localWires_card,Nat.mul_add,Nat.mul_one] at width
    omega

/-- Fresh work for each clock preserves the arity bound and allocates
only one polynomial-width module per synthesis site. -/
theorem wide_partitioned_native {γ : ℝ} (vas : VasconcelosWide γ) :
    ∃ C E : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (bs : List (PartitionedLayer L)) (η : ℝ), 0 < η → η < 1 →
      let m := wideModuleWidth ⌈vas.ancillaryConstant⌉₊ C E (synthesisPrecision η+1) + 2
      (∀ b ∈ bs, ArityAtMost 2 b.native) →
      ∃ (R : Paper.Composition.Register) (p : Program (L ⊕ R.Wire)),
        CleanApprox p (PartitionedLayer.idealRun bs).toContinuousLinearMap
          (((bs.map PartitionedLayer.singles).sum : ℝ)*η) ∧
        depth p ≤ max (3*(generalizedDepth*vas.depthConstant)) 1 * bs.length ∧
        Fintype.card R.Wire ≤ (bs.map PartitionedLayer.singles).sum*m ∧ ArityAtMost m p := by
  obtain ⟨C,E,H⟩ := wide_partitioned_clock vas
  refine ⟨C,E,?_⟩
  intro L _ _ bs η hp hs m native
  let k := max (3*(generalizedDepth*vas.depthConstant)) 1
  have realize : ∃ cs : List (FreshBlock L),
      FreshBlock.idealRun cs = PartitionedLayer.idealRun bs ∧
      (cs.map FreshBlock.error).sum = ((bs.map PartitionedLayer.singles).sum : ℝ)*η ∧
      (cs.map (fun b => depth b.program)).sum ≤ k*bs.length ∧
      (cs.map (fun b => Fintype.card b.work.Wire)).sum ≤ (bs.map PartitionedLayer.singles).sum*m ∧
      ∀ c ∈ cs, ArityAtMost m c.program := by
    induction bs with
    | nil => exact ⟨[],rfl,by simp,by simp,by simp,by simp⟩
    | cons b bs ih =>
      have cap : 2 ≤ m := Nat.le_add_left _ _
      obtain ⟨c,ci,ce,cd,cw,ca⟩ := H b η hp hs
        (fun l hl g hg => (native b List.mem_cons_self l hl g hg).trans cap)
      obtain ⟨cs,i,e,d,w,a⟩ := ih (fun b hb => native b (List.mem_cons_of_mem _ hb))
      refine ⟨c::cs,?_,?_,?_,?_,?_⟩
      · simp [FreshBlock.idealRun,PartitionedLayer.idealRun,ci,i]
      · simp [ce,e,Nat.cast_add,add_mul]
      · change depth c.program + (cs.map (fun b => depth b.program)).sum ≤ k*(bs.length+1)
        rw [Nat.mul_succ,add_comm]
        exact Nat.add_le_add d cd
      · simpa only [List.map_cons,List.sum_cons,Nat.add_mul] using Nat.add_le_add cw w
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ca
        · exact a t ht
  obtain ⟨cs,i,e,d,w,a⟩ := realize
  obtain ⟨R,p,h,pd,pw,pa⟩ := FreshBlock.schedule_with cs (@ArityAtMost m)
    (by simp [ArityAtMost]) (fun p q => parallel_arity p q m) (arity_rename m)
    (fun p q hp hq l hl => (List.mem_append.mp hl).elim (hp l) (hq l))
  rw [i,e] at h
  exact ⟨R,p,h,pd.le.trans d,pw.le.trans w,pa a⟩

/-- The native clocks obtained by placing disjoint modules of width at
most `m` have gates of arity at most `m`. Split each clock into its
Clifford and T parts, retaining empty rotation stages as separators.
This also covers the first Clifford block and the identity tail. -/
theorem native_source {N : ℕ} (p : Program (Fin N)) (m : ℕ) (hm : 1 ≤ m)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ m) :
    ∃ S : Source N, S.tDepth = depth p ∧ S.Sparse (2*m) ∧
      ∀ ψ, Circuit.run S.program ψ = Circuit.run p ψ := by
  refine ⟨Manuscript.ofOrdinary p,Manuscript.ofOrdinary_tDepth p,?_,?_⟩
  · refine ⟨?_,Sparse.mono (by omega) Sparse.nil⟩
    intro st hs
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
    apply Sparse.layer _ m hm
    intro g hg
    exact arity l hl g (List.mem_filter.mp hg).1
  · intro ψ
    rw [Source.program_run,Manuscript.ofOrdinary_run]

/-- Quantitative compression once a wide-site schedule has been
presented as a bounded-spread source. Here `m` is a uniform module
width, `s` is the count of sites, and `k` bounds the clocks per input
layer, including the separators used to isolate Clifford blocks. -/
theorem compress_spread_schedule {N : ℕ} (S : Source N) (n s m k D : ℕ)
    (wires : N ≤ n+s*m) (clocks : S.tDepth ≤ k*D) (spread : S.Sparse (2*m)) :
    Paper.implementsWithin S.program depthBound
      (Assembly.mainPolynomial (n+s*m) (k*D) *
        (2*m+2)^(Assembly.mainExponent*(k*D+1)^2)) := by
  obtain ⟨A,p,hc,hd,hw⟩ := (Manuscript.main.2 N (2*m) S spread)
  refine ⟨A,p,hc,hd,hw.trans ?_⟩
  unfold Assembly.mainPolynomial
  gcongr

/-- Compress an already placed native schedule with a module-width
arity envelope. Width and depth are charged in terms of the original
clock count and the uniform per-clock time budget. -/
theorem compress_native_schedule {N : ℕ} (p : Program (Fin N)) (n s m k D : ℕ)
    (hm : 1 ≤ m) (wires : N ≤ n+s*m) (clocks : depth p ≤ k*D)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ m) :
    Paper.implementsWithin p depthBound
      (Assembly.mainPolynomial (n+s*m) (k*D) *
        (2*m+2)^(Assembly.mainExponent*(k*D+1)^2)) := by
  obtain ⟨S,hd,hs,eq⟩ := native_source p m hm arity
  obtain ⟨A,q,hc,d,w⟩ := compress_spread_schedule S n s m k D wires (hd.symm ▸ clocks) hs
  obtain ⟨z,hz,hq⟩ := hc
  exact ⟨A,q,⟨z,hz,fun ψ => by rw [hq,eq]⟩,d,w⟩

/-- The spread compiler preserves the hybrid approximation error on the
full encoded output, including the newly allocated zero workspace. -/
theorem compress_approximate_native_schedule {N : ℕ} {L : Type}
    [Fintype L] [DecidableEq L] (p : Program (Fin N))
    (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet (Fin N))
    (U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L) (ε : ℝ)
    (approx : ApproxOn J p U.toContinuousLinearMap ε)
    (n s m k D : ℕ) (hm : 1 ≤ m) (wires : N ≤ n+s*m) (clocks : depth p ≤ k*D)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ m) :
    ∃ (A : Paper.Composition.Register) (q : Program (Fin N ⊕ A.Wire)),
      ApproxOn ((cleanEmbedding (Fin N) A.Wire).comp J) q U.toContinuousLinearMap ε ∧
      depth q ≤ depthBound ∧ Fintype.card (Fin N ⊕ A.Wire) ≤
        Assembly.mainPolynomial (n+s*m) (k*D) *
          (2*m+2)^(Assembly.mainExponent*(k*D+1)^2) := by
  obtain ⟨A,q,clean,depth,width⟩ := compress_native_schedule p n s m k D hm wires clocks arity
  exact ⟨A,q,approx.after_exact clean,depth,width⟩

theorem spread_power_le (n m e j b : ℕ)
    (budget : Nat.clog 2 (2*m+2)*j ≤ b*(n+2).log2) :
    (2*m+2)^(e*j) ≤ (n+2)^(e*b) := by
  let c := Nat.clog 2 (2*m+2)
  change (2*m+2)^(e*j) ≤ (n+2)^(e*b)
  calc
    _ ≤ (2^c)^(e*j) := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = 2^(e*(c*j)) := by
      rw [← pow_mul]
      exact congrArg (fun t : ℕ => 2^t) (by ac_rfl)
    _ ≤ 2^(e*b*(n+2).log2) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left e budget
    _ = (2^((n+2).log2))^(e*b) := by rw [← pow_mul,Nat.mul_comm ((n+2).log2)]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _

/-- The manuscript precision parameter bounds the full module envelope
at the error budget used in the hybrid argument. -/
theorem wideModuleWidth_precision (a C E s : ℕ) (hs : 1 ≤ s) (ε : ℝ) (hp : 0 < ε) :
    wideModuleWidth a C E (synthesisPrecision (synthesisTolerance s ε)+1) ≤
      wideModuleWidth a C E (⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3) := by
  have bound := wide_precision s hs ε hp
  dsimp only [wideModuleWidth]
  gcongr

/-- The gate-arity envelope is polynomial in the integer precision.
Its binary logarithm is therefore charged only once in the exponent
of the manuscript width bound. -/
theorem wideModuleWidth_log (a C E L : ℕ) :
    let A := (a+1)*(1+C*(a+5)^E)
    Nat.clog 2 (2*(wideModuleWidth a C E L+2)+2) ≤
      Nat.clog 2 (2*A+6)+(2+2*E)*Nat.clog 2 (L+1) := by
  intro A
  let m := 1+a*L^2
  let x := L+1
  let D := 2+2*E
  have one : 1 ≤ x^2 := Nat.one_le_pow _ _ (by dsimp [x]; omega)
  have lh : L^2 ≤ x^2 := Nat.pow_le_pow_left (Nat.le_succ _) _
  have small : m ≤ (a+1)*x^2 := by
    calc
      _ ≤ x^2+a*x^2 := Nat.add_le_add one (Nat.mul_le_mul_left _ lh)
      _ = _ := by ring
  have big : m+4 ≤ (a+5)*x^2 := by
    calc
      _ ≤ (a+1)*x^2+4*x^2 := Nat.add_le_add small (by simpa using Nat.mul_le_mul_left 4 one)
      _ = _ := by ring
  have width : wideModuleWidth a C E L ≤ A*x^D := by
    change m+m*(C*(m+4)^E) ≤ _
    have main : m*(C*(m+4)^E) ≤ ((a+1)*x^2)*(C*(((a+5)*x^2)^E)) :=
      Nat.mul_le_mul small (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _))
    have top : x^2 ≤ x^D := Nat.pow_le_pow_right (by dsimp [x]; omega) (by dsimp [D]; omega)
    calc
      _ ≤ (a+1)*x^D+((a+1)*x^2)*(C*(((a+5)*x^2)^E)) :=
        Nat.add_le_add (small.trans (Nat.mul_le_mul_left _ top)) main
      _ = _ := by dsimp [A,D]; rw [mul_pow,pow_add,pow_mul]; ring
  have oneD : 1 ≤ x^D := Nat.one_le_pow _ _ (by dsimp [x]; omega)
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ (2*A+6)*x^D := by
      have mul := Nat.mul_le_mul_left 2 width
      have add := Nat.mul_le_mul_left 6 oneD
      nlinarith
    _ ≤ 2^(Nat.clog 2 (2*A+6)) * (2^(Nat.clog 2 x))^D :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mul_comm (Nat.clog 2 x)]

/-- A finite polynomial-width threshold for the native schedule. The
condition on `D` is the integer form of the squared-depth times log-spread
budget. The polynomial prefactor still records sites and workspace. -/
theorem compress_native_schedule_polynomial {N : ℕ} (p : Program (Fin N))
    (n s m k D b : ℕ) (hm : 1 ≤ m) (wires : N ≤ n+s*m) (clocks : depth p ≤ k*D)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ m)
    (budget : (Nat.clog 2 (2*m+2))*(k*D+1)^2 ≤ b*(n+2).log2) :
    Paper.implementsWithin p depthBound
      (Assembly.mainPolynomial (n+s*m) (k*D) * (n+2)^(Assembly.mainExponent*b)) := by
  obtain ⟨A,q,hc,d,w⟩ := compress_native_schedule p n s m k D hm wires clocks arity
  refine ⟨A,q,hc,d,w.trans (Nat.mul_le_mul_left _ ?_)⟩
  exact spread_power_le n m Assembly.mainExponent ((k*D+1)^2) b budget

/-- An explicit chunk length for the polynomial-width budget. Positive
chunks of this size absorb the extra stage in the spread exponent. -/
def wideChunkLength (n m k : ℕ) : ℕ :=
  Nat.sqrt ((n+2).log2 / ((k+1)^2 * Nat.clog 2 (2*m+2)))

theorem wideChunkLength_budget (n m k D : ℕ)
    (hd : 1 ≤ D) (chunk : D ≤ wideChunkLength n m k) :
    Nat.clog 2 (2*m+2)*(k*D+1)^2 ≤ (n+2).log2 := by
  let c := Nat.clog 2 (2*m+2)
  let r := (k+1)^2*c
  have hD : D^2 ≤ (n+2).log2 / r :=
    (Nat.pow_le_pow_left chunk 2).trans (Nat.sqrt_le' _)
  have step : k*D+1 ≤ (k+1)*D := by rw [Nat.add_mul,one_mul]; omega
  calc
    _ ≤ c*(((k+1)*D)^2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step _)
    _ = D^2*r := by dsimp [r]; rw [mul_pow]; ac_rfl
    _ ≤ ((n+2).log2 / r)*r := Nat.mul_le_mul_right _ hD
    _ ≤ _ := Nat.div_mul_le_self _ _

/-- Compile polynomial-width chunks of an already synthesized native
schedule. The workspace for exact compression is reused across chunks.
The pre-existing physical state, including synthesis leakage, is the
input to each exact chunk. -/
theorem serial_native_schedule {N : ℕ} (p : Program (Fin N))
    (n s m t r : ℕ) (hm : 1 ≤ m) (wires : N ≤ n+s*m) (fits : depth p ≤ r*t)
    (arity : ArityAtMost m p)
    (budget : Nat.clog 2 (2*m+2)*(t+1)^2 ≤ (n+2).log2) :
    Paper.implementsWithin p (r*depthBound)
      (max N (Assembly.mainPolynomial (n+s*m) t * (n+2)^Assembly.mainExponent)) := by
  let W := max N (Assembly.mainPolynomial (n+s*m) t * (n+2)^Assembly.mainExponent)
  have compile (chunk : Program (Fin N)) (ar : ArityAtMost m chunk) (small : depth chunk ≤ t) :
      ∃ q : Program (Fin N ⊕ Fin (W-N)), Clean q (run chunk) ∧ depth q ≤ depthBound := by
    obtain ⟨A,q,h,d,w⟩ := compress_native_schedule_polynomial chunk n s m 1 t 1 hm wires
      (by simpa using small) ar (by simpa using budget)
    apply Manuscript.fixed_workspace A q h d
    exact w.trans (by simpa only [one_mul,mul_one] using (le_max_right N
      (Assembly.mainPolynomial (n+s*m) t * (n+2)^Assembly.mainExponent)))
  have build (r : ℕ) (p : Program (Fin N)) (fits : depth p ≤ r*t) (ar : ArityAtMost m p) :
      ∃ q : Program (Fin N ⊕ Fin (W-N)), Clean q (run p) ∧ depth q ≤ r*depthBound := by
    induction r generalizing p with
    | zero =>
      have empty := List.length_eq_zero_iff.mp (by simpa [depth] using fits)
      subst p
      exact ⟨[],⟨1,by simp,fun ψ => by simp⟩,by simp [depth]⟩
    | succ r ih =>
      have rest : depth (p.drop t) ≤ r*t := by
        simp only [depth,List.length_drop] at *
        rw [Nat.succ_mul] at fits
        omega
      obtain ⟨f,hf,df⟩ := compile (p.take t) (fun l hl => ar l (List.mem_of_mem_take hl))
        (by simp [depth])
      obtain ⟨b,hb,db⟩ := ih (p.drop t) rest (fun l hl => ar l (List.mem_of_mem_drop hl))
      refine ⟨f++b,?_,?_⟩
      · simpa only [List.take_append_drop] using Manuscript.clean_append hf hb
      · simp only [depth,List.length_append]
        rw [Nat.succ_mul,add_comm]
        exact Nat.add_le_add db df
  obtain ⟨q,h,d⟩ := build r p fits arity
  refine ⟨⟨Fin (W-N),inferInstance,inferInstance⟩,q,h,d,?_⟩
  change Fintype.card (Fin N ⊕ Fin (W-N)) ≤ W
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  exact Nat.add_sub_of_le (le_max_left _ _) |>.le

open ChannelComparison LocalNormalization in
/-- Corollary 2.4 for partitioned clocks with a bounded-arity native
part. This includes the reduced-output estimate at every reference
dimension. The synthesis hypothesis is supplied explicitly. -/
theorem compress_wide_partitioned {γ : ℝ} (vas : VasconcelosWide γ) :
    ∃ C E : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (bs : List (PartitionedLayer L)) (s : ℕ) (spos : 1 ≤ s)
      (sites : (bs.map PartitionedLayer.singles).sum ≤ s)
      (ε : ℝ) (hp : 0 < ε) (hs : ε < 1)
      (native : ∀ b ∈ bs, ArityAtMost 2 b.native),
      let n := Fintype.card L
      let k := max (3*(generalizedDepth*vas.depthConstant)) 1
      let m := wideModuleWidth ⌈vas.ancillaryConstant⌉₊ C E
        (⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3) + 2
      ∃ (R A : Paper.Composition.Register)
        (q : Program (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ A.Wire)),
        let J := (cleanEmbedding (Fin (Fintype.card (L ⊕ R.Wire))) A.Wire).comp
          ((wireIsometry (Fintype.equivFin (L ⊕ R.Wire))).comp (cleanEmbedding L R.Wire))
        (∀ (ρ : Type) [Fintype ρ] [DecidableEq ρ]
          (X : Matrix ((L → Bool) × ρ) ((L → Bool) × ρ) ℂ),
          traceNorm (partialTrace (outputLayout R.Wire A.Wire ρ)
            (channel (ChannelComparison.amplify (isometryMatrix ((nativeIsometry q).comp J))) X) -
            channel (ChannelComparison.amplify (isometryMatrix (PartitionedLayer.idealRun bs))) X)
            ≤ ε*traceNorm X) ∧
        depth q ≤ depthBound ∧
        Fintype.card (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ A.Wire) ≤
          Assembly.mainPolynomial (n+s*m) (k*bs.length) *
            (2*m+2)^(Assembly.mainExponent*(k*bs.length+1)^2) := by
  obtain ⟨C,E,H⟩ := wide_partitioned_native vas
  refine ⟨C,E,?_⟩
  intro L _ _ bs s spos sites ε hp hs native n k m
  let η := synthesisTolerance s ε
  obtain ⟨ep,es,budget⟩ := synthesisTolerance_bounds s hp hs
  obtain ⟨R,p,approx,clocks,width,arity⟩ := H bs η ep es native
  let e := Fintype.equivFin (L ⊕ R.Wire)
  have mBound : wideModuleWidth ⌈vas.ancillaryConstant⌉₊ C E (synthesisPrecision η+1) + 2 ≤ m :=
    Nat.add_le_add_right (wideModuleWidth_precision _ _ _ s spos ε hp) 2
  have hm : 1 ≤ m := (by decide : 1 ≤ 2).trans (Nat.le_add_left _ _)
  have w : Fintype.card (L ⊕ R.Wire) ≤ n+s*m := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add_left (width.trans (Nat.mul_le_mul sites mBound)) _
  have d : depth (p.map (Layer.rename e.toEmbedding)) ≤ k*bs.length := by simpa [depth] using clocks
  have ar : ArityAtMost m (p.map (Layer.rename e.toEmbedding)) :=
    arity_rename m _ _ (fun l hl g hg => (arity l hl g hg).trans mBound)
  obtain ⟨A,q,h,d,w⟩ := compress_approximate_native_schedule _
    _ _ _ ((cleanApprox_iff_approxOn _ _ _).mp approx |>.rename e) n s m k bs.length hm w d ar
  refine ⟨R,A,q,?_,d,w⟩
  intro ρ _ _ X
  have ketBudget : ((bs.map PartitionedLayer.singles).sum : ℝ)*η ≤ ε/2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast sites) ep.le).trans budget
  have normNonneg : 0 ≤ traceNorm X := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  rw [← discard_ideal R.Wire A.Wire ρ (PartitionedLayer.idealRun bs) X,← partialTrace_sub]
  exact (partialTrace_traceNorm_le _ _).trans ((approxOn_traceNorm _ q _ _ h X).trans
    (mul_le_mul_of_nonneg_right (by linarith) normNonneg))

/-- The polynomial-width serial variant for partitioned inputs. Synthesize
the entire source once, then compress consecutive native chunks on one
reused exact workspace. The joint isometry error is at most `ε/2`. -/
theorem serial_wide_partitioned {γ : ℝ} (vas : VasconcelosWide γ) :
    ∃ C E : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (bs : List (PartitionedLayer L)) (s : ℕ), 1 ≤ s →
      (bs.map PartitionedLayer.singles).sum ≤ s →
      ∀ ε : ℝ, 0 < ε → ε < 1 → (∀ b ∈ bs, ArityAtMost 2 b.native) →
      let n := Fintype.card L
      let k := max (3*(generalizedDepth*vas.depthConstant)) 1
      let m := wideModuleWidth ⌈vas.ancillaryConstant⌉₊ C E
        (⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3) + 2
      let t := wideChunkLength n m 1
      0 < t →
      ∃ (R A : Paper.Composition.Register)
        (q : Program (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ A.Wire)),
        let J := (cleanEmbedding (Fin (Fintype.card (L ⊕ R.Wire))) A.Wire).comp
          ((wireIsometry (Fintype.equivFin (L ⊕ R.Wire))).comp (cleanEmbedding L R.Wire))
        ApproxOn J q (PartitionedLayer.idealRun bs).toContinuousLinearMap (ε/2) ∧
        depth q ≤ ((k*bs.length) ⌈/⌉ t)*depthBound ∧
        Fintype.card (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ A.Wire) ≤
          max (n+s*m) (Assembly.mainPolynomial (n+s*m) t * (n+2)^Assembly.mainExponent) := by
  obtain ⟨C,E,H⟩ := wide_partitioned_native vas
  refine ⟨C,E,?_⟩
  intro L _ _ bs s spos sites ε hp hs native n k m t ht
  let η := synthesisTolerance s ε
  obtain ⟨ep,es,budget⟩ := synthesisTolerance_bounds s hp hs
  obtain ⟨R,p,approx,clocks,width,arity⟩ := H bs η ep es native
  let e := Fintype.equivFin (L ⊕ R.Wire)
  have mBound : wideModuleWidth ⌈vas.ancillaryConstant⌉₊ C E (synthesisPrecision η+1) + 2 ≤ m :=
    Nat.add_le_add_right (wideModuleWidth_precision _ _ _ s spos ε hp) 2
  have hm : 1 ≤ m := (by decide : 1 ≤ 2).trans (Nat.le_add_left _ _)
  have w : Fintype.card (L ⊕ R.Wire) ≤ n+s*m := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add_left (width.trans (Nat.mul_le_mul sites mBound)) _
  have fit : k*bs.length ≤ ((k*bs.length) ⌈/⌉ t)*t := by
    simpa only [smul_eq_mul,mul_comm] using le_smul_ceilDiv (b := k*bs.length) ht
  have d : depth (p.map (Layer.rename e.toEmbedding)) ≤ ((k*bs.length) ⌈/⌉ t)*t := by
    simpa [depth] using clocks.trans fit
  have ar : ArityAtMost m (p.map (Layer.rename e.toEmbedding)) :=
    arity_rename m _ _ (fun l hl g hg => (arity l hl g hg).trans mBound)
  have bound : Nat.clog 2 (2*m+2)*(t+1)^2 ≤ (n+2).log2 := by
    simpa only [one_mul] using wideChunkLength_budget n m 1 t ht le_rfl
  obtain ⟨A,q,clean,depth,width⟩ := serial_native_schedule _ n s m t _ hm w d ar bound
  have h := (((cleanApprox_iff_approxOn _ _ _).mp approx).rename e).after_exact clean
  obtain ⟨z,hz,herr⟩ := h
  have ketBudget : ((bs.map PartitionedLayer.singles).sum : ℝ)*η ≤ ε/2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast sites) ep.le).trans budget
  exact ⟨R,A,q,⟨z,hz,herr.trans ketBudget⟩,depth,width.trans (max_le_max w le_rfl)⟩
open ChannelComparison LocalNormalization in
/-- Corollary 2.4 for arbitrary two-local input clocks. The phase
site budget is linear in the original number of gate occurrences. -/
theorem compress_wide_two_local {γ : ℝ} (vas : VasconcelosWide γ) :
    ∃ C E : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (p : CProgram L) (locality : ∀ l ∈ p, l.Local 2)
      (ε : ℝ), 0 < ε → ε < 1 →
      let s := max 1 ((2*replacementDepth)*LocalParallel.cgateCount p)
      let D := replacementDepth*cdepth p
      let n := Fintype.card L
      let k := max (3*(generalizedDepth*vas.depthConstant)) 1
      let m := wideModuleWidth ⌈vas.ancillaryConstant⌉₊ C E
        (⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3) + 2
      ∃ (U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L) (z : ℂ) (R A : Paper.Composition.Register)
        (q : Program (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ A.Wire)),
        let J := (cleanEmbedding (Fin (Fintype.card (L ⊕ R.Wire))) A.Wire).comp
          ((wireIsometry (Fintype.equivFin (L ⊕ R.Wire))).comp (cleanEmbedding L R.Wire))
        ‖z‖ = 1 ∧ (∀ ψ, (U ψ).ofLp = z • crun p ψ.ofLp) ∧
        (∀ (ρ : Type) [Fintype ρ] [DecidableEq ρ]
          (X : Matrix ((L → Bool) × ρ) ((L → Bool) × ρ) ℂ),
          traceNorm (partialTrace (outputLayout R.Wire A.Wire ρ)
            (channel (ChannelComparison.amplify (isometryMatrix ((nativeIsometry q).comp J))) X) -
            channel (ChannelComparison.amplify (isometryMatrix U)) X)
            ≤ ε*traceNorm X) ∧
        depth q ≤ depthBound ∧
        Fintype.card (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ A.Wire) ≤
          Assembly.mainPolynomial (n+s*m) (k*D) *
            (2*m+2)^(Assembly.mainExponent*(k*D+1)^2)  := by
  obtain ⟨C,E,H⟩ := compress_wide_partitioned vas
  refine ⟨C,E,?_⟩
  intro L _ _ p hp ε ep es s D n k m
  obtain ⟨bs,z,hz,clocks,sites,arity,exactly⟩ := partition_two_local p hp
  obtain ⟨R,A,q,err,d,w⟩ := H bs s (le_max_left _ _)
    (sites.trans (le_max_right _ _)) ε ep es arity
  refine ⟨PartitionedLayer.idealRun bs,z,R,A,q,hz,exactly,err,d,w.trans ?_⟩
  unfold Assembly.mainPolynomial
  gcongr

/-- The uniform finite serial bound expressed in the depth and
gate count of the original two-local input. -/
theorem serial_wide_two_local {γ : ℝ} (vas : VasconcelosWide γ) :
    ∃ C E : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (p : CProgram L) (locality : ∀ l ∈ p, l.Local 2)
      (ε : ℝ), 0 < ε → ε < 1 →
      let s := max 1 ((2*replacementDepth)*LocalParallel.cgateCount p)
      let D := replacementDepth*cdepth p
      let n := Fintype.card L
      let k := max (3*(generalizedDepth*vas.depthConstant)) 1
      let m := wideModuleWidth ⌈vas.ancillaryConstant⌉₊ C E
        (⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3) + 2
      let t := wideChunkLength n m 1
      0 < t →
      ∃ (U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L) (z : ℂ) (R A : Paper.Composition.Register)
        (q : Program (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ A.Wire)),
        let J := (cleanEmbedding (Fin (Fintype.card (L ⊕ R.Wire))) A.Wire).comp
          ((wireIsometry (Fintype.equivFin (L ⊕ R.Wire))).comp (cleanEmbedding L R.Wire))
        ‖z‖ = 1 ∧ (∀ ψ, (U ψ).ofLp = z • crun p ψ.ofLp) ∧
        ApproxOn J q U.toContinuousLinearMap (ε/2) ∧
        depth q ≤ ((k*D) ⌈/⌉ t)*depthBound ∧
        Fintype.card (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ A.Wire) ≤
          max (n+s*m) (Assembly.mainPolynomial (n+s*m) t * (n+2)^Assembly.mainExponent) := by
  obtain ⟨C,E,H⟩ := serial_wide_partitioned vas
  refine ⟨C,E,?_⟩
  intro L _ _ p hp ε ep es s D n k m t ht
  obtain ⟨bs,z,hz,clocks,sites,arity,exactly⟩ := LocalNormalization.partition_two_local p hp
  obtain ⟨R,A,q,err,d,w⟩ := H bs s (le_max_left _ _)
    (sites.trans (le_max_right _ _)) ε ep es arity ht
  have chunks : (k*bs.length) ⌈/⌉ t ≤ (k*D) ⌈/⌉ t :=
    (gc_mul_ceilDiv ht).monotone_l (Nat.mul_le_mul_left _ clocks)
  exact ⟨PartitionedLayer.idealRun bs,z,R,A,q,hz,exactly,err,
    d.trans (Nat.mul_le_mul_right _ chunks),w⟩


end
end DepthReduction.Exact.SharpenedApprox
