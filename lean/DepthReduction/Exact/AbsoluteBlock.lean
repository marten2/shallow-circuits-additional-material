module

public import DepthReduction.Exact.PhaseHoist

/-! # Single native compression between hoisted phase exteriors -/

@[expose] public section

namespace DepthReduction.Exact.AbsoluteBlock

open Circuit LocalParallel PhaseHoist ObliviousAA
open Paper.Composition (Register)

noncomputable section

variable {W : Type} [DecidableEq W] [Fintype W]

def nativeWidth (n d : ℕ) : ℕ :=
  Manuscript.Assembly.mainPolynomial n d * (2*n+2)^(Manuscript.Assembly.mainExponent*(d+1)^2)

theorem nativeWidth_mono {n N d D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    nativeWidth n d ≤ nativeWidth N D := by
  unfold nativeWidth Manuscript.Assembly.mainPolynomial
  gcongr <;> omega

/-- Bounded native depth is a T-depth certificate, including native
fanout. Numbering uses the full physical register of the middle. -/
theorem compress_native (p : Program W) (d : ℕ) (hd : depth p ≤ d) :
    ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
      SeparatedClocks q ∧ CClean q (run p) ∧ cdepth q ≤ Manuscript.depthBound ∧
      Fintype.card (W ⊕ R.Wire) ≤ nativeWidth (Fintype.card W) d := by
  let e := Fintype.equivFin W
  let pn := p.map (Layer.rename e.toEmbedding)
  let src := Manuscript.ofOrdinary pn
  have dt : src.tDepth ≤ d := by
    change (Manuscript.ofOrdinary pn).tDepth ≤ _
    rw [Manuscript.ofOrdinary_tDepth]
    simpa [pn,depth] using hd
  obtain ⟨R,q,qc,qd,qw⟩ := Manuscript.const_t_fanout src dt
  let f := Equiv.sumCongr e.symm (Equiv.refl R.Wire)
  have qc' : CClean (ofNative q) (crun (ofNative pn)) := by
    have eq : run src.program = run pn :=
      funext fun ψ => (src.program_run ψ).trans (Manuscript.ofOrdinary_run pn ψ)
    rw [show crun (ofNative pn) = run pn from funext (crun_ofNative _),← eq]
    exact (cclean_ofNative _ _).mpr qc
  refine ⟨R,cplace f.toEmbedding (ofNative q),separated_place _ (separated_ofNative _),?_,?_,?_⟩
  · have c := cclean_rename_logical e.symm (ofNative q) (ofNative pn)
        (nativePhase_ofNative _) (nativePhase_ofNative _) qc'
    have eq : crun (cplace e.symm.toEmbedding (ofNative pn)) = run p := by
      funext ψ
      have v : relabel e.symm (relabel e ψ) = ψ := by
        funext x
        simp [relabel,Function.comp_def]
      nth_rw 1 [← v]
      rw [crun_place_equiv _ _ (nativePhase_ofNative _),crun_ofNative]
      have h := rename_run e p ψ
      change run pn (relabel e ψ) = relabel e (run p ψ) at h
      rw [h]
      funext x
      simp [relabel,Function.comp_def]
    rwa [eq] at c
  · rw [cplace_depth,cdepth_ofNative]
    exact qd
  · rw [Fintype.card_sum]
    simpa only [Fintype.card_sum,Fintype.card_fin,nativeWidth] using qw

private theorem crun_smul {X : Type} [DecidableEq X] (p : CProgram X) (z : ℂ) (v : Ket X) :
    crun p (z • v) = z • crun p v := by rw [← crunLinear_apply,map_smul,crunLinear_apply]

/-- Replace only the hoisted native middle by its clean compressed
implementation. Exterior clocks preserve the new compression work. -/
theorem compress_block {S : Finset W} {u : Ket W →ₗ[ℂ] Ket W} {a : ℂ}
    (b : Block S u a) (d : ℕ) (hd : cdepth b.parts.mid ≤ d) :
    ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)) (z : ℂ),
      SeparatedClocks q ∧ ‖z‖ = 1 ∧ cdepth q ≤ Manuscript.depthBound+8 ∧
      Fintype.card (W ⊕ R.Wire) ≤ nativeWidth (Fintype.card (W ⊕ b.work.Wire)) d ∧
      ∀ ψ, FreshBlocks.block (crun q) ψ = (z*a) • u ψ := by
  let A := b.work.Wire
  obtain ⟨p,hp⟩ := native_extract b.parts.mid b.parts.midOK
  have pd : depth p ≤ d := by rw [← cdepth_ofNative, hp]; exact hd
  obtain ⟨R,mid,ms,mc,md,mw⟩ := compress_native p d pd
  obtain ⟨pre,ps,pd',pe⟩ := separate b.parts.pre b.parts.preOK
  obtain ⟨post,ts,td,te⟩ := separate b.parts.post b.parts.postOK
  let e := Equiv.sumAssoc W A R.Wire
  let f : W ⊕ A ↪ (W ⊕ A) ⊕ R.Wire := Function.Embedding.inl
  let core := cplace f pre ++ mid ++ cplace f post
  have cs : SeparatedClocks core :=
    separated_append (separated_append (separated_place _ ps) ms) (separated_place _ ts)
  obtain ⟨z,hz,act⟩ := mc
  refine ⟨b.work.sum R,cplace e.toEmbedding core,z,separated_place _ cs,hz,?_,?_,?_⟩
  · rw [cplace_depth]
    have eq (x y : CProgram ((W ⊕ A) ⊕ R.Wire)) :
        cdepth (x++y) = cdepth x+cdepth y := List.length_append
    change cdepth (cplace f pre ++ mid ++ cplace f post) ≤ _
    rw [eq,eq,cplace_depth,cplace_depth]
    have d1 := b.parts.preDepth
    have d2 := b.parts.postDepth
    omega
  · rw [← Fintype.card_congr e]
    exact mw
  · intro ψ
    have clean (χ : Ket (W ⊕ A)) : crun core (cleanInput χ) =
        z • cleanInput (crun b.parts.program χ) := by
      change crun (cplace f pre ++ mid ++ cplace f post) (cleanInput χ) = _
      rw [crun_append,crun_append,crun_idle_clean pre (separated_nativePhase ps),act,
        crun_smul,crun_idle_clean post (separated_nativePhase ts),te,pe,← crun_ofNative p,hp]
      simp only [Pieces.program,crun_append]
    funext x
    change crun (cplace e.toEmbedding core) (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
    rw [← nested_input (A := A) (B := R.Wire) ψ,crun_place_equiv _ _ (separated_nativePhase cs),
      clean,relabel_smul]
    have xeq : Sum.elim x (fun _ : A ⊕ R.Wire => false) ∘ e =
        Sum.elim (Sum.elim x (fun _ : A => false)) (fun _ : R.Wire => false) := by
      funext i
      rcases i with (i|i)|i <;> rfl
    change z * cleanInput (A := R.Wire) (crun b.parts.program (cleanInput ψ))
      (Sum.elim x (fun _ => false) ∘ e) = _
    rw [xeq]
    change z * (if ∀ _ : R.Wire, false = false then
        crun b.parts.program (cleanInput ψ) (Sum.elim x (fun _ => false)) else 0) = _
    rw [ite_eq_left (fun _ => rfl)]
    have block := congrFun (b.zero ψ) x
    change crun b.parts.program (cleanInput ψ) (Sum.elim x (fun _ => false)) = a * u ψ x at block
    rw [block]
    change z * (a * u ψ x) = (z*a)*u ψ x
    rw [mul_assoc]

where relabel_smul {X Y : Type} (e : X ≃ Y) (z : ℂ) (v : Ket X) :
    relabel e (z • v) = z • relabel e v := rfl

end
end DepthReduction.Exact.AbsoluteBlock
