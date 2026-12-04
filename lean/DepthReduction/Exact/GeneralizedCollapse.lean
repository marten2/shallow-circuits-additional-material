module

public import DepthReduction.Exact.GeneralizedParallel

/-! # Exact generalized-gate compilation with a reusable workspace -/

@[expose] public section

namespace DepthReduction.Exact.GeneralizedCollapse

open Circuit LocalParallel GeneralizedParallel MagicNormalization

noncomputable section

variable {W A B : Type} [DecidableEq W] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype A] [Fintype B]

private theorem relabel_smul {X Y : Type} (e : X ≃ Y) (z : ℂ) (v : Ket X) :
    relabel e (z • v) = z • relabel e v := rfl

private theorem crun_smul {X : Type} [DecidableEq X] (p : CProgram X) (z : ℂ) (v : Ket X) :
    crun p (z • v) = z • crun p v := by rw [← crunLinear_apply,map_smul,crunLinear_apply]

theorem clean_appendWork (p : CProgram (W ⊕ A)) (ok : NativePhase p) {u : Ket W → Ket W}
    (h : CClean p u) :
    CClean (cplace (Equiv.sumAssoc W A B).toEmbedding
      (cplace Function.Embedding.inl p)) u := by
  obtain ⟨z,hz,h⟩ := h
  refine ⟨z,hz,fun ψ => ?_⟩
  rw [← nested_input (A := A) (B := B) ψ,
    crun_place_equiv _ _ (nativePhase_place _ ok),crun_idle_clean p ok,h,
    Manuscript.cleanInput_smul,relabel_smul,nested_input]

private theorem rename_clean_input (e : A ≃ B) (ψ : Ket W) :
    relabel (Equiv.sumCongr (Equiv.refl W) e) (cleanInput ψ) = cleanInput ψ := by
  funext x
  have eq : (∀ a : A, x (.inr (e a)) = false) ↔ ∀ b : B, x (.inr b) = false :=
    ⟨fun h b => by simpa using h (e.symm b),fun h a => h (e a)⟩
  simp [relabel,cleanInput,Function.comp_def,eq]

theorem clean_renameWork (e : A ≃ B) (p : CProgram (W ⊕ A)) (ok : NativePhase p)
    {u : Ket W → Ket W} (h : CClean p u) :
    CClean (cplace (Equiv.sumCongr (Equiv.refl W) e).toEmbedding p) u := by
  obtain ⟨z,hz,h⟩ := h
  refine ⟨z,hz,fun ψ => ?_⟩
  rw [← rename_clean_input e ψ,crun_place_equiv _ _ ok,h,relabel_smul,rename_clean_input]

/-- Pad an arbitrary private work register to a given common size. The
padded circuit has exactly the same clock count. -/
theorem fixed_workspace_angles (P : ℝ → Prop) (p : CProgram (W ⊕ A)) (ok : NativePhase p) {u : Ket W → Ket W}
    (h : CClean p u) (pa : LocalParallel.Gatewise (AllowedAngle P) p) (M : ℕ) (fits : Fintype.card A ≤ M) :
    ∃ r : CProgram (W ⊕ Fin M), NativePhase r ∧ LocalParallel.Gatewise (AllowedAngle P) r ∧ CClean r u ∧ cdepth r = cdepth p := by
  let S := Fin (M-Fintype.card A)
  let e : A ⊕ S ≃ Fin M := Fintype.equivOfCardEq (by
    simp only [S,Fintype.card_sum,Fintype.card_fin]; omega)
  let q : CProgram (W ⊕ (A ⊕ S)) :=
    cplace (Equiv.sumAssoc W A S).toEmbedding (cplace Function.Embedding.inl p)
  have qo : NativePhase q := nativePhase_place _ (nativePhase_place _ ok)
  refine ⟨cplace (Equiv.sumCongr (Equiv.refl W) e).toEmbedding q,nativePhase_place _ qo,
    allowedAngle_place P _ (allowedAngle_place P _ (allowedAngle_place P _ pa)),
    clean_renameWork e q qo (clean_appendWork p ok h),?_⟩
  rw [cplace_depth]
  change cdepth (cplace (Equiv.sumAssoc W A S).toEmbedding (cplace Function.Embedding.inl p)) = _
  rw [cplace_depth,cplace_depth]

theorem fixed_workspace (p : CProgram (W ⊕ A)) (ok : NativePhase p) {u : Ket W → Ket W}
    (h : CClean p u) (M : ℕ) (fits : Fintype.card A ≤ M) :
    ∃ r : CProgram (W ⊕ Fin M), NativePhase r ∧ CClean r u ∧ cdepth r = cdepth p := by
  obtain ⟨r,ro,_,rc,rd⟩ := fixed_workspace_angles (fun _ => True) p ok h
    (by intro l hl g hg; cases g <;> simp [AllowedAngle]) M fits
  exact ⟨r,ro,rc,rd⟩

theorem clean_shared_append (p q : CProgram (W ⊕ A))
    {u v : Ket W → Ket W} (hp : CClean p u) (hq : CClean q v) :
    CClean (p++q) (v ∘ u) := by
  obtain ⟨z,hz,ep⟩ := hp
  obtain ⟨w,hw,eq⟩ := hq
  refine ⟨z*w,by rw [norm_mul,hz,hw,mul_one],fun ψ => ?_⟩
  rw [crun_append,ep,crun_smul,eq,smul_smul]
  rfl

/-- Arbitrary serial depth compiles with constant-factor overhead,
using one polynomial workspace that is reset after every clock. -/
theorem compile_generalized_angles (P : ℝ → Prop) :
    ∃ C E : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], ∀ (p : CProgram W), (∀ l ∈ p, ∀ g ∈ l.gates, GeneralizedGate g ∧ AllowedAngle P g) →
      ∃ (q : CProgram (W ⊕ Fin (Fintype.card W*(C*(Fintype.card W+4)^E)))),
        NativePhase q ∧ LocalParallel.Gatewise (AllowedAngle P) q ∧ CClean q (crun p) ∧ cdepth q ≤ generalizedDepth*cdepth p := by
  obtain ⟨C,E,H⟩ := generalized_layer_angles P
  refine ⟨C,E,fun {W} _ _ p hp => ?_⟩
  let M := Fintype.card W*(C*(Fintype.card W+4)^E)
  induction p with
  | nil => exact ⟨[],nativePhase_ofNative [],allowedAngle_ofNative P [],⟨1,by simp,fun ψ => by simp [crun]⟩,Nat.zero_le _⟩
  | cons l p ih =>
    obtain ⟨A,q,qo,qa,qc,qd,qw⟩ := H l (hp l List.mem_cons_self)
    obtain ⟨r,ro,ra,rc,rd⟩ := fixed_workspace_angles P q qo qc qa M qw
    obtain ⟨s,so,sa,sc,sd⟩ := ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
    refine ⟨r++s,nativePhase_append ro so,
      (fun l hl => (List.mem_append.mp hl).elim (ra l) (sa l)),clean_shared_append r s rc sc,?_⟩
    rw [show cdepth (r++s) = cdepth r+cdepth s from List.length_append,rd]
    change _ ≤ generalizedDepth*(p.length+1)
    rw [Nat.mul_succ,add_comm]
    exact Nat.add_le_add sd qd

theorem compile_generalized_uniform :
    ∃ C E : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], ∀ (p : CProgram W), Generalized p →
      ∃ (q : CProgram (W ⊕ Fin (Fintype.card W*(C*(Fintype.card W+4)^E)))),
        NativePhase q ∧ CClean q (crun p) ∧ cdepth q ≤ generalizedDepth*cdepth p := by
  obtain ⟨C,E,H⟩ := compile_generalized_angles (fun _ => True)
  refine ⟨C,E,fun p hp => ?_⟩
  obtain ⟨q,qo,_,qc,qd⟩ := H p
    (fun l hl g hg => ⟨hp l hl g hg,by cases g <;> simp [AllowedAngle]⟩)
  exact ⟨q,qo,qc,qd⟩

theorem compile_generalized :
    ∃ C E : ℕ, ∀ (p : CProgram W), Generalized p →
      ∃ (q : CProgram (W ⊕ Fin (Fintype.card W*(C*(Fintype.card W+4)^E)))),
        NativePhase q ∧ CClean q (crun p) ∧ cdepth q ≤ generalizedDepth*cdepth p := by
  obtain ⟨C,E,H⟩ := compile_generalized_uniform
  exact ⟨C,E,H (W := W)⟩

/-- Explicit exact depth, width and magic-level bounds for the
generalized input syntax. The stage bound depends on input depth. -/
theorem exact_generalized_collapse :
    ∃ C E : ℕ, ∀ (p : CProgram W), Generalized p →
      ∃ (q : CProgram (W ⊕ Fin (Fintype.card W*(C*(Fintype.card W+4)^E)))),
        NativePhase q ∧ CClean q (crun p) ∧
        MagicLevel q (generalizedDepth*cdepth p) ∧
        cdepth q ≤ 2*(generalizedDepth*cdepth p) ∧
        nativeTDepth q ≤ generalizedDepth*cdepth p := by
  obtain ⟨C,E,H⟩ := compile_generalized (W := W)
  refine ⟨C,E,fun p ok => ?_⟩
  obtain ⟨r,ro,rc,rd⟩ := H p ok
  obtain ⟨q,qo,qm,qd,eq⟩ := magic_of_nativePhase r ro
  obtain ⟨m,hm,me⟩ := qm
  have mag : MagicLevel q (generalizedDepth*cdepth p) := ⟨m,hm.trans rd,me⟩
  obtain ⟨z,hz,act⟩ := rc
  exact ⟨q,qo,⟨z,hz,fun ψ => (eq _).trans (act ψ)⟩,mag,
    qd.trans (Nat.mul_le_mul_left 2 rd),nativeTDepth_le_magicLevel _ _ mag⟩

/-- Serial constant-factor bound, with polynomial work independent of
the serial length and the depth-budget parameters. -/
theorem exact_constant_factor_collapse :
    ∃ C E : ℕ, ∀ (p : CProgram W), Generalized p → ∀ c f : ℕ, cdepth p ≤ c*f →
      ∃ (q : CProgram (W ⊕ Fin (Fintype.card W*(C*(Fintype.card W+4)^E)))),
        NativePhase q ∧ CClean q (crun p) ∧
        cdepth q ≤ (2*generalizedDepth*c)*f ∧
        MagicLevel q ((generalizedDepth*c)*f) := by
  obtain ⟨C,E,H⟩ := exact_generalized_collapse (W := W)
  refine ⟨C,E,fun p h c f d => ?_⟩
  obtain ⟨q,qo,qc,⟨m,hm,eq⟩,qd,_⟩ := H p h
  refine ⟨q,qo,qc,?_,⟨m,?_,eq⟩⟩
  · rw [Nat.mul_assoc,Nat.mul_assoc]
    exact qd.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d))
  · rw [Nat.mul_assoc]
    exact hm.trans (Nat.mul_le_mul_left _ d)

end
end DepthReduction.Exact.GeneralizedCollapse
