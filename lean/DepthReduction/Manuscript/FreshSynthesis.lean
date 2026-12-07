module

public import DepthReduction.Manuscript.ApproxParallel
public import DepthReduction.CircuitGateCount

/-! # Serial synthesis with disjoint fresh workspace -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Exact FanoutExpansion
open ObliviousAA (RegisterKet cleanEmbedding cleanEmbedding_apply)
open Paper.Composition (Register)

noncomputable section

variable {L A B M : Type} [Fintype M] [DecidableEq M] [Fintype L] [Fintype A] [Fintype B]
  [DecidableEq L] [DecidableEq A] [DecidableEq B]

private theorem assoc_clean :
    (wireIsometry (Equiv.sumAssoc L A B)).comp
      ((cleanEmbedding (L ⊕ A) B).comp (cleanEmbedding L A)) =
    cleanEmbedding L (A ⊕ B) := by
  ext ψ v
  have eq := congrFun (nested_input (L := L) (A := A) (B := B) ψ.ofLp) v
  change (cleanEmbedding (L ⊕ A) B (cleanEmbedding L A ψ)).ofLp
    (v ∘ Equiv.sumAssoc L A B) = (cleanEmbedding L (A ⊕ B) ψ).ofLp v
  simp only [cleanEmbedding_apply]
  exact eq

private theorem swap_clean :
    (wireIsometry (Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm A B))).comp
      (cleanEmbedding L (A ⊕ B)) = cleanEmbedding L (B ⊕ A) := by
  ext ψ v
  change (cleanEmbedding L (A ⊕ B) ψ).ofLp
    (v ∘ Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm A B)) = _
  simp only [cleanEmbedding_apply,cleanInput]
  have zeros : (∀ a : A ⊕ B, v (.inr (Equiv.sumComm A B a)) = false) ↔
      (∀ b : B ⊕ A, v (.inr b) = false) :=
    ⟨fun h b => by simpa only [Equiv.apply_symm_apply] using h ((Equiv.sumComm A B).symm b),
      fun h a => h _⟩
  change (if ∀ a : A ⊕ B, v (.inr (Equiv.sumComm A B a)) = false then _ else 0) = _
  simp only [zeros]
  rfl

/-- Add a second private workspace, laid out after the block's own
register. The error stays the same and no layer is added. -/
theorem CleanApprox.fresh_right {p : Program (L ⊕ A)}
    {U : RegisterKet L →L[ℂ] RegisterKet L} {ε : ℝ} (h : CleanApprox p U ε) :
    CleanApprox ((Circuit.parallel p ([] : Program B)).map
      (Layer.rename (Equiv.sumAssoc L A B).toEmbedding)) U ε := by
  have h' : ApproxOn (cleanEmbedding L A) p U ε := h
  have h'' := (h'.with_idle_work (D := B)).rename (Equiv.sumAssoc L A B)
  rw [assoc_clean] at h''
  exact h''

/-- The subroutine's logical coordinates can change between layers.
Conjugating by the corresponding wire bijection preserves its error. -/
theorem CleanApprox.rename_logical (e : L ≃ M) {p : Program (L ⊕ A)}
    {U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L} {ε : ℝ} (h : CleanApprox p U.toContinuousLinearMap ε) :
    CleanApprox (p.map (Layer.rename (Equiv.sumCongr e (Equiv.refl A)).toEmbedding))
      (((wireIsometry e).comp (U.comp (wireIsometry e.symm))).toContinuousLinearMap) ε := by
  let f := Equiv.sumCongr e (Equiv.refl A)
  let J := cleanEmbedding L A
  let K := cleanEmbedding M A
  let P := p.map (Layer.rename f.toEmbedding)
  have h₀ : ApproxOn J p U.toContinuousLinearMap ε := h
  obtain ⟨z,hz,h₁⟩ := h₀.rename f
  let E := (nativeIsometry P).toContinuousLinearMap.comp ((wireIsometry f).comp J).toContinuousLinearMap
    - z • ((wireIsometry f).comp J).toContinuousLinearMap.comp U.toContinuousLinearMap
  have carry (x : RegisterKet L) : wireIsometry f (J x) = K (wireIsometry e x) := by
    ext v
    change (J x).ofLp (v ∘ f) = _
    rw [cleanEmbedding_apply,cleanEmbedding_apply]
    rfl
  have cancel (x : RegisterKet M) : wireIsometry e (wireIsometry e.symm x) = x := by
    ext v
    change x.ofLp (v ∘ e ∘ e.symm) = x.ofLp v
    rw [show v ∘ e ∘ e.symm = v from funext (fun z => congrArg v (e.apply_symm_apply z))]
  refine ⟨z,hz,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h₁)
  intro x
  change ‖nativeIsometry P (K x) - z • K (wireIsometry e (U (wireIsometry e.symm x)))‖ ≤ _
  have hx : K x = wireIsometry f (J (wireIsometry e.symm x)) := by rw [carry,cancel]
  rw [← carry, hx]
  calc
    _ = ‖E (wireIsometry e.symm x)‖ := rfl
    _ ≤ ε * ‖wireIsometry e.symm x‖ :=
      ((E.le_opNorm _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
    _ = _ := by rw [(wireIsometry e.symm).norm_map]

/-- Recover a single zero workspace after indexing the original
module and adjoining the compiler's additional work register. -/
theorem ApproxOn.unindex_work {q : Program (M ⊕ B)} (e : L ⊕ A ≃ M)
    {U : RegisterKet L →L[ℂ] RegisterKet L} {ε : ℝ}
    (h : ApproxOn ((cleanEmbedding M B).comp
      ((wireIsometry e).comp (cleanEmbedding L A))) q U ε) :
    CleanApprox (q.map (Layer.rename
      ((Equiv.sumCongr e.symm (Equiv.refl B)).trans (Equiv.sumAssoc L A B)).toEmbedding)) U ε := by
  let f := (Equiv.sumCongr e.symm (Equiv.refl B)).trans (Equiv.sumAssoc L A B)
  have he : (wireIsometry f).comp ((cleanEmbedding M B).comp
      ((wireIsometry e).comp (cleanEmbedding L A))) = cleanEmbedding L (A ⊕ B) := by
    rw [← assoc_clean (L := L) (A := A) (B := B)]
    ext ψ v
    let x := v ∘ Equiv.sumAssoc L A B
    change (cleanEmbedding M B (wireIsometry e (cleanEmbedding L A ψ))).ofLp
      (x ∘ Equiv.sumCongr e.symm (Equiv.refl B)) =
        (cleanEmbedding (L ⊕ A) B (cleanEmbedding L A ψ)).ofLp x
    rw [cleanEmbedding_apply,cleanEmbedding_apply]
    have eq : ((x ∘ Equiv.sumCongr e.symm (Equiv.refl B)) ∘ Sum.inl) ∘ e = x ∘ Sum.inl := by
      funext a
      exact congrArg (x ∘ Sum.inl) (e.symm_apply_apply a)
    unfold cleanInput
    split <;> rename_i hh
    · change _ = if ∀ a : B, x (Sum.inr a) = false then _ else 0
      rw [ite_eq_left (show ∀ a : B, x (Sum.inr a) = false from hh)]
      change (cleanEmbedding L A ψ).ofLp _ = _
      rw [eq]
    · change _ = if ∀ a : B, x (Sum.inr a) = false then _ else 0
      rw [ite_eq_right (show ¬ ∀ a : B, x (Sum.inr a) = false from hh)]
  have h' := h.rename f
  rw [he] at h'
  exact h'

/-- One approximate layer with private work wires and an ideal
isometry on the common logical wires. -/
structure FreshBlock (L : Type) [Fintype L] [DecidableEq L] where
  work : Register
  program : Program (L ⊕ work.Wire)
  ideal : RegisterKet L →ₗᵢ[ℂ] RegisterKet L
  error : ℝ
  approximate : CleanApprox program ideal.toContinuousLinearMap error

def FreshBlock.idealRun : List (FreshBlock L) → RegisterKet L →ₗᵢ[ℂ] RegisterKet L
  | [] => LinearIsometry.id
  | b :: bs => (idealRun bs).comp b.ideal

/-- Place modules in a common layout whose workspace is the disjoint
union of private blocks. The physical error, depth and gate count add. -/
theorem FreshBlock.schedule_with_cost (bs : List (FreshBlock L))
    (K : ∀ {W : Type} [DecidableEq W], Program W → Prop)
    (empty : ∀ {W : Type} [DecidableEq W], K ([] : Program W))
    (zip : ∀ {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) (q : Program B),
      K p → K q → K (parallel p q))
    (rename : ∀ {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (p : Program A),
      K p → K (p.map (Layer.rename e)))
    (append : ∀ {W : Type} [DecidableEq W] (p q : Program W), K p → K q → K (p++q)) :
    ∃ (R : Register) (p : Program (L ⊕ R.Wire)),
      CleanApprox p (idealRun bs).toContinuousLinearMap (bs.map FreshBlock.error).sum ∧
      depth p = (bs.map (fun b => depth b.program)).sum ∧
      Fintype.card R.Wire = (bs.map (fun b => Fintype.card b.work.Wire)).sum ∧
      gateCount p = (bs.map (fun b => gateCount b.program)).sum ∧
      ((∀ b ∈ bs, K b.program) → K p) := by
  induction bs with
  | nil =>
    let R : Register := ⟨Empty,inferInstance,inferInstance⟩
    refine ⟨R,[],⟨1,by simp,?_⟩,rfl,?_,rfl,fun _ => empty⟩
    · simp only [List.map_nil,List.sum_nil,one_smul,norm_le_zero_iff]
      apply sub_eq_zero.mpr
      ext x v
      simp [nativeIsometry_apply,idealRun,run_nil]
    · change Fintype.card Empty = 0
      simp
  | cons b bs ih =>
    obtain ⟨R,q,hq,dq,wq,gq,oq⟩ := ih
    let left := (Circuit.parallel b.program ([] : Program R.Wire)).map
      (Layer.rename (Equiv.sumAssoc L b.work.Wire R.Wire).toEmbedding)
    let right := ((Circuit.parallel q ([] : Program b.work.Wire)).map
      (Layer.rename (Equiv.sumAssoc L R.Wire b.work.Wire).toEmbedding)).map
      (Layer.rename (Equiv.sumCongr (Equiv.refl L)
        (Equiv.sumComm R.Wire b.work.Wire)).toEmbedding)
    have hleft : ApproxOn (cleanEmbedding L (b.work.Wire ⊕ R.Wire))
        left b.ideal.toContinuousLinearMap b.error := b.approximate.fresh_right
    have hr : CleanApprox ((Circuit.parallel q ([] : Program b.work.Wire)).map
        (Layer.rename (Equiv.sumAssoc L R.Wire b.work.Wire).toEmbedding))
        (idealRun bs).toContinuousLinearMap (bs.map FreshBlock.error).sum := hq.fresh_right
    have hr' := (cleanApprox_iff_approxOn _ _ _).mp hr
    have hright := hr'.rename (Equiv.sumCongr (Equiv.refl L)
      (Equiv.sumComm R.Wire b.work.Wire))
    rw [swap_clean] at hright
    refine ⟨b.work.sum R,left ++ right,?_,?_,?_,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,idealRun]
      have h := hleft.append hright (fun x => le_of_eq (b.ideal.norm_map x))
      exact h
    · simp only [left,right,List.map_cons,List.sum_cons,depth,List.length_append,List.length_map]
      have lp := parallel_depth b.program ([] : Program R.Wire)
      have rq := parallel_depth q ([] : Program b.work.Wire)
      simp only [depth,List.length_nil,Nat.max_zero] at lp rq dq
      rw [lp,rq,dq]
    · change Fintype.card (b.work.Wire ⊕ R.Wire) = _
      simp [wq]
    · simp only [left, right, gateCount_append, gateCount_rename, gateCount_parallel,
        gateCount_nil, add_zero, gq, List.map_cons, List.sum_cons]
    · intro h
      exact append _ _
        (rename _ _ (zip _ _ (h b (by simp)) empty))
        (rename _ _ (rename _ _ (zip _ _ (oq (fun c hc => h c (by simp [hc]))) empty)))

/-- Place modules in a common layout whose workspace is the disjoint
union of private blocks. The physical error and depth add. -/
theorem FreshBlock.schedule_with (bs : List (FreshBlock L))
    (K : ∀ {W : Type} [DecidableEq W], Program W → Prop)
    (empty : ∀ {W : Type} [DecidableEq W], K ([] : Program W))
    (zip : ∀ {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) (q : Program B),
      K p → K q → K (parallel p q))
    (rename : ∀ {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (p : Program A),
      K p → K (p.map (Layer.rename e)))
    (append : ∀ {W : Type} [DecidableEq W] (p q : Program W), K p → K q → K (p++q)) :
    ∃ (R : Register) (p : Program (L ⊕ R.Wire)),
      CleanApprox p (idealRun bs).toContinuousLinearMap (bs.map FreshBlock.error).sum ∧
      depth p = (bs.map (fun b => depth b.program)).sum ∧
      Fintype.card R.Wire = (bs.map (fun b => Fintype.card b.work.Wire)).sum ∧
      ((∀ b ∈ bs, K b.program) → K p) := by
  obtain ⟨R, p, approx, dep, width, _, closed⟩ := schedule_with_cost bs K empty zip rename append
  exact ⟨R, p, approx, dep, width, closed⟩

/-- Fresh work scheduling for ordinary circuits with exact gate accounting. -/
theorem FreshBlock.schedule_cost (bs : List (FreshBlock L)) :
    ∃ (R : Register) (p : Program (L ⊕ R.Wire)),
      CleanApprox p (idealRun bs).toContinuousLinearMap (bs.map FreshBlock.error).sum ∧
      depth p = (bs.map (fun b => depth b.program)).sum ∧
      Fintype.card R.Wire = (bs.map (fun b => Fintype.card b.work.Wire)).sum ∧
      gateCount p = (bs.map (fun b => gateCount b.program)).sum ∧
      ((∀ b ∈ bs, OrdinaryProgram b.program) → OrdinaryProgram p) :=
  schedule_with_cost bs OrdinaryProgram (by simp [OrdinaryProgram])
    ordinary_parallel (fun e _ h => ordinary_rename e h) (fun _ _ hp hq => ordinary_append hp hq)

theorem FreshBlock.schedule (bs : List (FreshBlock L)) :
    ∃ (R : Register) (p : Program (L ⊕ R.Wire)),
      CleanApprox p (idealRun bs).toContinuousLinearMap (bs.map FreshBlock.error).sum ∧
      depth p = (bs.map (fun b => depth b.program)).sum ∧
      Fintype.card R.Wire = (bs.map (fun b => Fintype.card b.work.Wire)).sum ∧
      ((∀ b ∈ bs, OrdinaryProgram b.program) → OrdinaryProgram p) := by
  exact schedule_with bs OrdinaryProgram (by simp [OrdinaryProgram])
    ordinary_parallel (fun e _ h => ordinary_rename e h) (fun _ _ hp hq => ordinary_append hp hq)

/-- Scheduling already compressed blocks charges the manuscript
depth once per block. The error is the sum of the block budgets. -/
theorem FreshBlock.fixed_depth_schedule (bs : List (FreshBlock L)) (width : ℕ)
    (hd : ∀ b ∈ bs, depth b.program ≤ Assembly.depthBound)
    (hw : ∀ b ∈ bs, Fintype.card b.work.Wire ≤ width) :
    ∃ (R : Register) (p : Program (L ⊕ R.Wire)),
      CleanApprox p (idealRun bs).toContinuousLinearMap (bs.map FreshBlock.error).sum ∧
      depth p ≤ bs.length * Assembly.depthBound ∧
      Fintype.card R.Wire ≤ bs.length * width := by
  obtain ⟨R,p,h,d,w,_⟩ := schedule bs
  refine ⟨R,p,h,?_,?_⟩
  · rw [d]
    simpa using List.sum_le_length_nsmul (bs.map (fun b => depth b.program)) _ (by simpa using hd)
  · rw [w]
    simpa using List.sum_le_length_nsmul (bs.map (fun b => Fintype.card b.work.Wire)) _ (by simpa using hw)

end
end DepthReduction.Manuscript
