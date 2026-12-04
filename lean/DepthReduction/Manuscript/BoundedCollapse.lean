module

public import DepthReduction.Manuscript.MixedNormalization

/-! # Serial collapse for blocks in the bounded synthesis alphabet -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Exact Assembly
open ObliviousAA (RegisterKet)
open Paper.Composition (Register)

noncomputable section

variable {W : Type} [DecidableEq W] [Fintype W]

/-- Width envelope for a block with bounds on its synthesis sites and
original clock count. -/
def VasconcelosBounded.blockWidth (vas : VasconcelosBounded) (sites clocks : ℕ) (δ : ℝ)
    (logical : ℕ) : ℕ :=
  let n := logical+sites*vas.moduleWidth δ
  let d := clocks*depthBound
  mainPolynomial n d * (2*n+2)^(mainExponent*(d+1)^2)

/-- Put the compressed block back on its original coordinates with
zero work wires. -/
theorem BoundedProgram.collapse_clean (vas : VasconcelosBounded)
    {p : CProgram W} (s : BoundedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1)
    {sites clocks : ℕ} (sw : synthesisSites p ≤ sites) (sd : cdepth p ≤ clocks) :
    ∃ b : FreshBlock W, (∀ ψ, (b.ideal ψ).ofLp = crun p ψ.ofLp) ∧
      b.error = synthesisSites p*δ ∧ depth b.program ≤ depthBound ∧
      Fintype.card b.work.Wire ≤ vas.blockWidth sites clocks δ (Fintype.card W) := by
  obtain ⟨R,a,q,U,hu,hq,dq,wq⟩ := s.collapse vas δ hp hs
  let e := Fintype.equivFin (W ⊕ R.Wire)
  let f := (Equiv.sumCongr e.symm (Equiv.refl a.Wire)).trans (Equiv.sumAssoc W R.Wire a.Wire)
  refine ⟨⟨R.sum a,q.map (Layer.rename f.toEmbedding),U,synthesisSites p*δ,hq.unindex_work e⟩,hu,rfl,?_,?_⟩
  · have eq : depth (q.map (Layer.rename f.toEmbedding)) = depth q := List.length_map _
    exact eq.le.trans dq
  · change Fintype.card (R.Wire ⊕ a.Wire) ≤ _
    have x : Fintype.card (R.Wire ⊕ a.Wire) ≤ Fintype.card (Fin (Fintype.card (W ⊕ R.Wire)) ⊕ a.Wire) := by
      simp only [Fintype.card_sum,Fintype.card_fin]
      omega
    apply x.trans (wq.trans _)
    unfold VasconcelosBounded.blockWidth mainPolynomial
    dsimp only
    gcongr; omega

omit [Fintype W] in
private theorem crun_append (p q : CProgram W) (ψ : Ket W) :
    crun (p++q) ψ = crun q (crun p ψ) := List.foldl_append

private theorem realize_supported_blocks (vas : VasconcelosBounded) (ps : List (CProgram W))
    (ok : ∀ p ∈ ps, BoundedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1)
    (sites clocks : ℕ) (sw : ∀ p ∈ ps, synthesisSites p ≤ sites) (sd : ∀ p ∈ ps, cdepth p ≤ clocks) :
    ∃ bs : List (FreshBlock W),
      (∀ ψ : RegisterKet W, (FreshBlock.idealRun bs ψ).ofLp = crun ps.flatten ψ.ofLp) ∧
      (bs.map FreshBlock.error).sum = ((ps.map synthesisSites).sum : ℝ)*δ ∧
      bs.length = ps.length ∧ (∀ b ∈ bs, depth b.program ≤ depthBound) ∧
      ∀ b ∈ bs, Fintype.card b.work.Wire ≤ vas.blockWidth sites clocks δ (Fintype.card W) := by
  induction ps with
  | nil => exact ⟨[],fun _ => rfl,by simp,rfl,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨b,be,ee,bd,bw⟩ := (ok p List.mem_cons_self).collapse_clean vas δ hp hs
      (sw p List.mem_cons_self) (sd p List.mem_cons_self)
    obtain ⟨bs,se,es,len,ds,ws⟩ := ih
      (fun q h => ok q (List.mem_cons_of_mem _ h))
      (fun q h => sw q (List.mem_cons_of_mem _ h))
      (fun q h => sd q (List.mem_cons_of_mem _ h))
    refine ⟨b::bs,?_,?_,by simp [len],?_,?_⟩
    · intro ψ
      change (FreshBlock.idealRun bs (b.ideal ψ)).ofLp = crun (p ++ ps.flatten) ψ.ofLp
      rw [se,be,crun_append]
    · simp [ee,es,Nat.cast_add,add_mul]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact bd
      · exact ds q hq
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact bw
      · exact ws q hq

/-- Collapse blocks serially in the supported gate alphabet. The
original block length contributes one factor of the manuscript depth.
The error and work widths add across disjoint work registers. -/
theorem bounded_block_collapse (vas : VasconcelosBounded) (ps : List (CProgram W))
    (ok : ∀ p ∈ ps, BoundedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1)
    (sites clocks : ℕ) (sw : ∀ p ∈ ps, synthesisSites p ≤ sites) (sd : ∀ p ∈ ps, cdepth p ≤ clocks) :
    ∃ (R : Register) (q : Program (W ⊕ R.Wire)) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
      (∀ ψ, (U ψ).ofLp = crun ps.flatten ψ.ofLp) ∧
      CleanApprox q U.toContinuousLinearMap (((ps.map synthesisSites).sum : ℝ)*δ) ∧
      depth q ≤ ps.length*depthBound ∧
      Fintype.card R.Wire ≤ ps.length*vas.blockWidth sites clocks δ (Fintype.card W) := by
  obtain ⟨bs,a,e,len,d,w⟩ := realize_supported_blocks vas ps ok δ hp hs sites clocks sw sd
  obtain ⟨R,q,h,dq,wq⟩ := FreshBlock.fixed_depth_schedule bs _ d w
  rw [e] at h
  rw [len] at dq wq
  exact ⟨R,q,FreshBlock.idealRun bs,a,h,dq,wq⟩

end
end DepthReduction.Manuscript
