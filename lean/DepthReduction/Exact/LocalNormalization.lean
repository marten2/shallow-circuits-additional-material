module

public import DepthReduction.Exact.LocalParallel
public import DepthReduction.Manuscript.MixedNormalization
public import DepthReduction.Exact.PartialTrace

/-! # Exact front end for the bounded synthesis interface -/

@[expose] public section

namespace DepthReduction.Exact.LocalNormalization

open Circuit LocalParallel LocalSynthesis ObliviousAA
open Manuscript

noncomputable section

variable {W : Type} [DecidableEq W] [Fintype W]

def onePort (w : W) : Fin 1 ↪ W := ⟨fun _ => w,fun _ _ _ => Subsingleton.elim _ _⟩

def phaseUnitary (θ : ℝ) : LocalUnitary 1 :=
  continuousUnitary (pclock θ) (pclock_supported θ)

def asSite : CGate W → CGate W
  | .phase w θ => .local 1 (onePort w) (phaseUnitary θ)
  | g => g

private theorem asSite_support (g : CGate W) : (asSite g).support = g.support := by
  cases g with
  | phase w θ =>
    change Finset.univ.map (onePort w) = {w}
    ext i
    simp [onePort]
    rfl
  | _ => rfl

private theorem asSite_bounded (g : CGate W) (ok : g.NativePhase) : BoundedGate (asSite g) := by
  cases g with
  | native g => exact BoundedGate.native g
  | phase w θ => exact BoundedGate.rotation (onePort w,phaseUnitary θ)
  | «local» | mcx | cnz => exact False.elim ok

private theorem asSite_act (g : CGate W) (ψ : Ket W) : (asSite g).act ψ = g.act ψ := by
  cases g with
  | phase w θ =>
    have h := local_synthesis_place (onePort w) (phaseUnitary θ) (pclock θ)
      (pclock_supported θ) 1 (fun v => by rw [one_smul,phaseUnitary,continuousUnitary_apply]) ψ
    change (CGate.phase w θ).act ψ = (1 : ℂ) • (asSite (.phase w θ)).act ψ at h
    simpa only [one_smul] using h.symm
  | _ => rfl

def asSitesLayer (l : CLayer W) : CLayer W :=
  ⟨l.gates.map asSite,l.disjoint.map _ (by intro a b h; simpa only [asSite_support] using h)⟩

def asSites (p : CProgram W) : CProgram W := p.map asSitesLayer

theorem asSites_bounded (p : CProgram W) (ok : NativePhase p) : BoundedProgram (asSites p) := by
  intro l hl g hg
  change l ∈ p.map asSitesLayer at hl
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  change g ∈ l.gates.map asSite at hg
  obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
  exact asSite_bounded _ (ok l hl' _ hg')

theorem asSites_exact (p : CProgram W) (ψ : Ket W) : crun (asSites p) ψ = crun p ψ := by
  have act (gs : List (CGate W)) (v : Ket W) : csweep (gs.map asSite) v = csweep gs v := by
    induction gs generalizing v with
    | nil => rfl
    | cons g gs ih =>
      change csweep (gs.map asSite) ((asSite g).act v) = csweep gs (g.act v)
      rw [ih,asSite_act]
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change crun (asSites p) (csweep (l.gates.map asSite) ψ) = crun p (csweep l.gates ψ)
    rw [act,ih]

/-- Every admitted input reaches the bounded-synthesis partitioner with
bounded depth and at most one synthesis site per wire per clock. -/
theorem partition_normalizable (p : CProgram W) (ok : Normalizable p) :
    ∃ (bs : List (PartitionedLayer W)) (z : ℂ), ‖z‖ = 1 ∧
      bs.length ≤ replacementDepth*cdepth p ∧
      PartitionedLayer.gateCount bs ≤ replacementDepth*cdepth p*Fintype.card W ∧
      ∀ ψ : RegisterKet W, (PartitionedLayer.idealRun bs ψ).ofLp = z • crun p ψ.ofLp := by
  obtain ⟨q,z,np,hz,d,e⟩ := normalize_program p ok
  let s := asSites_bounded q np
  obtain ⟨dl,dc,da,_⟩ := s.partition_spec
  have dd : cdepth (asSites q) = cdepth q := List.length_map _
  refine ⟨s.clocks,z,hz,?_,?_,?_⟩
  · rw [dl,dd]
    exact d
  · rw [dc]
    exact s.sites_le.trans (Nat.mul_le_mul_right _ (dd.le.trans d))
  · intro ψ
    rw [← da,asSites_exact,e]

/-- Partition any two-local source. Every native gate in the result
still acts on at most two wires. The replacement site budget is linear
in the original gate count, including for sparse clocks. -/
theorem partition_two_local (p : CProgram W) (locality : ∀ l ∈ p, l.Local 2) :
    ∃ (bs : List (PartitionedLayer W)) (z : ℂ), ‖z‖ = 1 ∧
      bs.length ≤ replacementDepth*cdepth p ∧
      PartitionedLayer.gateCount bs ≤ (2*replacementDepth)*LocalParallel.cgateCount p ∧
      (∀ b ∈ bs, ∀ l ∈ b.native, ∀ g ∈ l.gates, g.support.card ≤ 2) ∧
      ∀ ψ : RegisterKet W, (PartitionedLayer.idealRun bs ψ).ofLp = z • crun p ψ.ofLp := by
  obtain ⟨q,z,np,ar,hz,d,c,e⟩ := LocalParallel.normalize_local_program p locality
  obtain ⟨bs,dl,dc,da,db⟩ := partition_bounded_with (asSites q) (asSites_bounded q np)
    (fun g => g.support.card ≤ 2) (by intro V _ f g h; simpa [Gate.support_rename] using h)
  have counts (r : CProgram W) : synthesisSites (asSites r) ≤ LocalParallel.cgateCount r := by
    have layer (gs : List (CGate W)) : ((gs.map asSite).map CGate.synthesisSite).sum ≤ gs.length := by
      induction gs with
      | nil => simp
      | cons g gs ih =>
        have hg : CGate.synthesisSite (asSite g) ≤ 1 := by cases g <;> simp [asSite,CGate.synthesisSite] <;> split <;> decide
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        omega
    induction r with
    | nil => simp [synthesisSites,asSites,LocalParallel.cgateCount]
    | cons l r ih =>
      change ((l.gates.map asSite).map CGate.synthesisSite).sum + synthesisSites (asSites r) ≤
        l.gates.length + LocalParallel.cgateCount r
      exact Nat.add_le_add (layer l.gates) ih
  refine ⟨bs,z,hz,?_,(dc.symm ▸ counts q).trans c,?_,?_⟩
  · rw [dl,show cdepth (asSites q) = cdepth q from List.length_map _]
    exact d
  · apply db
    intro l hl g hg
    change l ∈ q.map asSitesLayer at hl
    obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hl
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp hg
    have h : t.support.card ≤ 2 := ar orig ho t ht
    rw [← asSite_support t,eq] at h
    exact h
  · intro ψ
    rw [← da,asSites_exact,e]

/-- The parametric bounded-synthesis collapse applies after exact normalization.
Its ideal map agrees with the input up to one common phase. The error
remains the clean-ket estimate provided by the bounded synthesis API. -/
theorem collapse_normalizable (vas : VasconcelosBounded) (p : CProgram W) (ok : Normalizable p)
    (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R a : Paper.Composition.Register)
      (q : Program (Fin (Fintype.card (W ⊕ R.Wire)) ⊕ a.Wire))
      (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W) (z : ℂ) (sites clocks : ℕ),
      ‖z‖ = 1 ∧ clocks ≤ replacementDepth*cdepth p ∧ sites ≤ clocks*Fintype.card W ∧
      (∀ ψ, (U ψ).ofLp = z • crun p ψ.ofLp) ∧
      ApproxOn ((cleanEmbedding (Fin (Fintype.card (W ⊕ R.Wire))) a.Wire).comp
        ((wireIsometry (Fintype.equivFin (W ⊕ R.Wire))).comp (cleanEmbedding W R.Wire)))
        q U.toContinuousLinearMap (sites*δ) ∧
      depth q ≤ depthBound ∧
      let N := Fintype.card W + sites*vas.moduleWidth δ
      let d := clocks*depthBound
      Fintype.card (Fin (Fintype.card (W ⊕ R.Wire)) ⊕ a.Wire) ≤
        Assembly.mainPolynomial N d * (2*N+2)^(Assembly.mainExponent*(d+1)^2) := by
  obtain ⟨r,z,ro,hz,rd,re⟩ := normalize_program p ok
  let s := asSites_bounded r ro
  obtain ⟨R,a,q,U,act,approx,d,w⟩ := s.collapse vas δ hp hs
  have dep : cdepth (asSites r) = cdepth r := List.length_map _
  refine ⟨R,a,q,U,z,synthesisSites (asSites r),cdepth (asSites r),hz,dep.le.trans rd,s.sites_le,
    fun ψ => ?_,approx,d,w⟩
  rw [act,asSites_exact,re]

open ChannelComparison in
/-- Bounded-synthesis collapse with its dimension-independent trace-norm
estimate on the joint encoded output, including the compiler work. -/
theorem collapse_normalizable_traceNorm (vas : VasconcelosBounded)
    (p : CProgram W) (ok : Normalizable p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R a : Paper.Composition.Register)
      (q : Program (Fin (Fintype.card (W ⊕ R.Wire)) ⊕ a.Wire))
      (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W) (z : ℂ) (sites clocks : ℕ),
      let n := Fintype.card (W ⊕ R.Wire)
      let J := ((cleanEmbedding (Fin n) a.Wire).comp
        ((wireIsometry (Fintype.equivFin (W ⊕ R.Wire))).comp (cleanEmbedding W R.Wire)))
      ‖z‖ = 1 ∧ clocks ≤ replacementDepth*cdepth p ∧ sites ≤ clocks*Fintype.card W ∧
      (∀ ψ, (U ψ).ofLp = z • crun p ψ.ofLp) ∧
      (∀ (ρ : Type) [Fintype ρ] [DecidableEq ρ]
          (X : Matrix ((W → Bool) × ρ) ((W → Bool) × ρ) ℂ),
        traceNorm (channel (amplify (isometryMatrix ((nativeIsometry q).comp J))) X -
          channel (amplify (isometryMatrix (J.comp U))) X) ≤ 2*(sites*δ)*traceNorm X) ∧
      depth q ≤ depthBound ∧
      let N := Fintype.card W + sites*vas.moduleWidth δ
      let d := clocks*depthBound
      Fintype.card (Fin n ⊕ a.Wire) ≤
        Assembly.mainPolynomial N d * (2*N+2)^(Assembly.mainExponent*(d+1)^2) := by
  obtain ⟨R,a,q,U,z,sites,clocks,hz,dc,sc,hU,approx,d,w⟩ :=
    collapse_normalizable vas p ok δ hp hs
  refine ⟨R,a,q,U,z,sites,clocks,hz,dc,sc,hU,?_,d,w⟩
  intro ρ _ _ X
  exact approxOn_traceNorm _ q U _ approx X


open ChannelComparison

/-- Assign the logical, synthesis-work, compiler-work and reference
coordinates to their physical locations. -/
def outputLayout (R A : Type) [Fintype R] (ρ : Type) :
    (((W → Bool) × ρ) × ((R → Bool) × (A → Bool))) ≃
      (((Fin (Fintype.card (W ⊕ R)) ⊕ A) → Bool) × ρ) where
  toFun x := (Sum.elim (Sum.elim x.1.1 x.2.1 ∘ (Fintype.equivFin (W ⊕ R)).symm) x.2.2,x.1.2)
  invFun y :=
    (((fun w => y.1 (.inl (Fintype.equivFin (W ⊕ R) (.inl w)))),y.2),
      ((fun r => y.1 (.inl (Fintype.equivFin (W ⊕ R) (.inr r)))),y.1 ∘ Sum.inr))
  left_inv x := by simp
  right_inv y := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with f|a
    · simp only [Function.comp_apply,Sum.elim_inl,Equiv.apply_symm_apply]
      have hf := (Fintype.equivFin (W ⊕ R)).apply_symm_apply f
      cases h : (Fintype.equivFin (W ⊕ R)).symm f <;> rw [h] at hf <;> simp [hf]
    · rfl

private theorem ideal_amplify_entry (R A : Type) [Fintype R] [DecidableEq R]
    [Fintype A] [DecidableEq A] (ρ : Type) [DecidableEq ρ]
    (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W)
    (x y : (W → Bool) × ρ) (b : (R → Bool) × (A → Bool)) :
    let n := Fintype.card (W ⊕ R)
    let J := (cleanEmbedding (Fin n) A).comp
      ((wireIsometry (Fintype.equivFin (W ⊕ R))).comp (cleanEmbedding W R))
    amplify (isometryMatrix (J.comp U)) (outputLayout R A ρ (x,b)) y =
      if b = (fun _ => false,fun _ => false) then amplify (isometryMatrix U) x y else 0 := by
  classical
  have work (f : R → Bool) (g : A → Bool) :
      (∀ r, f r = false) ∧ (∀ a, g a = false) ↔
        (f,g) = (fun _ => false,fun _ => false) := by
    simp [funext_iff,Prod.ext_iff]
  let f := Fintype.equivFin (W ⊕ R)
  let v := U (EuclideanSpace.single y.1 1)
  let k := Sum.elim (Sum.elim x.1 b.1 ∘ f.symm) b.2
  change (if x.2 = y.2 then cleanEmbedding (Fin _) A
      (wireIsometry f (cleanEmbedding W R v)) k else 0) =
    if b = (fun _ => false,fun _ => false) then (if x.2 = y.2 then v x.1 else 0) else 0
  rw [cleanEmbedding_apply]
  have coord : (k ∘ Sum.inl) ∘ f = Sum.elim x.1 b.1 := by
    funext j
    simp [k,f]
  have h : (wireIsometry f (cleanEmbedding W R v)).ofLp (k ∘ Sum.inl) =
      cleanEmbedding W R v (Sum.elim x.1 b.1) := by
    change (cleanEmbedding W R v).ofLp ((k ∘ Sum.inl) ∘ f) = _
    rw [coord]
  simp only [Circuit.cleanInput,h,cleanEmbedding_apply,Sum.elim_inr,k]
  rcases b with ⟨r,a⟩
  simp only [Sum.elim_inr]
  have data : (Sum.elim x.1 r) ∘ Sum.inl = x.1 := rfl
  rw [data]
  by_cases hr : ∀ i, r i = false <;> by_cases ha : ∀ i, a i = false <;>
    simp [hr,ha,← work]

theorem discard_ideal (R A : Type) [Fintype R] [DecidableEq R]
    [Fintype A] [DecidableEq A] (ρ : Type) [Fintype ρ] [DecidableEq ρ]
    (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W)
    (X : Matrix ((W → Bool) × ρ) ((W → Bool) × ρ) ℂ) :
    let n := Fintype.card (W ⊕ R)
    let J := (cleanEmbedding (Fin n) A).comp
      ((wireIsometry (Fintype.equivFin (W ⊕ R))).comp (cleanEmbedding W R))
    partialTrace (outputLayout R A ρ) (channel (amplify (isometryMatrix (J.comp U))) X) =
      channel (amplify (isometryMatrix U)) X := by
  classical
  ext i j
  simp only [partialTrace,channel,Matrix.mul_apply,Matrix.conjTranspose_apply,ideal_amplify_entry]
  let zero : (R → Bool) × (A → Bool) := (fun _ => false,fun _ => false)
  rw [Finset.sum_eq_single zero]
  · simp [zero]
  · intro b _ hb
    change b ≠ (fun _ => false,fun _ => false) at hb
    simp [hb]
  · simp


/-- Bounded-synthesis bound on the reduced logical output. The estimate holds
for arbitrary operators at every finite reference dimension. -/
theorem collapse_normalizable_reduced (vas : VasconcelosBounded)
    (p : CProgram W) (ok : Normalizable p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R a : Paper.Composition.Register)
      (q : Program (Fin (Fintype.card (W ⊕ R.Wire)) ⊕ a.Wire))
      (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W) (z : ℂ) (sites clocks : ℕ),
      let n := Fintype.card (W ⊕ R.Wire)
      let J := (cleanEmbedding (Fin n) a.Wire).comp
        ((wireIsometry (Fintype.equivFin (W ⊕ R.Wire))).comp (cleanEmbedding W R.Wire))
      ‖z‖ = 1 ∧ clocks ≤ replacementDepth*cdepth p ∧ sites ≤ clocks*Fintype.card W ∧
      (∀ ψ, (U ψ).ofLp = z • crun p ψ.ofLp) ∧
      (∀ (ρ : Type) [Fintype ρ] [DecidableEq ρ]
          (X : Matrix ((W → Bool) × ρ) ((W → Bool) × ρ) ℂ),
        traceNorm (partialTrace (outputLayout R.Wire a.Wire ρ)
          (channel (amplify (isometryMatrix ((nativeIsometry q).comp J))) X) -
          channel (amplify (isometryMatrix U)) X) ≤ 2*(sites*δ)*traceNorm X) ∧
      depth q ≤ depthBound ∧
      let N := Fintype.card W + sites*vas.moduleWidth δ
      let d := clocks*depthBound
      Fintype.card (Fin n ⊕ a.Wire) ≤
        Assembly.mainPolynomial N d * (2*N+2)^(Assembly.mainExponent*(d+1)^2) := by
  obtain ⟨R,a,q,U,z,sites,clocks,hz,dc,sc,hU,error,d,w⟩ :=
    collapse_normalizable_traceNorm vas p ok δ hp hs
  refine ⟨R,a,q,U,z,sites,clocks,hz,dc,sc,hU,?_,d,w⟩
  intro ρ _ _ X
  rw [← discard_ideal R.Wire a.Wire ρ U X,← partialTrace_sub]
  exact (partialTrace_traceNorm_le _ _).trans (error ρ X)

end
end DepthReduction.Exact.LocalNormalization
