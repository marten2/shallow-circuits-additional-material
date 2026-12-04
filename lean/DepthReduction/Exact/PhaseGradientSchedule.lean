module

public import DepthReduction.Exact.PhaseGradientPhysical
public import DepthReduction.Exact.PhysicalBlocks
public import DepthReduction.Exact.ContinuousInverse

/-! # Scheduling the verified physical endpoint gadgets -/

@[expose] public section

namespace DepthReduction.Exact.PhaseGradientBlock

open Circuit
open Paper.Composition (Register)

noncomputable section

theorem physical_separated {k : ℕ} {R : Type} [DecidableEq R] (θ : ℝ)
    (p : Program (Active k ⊕ R)) : SeparatedClocks (physical θ p) := by
  have grad (t : ℝ) : ∀ g ∈ (gradientLayer k t).gates, g.PhaseOnly := by
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    trivial
  have prep : SeparatedClocks (prepare k θ) := by
    intro l hl
    simp only [prepare,List.mem_cons,List.mem_nil_iff,or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr (grad θ)
  have unprep : SeparatedClocks (unprepare k θ) := by
    intro l hl
    simp only [unprepare,List.mem_cons,List.mem_nil_iff,or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inr (grad (-θ))
    · exact Or.inl ⟨_,rfl⟩
  exact separated_append (separated_append (separated_place _ prep) (separated_ofNative _))
    (separated_place _ unprep)

/-- Target phase gate on the unique data wire. -/
def unitPhase (θ : ℝ) : CProgram Unit :=
  [⟨[CGate.phase () θ],by simp⟩]

theorem unitPhase_action (θ : ℝ) (ψ : Ket Unit) (b : Bool) :
    crun (unitPhase θ) ψ (fun _ => b) =
      Complex.exp ((θ*(b.toNat : ℝ) : ℝ)*Complex.I)*ψ (fun _ => b) := by
  change (if b then Complex.exp (Complex.I * θ) else 1) * ψ (fun _ => b) = _
  cases b <;> simp [mul_comm]

/-- Package a checked native middle as the physical endpoint module. -/
def endpointModule {k : ℕ} (R : Register) (p : Program (Active k ⊕ R.Wire)) (θ : ℝ)
    (correct : ∀ ψ b,
      FreshBlocks.block (crun (physical θ p)) ψ (fun _ => b) =
        (1-((2 : ℂ)^k)⁻¹) * Complex.exp ((θ*(b.toNat : ℝ) : ℝ)*Complex.I) * ψ (fun _ => b)) :
    PhysicalBlocks.Module Unit := by
  let G := physical θ p
  let W : Register := ⟨Workspace k R.Wire,inferInstance,inferInstance⟩
  refine ⟨⟨W,crun G,?_,crun (unitPhase θ),?_,1-((2 : ℂ)^k)⁻¹,?_⟩,
    G,physical_nativePhase θ p,fun _ => rfl⟩
  · intro z ψ
    simpa only [crunLinear_apply] using (crunLinear G).map_smul z ψ
  · intro z ψ
    simpa only [crunLinear_apply] using (crunLinear (unitPhase θ)).map_smul z ψ
  · intro ψ
    funext x
    have e : x = (fun _ => x ()) := by funext u; cases u; rfl
    change FreshBlocks.block (crun G) ψ x = _
    rw [e,correct]
    change _ = _ * crun (unitPhase θ) ψ (fun _ => x ())
    rw [unitPhase_action]
    ring

/-- Place a sequence of endpoint gadgets on one data wire, with fresh
work for every occurrence. The zero block multiplies the amplitudes
and composes the intended phase gates in circuit order. -/
theorem endpoint_schedule_separated :
    ∃ C E A B : ℕ, ∀ (k : ℕ) (angles : List ℝ),
      ∃ (R : Register) (q : CProgram (Unit ⊕ R.Wire)),
        SeparatedClocks q ∧
        cdepth q ≤ angles.length*(35*Manuscript.depthBound+123+Arithmetic.incrementDepth) ∧
        Fintype.card R.Wire ≤ angles.length*(2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k) ∧
        ∀ ψ, FreshBlocks.block (crun q) ψ =
          (1-((2 : ℂ)^k)⁻¹)^angles.length • crun (angles.flatMap unitPhase) ψ := by
  obtain ⟨C,E,A,B,H⟩ := physical_gadget
  refine ⟨C,E,A,B,fun k angles => ?_⟩
  obtain ⟨R,p,w,h⟩ := H k
  let make := fun θ => endpointModule R p θ (h θ).2
  let s := PhysicalBlocks.schedule (angles.map make)
  have sep : SeparatedClocks s.program := by
    apply PhysicalBlocks.schedule_separated
    intro m hm
    obtain ⟨θ,_,rfl⟩ := List.mem_map.mp hm
    exact physical_separated θ p
  refine ⟨s.spec.work,s.program,sep,?_,?_,?_⟩
  · have eq := PhysicalBlocks.schedule_depth (angles.map make)
    rw [List.map_map] at eq
    change cdepth (PhysicalBlocks.schedule (angles.map make)).program ≤ _
    rw [eq]
    change (angles.map (fun θ => cdepth (physical θ p))).sum ≤ _
    simpa only [List.length_map,Nat.nsmul_eq_mul] using
      List.sum_le_length_nsmul (angles.map (fun θ => cdepth (physical θ p))) _
        (by simpa using fun θ (_ : θ ∈ angles) => (h θ).1)
  · have eq := PhysicalBlocks.schedule_width (angles.map make)
    rw [List.map_map] at eq
    change Fintype.card (PhysicalBlocks.schedule (angles.map make)).spec.work.Wire ≤ _
    rw [eq]
    have w' : Fintype.card (Workspace k R.Wire) ≤
        2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k := by
      rw [Fintype.card_sum] at w
      exact (Nat.le_add_left _ _).trans w
    change (angles.map (fun _ => Fintype.card (Workspace k R.Wire))).sum ≤ _
    simpa only [List.length_map,Nat.nsmul_eq_mul] using
      List.sum_le_length_nsmul (angles.map (fun _ => Fintype.card (Workspace k R.Wire))) _
        (by intro n hn; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hn; exact w')
  · intro ψ
    rw [show s = PhysicalBlocks.schedule (angles.map make) from rfl,PhysicalBlocks.schedule_zero_block]
    clear sep s
    have products : ((angles.map make).map (fun m => m.spec.amplitude)).prod =
        (1-((2 : ℂ)^k)⁻¹)^angles.length := by
      induction angles with
      | nil => simp
      | cons θ angles ih =>
        simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ']
        rfl
    have action (v : Ket Unit) :
        (PhysicalBlocks.schedule (angles.map make)).spec.ideal v = crun (angles.flatMap unitPhase) v := by
      clear products ψ
      induction angles generalizing v with
      | nil => rfl
      | cons θ angles ih =>
        change (PhysicalBlocks.schedule (angles.map make)).spec.ideal (crun (unitPhase θ) v) =
          crun (unitPhase θ ++ angles.flatMap unitPhase) v
        rw [ih,crun_append]
    rw [products,action]

theorem endpoint_schedule :
    ∃ C E A B : ℕ, ∀ (k : ℕ) (angles : List ℝ),
      ∃ (R : Register) (q : CProgram (Unit ⊕ R.Wire)),
        NativePhase q ∧
        cdepth q ≤ angles.length*(35*Manuscript.depthBound+123+Arithmetic.incrementDepth) ∧
        Fintype.card R.Wire ≤ angles.length*(2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k) ∧
        ∀ ψ, FreshBlocks.block (crun q) ψ =
          (1-((2 : ℂ)^k)⁻¹)^angles.length • crun (angles.flatMap unitPhase) ψ := by
  obtain ⟨C,E,A,B,H⟩ := endpoint_schedule_separated
  refine ⟨C,E,A,B,fun k angles => ?_⟩
  obtain ⟨R,q,ok,d,w,b⟩ := H k angles
  exact ⟨R,q,separated_nativePhase ok,d,w,b⟩

end
end DepthReduction.Exact.PhaseGradientBlock
