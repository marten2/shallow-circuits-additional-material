module

public import DepthReduction.Exact.GeneralizedParallel

/-! # Phase-gradient blocks on arbitrary ambient data registers -/

@[expose] public section

namespace DepthReduction.Exact.AmbientPhaseBlock

open Circuit GeneralizedParallel PhaseGradientBlock LocalParallel
open Paper.Composition (Register)

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

def port (w : W) : Unit ↪ W :=
  ⟨fun _ => w,fun _ _ _ => Subsingleton.elim _ _⟩

/-- The placed endpoint gadget has its exact phase zero block on the
chosen data wire, including for entangled ambient inputs. -/
theorem ambient_phase_block_uniform :
    ∃ C E A B : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W], ∀ k : ℕ, ∃ (R : Register) (p : Program (Active k ⊕ R.Wire)),
      Fintype.card (Workspace k R.Wire) ≤
          2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k ∧
      ∀ (w : W) (θ : ℝ),
        let q := cplace (includeWork (port w)) (physical θ p)
        OnWires q (workspace {w} (Workspace k R.Wire)) ∧ SeparatedClocks q ∧
        cdepth q ≤ 35*Manuscript.depthBound+123+Arithmetic.incrementDepth ∧
        ∀ ψ, FreshBlocks.block (crun q) ψ = (1-((2 : ℂ)^k)⁻¹) • (CGate.phase w θ).act ψ := by
  obtain ⟨C,E,A,B,H⟩ := physical_gadget
  refine ⟨C,E,A,B,fun {W} _ _ k => ?_⟩
  obtain ⟨R,p,w,d⟩ := H k
  refine ⟨R,p,?_,fun i θ => ?_⟩
  · rw [Fintype.card_sum] at w
    exact (Nat.le_add_left _ _).trans w
  · have sup : Finset.univ.map (port i) ⊆ {i} := by
      intro j hj
      obtain ⟨⟨⟩,_,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_singleton_self _
    refine ⟨onWires_include _ _ _ sup,separated_place _ (physical_separated θ p),?_,?_⟩
    · rw [cplace_depth]
      exact (d θ).1
    · intro ψ
      rw [block_place _ _ (physical_nativePhase θ p)]
      funext x
      have repr : updatePorts (port i) x (fun _ => x i) = x := by
        funext j
        by_cases e : j = i
        · subst j
          exact updatePorts_on (port i) x _ ()
        · exact updatePorts_off _ _ _ _ (fun ⟨⟨⟩,h⟩ => e h.symm)
      change FreshBlocks.block (crun (physical θ p)) (fun y => ψ (updatePorts (port i) x y))
        (fun _ => x i) = (1-((2 : ℂ)^k)⁻¹) *
          ((if x i then Complex.exp (Complex.I*(θ : ℂ)) else 1)*ψ x)
      rw [(d θ).2,repr]
      cases h : x i <;> simp [mul_comm Complex.I,mul_assoc]

theorem ambient_phase_block :
    ∃ C E A B : ℕ, ∀ k : ℕ, ∃ (R : Register) (p : Program (Active k ⊕ R.Wire)),
      Fintype.card (Workspace k R.Wire) ≤
          2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k ∧
      ∀ (w : W) (θ : ℝ),
        let q := cplace (includeWork (port w)) (physical θ p)
        OnWires q (workspace {w} (Workspace k R.Wire)) ∧ SeparatedClocks q ∧
        cdepth q ≤ 35*Manuscript.depthBound+123+Arithmetic.incrementDepth ∧
        ∀ ψ, FreshBlocks.block (crun q) ψ = (1-((2 : ℂ)^k)⁻¹) • (CGate.phase w θ).act ψ := by
  obtain ⟨C,E,A,B,H⟩ := ambient_phase_block_uniform
  exact ⟨C,E,A,B,H (W := W)⟩

def phaseCount (gs : List (CGate W)) : ℕ :=
  (gs.filter fun g => match g with
    | .phase .. => true
    | _ => false).length

private def certifiedBlock (R : Register) (p : CProgram (W ⊕ R.Wire)) (ok : NativePhase p)
    (g : CGate W) (a : ℂ) (h : ∀ ψ, FreshBlocks.block (crun p) ψ = a • g.act ψ) :
    PhysicalBlocks.Module W :=
  ⟨⟨R,crun p,fun z ψ => by simpa only [crunLinear_apply] using (crunLinear p).map_smul z ψ,
    g.act,fun z ψ => g.linear.map_smul z ψ,
    a,h⟩,p,ok,fun _ => rfl⟩

/-- Compose the placed phase blocks with native gates in arbitrary
circuit order. This construction uses the serial schedule of all
occurrences, so its depth bound charges one module per gate. -/
theorem interleaved_phase_block :
    ∃ C E A B : ℕ, ∀ (k : ℕ) (gs : List (CGate W)), (∀ g ∈ gs, g.NativePhase) →
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
        let M := 2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k
        let D := 35*Manuscript.depthBound+123+Arithmetic.incrementDepth
        SeparatedClocks q ∧ cdepth q ≤ gs.length*D ∧ Fintype.card R.Wire ≤ phaseCount gs*M ∧
        ∀ ψ, FreshBlocks.block (crun q) ψ = (1-((2 : ℂ)^k)⁻¹)^phaseCount gs • csweep gs ψ := by
  obtain ⟨C,E,A,B,H⟩ := ambient_phase_block_uniform
  refine ⟨C,E,A,B,fun k gs ok => ?_⟩
  obtain ⟨R,p,w,h⟩ := H (W := W) k
  let a : ℂ := 1-((2 : ℂ)^k)⁻¹
  let M := 2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k
  let D := 35*Manuscript.depthBound+123+Arithmetic.incrementDepth
  let count (g : CGate W) := phaseCount [g]
  have gate (g : CGate W) (ok : g.NativePhase) :
      ∃ m : PhysicalBlocks.Module W, SeparatedClocks m.program ∧ cdepth m.program ≤ D ∧
        Fintype.card m.spec.work.Wire ≤ count g*M ∧ m.spec.ideal = g.act ∧ m.spec.amplitude = a^count g := by
    cases g with
    | phase i θ =>
      obtain ⟨_,sep,d,e⟩ := h i θ
      let S : Register := ⟨Workspace k R.Wire,inferInstance,inferInstance⟩
      let q := cplace (includeWork (port i)) (physical θ p)
      refine ⟨certifiedBlock S q (separated_nativePhase sep) (.phase i θ) a e,sep,d,?_,rfl,?_⟩
      · change Fintype.card (Workspace k R.Wire) ≤ 1*M
        simpa [M] using w
      · change a = a^1
        rw [pow_one]
    | native g =>
      let S : Register := ⟨Empty,inferInstance,inferInstance⟩
      let r : CProgram W := ofNative [⟨[g],by simp⟩]
      let q : CProgram (W ⊕ Empty) := cplace Function.Embedding.inl r
      have sep : SeparatedClocks q := separated_place _ (separated_ofNative _)
      have e (ψ : Ket W) : FreshBlocks.block (crun q) ψ = (1 : ℂ) • (CGate.native g).act ψ := by
        funext x
        change crun q (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
        rw [crun_idle_clean r (nativePhase_ofNative _)]
        change cleanInput (A := Empty) (g.act ψ) (Sum.elim x (fun _ => false)) = _
        simp [cleanInput,CGate.act]
      refine ⟨certifiedBlock S q (separated_nativePhase sep) (.native g) 1 e,sep,
        by change 1 ≤ D; dsimp [D]; omega,?_,rfl,?_⟩
      · change Fintype.card Empty ≤ _
        simp
      · change (1 : ℂ) = a^0
        rw [pow_zero]
    | «local» | mcx | cnz => exact False.elim ok
  have count_cons (g : CGate W) (gs : List (CGate W)) :
      phaseCount (g::gs) = count g+phaseCount gs := by
    cases g <;> simp [phaseCount,count,List.filter_cons,Nat.add_comm]
  have compile (gs : List (CGate W)) (ok : ∀ g ∈ gs, g.NativePhase) :
      ∃ m : PhysicalBlocks.Module W, SeparatedClocks m.program ∧ cdepth m.program ≤ gs.length*D ∧
        Fintype.card m.spec.work.Wire ≤ phaseCount gs*M ∧
        m.spec.ideal = csweep gs ∧ m.spec.amplitude = a^phaseCount gs := by
    induction gs with
    | nil =>
      exact ⟨PhysicalBlocks.Module.identity W,separated_ofNative [],Nat.zero_le _,
        by change Fintype.card Empty ≤ _; simp,rfl,rfl⟩
    | cons g gs ih =>
      obtain ⟨m,ms,md,mw,mi,ma⟩ := gate g (ok _ List.mem_cons_self)
      obtain ⟨n,ns,nd,nw,ni,na⟩ := ih (fun g hg => ok g (List.mem_cons_of_mem _ hg))
      refine ⟨m.then n,m.then_separated n ms ns,?_,?_,?_,?_⟩
      · rw [PhysicalBlocks.Module.then_depth,List.length_cons,Nat.succ_mul,add_comm]
        exact Nat.add_le_add nd md
      · change Fintype.card (m.spec.work.Wire ⊕ n.spec.work.Wire) ≤ _
        rw [Fintype.card_sum,count_cons,Nat.add_mul]
        exact Nat.add_le_add mw nw
      · change n.spec.ideal ∘ m.spec.ideal = _
        rw [mi,ni]
        rfl
      · change n.spec.amplitude*m.spec.amplitude = _
        rw [na,ma,count_cons,pow_add,mul_comm]
  obtain ⟨m,ms,md,mw,mi,ma⟩ := compile gs ok
  refine ⟨m.spec.work,m.program,ms,md,mw,fun ψ => ?_⟩
  rw [show crun m.program = m.spec.apply from funext m.realizes,m.spec.correct,ma,mi]

end
end DepthReduction.Exact.AmbientPhaseBlock
