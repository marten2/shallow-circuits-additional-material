module

public import DepthReduction.Exact.Attenuation
public import DepthReduction.Exact.ContinuousParallel

/-! # Exact uniform compilation of independent phase schedules -/

@[expose] public section

namespace DepthReduction.Exact.PhaseLanes

open Circuit PhaseGradientBlock
open Paper.Composition (Register)

noncomputable section

/-- Each leaf lists the phases on one logical wire. Branches place
their children on disjoint logical wires. -/
inductive Lanes where
  | wire : List ℝ → Lanes
  | fork : Lanes → Lanes → Lanes

def Lanes.register : Lanes → Register
  | .wire _ => ⟨Unit,inferInstance,inferInstance⟩
  | .fork a b => a.register.sum b.register

def Lanes.longest : Lanes → ℕ
  | .wire angles => angles.length
  | .fork a b => max a.longest b.longest

def Lanes.target : (s : Lanes) → CProgram s.register.Wire
  | .wire angles => angles.flatMap unitPhase
  | .fork a b => cparallel a.target b.target

theorem Lanes.target_supported (s : Lanes) : NativePhase s.target := by
  induction s with
  | wire angles =>
    intro l hl g hg
    obtain ⟨θ,_,hl⟩ := List.mem_flatMap.mp hl
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp hg
    trivial
  | fork a b ha hb => exact cparallel_supported a.target b.target ha hb

private theorem compile (D N : ℕ) {s : ℕ}
    (wire : ∀ (angles : List ℝ), angles.length ≤ s →
      ∃ (R : Register) (p : CProgram (Unit ⊕ R.Wire)),
        NativePhase p ∧ CClean p (crun (angles.flatMap unitPhase)) ∧ cdepth p ≤ D ∧
        Fintype.card (Unit ⊕ R.Wire) ≤ N)
    (lanes : Lanes) (hs : lanes.longest ≤ s) :
    ∃ (R : Register) (p : CProgram (lanes.register.Wire ⊕ R.Wire)),
      NativePhase p ∧ CClean p (crun lanes.target) ∧ cdepth p ≤ D ∧
      Fintype.card (lanes.register.Wire ⊕ R.Wire) ≤ Fintype.card lanes.register.Wire * N := by
  induction lanes with
  | wire angles =>
    obtain ⟨R,p,w,c,d,n⟩ := wire angles hs
    refine ⟨R,p,w,c,d,?_⟩
    change Fintype.card (Unit ⊕ R.Wire) ≤ Fintype.card Unit * N
    simpa using n
  | fork a b ia ib =>
    change max a.longest b.longest ≤ s at hs
    obtain ⟨X,p,ps,pc,pd,pw⟩ := ia ((max_le_iff.mp hs).1)
    obtain ⟨Y,q,qs,qc,qd,qw⟩ := ib ((max_le_iff.mp hs).2)
    let e := parallelLayout a.register.Wire b.register.Wire X.Wire Y.Wire
    refine ⟨X.sum Y,cplace e.toEmbedding (cparallel p q),nativePhase_place _ (cparallel_supported p q ps qs),
      cparallel_clean p q a.target b.target ps qs a.target_supported b.target_supported pc qc,?_,?_⟩
    · change cdepth (cplace e.toEmbedding (cparallel p q)) ≤ D
      rw [cplace_depth,cparallel_depth]
      exact max_le pd qd
    · change Fintype.card ((a.register.Wire ⊕ b.register.Wire) ⊕ (X.Wire ⊕ Y.Wire)) ≤
        Fintype.card (a.register.Wire ⊕ b.register.Wire) * N
      calc
        _ = Fintype.card ((a.register.Wire ⊕ X.Wire) ⊕ (b.register.Wire ⊕ Y.Wire)) := (Fintype.card_congr e).symm
        _ ≤ _ := by simpa only [Fintype.card_sum,Nat.add_mul] using Nat.add_le_add pw qw

/-- The depth depends on the maximum per-wire phase count. The width
is the wire count times one common per-wire envelope. -/
theorem exact_parallel_schedules :
    ∃ C E A B C' E' : ℕ, ∀ (k s : ℕ) (lanes : Lanes), 2*s ≤ 2^k → lanes.longest ≤ s →
      ∃ (R : Register) (p : CProgram (lanes.register.Wire ⊕ R.Wire)),
        let n := s*(2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k)
        NativePhase p ∧ CClean p (crun lanes.target) ∧
        cdepth p ≤ 6*(s*(35*Manuscript.depthBound+123+Arithmetic.incrementDepth)+6)
          +2*(70*Manuscript.depthBound+256) ∧
        Fintype.card (lanes.register.Wire ⊕ R.Wire) ≤
          Fintype.card lanes.register.Wire * (1+n+2+C'*(n+7)^E') := by
  obtain ⟨C,E,A,B,C',E',H⟩ := Attenuation.exact_endpoint_schedule
  refine ⟨C,E,A,B,C',E',fun k s lanes hk hs => ?_⟩
  apply compile _ _ _ lanes hs
  intro angles ha
  obtain ⟨R,p,ok,c,d,w⟩ := H k angles ((Nat.mul_le_mul_left 2 ha).trans hk)
  refine ⟨R,p,separated_nativePhase ok,c,d.trans ?_,w.trans ?_⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left 6
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) 6)) _
  · have hn := Nat.mul_le_mul_right (2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k) ha
    exact Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_left hn 1) 2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hn 7) _))

/-- Phases on the same wire compose by adding their angles. -/
theorem phase_sum (angles : List ℝ) (ψ : Ket Unit) :
    crun (angles.flatMap unitPhase) ψ = crun (unitPhase angles.sum) ψ := by
  induction angles generalizing ψ with
  | nil =>
    funext x
    have e : x = (fun _ => x ()) := by funext i; cases i; rfl
    rw [e]
    simp only [List.flatMap_nil,List.sum_nil,unitPhase_action,zero_mul,Complex.ofReal_zero,
      Complex.exp_zero,one_mul]
    rfl
  | cons θ angles ih =>
    rw [List.flatMap_cons,crun_append,ih]
    funext x
    have e : x = (fun _ => x ()) := by funext i; cases i; rfl
    rw [e]
    simp only [unitPhase_action,List.sum_cons,add_mul,Complex.ofReal_add]
    rw [Complex.exp_add]
    ring

/-- For independent phases, add each wire's angles before compiling
its endpoint gadget. The resulting depth is absolute and the total
width is linear in the number of logical wires. -/
theorem collapse_independent_phases :
    ∃ D N : ℕ, ∀ lanes : Lanes,
      ∃ (R : Register) (p : CProgram (lanes.register.Wire ⊕ R.Wire)),
        NativePhase p ∧ CClean p (crun lanes.target) ∧ cdepth p ≤ D ∧
        Fintype.card (lanes.register.Wire ⊕ R.Wire) ≤ Fintype.card lanes.register.Wire * N := by
  obtain ⟨D,N,H⟩ := exact_endpoint_phase
  refine ⟨D,N,fun lanes => ?_⟩
  apply compile D N _ lanes (Nat.le_refl lanes.longest)
  intro angles _
  obtain ⟨R,p,ok,c,d,w⟩ := H angles.sum
  refine ⟨R,p,separated_nativePhase ok,?_,d,w⟩
  rwa [show crun (angles.flatMap unitPhase) = crun (unitPhase angles.sum) from funext (phase_sum angles)]

end
end DepthReduction.Exact.PhaseLanes
