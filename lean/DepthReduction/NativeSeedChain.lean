module

public import DepthReduction.NativeTwoRail

/-! # Complete normalized native branch of the initial seed chain

For each fixed transcript, form the tensor product of the actual native
two-rail station matrix entries. Compose it with the actual Clifford Choi
circuit. The final Pauli-corrected branch acts as the source circuit
times one scalar common to every input.
-/

@[expose] public section
namespace DepthReduction.Seed.Native
open Circuit NativeBank Bank

/-- Product of native two-rail kernels on an entangled n-wire input. -/
noncomputable def routeTensor (l : Layer n) (j : ℕ) (raw : Wire n → Bool) (dummy : Word n) (ψ : Ket (Fin n))
    (out : Word n) := ∑ y : Word n, (∏ q, routed l j q raw (basis (word2 (y q) false))
      (word2 (out q) (dummy q))) * ψ y

noncomputable def routeScale (l : Layer n) : ℂ := ∏ q, if l.rotation q = .identity then 1 else Slots.scale^8

private theorem word2_eq (a b x y : Bool) : word2 a b = word2 x y ↔ a = x ∧ b = y := by
  constructor
  · intro h; exact ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem route_tensor_exact (l : Layer n) (j : ℕ) (raw : Wire n → Bool) (dummy : Word n) (ψ : Ket (Fin n)) :
    routeTensor l j raw dummy ψ = routeScale l • routeAction l j raw dummy ψ := by
  funext out
  simp only [routeTensor,routeAction,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,routed_basis,railState,basis,word2_eq]
  apply Finset.sum_congr rfl
  intro y _
  let st (q : Fin n) := route l j q raw (y q)
  by_cases h : (∀ q, (st q).top = out q) ∧ (∀ q, (st q).bottom = dummy q)
  · have good (i : Fin n) : out i = (st i).top ∧ dummy i = (st i).bottom :=
      ⟨(h.1 i).symm,(h.2 i).symm⟩
    change (∏ i, (if l.rotation i = .identity then 1 else Slots.scale^8) *
      (rootPhase (st i).exp * (if out i = (st i).top ∧ dummy i = (st i).bottom then 1 else 0))) * ψ y =
        routeScale l * (if _ then _ else 0)
    rw [ite_eq_left h]
    simp only [ite_eq_left (good _),mul_one,Finset.prod_mul_distrib,routeScale,mul_assoc]
    rfl
  · have miss : ∃ q, ¬(out q = (st q).top ∧ dummy q = (st q).bottom) := by
      by_contra! ok
      exact h ⟨fun q => (ok q).1.symm,fun q => (ok q).2.symm⟩
    obtain ⟨q,miss⟩ := miss
    change (∏ i, (if l.rotation i = .identity then 1 else Slots.scale^8) *
      (rootPhase (st i).exp * (if out i = (st i).top ∧ dummy i = (st i).bottom then 1 else 0))) * ψ y =
        routeScale l * (if _ then _ else 0)
    rw [ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ q) (by simp [miss])]
    simp

/-- Read the native source coordinates from the two Bell registers, on
the output side of the Clifford transfer at the matching clock tick. -/
def observations (ls : Program (Fin n)) (μ ν : ℕ → Word n) (raw : Wire n → Bool) : Wire n → Bool
  | .source j i => match ls[j]? with
    | none => raw (.source j i)
    | some l => rowBits (ofPhysical l).transfer (bellBits (μ j) (ν j)) i
  | w => raw w

/-- Matrix slice of one physical input stage, including Choi normalization,
all routed dummy amplitudes, and the support restriction of the Fourier writes. -/
noncomputable def physicalStage (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (μ ν d : Word n) (obs : Wire n → Bool) (ψ : Ket (Fin n)) : Ket (Fin n) :=
  let live := fun o => run (teleportRegister [physicalBoundary l]) (tripleInput ψ) (Sum.elim (Sum.elim ν μ) o)
  if incoming j obs = correctedLabel (ofPhysical l) j obs prev then routeTensor (ofPhysical l) j obs d live else 0

private theorem physical_stage_exact (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (μ ν d : Word n) (obs : Wire n → Bool)
    (recorded : ∀ i, obs (.source j i) = rowBits (ofPhysical l).transfer (bellBits μ ν) i) :
    ∃ c : ℂ, ∀ ψ, physicalStage l j prev μ ν d obs ψ = c • stageBranch l j prev obs d ψ := by
  have recEq : afterBell l j μ ν obs = obs := by
    funext w; cases w with
    | source k i =>
      by_cases e : k = j <;> simp [afterBell,e,recorded]
    | _ => rfl
  obtain ⟨z,_,action⟩ := connected_stage l j prev μ ν obs d
  rw [recEq] at action
  refine ⟨routeScale (ofPhysical l)*(Slots.scale^(2*n)*z),?_⟩
  intro ψ
  rw [mul_smul,←action ψ,physicalStage]
  split <;> simp [route_tensor_exact]

/-- Sequential contraction of physical stages at a fixed tuple of outputs. -/
noncomputable def physicalRun (j : ℕ) (prev : Coord n → Poly (Wire n)) (obs : Wire n → Bool)
    (μ ν d : ℕ → Word n) : Program (Fin n) → Ket (Fin n) → Ket (Fin n)
  | [],ψ => ψ
  | l::ls,ψ => physicalRun (j+1) (frame (ofPhysical l) j) obs μ ν d ls
      (physicalStage l j prev (μ j) (ν j) (d j) obs ψ)

private theorem physical_run_eq (ls : Program (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (obs : Wire n → Bool) (μ ν d : ℕ → Word n)
    (records : ∀ k l, ls[k]? = some l → ∀ i, obs (.source (j+k) i) =
      rowBits (ofPhysical l).transfer (bellBits (μ (j+k)) (ν (j+k))) i) :
    ∃ c : ℂ, ∀ ψ, physicalRun j prev obs μ ν d ls ψ = c • runBranch j prev obs d ls ψ := by
  induction ls generalizing j prev with
  | nil => exact ⟨1,fun _ => (one_smul _ _).symm⟩
  | cons l ls ih =>
    obtain ⟨a,step⟩ := physical_stage_exact l j prev (μ j) (ν j) (d j) obs (records 0 l rfl)
    obtain ⟨b,tail⟩ := ih (j+1) (frame (ofPhysical l) j)
      (fun k t ht i => by simpa only [show j+1+k=j+(k+1) by omega] using records (k+1) t ht i)
    refine ⟨b*a,?_⟩
    intro ψ
    rw [physicalRun,tail,step,runBranch_smul,smul_smul]
    rfl

/-- On every fixed Bell, write and dummy transcript the corrected native
seed kernels recover the original layered circuit up to an input-independent
coefficient, including when that transcript has zero amplitude. -/
theorem physical_source_branch (ls : Program (Fin n)) (μ ν d : ℕ → Word n) (raw : Wire n → Bool) :
    let obs := observations ls μ ν raw
    let f := fun i => eval (finalFrame 0 (fun _ => []) ls i) obs
    ∃ c : ℂ, ∀ ψ, pauliAct f (physicalRun 0 (fun _ => []) obs μ ν d ls ψ) = c • run ls ψ := by
  intro obs f
  have records (k : ℕ) (l : Circuit.Layer (Fin n)) (h : ls[k]? = some l) (i : Coord n) :
      obs (.source (0+k) i) = rowBits (ofPhysical l).transfer (bellBits (μ (0+k)) (ν (0+k))) i := by
    simp [obs,observations,h]
  obtain ⟨a,physical⟩ := physical_run_eq ls 0 (fun _ => []) obs μ ν d records
  obtain ⟨b,symb⟩ := corrected_source_branch ls obs d
  refine ⟨a*b,?_⟩
  intro ψ
  rw [physical,mul_smul,←symb]
  funext y
  simp [pauliAct,mul_left_comm,f]

end DepthReduction.Seed.Native
