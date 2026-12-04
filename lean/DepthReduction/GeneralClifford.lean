module

public import DepthReduction.CliffordGenerators
public import DepthReduction.NativePauli
public import DepthReduction.PhaseLift

/-! # Clean, constant-depth synthesis for a general native Clifford

The two phase-and-linear factors and two Hadamard layers reproduce the
binary action of the source on every Pauli. Comparing their action on the
Pauli generators determines a single prefix correction and a unit scalar
for the whole input space. The physical Pauli adds six native layers.
-/

@[expose] public section

namespace DepthReduction.Circuit.GeneralClifford
open CliffordFactor PauliRigidity

/-- In the native circuit alphabet the Clifford gates are H, S, CNOT and fanout. -/
def IsClifford {W : Type*} [DecidableEq W] (p : Program W) := ∀ l ∈ p, ∀ g ∈ l.gates, ∀ i, g ≠ .T i

structure Synthesis (p : Program (Fin n)) where
  factors : Factors n
  x : Bits n
  z : Bits n
  phase : ℂ
  unit_phase : ‖phase‖ = 1
  corrected : ∀ ψ, sweep factors.gates (pauli x z ψ) = phase • run p ψ

theorem synthesis_exists (p : Program (Fin n)) (hp : IsClifford p) : Nonempty (Synthesis p) := by
  let gs := p.flatMap Layer.gates
  obtain ⟨F,eq⟩ := choose_factors gs
  have gfix := clifford_flatten p hp
  obtain ⟨a,b,c,norm,correct⟩ := PhaseLift.compare (serial gs) (serial F.gates)
    (common_x gs F.gates gfix F.clifford_fixed eq.symm)
    (common_z gs F.gates gfix F.clifford_fixed eq.symm)
  exact ⟨⟨F,a,b,c,norm,fun ψ => by
    rw [HadamardFree.flatten_run]
    simpa only [run_serial,gs] using correct ψ⟩⟩

noncomputable def synthesize (p : Program (Fin n)) (hp : IsClifford p) := Classical.choice (synthesis_exists p hp)

abbrev Work (p : Program (Fin n)) (hp : IsClifford p) := (synthesize p hp).factors.Work

noncomputable def compile (p : Program (Fin n)) (hp : IsClifford p) : Program (Fin n ⊕ Work p hp) :=
  let s := synthesize p hp
  parallel (NativePauli.program s.x s.z) [] ++ s.factors.compile

/-- Two Hadamard clocks, two phase-and-linear factors, and a Pauli. -/
def depthBound : ℕ := 72

private theorem clean_smul {W A : Type*} [Fintype A] (c : ℂ) (ψ : Ket W) :
    cleanInput (A := A) (c • ψ) = c • cleanInput ψ := by
  funext y
  by_cases h : ∀ i, y (.inr i) = false <;> simp [cleanInput,h]

/-- Exact clean implementation for arbitrary native Clifford programs. The
register bound is independent of source depth. -/
theorem depth_reduction (p : Program (Fin n)) (hp : IsClifford p) :
    Clean (compile p hp) (run p) ∧ depth (compile p hp) ≤ depthBound ∧
      Fintype.card (Fin n ⊕ Work p hp) ≤ 69*n+86*n^2 := by
  let s := synthesize p hp
  have bounds := s.factors.resources
  refine ⟨⟨s.phase,s.unit_phase,fun ψ => ?_⟩,?_,bounds.2⟩
  · change run (parallel (NativePauli.program s.x s.z) ([] : Program s.factors.Work) ++ s.factors.compile)
      (cleanInput ψ) = s.phase • cleanInput (run p ψ)
    rw [run_append,logical_action,NativePauli.exact_action,Factors.exact_action,s.corrected,clean_smul]
  · change (parallel (NativePauli.program s.x s.z) ([] : Program s.factors.Work) ++ s.factors.compile).length ≤ _
    rw [List.length_append,← depth,parallel_depth,NativePauli.depth_program]
    have := bounds.1
    change max 6 0 + depth s.factors.compile ≤ _
    unfold depthBound
    omega

variable {W : Type*} [DecidableEq W] [Fintype W]

noncomputable def numbered (p : Program W) : Program (Fin (Fintype.card W)) :=
  p.map (Layer.rename (Fintype.equivFin W).toEmbedding)

theorem numbered_clifford {p : Program W} (hp : IsClifford p) : IsClifford (numbered p) := by
  rintro l hl g hg i eq
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have no := hp k hk a ha
  cases a <;> simp_all [Gate.rename]

abbrev WorkW (p : Program W) (hp : IsClifford p) := Work (numbered p) (numbered_clifford hp)

noncomputable def compileW (p : Program W) (hp : IsClifford p) : Program (W ⊕ WorkW p hp) :=
  let e := Equiv.sumCongr (Fintype.equivFin W).symm (Equiv.refl (WorkW p hp))
  (compile (numbered p) (numbered_clifford hp)).map (Layer.rename e.toEmbedding)

omit [DecidableEq W] in
private theorem back_clean {A : Type*} [Fintype A] (ψ : Ket W) :
    relabel (Equiv.sumCongr (Fintype.equivFin W).symm (Equiv.refl A))
      (cleanInput (relabel (Fintype.equivFin W) ψ)) = cleanInput ψ := by
  funext x
  simp [relabel,cleanInput,Function.comp_def]

/-- The same native synthesis on any supplied finite logical register. -/
theorem finite_depth_reduction (p : Program W) (hp : IsClifford p) :
    let n := Fintype.card W
    Clean (compileW p hp) (run p) ∧ depth (compileW p hp) ≤ depthBound ∧
      Fintype.card (W ⊕ WorkW p hp) ≤ 69*n+86*n^2 := by
  obtain ⟨⟨ζ,norm,act⟩,dep,wid⟩ := depth_reduction (numbered p) (numbered_clifford hp)
  refine ⟨⟨ζ,norm,fun ψ => ?_⟩,?_,?_⟩
  · have ren : run (numbered p) (relabel (Fintype.equivFin W) ψ) =
        relabel (Fintype.equivFin W) (run p ψ) := rename_run ..
    rw [compileW,← back_clean (A := WorkW p hp) ψ,rename_run,act,ren]
    exact congrArg (ζ • ·) (back_clean (A := WorkW p hp) (run p ψ))
  · simpa [compileW,depth] using dep
  · simpa only [Fintype.card_sum,Fintype.card_fin,WorkW] using wid

/-- Compile arbitrary Clifford exteriors on either side of a single
disjoint native clock. In particular this covers parallel T gates. -/
noncomputable def sandwich (p : Program W) (hp : IsClifford p) (middle : Layer W)
    (q : Program W) (hq : IsClifford q) :=
  onSharedData (compileW p hp ++ parallel [middle] []) (compileW q hq)

theorem sandwich_exact (p : Program W) (hp : IsClifford p) (middle : Layer W)
    (q : Program W) (hq : IsClifford q) :
    let n := Fintype.card W
    Clean (sandwich p hp middle q hq) (run (p ++ [middle] ++ q)) ∧
      depth (sandwich p hp middle q hq) ≤ 2 * depthBound + 1 ∧
      Fintype.card (W ⊕ (WorkW p hp ⊕ WorkW q hq)) ≤ 137*n+172*n^2 := by
  obtain ⟨⟨s,sn,pa⟩,pd,pw⟩ := finite_depth_reduction p hp
  obtain ⟨⟨t,tn,qa⟩,qd,qw⟩ := finite_depth_reduction q hq
  have left (ψ : Ket W) : run (compileW p hp ++ parallel [middle] ([] : Program (WorkW p hp)))
      (cleanInput ψ) = cleanInput (s • run [middle] (run p ψ)) := by
    rw [run_append,pa,←clean_smul,logical_action,← linearRun_apply,map_smul,linearRun_apply]
  have right (ψ : Ket W) : run (compileW q hq) (cleanInput ψ) = cleanInput (t • run q ψ) := by
    rw [qa,clean_smul]
  refine ⟨⟨t*s,by rw [norm_mul,tn,sn,one_mul],fun ψ => ?_⟩,?_,?_⟩
  · rw [sandwich,onSharedData_exact _ _ _ _ left right,← linearRun_apply q,map_smul,
      linearRun_apply,smul_smul,run_append,run_append,clean_smul]
  · rw [sandwich,onSharedData_depth]
    simp only [depth,parallel,List.length_append,List.map_nil,List.length_nil,List.length_cons] at *
    omega
  · simp only [Fintype.card_sum] at pw qw ⊢
    omega

end DepthReduction.Circuit.GeneralClifford
