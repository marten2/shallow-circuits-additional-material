module

public import DepthReduction.NativeSeed
public import DepthReduction.NativePauli

/-! # Native Choi preparation and Bell connection on a whole register

A single parallel layer prepares the uniform superposition. A copy layer
creates every EPR pair. Applying any supplied program to the output half
gives its Choi state, with the normalization scale^(number of wires).
-/

@[expose] public section

namespace DepthReduction.Seed.Native
open Circuit NativeBank Slots

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Register (n : ℕ) := Fin n ⊕ Fin n

def allH (n : ℕ) := NativePauli.gates (n := n) .H (fun _ => true)

def character (x y : Word n) : ℂ := ∏ i, Slots.phase (x i && y i)

theorem hadamard_basis (b y : Word n) :
    sweep (allH n).gates (basis b) y = scale ^ n * character b y := by
  rw [NativePauli.basis_product,allH,NativePauli.layer_product]
  simp only [ite_true,NativePauli.product,NativePauli.Kind.single,character]
  have one (q : Fin n) : H (NativePauli.localBasis (b q)) (y q) =
      scale * Slots.phase (b q && y q) := by
    cases h : b q <;> cases v : y q <;> simp [H,NativePauli.localBasis,Slots.phase]
  simp only [one,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

noncomputable def copy {n : ℕ} : Circuit.Layer (Register n) := @Scatter.layer (Fin n) (Fin n) _ _ _ _ some

private theorem copy_permuted (π : Fin n → Fin n) (x y : Word n) : sweep (Scatter.layer (some ∘ π)).gates (tensor (basis x) (basis y)) =
    tensor (basis x) (basis (fun q => xor (x (π q)) (y q))) := by
  classical
  funext u
  have left : Scatter.copyWord (some ∘ π) u ∘ Sum.inl = u ∘ Sum.inl := rfl
  have right : Scatter.copyWord (some ∘ π) u ∘ Sum.inr = (fun i => xor (u (.inr i)) (u (.inl (π i)))) := rfl
  simp only [Scatter.layer_act,tensor,basis,left,right]
  by_cases h : u ∘ Sum.inl = x
  · simp only [h,ite_true,one_mul]
    have hu (i) : u (.inl i) = x i := congrFun h i
    simp only [hu]
    have eq : (fun i => xor (u (.inr i)) (x (π i))) = y ↔ (u ∘ Sum.inr) = (fun q => xor (x (π q)) (y q)) := by
      constructor <;> intro eq <;> funext i <;> have e := congrFun eq i <;>
        cases hi : x (π i) <;> simpa [Function.comp_def,hi] using e
    simp only [eq]
    split <;> rfl
  · simp only [ite_eq_right h,zero_mul]

private theorem copy_tensor (x y : Word n) : sweep (copy (n := n)).gates (tensor (basis x) (basis y)) =
    tensor (basis x) (basis (fun q => xor (x q) (y q))) := copy_permuted id x y

private theorem basis_expansion (ψ : Ket (Fin n)) : ψ = ∑ x, ψ x • basis x := by
  funext y; simp [basis,Finset.sum_apply,mul_ite]

private theorem tensor_zero (x : Word n) : tensor (basis x) (basis (fun _ : Fin n => false)) =
    basis (Sum.elim x (fun _ => false)) := by
  funext y
  have eq : y = Sum.elim x (fun _ => false) ↔ y ∘ Sum.inl = x ∧ y ∘ Sum.inr = (fun _ => false) := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨l,r⟩; funext j; cases j <;> first | apply congrFun l | apply congrFun r
  by_cases h : y ∘ Sum.inl = x <;> simp [basis,tensor,eq,h]

private theorem zero_pair (n : ℕ) :
    basis (fun _ : Register n => false) = tensor (basis (fun _ : Fin n => false)) (basis (fun _ : Fin n => false)) :=
  by
    rw [tensor_zero]
    congr 1
    funext i; cases i <;> rfl

/-- Entangle n Bell pairs on two registers and run the native program on
the second register, leaving the first register unmodified. -/
noncomputable def choiProgram (p : Program (Fin n)) : Program (Register n) :=
  parallel [allH n] ([] : Program (Fin n)) ++ [copy] ++ parallel ([] : Program (Fin n)) p

noncomputable def choiState (p : Program (Fin n)) : Ket (Register n) :=
  (scale^n) • ∑ x : Word n, tensor (basis x) (run p (basis x))

theorem choi_prepare (p : Program (Fin n)) : run (choiProgram p) (basis (fun _ : Register n => false)) = choiState p := by
  classical
  rw [choiProgram,run_append,run_append,zero_pair,parallel_run,run_nil,run_singleton]
  have expanded : tensor (sweep (allH n).gates (basis (fun _ : Fin n => false))) (basis (fun _ : Fin n => false)) =
      scale^n • ∑ x : Word n, tensor (basis x) (basis (fun _ : Fin n => false)) := by
    let χ := sweep (allH n).gates (basis (fun _ : Fin n => false))
    have hχ := basis_expansion χ
    funext y
    change χ _ * _ = _
    conv_lhs => rw [hχ]
    simp only [tensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [χ,hadamard_basis,character,Slots.phase,mul_assoc]
  rw [run_singleton,expanded,←linearSweep_apply,map_smul,map_sum]
  simp_rw [linearSweep_apply,copy_tensor]
  rw [←linearRun_apply,map_smul,map_sum]
  simp only [linearRun_apply,parallel_run,run_nil,Bool.xor_false,choiState]

theorem choi_amplitude (p : Program (Fin n)) (y : Register n → Bool) :
    run (choiProgram p) (basis (fun _ : Register n => false)) y = scale^n * run p (basis (y ∘ Sum.inl)) (y ∘ Sum.inr) := by
  simp [choi_prepare,choiState,Pi.smul_apply,smul_eq_mul,tensor,Finset.sum_apply,basis,ite_mul]


/-- Bell measurement on both n-wire input registers, all outcomes retained. -/
noncomputable def bellProgram (π : Fin n → Fin n) : Program (Register n) :=
  [Scatter.layer (some ∘ π)] ++ parallel [allH n] []

theorem bell_basis (π : Fin n → Fin n) (x z : Word n) :
    run (bellProgram π) (tensor (basis x) (basis z)) =
      tensor (sweep (allH n).gates (basis x)) (basis (fun q => xor (x (π q)) (z q))) := by
  rw [bellProgram,run_append,run_singleton,copy_permuted,parallel_run,run_nil,run_singleton]

abbrev Triple (n : ℕ) := Register n ⊕ Fin n

private def associate (n : ℕ) := (Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm

/-- Data on the first register, with both Choi halves initialized to zero. -/
noncomputable def tripleInput (ψ : Ket (Fin n)) : Ket (Triple n) :=
  relabel (Equiv.sumAssoc _ _ _).symm (tensor ψ (basis (fun _ : Register n => false)))

/-- Prepare the actual Choi resource, then coherently Bell-measure its first
half together with the live input. -/
noncomputable def teleportMatched (π : Fin n → Fin n) (p : Program (Fin n)) : Program (Triple n) :=
  (parallel ([] : Program (Fin n)) (choiProgram p)).map
    (Layer.rename (Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm.toEmbedding) ++
      parallel (bellProgram π) []

/-- Straight wiring of the source register to the Choi endpoints. -/
noncomputable def teleportRegister (p : Program (Fin n)) := teleportMatched id p

private theorem resource_sum (ψ : Ket (Fin n)) (p : Program (Fin n)) :
    relabel (associate n) (tensor ψ (choiState p)) =
      scale^n • ∑ z : Word n, tensor (tensor ψ (basis z)) (run p (basis z)) := by
  funext y
  simp only [choiState,relabel,tensor,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change ψ (fun i => y (.inl (.inl i))) * (scale^n * (basis z (fun i => y (.inl (.inr i))) * run p (basis z) (y ∘ Sum.inr))) =
    scale^n * ((ψ (fun i => y (.inl (.inl i))) * basis z (fun i => y (.inl (.inr i)))) * run p (basis z) (y ∘ Sum.inr))
  ring

theorem teleport_matched_basis (π : Fin n → Fin n) (p : Program (Fin n)) (x : Word n) (y : Triple n → Bool) :
    let ν := fun i => y (.inl (.inl i))
    let μ := fun i => y (.inl (.inr i))
    run (teleportMatched π p) (tripleInput (basis x)) y =
      scale^(2*n) * character x ν * run p (basis (fun i => xor (x (π i)) (μ i))) (y ∘ Sum.inr) := by
  rw [teleportMatched,run_append,tripleInput,rename_run,parallel_run,run_nil,choi_prepare]
  rw [show (Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm = associate n from rfl,resource_sum]
  rw [←linearRun_apply,map_smul,map_sum]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,linearRun_apply,parallel_run,run_nil,bell_basis,tensor,hadamard_basis]
  let ν := fun i => y (.inl (.inl i))
  let μ := fun i => y (.inl (.inr i))
  have sel (z : Word n) : μ = (fun q => xor (x (π q)) (z q)) ↔ (fun i => xor (x (π i)) (μ i)) = z := by
    constructor <;> intro he <;> funext i <;> have h := congrFun he i <;>
      cases eq : x (π i) <;> simpa [eq] using h
  change scale^n * (∑ z : Word n, scale^n * character x ν * basis (fun q => xor (x (π q)) (z q)) μ *
    run p (basis z) (y ∘ Sum.inr)) = _
  simp only [basis,sel,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [show 2*n=n+n by omega,pow_add]; ring

/-- Exact normalized Bell/Choi contraction of a native circuit on n live
wires. This formula applies to every logical amplitude function and includes
every coherent X/Z Bell record on the other two n-wire registers. -/
theorem teleport_matched_exact (π : Fin n → Fin n) (p : Program (Fin n)) (ψ : Ket (Fin n)) (y : Triple n → Bool) :
    let ν := fun i => y (.inl (.inl i))
    let μ := fun i => y (.inl (.inr i))
    run (teleportMatched π p) (tripleInput ψ) y = scale^(2*n) *
      ∑ x : Word n, ψ x * character x ν * run p (basis (fun i => xor (x (π i)) (μ i))) (y ∘ Sum.inr) := by
  have expand : tripleInput ψ = ∑ x : Word n, ψ x • tripleInput (basis x) := by
    funext t
    simp only [tripleInput,relabel,tensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp [basis,mul_ite,Finset.sum_ite_eq]
  rw [expand,←linearRun_apply,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearRun_apply,teleport_matched_basis,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; ring

theorem teleport_register_exact (p : Program (Fin n)) (ψ : Ket (Fin n)) (y : Triple n → Bool) :
    let ν := fun i => y (.inl (.inl i))
    let μ := fun i => y (.inl (.inr i))
    run (teleportRegister p) (tripleInput ψ) y = scale^(2*n) *
      ∑ x : Word n, ψ x * character x ν * run p (basis (fun i => xor (x i) (μ i))) (y ∘ Sum.inr) :=
  teleport_matched_exact id p ψ y

theorem teleport_register_resources (p : Program (Fin n)) :
    depth (teleportRegister p) = depth p + 4 ∧ Fintype.card (Triple n) = 3*n := by
  constructor
  · simp only [teleportRegister,teleportMatched,depth,List.length_append,List.length_map]
    change depth (parallel [] (choiProgram p)) + depth (parallel (bellProgram (id : Fin n → Fin n)) []) = _
    simp [choiProgram,bellProgram,depth,parallel]
  · simp [Triple,Register,Fintype.card_sum]; omega


def bellInput (μ ν : Word n) (ψ : Ket (Fin n)) : Ket (Fin n) := fun y =>
  let x := fun i => xor (y i) (μ i)
  character x ν * ψ x

private theorem bell_expansion (μ ν : Word n) (ψ : Ket (Fin n)) :
    bellInput μ ν ψ = ∑ x : Word n, (ψ x * character x ν) • basis (fun i => xor (x i) (μ i)) := by
  funext y
  have e (x : Word n) : y = (fun i => xor (x i) (μ i)) ↔ (fun i => xor (y i) (μ i)) = x := by
    constructor <;> intro eq <;> funext i <;> have eq' := congrFun eq i <;>
      cases h : μ i <;> simpa [h] using eq'
  simp only [bellInput,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basis,e,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

/-- Teleporting through an arbitrary prepared native Choi resource applies
its program to the X/Z-shifted logical input, for each Bell record. -/
theorem teleport_action (p : Program (Fin n)) (ψ : Ket (Fin n)) (y : Triple n → Bool) :
    let ν := fun i => y (.inl (.inl i))
    let μ := fun i => y (.inl (.inr i))
    run (teleportRegister p) (tripleInput ψ) y = scale^(2*n) * run p (bellInput μ ν ψ) (y ∘ Sum.inr) := by
  rw [teleport_register_exact]
  dsimp only
  rw [bell_expansion,←linearRun_apply,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,linearRun_apply]

def bellBits (μ ν : Word n) : PauliBits n := fun (i,a) =>
  match a with
  | .X => μ i
  | .Z => ν i

private theorem phaseBit (a b c : Bool) : Slots.phase (xor a b && c) =
    Slots.phase (a && c) * Slots.phase (b && c) := by
  cases a <;> cases b <;> cases c <;> norm_num [Slots.phase]

theorem bell_pauli (μ ν : Word n) (ψ : Ket (Fin n)) :
    bellInput μ ν ψ = character μ ν • pauliAct (bellBits μ ν) ψ := by
  funext y
  simp only [bellInput,pauliAct,character,Pi.smul_apply,smul_eq_mul,←mul_assoc,signWeight,←Finset.prod_mul_distrib,
    bellBits]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [phaseBit,Bool.and_comm (y i) (ν i),mul_comm]

def physicalBoundary (l : Circuit.Layer (Fin n)) : Circuit.Layer (Fin n) :=
  ⟨cliffordGates l.gates,l.disjoint.filter _⟩

/-- For the seed's physical boundary Clifford the Bell record has precisely
its transported native frame. The scalar is uniform over every logical
amplitude, including across superpositions of logical inputs. -/
theorem teleport_clifford (l : Circuit.Layer (Fin n)) (μ ν : Word n) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ (ψ : Ket (Fin n)) (o : Word n),
      let y := Sum.elim (Sum.elim ν μ) o
      run (teleportRegister [physicalBoundary l]) (tripleInput ψ) y =
        scale^(2*n) * η * pauliAct (rowBits (ofPhysical l).transfer (bellBits μ ν))
          (sweep (cliffordGates l.gates) ψ) o := by
  obtain ⟨c,hc,act⟩ := ofPhysical_transport l (bellBits μ ν)
  have norm : ‖character μ ν‖ = 1 := by
    have one (b : Bool) : ‖Slots.phase b‖ = 1 := by cases b <;> simp [Slots.phase]
    simp [character,norm_prod,one]
  refine ⟨character μ ν*c,by simp [norm,hc],?_⟩
  intro ψ o
  dsimp only
  rw [teleport_action]
  dsimp only [Sum.elim_inl,Sum.elim_inr]
  rw [bell_pauli,←linearRun_apply,map_smul,linearRun_apply,run_singleton]
  change scale^(2*n) * (character μ ν * sweep (cliffordGates l.gates) (pauliAct _ ψ) o) = _
  rw [act]
  simp only [Pi.smul_apply,smul_eq_mul]; ring

/-- Interpret one stage's raw source wires directly from its two physical
Bell registers. Other coordinates retain their observed values. -/
def afterBell (l : Circuit.Layer (Fin n)) (j : ℕ) (μ ν : Word n) (raw : Wire n → Bool) : Wire n → Bool
  | .source k i => if k = j then rowBits (ofPhysical l).transfer (bellBits μ ν) i else raw (.source k i)
  | w => raw w

/-- Feeding the physically prepared Clifford Choi output to the two-rail
rotation branch gives the same stage kernel as the seed's source-label
convention, with the normalization and the Pauli-ordering scalar retained. -/
theorem connected_stage (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Bank.Poly (Wire n))
    (μ ν : Word n) (raw : Wire n → Bool) (dummy : Word n) :
    let r := afterBell l j μ ν raw
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ ψ,
      let live := fun o => run (teleportRegister [physicalBoundary l]) (tripleInput ψ) (Sum.elim (Sum.elim ν μ) o)
      (if incoming j r = correctedLabel (ofPhysical l) j r prev then routeAction (ofPhysical l) j r dummy live else 0) =
        (scale^(2*n)*η) • stageBranch l j prev r dummy ψ := by
  dsimp only
  obtain ⟨η,norm,act⟩ := teleport_clifford l μ ν
  refine ⟨η,norm,?_⟩
  intro ψ
  let r := afterBell l j μ ν raw
  have eq : (fun o => run (teleportRegister [physicalBoundary l]) (tripleInput ψ) (Sum.elim (Sum.elim ν μ) o)) =
      (scale^(2*n)*η) • pauliAct (fun i => r (.source j i)) (sweep (cliffordGates l.gates) ψ) := by
    funext o; simpa only [r,afterBell,ite_true,Pi.smul_apply,smul_eq_mul] using act ψ o
  rw [eq,stageBranch]
  split
  · apply route_smul
  · simp

end DepthReduction.Seed.Native
