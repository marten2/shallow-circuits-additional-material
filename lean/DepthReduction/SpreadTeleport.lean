module

public import DepthReduction.GeneralClifford
public import DepthReduction.NativeChoi
public import DepthReduction.GraphPhase

/-! # Teleportation through a full Clifford boundary with sparse corrections

The resource may be prepared using dense fanouts. The online action uses
only the nonzero binary symplectic entries, with the exact record-dependent
Pauli phase accounted for in the resource transcript.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread
open Circuit NativeBank CliffordFactor Slots
noncomputable section

def name : Q n ≃ Coord n where
  toFun := coord
  invFun := fun (i,a) => if a = .X then .inl i else .inr i
  left_inv z := by cases z <;> rfl
  right_inv z := by rcases z with ⟨i,a⟩; cases a <;> rfl

def tableau (p : Program (Fin n)) := gateProduct (p.flatMap Circuit.Layer.gates)

def support (p : Program (Fin n)) (i : Coord n) : Finset (Coord n) :=
  Finset.univ.filter fun j => tableau p (name.symm i) (name.symm j) ≠ 0

def transfers (p : Program (Fin n)) (i : Coord n) := (support p i).toList

def Sparse (p : Program (Fin n)) (b : ℕ) : Prop :=
  (∀ i, (support p i).card ≤ b) ∧
    (∀ j, (Finset.univ.filter fun i => j ∈ support p i).card ≤ b)

theorem transfer_matrix_eq (p : Program (Fin n)) : matrix (transfers p) = tableau p := by
  ext i j
  change (((support p (coord i)).toList.map fun a => if a = coord j then (1 : K) else 0).sum) = _
  rw [Finset.sum_map_toList]
  change (∑ a ∈ support p (name i), if a = name j then (1:K) else 0) = _
  simp [support]
  have bit (v : K) : (if v = 0 then (0:K) else 1) = v := by decide +revert
  exact bit _

theorem transport (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p) (v : PauliBits n) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ ψ, run p (pauliAct v ψ) = η • pauliAct (rowBits (transfers p) v) (run p ψ) := by
  let gs := p.flatMap Circuit.Layer.gates
  let rows := gs.foldl (fun r g => transferGate g r) (fun i => [i])
  have e := readout_eq rows (transfers p) ((product_eq_rows gs).trans (transfer_matrix_eq p).symm) v
  have idr : rowBits (fun i => [i]) v = v := by funext i; simp [rowBits,Junction.parity]
  obtain ⟨η,hη,h⟩ := list_transport gs (fun i => [i]) v
  refine ⟨η,hη,fun ψ => ?_⟩
  rw [HadamardFree.flatten_run,HadamardFree.flatten_run,←e]
  simpa only [idr,clifford_flatten p cl,gs,rows] using h ψ

/-- The Bell circuit on a supplied Choi state. No gate of the long source
program is run during this interaction. -/
noncomputable def attach (p : Program (Fin n)) (ψ : Ket (Fin n)) :=
  relabel (Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm (tensor ψ (choiState p))

theorem bell_action (p : Program (Fin n)) (ψ : Ket (Fin n)) :
    run (parallel (bellProgram id) []) (attach p ψ) = run (teleportRegister p) (tripleInput ψ) := by
  rw [teleportRegister,teleportMatched,run_append,tripleInput,rename_run,parallel_run,run_nil,choi_prepare]
  rfl

/-- Correcting the Bell slice using one symplectic row per output Pauli
returns the full original Clifford for every input vector simultaneously. -/
theorem corrected (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p) (μ ν : Word n) :
    let f := rowBits (transfers p) (bellBits μ ν)
    ∃ c : ℂ, ∀ ψ, pauliAct f (fun o => run (parallel (bellProgram id) []) (attach p ψ)
      (Sum.elim (Sum.elim ν μ) o)) = c • run p ψ := by
  intro f
  obtain ⟨η,_,h⟩ := transport p cl (bellBits μ ν)
  let norm := scale^(2*n) * character μ ν * η
  have read (φ : Ket (Fin n)) : (fun o => run (parallel (bellProgram id) []) (attach p φ) (Sum.elim (Sum.elim ν μ) o)) =
      norm • pauliAct f (run p φ) := by
    funext o
    rw [bell_action,teleport_action]
    simp only [Sum.elim_inl,Sum.elim_inr,bell_pauli]
    rw [←linearRun_apply,map_smul,linearRun_apply,h]
    simp only [Pi.smul_apply,smul_eq_mul,norm,f,mul_assoc]
    rfl
  refine ⟨norm * ∏ i, Slots.phase (f (i,.Z) && f (i,.X)),fun ψ => ?_⟩
  have commute (a : ℂ) (φ : Ket (Fin n)) : pauliAct f (a • φ) = a • pauliAct f φ := by
    funext o; simp [pauliAct,mul_left_comm]
  rw [read ψ,commute,pauli_product]
  have zero (φ : Ket (Fin n)) : pauliAct (fun _ => false) φ = φ := by
    funext y
    have eq : shiftedBits (fun _ => false) y = y := by funext q; simp [shiftedBits]
    simp [pauliAct,eq,signWeight,Slots.phase]
  simp only [Bool.xor_self,zero,smul_smul]

end
end DepthReduction.Seed.Native.Spread
