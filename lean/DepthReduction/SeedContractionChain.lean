module

public import DepthReduction.SeedBellContraction

/-! # Factoring the contracted spatial resource along the source circuit

At a clock, the link Bell bra joins the incoming word to the actual
source-layer Choi state. Each pair of selected graph station bras joins
the two rail Choi states. Summing the intermediate data words composes
these contractions for the entire source.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots Teleportation

private theorem station_scale (sw : Bool) (r : Record) (t : ℂ) (ψ : Ket (Fin 2)) :
    stationRead sw r (t • ψ) = t • stationRead sw r ψ := by
  funext o
  simp only [stationRead,teleport_matched_exact,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,run_nil]
  apply Finset.sum_congr rfl; intro x _; ring

private theorem middle_scale (r : Rotation) (t : ℂ) (ψ : Ket (Fin 2)) :
    sweep (middle r) (t • ψ) = t • sweep (middle r) ψ := by
  simp only [← linearSweep_apply,map_smul]

private theorem rotation_column (s : Rotation) (a : Word 2) :
    sweep (rotation s 0) (basis a) = rotWeight s (a 0) • basis a := by
  funext y
  rw [rotation_run]
  by_cases h : y = a <;> simp [basis,h]

theorem local_route (l : Layer n) (j : ℕ) (q : Fin n) (raw : Wire n → Bool) (b : Bool) (out : Word 2) :
    routeContraction (l.rotation q) (raw (.write j (q,.X))) (record j q raw false) (record j q raw true)
      (word2 b false) out * rotWeight (l.rotation q) b =
      routed l j q raw (basis (word2 b false)) out := by
  cases e : l.rotation q with
  | identity => simp [routed,e,routeContraction,rotWeight,rootPhase,angle]
  | T | invT =>
    rw [routeContraction_eq _ _ _ _ _ _ (by decide)]
    simp only [routed,e,rotation_column,station_scale,middle_scale,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm]; rfl

private theorem rot_weight (l : Circuit.Layer (Fin n)) (q : Fin n) (b : Bool) :
    rotWeight ((ofPhysical l).rotation q) b =
      if (ofPhysical l).rotation q = .T ∧ b then eighthRoot else 1 := by
  simp only [ofPhysical]
  split <;> cases b <;> simp [rotWeight,rootPhase,angle,bit]

/-- Source-layer Choi state after contraction of the interstage Bell register.
The T factors attached to the Choi outputs agree with the signs applied to
the forward stations' live inputs. -/
theorem source_resource (l : Circuit.Layer (Fin n)) (μ ν : Word n) (ψ : Ket (Fin n)) (y : Word n) :
    (∑ u : Word n, ψ u * ∑ a : Word n, bellBra id μ ν u a * choiState [l] (Sum.elim a y)) =
      (∏ q, rotWeight ((ofPhysical l).rotation q) (y q)) *
        run (teleportRegister [physicalBoundary l]) (tripleInput ψ) (Sum.elim (Sum.elim ν μ) y) := by
  simp only [bell_choi]
  conv_lhs => arg 2; ext u; rw [teleport_matched_basis]
  rw [teleportRegister,teleport_matched_exact]
  simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_def,id_eq]
  simp only [ofPhysical_action l,rot_weight]
  change (∑ u : Word n, ψ u * (scale^(2*n) * character u ν *
    ((∏ q, if (ofPhysical l).rotation q = .T ∧ y q then eighthRoot else 1) *
      sweep (cliffordGates l.gates) (basis (fun i => xor (u i) (μ i))) y))) = _
  simp only [Finset.mul_sum,run_singleton,physicalBoundary]
  apply Finset.sum_congr rfl; intro u _; ring

/-- The write-register Fourier contraction at the same clock as the
physical Choi and both rail resources. All pre-H write values are summed. -/
noncomputable def writeFactor (l : Layer n) (j : ℕ) (prev : Coord n → Bank.Poly (Wire n))
    (raw : Wire n → Bool) (o : Coord n → Bool) :=
  ∑ t : Coord n → Bool, writeKernel t o * Slots.phase (Bank.eval (bank l j prev) (atTargets j raw t))

/-- An input-independent indicator multiplying the stage tensor. The
stationFourier kernel already contains its switch phase. -/
noncomputable def support (l : Layer n) (j : ℕ) (prev : Coord n → Bank.Poly (Wire n))
    (raw : Wire n → Bool) : ℂ := if incoming j raw = correctedLabel l j raw prev then 1 else 0

theorem contracted_writes (l : Layer n) (j : ℕ) (prev : Coord n → Bank.Poly (Wire n)) (fresh : Independent j prev)
    (raw : Wire n → Bool) :
    writeFactor l j prev raw (incoming j raw) =
      support l j prev raw * ∏ i, Slots.phase (incoming j raw i && Seed.difference l j raw i) := by
  rw [writeFactor,bank_write l j prev fresh]
  unfold support; split <;> simp

noncomputable def stageContraction (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Bank.Poly (Wire n))
    (μ ν d : Word n) (raw : Wire n → Bool) (ψ : Ket (Fin n)) (out : Word n) :=
  support (ofPhysical l) j prev raw *
    ∑ y : Word n,
      (∏ q, routeContraction ((ofPhysical l).rotation q) (raw (.write j (q,.X)))
        (record j q raw false) (record j q raw true) (word2 (y q) false) (word2 (out q) (d q))) *
        (∑ u : Word n, ψ u * ∑ a : Word n,
          bellBra id μ ν u a * choiState [l] (Sum.elim a y))

theorem stageContraction_exact (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Bank.Poly (Wire n))
    (μ ν d : Word n) (raw : Wire n → Bool) (ψ : Ket (Fin n)) :
    stageContraction l j prev μ ν d raw ψ = physicalStage l j prev μ ν d raw ψ := by
  unfold physicalStage; dsimp only
  funext out; unfold stageContraction support
  split
  · simp only [one_mul,routeTensor,source_resource]
    apply Finset.sum_congr rfl; intro y _
    rw [← mul_assoc,← Finset.prod_mul_distrib]
    simp only [local_route]
  · simp

noncomputable def contractClocks (j : ℕ) (prev : Coord n → Bank.Poly (Wire n)) (raw : Wire n → Bool)
    (μ ν d : ℕ → Word n) : Program (Fin n) → Ket (Fin n) → Ket (Fin n)
  | [], ψ => ψ
  | l::ls, ψ => contractClocks (j+1) (frame (ofPhysical l) j) raw μ ν d ls
      (stageContraction l j prev (μ j) (ν j) (d j) raw ψ)

theorem contractClocks_eq (ls : Program (Fin n)) (j : ℕ) (prev : Coord n → Bank.Poly (Wire n))
    (raw : Wire n → Bool) (μ ν d : ℕ → Word n) (ψ : Ket (Fin n)) :
    contractClocks j prev raw μ ν d ls ψ = physicalRun j prev raw μ ν d ls ψ := by
  induction ls generalizing j prev ψ with
  | nil => rfl
  | cons l ls ih => rw [contractClocks,physicalRun,ih,stageContraction_exact]

theorem source_contraction (ls : Program (Fin n)) (μ ν d : ℕ → Word n) (raw : Wire n → Bool) :
    let obs := observations ls μ ν raw
    let f := fun i => Bank.eval (finalFrame 0 (fun _ => []) ls i) obs
    ∃ c : ℂ, ∀ ψ, pauliAct f (contractClocks 0 (fun _ => []) obs μ ν d ls ψ) = c • run ls ψ := by
  simpa only [contractClocks_eq] using physical_source_branch ls μ ν d raw

end DepthReduction.Seed.Native.Spatial
