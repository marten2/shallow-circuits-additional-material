module

public import DepthReduction.Efficient.FactoryRowPlacement
public import DepthReduction.Efficient.FastDecoder
public import DepthReduction.Efficient.EncodedFactory
public import DepthReduction.NativePauli
public import DepthReduction.SignedCube

/-! # Local physical preparation of the coded residue resource -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement

open Circuit NativeBank CodeSeed

noncomputable section

local instance (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

abbrev DecoderWork (k : ℕ) := FastDecoder.Work k
abbrev Work (k : ℕ) := DecoderWork k ⊕ Scratch k
abbrev Logical (k : ℕ) := Seed k ⊕ Site k
abbrev Register (k : ℕ) := Logical k ⊕ Work k

private theorem zero_tensor {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  rw [← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem relabel_basis {A B : Type} (e : A ≃ B) (x : A → Bool) :
    relabel e (basis x) = basis (x ∘ e.symm) := by
  classical
  funext y
  have key : y ∘ e = x ↔ y = x ∘ e.symm := by
    constructor
    · intro h
      funext i
      simpa [Function.comp_def] using congrFun h (e.symm i)
    · intro h
      rw [h]
      funext i
      simp [Function.comp_def]
  simp [relabel, basis, key]

/-- Rotate the factory's written pointer subset into the externally labelled
site register, leaving all other work on distinct scratch wires. -/
def rowLayout (k : ℕ) : ((Seed k ⊕ FactoryWork k) ⊕ DecoderWork k) ≃ Register k :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) (layout k).symm).trans
    (Equiv.sumAssoc _ _ _).symm) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)))

def placeRows (k : ℕ) (p : Program (Seed k ⊕ FactoryWork k)) : Program (Register k) :=
  (parallel p ([] : Program (DecoderWork k))).map (Layer.rename (rowLayout k).toEmbedding)

theorem place_depth (k : ℕ) (p : Program (Seed k ⊕ FactoryWork k)) :
    depth (placeRows k p) = depth p := by
  simp only [placeRows, depth, List.length_map]
  change depth (parallel p ([] : Program (DecoderWork k))) = depth p
  rw [parallel_depth, show depth ([] : Program (DecoderWork k)) = 0 from rfl, Nat.max_zero]

theorem place_exact (k : ℕ) (p : Program (Seed k ⊕ FactoryWork k)) (ψ : Ket (Seed k ⊕ FactoryWork k)) :
    run (placeRows k p) (relabel (rowLayout k) (tensor ψ (basis (fun _ : DecoderWork k => false)))) =
      relabel (rowLayout k) (tensor (run p ψ) (basis (fun _ : DecoderWork k => false))) := by
  rw [placeRows, rename_run, parallel_run, run_nil]

theorem word_placed (k : ℕ) (x : Seed k → Bool) :
    relabel (rowLayout k)
      (tensor (basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x (codedPhases k) (codedWrites k)))))
        (basis (fun _ : DecoderWork k => false))) =
      tensor (basis (Sum.elim x (unbiased k x))) (basis (fun _ : Work k => false)) := by
  rw [← tensor_basis, ← tensor_basis, relabel_basis]
  congr 1
  funext w
  rcases w with (i|i)|(d|a)
  · rfl
  · exact congrFun (write_word k x) (Sum.inl i)
  · rfl
  · exact congrFun (write_word k x) (Sum.inr a)

/-- One exterior Hadamard clock supplies the uniform seed to the row factory. -/
def uniform (k : ℕ) : Program (Seed k ⊕ FactoryWork k) :=
  parallel [SignedCube.uniformLayer] []

private theorem uniform_exact (k : ℕ) :
    run (uniform k) (basis (fun _ : Seed k ⊕ FactoryWork k => false)) =
      cleanInput (fun _ => Slots.scale ^ Fintype.card (Seed k)) := by
  rw [← zero_tensor, uniform, parallel_run, run_nil, ← clean_tensor]
  congr 1
  funext x
  exact SignedCube.uniform_action x

/-- The four X clocks correct the constant terms of all encoded rows. -/
def toggleSite (k : ℕ) : Program (Site k) :=
  let e := Fintype.equivFin (Site k)
  ((NativePauli.program (columnBias k ∘ e.symm) (fun _ => false)).take 4).map
    (Layer.rename e.symm.toEmbedding)

private theorem toggle_depth (k : ℕ) : depth (toggleSite k) = 4 := by
  unfold toggleSite
  simp only [depth, List.length_map, List.length_take]
  rfl

theorem toggle_basis (k : ℕ) (v : Site k → Bool) :
    run (toggleSite k) (basis v) = basis (fun i => xor (v i) (columnBias k i)) := by
  let e := Fintype.equivFin (Site k)
  let a := columnBias k ∘ e.symm
  have b : relabel e.symm (basis (v ∘ e.symm)) = basis v := by
    rw [relabel_basis]
    congr 1
    funext i
    simp [Function.comp_def]
  rw [toggleSite, ← b, rename_run]
  have four : run ((NativePauli.program a (fun _ => false)).take 4) (basis (v ∘ e.symm)) =
      run (NativePauli.program a (fun _ => false)) (basis (v ∘ e.symm)) := by
    simp [NativePauli.program, NativePauli.gates, run_cons, sweep_nil]
  rw [four, NativePauli.exact_action]
  have words : PauliRigidity.pauli a (fun _ => false) (basis (v ∘ e.symm)) =
      basis (fun j => xor (v (e.symm j)) (a j)) := by
    classical
    funext y
    have twice (z : Fin (Fintype.card (Site k)) → Bool) :
        PauliRigidity.shift a (PauliRigidity.shift a z) = z := by
      funext j
      simp [PauliRigidity.shift]
    have h : PauliRigidity.shift a y = v ∘ e.symm ↔
        y = PauliRigidity.shift a (v ∘ e.symm) :=
      ⟨fun h => by rw [← h, twice], fun h => by rw [h, twice]⟩
    have sh : PauliRigidity.shift a (v ∘ e.symm) = fun j => xor (v (e.symm j)) (a j) := rfl
    simp [PauliRigidity.pauli, PauliRigidity.weight, Slots.phase, basis, h, sh]
  rw [words, relabel_basis]
  congr 1
  funext i
  change xor (v (e.symm (e i))) (columnBias k (e.symm (e i))) = _
  rw [Equiv.symm_apply_apply]

def correct (k : ℕ) : Program (Register k) :=
  parallel (parallel ([] : Program (Seed k)) (toggleSite k)) ([] : Program (Work k))

theorem correct_depth (k : ℕ) : depth (correct k) ≤ 4 := by
  rw [correct, parallel_depth, parallel_depth, toggle_depth]
  simp [depth]

theorem correct_basis (k : ℕ) (x : Seed k → Bool) :
    run (correct k) (tensor (basis (Sum.elim x (unbiased k x))) (basis (fun _ : Work k => false))) =
      tensor (basis (Sum.elim x (controlledEncode k x))) (basis (fun _ : Work k => false)) := by
  rw [tensor_basis x (unbiased k x), tensor_basis x (controlledEncode k x),
    correct, parallel_run, parallel_run, run_nil, run_nil, toggle_basis]
  have h : (fun i => xor (unbiased k x i) (columnBias k i)) = controlledEncode k x := by
    funext i
    rw [Bool.xor_comm]
    exact coded_write_exact k x i
  rw [h]

def erase (k : ℕ) : Program (Register k) :=
  (parallel (FastDecoder.compile k) ([] : Program (Scratch k))).map
    (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

theorem erase_depth (k : ℕ) : depth (erase k) ≤ 5 := by
  simp only [erase, depth, List.length_map]
  change depth (parallel (FastDecoder.compile k) ([] : Program (Scratch k))) ≤ _
  rw [parallel_depth, FastDecoder.compile_depth]
  simp [depth]

theorem erase_basis (k : ℕ) (x : Seed k → Bool) :
    run (erase k) (tensor (basis (Sum.elim x (controlledEncode k x))) (basis (fun _ : Work k => false))) =
      tensor (basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
        (basis (fun _ : Work k => false)) := by
  let E := Equiv.sumAssoc (Logical k) (DecoderWork k) (Scratch k)
  have shuffle (ψ : Ket (Logical k)) :
      relabel E (tensor (cleanInput (A := DecoderWork k) ψ) (basis (fun _ : Scratch k => false))) =
        tensor ψ (basis (fun _ : Work k => false)) := by
    rw [clean_tensor, ← zero_tensor]
    funext w
    change (ψ (w ∘ Sum.inl) * basis (fun _ : DecoderWork k => false) (w ∘ Sum.inr ∘ Sum.inl)) *
      basis (fun _ : Scratch k => false) (w ∘ Sum.inr ∘ Sum.inr) =
      ψ (w ∘ Sum.inl) * (basis (fun _ : DecoderWork k => false) (w ∘ Sum.inr ∘ Sum.inl) *
        basis (fun _ : Scratch k => false) (w ∘ Sum.inr ∘ Sum.inr))
    exact mul_assoc _ _ _
  rw [erase, ← shuffle, rename_run, parallel_run, run_nil, FastDecoder.erase_basis, shuffle]

def rowProgram (k : ℕ) : Program (Seed k ⊕ FactoryWork k) :=
  uniform k ++ leading (codedPhases k) (codedWrites k) ++ finish (codedPhases k) (codedWrites k)

def prepare (k : ℕ) : Program (Register k) :=
  placeRows k (rowProgram k) ++ correct k ++ erase k

theorem prepare_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : depth (prepare k) ≤ 52 := by
  have hl := leading_depth (codedPhases k) (codedWrites k) (coded_height k lo hi)
  have hf := finish_depth _ _ (coded_height k lo hi)
  have hc := correct_depth k
  have he := erase_depth k
  have hu : depth (uniform k) = 1 := rfl
  simp only [prepare, depth, List.length_append] at ⊢
  change depth (placeRows k (rowProgram k)) + (depth (correct k) + depth (erase k)) ≤ _
  rw [place_depth]
  simp only [rowProgram, depth, List.length_append] at *
  omega

/-- The only nonzero physical outputs are the coded site wires. -/
theorem prepare_sum (k : ℕ) :
    run (prepare k) (basis fun _ => false) =
      ∑ x : Seed k → Bool,
        (Slots.scale ^ Fintype.card (Seed k) * eighthRoot ^ power x (codedPhases k)) •
          tensor (basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
            (basis (fun _ : Work k => false)) := by
  have initial : relabel (rowLayout k)
       (tensor (basis (fun _ : Seed k ⊕ FactoryWork k => false))
         (basis (fun _ : DecoderWork k => false))) = basis (fun _ => false) := by
    rw [zero_tensor, relabel_basis]
    rfl
  rw [← initial, prepare, List.append_assoc, run_append, place_exact, rowProgram, run_append, run_append, run_append, uniform_exact, finish_exact, ← run_append]
  have port_sum (f : (Seed k → Bool) → Ket (Seed k ⊕ FactoryWork k)) :
      relabel (rowLayout k) (tensor (∑ x, f x) (basis (fun _ : DecoderWork k => false))) =
        ∑ x, relabel (rowLayout k) (tensor (f x) (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp only [relabel, tensor, Finset.sum_apply, Finset.sum_mul]
  rw [port_sum, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  have scalar (c : ℂ) (φ : Ket (Seed k ⊕ FactoryWork k)) :
      relabel (rowLayout k) (tensor (c • φ) (basis (fun _ : DecoderWork k => false))) =
        c • relabel (rowLayout k) (tensor φ (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp only [relabel, tensor, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc]
  rw [scalar, map_smul, linearRun_apply, word_placed, run_append, correct_basis, erase_basis]

/-- The local preparation makes the same normalized code resource as the
reference factory, up to a fixed phase independent of the site word. -/
theorem prepare_site_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (prepare (k+1)) (basis fun _ => false) =
      (eighthRoot ^ phaseConstant (codedPhasePolys (k+1)))⁻¹ •
        tensor (tensor (basis (fun _ : Seed (k+1) => false))
          (siteState (codedAmplitude k (Encoded.normalization k))))
          (basis (fun _ : Work (k+1) => false)) := by
  let c := eighthRoot ^ phaseConstant (codedPhasePolys (k+1))
  have c_ne : c ≠ 0 := by
    intro h
    have hn := coded_phase_constant_norm (k+1)
    change ‖c‖ = 1 at hn
    simp [h] at hn
  let old : Ket (Logical (k+1)) :=
    ∑ x : Seed (k+1) → Bool,
      (Slots.scale ^ Fintype.card (Seed (k+1)) * Encoded.reflectedPhase k x) •
      basis (ResourceEncoding.outputWord (A := Seed (k+1)) (controlledEncode (k+1) x))
  have phase_eq (x : Seed (k+1) → Bool) :
      phaseWeight (controlledPhaseRows (k+1)) x = Encoded.reflectedPhase k x :=
    controlledPhaseRows_exact (k+1) lo x
  have sum_exact : old = tensor (basis (fun _ : Seed (k+1) => false))
      (siteState (codedAmplitude k (Encoded.normalization k))) := by
    have h := (Encoded.prepare_basis_exact k (controlledPhaseRows (k+1)) phase_eq).symm.trans
      (Encoded.prepare_site_exact k (controlledPhaseRows (k+1)) phase_eq)
    funext w
    have he := congrFun h (Sum.elim w (fun _ => false))
    simpa [cleanInput, old, Function.comp_def] using he
  rw [prepare_sum, ← sum_exact]
  funext w
  simp only [old, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have h : c * eighthRoot ^ power x (codedPhases (k+1)) = Encoded.reflectedPhase k x :=
    coded_phase_exact (k+1) lo x
  change _ = c⁻¹ * _
  rw [← h]
  field_simp

/-- A native inverse with the same scratch. The general circuit reversal
is enough to use the local factory before scheduling its specialized inverse. -/
def unprepare (k : ℕ) : Program (Register k) := Inverse.program (prepare k)

theorem unprepare_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : depth (unprepare k) ≤ 208 := by
  rw [unprepare, Inverse.depth_program]
  exact Nat.mul_le_mul_left 4 (prepare_depth k lo hi)

theorem unprepare_exact (k : ℕ) (ψ : Ket (Register k)) :
    run (unprepare k) (run (prepare k) ψ) = ψ := Inverse.cancel (prepare k) ψ

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement
