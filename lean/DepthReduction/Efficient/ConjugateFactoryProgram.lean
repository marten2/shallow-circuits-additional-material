module

public import DepthReduction.Efficient.FastRowFactory
public import DepthReduction.Efficient.FactorySeedClock
public import DepthReduction.Efficient.ConjugateRowLayout

/-! # The native row factory with a supplied phase polynomial -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases

open Circuit NativeBank CodeSeed

noncomputable section

local instance phaseVariantSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance phaseVariantSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

abbrev WorkFor (k : ℕ) (ps : Polys (Seed k)) := DecoderWork k ⊕ Scratch k ps
abbrev RegisterFor (k : ℕ) (ps : Polys (Seed k)) := CodedPlacement.Logical k ⊕ WorkFor k ps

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
def rowLayout (k : ℕ) (ps : Polys (Seed k)) : ((Seed k ⊕ FactoryWorkFor k ps) ⊕ DecoderWork k) ≃ RegisterFor k ps :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) (layout k ps).symm).trans
    (Equiv.sumAssoc _ _ _).symm) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)))

def placeRows (k : ℕ) (ps : Polys (Seed k)) (p : Program (Seed k ⊕ FactoryWorkFor k ps)) : Program (RegisterFor k ps) :=
  (parallel p ([] : Program (DecoderWork k))).map (Layer.rename (rowLayout k ps).toEmbedding)

theorem place_depth (k : ℕ) (ps : Polys (Seed k)) (p : Program (Seed k ⊕ FactoryWorkFor k ps)) :
    depth (placeRows k ps p) = depth p := by
  simp only [placeRows, depth, List.length_map]
  change depth (parallel p ([] : Program (DecoderWork k))) = depth p
  rw [parallel_depth, show depth ([] : Program (DecoderWork k)) = 0 from rfl, Nat.max_zero]

theorem place_exact (k : ℕ) (ps : Polys (Seed k)) (p : Program (Seed k ⊕ FactoryWorkFor k ps)) (ψ : Ket (Seed k ⊕ FactoryWorkFor k ps)) :
    run (placeRows k ps p) (relabel (rowLayout k ps) (tensor ψ (basis (fun _ : DecoderWork k => false)))) =
      relabel (rowLayout k ps) (tensor (run p ψ) (basis (fun _ : DecoderWork k => false))) := by
  rw [placeRows, rename_run, parallel_run, run_nil]

theorem word_placed (k : ℕ) (ps : Polys (Seed k)) (x : Seed k → Bool) :
    relabel (rowLayout k ps)
      (tensor (basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x ps (codedWrites k)))))
        (basis (fun _ : DecoderWork k => false))) =
      tensor (basis (Sum.elim x (unbiased k x))) (basis (fun _ : WorkFor k ps => false)) := by
  rw [← tensor_basis, ← tensor_basis, relabel_basis]
  congr 1
  funext w
  rcases w with (i|i)|(d|a)
  · rfl
  · exact congrFun (write_word k ps x) (Sum.inl i)
  · rfl
  · exact congrFun (write_word k ps x) (Sum.inr a)

/-- One exterior Hadamard clock supplies the uniform seed to the row factory. -/
def uniform (k : ℕ) (ps : Polys (Seed k)) : Program (Seed k ⊕ FactoryWorkFor k ps) :=
  parallel [SignedCube.uniformLayer] []

private theorem uniform_exact (k : ℕ) (ps : Polys (Seed k)) :
    run (uniform k ps) (basis (fun _ : Seed k ⊕ FactoryWorkFor k ps => false)) =
      cleanInput (fun _ => Slots.scale ^ Fintype.card (Seed k)) := by
  rw [← zero_tensor, uniform, parallel_run, run_nil, ← clean_tensor]
  congr 1
  funext x
  exact SignedCube.uniform_action x

def correct (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  parallel (parallel ([] : Program (Seed k)) (toggleSite k)) ([] : Program (WorkFor k ps))

theorem correct_depth (k : ℕ) (ps : Polys (Seed k)) : depth (correct k ps) ≤ 4 := by
  have ht : depth (toggleSite k) = 4 := rfl
  rw [correct, parallel_depth, parallel_depth, ht]
  simp [depth]

theorem correct_basis (k : ℕ) (ps : Polys (Seed k)) (x : Seed k → Bool) :
    run (correct k ps) (tensor (basis (Sum.elim x (unbiased k x))) (basis (fun _ : WorkFor k ps => false))) =
      tensor (basis (Sum.elim x (controlledEncode k x))) (basis (fun _ : WorkFor k ps => false)) := by
  rw [tensor_basis x (unbiased k x), tensor_basis x (controlledEncode k x),
    correct, parallel_run, parallel_run, run_nil, run_nil, CodedPlacement.toggle_basis]
  have h : (fun i => xor (unbiased k x i) (columnBias k i)) = controlledEncode k x := by
    funext i
    rw [Bool.xor_comm]
    exact coded_write_exact k x i
  rw [h]

def erase (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  (parallel (FastDecoder.compile k) ([] : Program (Scratch k ps))).map
    (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

theorem erase_depth (k : ℕ) (ps : Polys (Seed k)) : depth (erase k ps) ≤ 5 := by
  simp only [erase, depth, List.length_map]
  change depth (parallel (FastDecoder.compile k) ([] : Program (Scratch k ps))) ≤ _
  rw [parallel_depth, FastDecoder.compile_depth]
  simp [depth]

theorem erase_basis (k : ℕ) (ps : Polys (Seed k)) (x : Seed k → Bool) :
    run (erase k ps) (tensor (basis (Sum.elim x (controlledEncode k x))) (basis (fun _ : WorkFor k ps => false))) =
      tensor (basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
        (basis (fun _ : WorkFor k ps => false)) := by
  let E := Equiv.sumAssoc (CodedPlacement.Logical k) (DecoderWork k) (Scratch k ps)
  have shuffle (ψ : Ket (CodedPlacement.Logical k)) :
      relabel E (tensor (cleanInput (A := DecoderWork k) ψ) (basis (fun _ : Scratch k ps => false))) =
        tensor ψ (basis (fun _ : WorkFor k ps => false)) := by
    rw [clean_tensor, ← zero_tensor]
    funext w
    change (ψ (w ∘ Sum.inl) * basis (fun _ : DecoderWork k => false) (w ∘ Sum.inr ∘ Sum.inl)) *
      basis (fun _ : Scratch k ps => false) (w ∘ Sum.inr ∘ Sum.inr) =
      ψ (w ∘ Sum.inl) * (basis (fun _ : DecoderWork k => false) (w ∘ Sum.inr ∘ Sum.inl) *
        basis (fun _ : Scratch k ps => false) (w ∘ Sum.inr ∘ Sum.inr))
    exact mul_assoc _ _ _
  rw [erase, ← shuffle, rename_run, parallel_run, run_nil, FastDecoder.erase_basis, shuffle]

def rowProgram (k : ℕ) (ps : Polys (Seed k)) : Program (Seed k ⊕ FactoryWorkFor k ps) :=
  SeedClock.leadingWith SignedCube.uniformLayer ps (codedWrites k) ++ finish ps (codedWrites k)

theorem rowProgram_run (k : ℕ) (ps : Polys (Seed k)) (ψ : Ket (Seed k ⊕ FactoryWorkFor k ps)) :
    run (rowProgram k ps) ψ =
      run (finish ps (codedWrites k)) (run (Rows.leading ps (codedWrites k)) (run (uniform k ps) ψ)) := by
  simp only [rowProgram, run_append, SeedClock.leading_with_run, uniform]

def prepare (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  placeRows k ps (rowProgram k ps) ++ correct k ps ++ erase k ps

/-- The only nonzero physical outputs are the coded site wires. -/
theorem prepare_sum (k : ℕ) (ps : Polys (Seed k)) :
    run (prepare k ps) (basis fun _ => false) =
      ∑ x : Seed k → Bool,
        (Slots.scale ^ Fintype.card (Seed k) * eighthRoot ^ power x ps) •
          tensor (basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
            (basis (fun _ : WorkFor k ps => false)) := by
  have initial : relabel (rowLayout k ps)
       (tensor (basis (fun _ : Seed k ⊕ FactoryWorkFor k ps => false))
         (basis (fun _ : DecoderWork k => false))) = basis (fun _ => false) := by
    rw [zero_tensor, relabel_basis]
    rfl
  rw [← initial, prepare, List.append_assoc, run_append, place_exact, rowProgram_run, uniform_exact, finish_exact]
  have port_sum (f : (Seed k → Bool) → Ket (Seed k ⊕ FactoryWorkFor k ps)) :
      relabel (rowLayout k ps) (tensor (∑ x, f x) (basis (fun _ : DecoderWork k => false))) =
        ∑ x, relabel (rowLayout k ps) (tensor (f x) (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp only [relabel, tensor, Finset.sum_apply, Finset.sum_mul]
  rw [port_sum, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  have scalar (c : ℂ) (φ : Ket (Seed k ⊕ FactoryWorkFor k ps)) :
      relabel (rowLayout k ps) (tensor (c • φ) (basis (fun _ : DecoderWork k => false))) =
        c • relabel (rowLayout k ps) (tensor φ (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp only [relabel, tensor, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc]
  rw [scalar, map_smul, linearRun_apply, word_placed, run_append, correct_basis, erase_basis]

private theorem place_append (k : ℕ) (ps : Polys (Seed k)) (p q : Program (Seed k ⊕ FactoryWorkFor k ps)) :
    placeRows k ps (p ++ q) = placeRows k ps p ++ placeRows k ps q := by
  have h (u : Program (Seed k ⊕ FactoryWorkFor k ps)) :
      parallel u ([] : Program (DecoderWork k)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [placeRows, h, List.map_append]

def phasePrefix (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  placeRows k ps (SeedClock.leadingWith SignedCube.uniformLayer ps (codedWrites k))

def exterior (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  placeRows k ps (finish ps (codedWrites k)) ++ correct k ps ++ erase k ps

theorem prepare_split (k : ℕ) (ps : Polys (Seed k)) :
    prepare k ps = phasePrefix k ps ++ exterior k ps := by
  simp only [prepare, phasePrefix, exterior, rowProgram, place_append, List.append_assoc]

theorem prefix_depth (k : ℕ) (ps : Polys (Seed k))
    (h : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 5) : depth (phasePrefix k ps) ≤ 36 := by
  rw [phasePrefix, place_depth]
  exact SeedClock.leading_with_depth _ _ _ h

theorem exterior_depth (k : ℕ) (ps : Polys (Seed k))
    (h : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 5) : depth (exterior k ps) ≤ 15 := by
  have hf := finish_depth _ _ h
  have hc := correct_depth k ps
  have he := erase_depth k ps
  simp only [exterior, depth, List.length_append] at ⊢
  change depth (placeRows k ps (finish ps (codedWrites k))) + (depth (correct k ps) + depth (erase k ps)) ≤ _
  rw [place_depth]
  omega

def logical (k : ℕ) (ps : Polys (Seed k)) : Ket (CodedPlacement.Logical k) :=
  ∑ x : Seed k → Bool,
    (Slots.scale ^ Fintype.card (Seed k) * eighthRoot ^ power x ps) •
      basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x))

theorem prepare_logical (k : ℕ) (ps : Polys (Seed k)) :
    run (prepare k ps) (basis fun _ => false) =
      tensor (logical k ps) (basis (fun _ : WorkFor k ps => false)) := by
  rw [prepare_sum]
  funext w
  simp only [logical, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases
