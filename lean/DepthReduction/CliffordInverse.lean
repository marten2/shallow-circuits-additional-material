module

public import DepthReduction.GeneralClifford
public import DepthReduction.CircuitInverse

/-! # Inverting a synthesized Clifford circuit

The synthesized Clifford has two linear permutations, two diagonal phase
layers, two Hadamard boundaries and a Pauli. Reverse the factors on their
original workspace. A linear permutation reuses its two writes in opposite
order and an inverse phase needs three S clocks between the original writes.
-/

@[expose] public section
namespace DepthReduction.Circuit

private theorem relabel_cleanInput {L M A B : Type*} [Fintype A] [Fintype B]
    (e : L ≃ M) (f : A ≃ B) (ψ : Ket L) :
    relabel (Equiv.sumCongr e f) (cleanInput ψ) = cleanInput (relabel e ψ) := by
  funext x
  have h : (∀ a, x (.inr (f a)) = false) ↔ ∀ b, x (.inr b) = false :=
    ⟨fun hz b => by simpa using hz (f.symm b), fun hz a => hz (f a)⟩
  change (if ∀ a, x (.inr (f a)) = false then _ else 0) =
    (if ∀ b, x (.inr b) = false then _ else 0)
  simp only [h]
  rfl

variable {W : Type*} [DecidableEq W]

private theorem append_depth (p q : Program W) : depth (p ++ q) = depth p + depth q :=
  List.length_append

private theorem reverseHadamards_cancel (l : Layer W)
    (h : ∀ g ∈ l.gates, ∃ i, g = .H i) (ψ : Ket W) :
    run [Inverse.reversed l] (run [l] ψ) = ψ := by
  have empty (b : Bool) : (Inverse.correctionLayer (Inverse.reversed l) b).gates = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro g hg
    obtain ⟨i,rfl⟩ := h g (List.mem_reverse.mp hg)
    rfl
  have cancel := Inverse.cancel_layer l ψ
  simpa only [Inverse.layer, run_cons, run_nil, empty, sweep_nil] using cancel

namespace LinearNetwork
open CoherentWrite Reversible

variable {A : Type*} [DecidableEq A] [Fintype A]

/-- The inverse permutation uses the same two write registers in opposite order. -/
noncomputable def uncompile (F : Map A) : Program (A ⊕ Work (rows F.symm) (rows F)) :=
  let e := Equiv.sumCongr (Equiv.refl A)
    (Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm (Scratch (rows F)) (Scratch (rows F.symm))))
  (compile F.symm).map (Layer.rename e.toEmbedding)

theorem uncompile_exact (F : Map A) (ψ : Ket A) :
    run (uncompile F) (cleanInput ψ) = cleanInput (ψ ∘ backward F.symm) := by
  let swap := Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm (Scratch (rows F)) (Scratch (rows F.symm)))
  have h (φ : Ket A) : relabel (Equiv.sumCongr (Equiv.refl A) swap) (cleanInput φ) = cleanInput φ :=
    relabel_cleanInput _ _ φ
  rw [uncompile]
  conv_lhs => arg 2; rw [← h ψ]
  rw [rename_run, exact_action, h]

theorem uncompile_cancel (F : Map A) (ψ : Ket A) :
    run (uncompile F) (run (compile F) (cleanInput ψ)) = cleanInput ψ := by
  rw [exact_action, uncompile_exact]
  apply congrArg cleanInput
  funext x
  change ψ (backward F (backward F.symm x)) = ψ x
  congr 1
  apply encode_inj
  simp [encode_backward]

theorem uncompile_depth (F : Map A) : depth (uncompile F) ≤ 17 := by
  simpa [uncompile, depth] using compile_depth F.symm

end LinearNetwork

namespace PhaseLayer
open Bank CoherentWrite

variable {A B : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

/-- Compute the parity coordinates, apply S cubed and erase the coordinates. -/
noncomputable def uncompileS (ps : B → Poly A) : Program (A ⊕ Work ps) :=
  let write := CoherentWrite.compile ps
  (write ++ parallel (List.replicate 3 (layer (fun _ => .S))) [] ++ write).map
    (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

private theorem uncompileS_exact (ps : B → Poly A) (ψ : Ket A) :
    run (uncompileS ps) (cleanInput ψ) =
      cleanInput (fun x => factor (fun _ => .S) (values ps x) ^ 3 * ψ x) := by
  rw [uncompileS, ← nested_input (A := B) (B := NativeBank.Work (polynomial ps controls)) ψ,
    rename_run, run_append, run_append, write_exact, logical_action, write_exact,
    ← nested_input (A := B) (B := NativeBank.Work (polynomial ps controls))
      (fun x => factor (fun _ => .S) (values ps x) ^ 3 * ψ x)]
  apply congrArg (relabel _)
  apply congrArg (cleanInput (A := NativeBank.Work (polynomial ps controls)))
  funext x
  let M := move (values ps) controls
  have ctrl (y : Bits (A ⊕ B)) : M y ∘ Sum.inl = y ∘ Sum.inl := rfl
  have targets (y : Bits (A ⊕ B)) (j : B) : M y (.inr j) =
      xor (y (.inr j)) (values ps (y ∘ Sum.inl) j) := by simp [M, move, controls]
  have twice : M (M x) = x := by
    funext i
    cases i with
    | inl a => rfl
    | inr b => simp [targets, ctrl]
  change run (List.replicate 3 (layer (fun _ => .S))) (fun y => cleanInput ψ (M y)) (M x) = _
  simp only [List.replicate_succ, List.replicate_zero, run_cons, run_nil, layer_action, twice]
  by_cases h : ∀ j, x (.inr j) = false
  · have e : M x ∘ Sum.inr = values ps (x ∘ Sum.inl) := by funext j; simp [targets, h, Function.comp_apply]
    simp [e, cleanInput, h, pow_succ, mul_assoc]
  · simp [cleanInput, h]

omit [DecidableEq B] in
private theorem phase_four (v : B → Bool) : factor (fun _ => .S) v ^ 4 = 1 := by
  rw [factor, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  cases v i <;> simp [Kind.factor, Kind.root, show (4 : ℕ) = 2*2 by decide]

theorem uncompileS_cancel (ps : B → Poly A) (ψ : Ket A) :
    run (uncompileS ps) (run (compile ps (fun _ => .S)) (cleanInput ψ)) = cleanInput ψ := by
  rw [exact_action, uncompileS_exact]
  apply congrArg cleanInput
  funext x
  rw [← mul_assoc, ← pow_succ, phase_four, one_mul]

theorem uncompileS_depth (ps : B → Poly A) (hd : ∀ j, degreeLE (ps j) 1) :
    depth (uncompileS ps) ≤ 17 := by
  have dep := CoherentWrite.depth_linear ps hd
  have pad := parallel_depth (List.replicate 3 (layer (A := A) (B := B) (fun _ => .S)))
    ([] : Program (NativeBank.Work (polynomial ps controls)))
  simp only [depth, List.length_replicate, List.length_nil, Nat.max_zero] at dep pad
  simp only [uncompileS, depth, List.length_append, List.length_map, pad]
  omega

end PhaseLayer

namespace ExteriorClifford
open LinearNetwork Bank

variable {A : Type*} [DecidableEq A] [Fintype A]

noncomputable def uncompile (p : Program A) : Program (A ⊕ Work p) :=
  let gs := p.flatMap Layer.gates
  onSharedDataReverse (LinearNetwork.uncompile (layerMap gs))
    (PhaseLayer.uncompileS (table (words gs)))

theorem uncompile_cancel (p : Program A) (ψ : Ket A) :
    run (uncompile p) (run (compile p) (cleanInput ψ)) = cleanInput ψ := by
  unfold uncompile compile
  exact onSharedDataReverse_cancel _ _ _ _ _ (LinearNetwork.exact_action _)
    (LinearNetwork.uncompile_cancel _) (PhaseLayer.uncompileS_cancel _) ψ

theorem uncompile_depth (p : Program A) : depth (uncompile p) ≤ 34 := by
  unfold uncompile
  rw [onSharedDataReverse_depth]
  exact Nat.add_le_add (PhaseLayer.uncompileS_depth _ (table_degree _)) (LinearNetwork.uncompile_depth _)

end ExteriorClifford

namespace NativePauli
open PauliRigidity

/-- Reverse the X and Z parts on the logical register. -/
def uncompile (a b : Bits n) : Program (Fin n) :=
  [gates .S b, gates .S b] ++ [Inverse.reversed (gates .H a)] ++
    [gates .S a, gates .S a] ++ [Inverse.reversed (gates .H a)]

private theorem z_cancel (a : Bits n) (ψ : Ket (Fin n)) :
    run [gates .S a, gates .S a] (run [gates .S a, gates .S a] ψ) = ψ := by
  have z (φ : Ket (Fin n)) : run [gates .S a, gates .S a] φ = pauli (fun _ => false) a φ := by
    simpa [program, gates, run_cons, run_nil] using exact_action (fun _ => false) a φ
  rw [z,z]
  funext x
  have e : shift (fun _ => false) x = x := by funext i; simp [shift]
  have w : weight a x * weight a x = 1 := by
    unfold weight
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    cases a i && x i <;> simp [Slots.phase]
  simp [pauli, e, ← mul_assoc, w]

private theorem gates_h (a : Bits n) (g : Gate (Fin n)) (h : g ∈ (gates .H a).gates) :
    ∃ i, g = .H i := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨i,rfl⟩

theorem uncompile_cancel (a b : Bits n) (ψ : Ket (Fin n)) :
    run (uncompile a b) (run (program a b) ψ) = ψ := by
  rw [show program a b =
    [gates .H a] ++ [gates .S a, gates .S a] ++ [gates .H a] ++ [gates .S b, gates .S b] from rfl]
  simp only [uncompile, run_append, z_cancel, reverseHadamards_cancel _ (gates_h a)]

theorem uncompile_depth (a b : Bits n) : depth (uncompile a b) = 6 := rfl

end NativePauli
end DepthReduction.Circuit

namespace DepthReduction.CliffordFactor
open Circuit

/-- Reverse the two Hadamard-free factors and their surrounding H clocks. -/
noncomputable def Factors.uncompile (F : Factors n) : Program (Fin n ⊕ F.Work) :=
  onSharedDataReverse
    (parallel [Inverse.reversed (hadamardLayer (fun _ => true))] [] ++ ExteriorClifford.uncompile (serial F.a))
    (ExteriorClifford.uncompile (serial F.b)) ++
  parallel [Inverse.reversed (hadamardLayer F.first)] []

private theorem layer_h (a : Fin n → Bool) (g : Gate (Fin n)) (h : g ∈ (hadamardLayer a).gates) :
    ∃ i, g = .H i := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨i,rfl⟩

private theorem factorA_allowed (F : Factors n) (l : Layer (Fin n)) (hl : l ∈ serial F.a)
    (g : Gate (Fin n)) (hg : g ∈ l.gates) : ExteriorClifford.allowed g := by
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp hl
  exact List.mem_singleton.mp hg ▸ F.aOK i h

theorem Factors.uncompile_cancel (F : Factors n) (ψ : Ket (Fin n)) :
    run F.uncompile (run F.compile (cleanInput ψ)) = cleanInput ψ := by
  let mid := hadamardLayer (fun _ : Fin n => true)
  let a := ExteriorClifford.compile (serial F.a)
  let b := ExteriorClifford.compile (serial F.b)
  let a' := ExteriorClifford.uncompile (serial F.a)
  let b' := ExteriorClifford.uncompile (serial F.b)
  let left := a ++ parallel [mid] []
  let reverseLeft := parallel [Inverse.reversed mid] [] ++ a'
  have leftAction (φ : Ket (Fin n)) :
      run left (cleanInput φ) = cleanInput (run [mid] (run (serial F.a) φ)) := by
    simp only [left, a, run_append]
    rw [ExteriorClifford.exact_action _ (factorA_allowed F), logical_action]
  have cancelLeft (φ : Ket (Fin n)) :
      run reverseLeft (run left (cleanInput φ)) = cleanInput φ := by
    simp only [reverseLeft, left, a, a', run_append]
    rw [ExteriorClifford.exact_action _ (factorA_allowed F), logical_action, logical_action,
      reverseHadamards_cancel _ (layer_h _)]
    rw [← ExteriorClifford.exact_action _ (factorA_allowed F), ExteriorClifford.uncompile_cancel]
  have cancel (φ : Ket (Fin n)) :
      run (onSharedDataReverse reverseLeft b') (run (onSharedData left b) (cleanInput φ)) = cleanInput φ :=
    onSharedDataReverse_cancel _ _ _ _ _ leftAction cancelLeft (ExteriorClifford.uncompile_cancel _) φ
  change run (onSharedDataReverse reverseLeft b' ++ parallel [Inverse.reversed (hadamardLayer F.first)] [])
    (run (parallel [hadamardLayer F.first] [] ++ onSharedData left b) (cleanInput ψ)) = _
  rw [run_append, run_append, logical_action, cancel, logical_action, reverseHadamards_cancel _ (layer_h _)]

set_option maxHeartbeats 800000 in
theorem Factors.uncompile_depth (F : Factors n) : depth F.uncompile ≤ 70 := by
  have ha := ExteriorClifford.uncompile_depth (serial F.a)
  have hb := ExteriorClifford.uncompile_depth (serial F.b)
  unfold Factors.uncompile
  rw [append_depth, onSharedDataReverse_depth, append_depth, parallel_depth, parallel_depth]
  change depth (ExteriorClifford.uncompile (serial F.b)) +
    (max 1 0 + depth (ExteriorClifford.uncompile (serial F.a))) + max 1 0 ≤ _
  omega

end DepthReduction.CliffordFactor

namespace DepthReduction.Circuit.GeneralClifford
open CliffordFactor

/-- Two inverse phase-and-linear factors, two Hadamards, and a Pauli. -/
def inverseDepthBound : ℕ := 76

noncomputable def uncompile (p : Program (Fin n)) (hp : IsClifford p) : Program (Fin n ⊕ Work p hp) :=
  let s := synthesize p hp
  s.factors.uncompile ++ parallel (NativePauli.uncompile s.x s.z) []

theorem uncompile_cancel (p : Program (Fin n)) (hp : IsClifford p) (ψ : Ket (Fin n)) :
    run (uncompile p hp) (run (compile p hp) (cleanInput ψ)) = cleanInput ψ := by
  rw [uncompile, compile, run_append, run_append, logical_action, Factors.uncompile_cancel,
    logical_action, NativePauli.uncompile_cancel]

set_option maxHeartbeats 800000 in
theorem uncompile_depth (p : Program (Fin n)) (hp : IsClifford p) :
    depth (uncompile p hp) ≤ inverseDepthBound := by
  have hf := (synthesize p hp).factors.uncompile_depth
  unfold uncompile
  rw [append_depth, parallel_depth, NativePauli.uncompile_depth]
  exact Nat.add_le_add hf (le_refl 6)

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Invert the compiled Clifford on the original wires, reusing its workspace. -/
noncomputable def uncompileW (p : Program W) (hp : IsClifford p) : Program (W ⊕ WorkW p hp) :=
  let e := Equiv.sumCongr (Fintype.equivFin W).symm (Equiv.refl (WorkW p hp))
  (uncompile (numbered p) (numbered_clifford hp)).map (Layer.rename e.toEmbedding)

theorem uncompileW_cancel (p : Program W) (hp : IsClifford p) (ψ : Ket W) :
    run (uncompileW p hp) (run (compileW p hp) (cleanInput ψ)) = cleanInput ψ := by
  let f := Fintype.equivFin W
  let e := Equiv.sumCongr f.symm (Equiv.refl (WorkW p hp))
  have input : relabel e (cleanInput (relabel f ψ)) = cleanInput ψ := by
    rw [show e = Equiv.sumCongr f.symm (Equiv.refl (WorkW p hp)) from rfl, relabel_cleanInput]
    congr 1
    funext x
    simp [relabel, Function.comp_def]
  rw [compileW, uncompileW, ← input, rename_run, rename_run, uncompile_cancel]

theorem uncompileW_depth (p : Program W) (hp : IsClifford p) :
    depth (uncompileW p hp) ≤ inverseDepthBound := by
  simpa [uncompileW, depth] using uncompile_depth (numbered p) (numbered_clifford hp)

end DepthReduction.Circuit.GeneralClifford
