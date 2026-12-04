module

public import DepthReduction.Efficient.SmallPaperDecoder
public import DepthReduction.Efficient.SmallPaperPlacement
public import DepthReduction.Efficient.SmallFactoryClock
public import DepthReduction.Efficient.CubicStage
public import DepthReduction.NativePauli
public import DepthReduction.SignedCube

/-! # Physical small-arity paper factory -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.SmallPaper

open Circuit NativeBank Schedule Schedule.Rows GeneralClifford
open Pairing.PreparationUndo
open Efficient.CubicStage (map_clifford clifford_append clifford_parallel)

noncomputable section

variable {k : ℕ}

abbrev Work (c : Coordinates k) := Decoder.Work k ⊕ Scratch c
abbrev Logical (k : ℕ) := Seed k ⊕ Site k
abbrev Register (c : Coordinates k) := Logical k ⊕ Work c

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
def rowLayout (c : Coordinates k) : ((Seed k ⊕ FactoryWork c) ⊕ Decoder.Work k) ≃ Register c :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) (layout c).symm).trans
    (Equiv.sumAssoc _ _ _).symm) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)))

def placeRows (c : Coordinates k) (p : Program (Seed k ⊕ FactoryWork c)) : Program (Register c) :=
  (parallel p ([] : Program (Decoder.Work k))).map (Layer.rename (rowLayout c).toEmbedding)

theorem place_depth (c : Coordinates k) (p : Program (Seed k ⊕ FactoryWork c)) :
    depth (placeRows c p) = depth p := by
  simp only [placeRows, depth, List.length_map]
  change depth (parallel p ([] : Program (Decoder.Work k))) = depth p
  rw [parallel_depth, show depth ([] : Program (Decoder.Work k)) = 0 from rfl, Nat.max_zero]

theorem place_exact (c : Coordinates k) (p : Program (Seed k ⊕ FactoryWork c)) (ψ : Ket (Seed k ⊕ FactoryWork c)) :
    run (placeRows c p) (relabel (rowLayout c) (tensor ψ (basis (fun _ : Decoder.Work k => false)))) =
      relabel (rowLayout c) (tensor (run p ψ) (basis (fun _ : Decoder.Work k => false))) := by
  rw [placeRows, rename_run, parallel_run, run_nil]

theorem word_placed (c : Coordinates k) (x : Seed k → Bool) :
    relabel (rowLayout c)
      (tensor (basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x (phaseForests c) (writeForests c)))))
        (basis (fun _ : Decoder.Work k => false))) =
      tensor (basis (Sum.elim x (unbiased c x))) (basis (fun _ : Work c => false)) := by
  rw [← tensor_basis, ← tensor_basis, relabel_basis]
  congr 1
  funext w
  rcases w with (i|i)|(d|a)
  · rfl
  · exact congrFun (write_word c x) (Sum.inl i)
  · rfl
  · exact congrFun (write_word c x) (Sum.inr a)

/-- One exterior Hadamard clock supplies the uniform seed to the row factory. -/
def uniform (c : Coordinates k) : Program (Seed k ⊕ FactoryWork c) :=
  parallel [SignedCube.uniformLayer] []

private theorem uniform_exact (c : Coordinates k) :
    run (uniform c) (basis (fun _ : Seed k ⊕ FactoryWork c => false)) =
      cleanInput (fun _ => Slots.scale ^ Fintype.card (Seed k)) := by
  rw [← zero_tensor, uniform, parallel_run, run_nil, ← clean_tensor]
  congr 1
  funext x
  exact SignedCube.uniform_action x

/-- The four X clocks correct the constant terms of all encoded rows. -/
def toggleSite (c : Coordinates k) : Program (Site k) :=
  let e := Fintype.equivFin (Site k)
  ((NativePauli.program (columnBias c ∘ e.symm) (fun _ => false)).take 4).map
    (Layer.rename e.symm.toEmbedding)

private theorem toggle_depth (c : Coordinates k) : depth (toggleSite c) = 4 := by
  unfold toggleSite
  simp only [depth, List.length_map, List.length_take]
  rfl

private theorem toggle_basis (c : Coordinates k) (v : Site k → Bool) :
    run (toggleSite c) (basis v) = basis (fun i => xor (v i) (columnBias c i)) := by
  let e := Fintype.equivFin (Site k)
  let a := columnBias c ∘ e.symm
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
  change xor (v (e.symm (e i))) (columnBias c (e.symm (e i))) = _
  rw [Equiv.symm_apply_apply]

def correct (c : Coordinates k) : Program (Register c) :=
  parallel (parallel ([] : Program (Seed k)) (toggleSite c)) ([] : Program (Work c))

theorem correct_depth (c : Coordinates k) : depth (correct c) ≤ 4 := by
  rw [correct, parallel_depth, parallel_depth, toggle_depth]
  simp [depth]

theorem correct_basis (c : Coordinates k) (x : Seed k → Bool) :
    run (correct c) (tensor (basis (Sum.elim x (unbiased c x))) (basis (fun _ : Work c => false))) =
      tensor (basis (Sum.elim x (encode c x))) (basis (fun _ : Work c => false)) := by
  rw [tensor_basis x (unbiased c x), tensor_basis x (encode c x),
    correct, parallel_run, parallel_run, run_nil, run_nil, toggle_basis]
  have h : (fun i => xor (unbiased c x i) (columnBias c i)) = encode c x := by
    funext i
    rw [Bool.xor_comm]
    exact (ofPoly_value x (writeRows c i)).trans (write_rows_exact c x i)
  rw [h]

def erase (c : Coordinates k) : Program (Register c) :=
  (parallel (Decoder.compile k) ([] : Program (Scratch c))).map
    (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

theorem erase_depth (c : Coordinates k) : depth (erase c) ≤ 5 := by
  simp only [erase, depth, List.length_map]
  change depth (parallel (Decoder.compile k) ([] : Program (Scratch c))) ≤ _
  rw [parallel_depth, Decoder.compile_depth]
  simp [depth]

theorem erase_basis (c : Coordinates k) (x : Seed k → Bool) :
    run (erase c) (tensor (basis (Sum.elim x (encode c x))) (basis (fun _ : Work c => false))) =
      tensor (basis (ResourceEncoding.outputWord (A := Seed k) (encode c x)))
        (basis (fun _ : Work c => false)) := by
  let E := Equiv.sumAssoc (Logical k) (Decoder.Work k) (Scratch c)
  have shuffle (ψ : Ket (Logical k)) :
      relabel E (tensor (cleanInput (A := Decoder.Work k) ψ) (basis (fun _ : Scratch c => false))) =
        tensor ψ (basis (fun _ : Work c => false)) := by
    rw [clean_tensor, ← zero_tensor]
    funext w
    change (ψ (w ∘ Sum.inl) * basis (fun _ : Decoder.Work k => false) (w ∘ Sum.inr ∘ Sum.inl)) *
      basis (fun _ : Scratch c => false) (w ∘ Sum.inr ∘ Sum.inr) =
      ψ (w ∘ Sum.inl) * (basis (fun _ : Decoder.Work k => false) (w ∘ Sum.inr ∘ Sum.inl) *
        basis (fun _ : Scratch c => false) (w ∘ Sum.inr ∘ Sum.inr))
    exact mul_assoc _ _ _
  rw [erase, ← shuffle, rename_run, parallel_run, run_nil, Decoder.erase_basis c, shuffle]

private theorem place_append (c : Coordinates k) (p q : Program (Seed k ⊕ FactoryWork c)) :
    placeRows c (p ++ q) = placeRows c p ++ placeRows c q := by
  have h (u : Program (Seed k ⊕ FactoryWork c)) :
      parallel u ([] : Program (Decoder.Work k)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [placeRows, h, List.map_append]

/-- All T clocks are in this prefix. The uniform seed and its copies share
clocks with the repetition state of the private trees. -/
def phasePrefix (c : Coordinates k) : Program (Register c) :=
  placeRows c (SmallClock.leadingWithAt 7 SignedCube.uniformLayer (phaseForests c) (writeForests c))

/-- The tail returns all private work to zero by Clifford operations. -/
def exterior (c : Coordinates k) : Program (Register c) :=
  placeRows c (SmallClock.finishAt 7 (phaseForests c) (writeForests c)) ++ correct c ++ erase c

def prepare (c : Coordinates k) : Program (Register c) := phasePrefix c ++ exterior c

def unprepare (c : Coordinates k) : Program (Register c) := reverse (prepare c)

theorem prefix_depth (c : Coordinates k) (hk : k ≤ 1) : depth (phasePrefix c) ≤ 24 := by
  rw [phasePrefix, place_depth]
  exact SmallClock.leading_three_depth _ _ _ (height_three c hk)

theorem exterior_depth (c : Coordinates k) (hk : k ≤ 1) : depth (exterior c) ≤ 15 := by
  have hf := SmallClock.finish_three_depth _ _ (height_three c hk)
  have hc := correct_depth c
  have he := erase_depth c
  have len_add (p q : Program (Register c)) : depth (p ++ q) = depth p + depth q := List.length_append
  simp only [exterior, len_add, place_depth]
  omega

set_option maxHeartbeats 1000000 in
private theorem prepare_sum (c : Coordinates k) :
    run (prepare c) (basis fun _ => false) =
      ∑ x : Seed k → Bool,
        (Slots.scale ^ Fintype.card (Seed k) * Slots.phase (signBit c x)) •
          tensor (basis (ResourceEncoding.outputWord (A := Seed k) (encode c x)))
            (basis (fun _ : Work c => false)) := by
  have initial : relabel (rowLayout c)
       (tensor (basis (fun _ : Seed k ⊕ FactoryWork c => false))
         (basis (fun _ : Decoder.Work k => false))) = basis (fun _ => false) := by
    rw [zero_tensor, relabel_basis]
    rfl
  have split : prepare c = placeRows c (SmallClock.leadingWithAt 7 SignedCube.uniformLayer
      (phaseForests c) (writeForests c) ++ SmallClock.finishAt 7 (phaseForests c) (writeForests c)) ++
      (correct c ++ erase c) := by
    simp only [prepare, phasePrefix, exterior, place_append, List.append_assoc]
  rw [← initial, split, run_append, place_exact]
  let start := basis (fun _ : Seed k ⊕ FactoryWork c => false)
  have internal : run (SmallClock.leadingWithAt 7 SignedCube.uniformLayer
      (phaseForests c) (writeForests c) ++ SmallClock.finishAt 7 (phaseForests c) (writeForests c)) start =
      run (finish (phaseForests c) (writeForests c))
        (run (Rows.leading (phaseForests c) (writeForests c)) (run (uniform c) start)) := by
    rw [run_append, SmallClock.run_finishAt_same, SeedClock.leading_with_run, uniform]
  rw [internal, uniform_exact, finish_exact]
  have port_sum (f : (Seed k → Bool) → Ket (Seed k ⊕ FactoryWork c)) :
      relabel (rowLayout c) (tensor (∑ x, f x) (basis (fun _ : Decoder.Work k => false))) =
        ∑ x, relabel (rowLayout c) (tensor (f x) (basis (fun _ : Decoder.Work k => false))) := by
    funext w
    simp only [relabel, tensor, Finset.sum_apply, Finset.sum_mul]
  rw [port_sum, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  have scalar (z : ℂ) (φ : Ket (Seed k ⊕ FactoryWork c)) :
      relabel (rowLayout c) (tensor (z • φ) (basis (fun _ : Decoder.Work k => false))) =
        z • relabel (rowLayout c) (tensor φ (basis (fun _ : Decoder.Work k => false))) := by
    funext w
    simp only [relabel, tensor, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc]
  rw [scalar, map_smul, linearRun_apply, word_placed, run_append, correct_basis, erase_basis, phase_weight]

theorem prepare_exact (c : Coordinates k) :
    run (prepare c) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed k => false)) (Catalyst.SignResource.state k))
        (basis (fun _ : Work c => false)) := by
  rw [prepare_sum, state_sum c]
  have pure (x : Seed k → Bool) : basis (ResourceEncoding.outputWord (A := Seed k) (encode c x)) =
      tensor (basis (fun _ : Seed k => false)) (basis (encode c x)) :=
    tensor_basis _ _
  simp_rw [pure]
  funext w
  simp only [tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem unprepare_exact (c : Coordinates k) :
    run (unprepare c) (run (prepare c) (basis fun _ => false)) = basis (fun _ => false) := by
  let res := tensor (tensor (basis (fun _ : Seed k => false)) (Catalyst.SignResource.state k))
    (basis (fun _ : Work c => false))
  have conj : conjKet res = res := by simp [res, conjKet_tensor, paper_real]
  have h : run (prepare c) (basis fun _ => false) = conjKet res := by
    rw [conj]
    exact prepare_exact c
  rw [prepare_exact, unprepare]
  change run (reverse (prepare c)) res = _
  rw [reverse_of_conj _ _ _ h, conjKet_basis]

private theorem reflection_clifford {W : Type} [DecidableEq W] {p : Program W}
    (h : reflectionProgram p) : IsClifford p := by
  intro l hl g hg i e
  subst g
  exact h l hl _ hg

private theorem nil_clifford {W : Type} [DecidableEq W] : IsClifford ([] : Program W) := by
  simp [IsClifford]

private theorem toggle_clifford (c : Coordinates k) : IsClifford (toggleSite c) := by
  have pauli (n : ℕ) (a b : Fin n → Bool) : IsClifford (NativePauli.program a b) := by
    have kind (s : NativePauli.Kind) (x : Fin n → Bool) :
        ∀ g ∈ (NativePauli.gates s x).gates, ∀ i, g ≠ .T i := by
      intro g hg i
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
      cases s <;> simp [NativePauli.Kind.gate]
    intro l hl
    simp only [NativePauli.program, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> exact kind _ _
  unfold toggleSite
  apply map_clifford
  intro l hl
  exact pauli _ _ _ l (List.mem_of_mem_take hl)

theorem exterior_clifford (c : Coordinates k) (hk : k ≤ 1) : IsClifford (exterior c) := by
  have refl : reflectionProgram (SmallClock.finishAt 7 (phaseForests c) (writeForests c)) := by
    exact SmallClock.finishAt_reflection 3 _ _ (height_three c hk)
  have a : IsClifford (placeRows c (SmallClock.finishAt 7 (phaseForests c) (writeForests c))) :=
    map_clifford _ (clifford_parallel _ _ (reflection_clifford refl) nil_clifford)
  have b : IsClifford (correct c) :=
    clifford_parallel _ _ (clifford_parallel _ _ nil_clifford (toggle_clifford c)) nil_clifford
  have d : IsClifford (erase c) := by
    apply reflection_clifford
    unfold erase
    exact reflection_rename _ (reflection_parallel (Decoder.compile_reflection k) reflection_nil)
  exact clifford_append (clifford_append a b) d

theorem unprepare_split (c : Coordinates k) :
    unprepare c = reverse (exterior c) ++ reverse (phasePrefix c) := by
  simp [unprepare, prepare, reverse]

theorem reverse_exterior_clifford (c : Coordinates k) (hk : k ≤ 1) :
    IsClifford (reverse (exterior c)) := by
  intro l hl g hg i
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  exact exterior_clifford c hk r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

end
end DepthReduction.Efficient.Factory.SmallPaper
