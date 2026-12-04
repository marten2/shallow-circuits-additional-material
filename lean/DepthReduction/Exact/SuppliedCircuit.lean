module

public import DepthReduction.Exact.RadixColumn

/-! # Placing the radix column on a logical register and a supplied resource -/

@[expose] public section

namespace DepthReduction.Exact.RadixColumn

open Circuit

noncomputable section

set_option synthInstance.maxSize 512

abbrev Resource {b : ℕ} (w : ColumnWork b) :=
  WeightFlagBank.Physical w ⊕ WeightFlagBank.DecodeScratch (table (b := b))

def layout {b : ℕ} (w : ColumnWork b) : StateWire b ⊕ Resource w ≃ Physical w :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (
    (Equiv.sumAssoc _ _ _).symm.trans (
      (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)))))

def resource {b : ℕ} (w : ColumnWork b) : Ket (Resource w) := fun v =>
  prepared w (fun _ => false) (fun _ => 1)
    (Sum.elim (Sum.elim (v ∘ Sum.inl) (fun _ => false)) (v ∘ Sum.inr))

theorem input_tensor {b : ℕ} (w : ColumnWork b) (ψ : Ket (StateWire b)) :
    input w false ψ = relabel (layout w) (tensor ψ (resource w)) := by
  funext v
  have data : ((v ∘ layout w) ∘ Sum.inl) =
      Sum.elim (v ∘ Sum.inl) (fun i => v (.inr (.inl (.inr i)))) := by
    funext i
    cases i <;> rfl
  unfold relabel tensor
  rw [data]
  simp only [input, Bool.false_eq_true, ite_false, resource, prepared,
    cleanInput, WeightFlagBank.extended, WeightFlagBank.packed, restrict, Function.comp_def]
  simp [layout, mul_ite, ite_mul]
  by_cases h : ∀ a : WeightFlagBank.DecodeScratch (table (b := b)), v (.inr (.inr a)) = false <;>
    by_cases hh : (fun i => v (.inr (.inl (.inl (.inl i))))) = (fun _ => false) <;> simp only [h, hh, ite_true, ite_false, zero_mul]

theorem tensorize {b : ℕ} (w : ColumnWork b) (p : Program (Physical w))
    (h : ∀ ψ, run p (input w false ψ) = input w false (result ψ)) :
    ∃ q : Program (StateWire b ⊕ Resource w), depth q = depth p ∧
      ∀ ψ, run q (tensor ψ (resource w)) = tensor (result ψ) (resource w) := by
  let e := layout w
  refine ⟨p.map (Layer.rename e.symm.toEmbedding), by simp [depth], fun ψ => ?_⟩
  have cancel (φ : Ket (StateWire b ⊕ Resource w)) : relabel e.symm (relabel e φ) = φ := by
    funext x
    apply congrArg φ
    funext j
    simp [Function.comp_def]
  rw [← cancel (tensor ψ (resource w)), rename_run, ← input_tensor, h, input_tensor, cancel]

/-- Expose the column as an exact operation on arbitrary logical kets
tensored with a fixed, reusable resource state. -/
theorem tensor_circuit (b : ℕ) :
    ∃ (w : ColumnWork b) (p : Program (StateWire b ⊕ Resource w)),
      depth p ≤ 30 * Manuscript.depthBound + 119 ∧
      ∀ ψ, run p (tensor ψ (resource w)) = tensor (result ψ) (resource w) := by
  obtain ⟨w, p, d, h⟩ := circuit b
  obtain ⟨q, d', h'⟩ := tensorize w p h
  exact ⟨w, q, d'.le.trans d, h'⟩

theorem tensor_circuit_polynomial :
    ∃ C E : ℕ, ∀ b,
      ∃ (w : ColumnWork b) (p : Program (StateWire b ⊕ Resource w)),
        depth p ≤ 30 * Manuscript.depthBound + 119 ∧
        Fintype.card (Resource w) ≤ C * (2^b+4)^E ∧
        ∀ ψ, run p (tensor ψ (resource w)) = tensor (result ψ) (resource w) := by
  obtain ⟨C, E, h⟩ := circuit_polynomial
  refine ⟨C,E,fun b => ?_⟩
  obtain ⟨w,p,dep,width,act⟩ := h b
  obtain ⟨q,d,eq⟩ := tensorize w p act
  have c := Fintype.card_congr (layout w)
  rw [Fintype.card_sum] at c
  exact ⟨w,q,d.le.trans dep,(Nat.le_add_left _ _).trans (c.le.trans width),eq⟩

end
end DepthReduction.Exact.RadixColumn

namespace DepthReduction.Exact.RadixNode
set_option synthInstance.maxSize 512

open Circuit

noncomputable section

/-- Extend an operation with a read-only spectator while retaining its separate resource. -/
theorem with_spectator {I J A : Type} [DecidableEq I] [DecidableEq J] [DecidableEq A]
    [Fintype J] (p : Program (I ⊕ A)) (f : (I → Bool) → (I → Bool)) (ρ : Ket A)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ f) ρ) :
    ∃ q : Program ((I ⊕ J) ⊕ A), depth q = depth p ∧
      ∀ ψ, run q (tensor ψ ρ) =
        tensor (fun v => ψ (Sum.elim (f (v ∘ Sum.inl)) (v ∘ Sum.inr))) ρ := by
  let e := (Equiv.sumAssoc I A J).trans
    ((Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm A J)).trans (Equiv.sumAssoc I J A).symm)
  refine ⟨(parallel p ([] : Program J)).map (Layer.rename e.toEmbedding), ?_, fun ψ => ?_⟩
  · change (List.map _ _).length = _
    rw [List.length_map]
    exact (parallel_depth p ([] : Program J)).trans (max_zero _)
  let χ := relabel e.symm (tensor ψ ρ)
  have pack : relabel e χ = tensor ψ ρ := by
    funext x
    apply congrArg (tensor ψ ρ)
    funext j
    simp [Function.comp_def]
  rw [← pack, rename_run]
  funext v
  let u := v ∘ e
  let j := u ∘ Sum.inr
  have inputSlice : Spectator.slice χ j = tensor (Spectator.slice ψ j) ρ := by
    funext x
    have h₁ : ((Sum.elim x j ∘ e.symm) ∘ Sum.inl) = Sum.elim (x ∘ Sum.inl) j := by
      funext k; cases k <;> rfl
    have h₂ : ((Sum.elim x j ∘ e.symm) ∘ Sum.inr) = x ∘ Sum.inr := rfl
    change ψ _ * ρ _ = _
    rw [h₁, h₂]
    rfl
  have coords : Sum.elim (u ∘ Sum.inl) j = u := by
    funext k; cases k <;> rfl
  have eq := congrFun (Spectator.parallel_slice p χ j) (u ∘ Sum.inl)
  change run (parallel p ([] : Program J)) χ (Sum.elim (u ∘ Sum.inl) j) =
    run p (Spectator.slice χ j) (u ∘ Sum.inl) at eq
  rw [coords, inputSlice, hp] at eq
  change run (parallel p ([] : Program J)) χ u = _
  rw [eq]
  rfl

/-- Place a supplied-resource operation on any injectively selected
subset of a finite logical register. -/
theorem place {I L A : Type} [DecidableEq I] [DecidableEq L] [DecidableEq A] [Fintype L]
    (embed : I ↪ L) (p : Program (I ⊕ A)) (f : (I → Bool) → I → Bool) (ρ : Ket A)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ f) ρ) :
    ∃ (q : Program (L ⊕ A)) (g : (L → Bool) → L → Bool),
      depth q = depth p ∧
      (∀ x, g x ∘ embed = f (x ∘ embed)) ∧
      (∀ x j, j ∉ Set.range embed → g x j = x j) ∧
      ∀ ψ, run q (tensor ψ ρ) = tensor (ψ ∘ g) ρ := by
  classical
  let J := {j : L // j ∉ Set.range embed}
  let e : I ⊕ J ≃ L :=
    (Equiv.sumCongr (Equiv.ofInjective embed embed.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range embed))
  let E := Equiv.sumCongr e (Equiv.refl A)
  let g := fun x : L → Bool => Sum.elim (f (x ∘ embed)) (x ∘ Subtype.val) ∘ e.symm
  obtain ⟨q, dep, exactQ⟩ := with_spectator (J := J) p f ρ hp
  have F (x : L → Bool) :
      g x ∘ e = Sum.elim (f (x ∘ embed)) (x ∘ Subtype.val) := by
    funext i
    simp [g, Function.comp_def]
  refine ⟨q.map (Layer.rename E.toEmbedding), g, by simpa [depth] using dep, ?_, ?_, ?_⟩
  · intro x
    funext i
    exact congrFun (F x) (.inl i)
  · intro x j h
    exact congrFun (F x) (.inr ⟨j, h⟩)
  · intro ψ
    have tens (φ : Ket (I ⊕ J)) : relabel E (tensor φ ρ) = tensor (relabel e φ) ρ := rfl
    have eq (x : L → Bool) : (x ∘ e) ∘ e.symm = x := by
      funext i
      simp [Function.comp_def]
    have pack : relabel E (tensor (relabel e.symm ψ) ρ) = tensor ψ ρ := by
      rw [tens]
      apply congrArg (fun φ => tensor φ ρ)
      funext x
      exact congrArg ψ (eq x)
    rw [← pack, rename_run, exactQ, tens]
    apply congrArg (fun φ => tensor φ ρ)
    funext x
    rfl

/-- The logical result of a compute, copy, and uncompute sandwich. -/
def outputMove {D S O : Type} (e : Equiv.Perm (D ⊕ S → Bool))
    (src : O → D ⊕ S) (v : D ⊕ O → Bool) : D ⊕ O → Bool :=
  Sum.elim (v ∘ Sum.inl) fun j =>
    xor (v (.inr j)) (e (Sum.elim (v ∘ Sum.inl) (fun _ => false)) (src j))

/-- Compute on zero workspace, copy the selected result wires, then
uncompute. The supplied resource is returned on arbitrary input kets. -/
theorem xor_from_compute {D S O A : Type} [DecidableEq D] [DecidableEq S]
    [DecidableEq O] [DecidableEq A] [Fintype D] [Fintype S] [Fintype O]
    (p : Program ((D ⊕ S) ⊕ A)) (e : Equiv.Perm (D ⊕ S → Bool))
    (src : O → D ⊕ S) (ρ : Ket A)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ e.symm) ρ) :
    ∃ q : Program ((D ⊕ O) ⊕ (S ⊕ A)), depth q ≤ 5 * depth p + 1 ∧
      ∀ ψ : Ket (D ⊕ O), run q (tensor ψ (tensor (NativeBank.basis (fun _ : S => false)) ρ)) =
        tensor (ψ ∘ outputMove e src) (tensor (NativeBank.basis (fun _ : S => false)) ρ) := by
  let c := (Equiv.sumAssoc D S O).trans
    ((Equiv.sumCongr (Equiv.refl D) (Equiv.sumComm S O)).trans (Equiv.sumAssoc D O S).symm)
  let C := (Equiv.sumCongr c (Equiv.refl A)).trans (Equiv.sumAssoc (D ⊕ O) S A)
  let χ := fun ψ : Ket (D ⊕ O) => relabel c.symm (cleanInput (A := S) ψ)
  obtain ⟨prep, dep, prepExact⟩ := with_spectator (J := O) p e.symm ρ hp
  let move := fun x : (D ⊕ S) ⊕ O → Bool => Sum.elim (e.symm (x ∘ Sum.inl)) (x ∘ Sum.inr)
  let readout := [Scatter.layer (some ∘ src)]
  let read := parallel readout ([] : Program A)
  let raw := prep ++ read ++ Inverse.program prep
  refine ⟨raw.map (Layer.rename C.toEmbedding), ?_, fun ψ => ?_⟩
  · have dr : depth read = 1 := rfl
    have di := Inverse.depth_program prep
    simp only [raw, depth, List.length_map, List.length_append] at dep dr di ⊢
    omega
  have pack (φ : Ket (D ⊕ O)) :
      relabel C (tensor (χ φ) ρ) = tensor φ (tensor (NativeBank.basis (fun _ : S => false)) ρ) := by
    funext v
    have data : ((v ∘ C) ∘ Sum.inl) ∘ c.symm =
        Sum.elim (v ∘ Sum.inl) (fun s => v (.inr (.inl s))) := by
      funext i; rcases i with (i | i) | i <;> rfl
    have res : (v ∘ C) ∘ Sum.inr = fun j => v (.inr (.inr j)) := rfl
    change cleanInput φ (((v ∘ C) ∘ Sum.inl) ∘ c.symm) * ρ ((v ∘ C) ∘ Sum.inr) = _
    rw [data, res]
    by_cases h : ∀ s : S, v (.inr (.inl s)) = false
    · have hz : (fun s : S => v (.inr (.inl s))) = (fun _ => false) := funext h
      simp [cleanInput, tensor, NativeBank.basis, h, Function.comp_def]
    · have hz : (fun s : S => v (.inr (.inl s))) ≠ (fun _ => false) := fun t => h (fun s => congrFun t s)
      simp [cleanInput, tensor, NativeBank.basis, h, hz, Function.comp_def]
  have write (φ : Ket ((D ⊕ S) ⊕ O)) :
      run read (tensor φ ρ) = tensor (φ ∘ Scatter.copyWord (some ∘ src)) ρ := by
    rw [parallel_run, run_nil]
    apply congrArg (fun v => tensor v ρ)
    funext v
    exact Scatter.layer_act (some ∘ src) φ v
  have logic :
      χ ψ ∘ move ∘ Scatter.copyWord (some ∘ src) = χ (ψ ∘ outputMove e src) ∘ move := by
    funext v
    let x := v ∘ Sum.inl
    let old := e.symm x
    let d := old ∘ Sum.inl
    have forms (y : O → Bool) (φ : Ket (D ⊕ O)) :
        χ φ (Sum.elim old y) = if ∀ s : S, old (.inr s) = false then φ (Sum.elim d y) else 0 := by
      have h : Sum.elim old y ∘ c.symm =
          Sum.elim (Sum.elim d y) (old ∘ Sum.inr) := by
        funext i
        rcases i with (i | i) | i <;> rfl
      change cleanInput φ (Sum.elim old y ∘ c.symm) = _
      rw [h]
      rfl
    change χ ψ (Sum.elim old (fun j => xor (v (.inr j)) (x (src j)))) =
      χ (ψ ∘ outputMove e src) (Sum.elim old (v ∘ Sum.inr))
    rw [forms, forms]
    by_cases zero : ∀ s : S, old (.inr s) = false
    · have h : old = Sum.elim d (fun _ => false) := by
        funext i; cases i with
        | inl i => rfl
        | inr i => exact zero i
      have eq : x = e (Sum.elim d (fun _ => false)) :=
        (e.apply_symm_apply x).symm.trans (congrArg e h)
      rw [ite_eq_left zero, ite_eq_left zero]
      apply congrArg ψ
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact congrArg (xor (v (.inr i))) (congrFun eq (src i))
    · rw [ite_eq_right zero, ite_eq_right zero]
  rw [← pack ψ, ← pack (ψ ∘ outputMove e src), rename_run]
  apply congrArg (relabel C)
  simp only [raw, run_append]
  rw [prepExact, write]
  change run (Inverse.program prep) (tensor (χ ψ ∘ move ∘ Scatter.copyWord (some ∘ src)) ρ) = _
  rw [logic]
  have h := prepExact (χ (ψ ∘ outputMove e src))
  change run prep _ = tensor (χ (ψ ∘ outputMove e src) ∘ move) ρ at h
  rw [← h, Inverse.cancel]

end
end DepthReduction.Exact.RadixNode
