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

/-- Keep spectators between the operation's logical wires and its
separate resource. -/
def spectatorLayout (I J A : Type) : ((I ⊕ A) ⊕ J) ≃ ((I ⊕ J) ⊕ A) :=
  (Equiv.sumAssoc I A J).trans
    ((Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm A J)).trans (Equiv.sumAssoc I J A).symm)

def spectatorProgram {I J A : Type} [DecidableEq I] [DecidableEq J] [DecidableEq A]
    (p : Program (I ⊕ A)) : Program ((I ⊕ J) ⊕ A) :=
  (parallel p ([] : Program J)).map (Layer.rename (spectatorLayout I J A).toEmbedding)

theorem spectatorProgram_depth {I J A : Type} [DecidableEq I] [DecidableEq J] [DecidableEq A]
    (p : Program (I ⊕ A)) : depth (spectatorProgram (J := J) p) = depth p := by
  change (List.map _ _).length = _
  rw [List.length_map]
  exact (parallel_depth p ([] : Program J)).trans (max_zero _)

theorem spectatorProgram_exact {I J A : Type} [DecidableEq I] [DecidableEq J] [DecidableEq A]
    [Fintype J] (p : Program (I ⊕ A)) (f : (I → Bool) → (I → Bool)) (ρ : Ket A)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ f) ρ) (ψ : Ket (I ⊕ J)) :
    run (spectatorProgram (J := J) p) (tensor ψ ρ) =
      tensor (fun v => ψ (Sum.elim (f (v ∘ Sum.inl)) (v ∘ Sum.inr))) ρ := by
  let e := spectatorLayout I J A
  let χ := relabel e.symm (tensor ψ ρ)
  have pack : relabel e χ = tensor ψ ρ := by
    funext x
    apply congrArg (tensor ψ ρ)
    funext j
    simp [Function.comp_def]
  change run ((parallel p ([] : Program J)).map (Layer.rename e.toEmbedding)) _ = _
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

/-- Extend an operation with a read-only spectator while retaining its separate resource. -/
theorem with_spectator {I J A : Type} [DecidableEq I] [DecidableEq J] [DecidableEq A]
    [Fintype J] (p : Program (I ⊕ A)) (f : (I → Bool) → (I → Bool)) (ρ : Ket A)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ f) ρ) :
    ∃ q : Program ((I ⊕ J) ⊕ A), depth q = depth p ∧
      ∀ ψ, run q (tensor ψ ρ) =
        tensor (fun v => ψ (Sum.elim (f (v ∘ Sum.inl)) (v ∘ Sum.inr))) ρ :=
  ⟨spectatorProgram p,spectatorProgram_depth p,spectatorProgram_exact p f ρ hp⟩

abbrev Unused {I L : Type} (embed : I ↪ L) := {j : L // j ∉ Set.range embed}

def placementLayout {I L : Type} (embed : I ↪ L) : I ⊕ Unused embed ≃ L := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective embed embed.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range embed))

def placedProgram {I L A : Type} [DecidableEq I] [DecidableEq L] [DecidableEq A]
    (embed : I ↪ L) (p : Program (I ⊕ A)) : Program (L ⊕ A) :=
  (spectatorProgram (J := Unused embed) p).map
    (Layer.rename (Equiv.sumCongr (placementLayout embed) (Equiv.refl A)).toEmbedding)

def placedMove {I L : Type} (embed : I ↪ L) (f : (I → Bool) → I → Bool) (x : L → Bool) :
    L → Bool :=
  Sum.elim (f (x ∘ embed)) (x ∘ Subtype.val) ∘ (placementLayout embed).symm

theorem placedProgram_depth {I L A : Type} [DecidableEq I] [DecidableEq L] [DecidableEq A]
    (embed : I ↪ L) (p : Program (I ⊕ A)) : depth (placedProgram embed p) = depth p := by
  simpa only [placedProgram,depth,List.length_map] using (spectatorProgram_depth (J := Unused embed) p)

open Manuscript.Pair in
theorem placedProgram_eq_rename {I L A : Type} [DecidableEq I] [DecidableEq L] [DecidableEq A]
    (embed : I ↪ L) (p : Program (I ⊕ A)) :
    placedProgram embed p = p.map (Layer.rename (embed.sumMap (Function.Embedding.refl A))) := by
  rw [placedProgram,spectatorProgram,parallel_nil_eq,map_rename_rename,map_rename_rename]
  apply rename_congr
  intro j
  cases j <;> rfl

theorem placedMove_on {I L : Type} (embed : I ↪ L) (f : (I → Bool) → I → Bool) (x : L → Bool) :
    placedMove embed f x ∘ embed = f (x ∘ embed) := by
  funext i
  change (Sum.elim (f (x ∘ embed)) (x ∘ Subtype.val) ∘ (placementLayout embed).symm)
    (placementLayout embed (.inl i)) = _
  simp

theorem placedMove_off {I L : Type} (embed : I ↪ L) (f : (I → Bool) → I → Bool)
    (x : L → Bool) (j : L) (h : j ∉ Set.range embed) : placedMove embed f x j = x j := by
  change (Sum.elim (f (x ∘ embed)) (x ∘ Subtype.val) ∘ (placementLayout embed).symm)
    (placementLayout embed (.inr ⟨j,h⟩)) = _
  simp

theorem placedProgram_exact {I L A : Type} [DecidableEq I] [DecidableEq L] [DecidableEq A] [Fintype L]
    (embed : I ↪ L) (p : Program (I ⊕ A)) (f : (I → Bool) → I → Bool) (ρ : Ket A)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ f) ρ) (ψ : Ket L) :
    run (placedProgram embed p) (tensor ψ ρ) = tensor (ψ ∘ placedMove embed f) ρ := by
  classical
  let J := Unused embed
  let e := placementLayout embed
  let E := Equiv.sumCongr e (Equiv.refl A)
  let q := spectatorProgram (J := J) p
  have exactQ := spectatorProgram_exact (J := J) p f ρ hp
  have tens (φ : Ket (I ⊕ J)) : relabel E (tensor φ ρ) = tensor (relabel e φ) ρ := rfl
  have eq (x : L → Bool) : (x ∘ e) ∘ e.symm = x := by
    funext i
    simp [Function.comp_def]
  have pack : relabel E (tensor (relabel e.symm ψ) ρ) = tensor ψ ρ := by
    rw [tens]
    apply congrArg (fun φ => tensor φ ρ)
    funext x
    exact congrArg ψ (eq x)
  change run (q.map (Layer.rename E.toEmbedding)) _ = _
  rw [← pack, rename_run, exactQ, tens]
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
      ∀ ψ, run q (tensor ψ ρ) = tensor (ψ ∘ g) ρ :=
  ⟨placedProgram embed p,placedMove embed f,placedProgram_depth embed p,
    placedMove_on embed f,placedMove_off embed f,placedProgram_exact embed p f ρ hp⟩

/-- The logical result of a compute, copy, and uncompute sandwich. -/
def outputMove {D S O : Type} (e : Equiv.Perm (D ⊕ S → Bool))
    (src : O → D ⊕ S) (v : D ⊕ O → Bool) : D ⊕ O → Bool :=
  Sum.elim (v ∘ Sum.inl) fun j =>
    xor (v (.inr j)) (e (Sum.elim (v ∘ Sum.inl) (fun _ => false)) (src j))

def xorOutputLayout (D S O : Type) : ((D ⊕ S) ⊕ O) ≃ (D ⊕ O) ⊕ S :=
  (Equiv.sumAssoc D S O).trans
    ((Equiv.sumCongr (Equiv.refl D) (Equiv.sumComm S O)).trans (Equiv.sumAssoc D O S).symm)

def xorReadout {D S O A : Type} [DecidableEq D] [DecidableEq S] [DecidableEq O] [DecidableEq A]
    [Fintype D] [Fintype S] [Fintype O] (src : O → D ⊕ S) : Program (((D ⊕ S) ⊕ O) ⊕ A) :=
  parallel [Scatter.layer (some ∘ src)] ([] : Program A)

/-- The actual schedule that computes on scratch, XORs the selected
wires into the output, and inverts the computation. -/
def xorProgram {D S O A : Type} [DecidableEq D] [DecidableEq S]
    [DecidableEq O] [DecidableEq A] [Fintype D] [Fintype S] [Fintype O]
    (p : Program ((D ⊕ S) ⊕ A)) (src : O → D ⊕ S) : Program ((D ⊕ O) ⊕ (S ⊕ A)) :=
  let c := xorOutputLayout D S O
  let C := (Equiv.sumCongr c (Equiv.refl A)).trans (Equiv.sumAssoc (D ⊕ O) S A)
  let prep := spectatorProgram (J := O) p
  (prep ++ xorReadout src ++ Inverse.program prep).map (Layer.rename C.toEmbedding)

theorem xorProgram_depth {D S O A : Type} [DecidableEq D] [DecidableEq S]
    [DecidableEq O] [DecidableEq A] [Fintype D] [Fintype S] [Fintype O]
    (p : Program ((D ⊕ S) ⊕ A)) (src : O → D ⊕ S) :
    depth (xorProgram p src (O := O)) ≤ 5 * depth p + 1 := by
  let prep := spectatorProgram (J := O) p
  have dp := spectatorProgram_depth (J := O) p
  have dr : depth (xorReadout (A := A) src) = 1 := rfl
  have di := Inverse.depth_program prep
  simp only [xorProgram,depth,List.length_map,List.length_append] at dp dr di ⊢
  change prep.length = p.length at dp
  change prep.length + (xorReadout (A:=A) src).length + (Inverse.program prep).length ≤ _
  omega

theorem xorProgram_exact {D S O A : Type} [DecidableEq D] [DecidableEq S]
    [DecidableEq O] [DecidableEq A] [Fintype D] [Fintype S] [Fintype O]
    (p : Program ((D ⊕ S) ⊕ A)) (e : Equiv.Perm (D ⊕ S → Bool))
    (src : O → D ⊕ S) (ρ : Ket A)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ e.symm) ρ) (ψ : Ket (D ⊕ O)) :
    run (xorProgram p src) (tensor ψ (tensor (NativeBank.basis (fun _ : S => false)) ρ)) =
      tensor (ψ ∘ outputMove e src) (tensor (NativeBank.basis (fun _ : S => false)) ρ) := by
  let c := xorOutputLayout D S O
  let C := (Equiv.sumCongr c (Equiv.refl A)).trans (Equiv.sumAssoc (D ⊕ O) S A)
  let χ := fun ψ : Ket (D ⊕ O) => relabel c.symm (cleanInput (A := S) ψ)
  let prep := spectatorProgram (J := O) p
  have prepExact := spectatorProgram_exact (J := O) p e.symm ρ hp
  let move := fun x : (D ⊕ S) ⊕ O → Bool => Sum.elim (e.symm (x ∘ Sum.inl)) (x ∘ Sum.inr)
  let read := xorReadout (A := A) src
  let raw := prep ++ read ++ Inverse.program prep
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
    change run (parallel [Scatter.layer (some ∘ src)] ([] : Program A)) _ = _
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
  change run (raw.map (Layer.rename C.toEmbedding)) _ = _
  rw [← pack ψ, ← pack (ψ ∘ outputMove e src), rename_run]
  apply congrArg (relabel C)
  simp only [raw, run_append]
  rw [prepExact, write]
  change run (Inverse.program prep) (tensor (χ ψ ∘ move ∘ Scatter.copyWord (some ∘ src)) ρ) = _
  rw [logic]
  have h := prepExact (χ (ψ ∘ outputMove e src))
  change run prep _ = tensor (χ (ψ ∘ outputMove e src) ∘ move) ρ at h
  rw [← h, Inverse.cancel]

/-- Compute on zero workspace, copy the selected result wires, then
uncompute. The supplied resource is returned on arbitrary input kets. -/
theorem xor_from_compute {D S O A : Type} [DecidableEq D] [DecidableEq S]
    [DecidableEq O] [DecidableEq A] [Fintype D] [Fintype S] [Fintype O]
    (p : Program ((D ⊕ S) ⊕ A)) (e : Equiv.Perm (D ⊕ S → Bool))
    (src : O → D ⊕ S) (ρ : Ket A)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ e.symm) ρ) :
    ∃ q : Program ((D ⊕ O) ⊕ (S ⊕ A)), depth q ≤ 5 * depth p + 1 ∧
      ∀ ψ : Ket (D ⊕ O), run q (tensor ψ (tensor (NativeBank.basis (fun _ : S => false)) ρ)) =
        tensor (ψ ∘ outputMove e src) (tensor (NativeBank.basis (fun _ : S => false)) ρ) :=
  ⟨xorProgram p src,xorProgram_depth p src,xorProgram_exact p e src ρ hp⟩

end
end DepthReduction.Exact.RadixNode
