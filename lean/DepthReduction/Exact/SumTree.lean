module

public import DepthReduction.Exact.RadixNode
public import DepthReduction.Exact.RadixResources
public import DepthReduction.Exact.Subtraction

/-! # Parallel native summation on a full padded radix tree -/

@[expose] public section

namespace DepthReduction.Exact.SumTree

open Circuit BigOperators
open RadixNode (Digits Output)

noncomputable section

set_option synthInstance.maxSize 512

def Wire (b r : ℕ) : ℕ → Type
  | 0 => Output b r
  | h+1 => (Σ _ : Fin (2^b), Wire b r h) ⊕ Output b r

def Leaf (b r : ℕ) : ℕ → Type
  | 0 => Output b r
  | h+1 => Σ _ : Fin (2^b), Leaf b r h

instance wireEq (b r : ℕ) : (h : ℕ) → DecidableEq (Wire b r h)
  | 0 => inferInstanceAs (DecidableEq (Output b r))
  | h+1 =>
    letI : DecidableEq (Σ _ : Fin (2^b), Wire b r h) := Classical.decEq _
    inferInstanceAs (DecidableEq ((Σ _ : Fin (2^b), Wire b r h) ⊕ Output b r))
instance leafEq (b r h : ℕ) : DecidableEq (Leaf b r h) := Classical.decEq _

instance wireFin (b r : ℕ) : (h : ℕ) → Fintype (Wire b r h)
  | 0 => inferInstanceAs (Fintype (Output b r))
  | h+1 =>
    letI := wireFin b r h
    inferInstanceAs (Fintype ((Σ _ : Fin (2^b), Wire b r h) ⊕ Output b r))

instance leafFin (b r : ℕ) : (h : ℕ) → Fintype (Leaf b r h)
  | 0 => inferInstanceAs (Fintype (Output b r))
  | h+1 =>
    letI := leafFin b r h
    inferInstanceAs (Fintype (Σ _ : Fin (2^b), Leaf b r h))

def root {b r : ℕ} (h : ℕ) : Output b r → Wire b r h :=
  match h with
  | 0 => id
  | _+1 => Sum.inr

theorem root_injective {b r : ℕ} (h : ℕ) : Function.Injective (root (b := b) (r := r) h) := by
  cases h
  · exact fun _ _ e => e
  · exact fun _ _ eq => Sum.inr.inj eq

def initialWord {b r : ℕ} : (h : ℕ) → (Leaf b r h → Bool) → Wire b r h → Bool
  | 0, x => x
  | h+1, x => Sum.elim (fun v => initialWord h (fun j => x ⟨v.1,j⟩) v.2) (fun _ => false)

def leafPort {b r : ℕ} : (h : ℕ) → Leaf b r h → Wire b r h
  | 0, j => j
  | h+1, ⟨i,j⟩ => .inl ⟨i,leafPort h j⟩

theorem leafPort_injective {b r : ℕ} (h : ℕ) : Function.Injective (leafPort (b := b) (r := r) h) := by
  induction h with
  | zero => exact fun _ _ e => e
  | succ h ih =>
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    have eq : (⟨i,leafPort h j⟩ : Σ _ : Fin (2^b), Wire b r h) = ⟨k,leafPort h l⟩ := Sum.inl.inj e
    have same : i = k := congrArg Sigma.fst eq
    subst k
    exact congrArg (Sigma.mk i) (ih (congrArg (fun v : Σ _ : Fin (2^b), Wire b r h => v.2) eq))

theorem initialize_leaf {b r : ℕ} (h : ℕ) (x : Leaf b r h → Bool) (j : Leaf b r h) :
    initialWord h x (leafPort h j) = x j := by
  induction h with
  | zero => rfl
  | succ h ih =>
    obtain ⟨i,j⟩ := j
    exact ih _ j

theorem initialize_other {b r : ℕ} (h : ℕ) (x : Leaf b r h → Bool)
    (j : Wire b r h) (outside : j ∉ Set.range (leafPort h)) : initialWord h x j = false := by
  induction h with
  | zero => exact (outside ⟨j,rfl⟩).elim
  | succ h ih =>
    rcases j with ⟨i,j⟩ | j
    · exact ih _ _ (fun ⟨k,hk⟩ => outside ⟨⟨i,k⟩, congrArg (fun v : Wire b r h => (Sum.inl ⟨i,v⟩ : Wire b r (h+1))) hk⟩)
    · rfl

def rootValue {b r : ℕ} : (h : ℕ) → (Leaf b r h → Bool) → Output b r → Bool
  | 0, x => x
  | h+1, x => fun j =>
    RadixNode.radixMove
      (Sum.elim (fun i : Digits b r => rootValue h (fun k => x ⟨i.2.1,k⟩) (i.1,i.2.2))
        (fun _ => false)) (.inr j)

private def parentPort {b r : ℕ} (h : ℕ) : Digits b r ⊕ Output b r → Wire b r (h+1) :=
  Sum.elim (fun i => .inl ⟨i.2.1,root h (i.1,i.2.2)⟩) Sum.inr

private theorem parent_injective {b r : ℕ} (h : ℕ) :
    Function.Injective (parentPort (b := b) (r := r) h) := by
  rintro (⟨a,i,j⟩|j) (⟨a',i',j'⟩|j') e
  · have eq : (⟨i,root h (a,j)⟩ : Σ _ : Fin (2^b), Wire b r h) = ⟨i',root h (a',j')⟩ := Sum.inl.inj e
    have same : i = i' := congrArg Sigma.fst eq
    subst i'
    have pair := root_injective h (congrArg (fun v : Σ _ : Fin (2^b), Wire b r h => v.2) eq)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    rfl
  · cases e
  · cases e
  · exact congrArg Sum.inr (Sum.inr.inj e)

private theorem node_involutive (b r : ℕ) : Function.Involutive (RadixNode.radixMove (b := b) (r := r)) := by
  intro x
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    have stable : RadixNode.radixMove x ∘ Sum.inl = x ∘ Sum.inl := rfl
    unfold RadixNode.radixMove at stable ⊢
    simp [Function.comp_def]

private def extendPerm {X Y : Type} (e : Equiv.Perm (X → Bool)) : Equiv.Perm (X ⊕ Y → Bool) where
  toFun v := Sum.elim (e (v ∘ Sum.inl)) (v ∘ Sum.inr)
  invFun v := Sum.elim (e.symm (v ∘ Sum.inl)) (v ∘ Sum.inr)
  left_inv := by
    intro v
    funext i
    rcases i with i | i
    · exact congrFun (e.symm_apply_apply _) i
    · rfl
  right_inv := by
    intro v
    funext i
    rcases i with i | i
    · exact congrFun (e.apply_symm_apply _) i
    · rfl

/-- Number of internal nodes of a complete tree. -/
def nodes (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => B * nodes B h + 1

/-- Compute every tree level with its independent nodes in parallel.
Intermediate node values are retained for a single inverse sweep. -/
theorem compute_with_invariant {b r : ℕ} (h : ℕ)
    (R : Paper.Composition.Register) (σ : Ket R.Wire)
    (n : Program ((Digits b r ⊕ Output b r) ⊕ R.Wire))
    (hn : ∀ ψ, run n (tensor ψ σ) = tensor (ψ ∘ RadixNode.radixMove) σ)
    (P : ℕ → (a : Paper.Composition.Register) → Ket a.Wire → Prop)
    (empty : P 0 ⟨Empty, inferInstance, inferInstance⟩ (fun _ => 1))
    (step : ∀ h (a : Paper.Composition.Register) (ρ : Ket a.Wire), P h a ρ →
      P (h+1) ⟨(Σ _ : Fin (2^b), a.Wire) ⊕ R.Wire, inferInstance, inferInstance⟩
        (tensor (ParallelKetFamilies.productKet (fun _ : Fin (2^b) => ρ)) σ)) :
    ∃ (a : Paper.Composition.Register) (ρ : Ket a.Wire)
      (p : Program (Wire b r h ⊕ a.Wire)) (e : Equiv.Perm (Wire b r h → Bool)),
      P h a ρ ∧ depth p ≤ h * depth n ∧
      Fintype.card a.Wire = nodes (2^b) h * Fintype.card R.Wire ∧
      (∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ e.symm) ρ) ∧
      ∀ x j, e (initialWord h x) (root h j) = rootValue h x j := by
  classical
  induction h with
  | zero =>
    let a : Paper.Composition.Register := ⟨Empty, inferInstance, inferInstance⟩
    exact ⟨a, fun _ => 1, [], Equiv.refl _, empty, Nat.zero_le _, by simp [nodes, a], fun _ => rfl, fun _ _ => rfl⟩
  | succ h ih =>
    obtain ⟨a, ρ, p, e, keep, d, width, hp, bit⟩ := ih
    let U := Σ _ : Fin (2^b), Wire b r h
    let A := Σ _ : Fin (2^b), a.Wire
    let Ρ : Ket A := ParallelKetFamilies.productKet (fun _ => ρ)
    let E : Equiv.Perm (U → Bool) := ParallelKetFamilies.familyPerm (fun _ => e)
    obtain ⟨children, dc, ec⟩ := ParallelKetFamilies.supplied_family
      (I := Fin (2^b)) (fun _ => p) (fun _ => e) (fun _ => ρ) _ (fun _ => d) (fun _ => hp)
    obtain ⟨q, dq, eq⟩ := RadixNode.with_spectator (J := Output b r) children E.symm Ρ ec
    let P : Digits b r ⊕ Output b r ↪ Wire b r (h+1) := ⟨parentPort h, parent_injective h⟩
    obtain ⟨parent, f, dp, atPorts, other, ef⟩ :=
      RadixNode.place P n RadixNode.radixMove σ hn
    have inv : Function.Involutive f := by
      intro x
      funext j
      by_cases hc : j ∈ Set.range P
      · obtain ⟨k,rfl⟩ := hc
        have eq' : f (f x) ∘ P = x ∘ P := by rw [atPorts, atPorts, node_involutive]
        exact congrFun eq' k
      · rw [other _ _ hc, other _ _ hc]
    let F : Equiv.Perm (Wire b r (h+1) → Bool) := ⟨f,f,inv,inv⟩
    let carryLayout : (U ⊕ Output b r) ⊕ A ≃ Wire b r (h+1) ⊕ A := Equiv.refl _
    let prep : Program (Wire b r (h+1) ⊕ A) := q.map (Layer.rename carryLayout.toEmbedding)
    have dq' : depth prep = depth children := by simpa [prep, depth] using dq
    have childAct (ψ : Ket (Wire b r (h+1))) :
        run prep (tensor ψ Ρ) = tensor (ψ ∘ (extendPerm E).symm) Ρ := by
      have iden (φ : Ket ((U ⊕ Output b r) ⊕ A)) : relabel carryLayout φ = φ := by
        funext v
        apply congrArg φ
        funext j
        rfl
      have h₁ := congrArg (run prep) (iden (tensor ψ Ρ)).symm
      have h₂ := rename_run carryLayout q (tensor ψ Ρ)
      have h₃ := (iden (run q (tensor ψ Ρ))).trans (eq ψ)
      exact h₁.trans (h₂.trans h₃)
    obtain ⟨out, dout, eout⟩ := RadixNode.supplied_compose prep parent (extendPerm E) F Ρ σ childAct ef
    let resources : Paper.Composition.Register := ⟨A ⊕ R.Wire,
      inferInstance, inferInstance⟩
    refine ⟨resources, tensor Ρ σ, out, (extendPerm E).trans F, step h a ρ keep, ?_, ?_, eout, ?_⟩
    · rw [dout, dq', dp, Nat.succ_mul]
      exact Nat.add_le_add dc le_rfl
    · change Fintype.card (A ⊕ R.Wire) = _
      have aCard : Fintype.card A = 2^b * Fintype.card a.Wire := by
        simp only [A, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_id]
      rw [Fintype.card_sum, aCard, width, nodes]
      ring
    · intro x j
      let v := extendPerm E (initialWord (h+1) x)
      change f v (P (.inr j)) = _
      have stage := congrFun (atPorts v) (.inr j)
      change f v (P (.inr j)) = RadixNode.radixMove (v ∘ P) (.inr j) at stage
      rw [stage]
      apply congrArg (fun u => RadixNode.radixMove u (.inr j))
      funext k
      rcases k with ⟨row,i,l⟩ | k
      · exact bit (fun j => x ⟨i,j⟩) (row,l)
      · rfl


theorem compute_with {b r : ℕ} (h : ℕ)
    (R : Paper.Composition.Register) (σ : Ket R.Wire)
    (n : Program ((Digits b r ⊕ Output b r) ⊕ R.Wire))
    (hn : ∀ ψ, run n (tensor ψ σ) = tensor (ψ ∘ RadixNode.radixMove) σ) :
    ∃ (a : Paper.Composition.Register) (ρ : Ket a.Wire)
      (p : Program (Wire b r h ⊕ a.Wire)) (e : Equiv.Perm (Wire b r h → Bool)),
      depth p ≤ h * depth n ∧
      Fintype.card a.Wire = nodes (2^b) h * Fintype.card R.Wire ∧
      (∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ e.symm) ρ) ∧
      ∀ x j, e (initialWord h x) (root h j) = rootValue h x j := by
  obtain ⟨a,ρ,p,e,_,dp,width,act,value⟩ :=
    compute_with_invariant h R σ n hn (fun _ _ _ => True) trivial (fun _ _ _ _ => trivial)
  exact ⟨a,ρ,p,e,dp,width,act,value⟩


theorem compute (b r h : ℕ) :
    ∃ (a : Paper.Composition.Register) (ρ : Ket a.Wire)
      (p : Program (Wire b r h ⊕ a.Wire)) (e : Equiv.Perm (Wire b r h → Bool)),
      depth p ≤ h * (5 * (r * (30 * Manuscript.depthBound + 119)) + 1) ∧
      (∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ e.symm) ρ) ∧
      ∀ x j, e (initialWord h x) (root h j) = rootValue h x j := by
  obtain ⟨w,n,dep,act⟩ := RadixNode.circuit b r
  let R : Paper.Composition.Register :=
    ⟨RadixNode.Scratch b r ⊕ RadixColumn.Resource w,inferInstance,inferInstance⟩
  obtain ⟨a,ρ,p,e,d,_,ep,rootAct⟩ := compute_with h R _ n act
  exact ⟨a,ρ,p,e,d.trans (Nat.mul_le_mul_left _ dep),ep,rootAct⟩

def leafEmbed {b r : ℕ} (h : ℕ) : Leaf b r h ↪ Wire b r h :=
  ⟨leafPort h, leafPort_injective h⟩

abbrev Scratch (b r h : ℕ) := {j : Wire b r h // j ∉ Set.range (leafEmbed h)}

instance scratchEq (b r h : ℕ) : DecidableEq (Scratch b r h) := Classical.decEq _
instance scratchFin (b r h : ℕ) : Fintype (Scratch b r h) := Fintype.ofFinite _

def split {b r : ℕ} (h : ℕ) : Leaf b r h ⊕ Scratch b r h ≃ Wire b r h :=
  (Equiv.sumCongr (Equiv.ofInjective _ (leafEmbed h).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (leafEmbed h)))

def xorRoot {b r h : ℕ} (v : Leaf b r h ⊕ Output b r → Bool) : Leaf b r h ⊕ Output b r → Bool :=
  Sum.elim (v ∘ Sum.inl) fun j => xor (v (.inr j)) (rootValue h (v ∘ Sum.inl) j)

theorem read_root {b r h : ℕ} (a : Paper.Composition.Register) (ρ : Ket a.Wire)
    (p : Program (Wire b r h ⊕ a.Wire)) (e : Equiv.Perm (Wire b r h → Bool))
    (ep : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ e.symm) ρ)
    (value : ∀ x j, e (initialWord h x) (root h j) = rootValue h x j) :
    ∃ o : Program ((Leaf b r h ⊕ Output b r) ⊕ (Scratch b r h ⊕ a.Wire)),
      depth o ≤ 5 * depth p + 1 ∧
      ∀ ψ : Ket (Leaf b r h ⊕ Output b r),
        run o (tensor ψ (tensor (NativeBank.basis (fun _ => false)) ρ)) =
          tensor (ψ ∘ xorRoot) (tensor (NativeBank.basis (fun _ => false)) ρ) := by
  let E : Leaf b r h ⊕ Scratch b r h ≃ Wire b r h := split h
  let layout := Equiv.sumCongr E (Equiv.refl a.Wire)
  let onWords := Equiv.arrowCongr E (Equiv.refl Bool)
  let perm := (onWords.trans e).trans onWords.symm
  let q := p.map (Layer.rename layout.symm.toEmbedding)
  have map_tensor (ψ : Ket (Wire b r h)) :
      relabel layout.symm (tensor ψ ρ) = tensor (relabel E.symm ψ) ρ := rfl
  have eq (ψ : Ket (Leaf b r h ⊕ Scratch b r h)) :
      run q (tensor ψ ρ) = tensor (ψ ∘ perm.symm) ρ := by
    have hψ : tensor ψ ρ = relabel layout.symm (tensor (relabel E ψ) ρ) := by
      rw [map_tensor]
      apply congrArg (fun t => tensor t ρ)
      funext v
      apply congrArg ψ
      funext i
      simp [Function.comp_def]
    dsimp only [q]
    rw [hψ, rename_run, ep, map_tensor]
    rfl
  obtain ⟨o, do', eo⟩ := RadixNode.xor_from_compute q perm (E.symm ∘ root h) ρ eq
  refine ⟨o, ?_, fun ψ => ?_⟩
  · have dq : depth q = depth p := by simp [q,depth]
    rw [dq] at do'
    exact do'
  rw [eo]
  apply congrArg (fun φ => tensor (ψ ∘ φ) (tensor (NativeBank.basis (fun _ => false)) ρ))
  funext v i
  cases i with
  | inl i => rfl
  | inr j =>
    let x := v ∘ Sum.inl
    have initialized : Sum.elim x (fun _ : Scratch b r h => false) ∘ E.symm = initialWord h x := by
      funext k
      obtain ⟨i,rfl⟩ := E.surjective k
      rw [Function.comp_apply, E.symm_apply_apply]
      cases i with
      | inl i => exact (initialize_leaf h x i).symm
      | inr i => exact (initialize_other h x i.val i.property).symm
    change xor (v (.inr j)) (e ((Sum.elim x (fun _ : Scratch b r h => false)) ∘ E.symm)
      (E (E.symm (root h j)))) = xor (v (.inr j)) (rootValue h x j)
    rw [initialized, E.apply_symm_apply, value]


/-- A single inverse sweep clears all internal nodes after the root XOR.
The input may be entangled with an arbitrary target register. -/
theorem circuit (b r h : ℕ) :
    ∃ (a : Paper.Composition.Register) (ρ : Ket a.Wire)
      (p : Program ((Leaf b r h ⊕ Output b r) ⊕ (Scratch b r h ⊕ a.Wire))),
      depth p ≤ 5 * (h * (5 * (r * (30 * Manuscript.depthBound + 119)) + 1)) + 1 ∧
      ∀ ψ : Ket (Leaf b r h ⊕ Output b r),
        run p (tensor ψ (tensor (NativeBank.basis (fun _ => false)) ρ)) =
          tensor (ψ ∘ xorRoot) (tensor (NativeBank.basis (fun _ => false)) ρ) := by
  obtain ⟨a,ρ,p,e,d,ep,value⟩ := compute b r h
  obtain ⟨q,dep,act⟩ := read_root a ρ p e ep value
  exact ⟨a,ρ,q,dep.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 d) 1),act⟩

open BigOperators

/-- Modular word sum over all leaves of the padded tree. -/
def total {b r : ℕ} : (h : ℕ) → (Leaf b r h → Bool) → ZMod ((2^b)^r)
  | 0, x => RadixNode.wordValue x
  | h+1, x => ∑ i : Fin (2^b), total h (fun j => x ⟨i,j⟩)

theorem rootValue_sum {b r : ℕ} (h : ℕ) (x : Leaf b r h → Bool) :
    ((RadixNode.wordValue (rootValue h x) : ℕ) : ZMod ((2^b)^r)) = total h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change ((RadixNode.wordValue (RadixNode.outputWord
      (fun i : Digits b r => rootValue h (fun j => x ⟨i.2.1,j⟩) (i.1,i.2.2))) : ℕ) :
        ZMod ((2^b)^r)) = _
    rw [RadixNode.outputWord_value, ZMod.natCast_mod, Nat.cast_sum]
    unfold total
    exact Finset.sum_congr rfl (fun i _ => ih (fun j => x ⟨i,j⟩))


/-- Flatten the digit word in the little-endian order used by the
binary pivot register. -/
def bitIndex (b r : ℕ) : Output b r ≃ Fin (b*r) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm r b))

theorem bitIndex_val {b r : ℕ} (j : Output b r) :
    (bitIndex b r j).val = b*j.1.val + j.2.val := by
  simp [bitIndex, Nat.add_comm]

theorem wordValue_binary {b r : ℕ} (x : Output b r → Bool) :
    (Catalyst.Encoding.binary (b*r)).symm (x ∘ (bitIndex b r).symm) =
      (RadixNode.wordValue x : ZMod (2 ^ (b*r))) := by
  apply (Catalyst.Encoding.binary (b*r)).injective
  rw [Equiv.apply_symm_apply]
  funext j
  obtain ⟨i,rfl⟩ := (bitIndex b r).surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [← WeightProbe.toWord_bits, ← BitVec.testBit_toNat, WeightProbe.toWord_val,
    ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [pow_mul]; exact RadixNode.wordValue_lt x),
    bitIndex_val, RadixNode.wordValue_bit]

/-- The root can be fed straight into the binary modular subtractor. -/
theorem rootValue_binary_sum {b r : ℕ} (h : ℕ) (x : Leaf b r h → Bool) :
    (Catalyst.Encoding.binary (b*r)).symm (rootValue h x ∘ (bitIndex b r).symm) =
      ZMod.ringEquivCongr (pow_mul 2 b r).symm (total h x) := by
  rw [wordValue_binary, ← rootValue_sum, map_natCast]

/-- Select only the low bits when the radix capacity exceeds the
width of the binary pivot. -/
def lowBits {b r k : ℕ} (le : k ≤ b*r) : Fin k ↪ Output b r :=
  (Fin.castLEEmb le).trans (bitIndex b r).symm.toEmbedding

theorem lowBits_val {b r k : ℕ} (le : k ≤ b*r) (j : Fin k) :
    b*(lowBits le j).1.val + (lowBits le j).2.val = j.val := by
  rw [← bitIndex_val]
  change (bitIndex b r ((bitIndex b r).symm (Fin.castLE le j))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem wordValue_binary_low {b r k : ℕ} (le : k ≤ b*r) (x : Output b r → Bool) :
    (Catalyst.Encoding.binary k).symm (x ∘ lowBits le) =
      (RadixNode.wordValue x : ZMod (2 ^ k)) := by
  apply (Catalyst.Encoding.binary k).injective
  rw [Equiv.apply_symm_apply]
  funext j
  rw [← WeightProbe.toWord_bits, ← BitVec.testBit_toNat, WeightProbe.toWord_val, ZMod.val_natCast]
  simp only [Nat.testBit_mod_two_pow, j.isLt, decide_true, Bool.true_and, Function.comp_apply]
  rw [← lowBits_val le j, RadixNode.wordValue_bit]

theorem rootValue_binary_low_sum {b r k : ℕ} (le : k ≤ b*r) (h : ℕ)
    (x : Leaf b r h → Bool) :
    (Catalyst.Encoding.binary k).symm (rootValue h x ∘ lowBits le) =
      ZMod.castHom (show 2^k ∣ (2^b)^r by rw [← pow_mul]; exact pow_dvd_pow 2 le)
        (ZMod (2 ^ k)) (total h x) := by
  rw [wordValue_binary_low, ← rootValue_sum, map_natCast]

/-- The inverse action of subtracting the root into the pivot. This
is the pullback to use on arbitrary input amplitudes. -/
def pivotPullback {b r k h : ℕ} (le : k ≤ b*r)
    (v : Leaf b r h ⊕ Fin k → Bool) : Leaf b r h ⊕ Fin k → Bool :=
  let e := Catalyst.Encoding.binary k
  Sum.elim (v ∘ Sum.inl) (e (e.symm (v ∘ Sum.inr) +
    e.symm (rootValue h (v ∘ Sum.inl) ∘ lowBits le)))

theorem pivot_addition {b r k h : ℕ} (le : k ≤ b*r) (v : Leaf b r h ⊕ Fin k → Bool) :
    Subtraction.addition
      (Sum.elim (rootValue h (v ∘ Sum.inl) ∘ lowBits le) (v ∘ Sum.inr)) =
      Sum.elim (rootValue h (v ∘ Sum.inl) ∘ lowBits le) (pivotPullback le v ∘ Sum.inr) := by
  let e := Catalyst.Encoding.binary k
  let rootWord := rootValue h (v ∘ Sum.inl) ∘ lowBits le
  let pivotWord := v ∘ Sum.inr
  have enc (u t : ZMod (2^k)) :
      SubtractionPreparation.encode (WeightProbe.toWord k u) (WeightProbe.toWord k t) =
        Sum.elim (e u) (e t) := by
    funext i
    cases i <;> exact WeightProbe.toWord_bits _ _ _
  calc
    _ = Subtraction.addition (SubtractionPreparation.encode
        (WeightProbe.toWord k (e.symm rootWord)) (WeightProbe.toWord k (e.symm pivotWord))) := by
      rw [enc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    _ = _ := by
      rw [Subtraction.addition_correct, ← WeightProbe.toWord_add, enc, Equiv.apply_symm_apply]
      rfl

theorem supplied_from_node {b r : ℕ} (h : ℕ)
    (R S : Paper.Composition.Register) (σ : Ket R.Wire)
    (n : Program ((Digits b r ⊕ Output b r) ⊕ R.Wire))
    (q : Program (R.Wire ⊕ S.Wire))
    (hn : ∀ ψ, run n (tensor ψ σ) = tensor (ψ ∘ RadixNode.radixMove) σ)
    (hq : run q (NativeBank.basis (fun _ => false)) =
      tensor σ (NativeBank.basis (fun _ => false))) :
    ∃ (a t : Paper.Composition.Register) (ρ : Ket a.Wire)
      (p : Program ((Leaf b r h ⊕ Output b r) ⊕ a.Wire)) (u : Program (a.Wire ⊕ t.Wire)),
      depth p ≤ 5 * (h * depth n) + 1 ∧ depth u ≤ depth q ∧
      Fintype.card a.Wire = Fintype.card (Scratch b r h) + nodes (2^b) h * Fintype.card R.Wire ∧
      Fintype.card t.Wire = nodes (2^b) h * Fintype.card S.Wire ∧
      (∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ xorRoot) ρ) ∧
      run u (NativeBank.basis (fun _ => false)) = tensor ρ (NativeBank.basis (fun _ => false)) := by
  classical
  let E : Paper.Composition.Register := ⟨Empty, inferInstance, inferInstance⟩
  let P (level : ℕ) (a : Paper.Composition.Register) (ρ : Ket a.Wire) :=
    ∃ (t : Paper.Composition.Register) (u : Program (a.Wire ⊕ t.Wire)),
      depth u ≤ depth q ∧ Fintype.card t.Wire = nodes (2^b) level * Fintype.card S.Wire ∧
      run u (NativeBank.basis (fun _ => false)) =
        tensor ρ (NativeBank.basis (fun _ => false))
  have zeros {X Y : Type} : tensor (NativeBank.basis (fun _ : X => false))
      (NativeBank.basis (fun _ : Y => false)) = NativeBank.basis (fun _ => false) := by
    rw [← NativeBank.tensor_basis]
    congr 1
    funext i
    cases i <;> rfl
  have trivialPrep (a : Paper.Composition.Register) :
      run ([] : Program (a.Wire ⊕ E.Wire)) (NativeBank.basis (fun _ => false)) =
        tensor (NativeBank.basis (fun _ => false)) (NativeBank.basis (fun _ => false)) := by
    rw [run_nil, zeros]
  have base : P 0 E (fun _ => 1) := by
    have e : (fun _ => 1 : Ket E.Wire) = NativeBank.basis (fun _ => false) := by
      funext x
      simp [NativeBank.basis, show x = (fun _ => false) by funext i; exact i.elim]
    rw [e]
    exact ⟨E, [], Nat.zero_le _, by simp [E, nodes], trivialPrep E⟩
  have step (level : ℕ) (a : Paper.Composition.Register) (ρ : Ket a.Wire) (ha : P level a ρ) :
      P (level+1) ⟨(Σ _ : Fin (2^b), a.Wire) ⊕ R.Wire, inferInstance, inferInstance⟩
        (tensor (ParallelKetFamilies.productKet (fun _ : Fin (2^b) => ρ)) σ) := by
    obtain ⟨t,u,du,wu,eu⟩ := ha
    obtain ⟨v,dv,ev⟩ := ParallelKetFamilies.prepare_family (I := Fin (2^b))
      (fun _ => u) (fun _ => ρ) (depth q) (fun _ => du) (fun _ => eu)
    obtain ⟨z,dz,ez⟩ := ParallelKetFamilies.prepare_pair v q _ σ ev hq
    refine ⟨⟨(Σ _ : Fin (2^b), t.Wire) ⊕ S.Wire, inferInstance, inferInstance⟩,
      z, dz.le.trans (max_le dv le_rfl), ?_, ez⟩
    simp only [Fintype.card_sum, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, nodes, wu]
    ring
  obtain ⟨a,ρ,c,e,⟨t,u,du,wu,eu⟩,dc,wc,ec,value⟩ :=
    compute_with_invariant h R σ n hn P base step
  obtain ⟨p,dp,ep⟩ := read_root a ρ c e ec value
  let Z : Paper.Composition.Register := ⟨Scratch b r h,inferInstance,inferInstance⟩
  let φ : Ket (Scratch b r h ⊕ a.Wire) :=
    tensor (NativeBank.basis (fun _ => false)) ρ
  obtain ⟨v,dv,ev⟩ := ParallelKetFamilies.prepare_pair [] u _ ρ (trivialPrep Z) eu
  let a' : Paper.Composition.Register := ⟨Scratch b r h ⊕ a.Wire,inferInstance,inferInstance⟩
  let t' : Paper.Composition.Register := ⟨E.Wire ⊕ t.Wire,inferInstance,inferInstance⟩
  refine ⟨a',t',φ,p,v,dp.trans ?_,dv.le.trans (max_le (Nat.zero_le _) du),?_,?_,ep,ev⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left 5 dc) 1
  · change Fintype.card (Scratch b r h ⊕ a.Wire) = _
    rw [Fintype.card_sum, wc]
  · change Fintype.card (Empty ⊕ t.Wire) = _
    rw [Fintype.card_sum, Fintype.card_empty, zero_add, wu]

/-- A clean preparer for the node resource suffices for a clean tree. All
copies of the resource are prepared in parallel and erased after use. -/
theorem circuit_from_node {b r : ℕ} (h : ℕ)
    (R S : Paper.Composition.Register) (σ : Ket R.Wire)
    (n : Program ((Digits b r ⊕ Output b r) ⊕ R.Wire))
    (q : Program (R.Wire ⊕ S.Wire))
    (hn : ∀ ψ, run n (tensor ψ σ) = tensor (ψ ∘ RadixNode.radixMove) σ)
    (hq : run q (NativeBank.basis (fun _ => false)) =
      tensor σ (NativeBank.basis (fun _ => false))) :
    ∃ (a : Paper.Composition.Register) (p : Program ((Leaf b r h ⊕ Output b r) ⊕ a.Wire)),
      depth p ≤ 5 * (h * depth n) + 1 + 5 * depth q ∧
      Fintype.card a.Wire = Fintype.card (Scratch b r h) +
        nodes (2^b) h * (Fintype.card R.Wire + Fintype.card S.Wire) ∧
      ∀ ψ, run p (tensor ψ (NativeBank.basis (fun _ => false))) =
        tensor (ψ ∘ xorRoot) (NativeBank.basis (fun _ => false)) := by
  obtain ⟨a,t,ρ,p,u,dp,du,wa,wt,ep,eu⟩ := supplied_from_node h R S σ n q hn hq
  obtain ⟨out,dout,eout⟩ := RadixNode.prepare_use_erase p u ρ (· ∘ xorRoot) eu ep
  refine ⟨a.sum t,out,?_,?_,eout⟩
  · rw [dout]
    exact Nat.add_le_add dp (Nat.mul_le_mul_left 5 du)
  · change Fintype.card (a.Wire ⊕ t.Wire) = _
    simp only [Fintype.card_sum, wa, wt, Nat.mul_add, Nat.add_assoc]


theorem leaf_card (b r h : ℕ) :
    Fintype.card (Leaf b r h) = (2^b)^h * (r*b) := by
  induction h with
  | zero =>
    change Fintype.card (Fin r × Fin b) = (2^b)^0 * (r*b)
    simp [Fintype.card_prod]
  | succ h ih =>
    change Fintype.card (Σ _ : Fin (2^b), Leaf b r h) = _
    simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, ih, pow_succ']
    ring

theorem wire_card (b r h : ℕ) :
    Fintype.card (Wire b r h) = ((2^b)^h + nodes (2^b) h) * (r*b) := by
  induction h with
  | zero =>
    change Fintype.card (Fin r × Fin b) = ((2^b)^0 + nodes (2^b) 0) * (r*b)
    simp [Fintype.card_prod, nodes]
  | succ h ih =>
    change Fintype.card ((Σ _ : Fin (2^b), Wire b r h) ⊕ Output b r) = _
    simp only [Output, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, ih, pow_succ', nodes]
    ring

theorem scratch_card (b r h : ℕ) : Fintype.card (Scratch b r h) = nodes (2^b) h * (r*b) := by
  have e := Fintype.card_congr (split (b := b) (r := r) h)
  rw [Fintype.card_sum, leaf_card, wire_card, Nat.add_mul] at e
  exact Nat.add_left_cancel e

/-- Width for the padded summation tree. Each internal node contributes
one reusable column resource and one clean carry/result register. -/
theorem circuit_width :
    ∃ C E : ℕ, ∀ b r h,
      ∃ (a : Paper.Composition.Register) (ρ : Ket a.Wire)
        (p : Program ((Leaf b r h ⊕ Output b r) ⊕ (Scratch b r h ⊕ a.Wire))),
        depth p ≤ 5 * (h * (5 * (r * (30 * Manuscript.depthBound + 119)) + 1)) + 1 ∧
        Fintype.card ((Leaf b r h ⊕ Output b r) ⊕ (Scratch b r h ⊕ a.Wire)) ≤
          ((2^b)^h + nodes (2^b) h + 1) * (r*b) +
            nodes (2^b) h * (((r+1)*b + r*b) + C*(2^b+4)^E) ∧
        ∀ ψ : Ket (Leaf b r h ⊕ Output b r),
          run p (tensor ψ (tensor (NativeBank.basis (fun _ => false)) ρ)) =
            tensor (ψ ∘ xorRoot) (tensor (NativeBank.basis (fun _ => false)) ρ) := by
  obtain ⟨C,E,H⟩ := RadixNode.circuit_polynomial
  refine ⟨C,E,fun b r h => ?_⟩
  obtain ⟨w,n,d,width,act⟩ := H b r
  let R : Paper.Composition.Register :=
    ⟨RadixNode.Scratch b r ⊕ RadixColumn.Resource w,inferInstance,inferInstance⟩
  obtain ⟨a,ρ,p,e,dp,ap,ep,value⟩ := compute_with h R _ n act
  obtain ⟨q,dq,eq⟩ := read_root a ρ p e ep value
  refine ⟨a,ρ,q,dq.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (dp.trans
      (Nat.mul_le_mul_left _ d))) _), ?_, eq⟩
  have hR : Fintype.card R.Wire ≤ ((r+1)*b + r*b) + C*(2^b+4)^E := by
    change Fintype.card (RadixNode.Scratch b r ⊕ RadixColumn.Resource w) ≤ _
    simp only [RadixNode.Scratch, Output, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at width ⊢
    exact Nat.add_le_add_left width _
  simp only [Fintype.card_sum, leaf_card, scratch_card]
  rw [show Fintype.card (Output b r) = r*b by simp [Output, Fintype.card_prod], ap]
  have hA := Nat.mul_le_mul_left (nodes (2^b) h) hR
  calc
    _ = ((2^b)^h + nodes (2^b) h + 1) * (r*b) +
        nodes (2^b) h * Fintype.card R.Wire := by ring
    _ ≤ _ := Nat.add_le_add_left hA _

/-- A single arity of clean child cosets suffices to implement a clean
summation tree, with an explicit count of the child workspaces. -/
theorem circuit_from_child_cosets :
    ∃ C E : ℕ, ∀ b r h D (A : RadixColumn.Site b → Paper.Composition.Register)
      (p : (s : RadixColumn.Site b) → Program
        (WeightProbe.Coset (RadixColumn.Size b) s.2.val ⊕ (A s).Wire)),
      (∀ s, depth (p s) ≤ D) →
      (∀ s, run (p s) (NativeBank.basis (fun _ => false)) =
        tensor (SumCoset.signed (RadixColumn.Size b + 1) s.2.val)
          (NativeBank.basis (fun _ => false))) →
      ∃ (a : Paper.Composition.Register) (q : Program ((Leaf b r h ⊕ Output b r) ⊕ a.Wire)),
        depth q ≤ 5 * (h * (5 * (r * (30 * Manuscript.depthBound + 119)) + 1)) + 1 + 5 * D ∧
        Fintype.card a.Wire ≤ nodes (2^b) h *
          (r*b + ((r+1)*b + r*b) + C*(2^b+4)^E + ∑ s, Fintype.card (A s).Wire) ∧
        ∀ ψ, run q (tensor ψ (NativeBank.basis (fun _ => false))) =
          tensor (ψ ∘ xorRoot) (NativeBank.basis (fun _ => false)) := by
  obtain ⟨C,E,H⟩ := RadixNode.circuit_polynomial
  refine ⟨C,E,fun b r h D A p dp ep => ?_⟩
  obtain ⟨w,n,dn,wn,en⟩ := H b r
  classical
  let R : Paper.Composition.Register :=
    ⟨RadixNode.Scratch b r ⊕ RadixColumn.Resource w,inferInstance,inferInstance⟩
  let S : Paper.Composition.Register :=
    ⟨Empty ⊕ (Σ s : RadixColumn.Site b, (A s).Wire),inferInstance,inferInstance⟩
  obtain ⟨v,dv,ev⟩ := RadixColumn.prepare_resource w A p D dp ep
  have ez :
      run ([] : Program (RadixNode.Scratch b r ⊕ Empty)) (NativeBank.basis (fun _ => false)) =
        tensor (NativeBank.basis (fun _ => false)) (NativeBank.basis (fun _ => false)) := by
    rw [run_nil, ← NativeBank.tensor_basis]
    congr 1
    funext i
    cases i <;> rfl
  obtain ⟨u,du,eu⟩ := ParallelKetFamilies.prepare_pair [] v _ _ ez ev
  obtain ⟨a,q,dq,wq,eq⟩ := circuit_from_node h R S _ n u en eu
  have uD : depth u ≤ D := du.le.trans (max_le (Nat.zero_le _) dv)
  refine ⟨a,q,dq.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ uD)), ?_, eq⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dn)) 1
  · rw [wq, scratch_card, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have hR : Fintype.card R.Wire ≤ ((r+1)*b + r*b) + C*(2^b+4)^E := by
      change Fintype.card (RadixNode.Scratch b r ⊕ RadixColumn.Resource w) ≤ _
      simp only [RadixNode.Scratch, Output, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at wn ⊢
      exact Nat.add_le_add_left wn _
    have hS : Fintype.card S.Wire = ∑ s, Fintype.card (A s).Wire := by
      simp [S, Fintype.card_sum, Fintype.card_sigma]
    rw [hS, ← Nat.add_assoc]
    simpa only [Nat.add_assoc] using Nat.add_le_add_right (Nat.add_le_add_left hR (r*b)) (∑ s, Fintype.card (A s).Wire)

set_option synthInstance.maxSize 2048 in
/-- Compute the root, subtract its low bits into the pivot, and erase
the root. The leaf and pivot kets may be entangled. -/
theorem subtract_root_with {b r k h : ℕ} (le : k ≤ b*r) (A : Paper.Composition.Register)
    (p : Program ((Leaf b r h ⊕ Output b r) ⊕ A.Wire))
    (B : Paper.Composition.Register) (sub : Program (SubtractionPreparation.Words k ⊕ B.Wire))
    (esub : ∀ ψ, run sub (cleanInput ψ) = cleanInput (ψ ∘ Subtraction.addition))
    (ρ : Ket A.Wire)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ xorRoot) ρ) :
    ∃ (q : Program ((Leaf b r h ⊕ Fin k) ⊕ (Output b r ⊕ (A.Wire ⊕ B.Wire)))),
      depth q ≤ 2 * depth p + depth sub ∧
      ∀ ψ, run q (tensor ψ (tensor (NativeBank.basis (fun _ => false))
        (tensor ρ (NativeBank.basis (fun _ => false))))) =
          tensor (ψ ∘ pivotPullback le) (tensor (NativeBank.basis (fun _ => false))
            (tensor ρ (NativeBank.basis (fun _ => false)))) := by
  let L := Leaf b r h
  let O := Output b r
  let P := Fin k
  let W := (L ⊕ O) ⊕ P
  let f (v : W → Bool) : W → Bool := Sum.elim (xorRoot (v ∘ Sum.inl)) (v ∘ Sum.inr)
  obtain ⟨read, dr, er⟩ := RadixNode.with_spectator (J := Fin k) p xorRoot ρ hp
  have readAct (ψ : Ket W) : run read (tensor ψ ρ) = tensor (ψ ∘ f) ρ := er ψ
  let embed : SubtractionPreparation.Words k ↪ W :=
    ⟨Sum.elim (fun j => .inl (.inr (lowBits le j))) Sum.inr, by
      intro i j e
      rcases i with i|i <;> rcases j with j|j
      · exact congrArg Sum.inl ((lowBits le).injective (Sum.inr.inj (Sum.inl.inj e)))
      · cases e
      · cases e
      · exact congrArg Sum.inr (Sum.inr.inj e)⟩
  have esub' : ∀ ψ, run sub (tensor ψ (NativeBank.basis (fun _ => false))) =
      tensor (ψ ∘ Subtraction.addition) (NativeBank.basis (fun _ => false)) := by
    intro ψ
    simpa only [clean_tensor] using esub ψ
  obtain ⟨mid,g,dm,on,off,midAct⟩ := RadixNode.place embed sub Subtraction.addition _ esub'
  have onFirst (v : W → Bool) : g v ∘ Sum.inl = v ∘ Sum.inl := by
    classical
    funext i
    by_cases hit : Sum.inl i ∈ Set.range embed
    · obtain ⟨j,e⟩ := hit
      rcases j with j|j
      · have q := congrFun (on v) (.inl j)
        have u := Subtraction.addition_left (v ∘ embed) j
        change embed (.inl j) = Sum.inl i at e
        exact (congrArg (g v) e).symm.trans (q.trans (u.trans (congrArg v e)))
      · cases e
    · exact off _ _ hit
  have fTwice (v : W → Bool) : f (f v) = v := by
    funext j
    rcases j with (j|j)|j
    · rfl
    · let d := rootValue h (fun i : L => v (.inl (.inl i))) j
      change xor (xor (v (.inl (.inr j))) d) d = _
      cases d <;> cases v (.inl (.inr j)) <;> rfl
    · rfl
  let before : Program (((Leaf b r h ⊕ Output b r) ⊕ Fin k) ⊕
      (A.Wire ⊕ B.Wire)) := onSharedData read mid
  let after : Program (((Leaf b r h ⊕ Output b r) ⊕ Fin k) ⊕
      (A.Wire ⊕ B.Wire)) :=
    onSharedData read ([] : Program (((Leaf b r h ⊕ Output b r) ⊕ Fin k) ⊕ B.Wire))
  let core : Program (((Leaf b r h ⊕ Output b r) ⊕ Fin k) ⊕
      (A.Wire ⊕ B.Wire)) := before ++ after
  let σ : Ket (A.Wire ⊕ B.Wire) :=
    tensor ρ (NativeBank.basis (fun _ => false))
  have coreAct (ψ : Ket W) :
      run core (tensor ψ σ) = tensor (ψ ∘ f ∘ g ∘ f) σ := by
    dsimp only [core, before, after, σ]
    rw [run_append, RadixNode.onSharedData_supplied _ _ _ _ _ _ readAct midAct]
    exact RadixNode.onSharedData_supplied _ _ _ id _ _ readAct (fun _ => run_nil _) _
  let e : ((Leaf b r h ⊕ Fin k) ⊕ (Output b r ⊕ (A.Wire ⊕ B.Wire))) ≃
      (((Leaf b r h ⊕ Output b r) ⊕ Fin k) ⊕ (A.Wire ⊕ B.Wire)) :=
    (Equiv.sumAssoc (L ⊕ P) O (A.Wire ⊕ B.Wire)).symm.trans
      (Equiv.sumCongr
        ((Equiv.sumAssoc L P O).trans ((Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm P O)).trans
          (Equiv.sumAssoc L O P).symm)) (Equiv.refl _))
  let q := core.map (Layer.rename e.symm.toEmbedding)
  refine ⟨q,?_,?_⟩
  · have d : depth q = depth before + depth after := by simp [q, core, depth]
    have db : depth before = depth read + depth mid := onSharedData_depth read mid
    have da : depth after = depth read :=
      (onSharedData_depth read ([] : Program (((Leaf b r h ⊕ Output b r) ⊕ Fin k) ⊕
        B.Wire))).trans (Nat.add_zero _)
    rw [d, db, da, dm, dr]
    omega
  · intro ψ
    let ψ' : Ket W := fun v =>
      if (∀ j : O, v (.inl (.inr j)) = false) then
        ψ (Sum.elim (fun j => v (.inl (.inl j))) (v ∘ Sum.inr)) else 0
    let τ : Ket (Output b r ⊕ (A.Wire ⊕ B.Wire)) :=
      tensor (NativeBank.basis (fun _ => false)) σ
    have placeKet (χ : Ket (Leaf b r h ⊕ Fin k)) :
        relabel e (tensor χ τ) = tensor (fun v : W → Bool =>
          if (∀ j : O, v (.inl (.inr j)) = false) then
            χ (Sum.elim (fun j => v (.inl (.inl j))) (v ∘ Sum.inr)) else 0) σ := by
      classical
      funext v
      let root : Output b r → Bool := fun j => v (.inl (.inl (.inr j)))
      let work := v ∘ Sum.inr
      let data : Leaf b r h ⊕ Fin k → Bool :=
        Sum.elim (fun j => v (.inl (.inl (.inl j)))) (fun j => v (.inl (.inr j)))
      have eqData : (v ∘ e) ∘ Sum.inl = data := by
        funext j
        cases j <;> rfl
      unfold relabel tensor
      rw [eqData]
      change χ data * (NativeBank.basis (fun _ => false) root * σ work) =
        (if ∀ j, root j = false then χ data else 0) * σ work
      by_cases good : ∀ j, root j = false
      · have hb : root = (fun _ => false) := funext good
        simp only [NativeBank.basis, ite_eq_left good, ite_eq_left hb, one_mul]
      · have hb : root ≠ (fun _ => false) := fun h => good (congrFun h)
        simp only [NativeBank.basis, ite_eq_right good, ite_eq_right hb, zero_mul, mul_zero]
    change run q (tensor ψ τ) = tensor (ψ ∘ pivotPullback le) τ
    have cancel (χ : Ket (Leaf b r h ⊕ Fin k)) :
        relabel e.symm (relabel e (tensor χ τ)) = tensor χ τ := by
      funext v
      simp [relabel, Function.comp_def]
    rw [← cancel ψ, ← cancel (ψ ∘ pivotPullback le), placeKet, placeKet]
    dsimp only [q]
    rw [rename_run, coreAct]
    apply congrArg (fun χ => relabel e.symm (tensor χ σ))
    funext v
    have same : (f (g (f v))) ∘ Sum.inl = v ∘ Sum.inl := by
      change xorRoot (g (f v) ∘ Sum.inl) = v ∘ Sum.inl
      rw [onFirst]
      exact congrArg (· ∘ Sum.inl) (fTwice v)
    have clear : (∀ j : O, (f (g (f v))) (.inl (.inr j)) = false) ↔
        ∀ j : O, v (.inl (.inr j)) = false := by simp [show ∀ j : O,
          (f (g (f v))) (.inl (.inr j)) = v (.inl (.inr j)) from fun j => congrFun same (.inr j)]
    change ψ' (f (g (f v))) = _
    simp only [ψ', clear]
    split
    · rename_i zero
      apply congrArg ψ
      funext j
      rcases j with j|j
      · exact congrFun same (.inl j)
      · have inputs : f v ∘ embed =
            Sum.elim (rootValue h (fun j : L => v (.inl (.inl j))) ∘ lowBits le) (v ∘ Sum.inr) := by
          funext j
          rcases j with j|j
          · let root := rootValue h (fun i : L => v (.inl (.inl i))) (lowBits le j)
            change xor (v (.inl (.inr (lowBits le j)))) root = root
            rw [zero, Bool.false_xor]
          · rfl
        have e := congrFun (on (f v)) (.inr j)
        rw [inputs] at e
        have arith := congrFun
          (pivot_addition le (Sum.elim (fun j : L => v (.inl (.inl j))) (v ∘ Sum.inr))) (.inr j)
        exact e.trans arith
    · rfl


set_option synthInstance.maxSize 2048 in
/-- Use the ordinary subtractor while preserving the tree resource. -/
theorem subtract_root_supplied {b r k h : ℕ} (le : k ≤ b*r) (A : Paper.Composition.Register)
    (p : Program ((Leaf b r h ⊕ Output b r) ⊕ A.Wire))
    (ρ : Ket A.Wire)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ xorRoot) ρ) :
    ∃ (q : Program ((Leaf b r h ⊕ Fin k) ⊕ (Output b r ⊕ (A.Wire ⊕ Subtraction.InPlaceWork k)))),
      depth q ≤ 2 * depth p + Subtraction.depthBound k ∧
      ∀ ψ, run q (tensor ψ (tensor (NativeBank.basis (fun _ => false))
        (tensor ρ (NativeBank.basis (fun _ => false))))) =
          tensor (ψ ∘ pivotPullback le) (tensor (NativeBank.basis (fun _ => false))
            (tensor ρ (NativeBank.basis (fun _ => false)))) := by
  obtain ⟨sub,ds,_,es⟩ := Subtraction.inplace k
  let B : Paper.Composition.Register := ⟨Subtraction.InPlaceWork k,inferInstance,inferInstance⟩
  obtain ⟨q,d,e⟩ := subtract_root_with le A p B sub es ρ hp
  exact ⟨q,d.trans (Nat.add_le_add_left ds _),e⟩


set_option synthInstance.maxSize 2048 in
theorem subtract_root {b r k h : ℕ} (le : k ≤ b*r) (A : Paper.Composition.Register)
    (p : Program ((Leaf b r h ⊕ Output b r) ⊕ A.Wire))
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ xorRoot)) :
    ∃ (a : Paper.Composition.Register) (q : Program ((Leaf b r h ⊕ Fin k) ⊕ a.Wire)),
      depth q ≤ 2 * depth p + Subtraction.depthBound k ∧
      Fintype.card a.Wire ≤ r*b + Fintype.card A.Wire +
        Subtraction.widthBudget k ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (ψ ∘ pivotPullback le) := by
  obtain ⟨q,d,e⟩ := subtract_root_supplied le A p (NativeBank.basis (fun _ => false))
    (fun ψ => by simpa only [clean_tensor] using hp ψ)
  let a : Paper.Composition.Register := ⟨Output b r ⊕ (A.Wire ⊕ Subtraction.InPlaceWork k),
    inferInstance, inferInstance⟩
  refine ⟨a,q,d,?_,fun ψ => ?_⟩
  · change Fintype.card (Output b r ⊕ (A.Wire ⊕ Subtraction.InPlaceWork k)) ≤ _
    have width := Subtraction.width_bound k
    simp only [Output, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at *
    omega
  · simpa only [clean_tensor, ParallelKetFamilies.tensor_zero_basis] using e ψ

end
end DepthReduction.Exact.SumTree
