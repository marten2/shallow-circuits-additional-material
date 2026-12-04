module

public import DepthReduction.Exact.SumTree

/-! # Padded binary leaves for the radix summation tree -/

@[expose] public section

namespace DepthReduction.Exact.SumTree

open Circuit BigOperators
open RadixNode (Output)

noncomputable section

def leafWords (b r : ℕ) : (h : ℕ) → (Fin ((2^b)^h) × Output b r) ≃ Leaf b r h
  | 0 => ⟨Prod.snd, fun j => (0,j), by
      rintro ⟨i,j⟩
      apply Prod.ext
      · apply Fin.ext
        have hi := i.isLt
        simp only [pow_zero] at hi
        exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)).symm
      · rfl, fun _ => rfl⟩
  | h+1 =>
    let child : Fin ((2^b)^(h+1)) ≃ Fin (2^b) × Fin ((2^b)^h) :=
      (finCongr (pow_succ' (2^b) h)).trans finProdFinEquiv.symm
    (Equiv.prodCongr child (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight (fun _ => leafWords b r h))))

theorem total_words {b r : ℕ} (h : ℕ) (x : Leaf b r h → Bool) :
    total h x = ∑ i : Fin ((2^b)^h), (RadixNode.wordValue (fun j => x (leafWords b r h (i,j))) :
      ZMod ((2^b)^r)) := by
  induction h with
  | zero =>
    change (RadixNode.wordValue x : ZMod ((2^b)^r)) =
      ∑ _ : Fin 1, (RadixNode.wordValue x : ZMod ((2^b)^r))
    rw [Fin.sum_univ_one]
  | succ h ih =>
    let e : Fin ((2^b)^(h+1)) ≃ Fin (2^b) × Fin ((2^b)^h) :=
      (finCongr (pow_succ' (2^b) h)).trans finProdFinEquiv.symm
    rw [← e.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    unfold total
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    apply Finset.sum_congr rfl
    intro j _
    have idx : e (e.symm (i,j)) = (i,j) := e.apply_symm_apply _
    have step (u : Output b r) :
        leafWords b r (h+1) (e.symm (i,j),u) = ⟨i,leafWords b r h (j,u)⟩ := by
      change (⟨(e (e.symm (i,j))).1,
        leafWords b r h ((e (e.symm (i,j))).2,u)⟩ : Leaf b r (h+1)) = _
      rw [idx]
    simp_rw [step]

theorem rootValue_leafWords {b r k : ℕ} (le : k ≤ b*r) (h : ℕ) (x : Leaf b r h → Bool) :
    (Catalyst.Encoding.binary k).symm (rootValue h x ∘ lowBits le) =
      ∑ i : Fin ((2^b)^h), (Catalyst.Encoding.binary k).symm
        (fun j => x (leafWords b r h (i,lowBits le j))) := by
  rw [rootValue_binary_low_sum, total_words, map_sum]
  simp_rw [map_natCast]
  apply Finset.sum_congr rfl
  intro i _
  exact (wordValue_binary_low le (fun j => x (leafWords b r h (i,j)))).symm

def paddedLeaves {b r h s k : ℕ} (_le : k ≤ b*r) (x : Fin s × Fin k → Bool)
    (j : Leaf b r h) : Bool :=
  let ij := (leafWords b r h).symm j
  if rows : ij.1.val < s then
    if cols : (bitIndex b r ij.2).val < k then
      x (⟨ij.1.val,rows⟩,⟨(bitIndex b r ij.2).val,cols⟩)
    else false
  else false

theorem paddedLeaves_low {b r h s k : ℕ} (le : k ≤ b*r) (x : Fin s × Fin k → Bool)
    (i : Fin ((2^b)^h)) (j : Fin k) :
    paddedLeaves le x (leafWords b r h (i,lowBits le j)) =
      if hi : i.val < s then x (⟨i.val,hi⟩,j) else false := by
  have e : (bitIndex b r (lowBits le j)).val = j.val := (bitIndex_val _).trans (lowBits_val le j)
  simp [paddedLeaves, e, j.isLt]

/-- Zero padding in either dimension leaves the binary sum unchanged. -/
theorem rootValue_padded {b r h s k : ℕ} (le : k ≤ b*r) (fit : s ≤ (2^b)^h)
    (x : Fin s × Fin k → Bool) :
    (Catalyst.Encoding.binary k).symm (rootValue h (paddedLeaves le x) ∘ lowBits le) =
      ∑ i : Fin s, (Catalyst.Encoding.binary k).symm (fun j => x (i,j)) := by
  classical
  rw [rootValue_leafWords]
  let f (i : Fin ((2^b)^h)) := (Catalyst.Encoding.binary k).symm
    (fun j => paddedLeaves le x (leafWords b r h (i,lowBits le j)))
  change (∑ i, f i) = _
  let live := Finset.univ.map (Fin.castLEEmb fit)
  have liveSum : (∑ i ∈ live, f i) =
      ∑ i : Fin s, (Catalyst.Encoding.binary k).symm (fun j => x (i,j)) := by
    rw [show live = _ from rfl, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (Catalyst.Encoding.binary k).symm
    funext j
    simp [paddedLeaves_low, i.isLt]
  rw [← liveSum]
  symm
  apply Finset.sum_subset (Finset.subset_univ live)
  intro i _ none
  have nh : ¬ i.val < s := by
    intro hj
    exact none (Finset.mem_map.mpr ⟨⟨i.val,hj⟩,Finset.mem_univ _,Fin.ext rfl⟩)
  apply (Catalyst.Encoding.binary k).injective
  rw [show (Catalyst.Encoding.binary k) (f i) = _ from Equiv.apply_symm_apply _ _]
  funext j
  rw [paddedLeaves_low, dite_eq_right nh, ← WeightProbe.toWord_bits, WeightProbe.toWord_zero]
  simp


/-- Lay out the pivot and the padded nonpivot words on the tree registers. -/
def padPivot {b r h s k : ℕ} (le : k ≤ b*r) (v : Fin (s+1) × Fin k → Bool) :
    Leaf b r h ⊕ Fin k → Bool :=
  Sum.elim (paddedLeaves le (fun i => v (i.1.succ,i.2))) (fun j => v (0,j))

/-- The native pivot circuit's pullback on padded basis words agrees
with the permutation used by signed coset preparation. -/
theorem pivotPullback_padded {b r h s k : ℕ} (le : k ≤ b*r) (fit : s ≤ (2^b)^h)
    (v : Fin (s+1) × Fin k → Bool) :
    pivotPullback le (padPivot le v : Leaf b r h ⊕ Fin k → Bool) =
      padPivot le ((SumCosetPrep.perm s k).symm v) := by
  let t := (SumCosetPrep.perm s k).symm v
  let w := SumCoset.words (s+1) k
  let e := Catalyst.Encoding.binary k
  have transformed : w t = (SumCosetPrep.subtractTail s k).symm (w v) := by
    simp [t,w,SumCosetPrep.perm]
  have bits (x : Fin (s+1) × Fin k → Bool) (i : Fin (s+1)) :
      e (w x i) = fun j => x (i,j) :=
    e.apply_symm_apply _
  have tail (i : Fin s) (j : Fin k) : t (i.succ,j) = v (i.succ,j) := by
    have wt : w t i.succ = w v i.succ := by
      rw [transformed]
      rfl
    exact congrFun ((bits t i.succ).symm.trans ((congrArg (fun z => e z) wt).trans
      (bits v i.succ))) j
  have pivot : (fun j => t (0,j)) = e (w v 0 + ∑ i : Fin s, w v i.succ) := by
    rw [← bits t 0, transformed]
    rfl
  funext j
  rcases j with j|j
  · change paddedLeaves le (fun i : Fin s × Fin k => v (i.1.succ,i.2)) j =
      paddedLeaves le (fun i : Fin s × Fin k => t (i.1.succ,i.2)) j
    rw [show (fun i : Fin s × Fin k => t (i.1.succ,i.2)) =
      (fun i => v (i.1.succ,i.2)) from funext fun i => tail i.1 i.2]
  · change e (w v 0 + e.symm
      (rootValue h (paddedLeaves le (fun i : Fin s × Fin k => v (i.1.succ,i.2))) ∘ lowBits le)) j = t (0,j)
    rw [rootValue_padded le fit]
    exact congrFun pivot.symm j

/-- The parent register uses an initial segment of the tree's words and
of each word's bits, together with the entire pivot. -/
def parentEmbed {b r h s k : ℕ} (le : k ≤ b*r) (fit : s ≤ (2^b)^h) :
    (Fin (s+1) × Fin k) ↪ (Leaf b r h ⊕ Fin k) where
  toFun p := Fin.cases (Sum.inr p.2)
    (fun i => Sum.inl (leafWords b r h (Fin.castLE fit i,lowBits le p.2))) p.1
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ eq
    revert eq
    refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun u' => ?_) i' <;> intro eq
    · exact congrArg (fun j => (0,j)) (Sum.inr.inj eq)
    · cases eq
    · cases eq
    · have p := (leafWords b r h).injective (Sum.inl.inj eq)
      have a : u = u' := Fin.ext (congrArg (fun t => t.1.val) p)
      have c := (lowBits le).injective (congrArg Prod.snd p)
      exact Prod.ext (congrArg Fin.succ a) c

theorem padPivot_on {b r h s k : ℕ} (le : k ≤ b*r) (fit : s ≤ (2^b)^h)
    (v : Fin (s+1) × Fin k → Bool) (i : Fin (s+1) × Fin k) :
    padPivot le v (parentEmbed le fit i) = v i := by
  obtain ⟨i,j⟩ := i
  refine Fin.cases ?_ (fun a => ?_) i
  · rfl
  · change paddedLeaves le (fun p : Fin s × Fin k => v (p.1.succ,p.2))
      (leafWords b r h (Fin.castLE fit a,lowBits le j)) = _
    rw [paddedLeaves_low]
    simp [a.isLt]

theorem padPivot_off {b r h s k : ℕ} (le : k ≤ b*r) (fit : s ≤ (2^b)^h)
    (v : Fin (s+1) × Fin k → Bool) (i : Leaf b r h ⊕ Fin k)
    (outside : i ∉ Set.range (parentEmbed le fit)) : padPivot le v i = false := by
  rcases i with i|i
  · obtain ⟨⟨a,j⟩,rfl⟩ := (leafWords b r h).surjective i
    let m := bitIndex b r j
    change paddedLeaves le (fun p : Fin s × Fin k => v (p.1.succ,p.2)) _ = _
    unfold paddedLeaves
    rw [Equiv.symm_apply_apply]
    by_cases row : a.val < s
    · rw [dite_eq_left row]
      by_cases col : m.val < k
      · exfalso
        let u : Fin s := ⟨a.val,row⟩
        let t : Fin k := ⟨m.val,col⟩
        apply outside
        refine ⟨(u.succ,t),?_⟩
        have ea : Fin.castLE fit u = a := Fin.ext rfl
        have ej : lowBits le t = j := (bitIndex b r).injective (Fin.ext
          ((bitIndex_val _).trans ((lowBits_val le t).trans rfl)))
        change Sum.inl (leafWords b r h (Fin.castLE fit u,lowBits le t)) = _
        rw [ea,ej]
      · rw [dite_eq_right col]
    · rw [dite_eq_right row]
  · exact (outside ⟨(0,i),rfl⟩).elim

abbrev Padding {b r h s k : ℕ} (le : k ≤ b*r) (fit : s ≤ (2^b)^h) :=
  {w : Leaf b r h ⊕ Fin k // w ∉ Set.range (parentEmbed le fit)}

instance paddingDecidable {b r h s k : ℕ} (le : k ≤ b*r) (fit : s ≤ (2^b)^h) :
    DecidableEq (Padding le fit) := Classical.decEq _

instance paddingFinite {b r h s k : ℕ} (le : k ≤ b*r) (fit : s ≤ (2^b)^h) :
    Fintype (Padding le fit) := Fintype.ofFinite _

set_option synthInstance.maxSize 2048 in
theorem padded_pivot_supplied {b r h s k : ℕ} (le : k ≤ b*r) (fit : s ≤ (2^b)^h)
    (A : Paper.Composition.Register)
    (p : Program ((Leaf b r h ⊕ Fin k) ⊕ A.Wire))
    (ρ : Ket A.Wire)
    (act : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ pivotPullback le) ρ) :
    ∃ (q : Program ((Fin (s+1) × Fin k) ⊕ (Padding le fit ⊕ A.Wire))),
      depth q = depth p ∧
      (∀ ψ, run q (tensor ψ (tensor (NativeBank.basis (fun _ => false)) ρ)) =
        tensor (ψ ∘ (SumCosetPrep.perm s k).symm)
          (tensor (NativeBank.basis (fun _ => false)) ρ)) := by
  classical
  let U := Fin (s+1) × Fin k
  let W := Leaf b r h ⊕ Fin k
  let j : U ↪ W := parentEmbed le fit
  let C := Padding le fit
  let e : U ⊕ C ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl C)).trans
      (Equiv.sumCompl (· ∈ Set.range j))
  let E : (U ⊕ (C ⊕ A.Wire)) ≃ (W ⊕ A.Wire) :=
    (Equiv.sumAssoc U C A.Wire).symm.trans (Equiv.sumCongr e (Equiv.refl _))
  let q := p.map (Layer.rename E.symm.toEmbedding)
  refine ⟨q,List.length_map _,?_⟩
  let clear (v : W → Bool) := ∀ w : C, v w.val = false
  let lifted (ψ : Ket U) : Ket W := fun v => if clear v then ψ (v ∘ j) else 0
  let τ : Ket (C ⊕ A.Wire) := tensor (NativeBank.basis (fun _ => false)) ρ
  have packed (ψ : Ket U) : relabel E (tensor ψ τ) = tensor (lifted ψ) ρ := by
    funext v
    let χ : C → Bool := fun i => v (.inl i.val)
    let w := v ∘ Sum.inr
    let d := (v ∘ Sum.inl) ∘ j
    have data : (v ∘ E) ∘ Sum.inl = d := rfl
    unfold relabel tensor
    rw [data]
    change ψ d * (NativeBank.basis (fun _ => false) χ * ρ w) =
      (if clear (v ∘ Sum.inl) then ψ d else 0) * ρ w
    by_cases good : clear (v ∘ Sum.inl)
    · have h : χ = (fun _ => false) := funext good
      simp only [NativeBank.basis, ite_eq_left good, ite_eq_left h, one_mul]
    · have h : χ ≠ (fun _ => false) := fun z => good (congrFun z)
      simp only [NativeBank.basis, ite_eq_right good, ite_eq_right h, zero_mul, mul_zero]
  have action (ψ : Ket U) :
      lifted ψ ∘ pivotPullback le = lifted (ψ ∘ (SumCosetPrep.perm s k).symm) := by
    funext v
    have unchanged (i : C) : pivotPullback le v i.val = v i.val := by
      obtain ⟨i,hi⟩ := i
      rcases i with i|i
      · rfl
      · exact (hi ⟨(0,i),rfl⟩).elim
    have c' : clear (pivotPullback le v) ↔ clear v := by
      change (∀ i : C, pivotPullback le v i.val = false) ↔ (∀ i : C, v i.val = false)
      simp only [unchanged]
    change (if clear (pivotPullback le v) then ψ (pivotPullback le v ∘ j) else 0) =
      if clear v then (ψ ∘ (SumCosetPrep.perm s k).symm) (v ∘ j) else 0
    by_cases c : clear v
    · rw [ite_eq_left (c'.mpr c), ite_eq_left c]
      have layout : padPivot le (v ∘ j) = v := by
        funext i
        by_cases hit : i ∈ Set.range j
        · obtain ⟨u,rfl⟩ := hit
          exact padPivot_on le fit (v ∘ j) u
        · rw [padPivot_off le fit _ _ hit]
          exact (c ⟨i,hit⟩).symm
      apply congrArg ψ
      conv_lhs => rw [← layout, pivotPullback_padded le fit]
      exact funext fun i => padPivot_on le fit _ i
    · rw [ite_eq_right (fun H => c (c'.mp H)), ite_eq_right c]
  intro ψ
  have cancel (θ : Ket U) : relabel E.symm (relabel E (tensor θ τ)) = tensor θ τ := by
    funext v
    simp [relabel, Function.comp_def]
  change run q (tensor ψ τ) = tensor (ψ ∘ (SumCosetPrep.perm s k).symm) τ
  dsimp only [q]
  rw [← cancel ψ, packed, rename_run, act, action, ← packed, cancel]

set_option synthInstance.maxSize 2048 in
theorem padded_pivot {b r h s k : ℕ} (le : k ≤ b*r) (fit : s ≤ (2^b)^h)
    (A : Paper.Composition.Register)
    (p : Program ((Leaf b r h ⊕ Fin k) ⊕ A.Wire))
    (act : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ pivotPullback le)) :
    ∃ (a : Paper.Composition.Register) (q : Program ((Fin (s+1) × Fin k) ⊕ a.Wire)),
      depth q = depth p ∧
      Fintype.card a.Wire ≤ Fintype.card (Leaf b r h ⊕ Fin k) + Fintype.card A.Wire ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (ψ ∘ (SumCosetPrep.perm s k).symm) := by
  obtain ⟨q,d,e⟩ := padded_pivot_supplied le fit A p (NativeBank.basis (fun _ => false))
    (fun ψ => by simpa only [clean_tensor] using act ψ)
  let a : Paper.Composition.Register := ⟨Padding le fit ⊕ A.Wire,inferInstance,inferInstance⟩
  refine ⟨a,q,d,?_,fun ψ => ?_⟩
  · change Fintype.card (Padding le fit ⊕ A.Wire) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add_right (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) _
  · simpa only [clean_tensor, ParallelKetFamilies.tensor_zero_basis] using e ψ

/-- The clean parent permutation from smaller clean signed-coset
preparers, with the full padded-tree workspace accounted for. -/
theorem parent_step :
    ∃ C E : ℕ, ∀ b r h s k D, k ≤ b*r → s ≤ (2^b)^h →
      ∀ (A : RadixColumn.Site b → Paper.Composition.Register)
        (p : (t : RadixColumn.Site b) → Program
          (WeightProbe.Coset (RadixColumn.Size b) t.2.val ⊕ (A t).Wire)),
        (∀ t, depth (p t) ≤ D) →
        (∀ t, run (p t) (NativeBank.basis (fun _ => false)) =
          tensor (SumCoset.signed (RadixColumn.Size b + 1) t.2.val)
            (NativeBank.basis (fun _ => false))) →
        ∃ (a : Paper.Composition.Register) (q : Program ((Fin (s+1) × Fin k) ⊕ a.Wire)),
          depth q ≤ 2 * (5 * (h * (5 * (r * (30 * Manuscript.depthBound + 119)) + 1)) + 1 + 5 * D)
            + Subtraction.depthBound k ∧
          Fintype.card a.Wire ≤ (2^b)^h * (r*b) + k + (r*b + nodes (2^b) h *
            (r*b + ((r+1)*b + r*b) + C*(2^b+4)^E + ∑ t, Fintype.card (A t).Wire)
            + Subtraction.widthBudget k) ∧
          ∀ ψ, run q (cleanInput ψ) = cleanInput (ψ ∘ (SumCosetPrep.perm s k).symm) := by
  obtain ⟨C,E,H⟩ := circuit_from_child_cosets
  refine ⟨C,E,fun b r h s k D le fit A p dp ep => ?_⟩
  obtain ⟨a,t,dt,wt,et⟩ := H b r h D A p dp ep
  have et' : ∀ ψ, run t (cleanInput ψ) = cleanInput (ψ ∘ xorRoot) := by
    intro ψ
    simpa only [clean_tensor] using et ψ
  obtain ⟨a',u,du,wu,eu⟩ := subtract_root le a t et'
  obtain ⟨a'',q,dq,wq,eq⟩ := padded_pivot le fit a' u eu
  refine ⟨a'',q,dq.le.trans (du.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ dt) _)),
    wq.trans ?_,eq⟩
  rw [Fintype.card_sum, leaf_card, Fintype.card_fin]
  exact Nat.add_le_add_left (wu.trans (Nat.add_le_add_right (Nat.add_le_add_left wt _) _)) _

end
end DepthReduction.Exact.SumTree
