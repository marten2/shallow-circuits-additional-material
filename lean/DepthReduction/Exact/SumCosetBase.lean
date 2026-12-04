module

public import DepthReduction.Exact.SumCosetRecursion

/-! # Serial subtraction provides the finite base range -/

@[expose] public section

namespace DepthReduction.Exact.SumCosetPrep

open Circuit NativeBank BigOperators
open Catalyst.Encoding (binary)

noncomputable section

set_option synthInstance.maxSize 2048

private def pivotMove {s k : ℕ} (a : (Fin s → ZMod (2^k)) → ZMod (2^k))
    (v : Fin (s+1) × Fin k → Bool) : Fin (s+1) × Fin k → Bool :=
  let e := SumCoset.words (s+1) k
  let w := e v
  e.symm (Fin.cons (w 0 + a (w ∘ Fin.succ)) (w ∘ Fin.succ))

private theorem pivotMove_words {s k : ℕ} (a : (Fin s → ZMod (2^k)) → ZMod (2^k))
    (v : Fin (s+1) × Fin k → Bool) :
    SumCoset.words (s+1) k (pivotMove a v) =
      Fin.cons ((SumCoset.words (s+1) k v) 0 + a (SumCoset.words (s+1) k v ∘ Fin.succ))
        (SumCoset.words (s+1) k v ∘ Fin.succ) := by
  simp [pivotMove]

private theorem pivotMove_comp {s k : ℕ} (a b : (Fin s → ZMod (2^k)) → ZMod (2^k))
    (v : Fin (s+1) × Fin k → Bool) :
    pivotMove a (pivotMove b v) = pivotMove (fun w => b w + a w) v := by
  apply (SumCoset.words (s+1) k).injective
  simp only [pivotMove_words, Fin.cons_zero]
  have tail : Fin.cons
      (SumCoset.words (s+1) k v 0 + b (SumCoset.words (s+1) k v ∘ Fin.succ))
      (SumCoset.words (s+1) k v ∘ Fin.succ) ∘ Fin.succ =
        SumCoset.words (s+1) k v ∘ Fin.succ := by
    funext j
    rfl
  rw [tail,add_assoc]

private theorem pivotMove_zero {s k : ℕ} (v : Fin (s+1) × Fin k → Bool) :
    pivotMove (fun _ => 0) v = v := by
  apply (SumCoset.words (s+1) k).injective
  rw [pivotMove_words,add_zero]
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem placed_row {s k : ℕ} (i : Fin s)
    (p : Program (SubtractionPreparation.Words k ⊕ Subtraction.InPlaceWork k))
    (act : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ Subtraction.addition)) :
    ∃ q : Program ((Fin (s+1) × Fin k) ⊕ Subtraction.InPlaceWork k), depth q = depth p ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (ψ ∘ pivotMove (fun w => w i)) := by
  let G := Fin (s+1) × Fin k
  let slice : SubtractionPreparation.Words k ↪ G :=
    ⟨Sum.elim (fun j => (i.succ,j)) (fun j => (0,j)), by
      intro a b h
      rcases a with a|a <;> rcases b with b|b
      · exact congrArg Sum.inl (congrArg Prod.snd h)
      · exact (Fin.succ_ne_zero i (congrArg Prod.fst h)).elim
      · exact (Fin.succ_ne_zero i (congrArg Prod.fst h).symm).elim
      · exact congrArg Sum.inr (congrArg Prod.snd h)⟩
  have act' (ψ : Ket (SubtractionPreparation.Words k)) :
      run p (tensor ψ (basis (fun _ => false))) =
        tensor (ψ ∘ Subtraction.addition) (basis (fun _ => false)) := by
    simpa only [clean_tensor] using act ψ
  obtain ⟨q,m,d,on,off,eq⟩ := RadixNode.place slice p Subtraction.addition _ act'
  refine ⟨q,d,fun ψ => ?_⟩
  rw [clean_tensor,clean_tensor,eq]
  congr 2
  funext v
  let e := SumCoset.words (s+1) k
  let f := pivotMove (fun w => w i) v
  have bit (x : G → Bool) (a : Fin (s+1)) (j : Fin k) :
      binary k (e x a) j = x (a,j) := congrFun ((binary k).apply_symm_apply _) j
  have wt : e f = Fin.cons (e v 0 + e v i.succ) (e v ∘ Fin.succ) := pivotMove_words _ _
  have tail (a : Fin s) (j : Fin k) : f (a.succ,j) = v (a.succ,j) := by
    rw [← bit f,wt]
    exact bit v _ _
  have piv (j : Fin k) : f (0,j) = binary k (e v 0 + e v i.succ) j := by
    rw [← bit f,wt]
    rfl
  have enc (a b : ZMod (2^k)) :
      SubtractionPreparation.encode (WeightProbe.toWord k a) (WeightProbe.toWord k b) =
        Sum.elim (binary k a) (binary k b) := by
    funext j
    cases j <;> exact WeightProbe.toWord_bits _ _ _
  have rep : v ∘ slice = SubtractionPreparation.encode
      (WeightProbe.toWord k (e v i.succ)) (WeightProbe.toWord k (e v 0)) := by
    rw [enc]
    funext j
    rcases j with j|j <;> exact (bit v _ _).symm
  have updated : m v ∘ slice = Sum.elim (binary k (e v i.succ)) (binary k (e v 0 + e v i.succ)) := by
    rw [on,rep,Subtraction.addition_correct,← WeightProbe.toWord_add,enc]
  have all (j : G) : m v j = f j := by
    classical
    by_cases hit : j ∈ Set.range slice
    · obtain ⟨t,rfl⟩ := hit
      have u := congrFun updated t
      rcases t with t|t
      · exact u.trans ((bit v _ _).trans (tail i t).symm)
      · exact u.trans (piv t).symm
    · obtain ⟨a,j⟩ := j
      rw [off _ _ hit]
      revert hit
      refine Fin.cases ?_ (fun b _ => (tail b j).symm) a
      intro hit
      exact (hit ⟨.inr j,rfl⟩).elim
  exact funext all

/-- A serial exact parent permutation exists for every finite shape. -/
theorem serial_parent (s k : ℕ) :
    ∃ q : Program ((Fin (s+1) × Fin k) ⊕ Subtraction.InPlaceWork k),
      depth q ≤ s * Subtraction.depthBound k ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (ψ ∘ (perm s k).symm) := by
  obtain ⟨p,dp,_,ep⟩ := Subtraction.inplace k
  classical
  choose q dq eq using fun i : Fin s => placed_row i p ep
  have iterate (xs : List (Fin s)) (ψ : Ket (Fin (s+1) × Fin k)) :
      run (xs.flatMap q) (cleanInput ψ) =
        cleanInput (ψ ∘ pivotMove (fun w => (xs.map w).sum)) := by
    induction xs generalizing ψ with
    | nil =>
      simp only [List.flatMap_nil,run_nil,List.map_nil,List.sum_nil]
      congr 1
      funext v
      exact congrArg ψ (pivotMove_zero v).symm
    | cons i xs ih =>
      rw [List.flatMap_cons,run_append,eq,ih]
      congr 1
      funext v
      simp only [Function.comp_apply,pivotMove_comp,List.map_cons,List.sum_cons,add_comm]
  let xs := (Finset.univ : Finset (Fin s)).toList
  refine ⟨xs.flatMap q,?_,fun ψ => ?_⟩
  · have size (ys : List (Fin s)) : depth (ys.flatMap q) = ys.length * depth p := by
      induction ys with
      | nil => simp [depth]
      | cons i ys ih =>
        rw [List.flatMap_cons]
        change (q i ++ ys.flatMap q).length = _
        rw [List.length_append, show (q i).length = depth p from dq i, show (ys.flatMap q).length = _ from ih]
        simp [Nat.succ_mul, Nat.add_comm]
    rw [size,show xs.length = s by simp [xs]]
    exact Nat.mul_le_mul_left _ dp
  · rw [iterate]
    congr 1
    funext v
    apply congrArg ψ
    have sums (w : Fin s → ZMod (2^k)) : (xs.map w).sum = ∑ i,w i := by
      exact Finset.sum_map_toList _ _
    unfold pivotMove perm
    simp [sums,subtractTail,Function.comp_def]

/-- Clean preparation at the target depth, with total physical width
and the compiler's unit phase recorded. -/
def Prepared (s k W : ℕ) : Prop :=
  ∃ (a : Paper.Composition.Register) (c : Program ((Fin (s+1) × Fin (k+1)) ⊕ a.Wire)),
    depth c ≤ Manuscript.depthBound ∧
    Fintype.card ((Fin (s+1) × Fin (k+1)) ⊕ a.Wire) ≤ W ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ run c (basis (fun _ => false)) =
      z • cleanInput (SumCoset.signed (s+1) k)

theorem Prepared.mono {s k W W' : ℕ} (prep : Prepared s k W) (h : W ≤ W') :
    Prepared s k W' := by
  obtain ⟨a,c,d,w,z⟩ := prep
  exact ⟨a,c,d,w.trans h,z⟩

theorem serial_prepares (s k : ℕ) : ∃ W, Prepared s k W := by
  obtain ⟨p,_,ep⟩ := serial_parent s (k+1)
  let R : Paper.Composition.Register := ⟨Subtraction.InPlaceWork (k+1),inferInstance,inferInstance⟩
  let S : Paper.Composition.Register := ⟨Empty,inferInstance,inferInstance⟩
  let ρ : Ket R.Wire := basis (fun _ => false)
  let W := Fintype.card ((Fin (s+1) × Fin (k+1)) ⊕ R.Wire)
  have act (ψ : Ket (Fin (s+1) × Fin (k+1))) :
      run p (tensor ψ ρ) = tensor (ψ ∘ (perm s (k+1)).symm) ρ := by
    simpa only [ρ, clean_tensor] using ep ψ
  have prep : run ([] : Program (R.Wire ⊕ S.Wire)) (basis (fun _ => false)) =
      tensor ρ (basis (fun _ => false)) := by
    simp only [run_nil, ρ, ParallelKetFamilies.tensor_zero_basis]
  obtain ⟨a,c,d,w,z⟩ :=
    compile_parent_step R S ρ p [] W (depth p) le_rfl le_rfl (Nat.zero_le _) prep act
  exact ⟨_,a,c,d,w,z⟩

/-- All shapes in a finite scale range have a uniform polynomial base
bound. The depth is already the target depth in each case. -/
theorem finite_base (cutoff : ℕ) :
    ∃ E, ∀ N s k, 2 ≤ N → N < cutoff → s+1 ≤ N → 2^(k+1) ≤ N →
      Prepared s k (N^E) := by
  classical
  choose W hW using fun i : Fin cutoff × Fin cutoff => serial_prepares i.1.val i.2.val
  let E := (Finset.univ : Finset (Fin cutoff × Fin cutoff)).sup W
  refine ⟨E, fun N s k n2 hn hs hk => ?_⟩
  have kl : k < cutoff := by
    have := (Nat.lt_two_pow_self (n := k+1)).trans_le hk
    omega
  let i : Fin cutoff × Fin cutoff := (⟨s,by omega⟩,⟨k,kl⟩)
  have w : W i ≤ E := Finset.le_sup (f := W) (Finset.mem_univ i)
  exact (hW i).mono (w.trans ((Nat.lt_two_pow_self (n := E)).le.trans (Nat.pow_le_pow_left n2 _)))


end
end DepthReduction.Exact.SumCosetPrep
