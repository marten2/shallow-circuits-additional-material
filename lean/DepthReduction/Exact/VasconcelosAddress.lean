module

public import DepthReduction.Exact.VasconcelosCompare
public import DepthReduction.Exact.IntervalFlags
public import DepthReduction.Spectator

/-! # Little-endian address placement for the bounded comparison tree -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosCompare
open Circuit FanoutExpansion Manuscript.Classical SmallRegister BigOperators

noncomputable section

def leafIndex : (d : ℕ) → Leaves d ≃ Fin (2^d)
  | 0 => (show Unit ≃ Fin 1 from Equiv.ofUnique _ _)
  | d+1 =>
    ((Equiv.sumCongr (leafIndex d) (leafIndex d)).trans finSumFinEquiv).trans
      (finCongr (by rw [pow_succ, Nat.mul_two]))

private theorem leafIndex_low (d : ℕ) (i : Leaves d) :
    (leafIndex (d+1) (.inl i)).val = (leafIndex d i).val := rfl

private theorem leafIndex_high (d : ℕ) (i : Leaves d) :
    (leafIndex (d+1) (.inr i)).val = 2^d + (leafIndex d i).val := rfl

private theorem value_sum (d : ℕ) (x : Leaves d → Bool) :
    value d x = ∑ i : Leaves d, (x i).toNat * 2^(leafIndex d i).val := by
  induction d with
  | zero =>
    change (x ()).toNat = ∑ i : Unit, (x i).toNat * 2^(leafIndex 0 i).val
    simp [leafIndex]
  | succ d ih =>
    simp only [value, ih]
    change (∑ i : Leaves d, (x (.inl i)).toNat * 2^(leafIndex d i).val) +
      2^(2^d)*(∑ i : Leaves d, (x (.inr i)).toNat * 2^(leafIndex d i).val) =
      ∑ i : Leaves d ⊕ Leaves d, (x i).toNat * 2^(leafIndex (d+1) i).val
    simp only [Fintype.sum_sum_type, leafIndex_low, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [leafIndex_high,pow_add]
    ring

private theorem addressValue_sum (n : ℕ) (x : Fin n → Bool) :
    IntervalFlags.addressValue n x = ∑ i : Fin n, (x i).toNat * 2^i.val := by
  induction n with
  | zero => simp [IntervalFlags.addressValue]
  | succ n ih =>
    rw [IntervalFlags.addressValue, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem value_eq_addressValue (d : ℕ) (x : Fin (2^d) → Bool) :
    value d (x ∘ leafIndex d) = IntervalFlags.addressValue (2^d) x := by
  rw [value_sum,addressValue_sum]
  exact (leafIndex d).sum_comp (fun j => (x j).toNat * 2^j.val)


/-- The padded tree implements the standard little-endian address cut on
an arbitrary target bit, with the same verified size and depth. -/
theorem less_than_address_clean (d M : ℕ) :
    ∃ q : Program ((Fin (2^d) ⊕ Unit) ⊕ Scratch d),
      OrdinaryProgram q ∧ depth q ≤ 645*(d+1)+1 ∧ gateCount q ≤ 1290*2^d+1 ∧
      ∀ ψ, run q (cleanInput ψ) =
        cleanInput (ψ ∘ xorWrite (fun (x : Fin (2^d) → Bool) (_ : Unit) =>
          decide (IntervalFlags.addressValue (2^d) x < M))) := by
  obtain ⟨p, op, dp, cp, ap⟩ := less_than_cutoff d M
  let e := Equiv.sumCongr (leafIndex d) (Equiv.refl Unit)
  let E := Equiv.sumCongr e (Equiv.refl (Scratch d))
  let q := p.map (Layer.rename E.toEmbedding)
  refine ⟨q,ordinary_rename _ op,by simpa [q,depth] using dp,by simpa [q] using cp,?_⟩
  intro ψ
  have pack (φ : Ket (Fin (2^d) ⊕ Unit)) :
      relabel E (cleanInput (A := Scratch d) (relabel e.symm φ)) = cleanInput φ := by
    funext x
    have eq : ((x ∘ E) ∘ Sum.inl) ∘ e.symm = x ∘ Sum.inl := by
      funext i
      exact congrArg (x ∘ Sum.inl) (e.apply_symm_apply i)
    simp only [relabel, cleanInput, eq]
    rfl
  rw [← pack ψ, show q = _ from rfl, rename_run, ap, ← pack]
  apply congrArg (relabel E)
  apply congrArg cleanInput
  funext w
  apply congrArg ψ
  funext i
  rcases i with i | ⟨⟩
  · rfl
  · change xor (w (.inr ())) (decide (value d (w ∘ Sum.inl) < M)) =
      xor (w (.inr ())) (decide
        (IntervalFlags.addressValue (2^d) ((w ∘ Sum.inl) ∘ (leafIndex d).symm) < M))
    have eq : (((w ∘ Sum.inl) ∘ (leafIndex d).symm) ∘ leafIndex d) = w ∘ Sum.inl := by
      funext j
      exact congrArg (w ∘ Sum.inl) ((leafIndex d).symm_apply_apply j)
    have valueEq := value_eq_addressValue d ((w ∘ Sum.inl) ∘ (leafIndex d).symm)
    rw [eq] at valueEq
    rw [valueEq]

/-- Place the comparator next to arbitrary data. The data and the input
target flag can both be entangled with the address. -/
theorem less_than_address_with_data {L : Type} [Fintype L] [DecidableEq L] (d M : ℕ) :
    let W := L ⊕ Fin (2^d)
    ∃ q : Program ((W ⊕ Unit) ⊕ Scratch d),
      OrdinaryProgram q ∧ depth q ≤ 645*(d+1)+1 ∧ gateCount q ≤ 1290*2^d+1 ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (fun (x : W → Bool) (_ : Unit) =>
        decide (IntervalFlags.addressValue (2^d) (x ∘ Sum.inr) < M))) := by
  dsimp only
  obtain ⟨p, op, dp, cp, ap⟩ := less_than_address_clean d M
  let A := Fin (2^d)
  let B := Scratch d
  let e₁ := (Equiv.sumAssoc L (A ⊕ Unit) B).symm
  let e₂ := Equiv.sumCongr (Equiv.sumAssoc L A Unit).symm (Equiv.refl B)
  let e := e₁.trans e₂
  let raw := parallel ([] : Program L) p
  let q := raw.map (Layer.rename e.toEmbedding)
  refine ⟨q, ordinary_rename _ (ordinary_parallel _ _ (by simp [OrdinaryProgram]) op), ?_, ?_, ?_⟩
  · have h : depth raw = depth p := (parallel_depth _ _).trans (zero_max _)
    simpa only [q, depth, List.length_map] using h.trans_le dp
  · simpa [q, raw] using cp
  · intro ψ
    have rel (φ : Ket ((L ⊕ A) ⊕ Unit)) :
        relabel e (relabel e.symm (cleanInput (A := B) φ)) = cleanInput φ := by
      funext y
      apply congrArg (cleanInput φ)
      funext j
      exact congrArg y (e.apply_symm_apply j)
    nth_rw 1 [← rel ψ]
    rw [show q = _ from rfl, rename_run, ← rel
      (ψ ∘ xorWrite (fun (y : L ⊕ A → Bool) (_ : Unit) =>
        decide (IntervalFlags.addressValue (2^d) (y ∘ Sum.inr) < M)))]
    apply congrArg (relabel e)
    funext x
    let a := x ∘ Sum.inl
    let b := x ∘ Sum.inr
    have cfg : Sum.elim a b = x := by funext j; cases j <;> rfl
    let packWord (y : A ⊕ Unit → Bool) : (L ⊕ A) ⊕ Unit → Bool :=
      Sum.elim (Sum.elim a (y ∘ Sum.inl)) (y ∘ Sum.inr)
    have pack (φ : Ket ((L ⊕ A) ⊕ Unit)) (v : (A ⊕ Unit) ⊕ B → Bool) :
        relabel e.symm (cleanInput φ) (Sum.elim a v) =
          cleanInput (fun y => φ (packWord y)) v := by
      have data : ((Sum.elim a v) ∘ e.symm) ∘ Sum.inl = packWord (v ∘ Sum.inl) := by
        funext i
        rcases i with (i|i)|i <;> rfl
      simp only [relabel, cleanInput, data]
      rfl
    have sl := congrFun (Spectator.parallel_right_slice p (relabel e.symm (cleanInput ψ)) a) b
    rw [Spectator.rightSlice,cfg] at sl
    change run raw (relabel e.symm (cleanInput ψ)) x = _
    rw [show run raw _ x = _ from sl]
    have inp : Spectator.rightSlice (relabel e.symm (cleanInput ψ)) a =
        cleanInput (fun y => ψ (packWord y)) := funext (pack ψ)
    rw [inp, ap]
    have result := pack (ψ ∘ xorWrite (fun (y : L ⊕ A → Bool) (_ : Unit) =>
      decide (IntervalFlags.addressValue (2^d) (y ∘ Sum.inr) < M))) b
    rw [cfg] at result
    rw [result]
    apply congrArg (fun f => cleanInput (A := B) f b)
    funext y
    apply congrArg ψ
    funext i
    rcases i with (i|i)|i <;> rfl

end
end DepthReduction.Exact.VasconcelosCompare
