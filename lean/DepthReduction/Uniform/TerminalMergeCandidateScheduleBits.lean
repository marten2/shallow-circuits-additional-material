module

public import DepthReduction.Uniform.TerminalMergeBanksSourceCandidate

/-! # Bounded dyadic fields for merge candidates

Catalyst registers are indexed by subset masks and coordinates.
A bounded counter computes the register modulus from the actual degree.
Bits of a subset mask recover membership without storing the subset.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript TerminalMergeReceiver TerminalSeedSerialize

def doubleWord : Code 1 := .set 0 (.arith .mul (.reg 0) (.const 2))

def powerOfTwo (bound : ℕ) : Query :=
  .counter ⟨0,bound+2,.seq (.set 0 (.const 1)) (.repeat .position doubleWord)⟩

private theorem iterateDouble {cap : ℕ} (t : Input) (i : ℕ) (h : 0 < cap)
    (two : 2 < cap) (n : ℕ) (s : Fin 1 → Fin cap)
    (room : (s 0).val * 2^n < cap) :
    (((doubleWord.run h t i)^[n] s) 0).val = (s 0).val * 2^n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    let v := doubleWord.run h t i s
    have larger : (s 0).val * 2 ≤ (s 0).val * 2^(n+1) :=
      Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ n+1))
    have vv : (v 0).val = (s 0).val * 2 := by
      change (Function.update s 0 ⟨((s 0).val*(2%cap))%cap,Nat.mod_lt _ h⟩ 0).val = _
      rw [Function.update_self]
      simp [Nat.mod_eq_of_lt two, Nat.mod_eq_of_lt (larger.trans_lt room)]
    have next : (v 0).val * 2^n = (s 0).val * 2^(n+1) := by rw [vv,Nat.pow_succ]; ac_rfl
    rw [Function.iterate_succ_apply,ih v (next ▸ room),next]

theorem powerOfTwo_eval (bound : ℕ) (t : Input) (i : ℕ) (hi : i ≤ bound) :
    (powerOfTwo bound).eval t i = 2^i := by
  let cap := (t.length+2)^(bound+2+1)
  have pow : 2^i < cap :=
    (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : i < bound+2+1)).trans_le
      (Nat.pow_le_pow_left (by omega) _)
  have three : 2 < cap := by
    have hc := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ bound+2+1)).trans
      (Nat.pow_le_pow_left (show 2 ≤ t.length+2 by omega) (bound+2+1))
    omega
  let hp : 0 < cap := by omega
  let s : Fin 1 → Fin cap := fun _ => ⟨1,by omega⟩
  have iz : i < cap := Nat.lt_two_pow_self.trans pow
  have setup : Function.update (fun _ : Fin 1 => (⟨0,hp⟩ : Fin cap)) 0
      ⟨1%cap,Nat.mod_lt _ hp⟩ = s := by
    funext r
    simp [Subsingleton.elim r 0,s,Nat.mod_eq_of_lt (show 1 < cap by omega)]
  change (((doubleWord.run hp t i)^[i%cap]
    (Function.update (fun _ : Fin 1 => (⟨0,hp⟩ : Fin cap)) 0 ⟨1%cap,Nat.mod_lt _ hp⟩)) 0).val = _
  rw [Nat.mod_eq_of_lt iz,setup]
  simpa [s] using iterateDouble t i hp three i s (by simpa [s] using pow)

def modulusQuery (bound : ℕ) (arity : Query) : Query :=
  .reindex (powerOfTwo bound) arity

theorem modulusQuery_eval (bound : ℕ) (arity : Query) (t : Input) (i : ℕ)
    (fit : arity.eval t i ≤ bound) :
    (modulusQuery bound arity).eval t i = 2^(arity.eval t i) :=
  powerOfTwo_eval bound t _ fit

def maskBitQuery (bound : ℕ) (mask bit : Query) : Query :=
  .arithAt .mod (.arithAt .div mask (modulusQuery bound bit)) (smallQuery 2)

theorem maskBitQuery_eval (bound : ℕ) (mask bit : Query) (t : Input) (i : ℕ)
    (fit : bit.eval t i ≤ bound) :
    (maskBitQuery bound mask bit).eval t i = ((mask.eval t i).testBit (bit.eval t i)).toNat := by
  change mask.eval t i / (modulusQuery bound bit).eval t i % (smallQuery 2).eval t i = _
  rw [modulusQuery_eval _ _ _ _ fit,smallQuery_eval,Nat.testBit_eq_decide_div_mod_eq]
  have small := Nat.mod_lt (mask.eval t i / 2^(bit.eval t i)) (by decide : 0 < 2)
  have casesBit : mask.eval t i / 2^(bit.eval t i) % 2 = 0 ∨
      mask.eval t i / 2^(bit.eval t i) % 2 = 1 := by omega
  rcases casesBit with h|h <;> simp [h]

theorem testBit_subsetName {n : ℕ} (S : CatalystSplitting.Subsets n) (p : Fin n) :
    (subsetName S).testBit p.val = decide (p ∈ S.val) := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have value : subsetName S = ∑ j ∈ S.val.map e, 2^j := by
    simp [subsetName,e]
  have chart : (subsetName S).bitIndices.toFinset = S.val.map e := by
    rw [value,Finset.toFinset_bitIndices_sum_two_pow]
  apply Bool.eq_iff_iff.mpr
  have occurs : p.val ∈ (subsetName S).bitIndices.toFinset ↔ (subsetName S).testBit p.val = true := by
    simp
  rw [← occurs,chart,Finset.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨q,hq,h⟩
    have same : q = p := Fin.ext h
    exact same ▸ hq
  · intro hp
    exact ⟨p,hp,rfl⟩

theorem subsetName_lt {n : ℕ} (S : CatalystSplitting.Subsets n) : subsetName S < 2^n := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have h : ∀ i ∈ S.val.map e, i < n := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.isLt
  have step := Nat.geomSum_lt (show 2 ≤ (2:ℕ) from le_rfl) h
  simpa [subsetName,e] using step

theorem maskBitQuery_subset_eval (bound : ℕ) (mask bit : Query) (t : Input) (i : ℕ)
    {n : ℕ} (S : CatalystSplitting.Subsets n) (p : Fin n)
    (mVal : mask.eval t i = subsetName S) (iVal : bit.eval t i = p.val) (fit : p.val ≤ bound) :
    (maskBitQuery bound mask bit).eval t i = (decide (p ∈ S.val)).toNat := by
  rw [maskBitQuery_eval _ _ _ _ _ (iVal.symm ▸ fit),mVal,iVal,testBit_subsetName]


def maskCardQuery : ℕ → Query → Query
  | 0, _ => smallQuery 0
  | n+1, mask => .arithAt .add (maskCardQuery n mask) (maskBitQuery n mask (smallQuery n))

theorem maskCardQuery_eval (bound : ℕ) (mask : Query) (t : Input) (i : ℕ) :
    (maskCardQuery bound mask).eval t i =
      ∑ j ∈ Finset.range bound, ((mask.eval t i).testBit j).toNat := by
  induction bound with
  | zero => simp [maskCardQuery]
  | succ b ih =>
    change (maskCardQuery b mask).eval t i + (maskBitQuery b mask (smallQuery b)).eval t i = _
    rw [ih,Finset.sum_range_succ, maskBitQuery_eval _ _ _ _ _ (by simp),smallQuery_eval]

theorem maskCardQuery_subset_eval {n : ℕ} (bound : ℕ) (mask : Query) (t : Input) (i : ℕ)
    (S : CatalystSplitting.Subsets n) (fit : n ≤ bound) (mVal : mask.eval t i = subsetName S) :
    (maskCardQuery bound mask).eval t i = S.val.card := by
  rw [maskCardQuery_eval,mVal]
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have val : subsetName S = ∑ j ∈ S.val.map e, 2^j := by simp [subsetName,e]
  have chart : (subsetName S).bitIndices.toFinset = S.val.map e := by
    rw [val,Finset.toFinset_bitIndices_sum_two_pow]
  have filter : (Finset.range bound).filter (fun j => (subsetName S).testBit j = true) = S.val.map e := by
    ext j
    have here : (subsetName S).testBit j = true ↔ j ∈ S.val.map e := by
      rw [← chart]
      simp
    simp only [Finset.mem_filter,Finset.mem_range,here]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp h
    exact p.isLt.trans_le fit
  rw [← Finset.card_map e,← filter,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases (subsetName S).testBit j <;> rfl


theorem bitPositions_lt (n mask : ℕ) (fit : mask < 2^n) :
    mask.bitIndices.toFinset ⊆ (Finset.univ : Finset (Fin n)).map
      ⟨Fin.val,Fin.val_injective⟩ := by
  intro j hj
  have h := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hj)
  have jFit : j < n := by
    by_contra ge
    exact (not_le_of_gt fit) ((Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt ge)).trans h)
  exact Finset.mem_map.mpr ⟨⟨j,jFit⟩,Finset.mem_univ _,rfl⟩

/-- Recover the typed nonempty subset represented by a positive mask.
The chooser is confined to the specification; the machine uses bits. -/
noncomputable def subsetFromName (n mask : ℕ) (positive : 0 < mask) (fit : mask < 2^n) :
    CatalystSplitting.Subsets n := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have h : mask.bitIndices.toFinset ⊆ (Finset.univ : Finset (Fin n)).map e :=
    bitPositions_lt n mask fit
  let s := Classical.choose ((Finset.subset_map_iff).mp h)
  have hs : mask.bitIndices.toFinset = s.map e := (Classical.choose_spec ((Finset.subset_map_iff).mp h)).2
  refine ⟨s,Finset.nonempty_iff_ne_empty.mpr ?_⟩
  intro empty
  have eq := Finset.sum_toFinset_bitIndices_two_pow mask
  rw [hs,empty,Finset.map_empty,Finset.sum_empty] at eq
  omega

theorem subsetFromName_spec (n mask : ℕ) (positive : 0 < mask) (fit : mask < 2^n) :
    subsetName (subsetFromName n mask positive fit) = mask := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have hs : mask.bitIndices.toFinset = (subsetFromName n mask positive fit).val.map e :=
    (Classical.choose_spec ((Finset.subset_map_iff).mp (bitPositions_lt n mask fit))).2
  have eq := Finset.sum_toFinset_bitIndices_two_pow mask
  rw [hs,Finset.sum_map] at eq
  exact eq

theorem subsetName_positive {n : ℕ} (S : CatalystSplitting.Subsets n) : 0 < subsetName S := by
  obtain ⟨p,hp⟩ := S.property
  have h : 2^p.val ≤ subsetName S := Finset.single_le_sum (fun j _ => Nat.zero_le (2^j.val)) hp
  exact (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le h

end DepthReduction.Uniform.TerminalMergeSchedule
