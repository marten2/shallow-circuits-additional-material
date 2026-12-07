module

public import DepthReduction.Uniform.TerminalMergePrepWriteBank
public import DepthReduction.Uniform.TerminalMergeOuterWidth

/-! # Exact source rectangle for all left catalyst write targets -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Merge Manuscript.Pair PairData TerminalMergeSchedule TerminalNameFlatten

noncomputable section

open scoped Classical

abbrev PrepWriteKappaTarget (P : PairData) := Σ m : P.T1, CatalystSplitting.Reg (P.k1 m)

def prepWriteKappaCode {P : PairData} (bound : ℕ) (b : PrepWriteKappaTarget P) : ℕ :=
  (b.1.val.val*2^bound+subsetName b.2.1)*2^bound+b.2.2.val

/-- Left source monomial, nonempty subset mask, and full coordinate. -/
def prepWriteKappaAt (P : PairData) (bound i : ℕ) : Option (PrepWriteKappaTarget P) :=
  let u := 2^bound
  let mono := i/u/u
  let mask := i/u%u
  let coord := i%u
  if hit : mono < P.D1.length then
    let row := P.D1.get ⟨mono,hit⟩
    if live : 0 < mask ∧ mask < 2^row.length ∧ coord < 2^row.length then
      let m : P.T1 := ⟨⟨mono,hit⟩,List.ne_nil_of_length_pos (by
        have h := live.2.1
        by_contra! empty
        rw [Nat.eq_zero_of_le_zero empty] at h
        simp at h
        omega)⟩
      some ⟨m,subsetFromName row.length mask live.1 live.2.1,(coord : ZMod (2^row.length))⟩
    else none
  else none

theorem prepWriteKappaAt_fields (P : PairData) (bound i : ℕ) (b : PrepWriteKappaTarget P)
    (someTarget : prepWriteKappaAt P bound i = some b) :
    b.1.val.val = i/2^bound/2^bound ∧ subsetName b.2.1 = i/2^bound%2^bound ∧ b.2.2.val = i%2^bound := by
  unfold prepWriteKappaAt at someTarget
  dsimp only at someTarget
  split at someTarget
  · rename_i hit
    split at someTarget
    · rename_i valid
      cases someTarget
      refine ⟨rfl,subsetFromName_spec _ _ valid.1 valid.2.1,?_⟩
      change ((i % 2^bound : ℕ) : ZMod (2^(P.D1.get ⟨i/2^bound/2^bound,hit⟩).length)).val = _
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt valid.2.2]
    · cases someTarget
  · cases someTarget

theorem prepWriteKappaAt_isSome (P : PairData) (bound i : ℕ)
    (hit : i/2^bound/2^bound < P.D1.length) :
    (prepWriteKappaAt P bound i).isSome =
      decide (0 < i/2^bound%2^bound ∧
        i/2^bound%2^bound < 2^(P.D1.get ⟨i/2^bound/2^bound,hit⟩).length ∧
        i%2^bound < 2^(P.D1.get ⟨i/2^bound/2^bound,hit⟩).length) := by
  unfold prepWriteKappaAt
  dsimp only
  rw [dite_eq_left hit]
  split
  · rename_i active
    exact (decide_eq_true active).symm
  · rename_i off
    exact (decide_eq_false off).symm

private theorem prepWriteKappa_digitUpper (a b u d : ℕ) (ab : a < b) (du : d < u) :
    a*u+d < b*u := calc
  _ < a*u+u := Nat.add_lt_add_left du _
  _ = (a+1)*u := (Nat.succ_mul _ _).symm
  _ ≤ b*u := Nat.mul_le_mul_right _ ab

theorem prepWriteKappaAt_code {P : PairData} (bound : ℕ) (fit : ∀ m : P.T1, P.k1 m ≤ bound)
    (b : PrepWriteKappaTarget P) :
    prepWriteKappaCode bound b < P.D1.length*2^bound*2^bound ∧
      prepWriteKappaAt P bound (prepWriteKappaCode bound b) = some b := by
  let u := 2^bound
  let m := b.1.val.val
  let s := subsetName b.2.1
  let z := b.2.2.val
  let i := prepWriteKappaCode bound b
  have pos : 0 < u := Nat.two_pow_pos _
  have sf : s < u := (subsetName_lt b.2.1).trans_le (Nat.pow_le_pow_right (by decide) (fit b.1))
  have zf : z < u := b.2.2.val_lt.trans_le (Nat.pow_le_pow_right (by decide) (fit b.1))
  have heals (a d : ℕ) (h : d < u) : (a*u+d)/u = a ∧ (a*u+d)%u = d := by
    constructor
    · rw [Nat.mul_comm a u,Nat.mul_add_div pos,Nat.div_eq_of_lt h,Nat.add_zero]
    · rw [Nat.mul_comm a u,Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  obtain ⟨ms,zEq⟩ := heals (m*u+s) z zf
  obtain ⟨mEq,sEq⟩ := heals m s sf
  have mono : i/u/u = m := (congrArg (· / u) ms).trans mEq
  have mask : i/u%u = s := (congrArg (· % u) ms).trans sEq
  have coord : i%u = z := zEq
  have inside : i < P.D1.length*u*u :=
    prepWriteKappa_digitUpper _ _ _ _ (prepWriteKappa_digitUpper _ _ _ _ b.1.val.isLt sf) zf
  have hit : i/u/u < P.D1.length := mono.symm ▸ b.1.val.isLt
  have shape : (P.D1.get ⟨i/u/u,hit⟩).length = P.k1 b.1 := by
    change (P.D1.get ⟨i/u/u,hit⟩).length = (P.D1.get b.1.val).length
    exact congrArg (fun w : Fin P.D1.length => (P.D1.get w).length) (Fin.ext mono)
  have valid : (prepWriteKappaAt P bound i).isSome = true := by
    rw [prepWriteKappaAt_isSome P bound i hit]
    change decide (0 < i/u%u ∧ i/u%u < 2^(P.D1.get ⟨i/u/u,hit⟩).length ∧
      i%u < 2^(P.D1.get ⟨i/u/u,hit⟩).length) = true
    rw [shape,mask,coord]
    exact decide_eq_true ⟨subsetName_positive b.2.1,subsetName_lt b.2.1,b.2.2.val_lt⟩
  refine ⟨inside,?_⟩
  cases e : prepWriteKappaAt P bound i with
  | none => simp [e] at valid
  | some a =>
    have ⟨k,s',z'⟩ := prepWriteKappaAt_fields P bound i a e
    have same : a.1 = b.1 := Subtype.ext (Fin.ext (k.trans mono))
    rcases a with ⟨a,r⟩
    rcases b with ⟨b,v⟩
    dsimp only at same
    subst a
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (subsetName_injective (s'.trans mask))
      ((ZMod.val_injective _ ) (z'.trans coord))))

/-- Coverage and occurrence uniqueness for the complete target scan. -/
theorem prepWriteKappaAt_perm (P : PairData) (bound : ℕ) (fit : ∀ m : P.T1, P.k1 m ≤ bound) :
    ((List.range (P.D1.length*2^bound*2^bound)).filterMap (prepWriteKappaAt P bound)).Perm
      (Finset.univ : Finset (PrepWriteKappaTarget P)).toList := by
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · intro b
    simp only [Finset.mem_toList,Finset.mem_univ,iff_true,List.mem_filterMap,List.mem_range]
    exact ⟨prepWriteKappaCode bound b,(prepWriteKappaAt_code bound fit b).1,(prepWriteKappaAt_code bound fit b).2⟩
  · apply List.nodup_range.filterMap
    intro i j w hi hj
    have heal (i : ℕ) (e : prepWriteKappaAt P bound i = some w) : prepWriteKappaCode bound w = i := by
      obtain ⟨m,s,z⟩ := prepWriteKappaAt_fields P bound i w e
      rw [prepWriteKappaCode,m,s,z,Nat.mul_comm (i/2^bound/2^bound),Nat.div_add_mod,
        Nat.mul_comm (i/2^bound),Nat.div_add_mod]
    exact (heal i (Option.mem_def.mp hi)).symm.trans (heal j (Option.mem_def.mp hj))

end

end DepthReduction.Uniform.TerminalMergeReceiver
