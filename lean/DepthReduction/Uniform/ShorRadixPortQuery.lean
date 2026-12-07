module

public import DepthReduction.Uniform.ShorRadixNodeProgram
public import DepthReduction.Uniform.ShorCountScale

/-! # Query numeric carry and result ports directly from the radix shape -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixNodeProgram

open Exact.RadixColumn Exact.RadixNode TerminalSeedSerialize ShorCountScale

abbrev columnWidth (b : ℕ) : ℕ := (2^b+1)*b+2*b

def columnChart (b : ℕ) : StateWire b ≃ Fin (columnWidth b) :=
  (Equiv.sumCongr (ShorCountPrepRadix.dataChart b) (Equiv.refl _)).trans finSumFinEquiv

def portAddress (B b r d w : ℕ) : ℕ :=
  let data := (B+1)*b
  let digits := r*(B*b)
  if w < data then
    let row := w/b
    let bit := w%b
    if row = 0 then digits+d*b+bit else d*(B*b)+(row-1)*b+bit
  else
    let out := w-data
    if out < b then digits+(r+1)*b+d*b+out else digits+(d+1)*b+(out-b)

private theorem symbol_low (b : ℕ) (j : Fin b) :
    ((splitOutput b).symm (.inl j)).val = j.val := by
  simp [splitOutput,finSumFinEquiv_apply_left]

private theorem symbol_high (b : ℕ) (j : Fin b) :
    ((splitOutput b).symm (.inr j)).val = b+j.val := by
  simp [splitOutput,finSumFinEquiv_apply_right,Nat.add_comm]

theorem columnPorts_index {b r : ℕ} (i : Fin r) (w : StateWire b) :
    (coreChart b r (columnPorts i w)).val =
      portAddress (2^b) b r i.val (columnChart b w).val := by
  rcases w with ⟨a,j⟩ | j
  · have jlt := j.isLt
    have pa : 0 < b := by omega
    have aidx : (columnChart b (.inl (a,j))).val = j.val+b*a.val := rfl
    have room : j.val+b*a.val < (2^b+1)*b := by
      calc
        _ < b+b*a.val := Nat.add_lt_add_right jlt _
        _ = b*(a.val+1) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left b a.isLt).trans_eq (Nat.mul_comm ..)
    rw [columnPorts_input,aidx,portAddress,ite_eq_left room,Nat.add_mul_div_left _ _ pa,
      Nat.div_eq_of_lt jlt,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt jlt]
  · have aidx : (columnChart b (.inr j)).val = (2^b+1)*b+j.val := rfl
    rw [aidx,portAddress,ite_eq_right (by omega : ¬(2^b+1)*b+j.val < (2^b+1)*b),
      Nat.add_sub_cancel_left]
    let x := splitOutput b j
    have ret : j = (splitOutput b).symm x := ((splitOutput b).symm_apply_apply j).symm
    rw [ret]
    rcases x with q | q
    · rw [symbol_low,ite_eq_left q.isLt]
      change (coreChart b r (outputPort i ((splitOutput b).symm (.inl q)))).val = _
      rw [outputPort,Equiv.apply_symm_apply]
      exact coreChart_result i q
    · rw [symbol_high,ite_eq_right (by omega : ¬b+q.val<b),Nat.add_sub_cancel_left]
      change (coreChart b r (outputPort i ((splitOutput b).symm (.inr q)))).val = _
      rw [outputPort,Equiv.apply_symm_apply]
      exact coreChart_carry i.succ q

private def plus (a b : Query) := Query.arithAt .add a b
private def times (a b : Query) := Query.arithAt .mul a b
private def minus (a b : Query) := Query.arithAt .sub a b

/-- Request the address with the radix, digit width, digit count,
digit index, and column ordinal each read from a counter query. -/
@[no_expose] def portQuery (B b r d w : Query) : Query :=
  let data := times (plus B (smallQuery 1)) b
  let digits := times r (times B b)
  let row := Query.arithAt .div w b
  let bit := Query.arithAt .mod w b
  let out := minus w data
  chooseQuery (lessQuery w data)
    (chooseQuery (eqQuery row (smallQuery 0)) (plus (plus digits (times d b)) bit)
      (plus (plus (times d (times B b)) (times (minus row (smallQuery 1)) b)) bit))
    (chooseQuery (lessQuery out b)
      (plus (plus (plus digits (times (plus r (smallQuery 1)) b)) (times d b)) out)
      (plus (plus digits (times (plus d (smallQuery 1)) b)) (minus out b)))

theorem portQuery_eval (B b r d w : Query) (t : Input) (i : ℕ) :
    (portQuery B b r d w).eval t i =
      portAddress (B.eval t i) (b.eval t i) (r.eval t i) (d.eval t i) (w.eval t i) := by
  have less (a b : Query) : (lessQuery a b).eval t i ≤ 1 := by
    rw [lessQuery_eval]
    exact Bool.toNat_le _
  have same (a b : Query) : (eqQuery a b).eval t i ≤ 1 := by
    rw [eqQuery_eval]
    exact Bool.toNat_le _
  simp only [portQuery,
    show ∀ a b yes no, (chooseQuery (lessQuery a b) yes no).eval t i =
        (if a.eval t i < b.eval t i then yes.eval t i else no.eval t i) from by
      intro a b yes no
      rw [chooseQuery_eval _ _ _ _ _ (less a b),lessQuery_eval]
      split <;> simp_all,
    show ∀ a b yes no, (chooseQuery (eqQuery a b) yes no).eval t i =
        (if a.eval t i = b.eval t i then yes.eval t i else no.eval t i) from by
      intro a b yes no
      rw [chooseQuery_eval _ _ _ _ _ (same a b),eqQuery_eval]
      split <;> simp_all,
    plus,times,minus,Query.eval,Arith.eval,smallQuery_eval,portAddress]

def levelPortQuery (F : ℕ) (level digits row wire : Query) : Query :=
  portQuery (.reindex (radixQuery F) level) (.reindex (radixDigitsQuery F) level) digits row wire

theorem levelPortQuery_exact (F : ℕ) (positive : 0 < F) (t : Input) (i : ℕ)
    (size : 2 ≤ t.length) (level digits row wire : Query)
    (fit : level.eval t i ≤ t.length.log2) (r : ℕ)
    (j : Fin r) (w : StateWire (radixDigits F t.length (level.eval t i)))
    (readDigits : digits.eval t i = r) (readRow : row.eval t i = j.val)
    (readWire : wire.eval t i = (columnChart _ w).val) :
    (levelPortQuery F level digits row wire).eval t i =
      (coreChart _ r (columnPorts j w)).val := by
  rw [levelPortQuery,portQuery_eval]
  simp only [Query.eval,radixQuery_eval F positive t size _ fit,radixDigitsQuery_eval F positive t size _ fit,
    readDigits,readRow,readWire]
  exact (columnPorts_index j w).symm

theorem levelPortQuery_workspace (F : ℕ) (level digits row wire : Query) :
    ∃ C, ∀ n, (levelPortQuery F level digits row wire).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(levelPortQuery F level digits row wire).workspaceBits_le⟩

end DepthReduction.Uniform.ShorRadixNodeProgram
