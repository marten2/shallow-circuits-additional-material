module

public import DepthReduction.Uniform.ShorResidueBankBroadcast

/-! # Exact coherent exponent-copy action in the numbered residue bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit ShorUniform NativeBank TerminalSource
open Exact.VasconcelosWideCircuit (relabel_basis)

set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev bankCopyBits (src : Source) := Fin src.exponentWidth ⊕ Fin (bankDestinations src)

def numberedBankWord (src : Source) (x : Fin src.exponentWidth → Bool)
    (y : ResidueOutput src → Bool) (copies : BankCopy src → Bool) : Fin (residueNumberedWidth src) → Bool :=
  bankWord src x y copies ∘ (residueBankNumbering src).symm

theorem bankCopyWidth (src : Source) :
    src.exponentWidth+bankDestinations src = residueNumberedWidth src := by
  unfold bankDestinations residueNumberedWidth
  omega

/-- The order-stable exponent copy chart, including the idle bits. -/
def exponentChart (src : Source) : bankCopyBits src ≃ Fin (residueNumberedWidth src) :=
  finSumFinEquiv.trans (finCongr (bankCopyWidth src))

/-- The two identical exponent-copy clocks in the complete residue circuit. -/
def bankCopyLayer (src : Source) : Layer (Fin (residueNumberedWidth src)) :=
  (generatedLayer (bankOrigin src)).rename (exponentChart src).toEmbedding

private theorem exponentChart_left (src : Source) (j : Fin src.exponentWidth) :
    exponentChart src (.inl j) = residueBankNumbering src (.inl (.inl j)) := by
  apply Fin.ext
  rw [residueBankNumbering_exp]
  rfl

private theorem exponentChart_right (src : Source) (q : Fin (bankDestinations src)) :
    (exponentChart src (.inr q)).val = src.exponentWidth+q.val := rfl

private theorem copyWord_eq (src : Source) (x : Fin src.exponentWidth → Bool)
    (y : ResidueOutput src → Bool) (copies : BankCopy src → Bool) :
    Scatter.copyWord (bankOrigin src) (numberedBankWord src x y copies ∘ exponentChart src) =
      numberedBankWord src x y (fun j => xor (copies j) (x j.2)) ∘ exponentChart src := by
  funext w
  rcases w with j|q
  · simp [Scatter.copyWord,exponentChart_left,numberedBankWord,bankWord]
  let W := residueBankNumbering src
  let lo := Exact.ShorModExp.oddBankSize src.crtBound*lookupColumns src
  let blocks := Exact.ShorModExp.oddBankSize src.crtBound*src.exponentWidth
  obtain ⟨w,placed⟩ := W.surjective (exponentChart src (Sum.inr q))
  have here : W.symm (exponentChart src (Sum.inr q)) = w := by rw [← placed,Equiv.symm_apply_apply]
  have idx : (W w).val = src.exponentWidth+q.val := by rw [placed,exponentChart_right]
  change xor (bankWord src x y copies (W.symm (exponentChart src (.inr q))))
    (((bankOrigin src q).map (fun j => bankWord src x y copies (W.symm (exponentChart src (.inl j))))).getD false) =
      bankWord src x y (fun j => xor (copies j) (x j.2)) (W.symm (exponentChart src (.inr q)))
  rw [here]
  have control : (fun j => bankWord src x y copies (W.symm (exponentChart src (.inl j)))) = x := by
    funext j
    rw [exponentChart_left]
    change bankWord src x y copies (W.symm (W (.inl (.inl j)))) = x j
    rw [Equiv.symm_apply_apply]
    rfl
  rw [control]
  rcases w with (j|⟨i,j⟩)|(⟨i,j⟩|⟨i,j⟩)
  · change (residueBankNumbering src (.inl (.inl j))).val = _ at idx
    rw [residueBankNumbering_exp] at idx
    omega
  · change (residueBankNumbering src (.inl (.inr (i,j)))).val = _ at idx
    rw [residueBankNumbering_output] at idx
    have bound : i.val*lookupColumns src+j.val < lo := by
      calc
        _ < (i.val+1)*lookupColumns src := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        _ ≤ lo := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    have off : bankOrigin src q = none := by
      unfold bankOrigin
      rw [dite_eq_right]
      change ¬ (lo ≤ q.val ∧ q.val < lo+blocks)
      omega
    simp [off,bankWord]
  · change (residueBankNumbering src (.inr (.inl (i,j)))).val = _ at idx
    rw [residueBankNumbering_copy] at idx
    have bound : i.val*src.exponentWidth+j.val < blocks := by
      calc
        _ < (i.val+1)*src.exponentWidth := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        _ ≤ blocks := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    have value : q.val = lo+i.val*src.exponentWidth+j.val := by change _ at idx; dsimp [lo]; omega
    have own : bankOrigin src q = some j := by
      unfold bankOrigin
      have inside : lo ≤ q.val ∧ q.val < lo+blocks := by omega
      rw [dite_eq_left (show _ from inside)]
      congr 1
      apply Fin.ext
      change (q.val-lo)%src.exponentWidth = j.val
      rw [value,show lo+i.val*src.exponentWidth+j.val-lo = j.val+i.val*src.exponentWidth by omega,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
    simp [own,bankWord]
  · change (residueBankNumbering src (.inr (.inr (i,j)))).val = _ at idx
    rw [residueBankNumbering_private] at idx
    have off : bankOrigin src q = none := by
      unfold bankOrigin
      rw [dite_eq_right]
      change ¬ (lo ≤ q.val ∧ q.val < lo+blocks)
      dsimp [lo,blocks]
      omega
    simp [off,bankWord]

/-- The emitted exponent copy clock toggles exactly the copies in the
canonical bank word. The same circuit uncomputes them after lookup. -/
theorem bankCopyLayer_basis (src : Source) (x : Fin src.exponentWidth → Bool)
    (y : ResidueOutput src → Bool) (copies : BankCopy src → Bool) :
    run [bankCopyLayer src] (basis (numberedBankWord src x y copies)) =
      basis (numberedBankWord src x y (fun j => xor (copies j) (x j.2))) := by
  let e := exponentChart src
  let b := numberedBankWord src x y copies
  let c := numberedBankWord src x y (fun j => xor (copies j) (x j.2))
  have image (v : Fin (residueNumberedWidth src) → Bool) : relabel e (basis (v ∘ e)) = basis v := by
    rw [relabel_basis]
    congr 1
    funext q
    simp [Function.comp_def]
  rw [← image b,← image c]
  change run ([generatedLayer (bankOrigin src)].map (Layer.rename e.toEmbedding))
    (relabel e (basis (b ∘ e))) = _
  rw [rename_run,generatedLayer_action,residueScatter_basis,copyWord_eq]

end
end DepthReduction.Uniform.ShorResidueSource
