module

public import DepthReduction.Uniform.ShorResidueBankNumbering
public import DepthReduction.Uniform.ShorFrameSerial

/-! # Source-emitted exponent broadcast in the residue-bank frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode ShorUniform ShorFrameSerial ShorWideCorrectionTape ShorProductCandidateTape
open TerminalSeedSerialize TerminalOrigins TerminalSource Exact.ShorModExp

noncomputable section

private def k := smallConstant
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def pos := positionQuery 25

abbrev bankDestinations (src : Source) : ℕ :=
  oddBankSize src.crtBound*lookupColumns src+
    (oddBankSize src.crtBound*src.exponentWidth+oddBankSize src.crtBound*sitePrivateWidth src)

private def destinationCount := sub sourceResidueBankWidth factorCount
private def copyLo := mul sourceBankSites sourceBankColumns
private def copyHi := add copyLo (mul sourceBankSites factorCount)

/-- Unchanged output and arithmetic work have no incoming edge. The copy
rectangle contains one occurrence of every exponent bit per site. -/
def bankOrigin (src : Source) (q : Fin (bankDestinations src)) : Option (Fin src.exponentWidth) :=
  let lo := oddBankSize src.crtBound*lookupColumns src
  if h : lo ≤ q.val ∧ q.val < lo+oddBankSize src.crtBound*src.exponentWidth then
    some ⟨(q.val-lo)%src.exponentWidth,Nat.mod_lt _ (by have := h.2; by_contra! e; simp [show src.exponentWidth=0 by omega] at this; omega)⟩
  else none

private def originField : Query :=
  chooseQuery (lessQuery pos copyLo) (k 0)
    (chooseQuery (lessQuery pos copyHi)
      (add (.arithAt .mod (sub pos copyLo) factorCount) (k 1)) (k 0))

/-- The same byte-emitted broadcast is used before and after the
parallel CRT sites. It needs only the supplied-square source tape. -/
@[no_expose] def emitBankBroadcast : Transducer :=
  emitScatter factorCount destinationCount originField

private theorem destinationCount_eval (src : Source) (i : ℕ) :
    destinationCount.eval src.tape i = bankDestinations src := by
  change sourceResidueBankWidth.eval src.tape i-factorCount.eval src.tape i = _
  rw [residueNumberedWidth_eval,factorCount_eval,show residueNumberedWidth src =
    src.exponentWidth+bankDestinations src by simp [Nat.add_assoc]]
  exact Nat.add_sub_cancel_left _ _

private theorem destination_fit (src : Source) (q : Fin (bankDestinations src)) :
    q.val < (src.tape.length+2)^25 := by
  let B := src.tape.length+2
  have work := residueBank_width src
  have dims := Fintype.card_congr (residueBankNumbering src)
  have size := src.tape_length
  have s := (oddBankSize_bound src.crtBound).trans (show src.crtBound+1 ≤ B by
    change 2*(src.exponentWidth*src.residueWidth+4)+1 ≤ src.tape.length+2
    omega)
  have cols : lookupColumns src ≤ B := by
    change src.crtBound+1 ≤ B
    change 2*(src.exponentWidth*src.residueWidth+4)+1 ≤ src.tape.length+2
    omega
  have row : oddBankSize src.crtBound*lookupColumns src ≤ B^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul s cols
  have width : bankDestinations src = oddBankSize src.crtBound*lookupColumns src+
      Fintype.card (BankPrivate src) := by
    unfold bankDestinations
    have work := Fintype.card_congr (sitePrivateNumbering src)
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_prod] at work ⊢
    rw [work]
  have room : 1602+B^2 ≤ B^4 := by
    have lo : 9 ≤ B := by dsimp [B]; omega
    have a : 9^3 ≤ B^3 := Nat.pow_le_pow_left lo _
    have b : B^2 ≤ B^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have c : 1602 ≤ 8*B^3 := by omega
    calc
      _ ≤ 8*B^3+B^3 := Nat.add_le_add c b
      _ = 9*B^3 := by ring
      _ ≤ B*B^3 := Nat.mul_le_mul_right _ lo
      _ = _ := by ring
  have big : B^2 ≤ B^2*B^21 := Nat.le_mul_of_pos_right _ (by positivity)
  have bound : bankDestinations src ≤ B^25 := calc
    _ ≤ B^2+1602*B^21 := by rw [width]; exact Nat.add_le_add row work
    _ ≤ (1602+B^2)*B^21 := by rw [Nat.add_mul]; omega
    _ ≤ B^4*B^21 := Nat.mul_le_mul_right _ room
    _ = _ := by rw [← pow_add]
  exact q.isLt.trans_le bound

private theorem read_originField (src : Source) (q : Fin (bankDestinations src)) :
    originField.eval src.tape q.val = (bankOrigin src q).elim 0 (fun j => j.val+1) := by
  have p := positionQuery_eval 25 src.tape q.val (destination_fit src q)
  have low : copyLo.eval src.tape q.val = oddBankSize src.crtBound*lookupColumns src := by
    simp [copyLo,mul,Query.eval,Arith.eval,sourceBankSites_eval,sourceBankColumns_eval]
  have high : copyHi.eval src.tape q.val = oddBankSize src.crtBound*lookupColumns src+
      oddBankSize src.crtBound*src.exponentWidth := by
    simp [copyHi,mul,add,Query.eval,Arith.eval,low,sourceBankSites_eval,factorCount_eval]
  have decideLT (a b yes no : Query) :
      (chooseQuery (lessQuery a b) yes no).eval src.tape q.val =
        if a.eval src.tape q.val < b.eval src.tape q.val then yes.eval src.tape q.val
        else no.eval src.tape q.val := by
    have bit : (lessQuery a b).eval src.tape q.val ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
    rw [chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
    split <;> simp_all
  rw [originField,decideLT,show pos.eval src.tape q.val = q.val from p,low]
  by_cases before : q.val < oddBankSize src.crtBound*lookupColumns src
  · rw [ite_eq_left before]
    simp [bankOrigin,show ¬ oddBankSize src.crtBound*lookupColumns src ≤ q.val by omega,
      k,smallConstant_eval _ _ _ (by decide : 0 < 32)]
  rw [ite_eq_right before,decideLT,show pos.eval src.tape q.val = q.val from p,high]
  by_cases inside : q.val < oddBankSize src.crtBound*lookupColumns src+
      oddBankSize src.crtBound*src.exponentWidth
  · rw [ite_eq_left inside]
    have ge : oddBankSize src.crtBound*lookupColumns src ≤ q.val := by omega
    simp only [bankOrigin,ge,inside,and_self,dite_true,Option.elim_some]
    change (pos.eval src.tape q.val-copyLo.eval src.tape q.val)%factorCount.eval src.tape q.val+
      (k 1).eval src.tape q.val = _
    rw [show pos.eval src.tape q.val = q.val from p,low,factorCount_eval,
      show (k 1).eval src.tape q.val = 1 from smallConstant_eval _ _ _ (by decide)]
  rw [ite_eq_right inside]
  simp [bankOrigin,inside,k,smallConstant_eval _ _ _ (by decide : 0 < 32)]


theorem emitBankBroadcast_output (src : Source) :
    emitBankBroadcast.output src.tape =
      Input.ofList (encode [(generatedLayer (bankOrigin src)).rename finSumFinEquiv.toEmbedding]).bits :=
  emitScatter_output _ _ _ _ _ (factorCount_eval _ _) (destinationCount_eval _ _) (read_originField _)

theorem emitBankBroadcast_workspace :
    ∃ C, ∀ n, emitBankBroadcast.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitBankBroadcast.workspaceBits_le⟩

end

end DepthReduction.Uniform.ShorResidueSource
