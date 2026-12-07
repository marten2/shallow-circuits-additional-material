module

public import DepthReduction.Uniform.TerminalMergeBanksCatalyst

/-! # Bounded numeric queries for the matching edges

The endpoint queries use the actual modular shifts of the two
matchings. The switch guard compares these endpoints before emitting
either edge.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript SwitchedReadout TerminalSeedSerialize

def cyclicSub (n a u : ℕ) : ℕ := (n+a-u)%n

def bEndpointQuery (n u : Query) : Query :=
  .arithAt .mod (.arithAt .sub (.arithAt .add n (smallQuery 1)) u) n

def abaEndpointQuery (n card u : Query) : Query :=
  let odd := eqQuery (.arithAt .mod card (smallQuery 2)) (smallQuery 1)
  let offset := chooseQuery odd (.arithAt .sub n (smallQuery 1)) (smallQuery 3)
  .arithAt .mod (.arithAt .sub (.arithAt .add n offset) u) n

def switchActiveQuery (n card u : Query) : Query :=
  .arithAt .sub (smallQuery 1) (eqQuery (bEndpointQuery n u) (abaEndpointQuery n card u))

theorem cyclicSub_eq_val {n : ℕ} [NeZero n] (a : ℕ) (u : ZMod n) :
    cyclicSub n a u.val = ((a : ZMod n)-u).val := by
  have bound : u.val ≤ n+a := u.val_lt.le.trans (Nat.le_add_right _ _)
  have e : ((n+a-u.val : ℕ) : ZMod n) = (a : ZMod n)-u := by
    rw [Nat.cast_sub bound, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  simpa only [cyclicSub,ZMod.val_natCast] using congrArg ZMod.val e

theorem catalystB_val {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (u : ZMod (2^k)) :
    ((Popout.catReg hk S).B u).val = cyclicSub (2^k) 1 u.val := by
  rw [cyclicSub_eq_val,Popout.catReg_B_apply,Catalyst.B,Nat.cast_one]

theorem catalystABA_val {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (u : ZMod (2^k)) :
    let K := Popout.catReg hk S
    ((K.A*K.B*K.A) u).val =
      cyclicSub (2^k) (if Odd S.1.card then 2^k-1 else 3) u.val := by
  change ((Popout.catReg hk S).A ((Popout.catReg hk S).B ((Popout.catReg hk S).A u))).val = _
  rw [Popout.catReg_A_apply,Popout.catReg_B_apply,Popout.catReg_A_apply,cyclicSub_eq_val]
  by_cases odd : Odd S.1.card
  · have wrap : ((2^k-1 : ℕ) : ZMod (2^k)) = -1 := by
      rw [Nat.cast_sub (show 1 ≤ 2^k by exact Nat.one_le_pow k 2 (by decide)),ZMod.natCast_self,Nat.cast_one,zero_sub]
    simp only [odd,ite_true,wrap,CatalystSplitting.A_S,decide_true,Catalyst.A,Catalyst.B]
    congr 1
    ring
  · simp only [odd,ite_false,CatalystSplitting.A_S,decide_false,Catalyst.A,Catalyst.B]
    congr 1
    norm_num
    ring

theorem bEndpointQuery_eval (n u : Query) (input : Input) (i : ℕ) :
    (bEndpointQuery n u).eval input i = cyclicSub (n.eval input i) 1 (u.eval input i) := by
  simp only [bEndpointQuery,cyclicSub,Query.eval,Arith.eval,smallQuery_eval]

theorem abaEndpointQuery_eval (n card u : Query) (input : Input) (i : ℕ) :
    (abaEndpointQuery n card u).eval input i =
      cyclicSub (n.eval input i) (if Odd (card.eval input i) then n.eval input i-1 else 3)
        (u.eval input i) := by
  unfold abaEndpointQuery
  have guard : (eqQuery (.arithAt .mod card (smallQuery 2)) (smallQuery 1)).eval input i =
      (decide (Odd (card.eval input i))).toNat := by
    simp only [eqQuery_eval,Nat.odd_iff,Query.eval,Arith.eval,smallQuery_eval]
  change (n.eval input i + _ - u.eval input i) % n.eval input i = _
  rw [chooseQuery_eval _ _ _ _ _ (by rw [guard]; exact Bool.toNat_le _),guard]
  by_cases h : Odd (card.eval input i) <;>
    simp [h,Query.eval,Arith.eval,cyclicSub]

theorem switchActiveQuery_eval {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (x : ZMod (2^k)) (n card u : Query) (input : Input) (i : ℕ)
    (nVal : n.eval input i = 2^k) (cardVal : card.eval input i = S.1.card)
    (coord : u.eval input i = x.val) :
    let K := Popout.catReg hk S
    (switchActiveQuery n card u).eval input i = (decide (K.B x ≠ (K.A*K.B*K.A) x)).toNat := by
  dsimp only
  unfold switchActiveQuery
  change 1 % (input.length+2)^2 - (eqQuery (bEndpointQuery n u)
    (abaEndpointQuery n card u)).eval input i = _
  have room : 1 < (input.length+2)^2 := by
    have h := Nat.pow_le_pow_left (show 2 ≤ input.length+2 by omega) 2
    omega
  rw [Nat.mod_eq_of_lt room,eqQuery_eval,
    bEndpointQuery_eval,abaEndpointQuery_eval,nVal,cardVal,coord,← catalystB_val hk S x,← catalystABA_val hk S x]
  simp only [(ZMod.val_injective (2^k)).eq_iff]
  by_cases h : (Popout.catReg hk S).B x =
    ((Popout.catReg hk S).A*(Popout.catReg hk S).B*(Popout.catReg hk S).A) x
  · rw [decide_eq_true h,decide_eq_false (fun hn => hn h)]
    rfl
  · rw [decide_eq_false h,decide_eq_true h]
    rfl

end DepthReduction.Uniform.TerminalMergeBanks
