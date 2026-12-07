module

public import DepthReduction.Uniform.TerminalMergeBanksEdges
public import DepthReduction.Uniform.TerminalMergeReceiverNames

/-! # Receiver-specific names for first-stage retirement

The bounded formulas name the selected copies, not the catalyst head.
Their destination includes both the retirement target and the sending
monomial. The same name equations apply to every pair and bank size.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript Pair PairData Merge TerminalMergeReceiver TerminalSeedSerialize

def firstReceiverQuery (j r target mono : Query) : Query :=
  let sender := pairQuery (.arithAt .mul (smallQuery 2) j) mono
  pairQuery (smallQuery 4) (pairQuery r (pairQuery j (pairQuery target sender)))

def firstCoordQuery (j r target mono subset coord : Query) : Query :=
  let wire := pairQuery (smallQuery 5) (pairQuery mono (pairQuery subset coord))
  pairQuery (smallQuery 3) (pairQuery (pairQuery j wire) (firstReceiverQuery j r target mono))

def firstTargetQuery (j r target : Query) : Query :=
  pairQuery (smallQuery 4) (pairQuery j (pairQuery r target))

def firstLabelQuery (j r target mono label isLab : Query) : Query :=
  let lab := pairQuery (smallQuery 4) label
  let port := pairQuery (smallQuery 1) label
  let nameLab := pairQuery (smallQuery 3) (pairQuery (pairQuery j lab) (firstReceiverQuery j r target mono))
  let namePort := pairQuery (smallQuery 1) (pairQuery j port)
  chooseQuery isLab nameLab namePort

theorem firstCoordQuery_eval (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J)
    (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (u : ZMod (2^((pairData c J).k1 m)))
    (input : Input) (idx : ℕ) (j rq tq mq sq uq : Query)
    (jVal : j.eval input idx = J.val) (rVal : rq.eval input idx = retTag r)
    (tVal : tq.eval input idx = old a.val) (mVal : mq.eval input idx = m.val.val)
    (sVal : sq.eval input idx = subsetName S) (uVal : uq.eval input idx = u.val) :
    (firstCoordQuery j rq tq mq sq uq).eval input idx =
      symbolicName old (recvOr c J (.retM r J a.val (mono1 c J m)) ((pairData c J).k1coord m S u)) := by
  rw [recvOr,dite_eq_left (show ((pairData c J).k1coord m S u).isData = false ∧
      isCopied ((pairData c J).k1coord m S u) = true from ⟨rfl,rfl⟩)]
  simp only [firstCoordQuery,firstReceiverQuery,pairQuery_eval,Query.eval,Arith.eval,
    smallQuery_eval,jVal,rVal,tVal,mVal,sVal,uVal,k1coord,symbolicName,pairName,pairWireName,
    catalystName,receiverName,monoName,mono1]

theorem firstTargetQuery_eval (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (active : retActive c J r a = true)
    (input : Input) (idx : ℕ) (j rq tq : Query)
    (jVal : j.eval input idx = J.val) (rVal : rq.eval input idx = retTag r)
    (tVal : tq.eval input idx = old a.val) :
    (firstTargetQuery j rq tq).eval input idx =
      symbolicName old (.ret ⟨J,⟨(r,a),active⟩⟩) := by
  simp only [firstTargetQuery,pairQuery_eval,smallQuery_eval,jVal,rVal,tVal,symbolicName,retName]

private theorem labelLit_lab (P : PairData) (m : P.T1) (p : Fin (P.k1 m))
    (h : P.side (P.wire1 m p) = .y0) : P.labelLit1 m p = .lab ⟨_,h⟩ := by
  unfold labelLit1
  split
  · rfl
  · next diff => exact (diff h).elim

private theorem labelLit_port (P : PairData) (m : P.T1) (p : Fin (P.k1 m))
    (h : P.side (P.wire1 m p) ≠ .y0) : P.labelLit1 m p = .port (P.wire1 m p) := by
  unfold labelLit1
  split
  · next e => exact (h e).elim
  · rfl

theorem firstLabelQuery_eval (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J)
    (m : (pairData c J).T1) (p : Fin ((pairData c J).k1 m))
    (input : Input) (idx : ℕ) (j rq tq mq lq isLab : Query)
    (jVal : j.eval input idx = J.val) (rVal : rq.eval input idx = retTag r)
    (tVal : tq.eval input idx = old a.val) (mVal : mq.eval input idx = m.val.val)
    (lVal : lq.eval input idx = old ((pairData c J).wire1 m p).val)
    (labVal : isLab.eval input idx = (decide ((pairData c J).side ((pairData c J).wire1 m p) = .y0)).toNat) :
    (firstLabelQuery j rq tq mq lq isLab).eval input idx =
      symbolicName old (recvOr c J (.retM r J a.val (mono1 c J m)) ((pairData c J).labelLit1 m p)) := by
  have fit : isLab.eval input idx ≤ 1 := labVal ▸ Bool.toNat_le _
  unfold firstLabelQuery
  rw [chooseQuery_eval _ _ _ _ _ fit,labVal]
  by_cases h : (pairData c J).side ((pairData c J).wire1 m p) = .y0
  · rw [labelLit_lab _ _ _ h,decide_eq_true h]
    let w : PairWire (pairData c J) := .lab ⟨_,h⟩
    rw [recvOr,dite_eq_left (show w.isData = false ∧ isCopied w = true from ⟨rfl,rfl⟩)]
    simp only [Bool.toNat_true,ite_true,pairQuery_eval,firstReceiverQuery,Query.eval,
      Arith.eval,smallQuery_eval,jVal,rVal,tVal,mVal,lVal,symbolicName,pairName,pairWireName,
      receiverName,monoName,mono1]
  · rw [labelLit_port _ _ _ h,decide_eq_false h]
    simp only [Bool.toNat_false,Nat.zero_ne_one,ite_false,pairQuery_eval,smallQuery_eval,
      jVal,lVal,recvOr,isCopied,Bool.false_eq_true,and_false]
    rfl

end DepthReduction.Uniform.TerminalMergeBanks
