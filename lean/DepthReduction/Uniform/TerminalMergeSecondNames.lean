module

public import DepthReduction.Uniform.TerminalMergeBanksNames

/-! # Arithmetic names for the second-stage catalyst

The outer catalyst is copied to the retirement receiver. Inner
catalyst coordinates are record wires at their own position; they
must never be given the outer receiver's copy name. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript Pair PairData Merge TerminalMergeReceiver TerminalSeedSerialize

def secondReceiverQuery (j r target : Query) : Query :=
  pairQuery (smallQuery 3) (pairQuery r (pairQuery j target))

def outer2CoordQuery (j receiver mono subset coord : Query) : Query :=
  let wire := pairQuery (smallQuery 6) (pairQuery mono (pairQuery subset coord))
  pairQuery (smallQuery 3) (pairQuery (pairQuery j wire) receiver)

def secondCoordQuery (j r target mono subset coord : Query) : Query :=
  outer2CoordQuery j (secondReceiverQuery j r target) mono subset coord

def innerCoordQuery (j mono subset tau factor innerSubset coord : Query) : Query :=
  let wire := pairQuery (smallQuery 7) (pairQuery mono (pairQuery subset
    (pairQuery tau (pairQuery factor (pairQuery innerSubset coord)))))
  pairQuery (smallQuery 1) (pairQuery j wire)

theorem outer2CoordQuery_eval (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (d : Receiver c) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (input : Input) (idx : ℕ)
    (j dq mq sq uq : Query)
    (jVal : j.eval input idx = J.val) (dVal : dq.eval input idx = receiverName old d)
    (mVal : mq.eval input idx = m.val.val) (sVal : sq.eval input idx = subsetName S)
    (uVal : uq.eval input idx = u.val) :
    (outer2CoordQuery j dq mq sq uq).eval input idx =
      symbolicName old (recvOr c J d ((pairData c J).k2coord m S u)) := by
  rw [recvOr,dite_eq_left (show ((pairData c J).k2coord m S u).isData = false ∧
      isCopied ((pairData c J).k2coord m S u) = true from ⟨rfl,rfl⟩)]
  simp only [outer2CoordQuery,pairQuery_eval,smallQuery_eval,jVal,dVal,mVal,sVal,uVal,
    k2coord,symbolicName,pairName,pairWireName,catalystName]

theorem secondCoordQuery_eval (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J)
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m)))
    (input : Input) (idx : ℕ) (j rq tq mq sq uq : Query)
    (jVal : j.eval input idx = J.val) (rVal : rq.eval input idx = retTag r)
    (tVal : tq.eval input idx = old a.val) (mVal : mq.eval input idx = m.val.val)
    (sVal : sq.eval input idx = subsetName S) (uVal : uq.eval input idx = u.val) :
    (secondCoordQuery j rq tq mq sq uq).eval input idx =
      symbolicName old (recvOr c J (.ret r J a.val) ((pairData c J).k2coord m S u)) := by
  apply outer2CoordQuery_eval c old J (.ret r J a.val) m S u input idx _ _ _ _ _
    jVal _ mVal sVal uVal
  simp only [secondReceiverQuery,pairQuery_eval,smallQuery_eval,jVal,rVal,tVal,receiverName]

theorem innerCoordQuery_eval (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (d : Receiver c) (x : (pairData c J).InnerIdx)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x + 2))
    (u : ZMod (2^((pairData c J).tOf x + 2)))
    (input : Input) (idx : ℕ) (j mq sq tq rq iq uq : Query)
    (jVal : j.eval input idx = J.val) (mVal : mq.eval input idx = x.1.val.val)
    (sVal : sq.eval input idx = subsetName x.2.1) (tVal : tq.eval input idx = x.2.2.1.val.val)
    (rVal : rq.eval input idx = x.2.2.2.val) (iVal : iq.eval input idx = subsetName S)
    (uVal : uq.eval input idx = u.val) :
    (innerCoordQuery j mq sq tq rq iq uq).eval input idx =
      symbolicName old (recvOr c J d ((pairData c J).kinCoord x S u)) := by
  have record : recvOr c J d ((pairData c J).kinCoord x S u) =
      .wire ⟨J,⟨(pairData c J).kinCoord x S u,rfl⟩⟩ := by rfl
  rw [record]
  simp only [innerCoordQuery,pairQuery_eval,smallQuery_eval,jVal,mVal,sVal,tVal,rVal,iVal,uVal,
    symbolicName,pairName,kinCoord,kinWire,pairWireName,catalystName]
  rfl

end DepthReduction.Uniform.TerminalMergeBanks
