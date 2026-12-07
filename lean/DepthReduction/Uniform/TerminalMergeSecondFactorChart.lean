module

public import DepthReduction.Uniform.TerminalMergeSecondFactorOrder
public import DepthReduction.Uniform.TerminalMergeSecondNames

/-! # Name inner wires by a source factor instead of a list ordinal -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript Merge Pair PairData TerminalMergeReceiver TerminalSeedSerialize

noncomputable section

def factorWireName {P : PairData} (wire : P.Y → ℕ) : PairWire P → ℕ
  | .inner i S τ r w => Nat.pair 7 (Nat.pair i.val.val (Nat.pair (subsetName S)
      (Nat.pair τ.val.val (Nat.pair (factorName wire ((P.hPrime i S).get r)) (catalystName w)))))
  | w => pairWireName wire w

theorem factorWireName_injective {P : PairData} (wire : P.Y → ℕ) (inj : Function.Injective wire) :
    Function.Injective (factorWireName wire) := by
  intro a b h
  cases a <;> cases b <;>
    simp [factorWireName,pairWireName] at h
  case data.data => exact congrArg PairWire.data (inj h)
  case port.port => exact congrArg PairWire.port (inj h)
  case work.work => exact congrArg PairWire.work (inj h)
  case pre.pre => exact congrArg PairWire.pre (Subtype.ext (inj h))
  case lab.lab => exact congrArg PairWire.lab (Subtype.ext (inj h))
  case outer1.outer1 i r i' r' =>
    have same : i = i' := Subtype.ext (Fin.ext h.1)
    subst i'
    rw [catalystName_injective h.2]
  case outer2.outer2 i r i' r' =>
    have same : i = i' := Subtype.ext (Fin.ext h.1)
    subst i'
    rw [catalystName_injective h.2]
  case inner.inner i S τ r w i' S' τ' r' w' =>
    have same : i = i' := Subtype.ext (Fin.ext h.1)
    subst i'
    have subset : S = S' := subsetName_injective h.2.1
    subst S'
    have tau : τ = τ' := Subtype.ext (ZMod.val_injective _ h.2.2.1)
    subst τ'
    have factor : r = r' := (factorRankEquiv P wire inj i S).injective
      (Subtype.ext (by simpa only [factorRankEquiv_val,List.get_eq_getElem] using h.2.2.2.1))
    subst r'
    rw [catalystName_injective h.2.2.2.2]

/-- Rename exactly the used wire-name range, with the inverse determined
by injectivity of both charts. -/
def factorWireRelabel {P : PairData} (wire : P.Y → ℕ) (inj : Function.Injective wire) :
    Set.range (pairWireName wire) ≃ Set.range (factorWireName wire) :=
  (Equiv.ofInjective _ (pairWireName_injective wire inj)).symm.trans
    (Equiv.ofInjective _ (factorWireName_injective wire inj))

theorem factorWireRelabel_apply {P : PairData} (wire : P.Y → ℕ) (inj : Function.Injective wire)
    (w : PairWire P) :
    (factorWireRelabel wire inj ⟨pairWireName wire w,⟨w,rfl⟩⟩).val = factorWireName wire w := by
  simp [factorWireRelabel]

def factorPairName {c : ActiveChain} (old : c.Register → ℕ) (w : Merge.PairRes c) : ℕ :=
  Nat.pair w.1.val (factorWireName (P := pairData c w.1) (fun a => old (show ActiveY c w.1 from a).val) w.2.val)

theorem factorPairName_injective {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) :
    Function.Injective (factorPairName old) := by
  rintro ⟨j,w⟩ ⟨j',w'⟩ h
  rw [factorPairName,factorPairName,Nat.pair_eq_pair] at h
  have same : j = j' := Fin.ext h.1
  subst j'
  have eq : w = w' := Subtype.ext ((factorWireName_injective _
    (fun _ _ h => Subtype.ext (inj h))) h.2)
  rw [eq]

def factorSymbolicName {c : ActiveChain} (old : c.Register → ℕ) : Merge.Sym c → ℕ
  | .old a => Nat.pair 0 (old a)
  | .wire w => Nat.pair 1 (factorPairName old w)
  | .all w => Nat.pair 2 (factorPairName old w)
  | .recv w r => Nat.pair 3 (Nat.pair (factorPairName old w) (receiverName old r))
  | .ret x => Nat.pair 4 (retName old x)

theorem factorSymbolicName_injective {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) :
    Function.Injective (factorSymbolicName old) := by
  intro a b h
  cases a <;> cases b <;>
    simp [factorSymbolicName,(factorPairName_injective old inj).eq_iff,(retName_injective old inj).eq_iff,
      (receiverName_injective old inj).eq_iff,inj.eq_iff] at h ⊢ <;> exact h

/-- The inner coordinate emitter's factor input now uses its source
descriptor. The remaining fields coincide with the ordinal chart. -/
theorem innerCoordQuery_descriptor_eval (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (d : Receiver c) (x : (pairData c J).InnerIdx)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x + 2))
    (u : ZMod (2^((pairData c J).tOf x + 2)))
    (input : Input) (idx : ℕ) (j mq sq tq rq iq uq : Query)
    (jVal : j.eval input idx = J.val) (mVal : mq.eval input idx = x.1.val.val)
    (sVal : sq.eval input idx = subsetName x.2.1) (tVal : tq.eval input idx = x.2.2.1.val.val)
    (rVal : rq.eval input idx = factorName (fun a => old (show ActiveY c J from a).val)
      ((pairData c J).litOf x))
    (iVal : iq.eval input idx = subsetName S) (uVal : uq.eval input idx = u.val) :
    (innerCoordQuery j mq sq tq rq iq uq).eval input idx =
      factorSymbolicName old (recvOr c J d ((pairData c J).kinCoord x S u)) := by
  have record : recvOr c J d ((pairData c J).kinCoord x S u) =
      .wire ⟨J,⟨(pairData c J).kinCoord x S u,rfl⟩⟩ := by rfl
  rw [record]
  simp only [innerCoordQuery,pairQuery_eval,smallQuery_eval,jVal,mVal,sVal,tVal,rVal,iVal,uVal,
    factorSymbolicName,factorPairName,kinCoord,kinWire,factorWireName,catalystName,litOf]
  rfl

end

end DepthReduction.Uniform.TerminalMergeBanks
