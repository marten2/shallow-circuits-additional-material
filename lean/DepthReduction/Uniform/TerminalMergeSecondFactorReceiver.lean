module

public import DepthReduction.Uniform.TerminalMergeSecondFactorStream

/-! # Receiver names at source-derived second-stage factor slots -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver TerminalSeedSerialize

def factorReceiver (c : ActiveChain) (J : Fin (nPairs c)) (m : (pairData c J).T2) :
    Lit (pairData c J) → Receiver c
  | .pair a .. | .edge a .. => .edge (mono1 c J a) (mono2 c J m)
  | _ => .host (mono2 c J m)

theorem factorReceiver_eq_inRecv (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) :
    factorReceiver c J x.1 ((pairData c J).litOf x) = inRecv c J x := by
  unfold inRecv
  cases (pairData c J).litOf x <;> rfl

/-- Native slots name their D₂ host. Pair and edge slots name the
adjacent D₁→D₂ edge, with the D₁ ordinal decoded from that same slot. -/
def factorReceiverQuery (bound : ℕ) (lane : FactorLane) (pair mono slot : Query) : Query :=
  let even := Query.arithAt .mul (smallQuery 2) pair
  let odd := Query.arithAt .add even (smallQuery 1)
  let right := pairQuery odd mono
  match lane with
  | .inl _ => pairQuery (smallQuery 1) right
  | .inr _ =>
    let left := pairQuery even (monomialOrdinal bound slot)
    pairQuery (smallQuery 0) (pairQuery left right)

theorem nativeFactorReceiver_eval (bound : ℕ) (kind : NativeFactorKind) (pair mono slot : Query)
    (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c)) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (p : Fin ((pairData c J).k2 m))
    (t : Input) (i : ℕ) (f : Lit (pairData c J))
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (picked : nativeFactorAt kind (pairData c J) m S p = some f) :
    (factorReceiverQuery bound (.inl kind) pair mono slot).eval t i = receiverName old (factorReceiver c J m f) := by
  have h : f ∈ nativeFactors kind (pairData c J) m S :=
    List.mem_filterMap.mpr ⟨p,List.mem_finRange p,picked⟩
  have tag := (mem_nativeFactors_iff kind _ m S f).mp h |>.2
  cases kind <;> cases f <;> simp [factorTag,NativeFactorKind.tag] at tag
  all_goals
    simp only [factorReceiverQuery,pairQuery_eval,Query.eval,Arith.eval,smallQuery_eval,jVal,mVal,
      factorReceiver,receiverName,monoName,mono2]

private theorem leftOrdinal_fromAddress (c : ActiveChain) (J : Fin (nPairs c)) (bound : ℕ)
    (a : (pairData c J).T1) (T : CatalystSplitting.Subsets ((pairData c J).k1 a))
    (u : ZMod (2^((pairData c J).k1 a))) (p : ℕ) (pFit : p < bound+1)
    (fit : (pairData c J).k1 a ≤ bound) (slot : Query) (t : Input) (i : ℕ)
    (address : slot.eval t i = slotIndex bound a.val.val (subsetName T) p (u.val/2)) :
    (monomialOrdinal bound slot).eval t i = a.val.val := by
  have powLe := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) fit
  have sFit := (subsetName_lt T).trans_le powLe
  have uFit := u.val_lt.trans_le powLe
  exact (slotFields_eval bound a.val.val (subsetName T) p (u.val/2) slot t i address sFit pFit (by omega)).1

theorem crossFactorReceiver_eval (bound : ℕ) (kind : CrossFactorKind) (pair mono slot : Query)
    (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c)) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (t : Input) (i : ℕ) (f : Lit (pairData c J))
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (picked : crossFactorAt kind (pairData c J) m S bound (slot.eval t i) = some f) :
    (factorReceiverQuery bound (.inr kind) pair mono slot).eval t i = receiverName old (factorReceiver c J m f) := by
  obtain ⟨address,lane⟩ := crossFactorAt_info kind _ m S bound (slot.eval t i) f picked
  cases f with
  | beta1 _ | erase _ | alpha2 _ => simp [crossFactorLane] at lane
  | pair a T u =>
    have left := leftOrdinal_fromAddress c J bound a T u 0 (by omega) (leftArity a) slot t i address.symm
    simp only [factorReceiverQuery,pairQuery_eval,Query.eval,Arith.eval,smallQuery_eval,jVal,mVal,left,
      factorReceiver,receiverName,monoName,mono1,mono2]
  | edge a T u _ p =>
    have pFit := p.isLt
    have aFit := leftArity a
    have left := leftOrdinal_fromAddress c J bound a T u p.val (by omega) aFit slot t i address.symm
    simp only [factorReceiverQuery,pairQuery_eval,Query.eval,Arith.eval,smallQuery_eval,jVal,mVal,left,
      factorReceiver,receiverName,monoName,mono1,mono2]

end DepthReduction.Uniform.TerminalMergeSchedule
