module

public import DepthReduction.Uniform.TerminalMergeSecondSwitchSlots

/-! # Read inner-record dependencies for the substituted κ₁ kernel

A record slot of an inner factor writes into `Φ`. Its receiver in an
output read is irrelevant to the record identity. Decode the pair
resource from the checked receiver-specific name, after checking that
the selected literal slot is a record slot.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalMergeBanks TerminalSeedSerialize PairingQueries

noncomputable section

def innerRecordSlotQuery (factor slot : Query) : Query :=
  let tag := firstAt factor
  orQuery (eqQuery tag (smallQuery 1))
    (andQuery (lessQuery (smallQuery 2) tag) (lessQuery slot (smallQuery 2)))

def innerRecordResourceQuery (bound degree : ℕ) (pair mono factor slot : Query) : Query :=
  firstAt (secondAt (switchLiteralQuery bound degree pair mono factor slot))

theorem innerRecordSlotQuery_eval {P : PairData} (wire : P.Y → ℕ) (f : Lit P) (p : Fin f.t)
    (factor slot : Query) (t : Input) (i : ℕ)
    (code : factor.eval t i = factorName wire f) (atSlot : slot.eval t i = p.val) :
    (innerRecordSlotQuery factor slot).eval t i = (f.slots p).recWire.isSome.toNat := by
  have fp : p.val < f.t := p.isLt
  cases f <;> simp only [Lit.t] at fp <;>
    simp [innerRecordSlotQuery,orQuery,andQuery,eqQuery_eval,lessQuery_eval,firstAt_eval,
      factorName,code,atSlot,smallQuery_eval,numeral_eval,Query.eval,Arith.eval,Lit.slots,Slot.recWire]
  · fin_cases p <;> rfl
  · fin_cases p <;> rfl

theorem innerRecordSlot_copied {P : PairData} (f : Lit P) (p : Fin f.t) (w : PairWire P)
    (h : (f.slots p).recWire = some w) :
    (f.slots p).wire = w ∧ w.isData = false ∧ isCopied w = true := by
  cases f <;> simp only [Lit.slots,Slot.recWire,Slot.wire,Option.some.injEq,reduceCtorEq] at h ⊢
  · subst w; exact ⟨rfl,rfl,rfl⟩
  · fin_cases p <;>
      have eq := Option.some.inj (show some _ = some w from h) <;>
      cases eq <;> exact ⟨rfl,rfl,rfl⟩
  · fin_cases p
    · have eq := Option.some.inj (show some _ = some w from h)
      cases eq
      exact ⟨rfl,rfl,rfl⟩
    · have eq := Option.some.inj (show some _ = some w from h)
      cases eq
      exact ⟨rfl,rfl,rfl⟩
    · cases (show (none : Option (PairWire P)) = some w from h)

theorem innerRecordResourceQuery_eval (bound degree : ℕ) (pair mono factor slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (f : Lit (pairData c J)) (p : Fin f.t)
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : i < (t.length+2)^degree)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (fVal : factor.eval t i = factorName (fun a : ActiveY c J => name a.val.val) f)
    (pVal : slot.eval t i = p.val) (w : (pairData c J).Res)
    (record : (f.slots p).recWire = some w.val) :
    (innerRecordResourceQuery bound degree pair mono factor slot).eval t i =
      factorPairName (fun a : c.Register => name a.val) ⟨J,w⟩ := by
  obtain ⟨lit,copied1,copied2⟩ := innerRecordSlot_copied f p w.val record
  have chosen := switchLiteralQuery_eval bound degree pair mono factor slot c name inj cuts table hd hro J m f p
    t i raw room leftArity jVal mVal fVal pVal
  rw [lit,recvOr,dite_eq_left (And.intro copied1 copied2)] at chosen
  have resource : (⟨J,⟨w.val,copied1⟩⟩ : PairRes c) = ⟨J,w⟩ := by
    cases w
    rfl
  simp only [innerRecordResourceQuery,firstAt_eval,secondAt_eval,chosen,resource,factorSymbolicName,Nat.unpair_pair]

end

end DepthReduction.Uniform.TerminalMergeSchedule
