module

public import DepthReduction.Uniform.TerminalMergeCombinedEdgePiece
public import DepthReduction.Uniform.TerminalMergeSecondWriterOrder

/-! # Emit previous-pair occurrences read by a combined label -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  ShorProductCoefficientStream ShorWideStream

noncomputable section

open scoped Classical

def labelContextMatch (source : Option Query) (ctx : LabelCtx) (t : Input) (i : ℕ) : Prop :=
  match source,ctx with
  | none,.write => True
  | some q,.mono m => q.eval t i = monoName m
  | _,_ => False

def labelContextReceiver (prev target prevMono : Query) (source : Option Query) : Query :=
  match source with
  | none => pairQuery (smallQuery 2) (pairQuery (Query.arithAt .add prev (smallQuery 1)) target)
  | some m => pairQuery (smallQuery 0) (pairQuery
      (pairQuery (.arithAt .add (.arithAt .mul (smallQuery 2) prev) (smallQuery 1)) prevMono) m)

theorem labelContextReceiver_eval (prev target prevMono : Query) (source : Option Query)
    (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c))
    (a : ActiveY c J) (m : (pairData c J).T2) (ctx : LabelCtx) (t : Input) (i : ℕ)
    (jVal : prev.eval t i = J.val) (aVal : target.eval t i = old a.val)
    (mVal : prevMono.eval t i = m.val.val) (ctxVal : labelContextMatch source ctx t i) :
    (labelContextReceiver prev target prevMono source).eval t i =
      receiverName old (ctxRecv c J a.val ctx m) := by
  cases source <;> cases ctx <;> simp only [labelContextMatch] at ctxVal
  · simp [labelContextReceiver,ctxRecv,receiverName,pairQuery_eval,Query.eval,Arith.eval,
      smallQuery_eval,jVal,aVal]
  · simp [labelContextReceiver,ctxRecv,receiverName,pairQuery_eval,Query.eval,Arith.eval,
      smallQuery_eval,jVal,mVal,ctxVal,monoName,mono2]

private def labelM2SlotOn (bound degree : ℕ) (pair slot target : Query) : Query :=
  let f := scheduledSecondFields bound degree pair slot
  andQuery (secondSlotGuard bound degree pair slot)
    (andQuery f.inSubset (eqQuery f.target target))

@[no_expose] def labelM2SlotTape (bound degree : ℕ) (pair slot target : Query) (source : Option Query) : Transducer :=
  let f := scheduledSecondFields bound degree pair slot
  indexedVariableChoice degree (labelM2SlotOn bound degree pair slot target)
    (labelPieceTape degree bound f (labelContextReceiver f.pair target f.monomial source))
    (indexedUnaryValue degree (smallQuery 0))

def labelM2DescriptorRow (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) (ctx : LabelCtx)
    (x : SecondDescriptor (pairData c J)) : Poly (Sym c) :=
  if x.2.2.1 ∈ x.2.1.val ∧ (pairData c J).wire2 x.1 x.2.2.1 = a then
    secondPieceAt c J (ctxRecv c J a.val ctx x.1) x.1 x.2.1 x.2.2.2
  else []

def labelM2SlotRow (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) (ctx : LabelCtx)
    (bound mono subset literal half : ℕ) : Poly (Sym c) :=
  ((secondDescriptorDigits (pairData c J) bound mono subset literal half).map
    (labelM2DescriptorRow c J a ctx)).getD []

private theorem emptyLabelM2Slot_output (bound degree : ℕ) (pair slot target : Query) (source : Option Query)
    (t : Input) (i : ℕ) (room : i < (t.length+2)^degree)
    (off : (labelM2SlotOn bound degree pair slot target).eval t i = 0) :
    indexedOutput degree (labelM2SlotTape bound degree pair slot target source) t i = Input.ofList (putBank []) := by
  rw [labelM2SlotTape,indexedVariableChoice_output _ _ _ _ _ _ room false off,ite_eq_right (by decide),
    indexedUnaryValue_output _ _ _ _ room,smallQuery_eval]
  rfl

set_option maxHeartbeats 950000 in
theorem labelM2SlotTape_output (bound degree : ℕ) (pair slot target : Query) (source : Option Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (a : ActiveY c J) (ctx : LabelCtx) (t : Input) (idx mono subset literal half : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fits : idx < (t.length+2)^degree)
    (leftArity : ∀ x : (pairData c J).T1, (pairData c J).k1 x ≤ bound)
    (jVal : pair.eval t idx = J.val) (sVal : slot.eval t idx = slotIndex bound mono subset literal half)
    (aVal : target.eval t idx = name a.val.val) (ctxVal : labelContextMatch source ctx t idx)
    (hs : subset < 2^bound) (hl : literal < bound+1) (he : half < 2^bound) :
    ∃ rows : Poly (Sym c), rows.Perm (labelM2SlotRow c J a ctx bound mono subset literal half) ∧
      indexedOutput degree (labelM2SlotTape bound degree pair slot target source) t idx =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let P := pairData c J
  let f := scheduledSecondFields bound degree pair slot
  have guard := secondSlotGuard_eval bound degree pair slot c name cuts hd hro J t idx mono subset literal half
    raw fits jVal sVal hs hl he
  have empty (off : (labelM2SlotOn bound degree pair slot target).eval t idx = 0) :
      ∃ rows : Poly (Sym c), rows.Perm [] ∧ indexedOutput degree (labelM2SlotTape bound degree pair slot target source) t idx =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) :=
    ⟨[],.refl _,emptyLabelM2Slot_output bound degree pair slot target source t idx fits off⟩
  have geometryOff (off : (secondSlotGuard bound degree pair slot).eval t idx = 0) :
      (labelM2SlotOn bound degree pair slot target).eval t idx = 0 := by
    change (secondSlotGuard bound degree pair slot).eval t idx * _ = 0
    rw [off,Nat.zero_mul]
  by_cases inBank : mono < P.D2.length
  · rw [labelM2SlotRow,secondDescriptorDigits,dite_eq_left inBank]
    let d := (P.D2.get ⟨mono,inBank⟩).length
    rw [dite_eq_left inBank] at guard
    by_cases valid : inRectangle bound d subset literal half
    · rw [dite_eq_left valid]
      let m : P.T2 := ⟨⟨mono,inBank⟩,List.ne_nil_of_length_pos (by have := valid.2.1; omega)⟩
      let S : CatalystSplitting.Subsets (P.k2 m) :=
        subsetFromName d subset valid.2.2.1 valid.2.2.2.1
      let p : Fin (P.k2 m) := ⟨literal,valid.2.1⟩
      let u : ZMod (2^(P.k2 m)) := (2*half : ℕ)
      let w := P.wire2 m p
      have uVal : u.val = 2*half := by
        change ((2*half : ℕ) : ZMod (2^d)).val = 2*half
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt valid.2.2.2.2]
      have even : Popout.oddBit (P.k2_pos m) u = false := by
        rw [oddBit_eq,uVal,decide_eq_false_iff_not]
        omega
      have s : subsetName S = subset := subsetFromName_spec d subset _ _
      have slotVal : slot.eval t idx = slotIndex bound m.val.val (subsetName S) p.val (u.val/2) := by
        rw [sVal,s,uVal,Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ))]
      have fields := scheduledSecondFields_matches bound degree pair slot c name cuts hd hro J m S p u
        t idx raw fits jVal valid.1 even slotVal
      have onGeometry : (secondSlotGuard bound degree pair slot).eval t idx = true.toNat := by
        rw [guard]
        exact congrArg Bool.toNat (decide_eq_true valid)
      have sameName : (name w.val.val = name a.val.val) ↔ w = a := by
        constructor
        · intro h
          exact Subtype.ext (Subtype.ext (inj h))
        · intro h
          rw [h]
      have route : (eqQuery f.target target).eval t idx = (decide (w = a)).toNat := by
        rw [eqQuery_eval,fields.target,aVal]
        by_cases hit : w = a
        · rw [decide_eq_true (sameName.mpr hit),decide_eq_true hit]
        · rw [decide_eq_false (fun h => hit (sameName.mp h)),decide_eq_false hit]
      have on : (labelM2SlotOn bound degree pair slot target).eval t idx =
          ((decide (p ∈ S.val)) && decide (w = a)).toNat := by
        unfold labelM2SlotOn
        rw [andQuery_eval onGeometry (andQuery_eval fields.inSubset route),Bool.true_and]
      change ∃ rows : Poly (Sym c), rows.Perm
        (if p ∈ S.val ∧ w = a then secondPieceAt c J (ctxRecv c J a.val ctx m) m S u else []) ∧ _
      by_cases admitted : p ∈ S.val ∧ w = a
      · rw [ite_eq_left admitted]
        have on' : (labelM2SlotOn bound degree pair slot target).eval t idx = true.toNat := by
          simp [on,admitted.1,admitted.2]
        rw [labelM2SlotTape,indexedVariableChoice_output _ _ _ _ _ _ fits true on',ite_eq_left rfl]
        have recv := labelContextReceiver_eval f.pair target f.monomial source c (fun w : c.Register => name w.val)
          J a m ctx t idx fields.pair aVal fields.monomial ctxVal
        exact labelPieceTape_output degree bound f _ c name inj cuts table hd hro J _ m S u t idx raw fits
          valid.1 leftArity fields.pair fields.monomial fields.subset fields.modulus fields.coord recv
      · rw [ite_eq_right admitted]
        have on' : (labelM2SlotOn bound degree pair slot target).eval t idx = 0 := by
          rw [on,← Bool.decide_and,decide_eq_false admitted]
          rfl
        exact empty on'
    · rw [dite_eq_right valid]
      exact empty (geometryOff (by rw [guard]; exact congrArg Bool.toNat (decide_eq_false valid)))
  · rw [labelM2SlotRow,secondDescriptorDigits,dite_eq_right inBank]
    exact empty (geometryOff (by rw [guard,dite_eq_right inBank]))

end

end DepthReduction.Uniform.TerminalMergeSchedule
