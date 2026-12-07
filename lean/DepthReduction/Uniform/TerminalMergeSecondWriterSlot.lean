module

public import DepthReduction.Uniform.TerminalMergeSecondGuard

/-! # Emission of the complete retirement row at each admitted κ₂ slot -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  ShorProductCoefficientStream

noncomputable section

open scoped Classical

private def secondSlotOn (bound degree : ℕ) (tag : Ret) (pair slot : Query) : Query :=
  let f := scheduledSecondFields bound degree pair slot
  andQuery (secondSlotGuard bound degree pair slot)
    (andQuery f.inSubset (firstRetiredRouteQuery tag f.pair f.target))

@[no_expose] def secondSlotTape (bound degree : ℕ) (tag : Ret) (pair slot : Query) : Transducer :=
  indexedVariableChoice degree (secondSlotOn bound degree tag pair slot)
    (secondPieceAtSerializer degree bound tag (scheduledSecondFields bound degree pair slot))
    (indexedUnaryValue degree (smallQuery 0))

/-- The selected literal occurrence, even endpoint, and inner shift rows
remain separate until the polynomial has been emitted. -/
def secondSlotReference (c : ActiveChain) (J : Fin (nPairs c)) (tag : Ret)
    (bound mono subset literal half : ℕ) : Poly (Sym c) :=
  let P := pairData c J
  if inBank : mono < P.D2.length then
    let d := (P.D2.get ⟨mono,inBank⟩).length
    if valid : inRectangle bound d subset literal half then
      let m : P.T2 := ⟨⟨mono,inBank⟩,List.ne_nil_of_length_pos (by have := valid.2.1; omega)⟩
      let T : CatalystSplitting.Subsets (P.k2 m) :=
        subsetFromName d subset valid.2.2.1 valid.2.2.2.1
      let p : Fin (P.k2 m) := ⟨literal,valid.2.1⟩
      let u : ZMod (2^(P.k2 m)) := (2*half : ℕ)
      let a := P.wire2 m p
      if active : retActive c J tag a = true then
        if p ∈ T.val then
          let target : Sym c := .ret ⟨J,⟨(tag,a),active⟩⟩
          (secondPieceAt c J (.ret tag J a.val) m T u).map (· ++ [target])
        else []
      else []
    else []
  else []

private theorem emptySecondSlot_output (bound degree : ℕ) (tag : Ret) (pair slot : Query)
    (t : Input) (idx : ℕ) (room : idx < (t.length+2)^degree)
    (off : (secondSlotOn bound degree tag pair slot).eval t idx = 0) :
    indexedOutput degree (secondSlotTape bound degree tag pair slot) t idx = Input.ofList (putBank []) := by
  rw [secondSlotTape,indexedVariableChoice_output _ _ _ _ _ _ room false off,ite_eq_right (by decide),
    indexedUnaryValue_output _ _ _ _ room,smallQuery_eval]
  rfl

theorem secondSlotTape_output (bound degree : ℕ) (tag : Ret) (pair slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (idx mono subset literal half : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fits : idx < (t.length+2)^degree)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t idx = J.val) (sVal : slot.eval t idx = slotIndex bound mono subset literal half)
    (hs : subset < 2^bound) (hl : literal < bound+1) (he : half < 2^bound) :
    ∃ rows : Poly (Sym c), rows.Perm (secondSlotReference c J tag bound mono subset literal half) ∧
      indexedOutput degree (secondSlotTape bound degree tag pair slot) t idx =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let P := pairData c J
  let f := scheduledSecondFields bound degree pair slot
  have guard := secondSlotGuard_eval bound degree pair slot c name cuts hd hro J t idx mono subset literal half
    raw fits jVal sVal hs hl he
  have empty (off : (secondSlotOn bound degree tag pair slot).eval t idx = 0) :
      ∃ rows : Poly (Sym c), rows.Perm [] ∧ indexedOutput degree (secondSlotTape bound degree tag pair slot) t idx =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) :=
    ⟨[],.refl _,emptySecondSlot_output bound degree tag pair slot t idx fits off⟩
  have geometryOff (off : (secondSlotGuard bound degree pair slot).eval t idx = 0) :
      (secondSlotOn bound degree tag pair slot).eval t idx = 0 := by
    change (secondSlotGuard bound degree pair slot).eval t idx * _ = 0
    rw [off,Nat.zero_mul]
  by_cases inBank : mono < P.D2.length
  · rw [secondSlotReference,dite_eq_left inBank]
    let d := (P.D2.get ⟨mono,inBank⟩).length
    rw [dite_eq_left inBank] at guard
    by_cases valid : inRectangle bound d subset literal half
    · rw [dite_eq_left valid]
      let m : P.T2 := ⟨⟨mono,inBank⟩,List.ne_nil_of_length_pos (by have := valid.2.1; omega)⟩
      let T : CatalystSplitting.Subsets (P.k2 m) :=
        subsetFromName d subset valid.2.2.1 valid.2.2.2.1
      let p : Fin (P.k2 m) := ⟨literal,valid.2.1⟩
      let u : ZMod (2^(P.k2 m)) := (2*half : ℕ)
      let a := P.wire2 m p
      have uVal : u.val = 2*half := by
        change ((2*half : ℕ) : ZMod (2^d)).val = 2*half
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt valid.2.2.2.2]
      have even : Popout.oddBit (P.k2_pos m) u = false := by
        rw [oddBit_eq,uVal,decide_eq_false_iff_not]
        omega
      have s : subsetName T = subset := subsetFromName_spec d subset _ _
      have slotVal : slot.eval t idx = slotIndex bound m.val.val (subsetName T) p.val (u.val/2) := by
        rw [sVal,s,uVal,Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ))]
      have fields := scheduledSecondFields_matches bound degree pair slot c name cuts hd hro J m T p u
        t idx raw fits jVal valid.1 even slotVal
      have onGeometry : (secondSlotGuard bound degree pair slot).eval t idx = true.toNat := by
        rw [guard]
        exact congrArg Bool.toNat (decide_eq_true valid)
      have route : (firstRetiredRouteQuery tag f.pair f.target).eval t idx = (retActive c J tag a).toNat :=
        firstRetiredRouteQuery_eval c name inj cuts table J a tag _ _ idx t raw fields.pair fields.target
      have on : (secondSlotOn bound degree tag pair slot).eval t idx =
          ((decide (p ∈ T.val)) && retActive c J tag a).toNat := by
        unfold secondSlotOn
        rw [andQuery_eval onGeometry (andQuery_eval fields.inSubset route),Bool.true_and]
      change ∃ rows : Poly (Sym c), rows.Perm
        (if active : retActive c J tag a = true then
          if p ∈ T.val then
            (secondPieceAt c J (.ret tag J a.val) m T u).map (· ++ [.ret ⟨J,⟨(tag,a),active⟩⟩])
          else []
        else []) ∧ _
      by_cases active : retActive c J tag a = true
      · rw [dite_eq_left active]
        by_cases choose : p ∈ T.val
        · rw [ite_eq_left choose]
          have on' : (secondSlotOn bound degree tag pair slot).eval t idx = true.toNat := by
            simp [on,active,choose]
          rw [secondSlotTape,indexedVariableChoice_output _ _ _ _ _ _ fits true on',ite_eq_left rfl]
          exact secondPieceAtSerializer_output degree bound tag f c name inj cuts table hd hro J a m T p u
            t idx raw fits valid.1 leftArity fields active
        · rw [ite_eq_right choose]
          exact empty (by simp [on,choose])
      · rw [dite_eq_right active]
        have disabled : retActive c J tag a = false := Bool.eq_false_iff.mpr active
        exact empty (by simp [on,disabled])
    · rw [dite_eq_right valid]
      exact empty (geometryOff (by rw [guard]; exact congrArg Bool.toNat (decide_eq_false valid)))
  · rw [secondSlotReference,dite_eq_right inBank]
    exact empty (geometryOff (by rw [guard,dite_eq_right inBank]))

end

end DepthReduction.Uniform.TerminalMergeSchedule
