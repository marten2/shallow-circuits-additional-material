module

public import DepthReduction.Uniform.TerminalMergePrepSwapBellChart
public import DepthReduction.Uniform.TerminalMergePortPrepLaterRow

/-! # Emit every native Bell link of the second preparation swap bank -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def prepBellSpanQuery (bound : ℕ) : Query :=
  .arithAt .mul strideValue (smallQuery ((2^bound)^2))

/-- The scan uses a rectangle over actual source pairs, source indices,
and the fixed-degree subset and endpoint alphabets. -/
@[no_expose] def prepBellCount (bound : ℕ) : Query :=
  .arithAt .mul mergePairCount (prepBellSpanQuery bound)

theorem prepBellCount_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) :
    let t := mergeTape cuts (encodedBanks c name)
    (prepBellCount bound).eval t 0 = nPairs c * prepBellSpan bound (t.length+1) := by
  let t := mergeTape cuts (encodedBanks c name)
  have pair : mergePairCount.eval t 0 = nPairs c := by rw [mergePairCount_eval]; simp [encodedBanks,nPairs]
  change mergePairCount.eval t 0 * (strideValue.eval t 0 * (smallQuery ((2^bound)^2)).eval t 0) = _
  rw [pair,strideValue_eval,smallQuery_eval]
  rfl

private def prepBellFields (bound k : ℕ) : Query × Query × Query × Query :=
  let slot := positionQuery k
  let span := prepBellSpanQuery bound
  let localSlot := Query.arithAt .mod slot span
  let radix := smallQuery (2^bound)
  (.arithAt .div slot span, .arithAt .div localSlot (smallQuery ((2^bound)^2)),
    .arithAt .mod (.arithAt .div localSlot radix) radix,.arithAt .mod localSlot radix)

private theorem prepBellFields_eval (bound k : ℕ) (t : Input) (i : ℕ) (room : i < (t.length+2)^k) :
    let q := prepBellFields bound k
    let span := prepBellSpan bound (t.length+1)
    let off := i%span
    q.1.eval t i = i/span ∧ q.2.1.eval t i = off/(2^bound)^2 ∧
      q.2.2.1.eval t i = off/(2^bound)%(2^bound) ∧ q.2.2.2.eval t i = off%(2^bound) := by
  simp only [prepBellFields,prepBellSpanQuery,Query.eval,Arith.eval,positionQuery_eval _ _ _ room,
    strideValue_eval,smallQuery_eval,prepBellSpan,and_self]

private def prepBellPayload (had reverse : Bool) (k : ℕ) (lo hi : Query) : Transducer :=
  if had then indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k lo)
  else indexedJoin k (indexedUnaryValue k (smallQuery 3))
    (if reverse then indexedJoin k (indexedUnaryValue k hi) (indexedUnaryValue k lo)
      else indexedJoin k (indexedUnaryValue k lo) (indexedUnaryValue k hi))

private theorem prepBellPayload_output (had reverse : Bool) (k : ℕ) (lo hi : Query) (t : Input) (i : ℕ)
    (room : i < (t.length+2)^k) :
    indexedOutput k (prepBellPayload had reverse k lo hi) t i = Input.ofList (putGate
      (if had then .H (lo.eval t i) else if reverse then .cnot (hi.eval t i) (lo.eval t i)
        else .cnot (lo.eval t i) (hi.eval t i))) := by
  cases had <;> cases reverse <;> simp only [prepBellPayload,Bool.false_eq_true,ite_true,ite_false,
    indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,smallQuery_eval,
    Input.append_ofList,putGate,List.append_assoc]

/-- Every valid source pair contributes a CNOT or a Hadamard, for either
direction of the Bell rotation. -/
@[no_expose] def prepOuterPairRowSerializer (had reverse : Bool) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  let count := prepBellCount bound
  let k := count.outputDegree
  let q := prepBellFields bound k
  let keep := nativeOuterGuard k bound q.1 q.2.1 q.2.2.1 q.2.2.2
  let lo := prepBellPosition false k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2.1 q.2.2.2
  let hi := prepBellPosition true k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2.1 q.2.2.2
  selectedGateRowSerializer count keep (prepBellPayload had reverse k lo hi)

theorem prepOuterPairRowSerializer_output (had reverse : Bool) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)).toEmbedding
    let l := physicalPrepOuterPairLayer place bound (t.length+1) had reverse
    (prepOuterPairRowSerializer had reverse bound banks oldWidth retiredWidth).output t =
      Input.ofList (putList putGate (l.gates.map GateCode.encode)) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let place : Res c ↪ _ := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let count := prepBellCount bound
  let k := count.outputDegree
  let q := prepBellFields bound k
  let keep := nativeOuterGuard k bound q.1 q.2.1 q.2.2.1 q.2.2.2
  let lo := prepBellPosition false k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2.1 q.2.2.2
  let hi := prepBellPosition true k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2.1 q.2.2.2
  let gate (p : PrepBellSite c) := GateCode.encode (prepOuterPairGate place had reverse p)
  let width := nPairs c * prepBellSpan bound (t.length+1)
  have size : count.eval t 0 = width := prepBellCount_eval bound c name cuts
  let site (i : Fin (count.eval t 0)) := prepBellSiteAt c bound (t.length+1) (i.cast size)
  let codes (i : Fin (count.eval t 0)) := ((site i).map gate).toList
  have room (i : Fin (count.eval t 0)) : i.val < (t.length+2)^k := i.isLt.trans (count.eval_lt t 0)
  have fields (i : Fin (count.eval t 0)) :
      let J := prepBellSlotPair (i.cast size)
      let off := i.val % prepBellSpan bound (t.length+1)
      q.1.eval t i.val = J.val ∧ q.2.1.eval t i.val = off/(2^bound)^2 ∧
        q.2.2.1.eval t i.val = off/(2^bound)%(2^bound) ∧ q.2.2.2.eval t i.val = off%(2^bound) := by
    exact prepBellFields_eval bound k t i.val (room i)
  have selected (i : Fin (count.eval t 0)) : keep.eval t i.val = (decide (codes i ≠ [])).toNat := by
    let J := prepBellSlotPair (i.cast size)
    let off := i.val % prepBellSpan bound (t.length+1)
    obtain ⟨ji,mi,si,ui⟩ := fields i
    change (nativeOuterGuard _ _ _ _ _ _).eval t i.val = _
    rw [nativeOuterGuard_eval k bound q.1 q.2.1 q.2.2.1 q.2.2.2 c name cuts hd hro J
      (Width.k2_le bounded J.val) t i.val rfl (room i) ji,mi,si,ui]
    change (outerFromSlot (pairData c J) bound off).isSome.toNat = _
    change _ = (decide ((((outerFromSlot (pairData c J) bound off).map (Sigma.mk J)).map gate).toList ≠ [])).toNat
    cases outerFromSlot (pairData c J) bound off <;> rfl
  have atMostOne (i : Fin (count.eval t 0)) : (codes i).length ≤ 1 := by
    unfold codes
    cases site i <;> simp
  have exactAt (i : Fin (count.eval t 0)) (nonempty : codes i ≠ []) :
      indexedOutput k (prepBellPayload had reverse k lo hi) t i.val = Input.ofList ((codes i).flatMap putGate) := by
    let J := prepBellSlotPair (i.cast size)
    let off := i.val % prepBellSpan bound (t.length+1)
    have source : site i = (outerFromSlot (pairData c J) bound off).map (Sigma.mk J) := rfl
    cases found : outerFromSlot (pairData c J) bound off with
    | none => exact False.elim (nonempty (by simp [codes,source,found]))
    | some τ =>
      obtain ⟨ji,mi,si,ui⟩ := fields i
      obtain ⟨m,mask,u⟩ := nativeOuterAddress_decode (pairData c J) _ _ _ τ found
      have control : lo.eval t i.val = (place (prepBellRes ⟨J,τ⟩ false)).val :=
        prepBellPosition_eval false k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2.1 q.2.2.2
          s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact i.val (room i) J τ
          ji (mi.trans m.symm) (si.trans mask.symm) (ui.trans u.symm)
      have target : hi.eval t i.val = (place (prepBellRes ⟨J,τ⟩ true)).val :=
        prepBellPosition_eval true k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2.1 q.2.2.2
          s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact i.val (room i) J τ
          ji (mi.trans m.symm) (si.trans mask.symm) (ui.trans u.symm)
      rw [prepBellPayload_output _ _ _ _ _ _ _ (room i),control,target]
      simp only [codes,source,found,Option.map_some,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,gate]
      cases had <;> cases reverse <;> rfl
  change (selectedGateRowSerializer count keep (prepBellPayload had reverse k lo hi)).output t = _
  rw [selectedGateRowSerializer_output count keep (prepBellPayload had reverse k lo hi) t codes selected atMostOne exactAt]
  congr 2
  change (List.finRange _).flatMap codes = ((prepBellRoster c bound (t.length+1)).map (prepOuterPairGate place had reverse)).map GateCode.encode
  rw [List.map_map,prepBellRoster,List.map_filterMap,List.filterMap_eq_flatMap_toList]
  have transfer (a b : ℕ) (h : a = b) (f : Fin b → List GateCode) :
      ((List.finRange a).flatMap fun i => f (i.cast h)) = (List.finRange b).flatMap f := by subst b; rfl
  exact transfer _ _ size (fun i => ((prepBellSiteAt c bound (t.length+1) i).map gate).toList)

theorem prepOuterPairRowSerializer_workspace (had reverse : Bool) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) :
    ∃ C, ∀ n, (prepOuterPairRowSerializer had reverse bound banks oldWidth retiredWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(prepOuterPairRowSerializer had reverse bound banks oldWidth retiredWidth).workspaceBits_le⟩


@[no_expose] def prepBellRowSerializer (had : Bool) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  prepOuterPairRowSerializer had false bound banks oldWidth retiredWidth

theorem prepBellRowSerializer_output (had : Bool) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)).toEmbedding
    let l := physicalPrepBellLayer place bound (t.length+1) had
    (prepBellRowSerializer had bound banks oldWidth retiredWidth).output t =
      Input.ofList (putList putGate (l.gates.map GateCode.encode)) :=
  prepOuterPairRowSerializer_output had false bound banks oldWidth retiredWidth s name inj cuts table hd hro
    bounded h rows order bankExact oldExact retExact

theorem prepBellRowSerializer_workspace (had : Bool) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) :
    ∃ C, ∀ n, (prepBellRowSerializer had bound banks oldWidth retiredWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  prepOuterPairRowSerializer_workspace had false bound banks oldWidth retiredWidth

end

end DepthReduction.Uniform.TerminalMergeReceiver
