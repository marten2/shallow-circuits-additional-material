module

public import DepthReduction.Uniform.TerminalMergeCombinedOuterAddress

/-! # Emit every native inner-factor row of a source pair -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank CircuitCode Manuscript Merge Pair PairData TerminalNameFlatten TerminalMergeRecords
  TerminalMergeReceiver TerminalMergeBanks TerminalSeedSerialize
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

open scoped Classical

def nativeOuterCount (degree bound : ℕ) (pair : Query) : Query :=
  .arithAt .mul (nativeRightBankSize degree pair) (smallQuery ((2^bound)^2))

def nativePairFields (degree bound : ℕ) (pair : Query) : Query × Query × Query × Query :=
  let d := (nativeOuterCount degree bound pair).outputDegree
  let req := packedRequest degree d
  let slot := packedOffset degree d
  let r := smallQuery (2^bound)
  (.reindex pair req, .arithAt .div slot (smallQuery ((2^bound)^2)),
    .arithAt .mod (.arithAt .div slot r) r, .arithAt .mod slot r)

def nativePairInnerCount (degree bound : ℕ) (pair : Query) : Query :=
  let d := (nativeOuterCount degree bound pair).outputDegree
  let q := nativePairFields degree bound pair
  nativeScanCount (degree+d) bound q.1 q.2.1 q.2.2.1

def nativeFactorStride (degree : ℕ) : Query :=
  packAddress degree (smallQuery 1) (smallQuery 0)

theorem nativeFactorStride_eval (degree : ℕ) (t : Input) (i : ℕ) :
    (nativeFactorStride degree).eval t i = (t.length+2)^degree := by
  rw [nativeFactorStride,packAddress_eval,smallQuery_eval,smallQuery_eval]
  simp [addressOf]

def nativePairScanCount (degree bound : ℕ) (pair : Query) : Query :=
  .arithAt .mul (nativeOuterCount degree bound pair)
    (nativeFactorStride (nativePairInnerCount degree bound pair).outputDegree)

def nativePairCandidate (degree bound : ℕ) (pair : Query) : TermQuery :=
  let outerD := (nativeOuterCount degree bound pair).outputDegree
  let q := nativePairFields degree bound pair
  let inner := nativePairInnerCount degree bound pair
  let d := (nativePairScanCount degree bound pair).outputDegree
  let outerRow := Query.arithAt .div (packedOffset degree d) (nativeFactorStride inner.outputDegree)
  let pos := Query.arithAt .mod (packedOffset degree d) (nativeFactorStride inner.outputDegree)
  let outerAddr := packAddress outerD (packedRequest degree d) outerRow
  let innerAddr := packAddress inner.outputDegree outerAddr pos
  let guard := andQuery (.reindex (nativeOuterGuard (degree+outerD) bound q.1 q.2.1 q.2.2.1 q.2.2.2) outerAddr)
    (lessQuery pos (.reindex inner outerAddr))
  let raw := nativeScanCandidate (degree+outerD) bound q.1 q.2.1 q.2.2.1 q.2.2.2
  (⟨.reindex raw.arity innerAddr,fun a => .reindex (raw.literal a) innerAddr⟩ : TermQuery).guard guard

def nativePairScanSerializer (degree bound : ℕ) (pair : Query) : Transducer :=
  indexedCandidateBank degree (nativePairScanCount degree bound pair) (nativePairCandidate degree bound pair)

def nativePairTerm (c : ActiveChain) (J : Fin (nPairs c)) (bound stride : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (s : ℕ) : Option (List (Sym c)) :=
  let outer := s/stride
  let r := 2^bound
  (nativeOuterAddress (pairData c J) (outer/r^2) (outer/r%r) (outer%r)).bind fun w =>
    nativeOrderedTerm c J w.1 w.2.1 w.2.2 bound leftArity (s%stride)

theorem nativePairFields_eval (degree bound : ℕ) (pair : Query) (t : Input)
    (r a : ℕ) (room : r < (t.length+2)^degree) (fit : a < (t.length+2)^(nativeOuterCount degree bound pair).outputDegree) :
    let b := addressOf t (nativeOuterCount degree bound pair).outputDegree r a
    let q := nativePairFields degree bound pair
    q.1.eval t b = pair.eval t r ∧ q.2.1.eval t b = a/(2^bound)^2 ∧
      q.2.2.1.eval t b = a/(2^bound)%(2^bound) ∧ q.2.2.2.eval t b = a%(2^bound) := by
  let d := (nativeOuterCount degree bound pair).outputDegree
  let b := addressOf t d r a
  obtain ⟨req,off⟩ := packedSplit_eval degree d t r a room fit
  change pair.eval t ((packedRequest degree d).eval t b) = pair.eval t r ∧
    (packedOffset degree d).eval t b / (smallQuery ((2^bound)^2)).eval t b = _ ∧
    (packedOffset degree d).eval t b / (smallQuery (2^bound)).eval t b % (smallQuery (2^bound)).eval t b = _ ∧
    (packedOffset degree d).eval t b % (smallQuery (2^bound)).eval t b = _
  rw [req,off]
  simp only [smallQuery_eval,true_and]

set_option maxHeartbeats 950000 in
theorem nativePairScanSerializer_output (degree bound : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (jVal : pair.eval t r = J.val)
    (arity : ∀ w : (pairData c J).T2, (pairData c J).k2 w ≤ bound)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) :
    let stride := (t.length+2)^(nativePairInnerCount degree bound pair).outputDegree
    indexedOutput degree (nativePairScanSerializer degree bound pair) t r =
      Input.ofList (putBank (((List.range ((pairData c J).D2.length*((2^bound)^2)*stride)).filterMap
        (nativePairTerm c J bound stride leftArity)).map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let P := pairData c J
  let outer := nativeOuterCount degree bound pair
  let outerD := outer.outputDegree
  let q := nativePairFields degree bound pair
  let inner := nativePairInnerCount degree bound pair
  let stride := (t.length+2)^inner.outputDegree
  let count := nativePairScanCount degree bound pair
  let d := count.outputDegree
  let total := P.D2.length*((2^bound)^2)*stride
  have step : 0 < stride := Nat.pow_pos (by omega)
  have size : outer.eval t r = P.D2.length*((2^bound)^2) := by
    change (nativeRightBankSize degree pair).eval t r * (smallQuery ((2^bound)^2)).eval t r = _
    rw [nativeRightBankSize_eval _ _ c name cuts hd hro J t r raw room jVal,smallQuery_eval]
  have countVal : count.eval t r = total := by
    change outer.eval t r * (nativeFactorStride inner.outputDegree).eval t r = _
    rw [size,nativeFactorStride_eval]
  apply indexedCandidateBank_output degree count _ t r total room _ _ countVal
  intro s sFit
  let pos := addressOf t d r s
  let a := s/stride
  let k := s%stride
  let outerPos := addressOf t outerD r a
  let innerPos := addressOf t inner.outputDegree outerPos k
  let req := packedRequest degree d
  let off := packedOffset degree d
  let outerRow := Query.arithAt .div off (nativeFactorStride inner.outputDegree)
  let rowSlot := Query.arithAt .mod off (nativeFactorStride inner.outputDegree)
  let outerAddr := packAddress outerD req outerRow
  let innerAddr := packAddress inner.outputDegree outerAddr rowSlot
  let guard := andQuery (.reindex (nativeOuterGuard (degree+outerD) bound q.1 q.2.1 q.2.2.1 q.2.2.2) outerAddr)
    (lessQuery rowSlot (.reindex inner outerAddr))
  let candidate := nativeScanCandidate (degree+outerD) bound q.1 q.2.1 q.2.2.1 q.2.2.2
  let placed : TermQuery := ⟨.reindex candidate.arity innerAddr,fun i => .reindex (candidate.literal i) innerAddr⟩
  have fits := sFit.trans (countVal ▸ count.eval_lt t r)
  obtain ⟨reqVal,offVal⟩ := packedSplit_eval degree d t r s room fits
  have outerFit : a < (t.length+2)^outerD :=
    ((Nat.div_lt_iff_lt_mul step).mpr sFit).trans (size ▸ outer.eval_lt t r)
  have outerRoom : outerPos < (t.length+2)^(degree+outerD) :=
    by simpa only [outerPos,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
      Query.requestAddress_lt (degree := degree) (request := r) outerFit
  have outerRowVal : outerRow.eval t pos = a := by
    change off.eval t pos / (nativeFactorStride inner.outputDegree).eval t pos = _
    rw [offVal,nativeFactorStride_eval]
  have rowSlotVal : rowSlot.eval t pos = k := by
    change off.eval t pos % (nativeFactorStride inner.outputDegree).eval t pos = _
    rw [offVal,nativeFactorStride_eval]
  have outerAddrVal : outerAddr.eval t pos = outerPos := by
    rw [packAddress_eval,reqVal,outerRowVal]
  have innerAddrVal : innerAddr.eval t pos = innerPos := by
    rw [packAddress_eval,outerAddrVal,rowSlotVal]
  obtain ⟨pSel,mSel,sSel,tSel⟩ := nativePairFields_eval degree bound pair t r a room outerFit
  have go := nativeOuterGuard_eval (degree+outerD) bound q.1 q.2.1 q.2.2.1 q.2.2.2 c name cuts
    hd hro J arity t outerPos raw outerRoom (pSel.trans jVal)
  change (placed.guard guard).Matches t pos _ _
  let address := nativeOuterAddress P (a/(2^bound)^2) (a/(2^bound)%(2^bound)) (a%(2^bound))
  have record : nativePairTerm c J bound stride leftArity s =
      address.bind (fun w => nativeOrderedTerm c J w.1 w.2.1 w.2.2 bound leftArity k) := rfl
  rw [record]
  have guardVal : guard.eval t pos =
      address.isSome.toNat * (decide (k < inner.eval t outerPos)).toNat := by
    change (nativeOuterGuard _ _ _ _ _ _).eval t (outerAddr.eval t pos) *
      (lessQuery rowSlot (.reindex inner outerAddr)).eval t pos = _
    rw [outerAddrVal,go,lessQuery_eval,rowSlotVal]
    change (nativeOuterAddress P (q.2.1.eval t outerPos) (q.2.2.1.eval t outerPos)
      (q.2.2.2.eval t outerPos)).isSome.toNat *
      (decide (k < inner.eval t (outerAddr.eval t pos))).toNat = _
    rw [mSel,sSel,tSel,outerAddrVal]
  cases found : address with
  | none =>
    have offGuard : guard.eval t pos = 0 := by simp [guardVal,found]
    simp only [Option.bind_none,TermQuery.guard,TermQuery.Matches,Query.eval,Arith.eval,offGuard,Nat.zero_mul]
  | some w =>
    obtain ⟨mw,sw,tw⟩ := nativeOuterAddress_decode P _ _ _ w found
    have mVal := mSel.trans mw.symm
    have sVal := sSel.trans sw.symm
    have tVal := tSel.trans tw.symm
    have qty : inner.eval t outerPos = (orderedFactors P w.1 w.2.1 bound).length * 32 := by
      change (rightFactorCount (degree+outerD) bound q.1 q.2.1 q.2.2.1).eval t outerPos *
        (smallQuery 32).eval t outerPos = _
      rw [rightFactorCount_eval _ _ _ _ _ c name inj cuts table hd hro J w.1 w.2.1 t outerPos raw
        outerRoom (arity w.1) (pSel.trans jVal) mVal sVal,smallQuery_eval]
    by_cases active : k < (orderedFactors P w.1 w.2.1 bound).length*32
    · have yes : guard.eval t pos = 1 := by simp [guardVal,found,qty,active]
      have rawTerm := nativeScanCandidate_matches (degree+outerD) bound q.1 q.2.1 q.2.2.1 q.2.2.2 c
        name inj cuts table hd hro J w.1 w.2.1 w.2.2 t outerPos k raw outerRoom (arity w.1)
        leftArity (pSel.trans jVal) mVal sVal tVal active
      change candidate.Matches t innerPos (factorSymbolicName (fun a => name a.val))
        (nativeOrderedTerm c J w.1 w.2.1 w.2.2 bound leftArity k) at rawTerm
      have transfer : placed.Matches t pos (factorSymbolicName (fun a => name a.val))
          (nativeOrderedTerm c J w.1 w.2.1 w.2.2 bound leftArity k) := by
        cases record : nativeOrderedTerm c J w.1 w.2.1 w.2.2 bound leftArity k with
        | none =>
          change candidate.arity.eval t (innerAddr.eval t pos) = 0
          rw [innerAddrVal]
          simpa only [TermQuery.Matches,record] using rawTerm
        | some xs =>
          simp only [TermQuery.Matches,record] at rawTerm
          obtain ⟨nz,cap,ar,fields⟩ := rawTerm
          refine ⟨nz,cap,?_,?_⟩
          · change candidate.arity.eval t (innerAddr.eval t pos) = _
            rw [innerAddrVal]
            exact ar
          · intro i x h
            change (candidate.literal i).eval t (innerAddr.eval t pos) = _
            rw [innerAddrVal]
            exact fields i x h
      simpa only [Option.bind_some,ite_true] using TermQuery.guard_matches t pos _ guard placed true _ yes transfer
    · have offGuard : guard.eval t pos = 0 := by simp [guardVal,found,qty,active]
      have offSpec : nativeOrderedTerm c J w.1 w.2.1 w.2.2 bound leftArity k = none := by
        have miss : ¬ k/32 < (orderedFactors P w.1 w.2.1 bound).length := by omega
        exact dite_eq_right miss
      simp only [Option.bind_some,offSpec,TermQuery.guard,TermQuery.Matches,Query.eval,Arith.eval,offGuard,Nat.zero_mul]

end

end DepthReduction.Uniform.TerminalMergeSchedule
