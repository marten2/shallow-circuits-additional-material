module

public import DepthReduction.Uniform.TerminalMergeCombinedInnerBank
public import DepthReduction.Uniform.TerminalMergeSecondFactorCount

/-! # Emit all native factor occurrences at one outer address

The clock of the scan is a rectangular product of the actual factor
stream with the 32 slots of the native switch template. Non-native
factor tags contribute empty slots.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank CircuitCode Manuscript Merge Pair PairData TerminalNameFlatten TerminalMergeRecords
  TerminalMergeReceiver TerminalMergeBanks TerminalSeedSerialize
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

open scoped Classical

def nativeScanSpec (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (s : ℕ) : Option (List (Sym c)) :=
  if native : nativeInnerLabel ((pairData c J).litOf x) = true then nativeGridSpec c J x native s
  else none

def nativeScanTerm (bound degree : ℕ) (f : InnerBaseFields) (slot : Query) : TermQuery :=
  let mask := Query.arithAt .add (smallQuery 4) (.arithAt .div slot (smallQuery 8))
  let u := Query.arithAt .mul (smallQuery 2)
    (.arithAt .mod (.arithAt .div slot (smallQuery 2)) (smallQuery 4))
  let coord := { f with innerSubset := mask, endpoint := u }
  let flag := Query.arithAt .mod slot (smallQuery 2)
  chooseInnerTerm flag (nativeInnerRead true bound degree coord (smallQuery 0))
    (nativeInnerRead false bound degree coord (smallQuery 0))

private theorem chooseNative_matches {α : Type} (flag : Query) (conj straight : BoundedTermQuery 3)
    (t : Input) (i : ℕ) (sym : α → ℕ) (conjugated : Bool) (record : Option (List α))
    (val : flag.eval t i = conjugated.toNat)
    (matchTerm : (if conjugated then conj else straight).Matches t i sym record) :
    (chooseInnerTerm flag conj straight).Matches t i sym record := by
  have fits : flag.eval t i ≤ 1 := val ▸ Bool.toNat_le _
  have field (a b : Query) : (chooseQuery flag a b).eval t i =
      (if conjugated then a else b).eval t i := by
    rw [chooseQuery_eval _ _ _ _ _ fits,val]
    cases conjugated <;> rfl
  have arity : (chooseInnerTerm flag conj straight).arity.eval t i =
      (if conjugated then conj else straight).arity.eval t i := by
    rw [chooseInnerTerm,field]
    cases conjugated <;> rfl
  cases record with
  | none => exact arity.trans matchTerm
  | some xs =>
    obtain ⟨pos,cap,size,fields⟩ := matchTerm
    refine ⟨pos,cap.trans (by decide),arity.trans size,?_⟩
    intro ord a h
    have hit := (List.getElem?_eq_some_iff.mp h).1.trans_le cap
    change (if h : ord.val < 3 then chooseQuery flag (conj.literal ⟨ord.val,h⟩)
      (straight.literal ⟨ord.val,h⟩) else smallQuery 0).eval t i = _
    rw [dite_eq_left hit,field]
    cases conjugated <;> exact fields ⟨ord.val,hit⟩ a h

set_option maxHeartbeats 850000 in
theorem nativeScanTerm_matches (bound degree : ℕ) (f : InnerBaseFields) (slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) (s : Fin 32)
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : i < (t.length+2)^degree)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : f.pair.eval t i = J.val) (mVal : f.monomial.eval t i = x.1.val.val)
    (sVal : f.outerSubset.eval t i = subsetName x.2.1) (tVal : f.swap.eval t i = x.2.2.1.val.val)
    (rVal : f.factor.eval t i = factorName (fun a : ActiveY c J => name a.val.val) ((pairData c J).litOf x))
    (modVal : f.modulus.eval t i = 2^((pairData c J).tOf x+2))
    (slotVal : slot.eval t i = s.val) :
    (nativeScanTerm bound degree f slot).Matches t i (factorSymbolicName (fun a => name a.val))
      (nativeScanSpec c J x s.val) := by
  let P := pairData c J
  have degreePos : 1 ≤ P.tOf x := by
    unfold tOf
    cases P.litOf x <;> simp [Lit.t]
  have radix : 8 ≤ 2^(P.tOf x+2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ P.tOf x+2)
  let mask := Query.arithAt .add (smallQuery 4) (.arithAt .div slot (smallQuery 8))
  let uq := Query.arithAt .mul (smallQuery 2)
    (.arithAt .mod (.arithAt .div slot (smallQuery 2)) (smallQuery 4))
  let g := { f with innerSubset := mask, endpoint := uq }
  let flag := Query.arithAt .mod slot (smallQuery 2)
  let S := subsetFromName (P.tOf x+2) (4+s.val/8) (by omega) (by have := s.isLt; omega)
  let u := nativeGridEndpoint P x s
  let p : Fin (P.tOf x) := ⟨0,degreePos⟩
  let conj := decide (s.val%2 = 1)
  have fVal : flag.eval t i = conj.toNat := by
    change slot.eval t i % (smallQuery 2).eval t i = _
    rw [slotVal,smallQuery_eval]
    by_cases bit : s.val%2 = 1
    · simp [conj,bit]
    · have z : s.val%2 = 0 := by omega
      simp [conj,z]
  have sel : g.innerSubset.eval t i = subsetName S := by
    change (smallQuery 4).eval t i + slot.eval t i / (smallQuery 8).eval t i =
      subsetName (subsetFromName _ (4+s.val/8) _ _)
    rw [smallQuery_eval,smallQuery_eval,slotVal,subsetFromName_spec]
  have coord : g.endpoint.eval t i = u.val := by
    change (smallQuery 2).eval t i * (slot.eval t i / (smallQuery 2).eval t i % (smallQuery 4).eval t i) =
      (((2*(s.val/2%4)):ℕ) : ZMod (2^(P.tOf x+2))).val
    simp only [smallQuery_eval,slotVal,ZMod.val_natCast]
    exact (Nat.mod_eq_of_lt (by omega : 2*(s.val/2%4) < 2^(P.tOf x+2))).symm
  have matchOne (a : Bool) := nativeInnerRead_matches a bound degree c name inj cuts table hd hro
    J x S p u g (smallQuery 0) t i raw room leftArity jVal mVal sVal tVal rVal sel modVal coord
    (smallQuery_eval 0 t i)
  have spec : nativeScanSpec c J x s.val = nativeInnerReadSpec conj c J x S p u := by
    unfold nativeScanSpec
    split
    · rename_i native
      rw [nativeGridSpec,dite_eq_left s.isLt]
      rfl
    · rename_i other
      have off : ¬ nativeInnerSelected c J ⟨x,S,p⟩ := fun yes => other yes.2
      simp [nativeInnerReadSpec,off]
  change (chooseInnerTerm flag (nativeInnerRead true bound degree g (smallQuery 0))
    (nativeInnerRead false bound degree g (smallQuery 0))).Matches _ _ _ _
  apply chooseNative_matches flag _ _ t i _ conj _ fVal
  rw [spec]
  cases conj <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> exact matchOne _

def nativeScanCount (degree bound : ℕ) (pair mono subset : Query) : Query :=
  .arithAt .mul (rightFactorCount degree bound pair mono subset) (smallQuery 32)

def nativeScanCandidate (degree bound : ℕ) (pair mono subset swap : Query) : TermQuery :=
  let d := (nativeScanCount degree bound pair mono subset).outputDegree
  let request := packedRequest degree d
  let offset := packedOffset degree d
  let stride := (rightFactorStream degree bound pair mono subset).lengthQuery.outputDegree
  let ordinal := Query.arithAt .div offset (smallQuery 32)
  let factor := Query.reindex (rightFactorRead degree bound stride pair mono subset)
    (packAddress stride request ordinal)
  let f : InnerBaseFields := ⟨.reindex pair request,.reindex mono request,
    .reindex subset request,.reindex swap request,factor,smallQuery 0,innerModulusQuery factor,smallQuery 0⟩
  nativeScanTerm bound (degree+d) f (.arithAt .mod offset (smallQuery 32))

def nativeScanSerializer (degree bound : ℕ) (pair mono subset swap : Query) : Transducer :=
  indexedCandidateBank degree (nativeScanCount degree bound pair mono subset)
    (nativeScanCandidate degree bound pair mono subset swap)

def nativeOrderedFactor (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (i : Fin (orderedFactors (pairData c J) m S bound).length) : (pairData c J).InnerIdx :=
  ⟨m,S,τ,Classical.choose (orderedFactor_litOf c J m S τ bound leftArity i)⟩

def nativeOrderedTerm (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (s : ℕ) : Option (List (Sym c)) :=
  if h : s/32 < (orderedFactors (pairData c J) m S bound).length then
    nativeScanSpec c J (nativeOrderedFactor c J m S τ bound leftArity ⟨s/32,h⟩) (s%32)
  else none

set_option maxHeartbeats 850000 in
theorem nativeScanCandidate_matches (degree bound : ℕ) (pair mono subset swap : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (t : Input) (r s : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (arity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : subset.eval t r = subsetName S) (tVal : swap.eval t r = τ.val.val)
    (sFit : s < (orderedFactors (pairData c J) m S bound).length*32) :
    let d := (nativeScanCount degree bound pair mono subset).outputDegree
    (nativeScanCandidate degree bound pair mono subset swap).Matches t (addressOf t d r s)
      (factorSymbolicName (fun a => name a.val)) (nativeOrderedTerm c J m S τ bound leftArity s) := by
  let P := pairData c J
  let count := nativeScanCount degree bound pair mono subset
  let d := count.outputDegree
  let slots := (orderedFactors P m S bound).length*32
  have countVal : count.eval t r = slots := by
    change (rightFactorCount degree bound pair mono subset).eval t r * (smallQuery 32).eval t r = _
    rw [rightFactorCount_eval degree bound pair mono subset c name inj cuts table hd hro J m S t r raw room arity jVal mVal sVal,
      smallQuery_eval]
  let pos := addressOf t d r s
  let request := packedRequest degree d
  let offset := packedOffset degree d
  let stride := (rightFactorStream degree bound pair mono subset).lengthQuery.outputDegree
  let ordinal := Query.arithAt .div offset (smallQuery 32)
  let factor := Query.reindex (rightFactorRead degree bound stride pair mono subset)
    (packAddress stride request ordinal)
  have sRoom := sFit.trans (countVal ▸ count.eval_lt t r)
  have posRoom : pos < (t.length+2)^(degree+d) := by
    simpa only [pos,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
      Query.requestAddress_lt (degree := degree) (request := r) sRoom
  obtain ⟨req,off⟩ := packedSplit_eval degree d t r s room sRoom
  have h : s/32 < (orderedFactors P m S bound).length :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mpr sFit
  let i : Fin (orderedFactors P m S bound).length := ⟨s/32,h⟩
  let x := nativeOrderedFactor c J m S τ bound leftArity i
  have fit : i.val < (t.length+2)^stride := i.isLt.trans
    (rightFactorOrdinal_lt degree bound pair mono subset c name inj cuts table hd hro J m S t r raw room
      arity jVal mVal sVal)
  have addrVal : (packAddress stride request ordinal).eval t pos = addressOf t stride r i.val := by
    rw [packAddress_eval,req]
    change addressOf t stride r (offset.eval t pos / (smallQuery 32).eval t pos) = _
    rw [off,smallQuery_eval]
  have rank := Classical.choose_spec (orderedFactor_litOf c J m S τ bound leftArity i)
  have factorVal : factor.eval t pos =
      factorName (fun a : ActiveY c J => name a.val.val) (P.litOf x) := by
    change (rightFactorRead degree bound stride pair mono subset).eval t
      ((packAddress stride request ordinal).eval t pos) = _
    rw [addrVal,rightFactorRead_eval _ _ _ _ _ _ c name inj cuts table hd hro J m S t r i raw room fit
      arity jVal mVal sVal]
    exact congrArg (factorName (fun a : ActiveY c J => name a.val.val)) rank.symm
  let f : InnerBaseFields := ⟨.reindex pair request,.reindex mono request,
    .reindex subset request,.reindex swap request,factor,smallQuery 0,innerModulusQuery factor,smallQuery 0⟩
  let slot := Query.arithAt .mod offset (smallQuery 32)
  change (nativeScanTerm bound (degree+d) f slot).Matches t pos _ _
  rw [nativeOrderedTerm,dite_eq_left h]
  apply nativeScanTerm_matches bound (degree+d) f slot c name inj cuts table hd hro J x
    ⟨s%32,Nat.mod_lt _ (by decide)⟩ t pos raw posRoom leftArity
  · exact (congrArg (pair.eval t) req).trans jVal
  · exact (congrArg (mono.eval t) req).trans mVal
  · exact (congrArg (subset.eval t) req).trans sVal
  · exact (congrArg (swap.eval t) req).trans tVal
  · exact factorVal
  · exact innerModulusQuery_eval _ _ _ _ _ factorVal
  · change offset.eval t pos % (smallQuery 32).eval t pos = s%32
    rw [off,smallQuery_eval]

set_option maxHeartbeats 850000 in
theorem nativeScanSerializer_output (degree bound : ℕ) (pair mono subset swap : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (arity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : subset.eval t r = subsetName S) (tVal : swap.eval t r = τ.val.val) :
    indexedOutput degree (nativeScanSerializer degree bound pair mono subset swap) t r =
      Input.ofList (putBank (((List.range ((orderedFactors (pairData c J) m S bound).length*32)).filterMap
        (nativeOrderedTerm c J m S τ bound leftArity)).map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let P := pairData c J
  let count := nativeScanCount degree bound pair mono subset
  let d := count.outputDegree
  let slots := (orderedFactors P m S bound).length*32
  have countVal : count.eval t r = slots := by
    change (rightFactorCount degree bound pair mono subset).eval t r * (smallQuery 32).eval t r = _
    rw [rightFactorCount_eval degree bound pair mono subset c name inj cuts table hd hro J m S t r raw room arity jVal mVal sVal,
      smallQuery_eval]
  apply indexedCandidateBank_output degree count _ t r slots room _ _ countVal
  intro s sFit
  exact nativeScanCandidate_matches degree bound pair mono subset swap c name inj cuts table hd hro J m S τ t r s
    raw room arity leftArity jVal mVal sVal tVal sFit

end

end DepthReduction.Uniform.TerminalMergeSchedule
