module

public import DepthReduction.Uniform.TerminalMergeCandidateScheduleBits

/-! # Source-driven retirement candidate addresses

A request gives a pair number and a mixed-radix slot. Its digits
select the sending monomial, subset, matching endpoint and literal
occurrence. The target is read from that occurrence, so repeated
literals still contribute each of their original occurrences.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  CircuitCode SerializedScan ShorProductCoefficientStream

def slotIndex (bound mono subset literal even : ℕ) : ℕ :=
  ((mono*2^bound+subset)*(bound+1)+literal)*2^bound+even

def slotModulus (bound : ℕ) : Query := modulusQuery bound (smallQuery bound)

theorem slotModulus_eval (bound : ℕ) (t : Input) (idx : ℕ) :
    (slotModulus bound).eval t idx = 2^bound := by
  rw [slotModulus,modulusQuery_eval _ _ _ _ (by simp),smallQuery_eval]

def endpointOrdinal (bound : ℕ) (slot : Query) : Query := .arithAt .mod slot (slotModulus bound)
def beforeEndpoint (bound : ℕ) (slot : Query) : Query := .arithAt .div slot (slotModulus bound)
def literalOrdinal (bound : ℕ) (slot : Query) : Query :=
  .arithAt .mod (beforeEndpoint bound slot) (smallQuery (bound+1))
def beforeLiteral (bound : ℕ) (slot : Query) : Query :=
  .arithAt .div (beforeEndpoint bound slot) (smallQuery (bound+1))
def subsetOrdinal (bound : ℕ) (slot : Query) : Query :=
  .arithAt .mod (beforeLiteral bound slot) (slotModulus bound)
def monomialOrdinal (bound : ℕ) (slot : Query) : Query :=
  .arithAt .div (beforeLiteral bound slot) (slotModulus bound)

theorem slotFields_eval (bound mono subset literal even : ℕ) (slot : Query) (t : Input) (idx : ℕ)
    (h : slot.eval t idx = slotIndex bound mono subset literal even)
    (hs : subset < 2^bound) (hl : literal < bound+1) (he : even < 2^bound) :
    (monomialOrdinal bound slot).eval t idx = mono ∧
    (subsetOrdinal bound slot).eval t idx = subset ∧
    (literalOrdinal bound slot).eval t idx = literal ∧
    (endpointOrdinal bound slot).eval t idx = even := by
  have unpack (q d r : ℕ) (hr : r < d) : (q*d+r)/d = q ∧ (q*d+r)%d = r := by
    rw [Nat.mul_comm q d,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < d),
      Nat.div_eq_of_lt hr,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    exact ⟨rfl,rfl⟩
  obtain ⟨left₁,right₁⟩ := unpack ((mono*2^bound+subset)*(bound+1)+literal) (2^bound) even he
  obtain ⟨left₂,right₂⟩ := unpack (mono*2^bound+subset) (bound+1) literal hl
  obtain ⟨left₃,right₃⟩ := unpack mono (2^bound) subset hs
  simp only [monomialOrdinal,subsetOrdinal,literalOrdinal,endpointOrdinal,beforeLiteral,
    beforeEndpoint,Query.eval,Arith.eval,smallQuery_eval,slotModulus_eval,h,slotIndex,
    left₁,right₁,left₂,right₂,left₃,right₃,and_self]

/-- Read the monomial's actual length header, so the requested modulus
depends on the source degree rather than the scheduler's maximum. -/
def arityQuery (degree : ℕ) (pair mono : Query) : Query :=
  let tape := mergeTermTape degree pair mono
  .pullbackAt degree logicalWidthQuery tape.lengthQuery tape.bitQuery

theorem arityQuery_firstSource (degree : ℕ) (pair mono : Query) (c : ActiveChain)
    (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T1)
    (t : Input) (idx : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (mVal : mono.eval t idx = m.val.val) :
    (arityQuery degree pair mono).eval t idx = (pairData c J).k1 m := by
  let banks := encodedBanks c name
  have source := firstSourceTerm_eq c hd hro name J.val m
  have hi : 2*J.val < banks.length := by
    by_contra lacks
    have out : banks[2*J.val]? = none := List.getElem?_eq_none (Nat.le_of_not_gt lacks)
    simp [banks] at out
    simp [out] at source
  rw [show (encodedBanks c name)[2*J.val]?.getD [] = banks[2*J.val] by
    exact congrArg (·.getD []) (List.getElem?_eq_getElem hi)] at source
  have hm : m.val.val < banks[2*J.val].length := (List.getElem?_eq_some_iff.mp source).1
  rw [List.getElem?_eq_getElem hm,Option.some.injEq] at source
  change logicalWidthQuery.eval (indexedOutput degree (mergeTermTape degree pair mono) t idx) 0 = _
  rw [mergeTermTape_output degree pair mono cuts banks idx J.val m.val.val t raw fits jVal mVal hi hm,
    source]
  have read (xs : List ℕ) :
      logicalWidthQuery.eval (Input.ofList (putTerm xs)) 0 = xs.length := by
    let v := Input.ofList (putTerm xs)
    let cap := (v.length+2)^2
    have high : v.length+2 ≤ cap := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < v.length+2) (by decide : 1 ≤ (2:ℕ))
    let h : 0 < cap := by omega
    let s : Fin 2 → Fin cap := fun _ => ⟨0,h⟩
    have tape : v = Input.ofList ([]++putNat xs.length++xs.flatMap putNat) := rfl
    change ((unary 0 1).run h v 0 s 1).val = _
    exact (SerializedScan.unary_correct v 0 (by omega : 1 < cap) s 0 1 (by decide) []
      (xs.flatMap putNat) xs.length tape (by omega : v.length < cap) rfl).2.1
  rw [read,List.length_map,k1]

def scheduledFields (bound degree : ℕ) (pair slot : Query) : FirstCandidate :=
  let mono := monomialOrdinal bound slot
  let subset := subsetOrdinal bound slot
  let literal := literalOrdinal bound slot
  let name := mergeLiteralQuery degree pair mono literal
  ⟨pair,name,mono,subset,modulusQuery bound (arityQuery degree pair mono),
    .arithAt .mul (smallQuery 2) (endpointOrdinal bound slot),name,maskBitQuery bound subset literal⟩

theorem scheduledFields_matches (bound degree : ℕ) (pair slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m)))
    (t : Input) (idx : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (degreeFit : (pairData c J).k1 m ≤ bound) (even : Popout.oddBit ((pairData c J).k1_pos m) u = false)
    (chosen : slot.eval t idx = slotIndex bound m.val.val (subsetName S) p.val (u.val/2)) :
    (scheduledFields bound degree pair slot).Matches c name J ((pairData c J).wire1 m p)
      m S p u t idx := by
  let f := scheduledFields bound degree pair slot
  have pFit : p.val < (pairData c J).k1 m := p.isLt
  have coord : u.val < 2^bound := u.val_lt.trans_le (Nat.pow_le_pow_right (by decide) degreeFit)
  have subsetFit : subsetName S < 2^bound :=
    (subsetName_lt S).trans_le (Nat.pow_le_pow_right (by decide) degreeFit)
  obtain ⟨mVal,sVal,pVal,eVal⟩ := slotFields_eval bound m.val.val (subsetName S) p.val
    (u.val/2) slot t idx chosen subsetFit (by omega) (by omega)
  have nameVal := mergeLiteralQuery_firstSource_eval degree pair (monomialOrdinal bound slot)
    (literalOrdinal bound slot) c name cuts hd hro J m p t idx raw fits jVal mVal pVal
  have arity := arityQuery_firstSource degree pair (monomialOrdinal bound slot) c name cuts hd hro
    J m t idx raw fits jVal mVal
  have coords : f.coord.eval t idx = u.val := by
    change (smallQuery 2).eval t idx * (endpointOrdinal bound slot).eval t idx = _
    rw [smallQuery_eval,eVal]
    rw [oddBit_eq,decide_eq_false_iff_not] at even
    omega
  have modVal : f.modulus.eval t idx = 2^((pairData c J).k1 m) := by
    change (modulusQuery bound (arityQuery degree pair (monomialOrdinal bound slot))).eval t idx = _
    rw [modulusQuery_eval _ _ _ _ (arity.symm ▸ degreeFit),arity]
  exact ⟨jVal,nameVal,mVal,sVal,modVal,coords,nameVal,
    maskBitQuery_subset_eval bound _ _ t idx S p sVal pVal (by omega)⟩

/-- Compile a selected base-matching occurrence. All numeric fields
used by the serializer now come from the packed request or source. -/
def scheduledBaseSerializer (bound pairDegree slotDegree : ℕ) (ret : Ret) : Transducer :=
  firstBaseSerializer (pairDegree+slotDegree) ret
    (scheduledFields bound (pairDegree+slotDegree) (packedRequest pairDegree slotDegree)
      (packedOffset pairDegree slotDegree))

theorem scheduledBaseSerializer_output (bound pairDegree slotDegree : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (r : Ret) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m)) (p : Fin ((pairData c J).k1 m))
    (u : ZMod (2^((pairData c J).k1 m))) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (pairFit : J.val < (t.length+2)^pairDegree)
    (slotFit : slotIndex bound m.val.val (subsetName S) p.val (u.val/2) < (t.length+2)^slotDegree)
    (degreeFit : (pairData c J).k1 m ≤ bound) (even : Popout.oddBit ((pairData c J).k1_pos m) u = false) :
    let idx := addressOf t slotDegree J.val (slotIndex bound m.val.val (subsetName S) p.val (u.val/2))
    indexedOutput (pairDegree+slotDegree) (scheduledBaseSerializer bound pairDegree slotDegree r) t idx =
      Input.ofList (((firstBaseTerm c J r ((pairData c J).wire1 m p) m S p u).map
        (fun xs => putTerm (xs.map (symbolicName (fun x => name x.val))))).getD []) := by
  let slot := slotIndex bound m.val.val (subsetName S) p.val (u.val/2)
  let idx := addressOf t slotDegree J.val slot
  have fit : idx < (t.length+2)^(pairDegree+slotDegree) := by
    have h := @Query.requestAddress_lt pairDegree slotDegree t.length J.val slot slotFit
    simpa [Query.requestAddress,addressOf,idx,Nat.mod_eq_of_lt pairFit] using h
  obtain ⟨jVal,slotVal⟩ := packedSplit_eval pairDegree slotDegree t J.val slot pairFit slotFit
  exact firstBaseSerializer_output _ c name injective cuts table J r ((pairData c J).wire1 m p) m S p u
    t idx _ raw (scheduledFields_matches bound _ _ _ c name cuts hd hro J m S p u t idx
      raw fit jVal degreeFit even slotVal) fit

end DepthReduction.Uniform.TerminalMergeSchedule
