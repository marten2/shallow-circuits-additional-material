module

public import DepthReduction.Uniform.TerminalMergeCandidateSchedule

/-! # Reject the holes of the mixed-radix candidate rectangle

The actual first bank length is checked before relying on any term
lookup. Thus a surplus monomial address cannot wrap inside the
smaller virtual bank tape and cause a spurious emitted term.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  CircuitCode SerializedScan ShorProductCoefficientStream

private theorem listHeader_eval {α : Type} (put : α → List Bool) (xs : List α) :
    logicalWidthQuery.eval (Input.ofList (putList put xs)) 0 = xs.length := by
  let t := Input.ofList (putList put xs)
  let cap := (t.length+2)^2
  have high : t.length+2 ≤ cap := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < t.length+2) (by decide : 1 ≤ (2:ℕ))
  let h : 0 < cap := by omega
  let s : Fin 2 → Fin cap := fun _ => ⟨0,h⟩
  have tape : t = Input.ofList ([]++putNat xs.length++xs.flatMap put) := rfl
  change ((unary 0 1).run h t 0 s 1).val = _
  exact (unary_correct t 0 (by omega : 1 < cap) s 0 1 (by decide) []
    (xs.flatMap put) xs.length tape (by omega : t.length < cap) rfl).2.1

def bankSizeQuery (degree : ℕ) (pair : Query) : Query :=
  let b := mergeBankTape degree pair
  .pullbackAt degree logicalWidthQuery b.lengthQuery b.bitQuery

private theorem encodedFirstBank_inRange (c : ActiveChain) (name : c.Name → ℕ)
    (J : Fin (nPairs c)) : 2*J.val < (encodedBanks c name).length := by
  have h := J.isLt
  change J.val < (c.banks.length+1)/2 at h
  simp only [encodedBanks,List.length_map]
  omega

private theorem encodedFirstBank_shape (c : ActiveChain) (name : c.Name → ℕ)
    (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c)) :
    (encodedBanks c name)[2*J.val]'(encodedFirstBank_inRange c name J) =
      (pairData c J).D1.map (List.map fun a => name a.val.val) := by
  have h := firstSourceBank_eq c hd hro name J.val
  simpa only [List.getElem?_eq_getElem (encodedFirstBank_inRange c name J),Option.getD_some] using h

theorem bankSizeQuery_eval (degree : ℕ) (pair : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c))
    (t : Input) (idx : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val) :
    (bankSizeQuery degree pair).eval t idx = (pairData c J).D1.length := by
  change logicalWidthQuery.eval (indexedOutput degree (mergeBankTape degree pair) t idx) 0 = _
  rw [mergeBankTape_output degree pair cuts (encodedBanks c name) idx J.val t raw fits jVal,
    List.getElem?_eq_getElem (encodedFirstBank_inRange c name J),Option.map_some,Option.getD_some,
    encodedFirstBank_shape c name hd hro J]
  simpa only [putBank,List.length_map] using listHeader_eval putTerm
    ((pairData c J).D1.map (List.map fun a => name a.val.val))

theorem arityQuery_of_monomial (degree : ℕ) (pair mono : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c))
    (m : Fin (pairData c J).D1.length) (t : Input) (idx : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fits : idx < (t.length+2)^degree)
    (jVal : pair.eval t idx = J.val) (mVal : mono.eval t idx = m.val) :
    (arityQuery degree pair mono).eval t idx = ((pairData c J).D1.get m).length := by
  have hb := encodedFirstBank_inRange c name J
  have shape := encodedFirstBank_shape c name hd hro J
  have hm : m.val < ((encodedBanks c name)[2*J.val]).length := by simp [shape]
  have row : ((encodedBanks c name)[2*J.val])[m.val] =
      ((pairData c J).D1.get m).map fun a => name a.val.val := by
    have eq := congrArg (fun b : List (List ℕ) => b[m.val]?) shape
    rw [List.getElem?_eq_getElem hm,List.getElem?_map,List.getElem?_eq_getElem m.isLt,
      Option.map_some,Option.some.injEq] at eq
    exact eq
  change logicalWidthQuery.eval (indexedOutput degree (mergeTermTape degree pair mono) t idx) 0 = _
  rw [mergeTermTape_output degree pair mono cuts (encodedBanks c name) idx J.val m.val
    t raw fits jVal mVal hb hm,row]
  simpa only [putTerm,List.length_map] using listHeader_eval putNat
    (((pairData c J).D1.get m).map fun a => name a.val.val)

def slotGuard (bound degree : ℕ) (pair slot : Query) : Query :=
  let mono := monomialOrdinal bound slot
  let subset := subsetOrdinal bound slot
  let literal := literalOrdinal bound slot
  let coord := Query.arithAt .mul (smallQuery 2) (endpointOrdinal bound slot)
  let arity := arityQuery degree pair mono
  let modulus := modulusQuery bound arity
  andQuery (lessQuery mono (bankSizeQuery degree pair))
    (andQuery (lessQuery arity (smallQuery (bound+1)))
      (andQuery (lessQuery literal arity)
        (andQuery (lessQuery (smallQuery 0) subset)
          (andQuery (lessQuery subset modulus) (lessQuery coord modulus)))))

def guardedBaseQuery (bound degree : ℕ) (r : Ret) (pair slot : Query) : TermQuery :=
  (firstBaseQuery r (scheduledFields bound degree pair slot)).guard (slotGuard bound degree pair slot)

theorem slotGuard_eval (bound degree : ℕ) (pair slot : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c))
    (t : Input) (idx mono subset literal even : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (sVal : slot.eval t idx = slotIndex bound mono subset literal even)
    (hs : subset < 2^bound) (hl : literal < bound+1) (he : even < 2^bound) :
    (slotGuard bound degree pair slot).eval t idx =
      if h : mono < (pairData c J).D1.length then
        let d := ((pairData c J).D1.get ⟨mono,h⟩).length
        (decide (d ≤ bound ∧ literal < d ∧ 0 < subset ∧ subset < 2^d ∧ 2*even < 2^d)).toNat
      else 0 := by
  let m := monomialOrdinal bound slot
  let q := arityQuery degree pair m
  obtain ⟨mVal,subVal,litVal,evenVal⟩ := slotFields_eval bound mono subset literal even slot t idx sVal hs hl he
  have bank := bankSizeQuery_eval degree pair c name cuts hd hro J t idx raw fits jVal
  let z := Query.arithAt .mul (smallQuery 2) (endpointOrdinal bound slot)
  have zVal : z.eval t idx = 2*even := by
    change (smallQuery 2).eval t idx * (endpointOrdinal bound slot).eval t idx = _
    rw [smallQuery_eval,evenVal]
  change ((lessQuery m (bankSizeQuery degree pair)).eval t idx) *
    ((lessQuery q (smallQuery (bound+1))).eval t idx *
      ((lessQuery (literalOrdinal bound slot) q).eval t idx *
        ((lessQuery (smallQuery 0) (subsetOrdinal bound slot)).eval t idx *
          ((lessQuery (subsetOrdinal bound slot) (modulusQuery bound q)).eval t idx *
            (lessQuery z (modulusQuery bound q)).eval t idx)))) = _
  have mValue : m.eval t idx = mono := mVal
  simp only [lessQuery_eval,mValue,subVal,litVal,zVal,smallQuery_eval,bank]
  by_cases h : mono < (pairData c J).D1.length
  · let d := ((pairData c J).D1.get ⟨mono,h⟩).length
    have arity : q.eval t idx = d :=
      arityQuery_of_monomial degree pair m c name cuts hd hro J ⟨mono,h⟩ t idx raw fits jVal mVal
    rw [dite_eq_left h,arity]
    by_cases fit : d ≤ bound
    · have modVal : (modulusQuery bound q).eval t idx = 2^d := by
        rw [modulusQuery_eval _ _ _ _ (arity.symm ▸ fit),arity]
      have hFit : d < bound+1 := Nat.lt_succ_of_le fit
      rw [modVal]
      change _ = (decide (d ≤ bound ∧ literal < d ∧ 0 < subset ∧ subset < 2^d ∧ 2*even < 2^d)).toNat
      by_cases a : literal < d <;> by_cases b : 0 < subset <;> by_cases z : subset < 2^d <;>
        by_cases e : 2*even < 2^d <;> simp [h,fit,hFit,a,b,z,e]
    · have hFit : ¬d < bound+1 := by omega
      change _ = (decide (d ≤ bound ∧ literal < d ∧ 0 < subset ∧ subset < 2^d ∧ 2*even < 2^d)).toNat
      simp [h,fit,hFit]
  · simp [h]

/-- The admissibility conditions of one slot, before route and subset
membership tests decide whether it contributes a term. -/
def inRectangle (bound d subset literal even : ℕ) : Prop :=
  d ≤ bound ∧ literal < d ∧ 0 < subset ∧ subset < 2^d ∧ 2*even < 2^d

instance (bound d subset literal even : ℕ) : Decidable (inRectangle bound d subset literal even) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

noncomputable def baseSlotSpec (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (bound mono subset literal even : ℕ) : Option (List (Merge.Sym c)) :=
  if hit : mono < (pairData c J).D1.length then
    let d := ((pairData c J).D1.get ⟨mono,hit⟩).length
    if valid : inRectangle bound d subset literal even then
      let m : (pairData c J).T1 := ⟨⟨mono,hit⟩,List.ne_nil_of_length_pos (by
        have h := valid.2.1
        omega)⟩
      let S : CatalystSplitting.Subsets ((pairData c J).k1 m) := subsetFromName d subset valid.2.2.1 valid.2.2.2.1
      let p : Fin ((pairData c J).k1 m) := ⟨literal,valid.2.1⟩
      let u : ZMod (2^((pairData c J).k1 m)) := (2*even : ℕ)
      firstBaseTerm c J r ((pairData c J).wire1 m p) m S p u
    else none
  else none

theorem guardedBaseQuery_matches (bound degree : ℕ) (pair slot : Query) (r : Ret)
    (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (t : Input) (idx mono subset literal even : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (sVal : slot.eval t idx = slotIndex bound mono subset literal even)
    (hs : subset < 2^bound) (hl : literal < bound+1) (he : even < 2^bound) :
    (guardedBaseQuery bound degree r pair slot).Matches t idx (symbolicName (fun a => name a.val))
      (baseSlotSpec c J r bound mono subset literal even) := by
  let g := slotGuard bound degree pair slot
  let q := firstBaseQuery r (scheduledFields bound degree pair slot)
  have value := slotGuard_eval bound degree pair slot c name cuts hd hro J t idx mono subset literal
    even raw fits jVal sVal hs hl he
  by_cases hit : mono < (pairData c J).D1.length
  · rw [baseSlotSpec,dite_eq_left hit]
    rw [dite_eq_left hit] at value
    let d := ((pairData c J).D1.get ⟨mono,hit⟩).length
    by_cases valid : inRectangle bound d subset literal even
    · rw [dite_eq_left valid]
      have on : g.eval t idx = true.toNat := by
        change (slotGuard bound degree pair slot).eval t idx = _
        rw [value]
        exact congrArg Bool.toNat (decide_eq_true valid)
      let m : (pairData c J).T1 := ⟨⟨mono,hit⟩,List.ne_nil_of_length_pos (by
        have h := valid.2.1
        omega)⟩
      let S : CatalystSplitting.Subsets ((pairData c J).k1 m) := subsetFromName d subset valid.2.2.1 valid.2.2.2.1
      let p : Fin ((pairData c J).k1 m) := ⟨literal,valid.2.1⟩
      let u : ZMod (2^((pairData c J).k1 m)) := (2*even : ℕ)
      have uVal : u.val = 2*even := by
        change ((2*even : ℕ) : ZMod (2^d)).val = 2*even
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt valid.2.2.2.2]
      have widths : (pairData c J).k1 m ≤ bound := valid.1
      have evenU : Popout.oddBit ((pairData c J).k1_pos m) u = false := by
        rw [oddBit_eq,uVal,decide_eq_false_iff_not]
        omega
      have s : subsetName S = subset := subsetFromName_spec d subset _ _
      have slotVal : slot.eval t idx = slotIndex bound m.val.val (subsetName S) p.val (u.val/2) := by
        rw [sVal,s,uVal,Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ))]
      have actual := scheduledFields_matches bound degree pair slot c name cuts hd hro J m S p u
        t idx raw fits jVal widths evenU slotVal
      have correct := firstBaseQuery_matches c name injective cuts table J r ((pairData c J).wire1 m p)
        m S p u t idx _ raw actual
      exact (TermQuery.guard_matches t idx (symbolicName (fun a => name a.val)) g q true _ on correct)
    · rw [dite_eq_right valid]
      have off : g.eval t idx = 0 := by
        rw [value]
        exact congrArg Bool.toNat (decide_eq_false valid)
      change g.eval t idx * q.arity.eval t idx = 0
      rw [off,Nat.zero_mul]
  · rw [baseSlotSpec,dite_eq_right hit]
    change g.eval t idx * q.arity.eval t idx = 0
    rw [value,dite_eq_right hit,Nat.zero_mul]

end DepthReduction.Uniform.TerminalMergeSchedule
