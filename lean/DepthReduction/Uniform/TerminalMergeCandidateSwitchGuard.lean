module

public import DepthReduction.Uniform.TerminalMergeCandidateSwitch
public import DepthReduction.Uniform.TerminalMergeCandidateScheduleCoverage

/-! # Guard all slots in the first-stage switch rectangle -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalNameFlatten ShorProductCoefficientStream

def switchGuard (bound degree : ℕ) (pair slot : Query) : Query :=
  let base := switchBaseSlot bound slot
  andQuery (slotGuard bound degree pair base)
    (lessQuery (switchLabelOrdinal bound slot) (arityQuery degree pair (monomialOrdinal bound base)))

def guardedSwitchQuery (bound degree : ℕ) (r : Ret) (pair slot : Query) : TermQuery :=
  (scheduledSwitchQuery bound degree r pair slot).guard (switchGuard bound degree pair slot)

noncomputable def switchSlotSpec (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (bound mono subset literal even label : ℕ) (aba : Bool) : Option (List (Merge.Sym c)) :=
  if hit : mono < (pairData c J).D1.length then
    let d := ((pairData c J).D1.get ⟨mono,hit⟩).length
    if valid : inRectangle bound d subset literal even ∧ label < d then
      let m : (pairData c J).T1 := ⟨⟨mono,hit⟩,List.ne_nil_of_length_pos (by
        have h := valid.1.2.1
        omega)⟩
      let S : CatalystSplitting.Subsets ((pairData c J).k1 m) :=
        subsetFromName d subset valid.1.2.2.1 valid.1.2.2.2.1
      let p : Fin ((pairData c J).k1 m) := ⟨literal,valid.1.2.1⟩
      let z : Fin ((pairData c J).k1 m) := ⟨label,valid.2⟩
      let u : ZMod (2^((pairData c J).k1 m)) := (2*even : ℕ)
      firstSwitchTerm c J r ((pairData c J).wire1 m p) m S p z u aba
    else none
  else none

/-- Invalid slot digits disable serialization before modular iteration
can wrap an address into a different term. -/
theorem guardedSwitchQuery_matches (bound degree : ℕ) (pair slot : Query) (r : Ret)
    (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (t : Input) (idx mono subset literal even label : ℕ) (aba : Bool)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fits : idx < (t.length+2)^degree)
    (jVal : pair.eval t idx = J.val)
    (sVal : slot.eval t idx = switchSlotIndex bound mono subset literal even label aba)
    (hs : subset < 2^bound) (hl : literal < bound+1) (he : even < 2^bound) (hz : label < bound+1) :
    (guardedSwitchQuery bound degree r pair slot).Matches t idx (symbolicName (fun a => name a.val))
      (switchSlotSpec c J r bound mono subset literal even label aba) := by
  let g := switchGuard bound degree pair slot
  let q := scheduledSwitchQuery bound degree r pair slot
  let base := switchBaseSlot bound slot
  obtain ⟨bVal,lVal,_⟩ := switchSlot_eval _ _ _ _ _ _ aba slot t idx sVal hz
  have value := slotGuard_eval bound degree pair base c name cuts hd hro J t idx mono subset literal
    even raw fits jVal bVal hs hl he
  have mVal := (slotFields_eval bound mono subset literal even base t idx bVal hs hl he).1
  by_cases hit : mono < (pairData c J).D1.length
  · rw [switchSlotSpec,dite_eq_left hit]
    rw [dite_eq_left hit] at value
    let d := ((pairData c J).D1.get ⟨mono,hit⟩).length
    have arity := arityQuery_of_monomial degree pair (monomialOrdinal bound base) c name cuts hd hro
      J ⟨mono,hit⟩ t idx raw fits jVal mVal
    have onOff : g.eval t idx = (decide (inRectangle bound d subset literal even ∧ label < d)).toNat := by
      change (slotGuard bound degree pair base).eval t idx *
        (lessQuery (switchLabelOrdinal bound slot) (arityQuery degree pair (monomialOrdinal bound base))).eval t idx = _
      rw [value,lessQuery_eval,lVal,arity]
      change (decide (inRectangle bound d subset literal even)).toNat * (decide (label < d)).toNat = _
      by_cases hb : inRectangle bound d subset literal even <;> by_cases hlabel : label < d <;>
        simp [hb,hlabel]
    by_cases admitted : inRectangle bound d subset literal even ∧ label < d
    · rw [dite_eq_left admitted]
      have on : g.eval t idx = true.toNat := by rw [onOff,decide_eq_true admitted]
      let m : (pairData c J).T1 := ⟨⟨mono,hit⟩,List.ne_nil_of_length_pos (by
        have h := admitted.1.2.1
        omega)⟩
      let S : CatalystSplitting.Subsets ((pairData c J).k1 m) :=
        subsetFromName d subset admitted.1.2.2.1 admitted.1.2.2.2.1
      let p : Fin ((pairData c J).k1 m) := ⟨literal,admitted.1.2.1⟩
      let z : Fin ((pairData c J).k1 m) := ⟨label,admitted.2⟩
      let u : ZMod (2^((pairData c J).k1 m)) := (2*even : ℕ)
      have uVal : u.val = 2*even := by
        change ((2*even : ℕ) : ZMod (2^d)).val = 2*even
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt admitted.1.2.2.2.2]
      have evenU : Popout.oddBit ((pairData c J).k1_pos m) u = false := by
        rw [oddBit_eq,uVal,decide_eq_false_iff_not]
        omega
      have s : subsetName S = subset := subsetFromName_spec d subset _ _
      have slotVal : slot.eval t idx = switchSlotIndex bound m.val.val (subsetName S) p.val
          (u.val/2) z.val aba := by
        rw [sVal,s,uVal,Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ))]
      have checked := scheduledSwitchQuery_matches bound degree pair slot r c name injective cuts hd hro
        table J m S p z u aba t idx raw fits jVal admitted.1.1 evenU slotVal
      exact (TermQuery.guard_matches t idx (symbolicName (fun a => name a.val)) g q true _ on checked)
    · rw [dite_eq_right admitted]
      change g.eval t idx * q.arity.eval t idx = 0
      rw [onOff,decide_eq_false admitted,Bool.toNat_false,Nat.zero_mul]
  · rw [switchSlotSpec,dite_eq_right hit]
    rw [dite_eq_right hit] at value
    change (slotGuard bound degree pair base).eval t idx * _ * q.arity.eval t idx = 0
    rw [value,Nat.zero_mul,Nat.zero_mul]


noncomputable def indexedSwitchSpec (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (bound slot : ℕ) : Option (List (Merge.Sym c)) :=
  let b := (slot/2)/(bound+1)
  let x := b/2^bound
  let y := x/(bound+1)
  switchSlotSpec c J r bound (y/2^bound) (y%2^bound) (x%(bound+1)) (b%2^bound)
    ((slot/2)%(bound+1)) (decide (slot%2 = 1))

theorem switchSlotIndex_decode (bound slot : ℕ) :
    let b := (slot/2)/(bound+1)
    let x := b/2^bound
    let y := x/(bound+1)
    switchSlotIndex bound (y/2^bound) (y%2^bound) (x%(bound+1)) (b%2^bound)
      ((slot/2)%(bound+1)) (decide (slot%2 = 1)) = slot := by
  dsimp only
  have bit : (decide (slot%2=1)).toNat = slot%2 := by
    have h := Nat.mod_lt slot (by decide : 0 < 2)
    by_cases one : slot%2=1
    · simp [one]
    · have zero : slot%2=0 := by omega
      simp [zero]
  unfold switchSlotIndex
  rw [slotIndex_decode,bit]
  have rejoin (a b : ℕ) : a/b*b+a%b = a := by
    simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div a b
  rw [rejoin,rejoin]

theorem indexedSwitchQuery_matches (bound degree : ℕ) (pair slot : Query) (r : Ret)
    (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (t : Input) (idx s : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fits : idx < (t.length+2)^degree)
    (jVal : pair.eval t idx = J.val) (sVal : slot.eval t idx = s) :
    (guardedSwitchQuery bound degree r pair slot).Matches t idx (symbolicName (fun a => name a.val))
      (indexedSwitchSpec c J r bound s) := by
  unfold indexedSwitchSpec
  apply guardedSwitchQuery_matches bound degree pair slot r c name injective cuts hd hro table J
    t idx _ _ _ _ _ _ raw fits jVal
  · rw [sVal,switchSlotIndex_decode]
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  · exact Nat.mod_lt _ (Nat.succ_pos _)
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  · exact Nat.mod_lt _ (Nat.succ_pos _)

def switchSlotCount (bound : ℕ) (pair : Query) : Query :=
  .arithAt .mul (.arithAt .mul (slotCount bound pair) (smallQuery (bound+1))) (smallQuery 2)

def switchBankCandidate (bound : ℕ) (r : Ret) (pair : Query) : TermQuery :=
  let degree := (switchSlotCount bound pair).outputDegree
  guardedSwitchQuery bound degree r (heldPair pair) (positionQuery degree)

def switchBankSerializer (bound : ℕ) (r : Ret) (pair : Query) : Transducer :=
  candidateBankSerializer (switchSlotCount bound pair) (switchBankCandidate bound r pair)

noncomputable def switchBankSpec (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ) :
    List (List (Merge.Sym c)) :=
  (List.range ((pairData c J).D1.length*2^bound*(bound+1)*2^bound*(bound+1)*2)).filterMap
    (indexedSwitchSpec c J r bound)

theorem switchBankSerializer_output (bound : ℕ) (r : Ret) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts) (J : Fin (nPairs c))
    (t : Input) (raw : t = mergeTape cuts (encodedBanks c name)) (jVal : pair.eval t 0 = J.val) :
    (switchBankSerializer bound r pair).output t =
      Input.ofList (putBank ((switchBankSpec c J r bound).map (List.map (symbolicName (fun a => name a.val))))) := by
  let count := switchSlotCount bound pair
  let candidate := switchBankCandidate bound r pair
  let slots := (pairData c J).D1.length*2^bound*(bound+1)*2^bound*(bound+1)*2
  have pairVal (i : ℕ) : (heldPair pair).eval t i = J.val := by simp [heldPair,Query.eval,jVal]
  have countVal : count.eval t 0 = slots := by
    have h := bankSizeQuery_eval 0 (heldPair pair) c name cuts hd hro J t 0 raw (by simp) (pairVal 0)
    change (switchSlotCount bound pair).eval t 0 = slots
    simp only [switchSlotCount,slotCount,Query.eval,Arith.eval,h,slotModulus_eval,smallQuery_eval,slots]
  have allMatch (i : ℕ) (hi : i < slots) : candidate.Matches t i
      (symbolicName (fun a => name a.val)) (indexedSwitchSpec c J r bound i) := by
    have fit : i < (t.length+2)^count.outputDegree := hi.trans (countVal ▸ count.eval_lt t 0)
    exact indexedSwitchQuery_matches bound count.outputDegree (heldPair pair) (positionQuery count.outputDegree)
      r c name injective cuts hd hro table J t i i raw fit (pairVal i) (positionQuery_eval _ _ _ fit)
  exact candidateBankSerializer_output count candidate t slots _ _ countVal allMatch

theorem switchSlotSpec_mem_retWriter (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (first : r = .w0Z ∨ r = .w1X) (bound mono subset literal even label : ℕ) (aba : Bool)
    (term : List (Merge.Sym c))
    (emits : switchSlotSpec c J r bound mono subset literal even label aba = some term) :
    term ∈ retWriter c J := by
  unfold switchSlotSpec at emits
  split at emits
  · dsimp only at emits
    split at emits
    · apply firstSwitchTerm_mem_retWriter _ _ _ _ _ _ _ _ _ _ _ first _ emits
      rw [oddBit_eq,ZMod.val_natCast,Nat.mod_mod_of_dvd _ (Popout.two_dvd_pow (PairData.k1_pos _ _)),
        decide_eq_false_iff_not]
      omega
    · cases emits
  · cases emits

theorem switchBankSpec_mem_retWriter (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (first : r = .w0Z ∨ r = .w1X) (bound : ℕ) (term : List (Merge.Sym c))
    (member : term ∈ switchBankSpec c J r bound) : term ∈ retWriter c J := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp member
  exact switchSlotSpec_mem_retWriter c J r first _ _ _ _ _ _ _ _ hit


/-- Each typed switched contribution has an exact occurrence in the
numbered bank, including an independent label and edge choice. -/
theorem indexedSwitchSpec_encoded (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ)
    (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p z : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m))) (aba : Bool)
    (degreeFit : (pairData c J).k1 m ≤ bound) (even : Popout.oddBit ((pairData c J).k1_pos m) u = false) :
    indexedSwitchSpec c J r bound (switchSlotIndex bound m.val.val (subsetName S) p.val (u.val/2) z.val aba) =
      firstSwitchTerm c J r ((pairData c J).wire1 m p) m S p z u aba := by
  let n := (pairData c J).k1 m
  have pFit : p.val < n := p.isLt
  have zFit : z.val < n := z.isLt
  have uFit : u.val < 2^n := u.val_lt
  have powLe : 2^n ≤ 2^bound := Nat.pow_le_pow_right (by decide) degreeFit
  have sFit : subsetName S < 2^n := subsetName_lt S
  have modEven : u.val % 2 ≠ 1 := by rwa [oddBit_eq,decide_eq_false_iff_not] at even
  have e : 2*(u.val/2) = u.val := by omega
  let s := switchSlotIndex bound m.val.val (subsetName S) p.val (u.val/2) z.val aba
  let q := smallQuery s
  let t := Input.ofList []
  have decoded := switchSlot_eval bound m.val.val (subsetName S) p.val (u.val/2) z.val
    aba q t 0 (smallQuery_eval _ _ _) (by omega)
  obtain ⟨base,labelOrd,branch⟩ := decoded
  simp only [switchBaseSlot,switchLabelOrdinal,switchPartner,Query.eval,Arith.eval,smallQuery_eval,q]
    at base labelOrd branch
  obtain ⟨eqM,eqS,eqP,eqU⟩ := digitRoundtrip bound m.val.val (subsetName S) p.val (u.val/2)
    (sFit.trans_le powLe) (by omega) (by omega)
  have abaEq : decide (s%2=1) = aba := by rw [branch]; cases aba <;> rfl
  change indexedSwitchSpec c J r bound s = _
  unfold indexedSwitchSpec
  dsimp only at eqM eqS eqP eqU ⊢
  rw [base,eqM,eqS,eqP,eqU,labelOrd,abaEq]
  unfold switchSlotSpec
  rw [dite_eq_left m.val.isLt]
  dsimp only
  have valid : inRectangle bound n (subsetName S) p.val (u.val/2) ∧ z.val < n :=
    ⟨⟨degreeFit,pFit,subsetName_positive S,sFit,by omega⟩,zFit⟩
  change inRectangle bound ((pairData c J).D1.get m.val).length (subsetName S) p.val (u.val/2) ∧
    z.val < ((pairData c J).D1.get m.val).length at valid
  rw [dite_eq_left valid]
  have setEq : subsetFromName n (subsetName S) valid.1.2.2.1 valid.1.2.2.2.1 = S :=
    subsetName_injective (subsetFromName_spec n (subsetName S) _ _)
  have coordEq : (((2*(u.val/2)):ℕ) : ZMod (2^n)) = u := by rw [e,ZMod.natCast_zmod_val]
  change firstSwitchTerm c J r ((pairData c J).wire1 m p) m
    (subsetFromName n (subsetName S) valid.1.2.2.1 valid.1.2.2.2.1) p z (↑(2*(u.val/2) : ℕ)) aba = _
  rw [setEq,coordEq]

theorem switchBankSpec_complete (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ)
    (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p z : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m))) (aba : Bool)
    (term : List (Merge.Sym c))
    (degreeFit : (pairData c J).k1 m ≤ bound) (even : Popout.oddBit ((pairData c J).k1_pos m) u = false)
    (emits : firstSwitchTerm c J r ((pairData c J).wire1 m p) m S p z u aba = some term) :
    term ∈ switchBankSpec c J r bound := by
  apply List.mem_filterMap.mpr
  refine ⟨switchSlotIndex bound m.val.val (subsetName S) p.val (u.val/2) z.val aba, List.mem_range.mpr ?_,?_⟩
  · have strictly (x y k digit : ℕ) (xy : x < y) (dk : digit < k) : x*k+digit < y*k := by
      calc
        x*k+digit < x*k+k := Nat.add_lt_add_left dk _
        _ = (x+1)*k := by rw [Nat.add_mul,Nat.one_mul]
        _ ≤ y*k := Nat.mul_le_mul_right _ xy
    have zFit := z.isLt.trans_le degreeFit
    have bitFit := Bool.toNat_le aba
    exact strictly _ _ _ _ (strictly _ _ _ _ (encodedSlot_inBank c J bound m S p u degreeFit) (by omega))
      (by omega)
  · rw [indexedSwitchSpec_encoded c J r bound m S p z u aba degreeFit even,emits]

end DepthReduction.Uniform.TerminalMergeSchedule
