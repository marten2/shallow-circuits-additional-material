module

public import DepthReduction.Uniform.TerminalMergeSecondNativeFactors
public import DepthReduction.Uniform.TerminalMergeCandidateScheduleCoverage

/-! # Source-backed pair and edge factor slots of a second-stage piece -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalMergeReceiver
  TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking CircuitCode

/-- The two switched endpoints have separate slots. They are both
rejected when the two matchings have the same endpoint. -/
inductive CrossFactorKind where
  | pair
  | edge (conjugated : Bool)
  deriving DecidableEq

private noncomputable def crossLiteral (kind : CrossFactorKind) (P : PairData)
    (a : P.T1) (T : CatalystSplitting.Subsets (P.k1 a)) (p : Fin (P.k1 a))
    (u : ZMod (2^P.k1 a)) : Option (Lit P) :=
  match kind with
  | .pair => if p.val = 0 then some (.pair a T u) else none
  | .edge conjugated =>
    let K := P.catK1 a T
    let v := if conjugated then (K.A*K.B*K.A) u else K.B u
    some (.edge a T u v p)

private noncomputable def crossFactorDigits (kind : CrossFactorKind) (P : PairData)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (bound mono subset literal even : ℕ) :
    Option (Lit P) :=
  if hi : mono < P.D1.length then
    let row : Fin P.D1.length := ⟨mono,hi⟩
    let d := (P.D1.get row).length
    if good : inRectangle bound d subset literal even then
      let a : P.T1 := ⟨row,fun h => (Nat.not_lt_zero literal) ((show d = 0 from congrArg List.length h) ▸ good.2.1)⟩
      let T : CatalystSplitting.Subsets (P.k1 a) := subsetFromName d subset good.2.2.1 good.2.2.2.1
      let p : Fin (P.k1 a) := ⟨literal,good.2.1⟩
      let u : ZMod (2^P.k1 a) := (2*even : ℕ)
      (crossLiteral kind P a T p u).filter (fun f => decide (f ∈ P.hPrime m S))
    else none
  else none

@[no_expose] noncomputable def crossFactorAt (kind : CrossFactorKind) (P : PairData)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (bound slot : ℕ) : Option (Lit P) :=
  let x := slot/2^bound
  let y := x/(bound+1)
  crossFactorDigits kind P m S bound (y/2^bound) (y%2^bound) (x%(bound+1)) (slot%2^bound)

private theorem crossFactorAt_encoded (kind : CrossFactorKind) (P : PairData) (m : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 m)) (bound : ℕ) (a : P.T1)
    (T : CatalystSplitting.Subsets (P.k1 a)) (p : Fin (P.k1 a)) (u : ZMod (2^P.k1 a))
    (degreeFit : P.k1 a ≤ bound) (even : Popout.oddBit (P.k1_pos a) u = false) :
    crossFactorAt kind P m S bound (slotIndex bound a.val.val (subsetName T) p.val (u.val/2)) =
      (crossLiteral kind P a T p u).filter (fun f => decide (f ∈ P.hPrime m S)) := by
  let n := P.k1 a
  have pFit : p.val < n := p.isLt
  have uFit : u.val < 2^n := u.val_lt
  have powLe : 2^n ≤ 2^bound := Nat.pow_le_pow_right (by decide) degreeFit
  have sFit : subsetName T < 2^n := subsetName_lt T
  have modEven : u.val % 2 ≠ 1 := by rwa [oddBit_eq,decide_eq_false_iff_not] at even
  have e : 2*(u.val/2) = u.val := by omega
  obtain ⟨eqM,eqS,eqP,eqU⟩ := digitRoundtrip bound a.val.val (subsetName T) p.val (u.val/2)
    (sFit.trans_le powLe) (by omega) (by omega)
  unfold crossFactorAt
  dsimp only at eqM eqS eqP eqU ⊢
  rw [eqM,eqS,eqP,eqU]
  unfold crossFactorDigits
  rw [dite_eq_left a.val.isLt]
  dsimp only
  have valid : inRectangle bound n (subsetName T) p.val (u.val/2) :=
    ⟨degreeFit,pFit,subsetName_positive T,sFit,by omega⟩
  change inRectangle bound (P.D1.get a.val).length (subsetName T) p.val (u.val/2) at valid
  rw [dite_eq_left valid]
  have setEq : subsetFromName n (subsetName T) valid.2.2.1 valid.2.2.2.1 = T :=
    subsetName_injective (subsetFromName_spec n (subsetName T) _ _)
  have coordEq : (((2*(u.val/2)):ℕ) : ZMod (2^n)) = u := by rw [e,ZMod.natCast_zmod_val]
  change (crossLiteral kind P a (subsetFromName n (subsetName T) valid.2.2.1 valid.2.2.2.1) p
    (↑(2*(u.val/2) : ℕ))).filter _ = _
  rw [setEq,coordEq]

theorem crossFactorAt_pair (P : PairData) (m : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 m)) (bound : ℕ) (a : P.T1)
    (T : CatalystSplitting.Subsets (P.k1 a)) (p : Fin (P.k1 a)) (u : ZMod (2^P.k1 a))
    (degreeFit : P.k1 a ≤ bound) (even : Popout.oddBit (P.k1_pos a) u = false) :
    crossFactorAt .pair P m S bound (slotIndex bound a.val.val (subsetName T) p.val (u.val/2)) =
      (if p.val = 0 then some (Lit.pair a T u) else none).filter (fun f => decide (f ∈ P.hPrime m S)) := by
  exact crossFactorAt_encoded .pair P m S bound a T p u degreeFit even

theorem crossFactorAt_edge (conjugated : Bool) (P : PairData) (m : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 m)) (bound : ℕ) (a : P.T1)
    (T : CatalystSplitting.Subsets (P.k1 a)) (p : Fin (P.k1 a)) (u : ZMod (2^P.k1 a))
    (degreeFit : P.k1 a ≤ bound) (even : Popout.oddBit (P.k1_pos a) u = false) :
    let K := P.catK1 a T
    let v := if conjugated then (K.A*K.B*K.A) u else K.B u
    crossFactorAt (.edge conjugated) P m S bound (slotIndex bound a.val.val (subsetName T) p.val (u.val/2)) =
      (some (Lit.edge a T u v p)).filter (fun f => decide (f ∈ P.hPrime m S)) := by
  exact crossFactorAt_encoded (.edge conjugated) P m S bound a T p u degreeFit even

theorem crossFactorAt_valid (kind : CrossFactorKind) (P : PairData) (m : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 m)) (bound slot : ℕ) (f : Lit P)
    (picked : crossFactorAt kind P m S bound slot = some f) : f ∈ P.hPrime m S := by
  unfold crossFactorAt crossFactorDigits at picked
  dsimp only at picked
  split at picked
  · split at picked
    · simp at picked
      exact picked.2
    · contradiction
  · contradiction

/-- The four decoded fields recover their original rectangular slot for any
selected factor. Pair descriptors always use the zero occurrence field. -/
def crossFactorAddress {P : PairData} (bound : ℕ) : Lit P → ℕ
  | .pair a T u => slotIndex bound a.val.val (subsetName T) 0 (u.val/2)
  | .edge a T u _ p => slotIndex bound a.val.val (subsetName T) p.val (u.val/2)
  | _ => 0

private theorem filter_spec {α : Type} (keep : α → Prop) [DecidablePred keep] (o : Option α) (f : α) :
    o.filter (fun a => decide (keep a)) = some f ↔ o = some f ∧ keep f := by
  simp

noncomputable def crossFactorLane {P : PairData} : Lit P → Option CrossFactorKind
  | .pair .. => some .pair
  | .edge a T u v _ => some (.edge (decide (v ≠ (P.catK1 a T).B u)))
  | _ => none

theorem crossFactorAt_info (kind : CrossFactorKind) (P : PairData) (m : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 m)) (bound slot : ℕ) (f : Lit P)
    (picked : crossFactorAt kind P m S bound slot = some f) :
    crossFactorAddress bound f = slot ∧ crossFactorLane f = some kind := by
  let x := slot/2^bound
  let y := x/(bound+1)
  let mi := y/2^bound
  let si := y%2^bound
  let pi := x%(bound+1)
  let ei := slot%2^bound
  have encoded : slotIndex bound mi si pi ei = slot := slotIndex_decode bound slot
  change crossFactorDigits kind P m S bound mi si pi ei = some f at picked
  unfold crossFactorDigits at picked
  split at picked
  · rename_i h
    dsimp only at picked
    split at picked
    · rename_i good
      let d := (P.D1.get ⟨mi,h⟩).length
      let a : P.T1 := ⟨⟨mi,h⟩,fun z => (Nat.not_lt_zero pi) ((show d = 0 from congrArg List.length z) ▸ good.2.1)⟩
      let T := subsetFromName d si good.2.2.1 good.2.2.2.1
      let p : Fin (P.k1 a) := ⟨pi,good.2.1⟩
      let u : ZMod (2^P.k1 a) := (2*ei : ℕ)
      obtain ⟨raw,live⟩ := (filter_spec (fun f => f ∈ P.hPrime m S) (crossLiteral kind P a T p u) f).mp picked
      have subsetCode : subsetName T = si := subsetFromName_spec d si _ _
      have evenCode : u.val/2 = ei := by
        change (((2*ei : ℕ) : ZMod (2^d)).val)/2 = ei
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt good.2.2.2.2,Nat.mul_div_cancel_left _ (by decide)]
      cases kind with
      | pair =>
        change (if pi = 0 then some (Lit.pair a T u) else none) = some f at raw
        split at raw
        · rename_i eq
          have same := Option.some.inj raw
          subst f
          refine ⟨?_,rfl⟩
          change slotIndex bound mi (subsetName T) 0 (u.val/2) = slot
          rwa [subsetCode,evenCode,← eq]
        · contradiction
      | edge conjugated =>
        let K := P.catK1 a T
        let v := if conjugated then (K.A*K.B*K.A) u else K.B u
        have same : Lit.edge a T u v p = f := Option.some.inj raw
        subst f
        refine ⟨?_,?_⟩
        · change slotIndex bound mi (subsetName T) pi (u.val/2) = slot
          rwa [subsetCode,evenCode]
        · have partner := (switchEdges_iff (P.k1_pos a) T u v).mp ((edge_mem_hPrime P m S a T u v p).mp live).2.1 |>.2.1
          change K.B u ≠ (K.A*K.B*K.A) u at partner
          change some (CrossFactorKind.edge (decide (v ≠ K.B u))) = some (CrossFactorKind.edge conjugated)
          cases conjugated
          · have vEq : v = K.B u := rfl
            rw [vEq,decide_eq_false (not_not_intro rfl)]
          · have vEq : v = (K.A*K.B*K.A) u := rfl
            rw [vEq,decide_eq_true (Ne.symm partner)]
    · contradiction
  · contradiction

def crossPartnerQuery (conjugated : Bool) (bound degree : ℕ) (pair mono subset u : Query) : Query :=
  let modulus := modulusQuery bound (arityQuery degree pair mono)
  if conjugated then abaEndpointQuery modulus (maskCardQuery bound subset) u
  else bEndpointQuery modulus u

private theorem crossPartnerQuery_eval (conjugated : Bool) (bound degree : ℕ) (pair mono subset u : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (a : (pairData c J).T1) (T : CatalystSplitting.Subsets ((pairData c J).k1 a))
    (x : ZMod (2^((pairData c J).k1 a))) (t : Input) (i : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : i < (t.length+2)^degree)
    (arity : (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t i = J.val) (aVal : mono.eval t i = a.val.val)
    (tVal : subset.eval t i = subsetName T) (uVal : u.eval t i = x.val) :
    let K := (pairData c J).catK1 a T
    (crossPartnerQuery conjugated bound degree pair mono subset u).eval t i =
      (if conjugated then (K.A*K.B*K.A) x else K.B x).val := by
  dsimp only
  let modulus := modulusQuery bound (arityQuery degree pair mono)
  have d := arityQuery_firstSource degree pair mono c name cuts hd hro J a t i raw room jVal aVal
  have n : modulus.eval t i = 2^((pairData c J).k1 a) := by
    rw [show modulus = modulusQuery bound (arityQuery degree pair mono) from rfl,
      modulusQuery_eval _ _ _ _ (d.symm ▸ arity),d]
  cases conjugated
  · change (bEndpointQuery modulus u).eval t i = (((pairData c J).catK1 a T).B x).val
    rw [bEndpointQuery_eval,n,uVal,catalystB_val]
  · change (abaEndpointQuery modulus (maskCardQuery bound subset) u).eval t i =
      ((((pairData c J).catK1 a T).A*((pairData c J).catK1 a T).B*((pairData c J).catK1 a T).A) x).val
    rw [abaEndpointQuery_eval,n,uVal,maskCardQuery_subset_eval bound subset t i T arity tVal,catalystABA_val]

private def crossFactorCore (kind : CrossFactorKind) (bound degree : ℕ)
    (pair right rightSubset slot : Query) : Query :=
  let mono := monomialOrdinal bound slot
  let sub := subsetOrdinal bound slot
  let p := literalOrdinal bound slot
  let u := Query.arithAt .mul (smallQuery 2) (endpointOrdinal bound slot)
  match kind with
  | .pair => andQuery (eqQuery p (smallQuery 0)) (pairFactorPresent bound degree pair mono sub right rightSubset u)
  | .edge conjugated =>
    let v := crossPartnerQuery conjugated bound degree pair mono sub u
    edgeFactorPresent bound degree pair mono sub right rightSubset u v p

@[no_expose] def crossFactorFlag (kind : CrossFactorKind) (bound degree : ℕ)
    (pair right rightSubset slot : Query) : Query :=
  andQuery (slotGuard bound degree pair slot) (crossFactorCore kind bound degree pair right rightSubset slot)

def crossFactorCode (kind : CrossFactorKind) (bound degree : ℕ) (pair slot : Query) : Query :=
  let mono := monomialOrdinal bound slot
  let sub := subsetOrdinal bound slot
  let u := Query.arithAt .mul (smallQuery 2) (endpointOrdinal bound slot)
  match kind with
  | .pair => pairFactorNameQuery mono sub u
  | .edge conjugated =>
    edgeFactorNameQuery mono sub u (crossPartnerQuery conjugated bound degree pair mono sub u)
      (literalOrdinal bound slot)

theorem crossFactorSlot_eval (kind : CrossFactorKind) (bound degree : ℕ)
    (pair right rightSubset slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (t : Input) (i s : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (boundRight : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : right.eval t i = m.val.val)
    (sVal : rightSubset.eval t i = subsetName S) (slotVal : slot.eval t i = s) :
    let wire := fun a : ActiveY c J => name a.val.val
    let term := crossFactorAt kind (pairData c J) m S bound s
    (crossFactorFlag kind bound degree pair right rightSubset slot).eval t i = term.isSome.toNat ∧
    ∀ f, term = some f → (crossFactorCode kind bound degree pair slot).eval t i = factorName wire f := by
  let P := pairData c J
  let wire : P.Y → ℕ := fun a => name (show ActiveY c J from a).val.val
  let x := s/2^bound
  let y := x/(bound+1)
  let mi := y/2^bound
  let si := y%2^bound
  let pi := x%(bound+1)
  let ei := s%2^bound
  let qm := monomialOrdinal bound slot
  let qs := subsetOrdinal bound slot
  let qp := literalOrdinal bound slot
  let qu := Query.arithAt .mul (smallQuery 2) (endpointOrdinal bound slot)
  let core := crossFactorCore kind bound degree pair right rightSubset slot
  have encode : slot.eval t i = slotIndex bound mi si pi ei := by rw [slotVal]; exact (slotIndex_decode bound s).symm
  have hs : si < 2^bound := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hp : pi < bound+1 := Nat.mod_lt _ (by omega)
  have he : ei < 2^bound := Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨getM,getS,getP,getE⟩ := slotFields_eval bound mi si pi ei slot t i encode hs hp he
  have gu := slotGuard_eval bound degree pair slot c name cuts hd hro J t i mi si pi ei raw room jVal encode hs hp he
  let result := crossFactorDigits kind P m S bound mi si pi ei
  change (slotGuard bound degree pair slot).eval t i * core.eval t i = result.isSome.toNat ∧
    ∀ f, result = some f → (crossFactorCode kind bound degree pair slot).eval t i = factorName wire f
  by_cases h : mi < P.D1.length
  · let r : Fin P.D1.length := ⟨mi,h⟩
    let d := (P.D1.get r).length
    by_cases good : inRectangle bound d si pi ei
    · let a : P.T1 := ⟨r,fun z => (Nat.not_lt_zero pi) ((show d = 0 from congrArg List.length z) ▸ good.2.1)⟩
      let T := subsetFromName d si good.2.2.1 good.2.2.2.1
      let p : Fin (P.k1 a) := ⟨pi,good.2.1⟩
      let u : ZMod (2^P.k1 a) := (2*ei : ℕ)
      have hit : (slotGuard bound degree pair slot).eval t i = 1 := by
        rw [gu,dite_eq_left h]
        exact congrArg Bool.toNat (decide_eq_true good)
      have tVal : qs.eval t i = subsetName T := getS.trans (subsetFromName_spec _ _ _ _).symm
      have uVal : qu.eval t i = u.val := by
        change (smallQuery 2).eval t i * (endpointOrdinal bound slot).eval t i = _
        rw [smallQuery_eval,getE]
        symm
        exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt good.2.2.2.2)
      have decode : result = (crossLiteral kind P a T p u).filter (fun f => decide (f ∈ P.hPrime m S)) := by
        unfold result crossFactorDigits
        rw [dite_eq_left h,dite_eq_left good]
      rw [hit,Nat.one_mul,decode]
      cases kind with
      | pair =>
        have live := pairFactorPresent_eval bound degree pair qm qs right rightSubset qu c name inj cuts table hd hro
          J m S a T u t i raw room boundRight good.1 jVal mVal sVal getM tVal uVal
        have zero : (eqQuery qp (smallQuery 0)).eval t i = (decide (pi = 0)).toNat := by
          rw [eqQuery_eval,getP,smallQuery_eval]
        change (andQuery (eqQuery qp (smallQuery 0)) (pairFactorPresent bound degree pair qm qs right rightSubset qu)).eval t i = _ ∧ _
        rw [andQuery_eval zero live]
        by_cases hp0 : pi = 0
        · simp only [crossLiteral,show p.val = 0 from hp0,ite_true,decide_eq_true hp0,Bool.true_and,Option.isSome_filter,Option.any_some]
          refine ⟨rfl,?_⟩
          intro f hf
          have eq : Lit.pair a T u = f := by
            have eq : Lit.pair a T u = f ∧ f ∈ P.hPrime m S := by simpa using hf
            exact eq.1
          subst f
          exact pairFactorNameQuery_eval wire a T u qm qs qu t i getM tVal uVal
        · simp [crossLiteral,show p.val ≠ 0 from hp0,hp0]
      | edge conjugated =>
        let K := P.catK1 a T
        let v := if conjugated then (K.A*K.B*K.A) u else K.B u
        let qv := crossPartnerQuery conjugated bound degree pair qm qs qu
        have vVal : qv.eval t i = v.val := crossPartnerQuery_eval conjugated bound degree pair qm qs qu
          c name cuts hd hro J a T u t i raw room good.1 jVal getM tVal uVal
        have live := edgeFactorPresent_eval bound degree pair qm qs right rightSubset qu qv qp c name inj cuts table
          hd hro J m S a T u v p t i raw room boundRight good.1 jVal mVal sVal getM tVal uVal vVal getP
        change (edgeFactorPresent bound degree pair qm qs right rightSubset qu qv qp).eval t i = _ ∧ _
        rw [live]
        change (decide (Lit.edge a T u v p ∈ P.hPrime m S)).toNat =
          ((some (Lit.edge a T u v p)).filter (fun f => decide (f ∈ P.hPrime m S))).isSome.toNat ∧ _
        simp only [Option.isSome_filter,Option.any_some,true_and]
        intro f hf
        have eq : Lit.edge a T u v p = f := by
          change (some (Lit.edge a T u v p)).filter (fun f => decide (f ∈ P.hPrime m S)) = some f at hf
          rw [Option.filter_some] at hf
          split at hf
          · exact Option.some.inj hf
          · cases hf
        subst f
        exact edgeFactorNameQuery_eval wire a T u v p qm qs qu qv qp t i getM tVal uVal vVal getP
    · have zero : (slotGuard bound degree pair slot).eval t i = 0 := by
        rw [gu,dite_eq_left h]
        exact congrArg Bool.toNat (decide_eq_false good)
      have decode : result = none := by
        unfold result crossFactorDigits
        rw [dite_eq_left h,dite_eq_right good]
      simp [zero,decode]
  · have zero : (slotGuard bound degree pair slot).eval t i = 0 := by rw [gu,dite_eq_right h]
    have decode : result = none := by
      unfold result crossFactorDigits
      rw [dite_eq_right h]
    simp [zero,decode]

end DepthReduction.Uniform.TerminalMergeSchedule
