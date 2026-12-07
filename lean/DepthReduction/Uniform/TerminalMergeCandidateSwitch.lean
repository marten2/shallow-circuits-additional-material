module

public import DepthReduction.Uniform.TerminalMergeCandidateScheduleGuard

/-! # First-stage switched retirement payloads

A switch contributes one labelled edge for each of the two matchings
only when the two partners differ. The retired and label occurrences
are separate coordinates: the switch sums over every label in the
subset for each qualifying retirement occurrence.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize ShorProductExtensionPacking TerminalNameFlatten

def firstSwitchQuery (r : Ret) (f : FirstCandidate) (card label labelIn partner : Query) : TermQuery :=
  let tag := smallQuery (retTag r)
  let coord := firstCoordQuery f.pair tag f.target f.monomial f.subset
  let endpoint := chooseQuery partner (abaEndpointQuery f.modulus card f.coord)
    (bEndpointQuery f.modulus f.coord)
  let base : TermQuery := ⟨smallQuery 4, fun i =>
    if i.val = 0 then firstLabelQuery f.pair tag f.target f.monomial label
      (firstLabelRouteQuery f.pair label)
    else if i.val = 1 then coord f.coord
    else if i.val = 2 then coord endpoint
    else firstTargetQuery f.pair tag f.target⟩
  base.guard <| andQuery (firstRetiredRouteQuery r f.pair f.target)
    (andQuery f.inSubset (andQuery (eqQuery f.occurrence f.target)
      (andQuery labelIn (switchActiveQuery f.modulus card f.coord))))

noncomputable def firstSwitchTerm (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : ActiveY c J) (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p label : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m))) (aba : Bool) :
    Option (List (Merge.Sym c)) :=
  let P := pairData c J
  let K := P.catK1 m S
  let b := K.B u
  let v := (K.A*K.B*K.A) u
  if active : retActive c J r a = true then
    if p ∈ S.val ∧ P.wire1 m p = a ∧ label ∈ S.val ∧ b ≠ v then
      let recv := recvOr c J (.retM r J a.val (mono1 c J m))
      let z := P.k1coord m S
      some [recv (P.labelLit1 m label),recv (z u),recv (z (if aba then v else b)),
        .ret ⟨J,⟨(r,a),active⟩⟩]
    else none
  else none

theorem firstSwitchQuery_matches (c : ActiveChain) (name : c.Name → ℕ)
    (injective : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m)) (p z : Fin ((pairData c J).k1 m))
    (u : ZMod (2^((pairData c J).k1 m))) (aba : Bool)
    (t : Input) (idx : ℕ) (f : FirstCandidate) (card label labelIn partner : Query)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fields : f.Matches c name J a m S p u t idx)
    (hc : card.eval t idx = S.val.card) (hl : label.eval t idx = name ((pairData c J).wire1 m z).val.val)
    (hm : labelIn.eval t idx = (decide (z ∈ S.val)).toNat) (he : partner.eval t idx = aba.toNat) :
    (firstSwitchQuery r f card label labelIn partner).Matches t idx (symbolicName (fun w => name w.val))
      (firstSwitchTerm c J r a m S p z u aba) := by
  let P := pairData c J
  let old : c.Register → ℕ := fun x => name x.val
  let K := P.catK1 m S
  let b := K.B u
  let v := (K.A*K.B*K.A) u
  let q := firstRetiredRouteQuery r f.pair f.target
  let cond := andQuery f.inSubset (andQuery (eqQuery f.occurrence f.target)
    (andQuery labelIn (switchActiveQuery f.modulus card f.coord)))
  have active : q.eval t idx = (retActive c J r a).toNat :=
    firstRetiredRouteQuery_eval c name injective cuts table J a r _ _ idx t raw fields.pair fields.target
  have same : (eqQuery f.occurrence f.target).eval t idx = (decide (P.wire1 m p = a)).toNat := by
    simp only [eqQuery_eval,fields.occurrence,fields.target,injective.eq_iff,Subtype.ext_iff,P]
  have diff : (switchActiveQuery f.modulus card f.coord).eval t idx = (decide (b ≠ v)).toNat :=
    switchActiveQuery_eval (P.k1_pos m) S u _ _ _ t idx fields.modulus hc fields.coord
  have keep := andQuery_eval active (andQuery_eval fields.inSubset (andQuery_eval same (andQuery_eval hm diff)))
  have bval : (bEndpointQuery f.modulus f.coord).eval t idx = b.val := by
    rw [bEndpointQuery_eval,fields.modulus,fields.coord]
    exact (catalystB_val (P.k1_pos m) S u).symm
  have vval : (abaEndpointQuery f.modulus card f.coord).eval t idx = v.val := by
    rw [abaEndpointQuery_eval,fields.modulus,hc,fields.coord]
    exact (catalystABA_val (P.k1_pos m) S u).symm
  have endVal : (chooseQuery partner (abaEndpointQuery f.modulus card f.coord)
      (bEndpointQuery f.modulus f.coord)).eval t idx = (if aba then v else b).val := by
    rw [chooseQuery_eval _ _ _ _ _ (he ▸ Bool.toNat_le _), he,bval,vval]
    cases aba <;> rfl
  have lab := firstLabelRouteQuery_eval c name cuts table J (P.wire1 m z) f.pair label idx t raw fields.pair hl
  have chosenLab := firstLabelQuery_eval c old J r a m z t idx f.pair (smallQuery (retTag r))
    f.target f.monomial label (firstLabelRouteQuery f.pair label) fields.pair
    (smallQuery_eval _ _ _) fields.target fields.monomial hl lab
  have send (x : Query) (w : ZMod (2^(P.k1 m))) (hx : x.eval t idx = w.val) :=
    firstCoordQuery_eval c old J r a m S w t idx f.pair (smallQuery (retTag r)) f.target f.monomial
      f.subset x fields.pair (smallQuery_eval _ _ _) fields.target fields.monomial fields.subset hx
  have test : (andQuery q cond).eval t idx =
      (decide (retActive c J r a = true ∧ p ∈ S.val ∧ P.wire1 m p = a ∧ z ∈ S.val ∧ b ≠ v)).toNat := by
    cases h : retActive c J r a <;> by_cases ip : p ∈ S.val <;> by_cases ia : P.wire1 m p = a <;>
      by_cases iz : z ∈ S.val <;> by_cases iv : b ≠ v <;> simpa [q,cond,h,ip,ia,iz,iv] using keep
  by_cases h : retActive c J r a = true
  · by_cases mem : p ∈ S.val ∧ P.wire1 m p = a ∧ z ∈ S.val ∧ b ≠ v
    · have kept : (andQuery q cond).eval t idx = 1 := by rw [test]; simp [h,mem]
      have last := firstTargetQuery_eval c old J r a h t idx f.pair (smallQuery (retTag r))
        f.target fields.pair (smallQuery_eval _ _ _) fields.target
      have mem' : p ∈ S.val ∧ (pairData c J).wire1 m p = a ∧ z ∈ S.val ∧
          ((pairData c J).catK1 m S).B u ≠
            (((pairData c J).catK1 m S).A*((pairData c J).catK1 m S).B*((pairData c J).catK1 m S).A) u := mem
      simp only [firstSwitchTerm,dite_eq_left h,ite_eq_left mem',TermQuery.Matches]
      refine ⟨by simp,by simp,?_,?_⟩
      · change (andQuery q cond).eval t idx * (smallQuery 4).eval t idx = 4
        rw [kept,smallQuery_eval,Nat.one_mul]
      · intro i w occurs
        fin_cases i
        · have e := Option.some.inj occurs
          subst w
          exact chosenLab
        · have e := Option.some.inj occurs
          subst w
          exact send f.coord u fields.coord
        · have e := Option.some.inj occurs
          subst w
          exact send _ _ endVal
        · have e := Option.some.inj occurs
          subst w
          exact last
    · have zero : (andQuery q cond).eval t idx = 0 := by rw [test]; simp [h,mem]
      have blocked : ¬(p ∈ S.val ∧ (pairData c J).wire1 m p = a ∧ z ∈ S.val ∧
          ((pairData c J).catK1 m S).B u ≠
            (((pairData c J).catK1 m S).A*((pairData c J).catK1 m S).B*((pairData c J).catK1 m S).A) u) := mem
      simp only [firstSwitchTerm,dite_eq_left h,ite_eq_right blocked,TermQuery.Matches]
      change (andQuery q cond).eval t idx * (smallQuery 4).eval t idx = 0
      rw [zero,Nat.zero_mul]
  · simp only [firstSwitchTerm,dite_eq_right h,TermQuery.Matches]
    change (andQuery q cond).eval t idx * (smallQuery 4).eval t idx = 0
    rw [test]
    simp [h]



/-- Each active switched candidate belongs to the actual retirement
writer, including its receiver-specific label and target. -/
theorem firstSwitchTerm_mem_retWriter (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : ActiveY c J) (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p label : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m))) (aba : Bool)
    (term : List (Merge.Sym c)) (first : r = .w0Z ∨ r = .w1X)
    (even : Popout.oddBit ((pairData c J).k1_pos m) u = false)
    (emits : firstSwitchTerm c J r a m S p label u aba = some term) : term ∈ retWriter c J := by
  unfold firstSwitchTerm at emits
  dsimp only at emits
  split at emits
  · rename_i active
    split at emits
    · rename_i admitted
      obtain ⟨inside,source,labelInside,different⟩ := admitted
      have eq := Option.some.inj emits
      subst term
      let P := pairData c J
      let K := P.catK1 m S
      let d := recvOr c J (.retM r J a.val (mono1 c J m))
      let v := P.k1coord m S
      let partner := if aba then (K.A*K.B*K.A) u else K.B u
      let row := [P.labelLit1 m label,v u,v partner]
      have matchEdge : (u,partner) ∈ switchCoords (P.k1_pos m) S := by
        rw [switchCoords]
        apply List.mem_flatMap.mpr
        refine ⟨u,(evenCoords_mem (P.k1_pos m) u).2 even,?_⟩
        change (u,partner) ∈ (if K.B u = (K.A*K.B*K.A) u then [] else
          [(u,K.B u),(u,(K.A*K.B*K.A) u)])
        rw [ite_eq_right different]
        cases aba <;> simp [partner]
      have rowIn : row ∈ P.m1 m S := by
        apply (m1Terms_perm P m S).mem_iff.mp
        rw [m1Terms]
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨label,Finset.mem_toList.mpr labelInside,
          List.mem_map.mpr ⟨(u,partner),matchEdge,rfl⟩⟩
      have frameMem : row.map d ∈ m1AtRM c J r a := by
        rw [m1AtRM,sum]
        apply List.mem_flatten.mpr
        refine ⟨rename d (P.m1 m S),List.mem_map.mpr ?_,List.mem_map.mpr ⟨row,rowIn,rfl⟩⟩
        refine ⟨⟨m,S,p⟩,?_,rfl⟩
        simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨inside,source⟩
      let x : {x : Ret × ActiveY c J // retActive c J x.1 x.2 = true} := ⟨(r,a),active⟩
      have frame : retFrame c J x = m1AtRM c J r a := by
        rcases first with e|e <;> subst r <;> rfl
      rw [retWriter,sum]
      apply List.mem_flatten.mpr
      refine ⟨_,List.mem_map.mpr ⟨x,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,?_⟩
      rw [frame]
      apply List.mem_flatMap.mpr
      refine ⟨row.map d,frameMem,List.mem_map.mpr ⟨[.ret ⟨J,x⟩],by simp [lit],?_⟩⟩
      rfl
    · cases emits
  · cases emits

/-- The label occurrence and endpoint choice are the two low digits.
The first-stage base scheduler reads the remaining digits unchanged. -/
def switchSlotIndex (bound mono subset literal even label : ℕ) (aba : Bool) : ℕ :=
  (slotIndex bound mono subset literal even * (bound+1) + label)*2 + aba.toNat

def switchBaseSlot (bound : ℕ) (slot : Query) : Query :=
  .arithAt .div (.arithAt .div slot (smallQuery 2)) (smallQuery (bound+1))

def switchLabelOrdinal (bound : ℕ) (slot : Query) : Query :=
  .arithAt .mod (.arithAt .div slot (smallQuery 2)) (smallQuery (bound+1))

def switchPartner (slot : Query) : Query := .arithAt .mod slot (smallQuery 2)

theorem switchSlot_eval (bound mono subset literal even label : ℕ) (aba : Bool)
    (slot : Query) (t : Input) (idx : ℕ) (chosen : slot.eval t idx =
      switchSlotIndex bound mono subset literal even label aba) (fit : label < bound+1) :
    (switchBaseSlot bound slot).eval t idx = slotIndex bound mono subset literal even ∧
    (switchLabelOrdinal bound slot).eval t idx = label ∧ (switchPartner slot).eval t idx = aba.toNat := by
  have radix (q d r : ℕ) (hr : r < d) : (q*d+r)/d = q ∧ (q*d+r)%d = r := by
    rw [Nat.mul_comm q d,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < d),
      Nat.div_eq_of_lt hr,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    exact ⟨rfl,rfl⟩
  obtain ⟨quot,bit⟩ := radix (slotIndex bound mono subset literal even * (bound+1) + label)
    2 aba.toNat (by have h := Bool.toNat_le aba; omega)
  obtain ⟨base,labelOrd⟩ := radix (slotIndex bound mono subset literal even) (bound+1) label fit
  simp only [switchBaseSlot,switchLabelOrdinal,switchPartner,Query.eval,Arith.eval,smallQuery_eval,
    chosen,switchSlotIndex,quot,bit,base,labelOrd,and_self]

def scheduledSwitchQuery (bound degree : ℕ) (r : Ret) (pair slot : Query) : TermQuery :=
  let base := switchBaseSlot bound slot
  let f := scheduledFields bound degree pair base
  let label := switchLabelOrdinal bound slot
  firstSwitchQuery r f (maskCardQuery bound f.subset)
    (mergeLiteralQuery degree pair f.monomial label) (maskBitQuery bound f.subset label)
    (switchPartner slot)

theorem scheduledSwitchQuery_matches (bound degree : ℕ) (pair slot : Query) (r : Ret)
    (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p z : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m))) (aba : Bool)
    (t : Input) (idx : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (degreeFit : (pairData c J).k1 m ≤ bound) (even : Popout.oddBit ((pairData c J).k1_pos m) u = false)
    (chosen : slot.eval t idx = switchSlotIndex bound m.val.val (subsetName S) p.val (u.val/2) z.val aba) :
    (scheduledSwitchQuery bound degree r pair slot).Matches t idx (symbolicName (fun w => name w.val))
      (firstSwitchTerm c J r ((pairData c J).wire1 m p) m S p z u aba) := by
  have zFit := z.isLt.trans_le degreeFit
  obtain ⟨base,labelOrd,branch⟩ := switchSlot_eval _ _ _ _ _ _ aba slot t idx chosen (by omega)
  let f := scheduledFields bound degree pair (switchBaseSlot bound slot)
  let label := switchLabelOrdinal bound slot
  have fields := scheduledFields_matches bound degree pair (switchBaseSlot bound slot)
    c name cuts hd hro J m S p u t idx raw fits jVal degreeFit even base
  have labelVal := mergeLiteralQuery_firstSource_eval degree pair f.monomial label c name cuts
    hd hro J m z t idx raw fits jVal fields.monomial labelOrd
  exact firstSwitchQuery_matches c name injective cuts table J r ((pairData c J).wire1 m p)
    m S p z u aba t idx f _ _ _ _ raw fields
    (maskCardQuery_subset_eval bound f.subset t idx S degreeFit fields.subset) labelVal
    (maskBitQuery_subset_eval bound f.subset label t idx S z fields.subset labelOrd zFit.le) branch

def scheduledSwitchSerializer (bound degree : ℕ) (r : Ret) (pair slot : Query) : Transducer :=
  let q := scheduledSwitchQuery bound degree r pair slot
  termSerializer degree (termStride q) q

theorem scheduledSwitchSerializer_output (bound degree : ℕ) (pair slot : Query) (r : Ret)
    (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p z : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m))) (aba : Bool)
    (t : Input) (idx : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (degreeFit : (pairData c J).k1 m ≤ bound) (even : Popout.oddBit ((pairData c J).k1_pos m) u = false)
    (chosen : slot.eval t idx = switchSlotIndex bound m.val.val (subsetName S) p.val (u.val/2) z.val aba) :
    indexedOutput degree (scheduledSwitchSerializer bound degree r pair slot) t idx =
      Input.ofList (((firstSwitchTerm c J r ((pairData c J).wire1 m p) m S p z u aba).map
        (fun xs => putTerm (xs.map (symbolicName (fun w => name w.val))))).getD []) := by
  let q := scheduledSwitchQuery bound degree r pair slot
  let num : Merge.Sym c → ℕ := symbolicName (fun w => name w.val)
  let data := firstSwitchTerm c J r ((pairData c J).wire1 m p) m S p z u aba
  have result : q.Matches t idx num data :=
    scheduledSwitchQuery_matches bound degree pair slot r c name injective cuts hd hro table J m S
      p z u aba t idx raw fits jVal degreeFit even chosen
  have values : ∀ w ∈ data.getD [], num w < (termStride q).eval t idx := by
    intro w mem
    generalize data = d at mem result
    cases d with
    | none => simp at mem
    | some xs =>
      change w ∈ xs at mem
      obtain ⟨_,hi,_,fieldsOk⟩ := result
      obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
      let k : Fin 4 := ⟨i,((List.getElem?_eq_some_iff.mp h).1).trans_le hi⟩
      rw [← fieldsOk k w h]
      exact termStride_bound q t idx k
  exact termSerializer_output degree (termStride q) q t idx fits num data result
    (termStride_large q t idx) values

end DepthReduction.Uniform.TerminalMergeSchedule
