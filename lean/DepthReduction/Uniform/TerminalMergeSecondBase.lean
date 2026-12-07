module

public import DepthReduction.Uniform.TerminalMergeSecondSource
public import DepthReduction.Uniform.TerminalMergeSecondNames

/-! # Emit a second-stage base retirement term

This candidate covers the product of the two outer catalyst records in
one summand of `m2R`. The other terms contain at least one inner shift
and need the separate factor and subset scheduler. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalSeedSerialize CircuitCode TerminalNameFlatten ShorProductExtensionPacking

structure SecondCandidate where
  pair : Query
  target : Query
  monomial : Query
  subset : Query
  modulus : Query
  coord : Query
  occurrence : Query
  inSubset : Query

private def evenCoord (q : Query) : Query :=
  eqQuery (.arithAt .mod q (smallQuery 2)) (smallQuery 0)

private def secondBaseEnabled (r : Ret) (f : SecondCandidate) : Query :=
  andQuery (firstRetiredRouteQuery r f.pair f.target)
    (andQuery f.inSubset (andQuery (eqQuery f.occurrence f.target) (evenCoord f.coord)))

@[no_expose] def secondBaseQuery (r : Ret) (f : SecondCandidate) : TermQuery :=
  let tag := smallQuery (retTag r)
  let coord := secondCoordQuery f.pair tag f.target f.monomial f.subset
  let base : TermQuery := ⟨smallQuery 3, fun i =>
    if i.val = 0 then coord f.coord
    else if i.val = 1 then coord (bEndpointQuery f.modulus f.coord)
    else firstTargetQuery f.pair tag f.target⟩
  base.guard (secondBaseEnabled r f)

noncomputable def secondBaseTerm (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : ActiveY c J) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (p : Fin ((pairData c J).k2 m)) (u : ZMod (2^((pairData c J).k2 m))) :
    Option (List (Merge.Sym c)) :=
  if active : retActive c J r a = true then
    if p ∈ S.val ∧ (pairData c J).wire2 m p = a ∧ Popout.oddBit ((pairData c J).k2_pos m) u = false then
      let recv := recvOr c J (.ret r J a.val)
      let z := (pairData c J).k2coord m S
      some [recv (z u),recv (z (((pairData c J).catK2 m S).B u)),.ret ⟨J,⟨(r,a),active⟩⟩]
    else none
  else none

structure SecondCandidate.Matches (c : ActiveChain) (name : c.Name → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (p : Fin ((pairData c J).k2 m)) (u : ZMod (2^((pairData c J).k2 m)))
    (t : Input) (idx : ℕ) (f : SecondCandidate) : Prop where
  pair : f.pair.eval t idx = J.val
  target : f.target.eval t idx = name a.val.val
  monomial : f.monomial.eval t idx = m.val.val
  subset : f.subset.eval t idx = subsetName S
  modulus : f.modulus.eval t idx = 2^((pairData c J).k2 m)
  coord : f.coord.eval t idx = u.val
  occurrence : f.occurrence.eval t idx = name ((pairData c J).wire2 m p).val.val
  inSubset : f.inSubset.eval t idx = (decide (p ∈ S.val)).toNat

theorem secondBaseQuery_matches (c : ActiveChain) (name : c.Name → ℕ)
    (injective : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (p : Fin ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (idx : ℕ) (f : SecondCandidate)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (fields : f.Matches c name J a m S p u t idx) :
    (secondBaseQuery r f).Matches t idx (symbolicName (fun x => name x.val))
      (secondBaseTerm c J r a m S p u) := by
  let old : c.Register → ℕ := fun x => name x.val
  let matchOcc := p ∈ S.val ∧ (pairData c J).wire2 m p = a ∧
    Popout.oddBit ((pairData c J).k2_pos m) u = false
  have active := firstRetiredRouteQuery_eval c name injective cuts table J a r _ _ idx t raw
    fields.pair fields.target
  have eqTarget : (eqQuery f.occurrence f.target).eval t idx =
      (decide ((pairData c J).wire2 m p = a)).toNat := by
    simp only [eqQuery_eval,fields.occurrence,fields.target,injective.eq_iff,Subtype.ext_iff]
  have even : (evenCoord f.coord).eval t idx =
      (decide (Popout.oddBit ((pairData c J).k2_pos m) u = false)).toNat := by
    rw [evenCoord,eqQuery_eval,smallQuery_eval,Query.eval,Arith.eval,fields.coord,smallQuery_eval,oddBit_eq]
    have eq : u.val % 2 = 0 ↔ decide (u.val % 2 = 1) = false := by
      rw [decide_eq_false_iff_not]
      have h := Nat.mod_lt u.val (by decide : 0 < 2)
      omega
    simp only [eq]
  have kept : (secondBaseEnabled r f).eval t idx =
      (decide (retActive c J r a = true ∧ matchOcc)).toNat := by
    unfold secondBaseEnabled
    rw [andQuery_eval active (andQuery_eval fields.inSubset (andQuery_eval eqTarget even))]
    cases h : retActive c J r a <;>
      by_cases hp : p ∈ S.val <;>
      by_cases hm : (pairData c J).wire2 m p = a <;>
      by_cases he : Popout.oddBit ((pairData c J).k2_pos m) u = false <;>
      simp [matchOcc,h,hp,hm,he]
  have partner : (bEndpointQuery f.modulus f.coord).eval t idx = (((pairData c J).catK2 m S).B u).val := by
    rw [bEndpointQuery_eval,fields.modulus,fields.coord,catalystB_val]
  have send (v : Query) (x : ZMod (2^((pairData c J).k2 m))) (hv : v.eval t idx = x.val) :=
    secondCoordQuery_eval c old J r a m S x t idx f.pair (smallQuery (retTag r)) f.target f.monomial
      f.subset v fields.pair (smallQuery_eval _ _ _) fields.target fields.monomial fields.subset hv
  by_cases h : retActive c J r a = true
  · by_cases hit : matchOcc
    · have pass : (secondBaseEnabled r f).eval t idx = 1 := by rw [kept,decide_eq_true ⟨h,hit⟩]; rfl
      have last := firstTargetQuery_eval c old J r a h t idx f.pair (smallQuery (retTag r))
        f.target fields.pair (smallQuery_eval _ _ _) fields.target
      change p ∈ S.val ∧ (pairData c J).wire2 m p = a ∧
        Popout.oddBit ((pairData c J).k2_pos m) u = false at hit
      simp only [secondBaseTerm,dite_eq_left h,ite_eq_left hit,TermQuery.Matches]
      refine ⟨by simp,by simp,?_,?_⟩
      · change (secondBaseEnabled r f).eval t idx * (smallQuery 3).eval t idx = 3
        rw [pass,smallQuery_eval,Nat.one_mul]
      · intro i w occurs
        fin_cases i
        · have e := Option.some.inj occurs
          subst w
          exact send f.coord u fields.coord
        · have e := Option.some.inj occurs
          subst w
          exact send _ _ partner
        · have e := Option.some.inj occurs
          subst w
          exact last
        · simp at occurs
    · have zero : (secondBaseEnabled r f).eval t idx = 0 := by
        rw [kept,decide_eq_false (fun hh => hit hh.2)]
        rfl
      change ¬ (p ∈ S.val ∧ (pairData c J).wire2 m p = a ∧
        Popout.oddBit ((pairData c J).k2_pos m) u = false) at hit
      simp only [secondBaseTerm,dite_eq_left h,ite_eq_right hit,TermQuery.Matches]
      change (secondBaseEnabled r f).eval t idx * (smallQuery 3).eval t idx = 0
      rw [zero,Nat.zero_mul]
  · have zero : (secondBaseEnabled r f).eval t idx = 0 := by
      rw [kept,decide_eq_false (fun hh => h hh.1)]
      rfl
    simp only [secondBaseTerm,dite_eq_right h,TermQuery.Matches]
    change (secondBaseEnabled r f).eval t idx * (smallQuery 3).eval t idx = 0
    rw [zero,Nat.zero_mul]

/-- A selected second-stage base term occurs in the manuscript's actual
retirement writer for either second-stage retirement tag. -/
theorem secondBaseTerm_mem_retWriter (c : ActiveChain)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (p : Fin ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (term : List (Merge.Sym c))
    (second : r = .w1Z ∨ r = .w2X)
    (emits : secondBaseTerm c J r a m S p u = some term) :
    term ∈ retWriter c J := by
  unfold secondBaseTerm at emits
  split at emits
  · rename_i active
    split at emits
    · rename_i hit
      obtain ⟨inside,source,even⟩ := hit
      have termEq := Option.some.inj emits
      subst term
      let P := pairData c J
      let z := P.k2coord m S
      let d : Receiver c := .ret r J a.val
      let v := (P.catK2 m S).B u
      let l := recvOr c J d (z u)
      let q := recvOr c J d (z v)
      have raw : [l,q] ∈ m2R c J d m S := by
        rw [m2R,sum]
        apply List.mem_flatten.mpr
        have mem : u ∈ PairData.evens (P.k2_pos m) := by
          simpa only [PairData.evens,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] using even
        refine ⟨_,List.mem_map.mpr ⟨u,mem,rfl⟩,?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨[l],?_,List.mem_map.mpr ⟨[q],?_,rfl⟩⟩
        · exact List.mem_append_left _ (List.mem_append_left _ (by simp [lit,l,z,P]))
        · exact List.mem_append_left _ (List.mem_append_left _ (by simp [lit,q,z,v,P]))
      have frameMem : [l,q] ∈ m2AtR c J (fun _ => d) a := by
        rw [m2AtR,sum]
        apply List.mem_flatten.mpr
        refine ⟨m2R c J d m S,List.mem_map.mpr ⟨⟨m,S,p⟩,?_,rfl⟩,raw⟩
        simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨inside,source⟩
      let x : {x : Ret × ActiveY c J // retActive c J x.1 x.2 = true} := ⟨(r,a),active⟩
      have frame : retFrame c J x = m2AtR c J (fun _ => d) a := by
        rcases second with e|e <;> subst r <;> rfl
      rw [retWriter,sum]
      apply List.mem_flatten.mpr
      refine ⟨_,List.mem_map.mpr ⟨x,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,?_⟩
      rw [frame]
      apply List.mem_flatMap.mpr
      exact ⟨[l,q],frameMem,List.mem_map.mpr ⟨[.ret ⟨J,x⟩],by simp [lit],rfl⟩⟩
    · cases emits
  · cases emits

def secondBaseSerializer (degree : ℕ) (r : Ret) (f : SecondCandidate) : Transducer :=
  let q := secondBaseQuery r f
  termSerializer degree (termStride q) q

theorem secondBaseSerializer_output (degree : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (injective : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (p : Fin ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (idx : ℕ) (f : SecondCandidate)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (fields : f.Matches c name J a m S p u t idx)
    (fits : idx < (t.length+2)^degree) :
    indexedOutput degree (secondBaseSerializer degree r f) t idx =
      Input.ofList (((secondBaseTerm c J r a m S p u).map
        (fun xs => putTerm (xs.map (symbolicName (fun x => name x.val))))).getD []) := by
  let q := secondBaseQuery r f
  let data := secondBaseTerm c J r a m S p u
  let num : Merge.Sym c → ℕ := symbolicName (fun x => name x.val)
  have result : q.Matches t idx num data :=
    secondBaseQuery_matches c name injective cuts table J r a m S p u t idx f raw fields
  have values : ∀ w ∈ data.getD [], num w < (termStride q).eval t idx := by
    intro w mem
    rw [show data = secondBaseTerm c J r a m S p u from rfl] at mem result
    generalize e : secondBaseTerm c J r a m S p u = x at mem result
    cases x with
    | none => simp at mem
    | some xs =>
      change w ∈ xs at mem
      obtain ⟨_,hi,_,fieldsOk⟩ := result
      obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
      have atMost : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
      let k : Fin 4 := ⟨i,atMost.trans_le hi⟩
      rw [← fieldsOk k w h]
      exact termStride_bound q t idx k
  exact termSerializer_output degree (termStride q) q t idx fits num data result
    (termStride_large q t idx) values

def SecondCandidate.readOccurrence (degree : ℕ) (p : Query) (f : SecondCandidate) : SecondCandidate :=
  { f with occurrence := secondMergeLiteralQuery degree f.pair f.monomial p }

theorem secondSourceBaseSerializer_output (degree : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (injective : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (p : Fin ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (idx : ℕ) (f : SecondCandidate) (litIdx : Query)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree)
    (pairVal : f.pair.eval t idx = J.val) (targetVal : f.target.eval t idx = name a.val.val)
    (monoVal : f.monomial.eval t idx = m.val.val) (subsetVal : f.subset.eval t idx = subsetName S)
    (modulusVal : f.modulus.eval t idx = 2^((pairData c J).k2 m))
    (coordVal : f.coord.eval t idx = u.val) (litVal : litIdx.eval t idx = p.val)
    (member : f.inSubset.eval t idx = (decide (p ∈ S.val)).toNat) :
    indexedOutput degree (secondBaseSerializer degree r (f.readOccurrence degree litIdx)) t idx =
      Input.ofList (((secondBaseTerm c J r a m S p u).map
        (fun xs => putTerm (xs.map (symbolicName (fun x => name x.val))))).getD []) := by
  exact secondBaseSerializer_output degree c name injective cuts table J r a m S p u t idx _ raw
    ⟨pairVal,targetVal,monoVal,subsetVal,modulusVal,coordVal,
      secondMergeLiteralQuery_source degree _ _ _ c name cuts hd hro J m p t idx raw fits pairVal monoVal litVal,
      member⟩ fits

end DepthReduction.Uniform.TerminalMergeBanks
