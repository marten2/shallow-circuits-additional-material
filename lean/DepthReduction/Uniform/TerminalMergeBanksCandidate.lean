module

public import DepthReduction.Uniform.TerminalMergeBanksRouting
public import DepthReduction.Uniform.TerminalSeedSerializeRecord

/-! # Serialize one first-stage retirement candidate

The raw tape supplies the retirement flag. The requested coordinates
are bounded numerical queries. Inactive writes and unmatched source
literal occurrences emit no terms.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalSeedSerialize TerminalSerializedChain CircuitCode ShorProductCoefficientStream
  TerminalNameFlatten ShorProductExtensionPacking

structure FirstCandidate where
  pair : Query
  target : Query
  monomial : Query
  subset : Query
  modulus : Query
  coord : Query
  occurrence : Query
  inSubset : Query

def firstBaseQuery (r : Ret) (f : FirstCandidate) : TermQuery :=
  let tag := smallQuery (retTag r)
  let coord := firstCoordQuery f.pair tag f.target f.monomial f.subset
  let base : TermQuery := ⟨smallQuery 3, fun i =>
    if i.val = 0 then coord f.coord
    else if i.val = 1 then coord (bEndpointQuery f.modulus f.coord)
    else firstTargetQuery f.pair tag f.target⟩
  base.guard <| andQuery (firstRetiredRouteQuery r f.pair f.target)
    (andQuery f.inSubset (eqQuery f.occurrence f.target))

noncomputable def firstBaseTerm (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : ActiveY c J) (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m))) :
    Option (List (Merge.Sym c)) :=
  if active : retActive c J r a = true then
    if p ∈ S.val ∧ (pairData c J).wire1 m p = a then
      let recv := recvOr c J (.retM r J a.val (mono1 c J m))
      let z := (pairData c J).k1coord m S
      some [recv (z u),recv (z (((pairData c J).catK1 m S).B u)),.ret ⟨J,⟨(r,a),active⟩⟩]
    else none
  else none

structure FirstCandidate.Matches (c : ActiveChain) (name : c.Name → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m)))
    (t : Input) (idx : ℕ) (f : FirstCandidate) : Prop where
  pair : f.pair.eval t idx = J.val
  target : f.target.eval t idx = name a.val.val
  monomial : f.monomial.eval t idx = m.val.val
  subset : f.subset.eval t idx = subsetName S
  modulus : f.modulus.eval t idx = 2^((pairData c J).k1 m)
  coord : f.coord.eval t idx = u.val
  occurrence : f.occurrence.eval t idx = name ((pairData c J).wire1 m p).val.val
  inSubset : f.inSubset.eval t idx = (decide (p ∈ S.val)).toNat

theorem firstBaseQuery_matches (c : ActiveChain) (name : c.Name → ℕ)
    (injective : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m)) (p : Fin ((pairData c J).k1 m))
    (u : ZMod (2^((pairData c J).k1 m))) (t : Input) (idx : ℕ) (f : FirstCandidate)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (fields : f.Matches c name J a m S p u t idx) :
    (firstBaseQuery r f).Matches t idx (symbolicName (fun x => name x.val))
      (firstBaseTerm c J r a m S p u) := by
  let old : c.Register → ℕ := fun x => name x.val
  let q := firstRetiredRouteQuery r f.pair f.target
  let should := andQuery f.inSubset (eqQuery f.occurrence f.target)
  have active : q.eval t idx = (retActive c J r a).toNat :=
    firstRetiredRouteQuery_eval c name injective cuts table J a r _ _ idx t raw fields.pair fields.target
  have same : (eqQuery f.occurrence f.target).eval t idx =
      (decide ((pairData c J).wire1 m p = a)).toNat := by
    simp only [eqQuery_eval,fields.occurrence,fields.target,injective.eq_iff,Subtype.ext_iff]
  have keep := andQuery_eval active (andQuery_eval fields.inSubset same)
  have partner : (bEndpointQuery f.modulus f.coord).eval t idx = (((pairData c J).catK1 m S).B u).val := by
    rw [bEndpointQuery_eval,fields.modulus,fields.coord,catalystB_val]
  have send (v : Query) (x : ZMod (2^((pairData c J).k1 m))) (hv : v.eval t idx = x.val) :=
    firstCoordQuery_eval c old J r a m S x t idx f.pair (smallQuery (retTag r)) f.target f.monomial
      f.subset v fields.pair (smallQuery_eval _ _ _) fields.target fields.monomial fields.subset hv
  by_cases h : retActive c J r a = true
  · by_cases mem : p ∈ S.val ∧ (pairData c J).wire1 m p = a
    · obtain ⟨hp,ha⟩ := mem
      have kept : (andQuery q should).eval t idx = 1 := by simpa [q,should,h,hp,ha] using keep
      have last := firstTargetQuery_eval c old J r a h t idx f.pair (smallQuery (retTag r))
        f.target fields.pair (smallQuery_eval _ _ _) fields.target
      have selected : p ∈ S.val ∧ (pairData c J).wire1 m p = a := ⟨hp,ha⟩
      simp only [firstBaseTerm,dite_eq_left h,ite_eq_left selected,TermQuery.Matches]
      refine ⟨by simp,by simp,?_,?_⟩
      · change (andQuery q should).eval t idx * (smallQuery 3).eval t idx = 3
        rw [kept,smallQuery_eval,Nat.one_mul]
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
    · have zero : (andQuery q should).eval t idx = 0 := by
        by_cases pIn : p ∈ S.val
        · have ne : (pairData c J).wire1 m p ≠ a := fun e => mem ⟨pIn,e⟩
          simpa [q,should,h,pIn,ne] using keep
        · simpa [q,should,h,pIn] using keep
      simp only [firstBaseTerm,dite_eq_left h,ite_eq_right mem,TermQuery.Matches]
      change (andQuery q should).eval t idx * (smallQuery 3).eval t idx = 0
      rw [zero,Nat.zero_mul]
  · have h' : retActive c J r a = false := Bool.eq_false_of_not_eq_true h
    have zero : (andQuery q should).eval t idx = 0 := by simpa [q,should,h'] using keep
    simp only [firstBaseTerm,dite_eq_right h,TermQuery.Matches]
    change (andQuery q should).eval t idx * (smallQuery 3).eval t idx = 0
    rw [zero,Nat.zero_mul]



/-- Every admitted base candidate is a term of the actual retired writer
for its first-stage component. This is an occurrence statement. -/
theorem firstBaseTerm_mem_retWriter (c : ActiveChain)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m)) (p : Fin ((pairData c J).k1 m))
    (u : ZMod (2^((pairData c J).k1 m))) (term : List (Merge.Sym c))
    (first : r = .w0Z ∨ r = .w1X) (even : Popout.oddBit ((pairData c J).k1_pos m) u = false)
    (emits : firstBaseTerm c J r a m S p u = some term) :
    term ∈ retWriter c J := by
  unfold firstBaseTerm at emits
  split at emits
  · rename_i active
    split at emits
    · rename_i hp
      obtain ⟨inside,source⟩ := hp
      have termEq := Option.some.inj emits
      subst term
      let P := pairData c J
      let v := P.k1coord m S
      let d := recvOr c J (.retM r J a.val (mono1 c J m))
      let pairTerm := [v u,v ((P.catK1 m S).B u)]
      have pairMem : pairTerm ∈ P.m1 m S := by
        apply (m1Terms_perm P m S).mem_iff.mp
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨(u,(P.catK1 m S).B u),
          List.mem_map.mpr ⟨u,(evenCoords_mem (P.k1_pos m) u).2 even,rfl⟩,rfl⟩
      have frameMem : pairTerm.map d ∈ m1AtRM c J r a := by
        rw [m1AtRM,sum]
        apply List.mem_flatten.mpr
        refine ⟨rename d (P.m1 m S), List.mem_map.mpr ?_, List.mem_map.mpr ⟨pairTerm,pairMem,rfl⟩⟩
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
      refine ⟨pairTerm.map d,frameMem,List.mem_map.mpr ⟨[.ret ⟨J,x⟩],by simp [lit],?_⟩⟩
      rfl
    · cases emits
  · cases emits

def termStride (q : TermQuery) : Query :=
  .arithAt .add (smallQuery 5) (.arithAt .add (q.literal 0)
    (.arithAt .add (q.literal 1) (.arithAt .add (q.literal 2) (q.literal 3))))

theorem termStride_large (q : TermQuery) (t : Input) (idx : ℕ) :
    4 < (termStride q).eval t idx := by
  simp only [termStride,Query.eval,Arith.eval,smallQuery_eval]
  omega

theorem termStride_bound (q : TermQuery) (t : Input) (idx : ℕ) (i : Fin 4) :
    (q.literal i).eval t idx < (termStride q).eval t idx := by
  simp only [termStride,Query.eval,Arith.eval,smallQuery_eval]
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases casesI with rfl|rfl|rfl|rfl <;> omega

def firstBaseSerializer (degree : ℕ) (r : Ret) (f : FirstCandidate) : Transducer :=
  let q := firstBaseQuery r f
  termSerializer degree (termStride q) q

theorem firstBaseSerializer_output (degree : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (injective : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m)) (p : Fin ((pairData c J).k1 m))
    (u : ZMod (2^((pairData c J).k1 m))) (t : Input) (idx : ℕ) (f : FirstCandidate)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (fields : f.Matches c name J a m S p u t idx)
    (fits : idx < (t.length+2)^degree) :
    indexedOutput degree (firstBaseSerializer degree r f) t idx =
      Input.ofList (((firstBaseTerm c J r a m S p u).map
        (fun xs => putTerm (xs.map (symbolicName (fun x => name x.val))))).getD []) := by
  let q := firstBaseQuery r f
  let data := firstBaseTerm c J r a m S p u
  let num : Merge.Sym c → ℕ := symbolicName (fun x => name x.val)
  have result : q.Matches t idx num data :=
    firstBaseQuery_matches c name injective cuts table J r a m S p u t idx f raw fields
  have values : ∀ w ∈ data.getD [], num w < (termStride q).eval t idx := by
    intro w mem
    rw [show data = firstBaseTerm c J r a m S p u from rfl] at mem result
    generalize e : firstBaseTerm c J r a m S p u = x at mem result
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

theorem firstBaseSerializer_workspace (degree : ℕ) (r : Ret) (f : FirstCandidate) :
    ∃ C : ℕ, ∀ n, (firstBaseSerializer degree r f).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(firstBaseSerializer degree r f).workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMergeBanks
