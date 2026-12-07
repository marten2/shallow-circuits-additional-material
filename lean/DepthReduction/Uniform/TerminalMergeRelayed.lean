module

public import DepthReduction.Uniform.TerminalMergePairRecord
public import DepthReduction.Uniform.SerializedSeedNames
public import DepthReduction.Manuscript.MergeChain

/-! # Relayed-source semantics of the serialized merge fields

The numeric name map is injective. Repeated bank occurrences and
repeated cut entries therefore agree with the manuscript's Boolean
tests. The verified field values are the real merge routing predicates.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeRecords

open CircuitCode Manuscript TerminalNameFlatten Paper.Composition SerializedSeedNames

def encodedBanks (c : ActiveChain) (name : c.Name → ℕ) : NamedBanks :=
  c.banks.map (List.map (List.map name))

/-- A supplied named cut table may repeat a name. Only its membership
predicate on active input wires matters. -/
def CutTable (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) : Prop :=
  ∀ i (a : c.Register), rawCut cuts i (name a.val) = c.cut i a.val

def encodedCuts (c : ActiveChain) (name : c.Name → ℕ) : List (List ℕ) :=
  (List.range (c.banks.length+1)).map fun i =>
    ((c.banks.flatMap List.flatten).filter (c.cut i)).map name

theorem usesTerm_eq_contains (name : ℕ) (term : List ℕ) :
    usesTerm name term = term.contains name := by
  apply Bool.eq_iff_iff.mpr
  simp [usesTerm,List.any_eq_true]

theorem usesTerm_encoded {A : Type} [DecidableEq A] (name : A → ℕ) (injective : Function.Injective name)
    (a : A) (term : List A) : usesTerm (name a) (term.map name) = term.contains a := by
  apply Bool.eq_iff_iff.mpr
  simp [usesTerm,List.any_eq_true,injective.eq_iff]

theorem rawUse_encoded (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name)
    (i : ℕ) (a : c.Name) : rawUse (encodedBanks c name) i (name a) = uses c i a := by
  unfold rawUse encodedBanks uses bankAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases h : c.banks[i]? with
  | none => simp [usesBank]
  | some bank => simp [usesBank,usesTerm_encoded name injective,Function.comp_def]

theorem encodedCuts_valid (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name)
    (hd : IsHD c) : CutTable c name (encodedCuts c name) := by
  intro i a
  have aIn : a.val ∈ c.banks.flatMap List.flatten := by
    simpa only [ActiveChain.wires,List.mem_toFinset] using a.property
  unfold rawCut encodedCuts
  rw [List.getElem?_map]
  by_cases hi : i < c.banks.length+1
  · have index : i < (List.range (c.banks.length+1)).length := by simpa using hi
    rw [List.getElem?_eq_getElem index, List.getElem_range]
    apply Bool.eq_iff_iff.mpr
    simp [usesTerm,List.any_eq_true,injective.eq_iff]
    constructor
    · rintro ⟨_,_,_,_,_,good⟩
      exact good
    · intro good
      obtain ⟨b,hb,bw⟩ := List.mem_flatMap.mp aIn
      obtain ⟨t,ht,member⟩ := List.mem_flatten.mp bw
      exact ⟨b,hb,t,ht,member,good⟩
  · have outside : (List.range (c.banks.length+1))[i]? = none :=
      List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)
    have zero : c.cut i a.val = false := by
      cases h : c.cut i a.val
      · rfl
      · have r := (hd.inRange a.val i h).2
        omega
    simp [outside,usesTerm,zero]

theorem payloadNameBound (xs : List ℕ) {a : ℕ} (h : a ∈ xs) :
    a+1 ≤ (literalFields xs).length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · simp [literalFields,putNat]
    · have b := ih tail
      simp only [literalFields,List.flatMap_cons,List.length_append]
      exact b.trans (Nat.le_add_left ..)

theorem encodedName_fits (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (a : c.Register) : name a.val < (mergeTape cuts (encodedBanks c name)).length+1 := by
  obtain ⟨b,bmem,t,tmem,here⟩ : ∃ b ∈ c.banks, ∃ t ∈ b, a.val ∈ t := by
    simpa only [ActiveChain.wires,List.mem_toFinset,List.mem_flatMap,List.mem_flatten] using a.property
  have inside : name a.val ∈ flatNames (cuts::encodedBanks c name) := by
    apply List.mem_flatMap.mpr
    refine ⟨b.map (List.map name), ?_,List.mem_flatten.mpr ⟨t.map name,?_,List.mem_map_of_mem here⟩⟩
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem bmem)
    · exact List.mem_map_of_mem tmem
  have literal := payloadNameBound _ inside
  have bound := nested_payload_bound (cuts::encodedBanks c name)
  have fit : name a.val+1 ≤ (mergeTape cuts (encodedBanks c name)).length := literal.trans bound
  omega

theorem encodedPairIndex_fits (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (j : Fin (nPairs c)) :
    j.val ≤ (mergeTape cuts (encodedBanks c name)).length := by
  have enough : c.banks.length+1 ≤ (mergeTape cuts (encodedBanks c name)).length := by
    simp [mergeTape,nestedNameTape,encodedBanks,Input.ofList,putList,putNat]
  have jlt : j.val < (c.banks.length+1)/2 := j.isLt
  omega

def routeTag : Route → ℕ
  | .rightOnly => 0
  | .leftOnly => 1
  | .both => 2

theorem rawRouteCode_encoded (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name)
    (j : ℕ) (a : c.Name) : rawRouteCode (encodedBanks c name) j (name a) = routeTag (route c j a) := by
  simp only [rawRouteCode,rawUse_encoded c name injective,route]
  cases uses c (2*j+1) a <;> cases uses c (2*j+2) a <;> rfl

theorem pairRecord_encoded (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (j : Fin (nPairs c)) (a : c.Register) :
    let input := mergeTape cuts (encodedBanks c name)
    pairRecordQuery.eval input (mergePosition input j.val (name a.val)) =
      encodePairRecord (Merge.inPair c j.val a.val) (isTwoSided c j.val a.val)
        (ownedBy c j.val a.val) (routeTag (route c j.val a.val)) := by
  dsimp only
  rw [pairRecordQuery_eval _ _ _ _ (encodedPairIndex_fits c name cuts j) (encodedName_fits c name cuts a)]
  have selected (i : ℕ) : rawCut cuts i (name a.val) = c.cut i a.val := table i a
  simp only [rawInPair,rawTwoSided,rawOwnedBy,selected,rawUse_encoded c name injective,
    rawRouteCode_encoded c name injective,Merge.inPair,isTwoSided,ownedBy]

/-- The raw merge probes use the actual relayed names and cuts. This
specialization has no promise about a precomputed route table. -/
theorem pairRecord_relayed {n : ℕ} (S : Source n)
    (j : Fin (nPairs (relayChain S))) (a : (relayChain S).Register) :
    let c := relayChain S
    let input := mergeTape (encodedCuts c wireName) (encodedBanks c wireName)
    pairRecordQuery.eval input (mergePosition input j.val (wireName a.val)) =
      encodePairRecord (Merge.inPair c j.val a.val) (isTwoSided c j.val a.val)
        (ownedBy c j.val a.val) (routeTag (route c j.val a.val)) :=
  pairRecord_encoded (relayChain S) wireName wireName_injective _
    (encodedCuts_valid _ _ wireName_injective (relayChain_isHD S)) j a

end DepthReduction.Uniform.TerminalMergeRecords
