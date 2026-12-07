module

public import DepthReduction.Uniform.TerminalMergeRecordEmit

/-! # The retired-frame fields of a merge record -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeRecords

open CircuitCode Manuscript SerializedSeedNames TerminalSerializedChain

def retiredFieldQuery : Merge.Ret → Query
  | .w0Z => atPairRow true false 0
  | .w1X | .w1Z => andQuery (notQuery (atPairRow true false 0)) (atPairRow true false 1)
  | .w2X => andQuery (andQuery (notQuery (atPairRow true false 0)) (notQuery (atPairRow true false 1)))
      (notQuery (atPairRow false false 2))

theorem retiredFieldQuery_encoded (c : ActiveChain) (name : c.Name → ℕ)
    (injective : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (j : Fin (nPairs c)) (a : Merge.ActiveY c j.val) (r : Merge.Ret) :
    let input := mergeTape cuts (encodedBanks c name)
    (retiredFieldQuery r).eval input (mergePosition input j.val (name a.val.val)) =
      (Merge.retActive c j.val r a).toNat := by
  let banks := encodedBanks c name
  let input := mergeTape cuts banks
  let pos := mergePosition input j.val (name a.val.val)
  have bound := encodedPairIndex_fits c name cuts j
  have wire := encodedName_fits c name cuts a.val
  have cut (d : ℕ) (h : d ≤ 2) :
      (atPairRow true false d).eval input pos = (c.cut (2*j.val+d) a.val.val).toNat := by
    have value := atPairRow_eval cuts banks true false d j.val (name a.val.val) bound wire h
    simpa only [pairRowIndex,Bool.false_eq_true,ite_false,ite_true,table (2*j.val+d) a.val] using value
  have cut₀ : (atPairRow true false 0).eval input pos = (c.cut (2*j.val) a.val.val).toNat := by
    simpa only [Nat.add_zero] using cut 0 (by decide)
  have cut₁ := cut 1 (by decide)
  have use : (atPairRow false false 2).eval input pos = (uses c (2*j.val+2) a.val.val).toNat := by
    have v := atPairRow_eval cuts banks false false 2 j.val (name a.val.val) bound wire (by decide)
    simpa only [pairRowIndex,Bool.false_eq_true,ite_false,banks,rawUse_encoded c name injective] using v
  have one := andQuery_eval (notQuery_eval cut₀) cut₁
  have two := andQuery_eval (andQuery_eval (notQuery_eval cut₀) (notQuery_eval cut₁)) (notQuery_eval use)
  change (retiredFieldQuery r).eval input pos = _
  rcases Bool.eq_false_or_eq_true (c.cut (2*j.val) a.val.val) with h₀ | h₀ <;>
    rcases Bool.eq_false_or_eq_true (c.cut (2*j.val+1) a.val.val) with h₁ | h₁ <;>
    cases r <;> simp [retiredFieldQuery,cut₀,one,two,Merge.retActive,Merge.ySide,h₀,h₁]

def retiredRecordQuery : Query :=
  .arithAt .add (retiredFieldQuery .w0Z) (.arithAt .add (scaledQuery 2 (retiredFieldQuery .w1X))
    (.arithAt .add (scaledQuery 4 (retiredFieldQuery .w1Z)) (scaledQuery 8 (retiredFieldQuery .w2X))))

def retiredRecordValue (c : ActiveChain) (j : ℕ) (a : Merge.ActiveY c j) : ℕ :=
  (Merge.retActive c j .w0Z a).toNat +
  (2*(Merge.retActive c j .w1X a).toNat +
  (4*(Merge.retActive c j .w1Z a).toNat + 8*(Merge.retActive c j .w2X a).toNat))

theorem retiredRecordQuery_encoded (c : ActiveChain) (name : c.Name → ℕ)
    (injective : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (j : Fin (nPairs c)) (a : Merge.ActiveY c j.val) :
    let input := mergeTape cuts (encodedBanks c name)
    retiredRecordQuery.eval input (mergePosition input j.val (name a.val.val)) =
      retiredRecordValue c j.val a := by
  simp only [retiredRecordQuery,scaledQuery, Query.eval, Arith.eval, numeral_eval, retiredRecordValue,
    retiredFieldQuery_encoded c name injective cuts table j a]

/-- Four bits for W₀'s retired Z, W₁'s two retired components, and W₂'s
retiring X. The input is the same raw requested pair-wire tape. -/
def retiredRecordSerializer : Transducer :=
  unaryStream (.reindex (.pullback retiredRecordQuery recordTail.lengthQuery recordTail.bitQuery) requestQuery)

theorem retiredRecordSerializer_relayed {n : ℕ} (S : Source n)
    (j : Fin (nPairs (relayChain S))) (a : Merge.ActiveY (relayChain S) j.val) :
    let c := relayChain S
    retiredRecordSerializer.output (pairRecordInput (encodedCuts c wireName)
      (encodedBanks c wireName) j.val (wireName a.val.val)) =
      Input.ofList (putNat (retiredRecordValue c j.val a)) := by
  let c := relayChain S
  let cuts := encodedCuts c wireName
  let banks := encodedBanks c wireName
  have fitIndex : j.val ≤ (mergeTape cuts banks).length := encodedPairIndex_fits c wireName cuts j
  have fitName : wireName a.val.val < (mergeTape cuts banks).length+1 := encodedName_fits c wireName cuts a.val
  change retiredRecordSerializer.output (pairRecordInput cuts banks j.val (wireName a.val.val)) = _
  rw [retiredRecordSerializer,unaryStream_output]
  change Input.ofList (putNat (retiredRecordQuery.eval
    (recordTail.output (pairRecordInput cuts banks j.val (wireName a.val.val)))
    (requestQuery.eval (pairRecordInput cuts banks j.val (wireName a.val.val)) 0))) = _
  rw [recordTail_output,requestQuery_eval cuts banks j.val (wireName a.val.val) fitIndex fitName,
    retiredRecordQuery_encoded c wireName wireName_injective cuts
      (encodedCuts_valid c wireName wireName_injective (relayChain_isHD S)) j a]

theorem retiredRecordSerializer_workspace :
    ∃ C : ℕ, ∀ size, retiredRecordSerializer.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,retiredRecordSerializer.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMergeRecords
