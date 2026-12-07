module

public import DepthReduction.Uniform.TerminalMergeExteriorClockList
public import DepthReduction.Uniform.TerminalMergeExtractionOrder

/-! # Exact serialization of the ordered frame interactions -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition ExtractionClifford
  TerminalInput TerminalMergeRecords TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule TerminalNameFlatten
  SerializedScan ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private def extractionHRow (k : ℕ) (wire : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 1))
    (indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k wire))

private theorem extractionHRow_output (k : ℕ) (wire : Query) (t : Input) (i : ℕ)
    (room : i < (t.length+2)^k) :
    indexedOutput k (extractionHRow k wire) t i = Input.ofList (putList putGate [.H (wire.eval t i)]) := by
  simp only [extractionHRow,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,putList,putGate,List.length_cons,List.length_nil,
    Nat.zero_add,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private def extractionCnotRow (k : ℕ) (control target : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 1))
    (indexedJoin k (indexedUnaryValue k (smallQuery 3))
      (indexedJoin k (indexedUnaryValue k control) (indexedUnaryValue k target)))

private theorem extractionCnotRow_output (k : ℕ) (control target : Query) (t : Input) (i : ℕ)
    (room : i < (t.length+2)^k) :
    indexedOutput k (extractionCnotRow k control target) t i =
      Input.ofList (putList putGate [.cnot (control.eval t i) (target.eval t i)]) := by
  simp only [extractionCnotRow,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,putList,putGate,List.length_cons,List.length_nil,
    Nat.zero_add,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

/-- A controlled X contributes one clock. A controlled Z uses the exact
native target-H/CNOT/target-H realization and contributes three clocks. -/
@[no_expose] def extractionAxisRows (k : ℕ) (x : Bool) (ctrl target : Query) : Transducer :=
  if x then extractionCnotRow k ctrl target else
    indexedJoin k (extractionHRow k target)
      (indexedJoin k (extractionCnotRow k ctrl target) (extractionHRow k target))

def extractionAxisClocks (x : Bool) (ctrl target : ℕ) : List (List GateCode) :=
  if x then [[.cnot ctrl target]] else [[.H target],[.cnot ctrl target],[.H target]]

theorem extractionAxisRows_output (k : ℕ) (x : Bool) (ctrl target : Query) (t : Input) (i : ℕ)
    (room : i < (t.length+2)^k) :
    indexedOutput k (extractionAxisRows k x ctrl target) t i =
      Input.ofList ((extractionAxisClocks x (ctrl.eval t i) (target.eval t i)).flatMap (putList putGate)) := by
  cases x <;> simp only [extractionAxisRows,extractionAxisClocks,Bool.false_eq_true,ite_false,ite_true]
  · simp [indexedJoin_output _ _ _ _ _ room,extractionCnotRow_output _ _ _ _ _ room,
      extractionHRow_output _ _ _ _ room,Input.append_ofList]
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      extractionCnotRow_output k ctrl target t i room

/-- A complete header for a list whose source-site segments can have
different lengths. No identity clocks are needed for missing interactions. -/
@[no_expose] def extractionClockList (count clocks : Query) (rows : Transducer) : Transducer :=
  (unaryStream (allocationSum count clocks)).append
    ((suffixSerializer (unary 0 1)).comp (indexedRecordList count rows))

theorem extractionClockList_output (count clocks : Query) (rows : Transducer) (t : Input)
    (payload : Fin (count.eval t 0) → List (List GateCode))
    (lengthExact : ∀ i, clocks.eval t i.val = (payload i).length)
    (rowExact : ∀ i, indexedOutput count.outputDegree rows t i.val =
      Input.ofList ((payload i).flatMap (putList putGate))) :
    (extractionClockList count clocks rows).output t =
      Input.ofList (putList (putList putGate) ((List.finRange (count.eval t 0)).flatMap payload)) := by
  let n := count.eval t 0
  let d := count.outputDegree
  have one (j : Fin n) : (indexedOutput d rows t j.val).toList = (payload j).flatMap (putList putGate) := by
    rw [rowExact j,Input.toList_ofList]
  have frame : (indexedRecordList count rows).output t =
      Input.ofList (putNat n ++ ((List.finRange n).flatMap payload).flatMap (putList putGate)) := by
    rw [indexedRecordList_output]
    apply congrArg (fun body => Input.ofList (putNat n ++ body))
    rw [List.flatMap_assoc,← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map]
    exact List.flatMap_congr (fun j _ => one j)
  have length : (allocationSum count clocks).eval t 0 = ((List.finRange n).flatMap payload).length := by
    rw [allocationSum_eval,← Fin.sum_univ_eq_sum_range,List.length_flatMap]
    change (∑ j : Fin n, clocks.eval t j.val) = ((List.finRange n).map fun j => (payload j).length).sum
    rw [← List.toFinset_finRange n,List.sum_toFinset _ (List.nodup_finRange _)]
    apply congrArg List.sum
    exact List.map_congr_left (fun j _ => lengthExact j)
  change ((unaryStream _).append ((suffixSerializer (unary 0 1)).comp
      (indexedRecordList count rows))).output t = _
  rw [Transducer.append_output,unaryStream_output,length,Transducer.comp_output,frame,stripUnary_output,
    Input.append_ofList]
  rfl

def numberedExtractionClocks {A R : Type} [DecidableEq A] [DecidableEq R] {n : ℕ}
    (e : A ⊕ R ≃ Fin n) (axes : List (Axis A R)) : List (List GateCode) :=
  axes.flatMap fun p => extractionAxisClocks p.x
    (e (.inr p.port)).val (e (.inl p.data)).val

theorem numberedExtractionClocks_encode {A R : Type} [DecidableEq A] [DecidableEq R] {n : ℕ}
    (e : A ⊕ R ≃ Fin n) (axes : List (Axis A R)) :
    numberedExtractionClocks e axes = (encode ((interactions axes).map (Layer.rename e.toEmbedding))).clocks := by
  unfold numberedExtractionClocks interactions
  induction axes with
  | nil => rfl
  | cons p tail ih =>
    simp only [List.flatMap_cons,Circuit.serial,List.map_append,CircuitCode.encode] at ih ⊢
    rw [← ih]
    cases p with
    | mk data record x =>
      cases x <;> rfl

theorem numberedExtractionClocks_decode {A R : Type} [DecidableEq A] [DecidableEq R] {n : ℕ}
    (e : A ⊕ R ≃ Fin n) (axes : List (Axis A R)) :
    (CircuitCode.mk n (numberedExtractionClocks e axes)).decode =
      some ((interactions axes).map (Layer.rename e.toEmbedding)) := by
  rw [numberedExtractionClocks_encode]
  exact decode_encode _

/-- Decode the exact per-site interaction bytes and identify the ordered
action with the manuscript interactions on every ambient ket. -/
theorem decodedExtractionSiteClocks_action (s : RoundState) (hd : IsHD s.chain) {n : ℕ}
    (e : Wl s.chain s.spectators.Wire ≃ Fin n) (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    ∃ p : Program (Fin n),
      (CircuitCode.mk n (numberedExtractionClocks e
        ((List.finRange _).flatMap (extractionSiteAxes s.chain s.spectators.Wire)))).decode = some p ∧
      run p (relabel e ψ) =
        relabel e (run (interactions (mergeAxes s.chain s.spectators.Wire).reverse) ψ) := by
  refine ⟨_,numberedExtractionClocks_decode e _,?_⟩
  rw [rename_run,extractionSiteAxes_action s.chain hd s.spectators.Wire ψ]

end

end DepthReduction.Uniform.TerminalMergeReceiver
