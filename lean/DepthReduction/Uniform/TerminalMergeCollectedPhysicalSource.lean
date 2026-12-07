module

public import DepthReduction.Uniform.TerminalMergeCollectedPhysical
public import DepthReduction.Uniform.TerminalMergePaddedPrefix
public import DepthReduction.Uniform.TerminalMergeOriginCut

/-! # Source queries for a numbered collected entry -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalOrdinaryElimination TerminalNameRank TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  PairingQueries SerializedCircuitRoute

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

/-- Fixed-index composition is used here. The runtime-index endpoint
uses the separately checked padded queries to read local fields. -/
@[no_expose] def ordinaryNumberedRoundQuery (q : Query) (i : ℕ) : Query :=
  .reindex (queryThrough q (compactRoundEmitter ordinaryBodyOperand i)) (smallQuery 0)

theorem ordinaryNumberedRoundQuery_eval (q : Query) (i : ℕ) (root : Input) (j : ℕ) :
    (ordinaryNumberedRoundQuery q i).eval root j = q.eval (operandTapeAt root i) 0 := by
  change q.eval (operandTapeAt root i) ((smallQuery 0).eval root j) = _
  rw [smallQuery_eval]

@[no_expose] def numberedPrefixSum (value : ℕ → Query) : ℕ → Query
  | 0 => smallQuery 0
  | r+1 => .addLengths (numberedPrefixSum value r) (value r)

theorem numberedPrefixSum_eval (value : ℕ → Query) (root : Input) (j r : ℕ) :
    (numberedPrefixSum value r).eval root j = ∑ i ∈ Finset.range r, (value i).eval root 0 := by
  induction r generalizing j with
  | zero => rw [numberedPrefixSum,smallQuery_eval]; simp
  | succ r ih =>
    rw [numberedPrefixSum.eq_2]
    change (numberedPrefixSum value r).eval root 0 + (value r).eval root 0 = _
    rw [ih,Finset.sum_range_succ]

abbrev copyWidthField := eliminationCopyCount (rawFirstMergeSuccessor 12)

@[no_expose] def numberedOriginWidths (q : Query) (r : ℕ) : Query :=
  numberedPrefixSum (ordinaryNumberedRoundQuery q) r

theorem numberedOriginWidths_eval (q : Query) (r : ℕ) (root : Input) (j : ℕ) :
    (numberedOriginWidths q r).eval root j = ∑ i ∈ Finset.range r, q.eval (operandTapeAt root i) 0 := by
  rw [numberedOriginWidths,numberedPrefixSum_eval]
  exact Finset.sum_congr rfl fun _ _ => ordinaryNumberedRoundQuery_eval ..

@[no_expose] def numberedSourceWidth : Query := .reindex logicalWidthQuery (smallQuery 0)

@[no_expose] def ordinaryPermanentStart (k : ℕ) : Query :=
  .addLengths numberedSourceWidth (numberedOriginWidths PreparationWidthField.declared.query k)

@[no_expose] def ordinaryStagedWidth (k : ℕ) : Query :=
  .addLengths (ordinaryPermanentStart k) (numberedOriginWidths PreparationWidthField.fresh.query k)

@[no_expose] def ordinarySeedWidthQuery : Query := ordinaryNumberedRoundQuery exteriorOldCount 0

@[no_expose] def ordinaryDenseWidthQuery (k : ℕ) : Query :=
  .addLengths (ordinaryStagedWidth k) (.addLengths ordinarySeedWidthQuery (numberedOriginWidths copyWidthField k))

@[no_expose] def ordinaryPermanentOffset (k i : ℕ) : Query :=
  .addLengths (ordinaryPermanentStart k) (numberedOriginWidths PreparationWidthField.fresh.query i)

@[no_expose] def ordinaryCopyOffset (k i : ℕ) : Query :=
  .addLengths (.addLengths (ordinaryStagedWidth k) ordinarySeedWidthQuery) (numberedOriginWidths copyWidthField i)

theorem ordinaryNumberedSourceWidth_eval {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    numberedSourceWidth.eval (Input.ofList (encode p).bits) i = n := by
  change logicalWidthQuery.eval (Input.ofList (encode p).bits) ((smallQuery 0).eval _ i) = _
  rw [smallQuery_eval]
  exact readFirstUnary _ _

theorem ordinarySeedWidthQuery_eval {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : ℕ) :
    ordinarySeedWidthQuery.eval (Input.ofList (encode p).bits) i = ordinaryActiveSeedWidth p := by
  rw [ordinarySeedWidthQuery,ordinaryNumberedRoundQuery_eval]
  exact ordinaryBodyOperand_width p ord

theorem ordinaryNumberedOriginWidths_eval {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (f : PreparationWidthField) (r i : ℕ) :
    (numberedOriginWidths f.query r).eval (Input.ofList (encode p).bits) i =
      ∑ j : Fin r, f.width (ordinaryPreparationSet p ord r j) := by
  rw [numberedOriginWidths_eval,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => f.eval_operand p ord j

theorem ordinaryDenseWidthQuery_eval {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k i : ℕ) :
    (ordinaryDenseWidthQuery k).eval (Input.ofList (encode p).bits) i = ordinaryCollectedDenseWidth p ord k := by
  simp only [ordinaryDenseWidthQuery,ordinaryStagedWidth,ordinaryPermanentStart,Query.eval]
  rw [ordinaryNumberedSourceWidth_eval,ordinaryNumberedOriginWidths_eval p ord,
    ordinaryNumberedOriginWidths_eval p ord,ordinarySeedWidthQuery_eval p ord,
    numberedOriginWidths_eval,← Fin.sum_univ_eq_sum_range]
  rfl

theorem ordinaryPermanentOffset_eval {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) (cursor : ℕ) :
    let ops := ordinaryPreparationSet p ord k
    (ordinaryPermanentOffset k i.val).eval (Input.ofList (encode p).bits) cursor =
      n + (∑ j, (ops j).decoded.width) + (∑ j : Fin i.val, (ops (Fin.castLE i.isLt.le j)).freshWidth) := by
  intro ops
  simp only [ordinaryPermanentOffset,ordinaryPermanentStart,Query.eval]
  rw [ordinaryNumberedSourceWidth_eval,ordinaryNumberedOriginWidths_eval p ord,
    ordinaryNumberedOriginWidths_eval p ord]
  rfl

theorem ordinaryCopyOffset_eval {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k i cursor : ℕ) :
    (ordinaryCopyOffset k i).eval (Input.ofList (encode p).bits) cursor =
      routedPreparationWidth (ordinaryPreparationSet p ord k) n + ordinaryActiveSeedWidth p +
      ∑ j : Fin i, ordinaryOriginCopyWidth p j.val := by
  simp only [ordinaryCopyOffset,ordinaryStagedWidth,ordinaryPermanentStart,Query.eval]
  rw [ordinaryNumberedSourceWidth_eval,ordinaryNumberedOriginWidths_eval p ord,
    ordinaryNumberedOriginWidths_eval p ord,ordinarySeedWidthQuery_eval p ord,
    numberedOriginWidths_eval,← Fin.sum_univ_eq_sum_range]
  rfl

@[no_expose] def ordinaryLocalEntryEmitter (i : ℕ) : Transducer :=
  (rawPhysicalExteriorCode false 12 exteriorOldCount).comp (compactRoundEmitter ordinaryBodyOperand i)

@[no_expose] def ordinaryPreviousOriginEntry (i : ℕ) (q : Query) : Query :=
  let tape := (successorOriginTape 12 exteriorOldCount).comp (compactRoundEmitter ordinaryBodyOperand i)
  .reindex (queryThrough ordinalField tape) (.arithAt .add q (smallQuery 1))

theorem ordinaryPreviousOriginEntry_eval {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : ℕ) (q : Query) (cursor : ℕ)
    (j : Fin (ordinaryRoundOriginRecords p ord i).length)
    (atRank : q.eval (Input.ofList (encode p).bits) cursor = j.val) :
    (ordinaryPreviousOriginEntry i q).eval (Input.ofList (encode p).bits) cursor =
      (ordinaryRoundOriginRecords p ord i)[j.val] := by
  let root := Input.ofList (encode p).bits
  let words := ordinaryRoundOriginRecords p ord i
  change ordinalField.eval ((successorOriginTape 12 exteriorOldCount).output (operandTapeAt root i))
      (q.eval root cursor+(smallQuery 1).eval root cursor) = _
  rw [atRank,smallQuery_eval,ordinaryRoundOriginRecords_output p ord]
  let u : Fin (words.length :: words).length := ⟨j.val+1,by simp [words,j.isLt]⟩
  change ordinalField.eval (Input.ofList ((words.length :: words).flatMap putNat)) u.val = _
  rw [ordinalField_eval]
  rfl

@[no_expose] def ordinaryDenseOldPort (k i : ℕ) (q : Query) : Query :=
  match i with
  | 0 => .arithAt .add (ordinaryStagedWidth k) q
  | i+1 =>
    let record := ordinaryPreviousOriginEntry i q
    chooseQuery (eqQuery (firstAt record) (smallQuery 1))
      (.arithAt .add (ordinaryPermanentOffset k i) (secondAt record))
      (.arithAt .add (ordinaryCopyOffset k i) (secondAt record))

@[no_expose] def ordinaryDenseRoutePort (emitter : Transducer) (k i : ℕ) (q : Query) : Query :=
  let localWidth := declaredCircuitWidth emitter
  let old := ordinaryNumberedRoundQuery exteriorOldCount i
  chooseQuery (lessQuery q localWidth)
    (chooseQuery (lessQuery q old) (ordinaryDenseOldPort k i q)
      (.arithAt .add (ordinaryPermanentOffset k i) (.arithAt .sub q old)))
    (smallQuery 0)

@[no_expose] def ordinaryDenseEntryEmitter (k i : ℕ) : Transducer :=
  let emitter := ordinaryLocalEntryEmitter i
  routeCircuit emitter (ordinaryDenseWidthQuery k) (ordinaryDenseRoutePort emitter k i)

theorem ordinaryDenseEntryEmitter_eq (k i : ℕ) :
    ordinaryDenseEntryEmitter k i = routeCircuit (ordinaryLocalEntryEmitter i) (ordinaryDenseWidthQuery k)
      (ordinaryDenseRoutePort (ordinaryLocalEntryEmitter i) k i) := by
  rw [ordinaryDenseEntryEmitter]

theorem ordinaryDenseEntryEmitter_workspace (k i : ℕ) :
    ∃ B, ∀ N, (ordinaryDenseEntryEmitter k i).workspaceBits N ≤ B*Nat.clog 2 (N+2) :=
  ⟨_,(ordinaryDenseEntryEmitter k i).workspaceBits_le⟩

theorem ordinaryStagedWidth_eval {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k cursor : ℕ) :
    (ordinaryStagedWidth k).eval (Input.ofList (encode p).bits) cursor =
      routedPreparationWidth (ordinaryPreparationSet p ord k) n := by
  simp only [ordinaryStagedWidth,ordinaryPermanentStart,Query.eval]
  rw [ordinaryNumberedSourceWidth_eval,ordinaryNumberedOriginWidths_eval p ord,
    ordinaryNumberedOriginWidths_eval p ord]
  rfl

theorem ordinaryDenseOldPort_seed_eval {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) (q : Query) (cursor : ℕ) :
    let root := Input.ofList (encode p).bits
    (ordinaryDenseOldPort k 0 q).eval root cursor =
      routedPreparationWidth (ordinaryPreparationSet p ord k) n + q.eval root cursor := by
  intro root
  rw [ordinaryDenseOldPort.eq_1]
  change (ordinaryStagedWidth k).eval root cursor + q.eval root cursor = _
  rw [ordinaryStagedWidth_eval p ord]

theorem ordinaryDenseOldPort_succ_eval {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k i : ℕ) (q : Query) (cursor : ℕ)
    (j : Fin (ordinaryRoundOriginRecords p ord i).length)
    (atRank : q.eval (Input.ofList (encode p).bits) cursor = j.val) :
    let root := Input.ofList (encode p).bits
    let fields := ((ordinaryRoundOriginRecords p ord i)[j.val]).unpair
    (ordinaryDenseOldPort k (i+1) q).eval root cursor =
      (if fields.1 = 1 then ordinaryPermanentOffset k i else ordinaryCopyOffset k i).eval root cursor + fields.2 := by
  intro root fields
  have record := ordinaryPreviousOriginEntry_eval p ord i q cursor j atRank
  rw [ordinaryDenseOldPort.eq_2,chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
    eqQuery_eval,firstAt_eval,smallQuery_eval,record]
  by_cases tag : fields.1 = 1
  · rw [show (decide (((ordinaryRoundOriginRecords p ord i)[j.val]).unpair.1 = 1)).toNat = 1 by simp [← tag,fields],
      ite_eq_left rfl,ite_eq_left tag]
    change (ordinaryPermanentOffset k i).eval root cursor + (secondAt (ordinaryPreviousOriginEntry i q)).eval root cursor = _
    rw [secondAt_eval,record]
  · rw [show (decide (((ordinaryRoundOriginRecords p ord i)[j.val]).unpair.1 = 1)).toNat = 0 by simpa [fields] using tag,
      ite_eq_right (by decide : (0 : ℕ) ≠ 1),ite_eq_right tag]
    change (ordinaryCopyOffset k i).eval root cursor + (secondAt (ordinaryPreviousOriginEntry i q)).eval root cursor = _
    rw [secondAt_eval,record]

private theorem chooseLess_eval (a b yes no : Query) (root : Input) (cursor : ℕ) :
    (chooseQuery (lessQuery a b) yes no).eval root cursor =
      if a.eval root cursor < b.eval root cursor then yes.eval root cursor else no.eval root cursor := by
  rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval]
  by_cases h : a.eval root cursor < b.eval root cursor <;> simp [h]

theorem ordinaryDenseRoutePort_eval (emitter : Transducer) (k i : ℕ) (q : Query) (root : Input) (cursor : ℕ) :
    let j := q.eval root cursor
    let N := (declaredCircuitWidth emitter).eval root cursor
    let old := (ordinaryNumberedRoundQuery exteriorOldCount i).eval root cursor
    (ordinaryDenseRoutePort emitter k i q).eval root cursor =
      if j < N then
        if j < old then (ordinaryDenseOldPort k i q).eval root cursor
        else (ordinaryPermanentOffset k i).eval root cursor+(j-old)
      else 0 := by
  intro j N old
  rw [ordinaryDenseRoutePort,chooseLess_eval,chooseLess_eval,smallQuery_eval]
  rfl

theorem ordinaryLocalEntryEmitter_read {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) :
    let ops := ordinaryPreparationSet p ord k
    let a := ops i
    let old := ordinaryCollectedRoundOrigins p ord k i
    let root := Input.ofList (encode p).bits
    ∃ src : Program (Fin (CanonicalMergeOldWidth a.state)),
      read ((ordinaryLocalEntryEmitter i.val).output root).toList = some ⟨CanonicalMergeOldWidth a.state,src⟩ ∧
      let placed := src.map (Layer.rename (collectedRoundPlacement ops n i old))
      CliffordProgram placed ∧ ∀ ξ, run placed ξ = run (collectedEntryProgram ops n i old) ξ := by
  intro ops a old root
  obtain ⟨src,parsed,alphabet,act⟩ := collectedEntry_read ops n i old
  refine ⟨src,?_,alphabet,act⟩
  rw [ordinaryLocalEntryEmitter,Transducer.comp_output,ordinaryCompactRoundEmitter_output p ord]
  exact parsed

end

end DepthReduction.Uniform.TerminalMergeReceiver
