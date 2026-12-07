module

public import DepthReduction.Uniform.TerminalMergeFactorOffsets
public import DepthReduction.Uniform.TerminalMergeFactorExpansion
public import DepthReduction.Uniform.TerminalMergeSecondFlatten

/-! # Compose the physical alternatives of a source monomial -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank CircuitCode Manuscript Merge TerminalMergeBanks TerminalMergeSchedule TerminalSeedSerialize
  TerminalNameFlatten TerminalNamedCut TerminalNamedBankEmit TerminalSerializedChain ShorProductCandidateTape ShorProductCoefficientStream
  ShorProductExtensionPacking ShorWideStream

private def singletonEmptyBank (k : ℕ) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 1)) (indexedUnaryValue k (smallQuery 0))

private theorem singletonEmptyBank_output (k : ℕ) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k) :
    indexedOutput k (singletonEmptyBank k) t r = Input.ofList (putBank [[]]) := by
  rw [singletonEmptyBank,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    indexedUnaryValue_output _ _ _ _ room,smallQuery_eval,smallQuery_eval,Input.append_ofList]
  simp [putBank,putTerm,putList]

private def slotRecord (k : ℕ) (base : Query) (i : ℕ) : Transducer :=
  let pos := Query.arithAt .add base (smallQuery i)
  reindexTape k (indexedPrecompose pos.outputDegree factorSlotBank (factorEventTape preserveTape)) pos

private theorem slotRecord_output (k : ℕ) (base : Query) (i : ℕ) {c : ActiveChain}
    (old : c.Register → ℕ) (inj : Function.Injective old) {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (t : Input)
    (raw : t = nestedNameTape (banks.map (List.map (List.map (factorSymbolicName old)))))
    (r : ℕ) (room : r < (t.length+2)^k) (j : Fin (factorEvents old banks).length) (s : Sym c)
    (which : base.eval t r+i = j.val)
    (event : (factorEvents old banks)[j.val] = factorEvent (factorSymbolicName old s)) :
    indexedOutput k (slotRecord k base i) t r =
      Input.ofList (putBank ((factorSlotPositions h s).map (fun p => [factorPositionCode old p]))) := by
  let pos := Query.arithAt .add base (smallQuery i)
  let source := factorEventTape preserveTape
  have virtual : source.output t = eventTape (factorEvents old banks) :=
    factorEventTape_symbolic old preserveTape t banks ((preserveTape_run t).trans raw)
  have here : pos.eval t r = j.val := by simpa [pos,Query.eval,Arith.eval] using which
  have fit : j.val < (t.length+2)^pos.outputDegree := here ▸ pos.eval_lt t r
  have vfit : j.val < ((source.output t).length+2)^1 := by
    rw [virtual,pow_one]
    have bound := j.isLt.trans_le (eventTape_size (factorEvents old banks))
    omega
  rw [slotRecord,reindexTape_output _ _ _ _ _ _ _ room fit here,
    indexedPrecompose_output _ 1 _ _ _ _ fit vfit,virtual]
  exact factorSlotBank_symbolic old inj h j s event

/-- The factor list is padded to the fixed arity budget by the unit
polynomial. This keeps the number of products independent of input size. -/
@[no_expose] def factorPaddedProduct (k : ℕ) (base count : Query) : ℕ → ℕ → Transducer
  | 0, _ => singletonEmptyBank k
  | budget+1, i =>
    indexedBankProduct k
      (indexedVariableChoice k (lessQuery (smallQuery i) count) (slotRecord k base i) (singletonEmptyBank k))
      (factorPaddedProduct k base count budget (i+1))

private theorem factorPaddedProduct_output (k : ℕ) (base count : Query) {c : ActiveChain}
    (old : c.Register → ℕ) (inj : Function.Injective old) {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (t : Input)
    (raw : t = nestedNameTape (banks.map (List.map (List.map (factorSymbolicName old)))))
    (r : ℕ) (room : r < (t.length+2)^k) (budget start : ℕ) (xs : List (Sym c))
    (arity : xs.length ≤ budget) (width : count.eval t r ≤ start+xs.length)
    (hits : ∀ i (inTerm : i < xs.length),
      ∃ j : Fin (factorEvents old banks).length,
        base.eval t r+(start+i) = j.val ∧
          (factorEvents old banks)[j.val] = factorEvent (factorSymbolicName old xs[i]))
    (real : xs ≠ [] → count.eval t r = start+xs.length) :
    indexedOutput k (factorPaddedProduct k base count budget start) t r =
      Input.ofList (putBank (prodPoly (xs.map fun s =>
        (factorSlotPositions h s).map fun p => [factorPositionCode old p]))) := by
  induction budget generalizing start xs with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact singletonEmptyBank_output k t r room
  | succ budget ih =>
    rw [factorPaddedProduct]
    cases xs with
    | nil =>
      have flag : (lessQuery (smallQuery start) count).eval t r = false.toNat := by
        rw [lessQuery_eval,smallQuery_eval]
        simp only [List.length_nil,Nat.add_zero] at width
        simp [Nat.not_lt.mpr width]
      have left := indexedVariableChoice_output k _ (slotRecord k base start) (singletonEmptyBank k) t r room false flag
      simp only [Bool.false_eq_true,ite_false,singletonEmptyBank_output _ _ _ room] at left
      have right := ih (start+1) [] (by simp) (by simp only [List.length_nil,Nat.add_zero] at width ⊢; omega)
        (by simp) (by simp)
      rw [indexedBankProduct_output _ _ _ _ _ room _ _ left right]
      rfl
    | cons s xs =>
      have total := real (by simp)
      have pos : start < count.eval t r := by simp only [List.length_cons] at total; omega
      have flag : (lessQuery (smallQuery start) count).eval t r = true.toNat := by
        rw [lessQuery_eval,smallQuery_eval]
        simp [pos]
      have left := indexedVariableChoice_output k _ (slotRecord k base start) (singletonEmptyBank k) t r room true flag
      simp only [ite_true] at left
      obtain ⟨index,value,event⟩ := hits 0 (by simp)
      simp only [Nat.add_zero,List.getElem_cons_zero] at value event
      rw [slotRecord_output k base start old inj h t raw r room index s value event] at left
      have length : xs.length ≤ budget := by simp only [List.length_cons] at arity; omega
      have tailWidth : count.eval t r = (start+1)+xs.length := by
        simp only [List.length_cons] at total
        omega
      have tailHit (i : ℕ) (inside : i < xs.length) := hits (i+1) (by simp [inside])
      have right := ih (start+1) xs length tailWidth.le
        (fun i inside => by
          obtain ⟨j,value,event⟩ := tailHit i inside
          exact ⟨j,by omega,event⟩) (fun _ => tailWidth)
      rw [indexedBankProduct_output _ _ _ _ _ room _ _ left right]
      rfl

private theorem flattenPiece {A : Type} (ls : List (List A)) (i : ℕ) (inside : i < ls.length) :
    ls.flatten = (ls.take i).flatten ++ ls[i] ++ (ls.drop (i+1)).flatten := by
  have split := List.take_append_drop i ls
  rw [List.drop_eq_getElem_cons inside] at split
  conv_lhs => rw [← split]
  simp only [List.flatten_append,List.flatten_cons,List.append_assoc]

private theorem factorTermOccurrence {c : ActiveChain} (old : c.Register → ℕ)
    (banks : List (Poly (Sym c))) (b j : ℕ) (valid : b < banks.length) (row : j < banks[b].length)
    (i : ℕ) (live : i < banks[b][j].length) :
    let rows := banks.map (List.map (List.map (factorSymbolicName old)))
    let offset := ((rows.take b).flatMap List.flatten).length +
      ((rows[b]'(by simpa only [rows,List.length_map] using valid)).take j).flatten.length
    ∃ r : Fin (factorEvents old banks).length,
      r.val = offset+i ∧
      (factorEvents old banks)[r.val] = factorEvent (factorSymbolicName old banks[b][j][i]) := by
  let names := factorSymbolicName old
  let front := (banks.take b).flatten.flatten ++ (banks[b].take j).flatten
  let back := (banks[b].drop (j+1)).flatten ++ (banks.drop (b+1)).flatten.flatten
  let term := banks[b][j]
  let middle := front ++ term ++ back
  have shape : banks.flatten.flatten = middle := by
    rw [flattenPiece banks b valid,List.flatten_append,List.flatten_append,
      flattenPiece banks[b] j row]
    simp [middle,front,term,back,List.append_assoc]
  let ev := factorEvent ∘ names
  have events : factorEvents old banks = front.map ev ++ term.map ev ++ back.map ev := by
    rw [factorEvents,shape]
    simp only [middle,List.map_append,ev,names]
  have fit : front.length+i < (factorEvents old banks).length := by
    rw [events]
    simp only [List.length_append,List.length_map]
    exact (Nat.add_lt_add_left live _).trans_le (Nat.le_add_right _ _)
  have chart (rs : List (Poly (Sym c))) :
      ((rs.map (List.map (List.map names))).flatMap List.flatten).length = rs.flatten.flatten.length := by
    rw [List.flatMap_def,← List.flatten_flatten,← List.map_flatten,← List.map_flatten,List.length_map]
  refine ⟨⟨front.length+i,fit⟩,?_,?_⟩
  · simp only [List.getElem_map]
    change front.length+i = ((List.take b (banks.map (List.map (List.map names)))).flatMap List.flatten).length +
      ((List.take j (banks[b].map (List.map names))).flatten).length+i
    rw [← List.map_take,← List.map_take,chart,← List.map_flatten,List.length_map]
    simp [front]
  · have loc : front.length+i < (front.map ev ++ term.map ev).length := by
      simp only [List.length_append,List.length_map]
      exact Nat.add_lt_add_left live _
    simp only [events,List.getElem_append_left loc]
    have shift := List.getElem_append_right' (front.map ev) (l₂ := term.map ev)
      (i := i) (by simpa only [List.length_map] using live)
    simpa only [List.length_map,List.getElem_map,ev,names,Function.comp_def,term,Nat.add_comm] using shift.symm

def factorPhysicalTerm (k : ℕ) (bank term : Query) : Transducer :=
  factorPaddedProduct k (termOccurrenceOffset k bank term) (termLiteralCount k bank term) 10 0

/-- Read an actual source term by bank and term address, then emit the
complete physical substitution at those source-derived occurrence slots. -/
theorem factorPhysicalTerm_output (k : ℕ) (bank term : Query) {c : ActiveChain}
    (old : c.Register → ℕ) (inj : Function.Injective old) {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (r b j : ℕ) (valid : b < banks.length)
    (row : j < banks[b].length) :
    let names := factorSymbolicName old
    let rows := banks.map (List.map (List.map names))
    let t := nestedNameTape rows
    r < (t.length+2)^k → bank.eval t r = b → term.eval t r = j →
      indexedOutput k (factorPhysicalTerm k bank term) t r =
        Input.ofList (putBank (prodPoly (banks[b][j].map fun s =>
          (factorSlotPositions h s).map fun p => [factorPositionCode old p]))) := by
  dsimp only
  let names := factorSymbolicName old
  let rows := banks.map (List.map (List.map names))
  let t := nestedNameTape rows
  let xs := banks[b][j]
  intro fit which chosen
  have bLive : b < rows.length := by simpa only [rows,List.length_map] using valid
  have jLive : j < rows[b].length := by simpa only [rows,List.getElem_map,List.length_map] using row
  have width : (termLiteralCount k bank term).eval t r = xs.length := by
    rw [termLiteralCount_eval _ _ _ rows r b j fit which bLive chosen jLive]
    simp [rows,xs]
  have offset := termOccurrenceOffset_eval _ _ _ rows r b j fit which bLive chosen jLive
  have arity : xs.length ≤ 10 := by
    have target : b < (symBanks c).length := h.length_eq ▸ valid
    have pb := h.get valid target
    have bound := degree_symBanks c _ (List.getElem_mem target)
    exact bound xs (pb.mem_iff.mp (List.getElem_mem row))
  apply factorPaddedProduct_output k _ _ old inj h t rfl r fit 10 0 xs arity
    (by simpa using width.le) _ (by simp [width])
  intro i live
  obtain ⟨index,value,event⟩ := factorTermOccurrence old banks b j valid row i live
  exact ⟨index,by rw [offset,Nat.zero_add]; exact value.symm,event⟩

end DepthReduction.Uniform.TerminalMergeReceiver
