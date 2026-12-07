module

public import DepthReduction.Uniform.TerminalMergeCompactSuccessor
public import DepthReduction.Uniform.TerminalMergeCompilerGraph

/-! # Compute exact compact-operand lengths without replaying the tree

Ranking changes only unary name payloads. The hierarchical bank, term,
and literal count headers have the same lengths before and after ranking.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalOrdinaryElimination TerminalNamedBankEmit TerminalNameRank TerminalNamedCut TerminalMergeChildElimination

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Header cost, excluding the unary payload of every actual name. -/
def nestedBankHeaderSize (banks : NamedBanks) : ℕ :=
  1 + 2*banks.length + 2*(banks.map List.length).sum + (flatNames banks).length

private theorem listFieldLength {A : Type} (out : A → List Bool) (xs : List A) :
    (putList out xs).length = xs.length+1+(xs.map fun a => (out a).length).sum := by
  have payload : (xs.flatMap out).length = (xs.map fun a => (out a).length).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
  simp only [putList,putNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil,payload]

private theorem putTerm_length (xs : List ℕ) :
    (putTerm xs).length = xs.length+1+(literalFields xs).length := by
  simp only [putTerm,putList,putNat,literalFields,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]

private theorem putBank_length (rows : List (List ℕ)) :
    (putBank rows).length = 1+2*rows.length+rows.flatten.length+(literalFields rows.flatten).length := by
  rw [putBank,listFieldLength]
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatten_cons,List.length_append,
      literalFields,List.flatMap_append,putTerm_length] at *
    omega

/-- Split the actual nested serialized operand into its unchanged headers
and its changeable unary name payload. -/
theorem nestedNameTape_length_split (banks : NamedBanks) :
    (nestedNameTape banks).length = nestedBankHeaderSize banks+(literalFields (flatNames banks)).length := by
  change (putList putBank banks).length = _
  rw [listFieldLength]
  unfold nestedBankHeaderSize
  induction banks with
  | nil => rfl
  | cons b banks ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,flatNames,List.flatMap_cons,List.length_append,
      literalFields,List.flatMap_append,putBank_length] at *
    omega

private theorem ranked_flatNames (rank : ℕ → ℕ) (banks : NamedBanks) :
    flatNames (rankedBanks rank banks) = (flatNames banks).map rank := by
  induction banks with
  | nil => rfl
  | cons p banks ih =>
    simp only [rankedBanks,List.map_cons,flatNames,List.flatMap_cons,List.map_append,List.map_flatten] at *
    rw [ih]

private theorem rankedHeaderSize (rank : ℕ → ℕ) (banks : NamedBanks) :
    nestedBankHeaderSize (rankedBanks rank banks) = nestedBankHeaderSize banks := by
  unfold nestedBankHeaderSize
  rw [ranked_flatNames,List.length_map]
  simp only [rankedBanks,List.length_map,List.map_map,Function.comp_def]

/-- Because both flat name streams have the same unary count header, their
length difference is exactly the change caused by ranking in the nested
operand. This equation does not decode and replay any bank record. -/
theorem rankedBankSerializer_length_difference (banks : NamedBanks) :
    (rankedBankSerializer.output (nestedNameTape banks)).length +
      (flattenNameTape.output (nestedNameTape banks)).length =
    (nestedNameTape banks).length +
      ((rankTapeSerializer.comp flattenNameTape).output (nestedNameTape banks)).length := by
  rw [rankedBankSerializer_run,Transducer.comp_output,flattenNameTape_run,rankTapeSerializer_run]
  rw [nestedNameTape_length_split,nestedNameTape_length_split,rankedHeaderSize,ranked_flatNames]
  rw [show rankNames (flatNames banks) = (flatNames banks).map (compactRanks banks) from rfl]
  simp only [nameTape,putList,putNat,literalFields,Input.ofList,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil,List.length_map]
  omega

def compactOperandInputLength : Query := .counter ⟨0,0,.set 0 .length⟩

private theorem inputLength_eval (t : Input) (i : ℕ) : compactOperandInputLength.eval t i = t.length := by
  simp [compactOperandInputLength,Query.eval,CounterMachine.eval,CounterMachine.capacity,Code.run,Expr.eval,
    Nat.mod_eq_of_lt (by omega : t.length < t.length+2)]

/-- Use lengths of the two flat streams and the original operand. The
ordinary length query replays the nested encoding on a wider virtual
rank/raw pair; this query avoids that last replay. -/
def rankedBankLengthDirect : Query :=
  .arithAt .sub (.addLengths compactOperandInputLength (rankTapeSerializer.comp flattenNameTape).lengthQuery)
    flattenNameTape.lengthQuery

theorem rankedBankLengthDirect_cost :
    rankedBankLengthDirect.outputDegree = 28 ∧
      rankedBankSerializer.lengthQuery.outputDegree = 42 ∧
      rankedBankLengthDirect.workDegree = 52 ∧
      rankedBankSerializer.lengthQuery.workDegree = 84 ∧
      rankedBankLengthDirect.workWords ≤ rankedBankSerializer.lengthQuery.workWords := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  let r := rankTapeSerializer.comp flattenNameTape
  let a := preserveTape.lengthQuery.workWords
  let b := preserveTape.bitQuery.workWords
  let c := flattenNameTape.lengthQuery.workWords
  let d := r.lengthQuery.workWords
  let e := r.bitQuery.workWords
  let f := replayBankTape.lengthQuery.workWords
  change a + d + 4 + c + 4 ≤ f + (d + a + 4) + (d + a + e + b + 6) + 4
  have fits : c ≤ d := by
    change c ≤ rankTapeSerializer.lengthQuery.workWords + c + flattenNameTape.bitQuery.workWords + 4
    omega
  omega

private theorem queryWorkspace_le {a b : Query} (words : a.workWords ≤ b.workWords)
    (degree : a.workDegree ≤ b.workDegree) (n : ℕ) :
    a.workspaceBits n ≤ b.workspaceBits n := by
  unfold Query.workspaceBits
  exact Nat.mul_le_mul words (Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega) degree))

theorem rankedBankLengthDirect_workspace_le (n : ℕ) :
    rankedBankLengthDirect.workspaceBits n ≤ rankedBankSerializer.lengthQuery.workspaceBits n := by
  obtain ⟨_,_,da,db,w⟩ := rankedBankLengthDirect_cost
  exact queryWorkspace_le w (by rw [da,db]; decide) _

theorem rankedBankLengthDirect_eval (banks : NamedBanks) :
    rankedBankLengthDirect.eval (nestedNameTape banks) 0 =
      (rankedBankSerializer.output (nestedNameTape banks)).length := by
  change compactOperandInputLength.eval (nestedNameTape banks) 0 +
      ((rankTapeSerializer.comp flattenNameTape).output (nestedNameTape banks)).length -
      (flattenNameTape.output (nestedNameTape banks)).length = _
  rw [inputLength_eval,← rankedBankSerializer_length_difference banks,Nat.add_sub_cancel]

/-- Run the rank length query on the exact post-elimination operand, taking
all source cuts and banks from the raw parent input. -/
def rawCompactMergeLengthDirect (bound : ℕ) : Query :=
  queryThrough rankedBankLengthDirect (rawFirstMergeSuccessor bound)

theorem rawCompactMergeLengthDirect_eval (bound : ℕ) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    (rawCompactMergeLengthDirect bound).eval t 0 = ((rawCompactMergeSuccessor bound).output t).length := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let a := factorChildChain (factorExpandedBanks h)
  let old := factorPositionCode (fun x : s.chain.Register => name x.val)
  have out := (rawFirstMergeSuccessor_output bound s name inj cuts h symbolic).1
  change (rawFirstMergeSuccessor bound).output t =
    mergeTape (encodedCuts (Elim.elimChain a) (eliminatedName old)) (rewrittenBanks a old) at out
  change rankedBankLengthDirect.eval ((rawFirstMergeSuccessor bound).output t) 0 =
    (rankedBankSerializer.output ((rawFirstMergeSuccessor bound).output t)).length
  rw [out]
  exact rankedBankLengthDirect_eval _

/-- Same emitted literals and cuts, with the direct length path. -/
def rawCompactMergeSuccessorDirect (bound : ℕ) : Transducer where
  lengthQuery := rawCompactMergeLengthDirect bound
  bitQuery := (rawCompactMergeSuccessor bound).bitQuery

theorem rawCompactMergeSuccessorDirect_workspace_le (bound n : ℕ) :
    (rawCompactMergeSuccessorDirect bound).workspaceBits n ≤
      (rawCompactMergeSuccessor bound).workspaceBits n := by
  obtain ⟨oa,ob,da,db,wa⟩ := rankedBankLengthDirect_cost
  let l := (rawFirstMergeSuccessor bound).lengthQuery
  let b := (rawFirstMergeSuccessor bound).bitQuery
  have workspace : (rawCompactMergeLengthDirect bound).workspaceBits n ≤
      (rawCompactMergeSuccessor bound).lengthQuery.workspaceBits n := by
    apply queryWorkspace_le
    · change rankedBankLengthDirect.workWords + l.workWords + b.workWords + 4 ≤
        rankedBankSerializer.lengthQuery.workWords + l.workWords + b.workWords + 4
      omega
    · change max ((l.outputDegree+1)*rankedBankLengthDirect.workDegree) (max l.workDegree b.workDegree) ≤
        max ((l.outputDegree+1)*rankedBankSerializer.lengthQuery.workDegree) (max l.workDegree b.workDegree)
      rw [da,db]
      exact max_le_max (Nat.mul_le_mul_left _ (by decide)) le_rfl
  have output : (rawCompactMergeSuccessorDirect bound).lengthQuery.outputDegree ≤
      (rawCompactMergeSuccessor bound).lengthQuery.outputDegree := by
    change (l.outputDegree+1)*rankedBankLengthDirect.outputDegree ≤
      (l.outputDegree+1)*rankedBankSerializer.lengthQuery.outputDegree
    rw [oa,ob]
    exact Nat.mul_le_mul_left _ (by decide)
  unfold Transducer.workspaceBits
  exact Nat.add_le_add (Nat.add_le_add workspace le_rfl)
    (Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega) output))

theorem rawCompactMergeSuccessorDirect_eq (bound : ℕ) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    (rawCompactMergeSuccessorDirect bound).output t = (rawCompactMergeSuccessor bound).output t := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  have lengthEq : ((rawCompactMergeSuccessorDirect bound).output t).length =
      ((rawCompactMergeSuccessor bound).output t).length :=
    rawCompactMergeLengthDirect_eval bound s name inj cuts h symbolic
  apply Input.eq_of_read lengthEq
  intro i
  simp only [Input.read]
  by_cases inside : i < ((rawCompactMergeSuccessor bound).output t).length
  · have other : i < ((rawCompactMergeSuccessorDirect bound).output t).length := by simpa only [lengthEq]
    rw [dite_eq_left other,dite_eq_left inside]
    rfl
  · have other : ¬ i < ((rawCompactMergeSuccessorDirect bound).output t).length := by simpa only [lengthEq]
    rw [dite_eq_right other,dite_eq_right inside]

/-- Every fixed sequence of local compactions can use the reduced
length-query capacity. The emitted operand stream is identical. -/
def compactDirectRoundEmitter (seed : Transducer) : ℕ → Transducer
  | 0 => seed
  | j+1 => (rawCompactMergeSuccessorDirect 12).comp (compactDirectRoundEmitter seed j)

theorem compactDirectRoundEmitter_output (seed : CompactMergeOperand) (initial : Transducer)
    (t : Input) (init : initial.output t = seed.tape) (j : ℕ) :
    (compactDirectRoundEmitter initial j).output t = (compactRoundEmitter initial j).output t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [compactDirectRoundEmitter,compactRoundEmitter,Transducer.comp_output,Transducer.comp_output,ih,
      compactRoundEmitter_output seed initial t init j]
    let a := compactMergeRun seed j
    obtain ⟨_,h,symbolic⟩ :=
      rawMergedBanks_output 12 a.state.chain a.name a.injective a.cuts a.cutTable a.hadamard a.noReadOnly a.degree
    exact rawCompactMergeSuccessorDirect_eq 12 a.state a.name a.injective a.cuts h symbolic

theorem ordinaryCompactDirectRoundEmitter_output {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (j : ℕ) :
    (compactDirectRoundEmitter ordinaryBodyOperand j).output (Input.ofList (encode p).bits) =
      (compactMergeRun (ordinaryCompactSeed p ord) j).tape :=
  (compactDirectRoundEmitter_output _ _ _ (ordinaryCompactOperand_output p ord) j).trans
    (ordinaryCompactRoundEmitter_output p ord j)

/-- Replace only the compaction node in the original two-view compiler
graph. Its edge proof applies at every source-selected round. -/
def compactLengthEmitter : MergeOperation → Transducer
  | .successor => rawCompactMergeSuccessorDirect 12
  | other => other.emitter

theorem compilerGraphTape_compactLength_step {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (j : ℕ) (v : MergeVertex j) :
    let root := Input.ofList (encode p).bits
    compilerGraphTape j root v =
      (compactLengthEmitter (operation j v)).output
        ((compilerGraphView j v).tape v root (compilerGraphTape j root)) := by
  let root := Input.ofList (encode p).bits
  change compilerGraphTape j root v = (compactLengthEmitter (operation j v)).output
    ((compilerGraphView j v).tape v root (compilerGraphTape j root))
  rw [compilerGraphTape_step j root v]
  by_cases raw : v.val ≤ j
  · by_cases first : v.val = 0
    · simp [operation,first,compactLengthEmitter]
    · let u := MergeViewDriver.previous v ⟨v.val-1,by omega⟩
      have hu : u.val ≤ j := by change v.val-1 ≤ j; omega
      let a := compactMergeRun (ordinaryCompactSeed p ord) u.val
      have out : compilerGraphTape j root u = a.tape := by
        rw [compilerGraphTape,ite_eq_left hu,operandTapeAt,ordinaryCompactRoundEmitter_output p ord]
      simp only [operation,compilerGraphView,raw,first,ite_true,ite_false,dite_true,dite_false,
        compactLengthEmitter,MergeOperation.emitter,MergeViewDriver.View.tape,MergeViewDriver.Atom.tape]
      change (rawCompactMergeSuccessor 12).output (compilerGraphTape j root u) =
        (rawCompactMergeSuccessorDirect 12).output (compilerGraphTape j root u)
      rw [out]
      obtain ⟨_,h,symbolic⟩ :=
        rawMergedBanks_output 12 a.state.chain a.name a.injective a.cuts a.cutTable a.hadamard a.noReadOnly a.degree
      exact (rawCompactMergeSuccessorDirect_eq 12 a.state a.name a.injective a.cuts h symbolic).symm
  · by_cases terminal : v.val = j+1 <;> simp [operation,raw,terminal,compactLengthEmitter]

end

end DepthReduction.Uniform.TerminalMergeReceiver
