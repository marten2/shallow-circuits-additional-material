module

public import DepthReduction.Uniform.TerminalSeedSerializeChain
public import DepthReduction.Uniform.TerminalIndexedTick

/-! # Sum bounded allocation contributions from source queries

Each virtual record gives a unary contribution. A source scan counts
its one bits and subtracts the record count stored by the serializer.
No table of contributions occupies work space.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open CircuitCode TerminalSeedSerialize TerminalSerializedChain ShorCRTBankRank
  ShorProductExtensionPacking ShorProductCoefficientStream

/-- Sum the numerical query over the complete range of source records. -/
@[no_expose] def allocationSum (count contribution : Query) : Query :=
  let rows := indexedRecordList count (indexedUnaryValue count.outputDegree contribution)
  .arithAt .sub (.pullback countOuter rows.lengthQuery rows.bitQuery) count

private theorem hits_list (bits : List Bool) :
    hits (Input.ofList bits) bits.length = (bits.filter id).length := by
  let t := Input.ofList bits
  have full : (List.range bits.length).map t.read = bits := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have fit : i < bits.length := by simpa only [List.length_map,List.length_range] using hi
    rw [List.getElem_map,List.getElem_range]
    simp [Input.read,t,Input.ofList,fit]
  have counts : hits t bits.length = ((List.range bits.length).filter t.read).length := by
    unfold hits
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),List.toFinset_filter,List.toFinset_range]
  rw [counts]
  conv_rhs => rw [← full]
  simp only [List.filter_map,List.length_map,Function.id_comp]

private theorem unaryHits {A : Type} (xs : List A) (f : A → ℕ) :
    ((xs.flatMap fun i => putNat (f i)).filter id).length = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih]
    simp [putNat]

theorem allocationSum_eval (count contribution : Query) (t : Input) :
    (allocationSum count contribution).eval t 0 =
      ∑ i ∈ Finset.range (count.eval t 0), contribution.eval t i := by
  let k := count.outputDegree
  let C := count.eval t 0
  let m := indexedUnaryValue k contribution
  let rows := indexedRecordList count m
  have emit (j : ℕ) (hj : j ∈ List.range C) :
      (indexedOutput k m t j).toList = putNat (contribution.eval t j) := by
    rw [indexedUnaryValue_output _ _ _ _ ((List.mem_range.mp hj).trans (count.eval_lt t 0)),Input.toList_ofList]
  have bytes : rows.output t = Input.ofList (putNat C++
      (List.range C).flatMap fun j => putNat (contribution.eval t j)) := by
    dsimp only [rows]
    rw [indexedRecordList_output,List.flatMap_congr emit]
  change countOuter.eval (rows.output t) 0 - C = _
  rw [bytes,countOuter_eval]
  change hits (Input.ofList _) (_ : List Bool).length - C = _
  rw [hits_list]
  simp only [List.filter_append,List.length_append,unaryHits]
  have first : ((putNat C).filter id).length = C := by simp [putNat]
  rw [first,Nat.add_sub_cancel_left]
  rw [← List.toFinset_range]
  exact (List.sum_toFinset (f := contribution.eval t) List.nodup_range).symm

theorem allocationSum_workspace (count contribution : Query) :
    ∃ C, ∀ n, (allocationSum count contribution).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(allocationSum count contribution).workspaceBits_le⟩

private def indexedAllocRows (k : ℕ) (count contribution : Query) : Transducer :=
  maskedUnaryBank k count (packAddress contribution.outputDegree (smallQuery 1) (smallQuery 0))
    (smallQuery 1) contribution

/-- Sum a range addressed by an outer source record. A contribution
is queried at the packed address of the record and its local index. -/
@[no_expose] def indexedAllocationSum (k : ℕ) (count contribution : Query) : Query :=
  let rows := indexedAllocRows k count contribution
  .pullbackAt k countOuter rows.lengthQuery rows.bitQuery

theorem indexedAllocationSum_eval (k : ℕ) (count contribution : Query) (t : Input) (r : ℕ)
    (fit : r < (t.length+2)^k) :
    (indexedAllocationSum k count contribution).eval t r =
      ∑ i ∈ Finset.range (count.eval t r), contribution.eval t (addressOf t count.outputDegree r i) := by
  let rows := indexedAllocRows k count contribution
  let stride := packAddress contribution.outputDegree (smallQuery 1) (smallQuery 0)
  have room : stride.eval t r = (t.length+2)^contribution.outputDegree := by
    dsimp only [stride]
    rw [packAddress_eval,smallQuery_eval,smallQuery_eval]
    simp [addressOf]
  have bytes := maskedUnaryBank_output k count stride (smallQuery 1) contribution t r fit
    (by rw [room]; positivity) (fun i _ _ => by rw [room]; exact contribution.eval_lt t _)
  have tape : indexedOutput k rows t r = Input.ofList
      ((List.range (count.eval t r)).flatMap fun i => putNat (contribution.eval t
        (addressOf t count.outputDegree r i))) := by
    simpa only [rows,indexedAllocRows,stride,smallQuery_eval,zero_lt_one,ite_true] using bytes
  change countOuter.eval (indexedOutput k rows t r) 0 = _
  rw [tape,countOuter_eval]
  change hits (Input.ofList _) (_ : List Bool).length = _
  rw [hits_list,unaryHits,← List.toFinset_range]
  exact (List.sum_toFinset _ List.nodup_range).symm

end DepthReduction.Uniform.TerminalMergeReceiver
