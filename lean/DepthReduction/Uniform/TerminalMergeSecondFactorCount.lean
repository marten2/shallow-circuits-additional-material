module

public import DepthReduction.Uniform.TerminalMergeSecondFactorStream
public import DepthReduction.Uniform.ShorCRTBankRank

/-! # Exact factor-occurrence counts on the virtual descriptor tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeRecords TerminalMergeReceiver
  ShorProductExtensionPacking ShorCRTBankRank CircuitCode

private def tapeLength : Query := .counter ⟨0,1,.set 0 .length⟩

private theorem tapeLength_eval (t : Input) : tapeLength.eval t 0 = t.length := by
  change t.length%(t.length+2)^2 = t.length
  apply Nat.mod_eq_of_lt
  nlinarith

private theorem hits_ofList (bits : List Bool) :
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

private theorem unaryTape_len_split (names : List ℕ) :
    (names.flatMap putNat).length = ((names.flatMap putNat).filter id).length + names.length := by
  induction names with
  | nil => rfl
  | cons n ns ih =>
    have bytes : (putNat n).length = n+1 := by simp [putNat]
    have ones : ((putNat n).filter id).length = n := by simp [putNat]
    simp only [List.flatMap_cons,List.filter_append,List.length_append,List.length_cons,bytes,ones]
    omega

/-- A descriptor contributes exactly one false terminator, including
the descriptor for zero. The set-bit count is performed on a virtual
read-only stream. -/
@[no_expose] def rightFactorCount (degree bound : ℕ) (pair mono subset : Query) : Query :=
  let stream := rightFactorStream degree bound pair mono subset
  .pullbackAt degree (.arithAt .sub tapeLength countOuter) stream.lengthQuery stream.bitQuery

theorem rightFactorCount_eval (degree bound : ℕ) (pair mono subset : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) (sVal : subset.eval t r = subsetName S) :
    (rightFactorCount degree bound pair mono subset).eval t r = (orderedFactors (pairData c J) m S bound).length := by
  let fs := orderedFactors (pairData c J) m S bound
  let wire := fun w : ActiveY c J => name w.val.val
  let sequence := fs.map (factorName wire)
  have bytes : fs.flatMap (putNat ∘ factorName wire) = sequence.flatMap putNat := by
    simp only [sequence,List.flatMap_map]
    rfl
  change (Query.arithAt .sub tapeLength countOuter).eval
    (indexedOutput degree (rightFactorStream degree bound pair mono subset) t r) 0 = fs.length
  rw [rightFactorStream_output degree bound pair mono subset c name inj cuts table hd hro
    J m S t r raw room arity jVal mVal sVal]
  change (Query.arithAt .sub tapeLength countOuter).eval
    (Input.ofList (fs.flatMap (putNat ∘ factorName wire))) 0 = fs.length
  rw [bytes]
  simp only [Query.eval,Arith.eval]
  rw [tapeLength_eval,countOuter_eval]
  change (sequence.flatMap putNat).length - hits (Input.ofList (sequence.flatMap putNat)) (sequence.flatMap putNat).length = fs.length
  rw [hits_ofList,unaryTape_len_split sequence,Nat.add_sub_cancel_left]
  exact List.length_map _

end DepthReduction.Uniform.TerminalMergeSchedule
