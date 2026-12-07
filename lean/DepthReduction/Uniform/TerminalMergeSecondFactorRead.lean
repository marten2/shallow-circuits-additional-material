module

public import DepthReduction.Uniform.TerminalMergeSecondFactorStream

/-! # Read a factor ordinal from the actual indexed descriptor stream -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalMergeReceiver
  TerminalSeedSerialize ShorProductExtensionPacking ShorProductCoefficientStream SerializedScan CircuitCode

private def ordinalFieldCode : Code 2 :=
  .seq (.repeat .position (unary 1 0)) (unary 1 0)

@[no_expose] def ordinalField : Query := .counter ⟨1,1,ordinalFieldCode⟩

theorem ordinalField_eval (names : List ℕ) (i : Fin names.length) :
    ordinalField.eval (Input.ofList (names.flatMap putNat)) i.val = names[i.val] := by
  let input := Input.ofList (names.flatMap putNat)
  let cap := (input.length+2)^2
  have fits : input.length < cap := by dsimp [cap]; nlinarith
  have large : 1 < cap := by dsimp [cap]; nlinarith
  let positive : 0 < cap := by omega
  let init : Fin 2 → Fin cap := fun _ => ⟨0,positive⟩
  have len : names.length ≤ input.length := by
    change names.length ≤ (names.flatMap putNat).length
    induction names with
    | nil => simp
    | cons x xs ih => simp [putNat] at *; omega
  have ii : i.val < cap := i.isLt.trans_le (len.trans fits.le)
  let pre := names.take i.val
  let field := names[i.val]
  let post := names.drop (i.val+1)
  have list : pre ++ field::post = names := by
    have rest : names.drop i.val = field::post := by
      simpa only [field,post] using (List.drop_eq_getElem_cons (l := names) i.isLt)
    rw [← rest,List.take_append_drop]
  have tape : input = Input.ofList ([]++pre.flatMap putNat ++ (putNat field ++ post.flatMap putNat)) := by
    rw [List.nil_append,← List.flatMap_cons,← List.flatMap_append,list]
  obtain ⟨cursor,_⟩ := repeat_correct input i.val positive (unary 1 0) 1 (fun _ : Fin 2 => False)
    putNat (fun x front tail s t h => by
      obtain ⟨pos,_,_⟩ := unary_correct input i.val large s 1 0 (by decide) front tail x t fits h
      exact ⟨pos,fun _ bad => bad.elim⟩)
      pre [] (putNat field ++ post.flatMap putNat) init tape rfl
  have plen : pre.length = i.val := by simp [pre]
  rw [plen] at cursor
  let state := ((unary 1 0 : Code 2).run positive input i.val)^[i.val] init
  have bytes : input = Input.ofList (pre.flatMap putNat ++ putNat field ++ post.flatMap putNat) := by
    simpa only [List.nil_append,List.append_assoc] using tape
  obtain ⟨_,value,_⟩ := unary_correct input i.val large state 1 0 (by decide) (pre.flatMap putNat)
    (post.flatMap putNat) field bytes fits (by simpa using cursor)
  change ((unary 1 0 : Code 2).run positive input i.val
    (((unary 1 0 : Code 2).run positive input i.val)^[i.val%cap] init) 0).val = field
  rw [Nat.mod_eq_of_lt ii]
  exact value

/-- The factor ordinal fits in the same polynomial capacity that
bounds the descriptor tape bytes. -/
theorem rightFactorOrdinal_lt (degree bound : ℕ) (pair mono subset : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) (sVal : subset.eval t r = subsetName S) :
    (orderedFactors (pairData c J) m S bound).length <
      (t.length+2)^(rightFactorStream degree bound pair mono subset).lengthQuery.outputDegree := by
  let F := orderedFactors (pairData c J) m S bound
  let wire := fun w : ActiveY c J => name w.val.val
  let stream := rightFactorStream degree bound pair mono subset
  let bytes := F.flatMap (putNat ∘ factorName wire)
  have length_le (ls : List (Lit (pairData c J))) :
      ls.length ≤ (ls.flatMap (putNat ∘ factorName wire)).length := by
    induction ls with
    | nil => simp
    | cons f fs ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append,Function.comp_apply,putNat,
        List.length_replicate] at *
      omega
  have out : indexedOutput degree stream t r = Input.ofList bytes :=
    rightFactorStream_output degree bound pair mono subset c name inj cuts table hd hro J m S
      t r raw room arity jVal mVal sVal
  have byteLength := congrArg Input.length out
  change stream.lengthQuery.eval t (r%(t.length+2)^degree) = bytes.length at byteLength
  exact (length_le F).trans_lt (byteLength ▸ stream.lengthQuery.eval_lt t _)

/-- Rerun the indexed factor stream while reading ordinal `i`. Supply
packed address `request × stride + i`; no support list is retained. -/
@[no_expose] def rightFactorRead (degree bound indexDegree : ℕ)
    (pair mono subset : Query) : Query :=
  let stream := rightFactorStream degree bound pair mono subset
  .pullbackIndexed degree indexDegree ordinalField stream.lengthQuery stream.bitQuery

theorem rightFactorRead_eval (degree bound indexDegree : ℕ) (pair mono subset : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (t : Input) (r : ℕ) (i : Fin (orderedFactors (pairData c J) m S bound).length)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (ordinal : i.val < (t.length+2)^indexDegree)
    (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) (sVal : subset.eval t r = subsetName S) :
    let wire := fun w : ActiveY c J => name w.val.val
    (rightFactorRead degree bound indexDegree pair mono subset).eval t (addressOf t indexDegree r i.val) =
      factorName wire (orderedFactors (pairData c J) m S bound)[i.val] := by
  let P := pairData c J
  let wire : P.Y → ℕ := fun w => name (show ActiveY c J from w).val.val
  let tr := rightFactorStream degree bound pair mono subset
  let j := addressOf t indexDegree r i.val
  have eq : Query.requestAddress degree indexDegree t.length r i.val = j := by
    rw [Query.requestAddress,Nat.mod_eq_of_lt room]
    rfl
  have packed : j < (t.length+2)^(degree+indexDegree) :=
    eq ▸ Query.requestAddress_lt (degree := degree) (request := r) ordinal
  have idx := Query.requestAddress_decode (degree := degree) (request := r) ordinal
  rw [eq,Nat.mod_eq_of_lt room] at idx
  change (rightFactorRead degree bound indexDegree pair mono subset).eval t j = _
  rw [rightFactorRead,Query.eval,Nat.mod_eq_of_lt packed,idx.1,idx.2]
  have out : indexedOutput degree tr t r = ⟨tr.lengthQuery.eval t r,
      fun j => (tr.bitQuery.eval t (Query.requestAddress degree tr.lengthQuery.outputDegree t.length r j.val)).testBit 0⟩ := by
    unfold indexedOutput
    rw [Nat.mod_eq_of_lt room]
  rw [← out,rightFactorStream_output degree bound pair mono subset c name inj cuts table hd hro J m S
    t r raw room arity jVal mVal sVal]
  let names := (orderedFactors P m S bound).map (factorName wire)
  let atIndex : Fin names.length := ⟨i.val,by simpa only [names,List.length_map] using i.isLt⟩
  have bytes : (orderedFactors P m S bound).flatMap (putNat ∘ factorName wire) = names.flatMap putNat := by
    simp only [names,List.flatMap_map]
    rfl
  change ordinalField.eval (Input.ofList ((orderedFactors P m S bound).flatMap (putNat ∘ factorName wire))) i.val = _
  rw [bytes]
  calc
    _ = names[atIndex.val] := ordinalField_eval names atIndex
    _ = _ := List.getElem_map (factorName wire)

end DepthReduction.Uniform.TerminalMergeSchedule
