module

public import DepthReduction.Uniform.TerminalIndexedPrefix

/-! # Terminal-chain serialization at variable depth

Every tick is compiled on the same original input. Requests compute
the preceding work width by bounded prefix scan and then stream the
relabelled clock records. No unrolling depends on the source depth. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSerializedChain

open Circuit CircuitCode TerminalChain TerminalCompose TerminalOrigins SerializedScan
  ShorProductExtensionPacking TerminalSeedSerialize TerminalChainRelabelEmit

private def completeSum (clocks : Bool) : Query :=
  .reindex (terminalPrefixQuery clocks) indexedTickCount

private theorem completeSum_eval {n : ℕ} (ss : List (Step (Fin n))) (clocks : Bool)
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    (completeSum clocks).eval (chainTape ss) 0 = (ss.map (stepMeasure clocks)).sum := by
  change (terminalPrefixQuery clocks).eval (chainTape ss) (indexedTickCount.eval (chainTape ss) 0) = _
  rw [indexedTickCount_eval, terminalPrefixQuery_eval ss clocks _ le_rfl valid, List.take_length]

@[no_expose] def indexedChainHeader : Transducer :=
  (unaryStream (.addLengths logicalWidthQuery (completeSum false))).append
    (unaryStream (completeSum true))

theorem indexedChainHeader_output {n : ℕ} (ss : List (Step (Fin n)))
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    indexedChainHeader.output (chainTape ss) =
      Input.ofList (putNat (terminalChainCode ss).width++putNat (terminalChainCode ss).clocks.length) := by
  simp only [indexedChainHeader,Transducer.append_output,unaryStream_output,Query.eval,
    show logicalWidthQuery.eval (chainTape ss) 0 = n from logicalWidthQuery_eval n _,
    completeSum_eval ss _ valid,privateWidth_steps,clocksSum_steps,Input.append_ofList,
    terminalChainCode]

/-- Discard a unary count before a payload of arbitrary length. -/
theorem stripUnary_output (count : ℕ) (tail : List Bool) :
    (suffixSerializer (unary 0 1)).output (Input.ofList (putNat count++tail)) =
      Input.ofList tail := by
  apply suffixSerializer_output
  dsimp only
  intro pos _
  let t := Input.ofList (putNat count++tail)
  let cap := (t.length+2)^3
  have bound : t.length+2 ≤ cap := by
    simpa only [cap, Nat.pow_one] using Nat.pow_le_pow_right
      (show 0 < t.length+2 by omega) (by decide : 1 ≤ (3:ℕ))
  have fit : t.length < cap := by omega
  have large : 1 < cap := by omega
  let hp : 0 < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0,hp⟩
  change ((unary 0 1).run hp t pos s 0).val = _
  have head : t = Input.ofList ([]++putNat count++tail) := rfl
  simpa only [List.length_nil,Nat.zero_add] using
    (unary_correct t pos large s 0 1 (by decide) [] tail count head fit rfl).1

def indexedChainPayload : Transducer :=
  (suffixSerializer (unary 0 1)).comp
    (indexedRecordList indexedTickCount
      (indexedShiftedTick indexedTickCount.outputDegree (terminalPrefixQuery false)))

theorem indexedChainPayload_output {n : ℕ} (ss : List (Step (Fin n)))
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    indexedChainPayload.output (chainTape ss) =
      Input.ofList ((terminalChainCode ss).clocks.flatMap (putList putGate)) := by
  let t := chainTape ss
  let k := indexedTickCount.outputDegree
  let offset := terminalPrefixQuery false
  let m := indexedShiftedTick k offset
  let bytes := fun j => (indexedOutput k m t j).toList
  have cnt : indexedTickCount.eval t 0 = ss.length := indexedTickCount_eval ss
  have room (j : ℕ) (hj : j < ss.length) : j < (t.length+2)^k := by
    rw [← cnt] at hj
    exact hj.trans (indexedTickCount.eval_lt _ _)
  have emitsPrefix (j : ℕ) (h : j ≤ ss.length) :
      (List.range j).flatMap bytes = (shiftedTickClocks 0 (ss.take j)).flatMap (putList putGate) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have small : j < ss.length := by omega
      have shift : offset.eval t j = privateWidth (ss.take j) := by
        rw [show offset.eval t j = _ from terminalPrefixQuery_eval ss false j small.le valid,
          privateWidth_steps]
      have thisTick : bytes j =
          relabelPayload n (privateWidth (ss.take j)) (terminalTickCode ss[j]) := by
        change (indexedOutput k m t j).toList = _
        rw [show indexedOutput k m t j = _ from indexedShiftedTick_output k n ss j (room j small)
          ss[j] (List.getElem?_eq_getElem small) (valid _ (List.getElem_mem small)) offset,
          Input.toList_ofList, shift]
      have single :
          (shiftedTickClocks (privateWidth (ss.take j)) [ss[j]]).flatMap (putList putGate) =
            relabelPayload n (privateWidth (ss.take j)) (terminalTickCode ss[j]) := by
        simp only [shiftedTickClocks,List.append_nil,List.flatMap_map,relabelPayload]
      rw [List.range_succ,List.flatMap_append,ih small.le,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,thisTick,List.take_succ_eq_append_getElem small,shiftedTickClocks_append,
        List.flatMap_append,Nat.zero_add,single]
  rw [indexedChainPayload, Transducer.comp_output, indexedRecordList_output, indexedTickCount_eval,
    stripUnary_output]
  change Input.ofList ((List.range ss.length).flatMap bytes) = _
  rw [emitsPrefix _ le_rfl,List.take_length,shiftedTickClocks_zero]
  rfl

/-- One fixed transducer for arbitrarily many framed ticks whose
monomial degree is at most twelve. -/
def indexedChainSerializer : Transducer := indexedChainHeader.append indexedChainPayload

theorem indexedChainSerializer_output {n : ℕ} (ss : List (Step (Fin n)))
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    indexedChainSerializer.output (chainTape ss) = Input.ofList (terminalChainCode ss).bits := by
  rw [indexedChainSerializer, Transducer.append_output,indexedChainHeader_output ss valid,
    indexedChainPayload_output ss valid,Input.append_ofList]
  simp only [bits,putList,List.append_assoc]

theorem indexedChainSerializer_read {n : ℕ} (ss : List (Step (Fin n)))
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    CircuitCode.read (indexedChainSerializer.output (chainTape ss)).toList =
      some ⟨n+privateWidth ss,terminalChainProgram ss⟩ := by
  rw [indexedChainSerializer_output ss valid,Input.toList_ofList,← terminalChainCode_encode,
    CircuitCode.read_encode_bits]

theorem indexedChainSerializer_workspace :
    ∃ C : ℕ, ∀ size, indexedChainSerializer.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,indexedChainSerializer.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalSerializedChain
