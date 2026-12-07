module

public import DepthReduction.Uniform.TerminalSerializedChainTick
public import DepthReduction.Uniform.TerminalChainRelabelLayout

/-! # Compile a terminal chain with up to four steps

The four positions are the bounded manuscript's terminal input.
Each position uses the same fixed tick queries. The output is the
ordinary native circuit encoding on shared data and disjoint private
intervals.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSerializedChain

open Circuit CircuitCode TerminalChain TerminalOriginTape TerminalCompose TerminalOrigins
  TerminalChainRelabelEmit

def relabeledTick (j : Fin 4) (offset : Query) : Transducer :=
  relabelPayloadSerializer.comp
    (((unaryStream logicalWidthQuery).append (unaryStream offset)).append (localTickSerializer j))

/-- Guard missing trailing ticks. The marker is taken from the selected
raw bank length. Even a bank with no monomials has a nonempty header. -/
def shiftedTick (j : Fin 4) (offset : Query) : Transducer :=
  (suffixSerializer optionalSuffixStart).comp
    ((unaryStream (bankMarker j)).append (relabeledTick j offset))

theorem shiftedTick_missing {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4)
    (offset : Query) (missing : ss[j.val]? = none) :
    (shiftedTick j offset).output (chainTape ss) = Input.ofList [] := by
  let input := chainTape ss
  let tail := (relabeledTick j offset).output input
  have mark : (bankMarker j).eval input 0 = 0 := by simp [input,bankMarker_eval,missing]
  have tape : ((unaryStream (bankMarker j)).append (relabeledTick j offset)).output input =
      Input.ofList (putNat 0++tail.toList) := by
    simp only [Transducer.append_output,unaryStream_output,mark]
    change (Input.ofList (putNat 0)).append tail = _
    rw [← Input.ofList_toList tail,Input.append_ofList]
    simp
  rw [shiftedTick,Transducer.comp_output,tape,optionalSuffix_output]
  rfl

theorem shiftedTick_present {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4)
    (st : Step (Fin n)) (chosen : ss[j.val]? = some st)
    (valid : ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) (offset : Query) :
    (shiftedTick j offset).output (chainTape ss) =
      Input.ofList (relabelPayload n (offset.eval (chainTape ss) 0) (terminalTickCode st)) := by
  let input := chainTape ss
  let bump := offset.eval input 0
  let mark := (bankMarker j).eval input 0
  have offTape : (((unaryStream logicalWidthQuery).append (unaryStream offset)).append
      (localTickSerializer j)).output input = relabelInput n bump (terminalTickCode st) := by
    simp only [Transducer.append_output, unaryStream_output,
      show logicalWidthQuery.eval input 0 = n from logicalWidthQuery_eval n _,
      show (localTickSerializer j).output input = _ from localTickSerializer_output ss j st chosen valid,
      Input.append_ofList,relabelInput,bump,List.append_assoc]
  have placed : (relabeledTick j offset).output input =
      Input.ofList (relabelPayload n bump (terminalTickCode st)) := by
    rw [relabeledTick,Transducer.comp_output,offTape,relabelPayloadSerializer_run]
  rw [shiftedTick,Transducer.comp_output,Transducer.append_output,unaryStream_output,placed,
    Input.append_ofList,optionalSuffix_output,ite_eq_left (positiveBankMarker ss j st chosen)]

def tickTotal (clocks : Bool) : (k : ℕ) → k ≤ 4 → Query
  | 0, _ => zeroValue
  | k+1, hk => .addLengths (tickTotal clocks k (by omega)) (tickMetadata clocks ⟨k,by omega⟩)

def stepMeasure {n : ℕ} (clocks : Bool) (st : Step (Fin n)) : ℕ :=
  if clocks then (terminalTickCode st).clocks.length else (bankSlots st.bank).length

theorem tickTotal_eval {n : ℕ} (ss : List (Step (Fin n))) (clocks : Bool) (k : ℕ) (bound : k ≤ 4)
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    (tickTotal clocks k bound).eval (chainTape ss) 0 = ((ss.take k).map (stepMeasure clocks)).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let j : Fin 4 := ⟨k,by omega⟩
    change (tickTotal clocks k (by omega)).eval (chainTape ss) 0 +
      (tickMetadata clocks j).eval (chainTape ss) 0 = _
    rw [ih]
    by_cases h : k < ss.length
    · have got : ss[j.val]? = some ss[k] := List.getElem?_eq_getElem h
      rw [tickMetadata_present ss j ss[k] got (valid _ (List.getElem_mem h)) clocks,
        List.take_succ_eq_append_getElem h,List.map_append,List.sum_append]
      simp [stepMeasure]
    · have miss : ss[j.val]? = none := List.getElem?_eq_none (Nat.le_of_not_gt h)
      rw [tickMetadata_missing ss j miss clocks,List.take_of_length_le (by omega),
        List.take_of_length_le (by omega),Nat.add_zero]

theorem privateWidth_steps {n : ℕ} (ss : List (Step (Fin n))) :
    (ss.map (stepMeasure false)).sum = privateWidth ss := by
  induction ss with
  | nil => rfl
  | cons st ss ih => simp only [List.map_cons,List.sum_cons,stepMeasure,Bool.false_eq_true,ite_false] at ih ⊢
                     exact congrArg ((bankSlots st.bank).length + ·) ih

theorem clocksSum_steps {n : ℕ} (ss : List (Step (Fin n))) :
    (ss.map (stepMeasure true)).sum = (terminalChainClocks ss).length := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    simp only [List.map_cons,List.sum_cons,stepMeasure,ite_true,terminalChainClocks,List.length_append,
      List.length_map] at ih ⊢
    rw [ih]

def emptyStream : Transducer := ⟨zeroValue,zeroValue⟩

def chainPrefixPayload : (k : ℕ) → k ≤ 4 → Transducer
  | 0, _ => emptyStream
  | k+1, h => (chainPrefixPayload k (by omega)).append (shiftedTick ⟨k,by omega⟩ (tickTotal false k (by omega)))

def chainHeaderSerializer : Transducer :=
  (unaryStream (.addLengths logicalWidthQuery (tickTotal false 4 (by decide)))).append
    (unaryStream (tickTotal true 4 (by decide)))

theorem chainHeaderSerializer_output {n : ℕ} (ss : List (Step (Fin n))) (bound : ss.length ≤ 4)
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    chainHeaderSerializer.output (chainTape ss) =
      Input.ofList (putNat (terminalChainCode ss).width++putNat (terminalChainCode ss).clocks.length) := by
  simp only [chainHeaderSerializer,Transducer.append_output,unaryStream_output,Query.eval,
    show logicalWidthQuery.eval (chainTape ss) 0 = n from logicalWidthQuery_eval n _,
    tickTotal_eval ss _ _ _ valid,List.take_of_length_le bound,privateWidth_steps,clocksSum_steps,
    Input.append_ofList,terminalChainCode]

theorem chainPrefixPayload_output {n : ℕ} (ss : List (Step (Fin n))) (k : ℕ) (bound : k ≤ 4)
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    (chainPrefixPayload k bound).output (chainTape ss) =
      Input.ofList ((shiftedTickClocks 0 (ss.take k)).flatMap (putList putGate)) := by
  induction k with
  | zero =>
    apply Input.eq_of_read (by rfl)
    intro i
    change (emptyStream.output (chainTape ss)).read i = (Input.ofList []).read i
    have h : ¬ i < (emptyStream.output (chainTape ss)).length := Nat.not_lt_zero i
    have h' : ¬ i < (Input.ofList []).length := Nat.not_lt_zero i
    simp only [Input.read,dite_eq_right h,dite_eq_right h']
  | succ k ih =>
    let j : Fin 4 := ⟨k,by omega⟩
    let off := tickTotal false k (by omega)
    change ((chainPrefixPayload k (by omega)).append (shiftedTick j off)).output (chainTape ss) = _
    rw [Transducer.append_output,ih]
    by_cases hi : k < ss.length
    · have got : ss[j.val]? = some ss[k] := List.getElem?_eq_getElem hi
      have offValue : off.eval (chainTape ss) 0 = privateWidth (ss.take k) := by
        change (tickTotal false k (by omega)).eval (chainTape ss) 0 = _
        rw [tickTotal_eval ss _ _ _ valid,privateWidth_steps]
      have single :
          (shiftedTickClocks (privateWidth (ss.take k)) [ss[k]]).flatMap (putList putGate) =
            relabelPayload n (privateWidth (ss.take k)) (terminalTickCode ss[k]) := by
        simp only [shiftedTickClocks,List.append_nil,List.flatMap_map,relabelPayload]
      rw [shiftedTick_present ss j ss[k] got (valid _ (List.getElem_mem hi)),offValue,
        Input.append_ofList,List.take_succ_eq_append_getElem hi,shiftedTickClocks_append,
        List.flatMap_append,Nat.zero_add,single]
    · have miss : ss[j.val]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hi)
      rw [shiftedTick_missing ss j off miss,Input.append_ofList,List.append_nil,
        List.take_of_length_le (by omega),List.take_of_length_le (by omega)]

/-- Fixed compiler for the manuscript's at-most-four terminal steps. -/
def terminalChainSerializer : Transducer :=
  chainHeaderSerializer.append (chainPrefixPayload 4 (by decide))

theorem terminalChainSerializer_output {n : ℕ} (ss : List (Step (Fin n))) (bound : ss.length ≤ 4)
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    terminalChainSerializer.output (chainTape ss) = Input.ofList (terminalChainCode ss).bits := by
  rw [terminalChainSerializer,Transducer.append_output,chainHeaderSerializer_output ss bound valid,
    chainPrefixPayload_output ss _ _ valid,List.take_of_length_le bound,shiftedTickClocks_zero,
    Input.append_ofList]
  simp only [bits,putList,terminalChainCode,List.append_assoc]

theorem terminalChainSerializer_compute {n : ℕ} (ss : List (Step (Fin n))) (bound : ss.length ≤ 4)
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    terminalChainSerializer.compute (putNat n++putList putFrame (chainFields ss)) =
      (terminalChainCode ss).bits := by
  change (terminalChainSerializer.output (chainTape ss)).toList = _
  rw [terminalChainSerializer_output ss bound valid,Input.toList_ofList]

/-- The ordinary parser recovers the native program on the checked
shared logical and disjoint private layout. -/
theorem terminalChainSerializer_read {n : ℕ} (ss : List (Step (Fin n))) (bound : ss.length ≤ 4)
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    CircuitCode.read (terminalChainSerializer.compute (putNat n++putList putFrame (chainFields ss))) =
      some ⟨n+privateWidth ss, terminalChainProgram ss⟩ := by
  rw [terminalChainSerializer_compute ss bound valid,← terminalChainCode_encode,
    CircuitCode.read_encode_bits]

theorem terminalChainSerializer_workspace :
    ∃ C : ℕ, ∀ size, terminalChainSerializer.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,terminalChainSerializer.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalSerializedChain
