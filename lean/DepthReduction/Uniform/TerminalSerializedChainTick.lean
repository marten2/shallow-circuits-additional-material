module

public import DepthReduction.Uniform.TerminalSerializedChainQueries

/-! # Assemble one serialized terminal tick from its selected raw fields

The native bank serializer supplies the bank circuit. A separate
boundary row is appended without changing the logical addresses.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSerializedChain

open Circuit CircuitCode TerminalChain TerminalOriginTape SerializedScan TerminalSerializedBank
  TerminalCompose TerminalOrigins

def bankMarker (j : Fin 4) : Query := frameLengthQuery (2*j.val)

def tickBank (j : Fin 4) : Transducer := terminalBankSerializer.comp (frameSerializer (2*j.val))

def tickBoundary (j : Fin 4) : Transducer := frameSerializer (2*j.val+1)

theorem bankMarker_eval {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4) :
    (bankMarker j).eval (chainTape ss) 0 = (((ss[j.val]?).map bankBytes).getD []).length := by
  have h := congrArg Input.length (selectBank_output ss j)
  exact h

theorem tickBank_output {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4)
    (st : Step (Fin n)) (chosen : ss[j.val]? = some st)
    (valid : ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    (tickBank j).output (chainTape ss) = Input.ofList (terminalBankCode st.bank).bits := by
  rw [tickBank,Transducer.comp_output,selectBank_output ss j,chosen]
  exact terminalBankSerializer_output st.bank valid

theorem positiveBankMarker {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4)
    (st : Step (Fin n)) (chosen : ss[j.val]? = some st) :
    0 < (bankMarker j).eval (chainTape ss) 0 := by
  rw [bankMarker_eval,chosen]
  simp [bankBytes,putNat]

/-- Skip n, a presence marker, and read the two numbers of the compiled
bank. Missing ticks contribute zero private wires and zero clocks. -/
def tickMetadataCode (clocks : Bool) : Code 4 :=
  .seq (unary 0 2) (.seq (unary 0 3)
    (.branch (.reg 3)
      (.seq (unary 0 3) (.seq (unary 0 1)
        (.set 0 (if clocks then .arith .add (.reg 1) (.const 1) else .arith .sub (.reg 3) (.reg 2)))))
      (.set 0 (.const 0))))

def tickMetadataQuery (clocks : Bool) : Query := .counter ⟨3,2,tickMetadataCode clocks⟩

theorem tickMetadataQuery_missing (clocks : Bool) (n : ℕ) (tail : List Bool) :
    (tickMetadataQuery clocks).eval (Input.ofList (putNat n++putNat 0++tail)) 0 = 0 := by
  let input := Input.ofList (putNat n++putNat 0++tail)
  let cap := (input.length+2)^3
  have grow : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3 : ℕ))
  let p : 0 < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0,p⟩
  let a := (unary 0 2).run p input 0 s
  let b := (unary 0 3).run p input 0 a
  have tape : input = Input.ofList ([]++putNat n++(putNat 0++tail)) := by simp [input,List.append_assoc]
  have cursor := (unary_correct input 0 (by omega : 1 < cap) s 0 2 (by decide)
    [] (putNat 0++tail) n tape (by omega) rfl).1
  have mark := (unary_correct input 0 (by omega : 1 < cap) a 0 3 (by decide)
    (putNat n) tail 0 rfl (by omega) (by simpa using cursor)).2.1
  have mb : (b 3).val = 0 := mark
  change ((if (b 3).val = 0 then Function.update b 0 ⟨0,p⟩
    else (Code.seq (unary 0 3) (.seq (unary 0 1)
      (.set 0 (if clocks then .arith .add (.reg 1) (.const 1) else .arith .sub (.reg 3) (.reg 2))))).run p input 0 b) 0).val = _
  simp [mb]

theorem tickMetadataQuery_present (clocks : Bool) (n mark : ℕ) (code : CircuitCode)
    (present : 0 < mark) :
    (tickMetadataQuery clocks).eval (Input.ofList (putNat n ++ putNat mark ++ code.bits)) 0 =
      if clocks then code.clocks.length+1 else code.width-n := by
  let input := Input.ofList (putNat n ++ putNat mark ++ code.bits)
  let cap := (input.length+2)^3
  have grow : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3 : ℕ))
  have hp : 0 < cap := by omega
  have large : 1 < cap := by omega
  have fit : input.length < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0,hp⟩
  let a := (unary 0 2).run hp input 0 s
  let b := (unary 0 3).run hp input 0 a
  let c := (unary 0 3).run hp input 0 b
  let d := (unary 0 1).run hp input 0 c
  let head := putNat n ++ putNat mark
  let rest := code.clocks.flatMap (putList putGate)
  have tape₁ : input = Input.ofList ([]++putNat n++(putNat mark++code.bits)) :=
    by simp only [input,List.nil_append,List.append_assoc]
  obtain ⟨a₀,a₂,_⟩ := unary_correct input 0 large s 0 2 (by decide) [] (putNat mark++code.bits)
    n tape₁ fit rfl
  obtain ⟨b₀,b₃,bf⟩ := unary_correct input 0 large a 0 3 (by decide) (putNat n) code.bits mark
    rfl fit (by simpa using a₀)
  have tape₃ : input = Input.ofList (head++putNat code.width++putList (putList putGate) code.clocks) := by
    simp [input,head,bits,List.append_assoc]
  obtain ⟨c₀,c₃,cf⟩ := unary_correct input 0 large b 0 3 (by decide) head
    (putList (putList putGate) code.clocks) code.width tape₃ fit
    (by simpa only [head,List.length_append] using b₀)
  have tape₄ : input = Input.ofList ((head++putNat code.width)++putNat code.clocks.length++rest) := by
    simp [input,head,rest,bits,putList,List.append_assoc]
  obtain ⟨_,d₁,df⟩ := unary_correct input 0 large c 0 1 (by decide) (head++putNat code.width)
    rest code.clocks.length tape₄ fit (by simpa only [List.length_append] using c₀)
  have key : (b 3).val ≠ 0 := by exact fun h => (Nat.ne_of_gt present) (b₃.symm.trans h)
  have nD : (d 2).val = n := (congrArg Fin.val ((df 2 (by decide) (by decide)).trans
    ((cf 2 (by decide) (by decide)).trans (bf 2 (by decide) (by decide))))).trans a₂
  have wD : (d 3).val = code.width := (congrArg Fin.val (df 3 (by decide) (by decide))).trans c₃
  have dD : (d 1).val = code.clocks.length := d₁
  have room : code.clocks.length+1 < cap := by
    have h : code.clocks.length+1 ≤ input.length := by
      simp [input,Input.ofList,bits,putList,putNat]
      omega
    omega
  change ((if (b 3).val = 0 then Function.update b 0 ⟨0,hp⟩
    else Function.update d 0 ((if clocks then .arith .add (.reg 1) (.const 1) else
      .arith .sub (.reg 3) (.reg 2) : Expr 4).eval hp input 0 d)) 0).val = _
  simp only [key,ite_false,Function.update_self]
  cases clocks <;> simp [Expr.eval,Arith.eval,nD,wD,dD,Nat.mod_eq_of_lt room,Nat.mod_eq_of_lt large,
    Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (show code.width < cap from wD ▸ (d 3).isLt))]

def tickMetaInput (j : Fin 4) : Transducer :=
  ((unaryStream logicalWidthQuery).append (unaryStream (bankMarker j))).append (tickBank j)

def tickMetadata (clocks : Bool) (j : Fin 4) : Query :=
  .pullback (tickMetadataQuery clocks) (tickMetaInput j).lengthQuery (tickMetaInput j).bitQuery

theorem tickMetadata_missing {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4)
    (missing : ss[j.val]? = none) (clocks : Bool) :
    (tickMetadata clocks j).eval (chainTape ss) 0 = 0 := by
  let input := chainTape ss
  let tail := (tickBank j).output input
  have mark : (bankMarker j).eval input 0 = 0 := by simp [input,bankMarker_eval,missing]
  have tape : (tickMetaInput j).output input = Input.ofList (putNat n++putNat 0++tail.toList) := by
    simp only [tickMetaInput,Transducer.append_output,unaryStream_output,
      show logicalWidthQuery.eval input 0 = n from logicalWidthQuery_eval n _,
      mark,Input.append_ofList]
    change (Input.ofList (putNat n++putNat 0)).append tail = _
    calc
      _ = (Input.ofList (putNat n++putNat 0)).append (Input.ofList tail.toList) := by simp only [Input.ofList_toList]
      _ = _ := Input.append_ofList ..
  change (tickMetadataQuery clocks).eval ((tickMetaInput j).output input) 0 = 0
  rw [tape]
  exact tickMetadataQuery_missing clocks n tail.toList

theorem tickMetadata_present {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4)
    (st : Step (Fin n)) (chosen : ss[j.val]? = some st)
    (valid : ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) (clocks : Bool) :
    (tickMetadata clocks j).eval (chainTape ss) 0 =
      if clocks then (terminalTickCode st).clocks.length else (bankSlots st.bank).length := by
  let mark := (bankMarker j).eval (chainTape ss) 0
  let code := terminalBankCode st.bank
  have tape : (tickMetaInput j).output (chainTape ss) = Input.ofList (putNat n++putNat mark++code.bits) := by
    simp only [tickMetaInput,Transducer.append_output,unaryStream_output,tickBank_output ss j st chosen valid,
      show logicalWidthQuery.eval (chainTape ss) 0 = n from logicalWidthQuery_eval n _,Input.append_ofList,code,mark]
  change (tickMetadataQuery clocks).eval ((tickMetaInput j).output (chainTape ss)) 0 = _
  rw [tape,tickMetadataQuery_present clocks n mark code (positiveBankMarker ss j st chosen)]
  have width : code.width = n+(bankSlots st.bank).length := rfl
  have depth : (terminalTickCode st).clocks.length = code.clocks.length+1 := by
    simp [terminalTickCode,code]
  rw [width,depth,Nat.add_sub_cancel_left]

def localTickSerializer (j : Fin 4) : Transducer :=
  let width := (unaryStream (.addLengths logicalWidthQuery (tickMetadata false j)))
  let depth := unaryStream (tickMetadata true j)
  let bankPayload := (suffixSerializer skipCircuitHeader).comp (tickBank j)
  ((width.append depth).append bankPayload).append (tickBoundary j)

theorem localTickSerializer_output {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4)
    (st : Step (Fin n)) (chosen : ss[j.val]? = some st)
    (valid : ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    (localTickSerializer j).output (chainTape ss) = Input.ofList (terminalTickCode st).bits := by
  simp only [localTickSerializer,Transducer.append_output,unaryStream_output,Query.eval,
    show logicalWidthQuery.eval (chainTape ss) 0 = n from logicalWidthQuery_eval n _,
    tickMetadata_present ss j st chosen valid,ite_true,Bool.false_eq_true,ite_false,
    Transducer.comp_output,tickBank_output ss j st chosen valid,stripCircuitHeader_output,
    tickBoundary,selectBoundary_output ss j,chosen,Option.map_some,Option.getD_some,Input.append_ofList]
  simp only [terminalTickCode,bits,putList,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc,boundaryBytes]
  rfl

end DepthReduction.Uniform.TerminalSerializedChain
