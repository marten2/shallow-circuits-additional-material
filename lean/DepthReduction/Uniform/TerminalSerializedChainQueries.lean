module

public import DepthReduction.Uniform.TerminalSerializedChainFrame

/-! # Header and suffix queries for the terminal chain

These helpers stream unary metadata, read the checked bank's circuit
header, and copy only the requested part of a virtual tape.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSerializedChain

open Circuit CircuitCode TerminalChain TerminalOriginTape SerializedScan CounterEmission
  TerminalSerializedBank TerminalCompose

def zeroValue : Query := .counter ⟨0,0,.skip⟩

def oneValue : Query := .counter ⟨0,0,.set 0 (.const 1)⟩

def tapeBit : Query := .counter ⟨0,1,.set 0 (.bit .position)⟩

def unaryStream (value : Query) : Transducer :=
  ⟨.addLengths value oneValue,.pullback tapeBit value oneValue⟩

theorem unaryStream_output (value : Query) (input : Input) :
    (unaryStream value).output input = Input.ofList (putNat (value.eval input 0)) := by
  let v := value.eval input 0
  let out := Input.ofList (putNat v)
  let virtual : Input := ⟨v,fun _ => true⟩
  have len : ((unaryStream value).output input).length = out.length := by
    change v+1 = (putNat v).length
    simp [putNat]
  apply Input.eq_of_read len
  intro pos
  by_cases here : pos < out.length
  · have inside : pos < ((unaryStream value).output input).length := by rwa [len]
    have vlen : out.length = v+1 := by simp [out,Input.ofList,putNat]
    have p : pos ≤ v := by omega
    have room : pos < (v+2)^2 := by nlinarith
    have hcap : 1 < (v+2)^2 := by nlinarith
    have read : virtual.read pos = decide (pos < v) := by
      simp only [Input.read]
      by_cases h : pos < v <;> simp [virtual,h]
    have spec : out.read pos = decide (pos < v) := by
      simpa only [out,List.nil_append,List.append_nil,List.length_nil,Nat.zero_add] using
        read_unary_field [] [] v pos p
    rw [spec]
    simp only [Input.read,dite_eq_left inside]
    let literal : Input := ⟨v,fun j => (oneValue.eval input j.val).testBit 0⟩
    change (tapeBit.eval literal pos).testBit 0 = _
    have same : literal = virtual := by
      have h (i : Fin v) : (oneValue.eval input i.val).testBit 0 = true := by
        change (1%(input.length+2)^1).testBit 0 = _
        rw [Nat.mod_eq_of_lt (by simp)]
        rfl
      exact congrArg (Input.mk v) (funext h)
    rw [same]
    change (((virtual.read (pos % ((v+2)^2))).toNat) % ((v+2)^2)).testBit 0 = _
    rw [Nat.mod_eq_of_lt room,read]
    cases decide (pos < v) <;> simp [Nat.mod_eq_of_lt hcap]
  · have outside : ¬ pos < ((unaryStream value).output input).length := by rwa [len]
    simp only [Input.read,dite_eq_right outside,dite_eq_right here]

def logicalWidthQuery : Query := .counter ⟨1,1,.seq (unary 0 1) (.set 0 (.reg 1))⟩

theorem logicalWidthQuery_eval (n : ℕ) (fields : List (List Bool)) :
    logicalWidthQuery.eval (frameTape n fields) 0 = n := by
  let input := frameTape n fields
  let cap := (input.length+2)^2
  have h : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (2 : ℕ))
  let positive : 0 < cap := by omega
  let init : Fin 2 → Fin cap := fun _ => ⟨0,positive⟩
  let u := (unary 0 1).run positive input 0 init
  have tape : input = Input.ofList ([]++putNat n++putList putFrame fields) := by
    simp [input,frameTape]
  have number := (unary_correct input 0 (by omega : 1 < cap) init 0 1 (by decide) []
    (putList putFrame fields) n tape (by omega) rfl).2.1
  change (Function.update u 0 (u 1) 0).val = _
  rw [Function.update_self]
  exact number

/-- The small outer machine sees the selected suffix by indexed reads.
The code placing the input cursor is fixed by the two uses below. -/
def suffixSerializer (start : Code 4) : Transducer where
  lengthQuery := .counter ⟨3,2,.seq start (.set 0 (.arith .sub .length (.reg 0)))⟩
  bitQuery := .counter ⟨3,2,.seq start (.set 0 (.bit (.arith .add (.reg 0) .position)))⟩

theorem suffixSerializer_output (start : Code 4) (pre tail : List Bool)
    (ready :
      let input := Input.ofList (pre++tail)
      let cap := (input.length+2)^3
      ∀ pos, pos < tail.length ∨ pos = 0 →
        ((start.run (by positivity : 0 < cap) input pos (fun _ => ⟨0,by positivity⟩)) 0).val = pre.length) :
    (suffixSerializer start).output (Input.ofList (pre++tail)) = Input.ofList tail := by
  let input := Input.ofList (pre++tail)
  let cap := (input.length+2)^3
  have h : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3 : ℕ))
  have large : 1 < cap := by omega
  have fits : input.length < cap := by omega
  let positive : 0 < cap := by omega
  let init : Fin 4 → Fin cap := fun _ => ⟨0,positive⟩
  let u (pos : ℕ) := start.run positive input pos init
  have atZero : (u 0 0).val = pre.length := ready 0 (Or.inr rfl)
  have len : ((suffixSerializer start).output input).length = tail.length := by
    change ((input.length%cap - (u 0 0).val)%cap) = _
    rw [Nat.mod_eq_of_lt fits,atZero,Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt fits)]
    simp [input,Input.ofList]
  apply Input.eq_of_read len
  intro pos
  change ((suffixSerializer start).output input).read pos = _
  by_cases here : pos < tail.length
  · have inside : pos < ((suffixSerializer start).output input).length := by rwa [len]
    have cursor : (u pos 0).val = pre.length := ready pos (Or.inl here)
    have bound : pre.length+pos < input.length := by
      simp only [input,Input.ofList,List.length_append]
      omega
    have p : pos < cap := by omega
    have read : input.read (pre.length+pos) = (Input.ofList tail).read pos := by
      rw [read_append_span _ _ _ (by omega) (by omega),Nat.add_sub_cancel_left]
    conv_lhs => simp only [Input.read,dite_eq_left inside]
    change ((suffixSerializer start).bitQuery.eval input pos).testBit 0 = (Input.ofList tail).read pos
    change ((input.read (((u pos 0).val+pos%cap)%cap)).toNat%cap).testBit 0 = _
    rw [cursor,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt (bound.trans fits),read]
    cases (Input.ofList tail).read pos <;> simp [Nat.mod_eq_of_lt large]
  · have outside : ¬ pos < ((suffixSerializer start).output input).length := by rwa [len]
    have there : ¬ pos < (Input.ofList tail).length := here
    simp only [Input.read,dite_eq_right outside,dite_eq_right there]

def skipCircuitHeader : Code 4 := .seq (unary 0 1) (unary 0 1)

theorem stripCircuitHeader_output (code : CircuitCode) :
    (suffixSerializer skipCircuitHeader).output (Input.ofList code.bits) =
      Input.ofList (code.clocks.flatMap (putList putGate)) := by
  let pre := putNat code.width ++ putNat code.clocks.length
  let post := code.clocks.flatMap (putList putGate)
  have eq : code.bits = pre++post := by simp only [bits,putList,pre,post,List.append_assoc]
  rw [eq]
  apply suffixSerializer_output
  dsimp only
  intro pos _
  let input := Input.ofList (pre++post)
  let cap := (input.length+2)^3
  have h : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3 : ℕ))
  let positive : 0 < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0,positive⟩
  let u := (unary 0 1).run positive input pos s
  have tape : input = Input.ofList ([]++putNat code.width++(putNat code.clocks.length++post)) := by
    simp only [input,List.nil_append,pre,List.append_assoc]
  have atWidth := (unary_correct input pos (by omega : 1 < cap) s 0 1 (by decide) []
    (putNat code.clocks.length++post) code.width tape (by omega) rfl).1
  have tail : input = Input.ofList (putNat code.width++putNat code.clocks.length++post) := rfl
  have atEnd := (unary_correct input pos (by omega : 1 < cap) u 0 1 (by decide)
    (putNat code.width) post code.clocks.length tail (by omega) (by simpa using atWidth)).1
  change ((unary 0 1).run positive input pos u 0).val = pre.length
  simpa only [pre,List.length_append] using atEnd

def optionalSuffixStart : Code 4 :=
  .seq (unary 0 1) (.branch (.reg 1) .skip (.set 0 .length))

theorem optionalSuffix_output (mark : ℕ) (payload : List Bool) :
    (suffixSerializer optionalSuffixStart).output (Input.ofList (putNat mark++payload)) =
      Input.ofList (if 0 < mark then payload else []) := by
  by_cases present : 0 < mark
  · rw [ite_eq_left present]
    apply suffixSerializer_output
    dsimp only
    intro pos _
    let input := Input.ofList (putNat mark++payload)
    let cap := (input.length+2)^3
    have grow : input.length+2 ≤ cap := by
      simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3 : ℕ))
    let positive : 0 < cap := by omega
    let s : Fin 4 → Fin cap := fun _ => ⟨0,positive⟩
    let u := (unary 0 1).run positive input pos s
    obtain ⟨cursor,found,_⟩ := unary_correct input pos (by omega : 1 < cap) s 0 1 (by decide)
      [] payload mark (by simp [input]) (by omega) rfl
    have good : (u 1).val = mark := found
    change ((if (u 1).val = 0 then Function.update u 0 ⟨input.length%cap,Nat.mod_lt _ positive⟩
      else u) 0).val = _
    rw [good,ite_eq_right (by omega : mark ≠ 0)]
    simpa using cursor
  · rw [ite_eq_right present]
    let pre := putNat mark++payload
    change (suffixSerializer optionalSuffixStart).output (Input.ofList pre) = Input.ofList []
    rw [← List.append_nil pre]
    apply suffixSerializer_output
    dsimp only
    intro pos _
    let input := Input.ofList (pre++[])
    let cap := (input.length+2)^3
    have grow : input.length+2 ≤ cap := by
      simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3 : ℕ))
    let positive : 0 < cap := by omega
    let s : Fin 4 → Fin cap := fun _ => ⟨0,positive⟩
    let u := (unary 0 1).run positive input pos s
    obtain ⟨_,found,_⟩ := unary_correct input pos (by omega : 1 < cap) s 0 1 (by decide)
      [] payload mark (by simp [input,pre]) (by omega) rfl
    have good : (u 1).val = 0 := found.trans (by omega)
    change ((if (u 1).val = 0 then Function.update u 0 ⟨input.length%cap,Nat.mod_lt _ positive⟩
      else u) 0).val = _
    simp only [good,↓reduceIte,Function.update_self]
    rw [Nat.mod_eq_of_lt (show input.length < cap by omega)]
    simp [input,Input.ofList]

end DepthReduction.Uniform.TerminalSerializedChain
