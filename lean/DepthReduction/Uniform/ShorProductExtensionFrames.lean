module

public import DepthReduction.Uniform.ShorProductGridCompare

/-! # Request-dependent comparison frames

A virtual frame at candidate index `c` contains its coefficient tape
and the benchmark's coefficient tape, with one unary length field to
locate their boundary. Fractional words and comparison flags are
recomputed when requested.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductExtensionFrames

open CircuitCode SerializedScan ShorProductGrid ShorProductGridCompare ShorProductReconstruct

/-- The only framing metadata is the first coefficient tape's length. -/
def comparisonFrame (left right : Input) : Input :=
  (Input.ofList (putNat left.length)).append (left.append right)

private def offset (right : Bool) : Expr 2 :=
  if right then .arith .add (.reg 0) (.reg 1) else .reg 0

private def sizeExpr (right : Bool) : Expr 2 :=
  if right then .arith .sub .length (offset right) else .reg 1

private def armLength (right : Bool) : Query :=
  .counter ⟨1,1,.seq (unary 0 1) (.set 0 (sizeExpr right))⟩

private def armBit (right : Bool) : Query :=
  .counter ⟨1,1,.seq (unary 0 1) (.set 0 (.bit (.arith .add (offset right) .position)))⟩

/-- A virtual coefficient substream of a framed comparison. -/
@[no_expose] def arm (right : Bool) : Transducer := ⟨armLength right, armBit right⟩

private theorem frameSize (left right : Input) :
    (comparisonFrame left right).length = left.length+1+left.length+right.length := by
  change (putNat left.length).length + (left.length + right.length) = _
  simp only [putNat, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem parseFrame {cap : ℕ} (left right : Input) (pos : ℕ)
    (hc : 1 < cap) (fit : (comparisonFrame left right).length < cap)
    (s : Fin 2 → Fin cap) (start : (s 0).val = 0) :
    let input := comparisonFrame left right
    let t := (unary (0 : Fin 2) 1).run (by omega : 0 < cap) input pos s
    (t 0).val = left.length+1 ∧ (t 1).val = left.length := by
  let input := comparisonFrame left right
  have tape : input = Input.ofList ([] ++ putNat left.length ++ (left.toList ++ right.toList)) := by
    unfold input comparisonFrame
    simp only [List.nil_append, ← Input.append_ofList, Input.ofList_toList]
  have h := unary_correct input pos hc s 0 1 (by decide) []
    (left.toList ++ right.toList) left.length tape fit (by simpa only [List.length_nil] using start)
  exact ⟨by simpa only [List.length_nil,Nat.zero_add,putNat,List.length_append,
      List.length_replicate,List.length_singleton] using h.1, h.2.1⟩

private theorem armLength_eval (left right : Input) (side : Bool) :
    (armLength side).eval (comparisonFrame left right) 0 =
      (if side then right else left).length := by
  let input := comparisonFrame left right
  let cap := (input.length+2)^2
  have len : input.length = left.length+1+left.length+right.length := frameSize left right
  have bound : input.length+2 < cap := by dsimp [cap]; nlinarith
  let s : Fin 2 → Fin cap := fun _ => ⟨0,by omega⟩
  let b := (unary (0 : Fin 2) 1).run (by omega : 0 < cap) input 0 s
  have hb := parseFrame left right 0 (by omega) (by change input.length < cap; omega) s rfl
  have x : (b 0).val = left.length+1 := hb.1
  have y : (b 1).val = left.length := hb.2
  have off : left.length+1+left.length < cap := by omega
  have rl : right.length < cap := by omega
  have ll : input.length < cap := by omega
  cases side
  case false => exact y
  case true =>
    change ((input.length%cap-(((b 0).val+(b 1).val)%cap))%cap) = right.length
    rw [Nat.mod_eq_of_lt ll, x, y, Nat.mod_eq_of_lt off, len, Nat.add_sub_cancel_left,
      Nat.mod_eq_of_lt rl]

private theorem armBit_eval (left right : Input) (side : Bool) (i : ℕ)
    (hi : i < (if side then right else left).length) :
    ((armBit side).eval (comparisonFrame left right) i).testBit 0 =
      (if side then right else left).read i := by
  let input := comparisonFrame left right
  let cap := (input.length+2)^2
  have len : input.length = left.length+1+left.length+right.length := frameSize left right
  have bound : input.length+2 < cap := by dsimp [cap]; nlinarith
  have ht : i < cap := by cases side <;> simp at hi <;> omega
  let s : Fin 2 → Fin cap := fun _ => ⟨0,by omega⟩
  let b := (unary (0 : Fin 2) 1).run (by omega : 0 < cap) input i s
  have hb := parseFrame left right i (by omega) (by change input.length < cap; omega) s rfl
  have x : (b 0).val = left.length+1 := hb.1
  have y : (b 1).val = left.length := hb.2
  have off : left.length+1+left.length < cap := by omega
  let add := if side then left.length+1+left.length else left.length+1
  have loc : add+i < cap := by cases side <;> simp [add] at hi ⊢ <;> omega
  have key : ((offset side).eval (by omega : 0 < cap) input i b).val = add := by
    cases side
    · exact x
    · change ((b 0).val+(b 1).val)%cap = _
      rw [x,y,Nat.mod_eq_of_lt off]
      rfl
  have small : (input.read (add+i)).toNat < cap := by
    cases input.read (add+i) <;> simp <;> omega
  change ((input.read ((((offset side).eval (by omega : 0 < cap) input i b).val+i%cap)%cap)).toNat%cap).testBit 0 = _
  rw [key, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt loc, Nat.mod_eq_of_lt small]
  have boolBit (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> rfl
  rw [boolBit]
  let pre := Input.ofList (putNat left.length)
  have plen : pre.length = left.length+1 := by simp [pre, Input.ofList, putNat]
  change (pre.append (left.append right)).read (add+i) = _
  cases side
  · change i < left.length at hi
    change (pre.append (left.append right)).read (left.length+1+i) = left.read i
    have afterHeader : ¬ left.length+1+i < pre.length := by rw [plen]; omega
    rw [Input.read_append, ite_eq_right afterHeader,
      show left.length+1+i-pre.length = i by rw [plen]; omega,
      Input.read_append, ite_eq_left hi]
  · change (pre.append (left.append right)).read (left.length+1+left.length+i) = right.read i
    have afterHeader : ¬ left.length+1+left.length+i < pre.length := by rw [plen]; omega
    have afterLeft : ¬ left.length+i < left.length := by omega
    rw [Input.read_append, ite_eq_right afterHeader,
      show left.length+1+left.length+i-pre.length = left.length+i by rw [plen]; omega,
      Input.read_append, ite_eq_right afterLeft, Nat.add_sub_cancel_left]

theorem arm_output (left right : Input) (side : Bool) :
    (arm side).output (comparisonFrame left right) = if side then right else left := by
  let source := comparisonFrame left right
  let t := (arm side).output source
  let expected := if side then right else left
  have len : t.length = expected.length := armLength_eval left right side
  apply Input.eq_of_read len
  intro i
  by_cases hi : i < expected.length
  · have fit : i < t.length := by rwa [len]
    change t.read i = expected.read i
    rw [Input.read, dite_eq_left fit]
    exact armBit_eval left right side i hi
  · have fit : ¬ i < t.length := by rwa [len]
    change t.read i = expected.read i
    rw [Input.read, dite_eq_right fit, Input.read, dite_eq_right hi]

/-- Compare a candidate and benchmark directly from their two
framed coefficient tapes. -/
def compareFrame : Query := compareFormatted (arm false) (arm true)

theorem compareFrame_eval {s : ℕ} (q u v : Fin s → ℕ) (d : ℕ)
    (odd : ∀ i, q i%2 = 1) (up : ∀ i, u i < q i) (vp : ∀ i, v i < q i)
    (bias : s < 2^d) :
    let left := coefficientTape d (coefficientRows q u)
    let right := coefficientTape d (coefficientRows q v)
    (compareFrame.eval (comparisonFrame left right) 0).testBit 0 =
      decide (fraction q u (2^d) < fraction q v (2^d)) := by
  dsimp only
  exact compareFormatted_eval q u v d odd up vp bias _ _ _
    (arm_output _ _ false) (arm_output _ _ true)


private def markTick : Code 2 :=
  .seq (.branch (.bit (.reg 1)) (.set 0 (.reg 1)) .skip) (bump 1)

/-- Fixed scan of a comparison stream. Register zero keeps the most
recent true index. The correctness theorem uses uniqueness. -/
@[no_expose] def scanMarks : Query := .counter ⟨1,1,.repeat .length markTick⟩

private theorem markTick_correct {cap : ℕ} (input : Input) (hc : 1 < cap) (s : Fin 2 → Fin cap)
    (j : ℕ) (idx : (s 1).val = j) (room : j+1 < cap) :
    let t := markTick.run (by omega : 0 < cap) input 0 s
    (t 1).val = j+1 ∧ (t 0).val = if input.read j then j else (s 0).val := by
  let test : Expr 2 := .bit (.reg 1)
  have check : (test.eval (by omega : 0 < cap) input 0 s).val = (input.read j).toNat := by
    have bound : (input.read j).toNat < cap := by cases input.read j <;> simp <;> omega
    simp [test,Expr.eval,idx,Nat.mod_eq_of_lt bound]
  let u := (Code.branch test (.set 0 (.reg 1)) .skip).run
    (by omega : 0 < cap) input 0 s
  have ui : (u 1).val = j := by
    simp only [u,Code.run,check]
    cases input.read j <;> simp [Expr.eval,idx]
  have uval : (u 0).val = if input.read j then j else (s 0).val := by
    simp only [u,Code.run,check]
    cases input.read j <;> simp [Expr.eval,idx]
  change ((bump (1 : Fin 2)).run _ input 0 u 1).val = _ ∧
    ((bump (1 : Fin 2)).run _ input 0 u 0).val = _
  simp [bump,Code.run,Expr.eval,Arith.eval,ui,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt room,uval]

theorem scanMarks_eval (input : Input) (answer : Fin input.length)
    (unique : ∀ j : Fin input.length, input.read j.val = decide (j = answer)) :
    scanMarks.eval input 0 = answer.val := by
  let cap := (input.length+2)^2
  have wide : input.length+2 < cap := by dsimp [cap]; nlinarith
  have hc : 1 < cap := by omega
  let s : Fin 2 → Fin cap := fun _ => ⟨0,by omega⟩
  let step := markTick.run (by omega : 0 < cap) input 0
  have trace (n : ℕ) (le : n ≤ input.length) :
      let t := step^[n] s
      (t 1).val = n ∧ (t 0).val = if answer.val < n then answer.val else 0 := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      let j : Fin input.length := ⟨n,by omega⟩
      obtain ⟨idx,val⟩ := ih (by omega)
      obtain ⟨next,mark⟩ := markTick_correct input hc (step^[n] s) n idx (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨next, ?_⟩
      rw [mark, ← show j.val = n from rfl, unique j, val]
      change (if decide (j = answer) = true then n else if answer.val < n then answer.val else 0) =
        if answer.val < n+1 then answer.val else 0
      by_cases h : j = answer
      · have eq := congrArg Fin.val h
        change n = answer.val at eq
        simp only [h, decide_true, ite_true, eq, Nat.lt_succ_self]
      · have ne : n ≠ answer.val := fun eq => h (Fin.ext eq)
        have prior : answer.val < n+1 ↔ answer.val < n := by omega
        simp only [h, decide_false, Bool.false_eq_true, ite_false, prior]
  change (step^[input.length%cap] s 0).val = _
  rw [Nat.mod_eq_of_lt (show input.length < cap by omega)]
  simpa only [answer.isLt, ite_true] using (trace input.length le_rfl).2

/-- Pull back the real fractional comparison for every candidate,
then scan the resulting virtual comparison stream. `count` gives
the short modulus and also bounds the candidate request size. -/
def selectExtension (count frameLength frameBit : Query) : Query :=
  let decisions := Query.pullbackAt count.outputDegree compareFrame frameLength frameBit
  .pullback scanMarks count decisions

theorem selectExtension_workspace (count frameLength frameBit : Query) :
    ∃ C, ∀ n, (selectExtension count frameLength frameBit).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, (selectExtension count frameLength frameBit).workspaceBits_le⟩

/-- The short input pair for one extension trial. The benchmark is
the old basis product, represented by its residues in the enlarged
basis. -/
noncomputable def trialFrame {s : ℕ} (q : Fin s → ℕ) (p d X : ℕ)
    (pair : Pairwise (fun i j => (extensionModuli q p i).Coprime (extensionModuli q p j)))
    (c : Fin p) : Input :=
  let q' := extensionModuli q p
  comparisonFrame
    (coefficientTape d (coefficientRows q' (coefficients q' pair (Fin.cases c.val (fun i => X%q i)))))
    (coefficientTape d (coefficientRows q' (coefficients q' pair
      (Fin.cases (product q%p) (fun _ => 0)))))

/-- The framed candidate scan returns the exact extension residue.
The two indexed input queries generate short coefficient tapes, while
all quotient bits, comparisons and the final search are performed by
the verified composed machines. -/
theorem selectExtension_eval {s : ℕ} (q : Fin s → ℕ) (p d X : ℕ)
    (pair : Pairwise (fun i j => (extensionModuli q p i).Coprime (extensionModuli q p j)))
    (odd : ∀ i, extensionModuli q p i % 2 = 1)
    (precision : (s+1)*product (extensionModuli q p) < 2^d)
    (proper : 1 < p) (coprime : (product q).Coprime p) (range : X < product q)
    (count frameLength frameBit : Query) (source : Input)
    (pCount : count.eval source 0 = p)
    (len : ∀ c : Fin p, frameLength.eval source c.val = (trialFrame q p d X pair c).length)
    (bits : ∀ (c : Fin p) (j : Fin (trialFrame q p d X pair c).length),
      (frameBit.eval source (Query.requestAddress count.outputDegree frameLength.outputDegree
        source.length c.val j.val)).testBit 0 = (trialFrame q p d X pair c).bit j) :
    (selectExtension count frameLength frameBit).eval source 0 = X%p := by
  let wanted : Fin p := ⟨X%p, Nat.mod_lt _ (by omega)⟩
  let decisions := Query.pullbackAt count.outputDegree compareFrame frameLength frameBit
  let tape : Input := ⟨count.eval source 0, fun j => (decisions.eval source j.val).testBit 0⟩
  have size : tape.length = p := pCount
  let answer : Fin tape.length := ⟨wanted.val, by rw [size]; exact wanted.isLt⟩
  have all (j : Fin tape.length) : tape.read j.val = decide (j = answer) := by
    let c : Fin p := ⟨j.val, size ▸ j.isLt⟩
    have bound : c.val < (source.length+2)^count.outputDegree :=
      c.isLt.trans (pCount ▸ count.eval_lt source 0)
    have unscaled : c.val % (source.length+2)^count.outputDegree = c.val := Nat.mod_eq_of_lt bound
    have frame : (⟨frameLength.eval source (c.val % (source.length+2)^count.outputDegree),
        fun k => (frameBit.eval source (Query.requestAddress count.outputDegree frameLength.outputDegree
          source.length c.val k.val)).testBit 0⟩ : Input) =
        trialFrame q p d X pair c := by
      apply Input.eq_of_read (by simp only [unscaled, len])
      intro i
      by_cases hi : i < (trialFrame q p d X pair c).length
      · have vd : i < frameLength.eval source (c.val % (source.length+2)^count.outputDegree) := by
          simpa only [unscaled, len] using hi
        rw [Input.read, dite_eq_left vd, Input.read, dite_eq_left hi]
        exact bits c ⟨i,hi⟩
      · have vd : ¬ i < frameLength.eval source (c.val % (source.length+2)^count.outputDegree) := by
          simpa only [unscaled, len] using hi
        rw [Input.read, dite_eq_right vd, Input.read, dite_eq_right hi]
    have positive (i : Fin (s+1)) : 0 < extensionModuli q p i := by have := odd i; omega
    have tested :
        (compareFrame.eval (trialFrame q p d X pair c) 0).testBit 0 = decide (c.val = X%p) := by
      unfold compareFrame trialFrame
      exact compareExtension_eval q p d X c pair odd precision proper coprime range
        (arm false) (arm true) _ (arm_output _ _ false) (arm_output _ _ true)
    rw [Input.read, dite_eq_left j.isLt]
    change (compareFrame.eval _ 0).testBit 0 = _
    rw [frame, tested]
    have eq : c.val = X%p ↔ j = answer :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [eq]
  change scanMarks.eval tape 0 = _
  exact scanMarks_eval tape answer all

end DepthReduction.Uniform.ShorProductExtensionFrames
