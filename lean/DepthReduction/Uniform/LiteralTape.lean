module

public import DepthReduction.Uniform.Logspace

/-! # Fixed template tapes and numerical selection -/

@[expose] public section

namespace DepthReduction.Uniform

private def literalBitCode (start : ℕ) : List Bool → Code 1
  | [] => .skip
  | b :: bs => .branch (.arith .less .position (.const (start+1)))
      (.set 0 (.const b.toNat)) (literalBitCode (start+1) bs)

private theorem literalBitCode_correct {cap : ℕ} (input : Input) (pos start : ℕ)
    (bits : List Bool) (positive : 0 < cap) (room : start+bits.length < cap)
    (capTwo : 1 < cap) (posFit : pos < cap) (lower : start ≤ pos)
    (inside : pos < start+bits.length) (s : Fin 1 → Fin cap) :
    ((literalBitCode start bits).run positive input pos s 0).val =
      ((Input.ofList bits).read (pos-start)).toNat := by
  induction bits generalizing start s with
  | nil => simp at inside; omega
  | cons b bs ih =>
    have stop : start+1 < cap := by simp at room; omega
    have test :
        ((Expr.arith .less .position (.const (start+1)) : Expr 1).eval positive input pos s).val =
          if pos < start+1 then 1 else 0 := by
      simp only [Expr.eval, Arith.eval, Nat.mod_eq_of_lt posFit, Nat.mod_eq_of_lt stop]
      split <;> simp [Nat.mod_eq_of_lt capTwo]
    by_cases here : pos < start+1
    · have same : pos = start := by omega
      have bitCap : b.toNat < cap := by cases b <;> simp_all
      subst pos
      rw [literalBitCode, Code.run, test, ite_eq_left here, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      simp [Code.run, Expr.eval, Nat.mod_eq_of_lt bitCap, Input.read, Input.ofList]
    · have step : start+1 ≤ pos := by omega
      have fit : start+1+bs.length < cap := by simp at room; omega
      have within : pos < start+1+bs.length := by simp at inside; omega
      have tail := ih (start+1) fit step within s
      rw [literalBitCode, Code.run, test, ite_eq_right here, ite_eq_left rfl, tail]
      change ((Input.ofList bs).read (pos-(start+1))).toNat =
        ((Input.ofList (b::bs)).read (pos-start)).toNat
      have index := show pos-start = (pos-(start+1))+1 by omega
      have a : pos-(start+1) < bs.length := by omega
      rw [index]
      rw [Input.read, dite_eq_left (show pos-(start+1) < (Input.ofList bs).length from a),
        Input.read, dite_eq_left (show pos-(start+1)+1 < (Input.ofList (b::bs)).length by
          change _ < (b::bs).length; simp; omega)]
      rfl

private def templateExponent (bits : List Bool) : ℕ := (bits.length+1).log2 + 1

private theorem templateCapacity (bits : List Bool) (input : Input) :
    bits.length+1 < (input.length+2)^(templateExponent bits+1) := by
  unfold templateExponent
  exact Nat.lt_log2_self.trans_le ((Nat.pow_le_pow_left (show 2 ≤ input.length+2 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))

/-- A finite bit template is in the fixed program, rather than on its
input tape. The counters scale with the original input length. -/
@[no_expose] def literalTape (bits : List Bool) : Transducer :=
  ⟨.counter ⟨0, templateExponent bits, .set 0 (.const bits.length)⟩,
    .counter ⟨0, templateExponent bits, literalBitCode 0 bits⟩⟩

theorem literalTape_output (bits : List Bool) (input : Input) :
    (literalTape bits).output input = Input.ofList bits := by
  let cap := (input.length+2)^(templateExponent bits+1)
  have room := templateCapacity bits input
  have size : (literalTape bits).lengthQuery.eval input 0 = bits.length := by
    change bits.length % cap = bits.length
    exact Nat.mod_eq_of_lt (by omega)
  apply Input.eq_of_read (by simpa only [Transducer.output,Input.ofList] using size)
  intro i
  have same : (Input.ofList bits).length = bits.length := rfl
  change ((literalTape bits).output input).read i = _
  have len : ((literalTape bits).output input).length = bits.length := size
  by_cases h : i < bits.length
  · rw [Input.read, dite_eq_left (len ▸ h)]
    change (((literalBitCode 0 bits).run (by omega : 0 < cap) input i (fun _ => ⟨0,by omega⟩)
      0).val).testBit 0 = _
    rw [literalBitCode_correct input i 0 bits _ (by omega) (by omega) (by omega) (by omega)
      (by simpa only [Nat.zero_add] using h)]
    simp only [Nat.sub_zero]
    cases (Input.ofList bits).read i <;> rfl
  · rw [Input.read, dite_eq_right (by rwa [len]), Input.read, dite_eq_right (by rwa [same])]

/-- Select a fixed bit template with a numerical Boolean query. Any
nonzero result selects the second template. -/
@[no_expose] def chooseTape (choice : Query) (left right : Transducer) : Transducer :=
  let p : Query := .arithAt .less (.counter ⟨0,1,.skip⟩) (.reindex choice (.counter ⟨0,1,.skip⟩))
  let q : Query := .arithAt .sub (.counter ⟨0,1,.set 0 (.const 1)⟩) p
  ⟨.arithAt .add (.arithAt .mul q left.lengthQuery) (.arithAt .mul p right.lengthQuery),
    .arithAt .add (.arithAt .mul q left.bitQuery) (.arithAt .mul p right.bitQuery)⟩

private theorem output_eq_of_queries (p q : Transducer) (input : Input)
    (length : p.lengthQuery.eval input 0 = q.lengthQuery.eval input 0)
    (bit : ∀ i, p.bitQuery.eval input i = q.bitQuery.eval input i) :
    p.output input = q.output input := by
  have len : (p.output input).length = (q.output input).length := length
  apply Input.eq_of_read len
  intro i
  by_cases h : i < (q.output input).length
  · rw [Input.read, dite_eq_left (show i < (p.output input).length by rwa [len]),
      Input.read, dite_eq_left h]
    exact congrArg (fun n : ℕ => n.testBit 0) (bit i)
  · rw [Input.read, dite_eq_right (show ¬i < (p.output input).length by rwa [len]),
      Input.read, dite_eq_right h]

theorem chooseTape_output (choice : Query) (left right : Transducer) (input : Input) :
    (chooseTape choice left right).output input =
      if choice.eval input 0 = 0 then left.output input else right.output input := by
  let p : Query := .arithAt .less (.counter ⟨0,1,.skip⟩) (.reindex choice (.counter ⟨0,1,.skip⟩))
  let q : Query := .arithAt .sub (.counter ⟨0,1,.set 0 (.const 1)⟩) p
  have pe (i : ℕ) : p.eval input i = if 0 < choice.eval input 0 then 1 else 0 := rfl
  have qe (i : ℕ) : q.eval input i = 1 - p.eval input i := rfl
  split
  · rename_i no
    have pp (i : ℕ) : p.eval input i = 0 := by simp [pe,no]
    have qq (i : ℕ) : q.eval input i = 1 := by simp [qe,pp]
    apply output_eq_of_queries
    · change q.eval input 0*left.lengthQuery.eval input 0 + p.eval input 0*right.lengthQuery.eval input 0 = _
      simp [pp,qq]
    · intro i
      change q.eval input i*left.bitQuery.eval input i + p.eval input i*right.bitQuery.eval input i = _
      simp [pp,qq]
  · rename_i yes
    have pp (i : ℕ) : p.eval input i = 1 := by simp [pe, Nat.pos_of_ne_zero yes]
    have qq (i : ℕ) : q.eval input i = 0 := by simp [qe,pp]
    apply output_eq_of_queries
    · change q.eval input 0*left.lengthQuery.eval input 0 + p.eval input 0*right.lengthQuery.eval input 0 = _
      simp [pp,qq]
    · intro i
      change q.eval input i*left.bitQuery.eval input i + p.eval input i*right.bitQuery.eval input i = _
      simp [pp,qq]

end DepthReduction.Uniform
