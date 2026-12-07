module

public import DepthReduction.Uniform.TerminalMergeExitAxisRead
public import DepthReduction.Uniform.CounterLayout

/-! # Count controlled axes in the emitted extraction stream -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open CircuitCode SerializedScan Bank Circuit Manuscript Merge Paper.Composition ExtractionClifford
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalNamedCut

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- The selected control-axis grammar contributes at least one bit per record. -/
theorem ExitAxisCode.bits_nonempty (a : ExitAxisCode) : 0 < a.bits.length := by
  cases x : a.x <;> simp [ExitAxisCode.bits,extractionAxisClocks,x,putList,putGate,putNat]

theorem exitAxisBits_length (xs : List ExitAxisCode) : xs.length ≤ (xs.flatMap ExitAxisCode.bits).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have nonempty := a.bits_nonempty
    omega

/-- The scanner uses the same five registers as the indexed field reader,
with one extra counter for the complete records consumed. -/
def countExitAxisTick : Code 6 :=
  .branch (.arith .sub .length (.reg 0))
    (.seq (readExitAxis.place (Fin.castLEEmb (by decide : 5 ≤ 6))) (bump 5)) .skip

/-- At end of tape, the remaining loop fuel leaves all registers unchanged. -/
theorem countExitAxisTick_end {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (fits : input.length < cap) (s : Fin 6 → Fin cap) (atEnd : (s 0).val = input.length) :
    countExitAxisTick.run (by omega : 0 < cap) input pos s = s := by
  simp [countExitAxisTick,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt fits,atEnd]

private theorem countExitAxisTick_one {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (fits : input.length < cap) (a : ExitAxisCode) (front rest : List Bool) (s : Fin 6 → Fin cap)
    (tape : input = Input.ofList (front ++ a.bits ++ rest)) (atFront : (s 0).val = front.length)
    (room : (s 5).val+1 < cap) :
    let t := countExitAxisTick.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length+a.bits.length ∧ (t 5).val = (s 5).val+1 := by
  let positive : 0 < cap := by omega
  let e : Fin 5 ↪ Fin 6 := Fin.castLEEmb (by decide)
  let u := (readExitAxis.place e).run positive input pos s
  have step := readExitAxis_correct input pos large fits a front rest (s ∘ e) tape atFront
  obtain ⟨same,frame⟩ := Code.run_place e positive input pos s readExitAxis
  have cursor : (u 0).val = front.length+a.bits.length := by
    change ((u ∘ e) 0).val = _
    rw [same]
    exact step.1
  have saved : u 5 = s 5 := frame 5 (by
    intro ⟨j,hj⟩
    have bound := j.isLt
    have key := congrArg Fin.val hj
    change j.val = 5 at key
    omega)
  have inputLen : input.length = front.length+a.bits.length+rest.length := by
    rw [tape]
    simp only [Input.ofList,List.length_append]
  have go : (input.length - (s 0).val) % cap ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega),atFront]
    have nonempty := a.bits_nonempty
    omega
  have tick : countExitAxisTick.run positive input pos s = (bump 5).run positive input pos u := by
    simp only [countExitAxisTick,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt fits,ite_eq_right go]
    rfl
  rw [tick]
  simp only [bump,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt large,Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
    Function.update_self,cursor,saved,Nat.mod_eq_of_lt room,and_self]

private theorem countExitAxisTick_walk {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (fits : input.length < cap) (axes : List ExitAxisCode) (front : List Bool) (s : Fin 6 → Fin cap)
    (tape : input = Input.ofList (front ++ axes.flatMap ExitAxisCode.bits))
    (atFront : (s 0).val = front.length) (room : (s 5).val+axes.length < cap) :
    let t := (countExitAxisTick.run (by omega : 0 < cap) input pos)^[axes.length] s
    (t 0).val = input.length ∧ (t 5).val = (s 5).val+axes.length := by
  induction axes generalizing front s with
  | nil => simp [tape,atFront,Input.ofList]
  | cons a axes ih =>
    have expanded : input = Input.ofList (front ++ a.bits ++ axes.flatMap ExitAxisCode.bits) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    let u := countExitAxisTick.run (by omega : 0 < cap) input pos s
    obtain ⟨cursor,total⟩ := countExitAxisTick_one input pos large fits a front _ s expanded atFront (by
      simp only [List.length_cons] at room; omega)
    obtain ⟨finished,answer⟩ := ih (front ++ a.bits) u expanded (by simpa only [List.length_append] using cursor)
      (by rw [show (u 5).val = _ from total]; simp only [List.length_cons] at room; omega)
    simp only [List.length_cons,Function.iterate_succ_apply]
    exact ⟨finished,by rw [answer,show (u 5).val = _ from total]; omega⟩

/-- Skip the native clock header and count complete X/Z records. The query
position is ignored. -/
@[no_expose] def exitAxisCountQuery : Query := .counter ⟨5,1,
  .seq (unary 0 4) (.seq (.repeat .length countExitAxisTick) (.set 0 (.reg 5)))⟩

theorem exitAxisCountQuery_eval (header : ℕ) (axes : List ExitAxisCode) (i : ℕ) :
    exitAxisCountQuery.eval (Input.ofList (putNat header ++ axes.flatMap ExitAxisCode.bits)) i = axes.length := by
  let t := Input.ofList (putNat header ++ axes.flatMap ExitAxisCode.bits)
  let cap := (t.length+2)^2
  have large : 1 < cap := (by decide : 1 < 2^2).trans_le (Nat.pow_le_pow_left (by omega) _)
  have fits : t.length < cap := by dsimp [cap]; nlinarith
  let positive : 0 < cap := by omega
  let init : Fin 6 → Fin cap := fun _ => ⟨0,positive⟩
  let u := (unary 0 4).run positive t i init
  have tape : t = Input.ofList ([] ++ putNat header ++ axes.flatMap ExitAxisCode.bits) := rfl
  obtain ⟨atStart,_,frame⟩ := unary_correct t i large init 0 4 (by decide) [] _ header tape fits rfl
  have zeros : (u 5).val = 0 := congrArg Fin.val (frame 5 (by decide) (by decide))
  have enough : axes.length ≤ t.length := (exitAxisBits_length axes).trans (by simp [t,Input.ofList])
  obtain ⟨atEnd,value⟩ := countExitAxisTick_walk t i large fits axes (putNat header) u rfl
    (by simpa only [List.length_nil,Nat.zero_add] using atStart) (by rw [zeros]; omega)
  let v := (countExitAxisTick.run positive t i)^[axes.length] u
  have loop : (countExitAxisTick.run positive t i)^[t.length] u = v := by
    have fuel : t.length = (t.length-axes.length)+axes.length := by omega
    rw [show (countExitAxisTick.run positive t i)^[t.length] u =
      (countExitAxisTick.run positive t i)^[(t.length-axes.length)+axes.length] u from
      congrArg (fun n => (countExitAxisTick.run positive t i)^[n] u) fuel]
    rw [Function.iterate_add_apply]
    exact Function.iterate_fixed (countExitAxisTick_end t i large fits v atEnd) _
  rw [exitAxisCountQuery,Query.eval,CounterMachine.eval]
  change ((.set (0 : Fin 6) (.reg 5) : Code 6).run positive t i
    ((countExitAxisTick.run positive t i)^[t.length % cap] u) 0).val = _
  rw [Nat.mod_eq_of_lt fits,loop]
  simpa only [Code.run,Expr.eval,Function.update_self,zeros,Nat.zero_add] using value

end DepthReduction.Uniform.TerminalMergeReceiver
