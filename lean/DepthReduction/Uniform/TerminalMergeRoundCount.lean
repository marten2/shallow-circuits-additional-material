module

public import DepthReduction.Uniform.TerminalMergeFixedCompiler
public import DepthReduction.Uniform.TerminalSourceOrdinaryFrame

/-! # The source supplies the recursive round count -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript TerminalSourceOrdinaryFrame TerminalOrdinaryElimination
open TerminalSeedSerialize

private def stepCode : Code 2 :=
  .branch (.arith .less (.const 4) (.reg 1))
    (.seq (.set 1 (.arith .add (.arith .div (.arith .add (.reg 1) (.const 1)) (.const 2)) (.const 1)))
      (.set 0 (.arith .add (.reg 0) (.const 1))))
    .skip

private def cutoffMachine : CounterMachine where
  registerCount := 1
  exponent := 2
  program := .seq (.set 1 .position)
    (.seq (.repeat .position stepCode)
      (.branch (.reg 0) .skip (.set 0 (.const 1))))

/-- Given the initial bank count as position, compute the exact ordinary
round cutoff using two capped counters and a bounded repeat. -/
@[no_expose] def mergeRoundCountAt : Query := .counter cutoffMachine

private def loopState {cap : ℕ} (a b : Fin cap) (i : Fin 2) : Fin cap :=
  if i = 0 then a else b

@[simp] private theorem loopState_zero {cap : ℕ} (a b : Fin cap) : loopState a b 0 = a := rfl
@[simp] private theorem loopState_one {cap : ℕ} (a b : Fin cap) : loopState a b 1 = b := rfl

private theorem update_loopState_zero {cap : ℕ} (a b c : Fin cap) :
    Function.update (loopState a b) 0 c = loopState c b := by
  funext i
  fin_cases i <;> simp [loopState]

private theorem update_loopState_one {cap : ℕ} (a b c : Fin cap) :
    Function.update (loopState a b) 1 c = loopState a c := by
  funext i
  fin_cases i <;> simp [loopState]

private theorem step_inactive {cap : ℕ} (hc : 4 < cap) (t : Input) (i : ℕ)
    (a b : Fin cap) (stop : b.val ≤ 4) :
    stepCode.run (by omega : 0 < cap) t i (loopState a b) = loopState a b := by
  simp [stepCode,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt hc,show ¬ 4 < b.val by omega]

private theorem step_active {cap : ℕ} (hc : 4 < cap) (t : Input) (i : ℕ)
    (a b : Fin cap) (more : 4 < b.val) (roomA : a.val+1 < cap) (roomB : b.val+1 < cap) :
    stepCode.run (by omega : 0 < cap) t i (loopState a b) =
      loopState ⟨a.val+1,roomA⟩ ⟨pairCount b.val,by unfold pairCount; omega⟩ := by
  have room2 : 2 < cap := by omega
  have room1 : 1 < cap := by omega
  have divRoom : (b.val+1)/2 < cap := by omega
  have pairRoom : (b.val+1)/2+1 < cap := by omega
  simp only [stepCode,Code.run,Expr.eval,Arith.eval,loopState_one,
    Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt room1,Nat.mod_eq_of_lt room2,more,ite_true,one_ne_zero,ite_false,
    Nat.mod_eq_of_lt roomB,Nat.mod_eq_of_lt divRoom,Nat.mod_eq_of_lt pairRoom,update_loopState_one,
    loopState_zero,Nat.mod_eq_of_lt roomA,update_loopState_zero]
  rfl

private theorem loop_exact {cap : ℕ} (hc : 4 < cap) (t : Input) (i fuel : ℕ)
    (a b : Fin cap) (budget : a.val+b.val+1 < cap) (fuelFit : b.val ≤ fuel) :
    let out := (stepCode.run (by omega : 0 < cap) t i)^[fuel] (loopState a b)
    (out 0).val = a.val+passes b.val := by
  induction fuel generalizing a b with
  | zero =>
    have b0 : b.val = 0 := by omega
    simp [b0,passes]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    by_cases stop : b.val ≤ 4
    · have stay : ∀ k, (stepCode.run (by omega : 0 < cap) t i)^[k] (loopState a b) = loopState a b := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply',ih,step_inactive hc _ _ _ _ stop]
      rw [step_inactive hc _ _ _ _ stop,stay]
      change a.val = a.val + passes b.val
      rw [passes,ite_eq_left stop,Nat.add_zero]
    · have step := step_active hc t i a b (by omega) (by omega) (by omega)
      rw [step]
      have smaller : pairCount b.val < b.val := by unfold pairCount; omega
      let a' : Fin cap := ⟨a.val+1,by omega⟩
      let b' : Fin cap := ⟨pairCount b.val,by omega⟩
      change ((stepCode.run (by omega : 0 < cap) t i)^[fuel] (loopState a' b') 0).val = _
      rw [ih a' b' (by dsimp [a',b']; omega) (by dsimp [b']; omega)]
      have unfoldPass : passes b.val = passes (pairCount b.val)+1 := by rw [passes,ite_eq_right stop]
      rw [unfoldPass]
      dsimp [a',b']
      omega

theorem mergeRoundCountAt_eval (t : Input) (m : ℕ) (fits : m ≤ t.length+1) :
    mergeRoundCountAt.eval t m = max 1 (passes m) := by
  let cap := cutoffMachine.capacity t.length
  have capRoom : t.length+2 < cap := by
    change t.length+2 < (t.length+2)^3
    rw [pow_succ]
    have big : 2 ≤ (t.length+2)^2 :=
      (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _)
    have mul := Nat.mul_le_mul_right (t.length+2) big
    omega
  have hc : 4 < cap := by
    change 4 < (t.length+2)^3
    exact (by decide : 4 < 2^3).trans_le (Nat.pow_le_pow_left (by omega) _)
  have hm : m < cap := by omega
  have h0 : 0 < cap := by omega
  let zero : Fin cap := ⟨0,h0⟩
  let start : Fin cap := ⟨m,hm⟩
  have init : Function.update (fun _ : Fin 2 => zero) 1 start = loopState zero start := by
    funext j
    fin_cases j <;> simp [loopState]
  let out := (stepCode.run h0 t m)^[m] (loopState zero start)
  have value : (out 0).val = passes m := by
    have h := loop_exact hc t m m zero start (by dsimp [zero,start]; omega) (by dsimp [start]; omega)
    simpa only [out,start,zero,Nat.zero_add] using h
  have emit :
      (.branch (.reg 0) .skip (.set 0 (.const 1)) : Code 2).run h0 t m out 0 =
        if (out 0).val = 0 then (⟨1,by omega⟩ : Fin cap) else out 0 := by
    by_cases h : (out 0).val = 0 <;> simp [Code.run,Expr.eval,h,Nat.mod_eq_of_lt (by omega : 1 < cap)]
  change ((.branch (.reg 0) .skip (.set 0 (.const 1)) : Code 2).run h0 t m
    ((stepCode.run h0 t m)^[m%cap] (Function.update (fun _ => zero) 1 ⟨m%cap,Nat.mod_lt _ h0⟩)) 0).val = _
  rw [show (⟨m%cap,Nat.mod_lt _ h0⟩ : Fin cap) = start from Fin.ext (Nat.mod_eq_of_lt hm),
    Nat.mod_eq_of_lt hm,init]
  change ((.branch (.reg 0) .skip (.set 0 (.const 1)) : Code 2).run h0 t m out 0).val = _
  rw [emit]
  by_cases none : (out 0).val = 0
  · simp [none,show passes m = 0 from value.symm.trans none]
  · have positive : 1 ≤ passes m := by omega
    rw [ite_eq_right none,value,max_eq_right positive]

/-- Fixed numeric query for the ordinary compiler's runtime cutoff. -/
def ordinaryMergeRoundCount : Query :=
  .reindex mergeRoundCountAt (.arithAt .add sourceDepthQuery (smallQuery 1))

theorem ordinaryMergeRoundCount_eval {n : ℕ} (p : Program (Fin n)) :
    ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 =
      max 1 (passes (ordinaryBodyState p).chain.banks.length) := by
  let t := Input.ofList (encode p).bits
  have d : sourceDepthQuery.eval t 0 = p.length := by
    simpa only [t,encode,List.length_map] using (sourceHeader_eval (encode p) 0).2
  have fit : p.length+1 ≤ t.length+1 := by
    change p.length+1 ≤ (encode p).bits.length+1
    simp [bits,encode,putNat,putList]; omega
  have banks : (ordinaryBodyState p).chain.banks.length = p.length+1 := by
    rw [show (ordinaryBodyState p).chain.banks.length = (Elim.elimChain (orderedRelayChain p)).banks.length from rfl,
      Elim.elim_length]
    exact tapeRelayBanks_length p
  change mergeRoundCountAt.eval t (sourceDepthQuery.eval t 0+(smallQuery 1).eval t 0) = _
  rw [d,smallQuery_eval,mergeRoundCountAt_eval _ _ fit,banks]

end DepthReduction.Uniform.TerminalMergeReceiver
