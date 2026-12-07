module

public import DepthReduction.Uniform.TerminalMergeVirtualLocal

/-! # Exact resumption of a fixed primitive counter program -/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand.Local

open Routine

variable {cap regs : ℕ}

/-- The outer physical word capacity may exceed the capacity used by this
particular instruction scope. Both sizes and the request are bounded words. -/
abbrev Env (regs cap : ℕ) := Fin cap × Fin cap × Fin cap × Registers regs cap

def Env.layout (regs cap : ℕ) : Layout cap (Env regs cap) :=
  .prod .word (.prod .word (.prod .word (.words regs)))

def Env.modulus (e : Env regs cap) : ℕ := e.1.val

def Env.position (e : Env regs cap) : ℕ := e.2.1.val

def Env.length (e : Env regs cap) : ℕ := e.2.2.1.val

def Env.values (e : Env regs cap) : Registers regs cap := e.2.2.2

def Env.set (e : Env regs cap) (i : Fin regs) (v : Fin cap) : Env regs cap :=
  (e.1,e.2.1,e.2.2.1,Function.update e.values i v)

def wrap (enough : 2 ≤ cap) (x : ℕ) : Fin cap := ⟨x % cap,Nat.mod_lt _ (by omega)⟩

def envWord (enough : 2 ≤ cap) (e : Env regs cap) (x : ℕ) : Fin cap :=
  wrap enough (x % e.modulus)

def withInput {A B : Type} (p : Routine cap A B) (a : Layout cap A) : Routine cap A (B × A) :=
  (p.carry a).mapInput fun x => (x,x)

theorem withInput_runs {A B : Type} (p : Routine cap A B) (a : Layout cap A) (t : Input)
    (x : A) (y : B) (h : p.Runs t (p.start x) y) :
    (withInput p a).Runs t ((withInput p a).start x) (y,x) :=
  mapInput_runs _ _ _ (carry_runs p a t x h)

/-- This recursive definition builds fixed instruction code from an
expression. Runtime depth does not depend on the input word values. -/
def exprRoutine (enough : 2 ≤ cap) : Expr regs → Routine cap (Env regs cap) (Fin cap)
  | .const n => pure (Env.layout regs cap) (fun e => envWord enough e n)
  | .reg i => pure (Env.layout regs cap) (fun e => e.values i)
  | .length => pure (Env.layout regs cap) (fun e => envWord enough e e.length)
  | .position => pure (Env.layout regs cap) (fun e => envWord enough e e.position)
  | .bit x =>
    let read := (bit enough).carry (Env.layout regs cap)
    seq enough (withInput (exprRoutine enough x) (Env.layout regs cap))
      (read.mapOutput fun z => envWord enough z.2 z.1.val)
  | .arith op x y =>
    let right := ((withInput (exprRoutine enough y) (Env.layout regs cap)).carry Layout.word).mapInput
      (fun z : Fin cap × Env regs cap => (z.2,z.1))
    seq enough (withInput (exprRoutine enough x) (Env.layout regs cap))
      (right.mapOutput fun z => envWord enough z.1.2 (op.eval z.2.val z.1.1.val))

def liftWord {width cap : ℕ} (widthFits : width ≤ cap) (v : Fin width) : Fin cap :=
  ⟨v.val,v.isLt.trans_le widthFits⟩

def counterEnv (enough : 2 ≤ cap) {width : ℕ} (widthFits : width < cap) (t : Input)
    (pos : ℕ) (s : Fin regs → Fin width) : Env regs cap :=
  (wrap enough width,wrap enough pos,wrap enough t.length,fun i => liftWord widthFits.le (s i))

private theorem counterEnv_word (enough : 2 ≤ cap) {width : ℕ} (positive : 0 < width)
    (widthFits : width < cap) (t : Input) (pos x : ℕ) (s : Fin regs → Fin width) :
    envWord enough (counterEnv enough widthFits t pos s) x = liftWord widthFits.le ⟨x%width,Nat.mod_lt _ positive⟩ := by
  apply Fin.ext
  simp [envWord,wrap,counterEnv,Env.modulus,Nat.mod_eq_of_lt widthFits,
    Nat.mod_eq_of_lt ((Nat.mod_lt x positive).trans widthFits),liftWord]

/-- Expressions suspend on each primitive bit instruction and agree with
the checked counter semantics after any number of oracle replies. -/
theorem exprRoutine_exact (enough : 2 ≤ cap) (e : Expr regs) {width : ℕ} (positive : 0 < width)
    (fits : width < cap) (t : Input) (pos : ℕ) (posFit : pos < cap) (lenFit : t.length < cap)
    (s : Fin regs → Fin width) :
    (exprRoutine enough e).Runs t ((exprRoutine enough e).start (counterEnv enough fits t pos s))
      (liftWord fits.le (e.eval positive t pos s)) := by
  let E := counterEnv enough fits t pos s
  induction e with
  | const n =>
    exact .done (by simpa [exprRoutine,Routine.pure,Expr.eval,E] using counterEnv_word enough positive fits t pos n s)
  | reg i => exact .done rfl
  | length =>
    exact .done (by simpa [exprRoutine,Routine.pure,Expr.eval,E,Env.length,counterEnv,wrap,Nat.mod_eq_of_lt lenFit]
      using counterEnv_word enough positive fits t pos t.length s)
  | position =>
    exact .done (by simpa [exprRoutine,Routine.pure,Expr.eval,E,Env.position,counterEnv,wrap,Nat.mod_eq_of_lt posFit]
      using counterEnv_word enough positive fits t pos pos s)
  | bit x ih =>
    let addr := liftWord fits.le (x.eval positive t pos s)
    let v := boolWord enough (t.read addr.val)
    have base := withInput_runs _ (Env.layout regs cap) t E addr ih
    have read := carry_runs (bit enough) (Env.layout regs cap) t E (bit_runs enough t addr)
    have mapped := mapOutput_runs _ (fun z : Fin cap × Env regs cap => envWord enough z.2 z.1.val) t read
    have run := seq_runs enough _ _ t base mapped
    exact (counterEnv_word enough positive fits t pos (t.read addr.val).toNat s) ▸ run
  | arith op x y h₁ h₂ =>
    let u := liftWord fits.le (x.eval positive t pos s)
    let v := liftWord fits.le (y.eval positive t pos s)
    have left := withInput_runs _ (Env.layout regs cap) t E u h₁
    have second := carry_runs _ Layout.word t u (withInput_runs _ (Env.layout regs cap) t E v h₂)
    have aligned := mapInput_runs _ (fun z : Fin cap × Env regs cap => (z.2,z.1)) t second
    have mapped := mapOutput_runs _ (fun z : (Fin cap × Env regs cap) × Fin cap =>
      envWord enough z.1.2 (op.eval z.2.val z.1.1.val)) t aligned
    have run := seq_runs enough _ _ t left mapped
    exact (counterEnv_word enough positive fits t pos (op.eval u.val v.val) s) ▸ run

/-- Compile a coded counter program with static branch and loop bodies.
A loop retains just its remaining iteration count and current body. -/
def codeRoutine (enough : 2 ≤ cap) : Code regs → Routine cap (Env regs cap) (Env regs cap)
  | .skip => pure (Env.layout regs cap) id
  | .set i e => (withInput (exprRoutine enough e) (Env.layout regs cap)).mapOutput (fun x => x.2.set i x.1)
  | .seq first next => seq enough (codeRoutine enough first) (codeRoutine enough next)
  | .branch test nonzero zero =>
    let next := (select enough (codeRoutine enough nonzero) (codeRoutine enough zero)).mapInput
      (fun z : Fin cap × Env regs cap => (decide (z.1.val ≠ 0),z.2))
    seq enough (withInput (exprRoutine enough test) (Env.layout regs cap)) next
  | .repeat count body => seq enough (withInput (exprRoutine enough count) (Env.layout regs cap))
    (loop enough (Env.layout regs cap) (codeRoutine enough body))

private theorem counterEnv_set (enough : 2 ≤ cap) {width : ℕ} (widthFits : width < cap)
    (t : Input) (pos : ℕ) (s : Fin regs → Fin width) (i : Fin regs) (v : Fin width) :
    (counterEnv enough widthFits t pos s).set i (liftWord widthFits.le v) =
      counterEnv enough widthFits t pos (Function.update s i v) := by
  have changed : Function.update (fun j => liftWord widthFits.le (s j)) i (liftWord widthFits.le v) =
      (fun j => liftWord widthFits.le (Function.update s i v j)) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]
  simp only [counterEnv,Env.set,Env.values,changed]

theorem codeRoutine_exact (enough : 2 ≤ cap) (c : Code regs) {width : ℕ} (positive : 0 < width)
    (fits : width < cap) (t : Input) (pos : ℕ) (posFit : pos < cap) (lenFit : t.length < cap)
    (s : Fin regs → Fin width) :
    (codeRoutine enough c).Runs t ((codeRoutine enough c).start (counterEnv enough fits t pos s))
      (counterEnv enough fits t pos (c.run positive t pos s)) := by
  let E := counterEnv (regs := regs) enough fits t pos
  induction c generalizing s with
  | skip => exact .done rfl
  | set i e =>
    have he := withInput_runs _ (Env.layout regs cap) t (E s) _ (exprRoutine_exact enough e positive fits t pos posFit lenFit s)
    have run := mapOutput_runs _ (fun x : Fin cap × Env regs cap => x.2.set i x.1) t he
    exact (counterEnv_set enough fits t pos s i (e.eval positive t pos s)) ▸ run
  | seq first next h₁ h₂ => exact seq_runs enough _ _ t (h₁ s) (h₂ _)
  | branch test nonzero zero yes no =>
    let value := liftWord fits.le (test.eval positive t pos s)
    let runner := select enough (codeRoutine enough nonzero) (codeRoutine enough zero)
    let page := fun z : Fin cap × Env regs cap => (decide (z.1.val ≠ 0),z.2)
    have he := withInput_runs _ (Env.layout regs cap) t (E s) value (exprRoutine_exact enough test positive fits t pos posFit lenFit s)
    by_cases h : (test.eval positive t pos s).val = 0
    · have input : runner.start (page (value,E s)) = Sum.inr ((codeRoutine enough zero).start (E s)) := by
        simp [runner,page,select,value,liftWord,h]
      have next := select_false_runs enough (codeRoutine enough nonzero) (codeRoutine enough zero) t (no s)
      rw [← input] at next
      have run := seq_runs enough _ _ t he (mapInput_runs runner page t next)
      simpa only [Code.run,ite_eq_left h,codeRoutine,runner,page,E,seq] using run
    · have input : runner.start (page (value,E s)) = Sum.inl ((codeRoutine enough nonzero).start (E s)) := by
        simp [runner,page,select,value,liftWord,h]
      have next := select_true_runs enough (codeRoutine enough nonzero) (codeRoutine enough zero) t (yes s)
      rw [← input] at next
      have run := seq_runs enough _ _ t he (mapInput_runs runner page t next)
      simpa only [Code.run,ite_eq_right h,codeRoutine,runner,page,E,seq] using run
  | «repeat» count body ih =>
    let n := liftWord fits.le (count.eval positive t pos s)
    have he := withInput_runs _ (Env.layout regs cap) t (E s) n (exprRoutine_exact enough count positive fits t pos posFit lenFit s)
    have rest := repeat_runs enough (Env.layout regs cap) (codeRoutine enough body) t E (body.run positive t pos) ih n s
    exact seq_runs enough _ _ t he rest

def counterRoutine (enough : 2 ≤ cap) (m : CounterMachine) : Routine cap (Fin cap × Fin cap) (Fin cap) :=
  ((codeRoutine enough m.program).mapInput fun x : Fin cap × Fin cap =>
    (wrap enough (m.capacity x.1.val),x.2,x.1,fun _ => zeroWord enough)).mapOutput (fun e => e.values 0)

/-- Actual fixed primitive counter program, with reads exposed one at a
time. Its entire suspended state has a fixed layout of bounded words. -/
theorem counterRoutine_exact (enough : 2 ≤ cap) (m : CounterMachine) (t : Input)
    (n i : Fin cap) (len : n.val = t.length) (fits : m.capacity t.length < cap) :
    ∃ value : Fin cap, (counterRoutine enough m).Runs t ((counterRoutine enough m).start (n,i)) value ∧
      value.val = m.eval t i.val := by
  let env := fun x : Fin cap × Fin cap =>
    (wrap enough (m.capacity x.1.val),x.2,x.1,fun _ : Fin (m.registerCount+1) => zeroWord enough)
  have exactEnv : env (n,i) = counterEnv enough fits t i.val (fun _ => ⟨0,m.capacity_pos t.length⟩) := by
    simp only [env,counterEnv,len]
    have sameLen : n = wrap enough t.length := Fin.ext (by change n.val = t.length % cap; rw [Nat.mod_eq_of_lt (len ▸ n.isLt),len])
    have pos : i = wrap enough i.val := Fin.ext (by change i.val = i.val % cap; rw [Nat.mod_eq_of_lt i.isLt])
    rw [← sameLen,← pos]
    rfl
  have h := codeRoutine_exact enough m.program (m.capacity_pos _) fits t i.val i.isLt (len ▸ n.isLt)
    (fun _ => ⟨0,m.capacity_pos t.length⟩)
  refine ⟨_,mapOutput_runs _ (fun e : Env (m.registerCount+1) cap => e.values 0) t
    (mapInput_runs _ env t (exactEnv.symm ▸ h)),rfl⟩

end DepthReduction.Uniform.VirtualOperand.Local
