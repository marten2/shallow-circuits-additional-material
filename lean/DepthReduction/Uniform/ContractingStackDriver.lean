module

public import DepthReduction.Uniform.ContractingStackArith

/-! # Layer 2B: Geometric-radix contracting stack driver (`RecFSM` → `CounterMachine`)

Compiles any recursive frame machine `RecFSM` (supporting a `callRec` instruction whose recursive
calls contract quadratically `(M' + 2)^2 ≤ M + 2`) into a SINGLE genuine `Logspace.CounterMachine`
using a single packed geometric-radix stack register `S` governed by `levelBits k₀ d`.
-/

@[expose] public section

namespace DepthReduction.Uniform.ContractingStack

open Finset

/-! ## Recursive Frame Machine (`RecFSM`) -/

/-- Flat instruction set for one recursive frame.
`callRec` invokes a recursive sub-frame with parameters read from 5 frame registers
and writes the sub-frame's return value (its register `0`) into this frame's register `0`. -/
inductive RecInstr (w : ℕ) where
  | setConst (dst : Fin w) (val : ℕ)
  | copy (dst src : Fin w)
  | loadTag (dst : Fin w)
  | loadScale (dst : Fin w)
  | loadAux (dst : Fin w)
  | loadIsBit (dst : Fin w)
  | loadPos (dst : Fin w)
  | arith (op : Arith) (dst left right : Fin w)
  | branchZero (cond : Fin w) (target : ℕ)
  | jump (target : ℕ)
  | callRec (tagReg scaleReg auxReg isBitReg posReg : Fin w)
  deriving DecidableEq

/-- A flat finite-state machine with `words + 1` working registers (register `0` is the return
value and also receives `callRec` return values) and recursive call instructions. -/
structure RecFSM where
  words : ℕ
  prog : List (RecInstr (words + 1))

namespace RecInstr

def maxConst {w : ℕ} : RecInstr w → ℕ
  | .setConst _ v => v
  | .branchZero _ tgt => tgt
  | .jump tgt => tgt
  | _ => 0

/-- Oracle-based single-instruction execution. -/
def execWith {w : ℕ} (spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (tag scale aux isBit pos pc : ℕ) (regs : Fin w → ℕ) [NeZero w] :
    RecInstr w → ℕ × (Fin w → ℕ)
  | .setConst dst val => (pc + 1, Function.update regs dst val)
  | .copy dst src => (pc + 1, Function.update regs dst (regs src))
  | .loadTag dst => (pc + 1, Function.update regs dst tag)
  | .loadScale dst => (pc + 1, Function.update regs dst scale)
  | .loadAux dst => (pc + 1, Function.update regs dst aux)
  | .loadIsBit dst => (pc + 1, Function.update regs dst isBit)
  | .loadPos dst => (pc + 1, Function.update regs dst pos)
  | .arith op dst l r => (pc + 1, Function.update regs dst (op.eval (regs l) (regs r)))
  | .branchZero c tgt => (if regs c = 0 then tgt else pc + 1, regs)
  | .jump tgt => (tgt, regs)
  | .callRec tr sr ar br pr =>
      (pc + 1, Function.update regs ⟨0, NeZero.pos w⟩
        (spec (regs tr) (regs sr) (regs ar) (regs br) (regs pr)))

end RecInstr

namespace RecFSM

/-- Maximum numeric literal or jump target appearing in `rf.prog`, plus `rf.prog.length`. -/
def maxConst (rf : RecFSM) : ℕ :=
  rf.prog.foldl (fun acc instr => max acc instr.maxConst) rf.prog.length

private theorem foldl_max_ge (init : ℕ) (xs : List (RecInstr w)) :
    init ≤ xs.foldl (fun acc instr => max acc instr.maxConst) init := by
  induction xs generalizing init with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init x.maxConst).trans (ih _)

private theorem foldl_max_mem {init : ℕ} {xs : List (RecInstr w)} {instr : RecInstr w}
    (hmem : instr ∈ xs) :
    instr.maxConst ≤ xs.foldl (fun acc i => max acc i.maxConst) init := by
  induction xs generalizing init with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.mem_cons] at hmem
    simp only [List.foldl_cons]
    rcases hmem with rfl | htail
    · exact (le_max_right init instr.maxConst).trans (foldl_max_ge _ xs)
    · exact ih htail

theorem prog_length_le_maxConst (rf : RecFSM) : rf.prog.length ≤ rf.maxConst :=
  foldl_max_ge rf.prog.length rf.prog

theorem instr_maxConst_le (rf : RecFSM) {instr : RecInstr (rf.words + 1)}
    (hmem : instr ∈ rf.prog) : instr.maxConst ≤ rf.maxConst :=
  foldl_max_mem hmem

/-- Every jump or branch target is `≤ rf.prog.length`. -/
def ValidTargets (rf : RecFSM) : Prop :=
  ∀ instr ∈ rf.prog, match instr with
    | .branchZero _ tgt => tgt ≤ rf.prog.length
    | .jump tgt => tgt ≤ rf.prog.length
    | _ => True

/-- Oracle single-step function of a `RecFSM`. Halts (fixed point) once `pc ≥ rf.prog.length`. -/
def stepWith (rf : RecFSM) (spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (tag scale aux isBit pos : ℕ) (st : ℕ × (Fin (rf.words + 1) → ℕ)) :
    ℕ × (Fin (rf.words + 1) → ℕ) :=
  match rf.prog[st.1]? with
  | some instr => instr.execWith spec tag scale aux isBit pos st.1 st.2
  | none => st

/-- Bounded oracle execution of a single frame from `pc = 0` to `pc = rf.prog.length`
in `steps` steps, staying strictly below `bound` in all registers at every step. -/
def RunsFrame (rf : RecFSM) (spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (tag scale aux isBit pos bound steps : ℕ)
    (initRegs endRegs : Fin (rf.words + 1) → ℕ) : Prop :=
  (rf.stepWith spec tag scale aux isBit pos)^[steps] (0, initRegs) = (rf.prog.length, endRegs) ∧
  (∀ k < steps, ((rf.stepWith spec tag scale aux isBit pos)^[k] (0, initRegs)).1 < rf.prog.length) ∧
  (∀ k ≤ steps, ∀ r : Fin (rf.words + 1),
    ((rf.stepWith spec tag scale aux isBit pos)^[k] (0, initRegs)).2 r < bound)

/-- Semantic contract for compiling a `RecFSM` with the geometric-radix contracting stack driver. -/
structure Implements (rf : RecFSM)
    (spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (wordExp localStepExp : ℕ) : Prop where
  wordExp_pos : 1 ≤ wordExp
  validTargets : rf.ValidTargets
  dom_bounds : ∀ tag scale aux isBit pos, Dom tag scale aux isBit pos →
    tag < (scale + 2) ^ wordExp ∧
    scale < (scale + 2) ^ wordExp ∧
    aux < (scale + 2) ^ wordExp ∧
    isBit < (scale + 2) ^ wordExp ∧
    pos < (scale + 2) ^ wordExp
  runs : ∀ tag scale aux isBit pos, Dom tag scale aux isBit pos →
    ∃ s ≤ (scale + 2) ^ localStepExp, ∃ endRegs,
      rf.RunsFrame spec tag scale aux isBit pos ((scale + 2) ^ wordExp) s (fun _ => 0) endRegs ∧
      endRegs 0 = spec tag scale aux isBit pos ∧
      (∀ k < s,
        let st := (rf.stepWith spec tag scale aux isBit pos)^[k] (0, fun _ => 0)
        ∀ tr sr ar br pr, rf.prog[st.1]? = some (.callRec tr sr ar br pr) →
          Dom (st.2 tr) (st.2 sr) (st.2 ar) (st.2 br) (st.2 pr) ∧
          (st.2 sr + 2) ^ 2 ≤ scale + 2)

end RecFSM

/-! ## General `Code` execution helpers -/

/-- Build a sequential block from a list of `Code` commands. -/
def codeSeq {r : ℕ} : List (Code r) → Code r
  | [] => .skip
  | c :: cs => .seq c (codeSeq cs)

theorem codeSeq_cons {r cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (c : Code r) (cs : List (Code r)) (regs : Fin r → Fin cap) :
    (codeSeq (c :: cs)).run hpos t pos regs =
      (codeSeq cs).run hpos t pos (c.run hpos t pos regs) := rfl

theorem codeSeq_append {r cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (cs₁ cs₂ : List (Code r)) (regs : Fin r → Fin cap) :
    (codeSeq (cs₁ ++ cs₂)).run hpos t pos regs =
      (codeSeq cs₂).run hpos t pos ((codeSeq cs₁).run hpos t pos regs) := by
  induction cs₁ generalizing regs with
  | nil => rfl
  | cons c cs₁ ih =>
    simp only [List.cons_append, codeSeq_cons, ih]

/-- Build a `Code` expression computing `(t.length + 2) ^ p` into `dst` (using `base` as scratch). -/
def setPowLenPlusTwoCode {r : ℕ} (dst base : Fin r) (p : ℕ) : Code r :=
  codeSeq ([.set base (.arith .add .length (.const 2)), .set dst (.const 1)] ++
    List.replicate p (.set dst (.arith .mul (.reg dst) (.reg base))))

theorem setPowLenPlusTwoCode_run {r cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (dst base : Fin r) (hne : dst ≠ base) (p : ℕ) (regs : Fin r → Fin cap)
    (hlen2 : t.length + 2 < cap)
    (hpow : (t.length + 2) ^ p < cap) :
    let regs' := (setPowLenPlusTwoCode dst base p).run hpos t pos regs
    (regs' dst).val = (t.length + 2) ^ p ∧
    (∀ i, i ≠ dst → i ≠ base → regs' i = regs i) := by
  unfold setPowLenPlusTwoCode
  rw [codeSeq_append]
  have h2_lt : 2 < cap := by omega
  have h1_lt : 1 < cap := by omega
  have ht_lt : t.length < cap := by omega
  let r0 := (codeSeq [.set base (.arith .add .length (.const 2)), .set dst (.const 1)]).run
    hpos t pos regs
  have hr0_base : (r0 base).val = t.length + 2 := by
    simp only [r0, codeSeq, Code.run, Expr.eval, Function.update_of_ne hne.symm,
      Function.update_self, Arith.eval, Nat.mod_eq_of_lt ht_lt, Nat.mod_eq_of_lt h2_lt,
      Nat.mod_eq_of_lt hlen2]
  have hr0_dst : (r0 dst).val = 1 := by
    simp only [r0, codeSeq, Code.run, Expr.eval, Function.update_self, Nat.mod_eq_of_lt h1_lt]
  have hr0_pres : ∀ i, i ≠ dst → i ≠ base → r0 i = regs i := by
    intro i hd hb
    simp only [r0, codeSeq, Code.run, Function.update_of_ne hd, Function.update_of_ne hb]
  -- Induct on k ≤ p
  have hloop : ∀ k ≤ p,
      let rk := (codeSeq (List.replicate k (.set dst (.arith .mul (.reg dst) (.reg base))))).run
        hpos t pos r0
      (rk dst).val = (t.length + 2) ^ k ∧
      (rk base).val = t.length + 2 ∧
      (∀ i, i ≠ dst → rk i = r0 i) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨hr0_dst, hr0_base, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨hd, hb, hp⟩ := ih (Nat.le_of_succ_le hk)
      rw [List.replicate_succ', codeSeq_append]
      let rk := (codeSeq (List.replicate k (.set dst (.arith .mul (.reg dst) (.reg base))))).run
        hpos t pos r0
      have hpow_le : (t.length + 2) ^ (k + 1) ≤ (t.length + 2) ^ p :=
        Nat.pow_le_pow_right (by omega) hk
      have hpow_lt : (t.length + 2) ^ (k + 1) < cap := lt_of_le_of_lt hpow_le hpow
      have hmul : (t.length + 2) ^ k * (t.length + 2) = (t.length + 2) ^ (k + 1) :=
        (Nat.pow_succ _ _).symm
      refine ⟨?_, ?_, ?_⟩
      · simp only [codeSeq, Code.run, Expr.eval, Function.update_self, Arith.eval]
        change ((rk dst).val * (rk base).val) % cap = _
        rw [hd, hb, hmul, Nat.mod_eq_of_lt hpow_lt]
      · simp only [codeSeq, Code.run, Function.update_of_ne hne.symm]
        exact hb
      · intro i hi
        simp only [codeSeq, Code.run, Function.update_of_ne hi]
        exact hp i hi
  obtain ⟨hd, _, hp⟩ := hloop p (le_refl p)
  exact ⟨hd, fun i hi1 hi2 => by rw [hp i hi1, hr0_pres i hi1 hi2]⟩

/-! ## Unary header scanner (`headerInput scale₀ aux₀`) -/

/-- Scan consecutive `true` bits starting at `offsetExpr` using `cnt` and `flag` registers. -/
def scanUnaryCode {r : ℕ} (cnt flag : Fin r) (offsetExpr : Expr r) : Code r :=
  codeSeq
    [ .set cnt (.const 0),
      .set flag (.const 1),
      .repeat .length
        (.branch (.reg flag)
          (.branch (.bit (.arith .add offsetExpr (.reg cnt)))
            (.set cnt (.arith .add (.reg cnt) (.const 1)))
            (.set flag (.const 0)))
          .skip) ]

/-- Correctness of `scanUnaryCode` when `t` has `val` ones followed by a zero starting at `off`. -/
theorem scanUnaryCode_run {r cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (cnt flag : Fin r) (hne : cnt ≠ flag) (offsetExpr : Expr r) (off val : ℕ)
    (regs : Fin r → Fin cap)
    (hoff_eval : ∀ r' : Fin r → Fin cap,
      (∀ i, i ≠ cnt → i ≠ flag → r' i = regs i) → (offsetExpr.eval hpos t pos r').val = off)
    (h1_lt : 1 < cap)
    (hlen_lt : t.length < cap)
    (hbound : off + val < cap)
    (hval_le : val + 1 ≤ t.length)
    (hones : ∀ j < val, t.read (off + j) = true)
    (hzero : t.read (off + val) = false) :
    let regs' := (scanUnaryCode cnt flag offsetExpr).run hpos t pos regs
    (regs' cnt).val = val ∧
    (∀ i, i ≠ cnt → i ≠ flag → regs' i = regs i) := by
  unfold scanUnaryCode
  let body : Code r :=
    .branch (.reg flag)
      (.branch (.bit (.arith .add offsetExpr (.reg cnt)))
        (.set cnt (.arith .add (.reg cnt) (.const 1)))
        (.set flag (.const 0)))
      .skip
  let r0 := Function.update (Function.update regs cnt ⟨0, hpos⟩) flag ⟨1, h1_lt⟩
  have hinit :
      (codeSeq [.set cnt (.const 0), .set flag (.const 1)]).run hpos t pos regs = r0 := by
    funext i
    simp only [codeSeq, Code.run, Expr.eval, r0]
    by_cases hf : i = flag
    · subst hf; simp [Fin.ext_iff, Nat.mod_eq_of_lt h1_lt]
    · by_cases hc : i = cnt
      · subst hc; simp [Function.update_of_ne hf, Fin.ext_iff]
      · simp [Function.update_of_ne hf, Function.update_of_ne hc]
  have hstep_inv : ∀ k ≤ t.length,
      let rk := (body.run hpos t pos)^[k] r0
      (rk cnt).val = min k val ∧
      (rk flag).val = (if k ≤ val then 1 else 0) ∧
      (∀ i, i ≠ cnt → i ≠ flag → rk i = regs i) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [r0, Function.update_of_ne hne]
      · simp [r0]
      · intro i hc hf; simp [r0, Function.update_of_ne hc, Function.update_of_ne hf]
    | succ k ih =>
      obtain ⟨hcnt, hflag, hpres⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      set rk := (body.run hpos t pos)^[k] r0
      have hoff_rk : (offsetExpr.eval hpos t pos rk).val = off := hoff_eval rk hpres
      by_cases hlt : k < val
      · have hle : k ≤ val := Nat.le_of_lt hlt
        have hmin : min k val = k := Nat.min_eq_left hle
        have hflag1 : (rk flag).val = 1 := by simpa [hle] using hflag
        have hcnt_k : (rk cnt).val = k := by simpa [hmin] using hcnt
        have hadd_lt : off + k < cap := by omega
        have hk1_lt : k + 1 < cap := by omega
        have hbit : t.read (off + k) = true := hones k hlt
        have hbody : body.run hpos t pos rk = Function.update rk cnt ⟨k + 1, hk1_lt⟩ := by
          dsimp only [body]
          simp only [Code.run, Expr.eval, Arith.eval]
          have hc1 : (rk flag).val ≠ 0 := by rw [hflag1]; decide
          have hc2 : (t.read (((offsetExpr.eval hpos t pos rk).val + (rk cnt).val) % cap)).toNat % cap ≠ 0 := by
            rw [hoff_rk, hcnt_k, Nat.mod_eq_of_lt hadd_lt, hbit, Bool.toNat_true,
              Nat.mod_eq_of_lt h1_lt]; decide
          simp only [hc1, hc2, ite_false]
          congr 1
          apply Fin.ext
          dsimp only
          rw [hcnt_k, Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt hk1_lt]
        rw [hbody]
        refine ⟨?_, ?_, ?_⟩
        · simp [Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
        · have hle' : k + 1 ≤ val := Nat.succ_le_of_lt hlt
          simp [Function.update_of_ne hne.symm, hflag1, hle']
        · intro i hc hf
          rw [Function.update_of_ne hc]
          exact hpres i hc hf
      · by_cases heq : k = val
        · have hle : k ≤ val := by omega
          have hflag1 : (rk flag).val = 1 := by simpa [hle] using hflag
          have hcnt_v : (rk cnt).val = val := by rw [hcnt, heq, Nat.min_self]
          have hbody : body.run hpos t pos rk = Function.update rk flag ⟨0, hpos⟩ := by
            dsimp only [body]
            simp only [Code.run, Expr.eval, Arith.eval]
            have hc1 : (rk flag).val ≠ 0 := by rw [hflag1]; decide
            have hc2 : (t.read (((offsetExpr.eval hpos t pos rk).val + (rk cnt).val) % cap)).toNat % cap = 0 := by
              rw [hoff_rk, hcnt_v, Nat.mod_eq_of_lt hbound, hzero, Bool.toNat_false, Nat.zero_mod]
            simp only [hc1, hc2, ite_false, ite_true]
            congr 1
          rw [hbody]
          refine ⟨?_, ?_, ?_⟩
          · rw [Function.update_of_ne hne, hcnt_v, heq, Nat.min_eq_right (Nat.le_succ val)]
          · have hnotle : ¬ k + 1 ≤ val := by omega
            simp [hnotle]
          · intro i hc hf
            rw [Function.update_of_ne hf]
            exact hpres i hc hf
        · have hgt : ¬ k ≤ val := by omega
          have hgt' : ¬ k + 1 ≤ val := by omega
          have hflag0 : (rk flag).val = 0 := by simpa [hgt] using hflag
          have hbody : body.run hpos t pos rk = rk := by
            dsimp only [body]; simp [Code.run, Expr.eval, hflag0]
          rw [hbody]
          refine ⟨?_, ?_, hpres⟩
          · rw [hcnt]; omega
          · simpa [hgt'] using hflag0
  have hfull : (codeSeq [.set cnt (.const 0), .set flag (.const 1), .repeat .length body]).run
      hpos t pos regs = (body.run hpos t pos)^[t.length] r0 := by
    have hsep : codeSeq [.set cnt (.const 0), .set flag (.const 1), .repeat .length body] =
        codeSeq ([.set cnt (.const 0), .set flag (.const 1)] ++ [.repeat .length body]) := rfl
    rw [hsep, codeSeq_append, hinit]
    simp only [codeSeq, Code.run, Expr.eval, Nat.mod_eq_of_lt hlen_lt]
  rw [hfull]
  obtain ⟨hcnt, _, hpres⟩ := hstep_inv t.length (le_refl _)
  exact ⟨by rw [hcnt]; omega, hpres⟩

/-! ## Computing `k₀ = Nat.clog 2 (scale₀ + 2)` and geometric radix `2 ^ (E * levelBits k₀ d)` -/

/-- Compute `k₀ = Nat.clog 2 (rScale + 2)` into `rK0` using `rPow` and `rTarget` as scratch. -/
def computeK0Code {r : ℕ} (rScale rK0 rPow rTarget : Fin r) : Code r :=
  codeSeq
    [ .set rK0 (.const 0),
      .set rPow (.const 1),
      .set rTarget (.arith .add (.reg rScale) (.const 2)),
      .repeat (.reg rTarget)
        (.branch (.arith .less (.reg rPow) (.reg rTarget))
          (codeSeq
            [ .set rPow (.arith .mul (.reg rPow) (.const 2)),
              .set rK0 (.arith .add (.reg rK0) (.const 1)) ])
          .skip) ]

theorem computeK0Code_run {r cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (rScale rK0 rPow rTarget : Fin r)
    (hnd : [rScale, rK0, rPow, rTarget].Nodup)
    (regs : Fin r → Fin cap)
    (hbound : 2 * ((regs rScale).val + 2) < cap) :
    let regs' := (computeK0Code rScale rK0 rPow rTarget).run hpos t pos regs
    (regs' rK0).val = Nat.clog 2 ((regs rScale).val + 2) ∧
    (∀ i, i ≠ rK0 → i ≠ rPow → i ≠ rTarget → regs' i = regs i) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hs_k, hs_p, hs_t⟩, ⟨hk_p, hk_t⟩, ⟨hp_t, _⟩⟩ := hnd
  let M := (regs rScale).val
  let tgt := M + 2
  let k0 := Nat.clog 2 tgt
  have h2_lt : 2 < cap := by omega
  have h1_lt : 1 < cap := by omega
  have htgt_lt : tgt < cap := by omega
  have hpow_k0_le : 2 ^ k0 ≤ 2 * tgt := two_pow_clog_le M
  have hk0_le_tgt : k0 ≤ tgt := by
    have h1 : Nat.clog 2 (M + 2) ≤ M + 1 := clog_succ_le_self (M + 1)
    change Nat.clog 2 (M + 2) ≤ M + 2
    omega
  unfold computeK0Code
  let body : Code r :=
    .branch (.arith .less (.reg rPow) (.reg rTarget))
      (codeSeq [.set rPow (.arith .mul (.reg rPow) (.const 2)),
                .set rK0 (.arith .add (.reg rK0) (.const 1))])
      .skip
  set r0 := (codeSeq [.set rK0 (.const 0), .set rPow (.const 1),
    .set rTarget (.arith .add (.reg rScale) (.const 2))]).run hpos t pos regs
  have hr0_k : (r0 rK0).val = 0 := by
    simp [r0, codeSeq, Code.run, Expr.eval, Function.update_of_ne hk_t, Function.update_of_ne hk_p]
  have hr0_p : (r0 rPow).val = 1 := by
    simp [r0, codeSeq, Code.run, Expr.eval, Function.update_of_ne hp_t, Nat.mod_eq_of_lt h1_lt]
  have hr0_t : (r0 rTarget).val = tgt := by
    simp [r0, codeSeq, Code.run, Expr.eval, Arith.eval, Function.update_of_ne hs_p,
      Function.update_of_ne hs_k, Nat.mod_eq_of_lt h2_lt, Nat.mod_eq_of_lt htgt_lt, tgt, M]
  have hr0_pres : ∀ i, i ≠ rK0 → i ≠ rPow → i ≠ rTarget → r0 i = regs i := by
    intro i h1 h2 h3
    simp [r0, codeSeq, Code.run, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3]
  have hloop : ∀ j ≤ tgt,
      let rj := (body.run hpos t pos)^[j] r0
      (rj rK0).val = min j k0 ∧
      (rj rPow).val = 2 ^ (min j k0) ∧
      (rj rTarget).val = tgt ∧
      (∀ i, i ≠ rK0 → i ≠ rPow → i ≠ rTarget → rj i = regs i) := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨by simpa using hr0_k, by simpa using hr0_p, hr0_t, hr0_pres⟩
    | succ j ih =>
      obtain ⟨hk, hp, ht, hpr⟩ := ih (Nat.le_of_succ_le hj)
      rw [Function.iterate_succ_apply']
      set rj := (body.run hpos t pos)^[j] r0
      by_cases hlt : j < k0
      · have hmin : min j k0 = j := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hmin' : min (j + 1) k0 = j + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hlt)
        have hpow_lt_tgt : 2 ^ j < tgt := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
        have hpow_succ_lt : 2 ^ (j + 1) < cap := by
          have : 2 ^ (j + 1) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hlt)
          omega
        have hj1_lt : j + 1 < cap := by omega
        have hk_j : (rj rK0).val = j := by simpa [hmin] using hk
        have hp_j : (rj rPow).val = 2 ^ j := by simpa [hmin] using hp
        have hbody : body.run hpos t pos rj =
            Function.update (Function.update rj rPow ⟨2 ^ (j + 1), hpow_succ_lt⟩)
              rK0 ⟨j + 1, hj1_lt⟩ := by
          dsimp only [body]
          have hc : ((Expr.arith .less (.reg rPow) (.reg rTarget)).eval hpos t pos rj).val ≠ 0 := by
            simp only [Expr.eval, Arith.eval, hp_j, ht, hpow_lt_tgt, ite_true, Nat.mod_eq_of_lt h1_lt]
            decide
          simp only [Code.run, hc, ite_false]
          simp only [codeSeq, Code.run, Expr.eval, Arith.eval]
          funext i
          by_cases hi1 : i = rK0
          · subst hi1
            apply Fin.ext
            simp [Function.update_of_ne hk_p, hk_j, Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt hj1_lt]
          · by_cases hi2 : i = rPow
            · subst hi2
              apply Fin.ext
              simp [Function.update_of_ne hi1, hp_j, Nat.mod_eq_of_lt h2_lt,
                show 2 ^ j * 2 = 2 ^ (j + 1) from (Nat.pow_succ _ _).symm,
                Nat.mod_eq_of_lt hpow_succ_lt]
            · simp [Function.update_of_ne hi1, Function.update_of_ne hi2]
        rw [hbody]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [hmin']
        · simp [Function.update_of_ne (Ne.symm hk_p), hmin']
        · rw [Function.update_of_ne (Ne.symm hk_t), Function.update_of_ne (Ne.symm hp_t)]; exact ht
        · intro i h1 h2 h3
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hpr i h1 h2 h3
      · have hge : k0 ≤ j := by omega
        have hmin : min j k0 = k0 := Nat.min_eq_right hge
        have hmin' : min (j + 1) k0 = k0 := Nat.min_eq_right (by omega)
        have hpow_ge_tgt : tgt ≤ 2 ^ k0 := Nat.le_pow_clog (by decide) tgt
        have hp_k : (rj rPow).val = 2 ^ k0 := by simpa [hmin] using hp
        have hnotlt : ¬ 2 ^ k0 < tgt := by omega
        have hbody : body.run hpos t pos rj = rj := by
          simp [body, Code.run, Expr.eval, Arith.eval, hp_k, ht, hnotlt]
        rw [hbody]
        exact ⟨by rw [hk, hmin, hmin'], by rw [hp, hmin, hmin'], ht, hpr⟩
  have hfull : (codeSeq [.set rK0 (.const 0), .set rPow (.const 1),
      .set rTarget (.arith .add (.reg rScale) (.const 2)), .repeat (.reg rTarget) body]).run
      hpos t pos regs = (body.run hpos t pos)^[tgt] r0 := by
    have hsep : codeSeq [.set rK0 (.const 0), .set rPow (.const 1),
        .set rTarget (.arith .add (.reg rScale) (.const 2)), .repeat (.reg rTarget) body] =
      codeSeq ([.set rK0 (.const 0), .set rPow (.const 1),
        .set rTarget (.arith .add (.reg rScale) (.const 2))] ++ [.repeat (.reg rTarget) body]) := rfl
    rw [hsep, codeSeq_append]
    change (codeSeq [.repeat (.reg rTarget) body]).run hpos t pos r0 = _
    simp only [codeSeq, Code.run, Expr.eval, hr0_t]
  rw [hfull]
  obtain ⟨hk, _, _, hpr⟩ := hloop tgt (le_refl tgt)
  exact ⟨by rw [hk]; exact Nat.min_eq_right hk0_le_tgt, hpr⟩

/-- Compute `rH := levelBits rK0 rDepth` and `rB := 2 ^ (E * rH)`. -/
def computeRadixCode {r : ℕ} (rK0 rDepth rH rB : Fin r) (E : ℕ) : Code r :=
  codeSeq
    [ .set rH (.reg rK0),
      .repeat (.reg rDepth)
        (.set rH (.arith .div (.arith .add (.reg rH) (.const 1)) (.const 2))),
      .set rB (.const 1),
      .repeat (.arith .mul (.const E) (.reg rH))
        (.set rB (.arith .mul (.reg rB) (.const 2))) ]

theorem computeRadixCode_run {r cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (rK0 rDepth rH rB : Fin r) (E : ℕ)
    (hnd : [rK0, rDepth, rH, rB].Nodup)
    (regs : Fin r → Fin cap)
    (h2_lt : 2 < cap)
    (hE_lt : E < cap)
    (hK1_lt : (regs rK0).val + 1 < cap)
    (hEK_lt : E * (regs rK0).val < cap)
    (hpow_lt : 2 ^ (E * levelBits (regs rK0).val (regs rDepth).val) < cap) :
    let regs' := (computeRadixCode rK0 rDepth rH rB E).run hpos t pos regs
    (regs' rH).val = levelBits (regs rK0).val (regs rDepth).val ∧
    (regs' rB).val = 2 ^ (E * levelBits (regs rK0).val (regs rDepth).val) ∧
    (∀ i, i ≠ rH → i ≠ rB → regs' i = regs i) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hk_d, hk_h, hk_b⟩, ⟨hd_h, hd_b⟩, ⟨hh_b, _⟩⟩ := hnd
  let k0 := (regs rK0).val
  let d := (regs rDepth).val
  have h1_lt : 1 < cap := by omega
  unfold computeRadixCode
  let hStep : Code r := .set rH (.arith .div (.arith .add (.reg rH) (.const 1)) (.const 2))
  let bStep : Code r := .set rB (.arith .mul (.reg rB) (.const 2))
  -- Phase 1: compute levelBits k0 d into rH
  set r1 := Function.update regs rH (regs rK0)
  have hphase1 : ∀ j,
      let rj := (hStep.run hpos t pos)^[j] r1
      (rj rH).val = levelBits k0 j ∧
      (∀ i, i ≠ rH → rj i = regs i) := by
    intro j
    induction j with
    | zero =>
      exact ⟨by simp [r1, k0], fun i hi => by simp [r1, Function.update_of_ne hi]⟩
    | succ j ih =>
      obtain ⟨hh, hpr⟩ := ih
      rw [Function.iterate_succ_apply']
      set rj := (hStep.run hpos t pos)^[j] r1
      have hlb_le : levelBits k0 j ≤ k0 := levelBits_le_self k0 j
      have hadd_lt : levelBits k0 j + 1 < cap := by omega
      have hdiv_lt : (levelBits k0 j + 1) / 2 < cap :=
        lt_of_le_of_lt (Nat.div_le_self _ _) hadd_lt
      have hbody : hStep.run hpos t pos rj = Function.update rj rH ⟨halfCeil (levelBits k0 j), hdiv_lt⟩ := by
        funext i
        dsimp only [hStep]
        simp only [Code.run, Expr.eval, Arith.eval, hh, Nat.mod_eq_of_lt h1_lt,
          Nat.mod_eq_of_lt h2_lt, Nat.mod_eq_of_lt hadd_lt, halfCeil]
        by_cases hi : i = rH
        · subst hi
          apply Fin.ext
          simp [Nat.mod_eq_of_lt hdiv_lt]
        · simp [Function.update_of_ne hi]
      rw [hbody]
      refine ⟨?_, ?_⟩
      · simp [levelBits_succ]
      · intro i hi
        rw [Function.update_of_ne hi]
        exact hpr i hi
  set r2 := (hStep.run hpos t pos)^[d] r1
  obtain ⟨hr2_h, hr2_pres⟩ := hphase1 d
  -- Phase 2: compute 2 ^ (E * levelBits k0 d) into rB
  set r3 := Function.update r2 rB ⟨1, h1_lt⟩
  let steps := E * levelBits k0 d
  have hsteps_lt : steps < cap :=
    lt_of_le_of_lt (Nat.mul_le_mul_left E (levelBits_le_self k0 d)) hEK_lt
  have hphase2 : ∀ j ≤ steps,
      let rj := (bStep.run hpos t pos)^[j] r3
      (rj rB).val = 2 ^ j ∧
      (∀ i, i ≠ rB → rj i = r2 i) := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨by simp [r3], fun i hi => by simp [r3, Function.update_of_ne hi]⟩
    | succ j ih =>
      obtain ⟨hb, hpr⟩ := ih (Nat.le_of_succ_le hj)
      rw [Function.iterate_succ_apply']
      set rj := (bStep.run hpos t pos)^[j] r3
      have hp_lt : 2 ^ (j + 1) < cap :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hj) hpow_lt
      have hbody : bStep.run hpos t pos rj = Function.update rj rB ⟨2 ^ (j + 1), hp_lt⟩ := by
        funext i
        dsimp only [bStep]
        simp only [Code.run, Expr.eval, Arith.eval, hb, Nat.mod_eq_of_lt h2_lt,
          show 2 ^ j * 2 = 2 ^ (j + 1) from (Nat.pow_succ _ _).symm]
        by_cases hi : i = rB
        · subst hi
          apply Fin.ext
          simp [Nat.mod_eq_of_lt hp_lt]
        · simp [Function.update_of_ne hi]
      rw [hbody]
      refine ⟨by simp, fun i hi => ?_⟩
      rw [Function.update_of_ne hi]
      exact hpr i hi
  obtain ⟨hr4_b, hr4_pres⟩ := hphase2 steps (le_refl steps)
  have hfull : (codeSeq [.set rH (.reg rK0), .repeat (.reg rDepth) hStep, .set rB (.const 1),
      .repeat (.arith .mul (.const E) (.reg rH)) bStep]).run hpos t pos regs =
      (bStep.run hpos t pos)^[steps] r3 := by
    have hr1_d : (r1 rDepth).val = d := by simp [r1, Function.update_of_ne hd_h, d]
    have hr3_eq : Function.update r2 rB ⟨1 % cap, Nat.mod_lt 1 hpos⟩ = r3 := by
      funext i
      by_cases hi : i = rB
      · subst hi
        apply Fin.ext
        simp [r3, Nat.mod_eq_of_lt h1_lt]
      · simp [r3, Function.update_of_ne hi]
    have hr3_h : (r3 rH).val = levelBits k0 d := by
      rw [show r3 rH = r2 rH from Function.update_of_ne hh_b _ _]
      exact hr2_h
    simp only [codeSeq, Code.run, Expr.eval, Arith.eval]
    change (bStep.run hpos t pos)^[((E % cap * (Function.update ((hStep.run hpos t pos)^[(r1 rDepth).val] r1) rB
        ⟨1 % cap, Nat.mod_lt 1 hpos⟩ rH).val) % cap)]
        (Function.update ((hStep.run hpos t pos)^[(r1 rDepth).val] r1) rB ⟨1 % cap, Nat.mod_lt 1 hpos⟩) = _
    rw [hr1_d]
    change (bStep.run hpos t pos)^[((E % cap * (Function.update r2 rB ⟨1 % cap, Nat.mod_lt 1 hpos⟩ rH).val) % cap)]
        (Function.update r2 rB ⟨1 % cap, Nat.mod_lt 1 hpos⟩) = _
    rw [hr3_eq, hr3_h, Nat.mod_eq_of_lt hE_lt, Nat.mod_eq_of_lt hsteps_lt]
  rw [hfull]
  refine ⟨?_, hr4_b, ?_⟩
  · rw [hr4_pres rH hh_b]; exact hr2_h
  · intro i hiH hiB; rw [hr4_pres i hiB]; exact hr2_pres i hiH

/-! ## Stack frame push and pop in base `B` -/

/-- Push a list of frame registers onto `rStack` in base `rB`. -/
def pushRegsCode {r : ℕ} (rStack rB : Fin r) (frameRegs : List (Fin r)) : Code r :=
  codeSeq (frameRegs.map fun reg =>
    .set rStack (.arith .add (.arith .mul (.reg rStack) (.reg rB)) (.reg reg)))

/-- Pop a list of frame registers from `rStack` in base `rB` (caller passes `frameRegs.reverse`). -/
def popRegsCode {r : ℕ} (rStack rB : Fin r) (revFrameRegs : List (Fin r)) : Code r :=
  codeSeq (revFrameRegs.flatMap fun reg =>
    [ .set reg (.arith .mod (.reg rStack) (.reg rB)),
      .set rStack (.arith .div (.reg rStack) (.reg rB)) ])

theorem pushRegsCode_run {r cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (rStack rB : Fin r) (frameRegs : List (Fin r))
    (hS_ne_B : rStack ≠ rB)
    (hS_not_mem : rStack ∉ frameRegs)
    (regs : Fin r → Fin cap)
    (capS : ℕ)
    (hS_lt : (regs rStack).val < capS)
    (hframe_lt : ∀ reg ∈ frameRegs, (regs reg).val < (regs rB).val)
    (hprod_le : capS * (regs rB).val ^ frameRegs.length ≤ cap) :
    let regs' := (pushRegsCode rStack rB frameRegs).run hpos t pos regs
    (regs' rStack).val = encodeWords (regs rB).val (regs rStack).val
      (frameRegs.map fun reg => (regs reg).val) ∧
    (∀ i, i ≠ rStack → regs' i = regs i) := by
  induction frameRegs generalizing regs capS with
  | nil =>
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons reg rest ih =>
    simp only [List.mem_cons, not_or] at hS_not_mem
    have hreg_lt : (regs reg).val < (regs rB).val := hframe_lt reg (by simp)
    have hmul_lt : (regs rStack).val * (regs rB).val + (regs reg).val < capS * (regs rB).val := by
      calc (regs rStack).val * (regs rB).val + (regs reg).val
        < (regs rStack).val * (regs rB).val + (regs rB).val := Nat.add_lt_add_left hreg_lt _
        _ = ((regs rStack).val + 1) * (regs rB).val := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ capS * (regs rB).val := Nat.mul_le_mul_right _ hS_lt
    have hB_pos : 0 < (regs rB).val := lt_of_le_of_lt (Nat.zero_le _) hreg_lt
    have hpow_pos : 0 < (regs rB).val ^ rest.length := Nat.pow_pos hB_pos
    have hstep_le : capS * (regs rB).val ≤ cap := by
      calc capS * (regs rB).val
        ≤ capS * (regs rB).val * (regs rB).val ^ rest.length := Nat.le_mul_of_pos_right _ hpow_pos
        _ = capS * (regs rB).val ^ (rest.length + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ']
        _ ≤ cap := by simpa [List.length_cons] using hprod_le
    have hnext_lt : (regs rStack).val * (regs rB).val + (regs reg).val < cap :=
      lt_of_lt_of_le hmul_lt hstep_le
    have hprod_lt : (regs rStack).val * (regs rB).val < cap := by omega
    let r1 := Code.run hpos t pos
      (.set rStack (.arith .add (.arith .mul (.reg rStack) (.reg rB)) (.reg reg))) regs
    have hr1_S : (r1 rStack).val = (regs rStack).val * (regs rB).val + (regs reg).val := by
      simp only [r1, Code.run, Expr.eval, Arith.eval, Function.update_self,
        Nat.mod_eq_of_lt hprod_lt, Nat.mod_eq_of_lt hnext_lt]
    have hr1_pres : ∀ i, i ≠ rStack → r1 i = regs i := fun i hi => by
      simp only [r1, Code.run, Function.update_of_ne hi]
    have hr1_B : (r1 rB).val = (regs rB).val := congrArg Fin.val (hr1_pres rB hS_ne_B.symm)
    have hrest_lt : ∀ x ∈ rest, (r1 x).val < (r1 rB).val := by
      intro x hx
      have hxne : x ≠ rStack := fun h => hS_not_mem.2 (h ▸ hx)
      rw [hr1_pres x hxne, hr1_B]
      exact hframe_lt x (by simp [hx])
    have hprod_rest : (capS * (regs rB).val) * (r1 rB).val ^ rest.length ≤ cap := by
      rw [hr1_B, Nat.mul_assoc, ← Nat.pow_succ']
      simpa [List.length_cons] using hprod_le
    obtain ⟨hS_end, hpres_end⟩ := ih hS_not_mem.2 r1 (capS * (regs rB).val)
      (by rw [hr1_S]; exact hmul_lt) hrest_lt hprod_rest
    have hstep_eq : (pushRegsCode rStack rB (reg :: rest)).run hpos t pos regs =
        (pushRegsCode rStack rB rest).run hpos t pos r1 := rfl
    rw [hstep_eq]
    refine ⟨?_, ?_⟩
    · rw [hS_end, hr1_B, hr1_S]
      have hmap : rest.map (fun x => (r1 x).val) = rest.map (fun x => (regs x).val) := by
        apply List.map_congr_left
        intro x hx
        have hxne : x ≠ rStack := fun h => hS_not_mem.2 (h ▸ hx)
        rw [hr1_pres x hxne]
      rw [hmap]
      rfl
    · intro i hi
      rw [hpres_end i hi, hr1_pres i hi]

theorem popRegsCode_run {r cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (rStack rB : Fin r) (frameRegs : List (Fin r))
    (hS_ne_B : rStack ≠ rB)
    (hS_not_mem : rStack ∉ frameRegs)
    (hB_not_mem : rB ∉ frameRegs)
    (hnd : frameRegs.Nodup)
    (regs : Fin r → Fin cap)
    (S0 : ℕ) (vals : Fin r → ℕ)
    (hB_pos : 0 < (regs rB).val)
    (hvals_lt : ∀ reg ∈ frameRegs, vals reg < (regs rB).val)
    (hS_eq : (regs rStack).val = encodeWords (regs rB).val S0 (frameRegs.map vals)) :
    let regs' := (popRegsCode rStack rB frameRegs.reverse).run hpos t pos regs
    (regs' rStack).val = S0 ∧
    (∀ reg ∈ frameRegs, (regs' reg).val = vals reg) ∧
    (∀ i, i ≠ rStack → i ∉ frameRegs → regs' i = regs i) := by
  induction frameRegs generalizing regs S0 with
  | nil =>
    refine ⟨by simpa [popRegsCode, codeSeq, Code.run, encodeWords] using hS_eq,
      (fun _ h => by cases h), fun _ _ _ => rfl⟩
  | cons reg rest ih =>
    simp only [List.mem_cons, not_or] at hS_not_mem hB_not_mem
    simp only [List.nodup_cons] at hnd
    have hreg_lt : vals reg < (regs rB).val := hvals_lt reg (by simp)
    have hreg_lt_cap : vals reg < cap := lt_trans hreg_lt (regs rB).isLt
    have hS1_eq : encodeWords (regs rB).val S0 ((reg :: rest).map vals) =
        encodeWords (regs rB).val (S0 * (regs rB).val + vals reg) (rest.map vals) := rfl
    rw [hS1_eq] at hS_eq
    unfold popRegsCode
    rw [List.reverse_cons, List.flatMap_append, codeSeq_append]
    -- First pop `rest.reverse`
    obtain ⟨hmid_S, hmid_rest, hmid_pres⟩ := ih hS_not_mem.2 hB_not_mem.2 hnd.2 regs
      (S0 * (regs rB).val + vals reg) hB_pos (fun x hx => hvals_lt x (by simp [hx])) hS_eq
    let rMid := (popRegsCode rStack rB rest.reverse).run hpos t pos regs
    have hrMid_B : (rMid rB).val = (regs rB).val :=
      congrArg Fin.val (hmid_pres rB hS_ne_B.symm hB_not_mem.2)
    have hmod_eq : (S0 * (regs rB).val + vals reg) % (regs rB).val = vals reg := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hreg_lt]
    have hdiv_eq : (S0 * (regs rB).val + vals reg) / (regs rB).val = S0 := by
      rw [Nat.mul_comm S0, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hreg_lt, Nat.add_zero]
    have hS0_lt : S0 < cap := by
      have hmid_lt : S0 * (regs rB).val + vals reg < cap := by rw [← hmid_S]; exact (rMid rStack).isLt
      have hle : S0 ≤ S0 * (regs rB).val := Nat.le_mul_of_pos_right S0 hB_pos
      omega
    have hreg_ne_S : reg ≠ rStack := Ne.symm hS_not_mem.1
    -- Now pop `reg`
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, codeSeq_cons, codeSeq, Code.run]
    let r1 := Code.run hpos t pos (.set reg (.arith .mod (.reg rStack) (.reg rB))) rMid
    have hr1_reg : (r1 reg).val = vals reg := by
      simp only [r1, Code.run, Expr.eval, Arith.eval, Function.update_self]
      change ((rMid rStack).val % (rMid rB).val) % cap = vals reg
      rw [hmid_S, hrMid_B, hmod_eq, Nat.mod_eq_of_lt hreg_lt_cap]
    have hr1_S : (r1 rStack).val = S0 * (regs rB).val + vals reg := by
      simp only [r1, Code.run, Function.update_of_ne hS_not_mem.1]; exact hmid_S
    have hr1_B : (r1 rB).val = (regs rB).val := by
      simp only [r1, Code.run, Function.update_of_ne hB_not_mem.1]; exact hrMid_B
    let r2 := Code.run hpos t pos (.set rStack (.arith .div (.reg rStack) (.reg rB))) r1
    have hr2_S : (r2 rStack).val = S0 := by
      simp only [r2, Code.run, Expr.eval, Arith.eval, Function.update_self]
      change ((r1 rStack).val / (r1 rB).val) % cap = S0
      rw [hr1_S, hr1_B, hdiv_eq, Nat.mod_eq_of_lt hS0_lt]
    refine ⟨hr2_S, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxrest
      · simp only [r2, Code.run, Function.update_of_ne hreg_ne_S]; exact hr1_reg
      · have hxS : x ≠ rStack := fun h => hS_not_mem.2 (h ▸ hxrest)
        have hxR : x ≠ reg := fun h => hnd.1 (h ▸ hxrest)
        simp only [r2, r1, Code.run, Function.update_of_ne hxS, Function.update_of_ne hxR]
        exact hmid_rest x hxrest
    · intro i hiS hiMem
      simp only [List.mem_cons, not_or] at hiMem
      simp only [r2, r1, Code.run, Function.update_of_ne hiS, Function.update_of_ne hiMem.1]
      exact hmid_pres i hiS hiMem.2

/-! ## Program-counter dispatch tree -/

/-- Branch tree dispatching `rCurPc` over `prog` starting at index `pc`, executing `onDone` if
`rCurPc ≥ pc + prog.length`. -/
def dispatchPcCode {r w : ℕ} (rCurPc : Fin r) (execInstr : RecInstr w → Code r)
    (onDone : Code r) : ℕ → List (RecInstr w) → Code r
  | _, [] => onDone
  | pc, instr :: rest =>
      .branch (.arith .less (.const pc) (.reg rCurPc))
        (dispatchPcCode rCurPc execInstr onDone (pc + 1) rest)
        (execInstr instr)

theorem dispatchPcCode_run {r w cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (rCurPc : Fin r) (execInstr : RecInstr w → Code r) (onDone : Code r)
    (prog : List (RecInstr w)) (basePc : ℕ) (regs : Fin r → Fin cap)
    (h1_lt : 1 < cap)
    (hpc_ge : basePc ≤ (regs rCurPc).val)
    (hmax_lt : basePc + prog.length < cap) :
    (dispatchPcCode rCurPc execInstr onDone basePc prog).run hpos t pos regs =
      match prog[(regs rCurPc).val - basePc]? with
      | some instr => (execInstr instr).run hpos t pos regs
      | none => onDone.run hpos t pos regs := by
  induction prog generalizing basePc with
  | nil => simp [dispatchPcCode]
  | cons instr rest ih =>
    unfold dispatchPcCode
    simp only [Code.run, Expr.eval, Arith.eval]
    have hbase_lt : basePc < cap := by simp at hmax_lt; omega
    simp only [Nat.mod_eq_of_lt hbase_lt]
    by_cases hlt : basePc < (regs rCurPc).val
    · simp only [hlt, ite_true, Nat.mod_eq_of_lt h1_lt, show (1 : ℕ) ≠ 0 by decide, ite_false]
      have hge' : basePc + 1 ≤ (regs rCurPc).val := Nat.succ_le_of_lt hlt
      have hmax' : basePc + 1 + rest.length < cap := by simp at hmax_lt; omega
      rw [ih (basePc + 1) hge' hmax']
      have hsub : (regs rCurPc).val - basePc = ((regs rCurPc).val - (basePc + 1)) + 1 := by omega
      rw [hsub]
      simp
    · have heq : (regs rCurPc).val = basePc := by omega
      simp [hlt, heq]

/-! ## Compiling a `RecFSM` into a single `Logspace.CounterMachine` -/

section DriverMachine

/-- Total working registers of the compiled `CounterMachine`: 14 control/header/stack/scratch
registers plus `rf.words + 1` frame registers. Defined as `(13 + (rf.words + 1)) + 1` so it is
definitionally equal to `(compileRecFSM ...).registerCount + 1`. -/
abbrev drvNumRegs (rf : RecFSM) : ℕ := (13 + (rf.words + 1)) + 1

abbrev rFinalAns (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨0, by dsimp [drvNumRegs]; omega⟩
abbrev rDone (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨1, by dsimp [drvNumRegs]; omega⟩
abbrev rDepth (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨2, by dsimp [drvNumRegs]; omega⟩
abbrev rStack (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨3, by dsimp [drvNumRegs]; omega⟩
abbrev rK0 (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨4, by dsimp [drvNumRegs]; omega⟩
abbrev rCurTag (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨5, by dsimp [drvNumRegs]; omega⟩
abbrev rCurScale (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨6, by dsimp [drvNumRegs]; omega⟩
abbrev rCurAux (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨7, by dsimp [drvNumRegs]; omega⟩
abbrev rCurIsBit (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨8, by dsimp [drvNumRegs]; omega⟩
abbrev rCurPos (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨9, by dsimp [drvNumRegs]; omega⟩
abbrev rCurPc (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨10, by dsimp [drvNumRegs]; omega⟩
abbrev rTmp1 (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨11, by dsimp [drvNumRegs]; omega⟩
abbrev rTmp2 (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨12, by dsimp [drvNumRegs]; omega⟩
abbrev rTmp3 (rf : RecFSM) : Fin (drvNumRegs rf) := ⟨13, by dsimp [drvNumRegs]; omega⟩

def rFrame (rf : RecFSM) (i : Fin (rf.words + 1)) : Fin (drvNumRegs rf) :=
  ⟨14 + i.val, by have := i.isLt; dsimp [drvNumRegs]; omega⟩

@[simp] theorem rFrame_val (rf : RecFSM) (i : Fin (rf.words + 1)) :
    (rFrame rf i).val = 14 + i.val := rfl

/-- The list of all `6 + (rf.words + 1)` registers belonging to the active frame (saved on push,
restored on pop). -/
def drvFrameRegs (rf : RecFSM) : List (Fin (drvNumRegs rf)) :=
  [rCurTag rf, rCurScale rf, rCurAux rf, rCurIsBit rf, rCurPos rf, rCurPc rf] ++
    List.ofFn (rFrame rf)

theorem drvFrameRegs_length (rf : RecFSM) :
    (drvFrameRegs rf).length = 6 + (rf.words + 1) := by
  simp [drvFrameRegs]; omega

theorem drvFrameRegs_nodup (rf : RecFSM) : (drvFrameRegs rf).Nodup := by
  rw [drvFrameRegs, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · simp [List.nodup_cons, Fin.ext_iff]
  · rw [List.nodup_ofFn]
    intro a b hab
    apply Fin.ext
    have hv : 14 + a.val = 14 + b.val := congrArg Fin.val hab
    omega
  · intro a ha b hb hab
    rw [List.mem_ofFn] at hb
    obtain ⟨j, rfl⟩ := hb
    subst hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h | h <;>
      · have hv := congrArg Fin.val h; simp at hv; omega

/-- Word-exponent per bit-width unit (`E`): covers both `wordExp` and `rf.maxConst + 2`. -/
def drvRadixExp (rf : RecFSM) (wordExp : ℕ) : ℕ :=
  max wordExp (Nat.clog 2 (rf.maxConst + 2) + 1)

/-- Total bits-per-level multiplier `R = F * E` for the geometric-radix stack. -/
def drvStackFactor (rf : RecFSM) (wordExp : ℕ) : ℕ :=
  (6 + (rf.words + 1)) * drvRadixExp rf wordExp

/-- Outer budget exponent `H = localStepExp + 2`, so `(M + 2)^(2 * H)` covers all recursion steps. -/
def drvBudgetHalfExp (localStepExp : ℕ) : ℕ := localStepExp + 2

/-- Machine exponent `m.exponent` ensuring zero overflow modulo `m.capacity t.length`. -/
def drvExponent (rf : RecFSM) (wordExp localStepExp fixedTag : ℕ) : ℕ :=
  let E := drvRadixExp rf wordExp
  let R := drvStackFactor rf wordExp
  let H := drvBudgetHalfExp localStepExp
  max (8 * R) (max (2 * H) (max (2 * E) (max (Nat.clog 2 (E + fixedTag + 4) + 1) 2)))

/-- Zero all frame working registers `rFrame rf 0 .. rFrame rf rf.words`. -/
def zeroFrameRegsCode (rf : RecFSM) : Code (drvNumRegs rf) :=
  codeSeq ((List.ofFn (rFrame rf)).map fun r => .set r (.const 0))

theorem zeroFrameRegsCode_run {cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (rf : RecFSM) (regs : Fin (drvNumRegs rf) → Fin cap) :
    let regs' := (zeroFrameRegsCode rf).run hpos t pos regs
    (∀ i : Fin (rf.words + 1), (regs' (rFrame rf i)).val = 0) ∧
    (∀ r : Fin (drvNumRegs rf), r.val < 14 → regs' r = regs r) := by
  have hgen : ∀ (xs : List (Fin (drvNumRegs rf))) (r0 : Fin (drvNumRegs rf) → Fin cap),
      let r1 := (codeSeq (xs.map fun reg => Code.set reg (.const 0))).run hpos t pos r0
      (∀ reg ∈ xs, (r1 reg).val = 0) ∧
      (∀ reg, reg ∉ xs → r1 reg = r0 reg) := by
    intro xs
    induction xs with
    | nil => intro r0; exact ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    | cons x xs ih =>
      intro r0
      simp only [List.map_cons, codeSeq_cons]
      let rMid := Code.run hpos t pos (.set x (.const 0)) r0
      obtain ⟨hmem, hpres⟩ := ih rMid
      refine ⟨?_, ?_⟩
      · intro reg hreg
        simp only [List.mem_cons] at hreg
        rcases hreg with hxeq | htail
        · subst hxeq
          by_cases hx : reg ∈ xs
          · exact hmem reg hx
          · rw [hpres reg hx]; simp [rMid, Code.run, Expr.eval]
        · exact hmem reg htail
      · intro reg hnot
        simp only [List.mem_cons, not_or] at hnot
        rw [hpres reg hnot.2]
        simp [rMid, Code.run, Function.update_of_ne hnot.1]
  obtain ⟨hmem, hpres⟩ := hgen (List.ofFn (rFrame rf)) regs
  refine ⟨fun i => hmem (rFrame rf i) (by rw [List.mem_ofFn]; exact ⟨i, rfl⟩), ?_⟩
  intro r hr
  apply hpres r
  rw [List.mem_ofFn]
  rintro ⟨i, hi⟩
  have hv : 14 + i.val = r.val := congrArg Fin.val hi
  omega

/-- Execute one `RecInstr` inside the `CounterMachine` driver. -/
def execRecInstrCode (rf : RecFSM) (E : ℕ) : RecInstr (rf.words + 1) → Code (drvNumRegs rf)
  | .setConst dst val =>
      codeSeq
        [ .set (rFrame rf dst) (.const val),
          .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)) ]
  | .copy dst src =>
      codeSeq
        [ .set (rFrame rf dst) (.reg (rFrame rf src)),
          .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)) ]
  | .loadTag dst =>
      codeSeq
        [ .set (rFrame rf dst) (.reg (rCurTag rf)),
          .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)) ]
  | .loadScale dst =>
      codeSeq
        [ .set (rFrame rf dst) (.reg (rCurScale rf)),
          .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)) ]
  | .loadAux dst =>
      codeSeq
        [ .set (rFrame rf dst) (.reg (rCurAux rf)),
          .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)) ]
  | .loadIsBit dst =>
      codeSeq
        [ .set (rFrame rf dst) (.reg (rCurIsBit rf)),
          .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)) ]
  | .loadPos dst =>
      codeSeq
        [ .set (rFrame rf dst) (.reg (rCurPos rf)),
          .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)) ]
  | .arith op dst l r =>
      codeSeq
        [ .set (rFrame rf dst) (.arith op (.reg (rFrame rf l)) (.reg (rFrame rf r))),
          .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)) ]
  | .branchZero c tgt =>
      .branch (.reg (rFrame rf c))
        (.set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)))
        (.set (rCurPc rf) (.const tgt))
  | .jump tgt =>
      .set (rCurPc rf) (.const tgt)
  | .callRec tr sr ar br pr =>
      codeSeq
        [ computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E,
          .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)),
          pushRegsCode (rStack rf) (rTmp2 rf) (drvFrameRegs rf),
          .set (rDepth rf) (.arith .add (.reg (rDepth rf)) (.const 1)),
          .set (rCurTag rf) (.reg (rFrame rf tr)),
          .set (rCurScale rf) (.reg (rFrame rf sr)),
          .set (rCurAux rf) (.reg (rFrame rf ar)),
          .set (rCurIsBit rf) (.reg (rFrame rf br)),
          .set (rCurPos rf) (.reg (rFrame rf pr)),
          .set (rCurPc rf) (.const 0),
          zeroFrameRegsCode rf ]

/-- Handle completion of the active frame (`rCurPc ≥ rf.prog.length`): either finish the top-level
computation (`rDepth = 0`) or pop the parent frame and return `rFrame 0` into parent's `rFrame 0`. -/
def handleDoneCode (rf : RecFSM) (E : ℕ) : Code (drvNumRegs rf) :=
  .branch (.reg (rDepth rf))
    (codeSeq
      [ .set (rTmp3 rf) (.reg (rFrame rf 0)),
        .set (rDepth rf) (.arith .sub (.reg (rDepth rf)) (.const 1)),
        computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E,
        popRegsCode (rStack rf) (rTmp2 rf) (drvFrameRegs rf).reverse,
        .set (rFrame rf 0) (.reg (rTmp3 rf)) ])
    (codeSeq
      [ .set (rFinalAns rf) (.reg (rFrame rf 0)),
        .set (rDone rf) (.const 1) ])

/-- One step of the contracting-stack virtual machine (no-op once `rDone ≠ 0`). -/
def stepOnceCode (rf : RecFSM) (E : ℕ) : Code (drvNumRegs rf) :=
  .branch (.reg (rDone rf))
    .skip
    (dispatchPcCode (rCurPc rf) (execRecInstrCode rf E) (handleDoneCode rf E) 0 rf.prog)

/-- Compile a `RecFSM` into a single genuine `Logspace.CounterMachine` computing either the
length query (`fixedIsBit = 0`) or the bit query (`fixedIsBit = 1`) for tag `fixedTag` on inputs
encoded by `headerInput scale₀ aux₀`. -/
def compileRecFSM (rf : RecFSM) (wordExp localStepExp fixedTag fixedIsBit : ℕ) : CounterMachine where
  registerCount := 13 + (rf.words + 1)
  exponent := drvExponent rf wordExp localStepExp fixedTag
  program :=
    let E := drvRadixExp rf wordExp
    let H := drvBudgetHalfExp localStepExp
    codeSeq
      [ scanUnaryCode (rCurScale rf) (rTmp1 rf) (.const 0),
        scanUnaryCode (rCurAux rf) (rTmp1 rf) (.arith .add (.reg (rCurScale rf)) (.const 1)),
        computeK0Code (rCurScale rf) (rK0 rf) (rTmp1 rf) (rTmp2 rf),
        .set (rCurTag rf) (.const fixedTag),
        .set (rCurIsBit rf) (.const fixedIsBit),
        .set (rCurPos rf) (if fixedIsBit = 0 then .const 0 else .position),
        .set (rCurPc rf) (.const 0),
        .set (rDepth rf) (.const 0),
        .set (rStack rf) (.const 0),
        .set (rDone rf) (.const 0),
        setPowLenPlusTwoCode (rTmp1 rf) (rTmp2 rf) (2 * H),
        .repeat (.reg (rTmp1 rf)) (stepOnceCode rf E) ]

/-! ## Main correctness proof for `compileRecFSM` -/

/-- Exact product of geometric level radices `2 ^ (R * levelBits k₀ i)` for `i < d`. -/
def stackCap (k0 R d : ℕ) : ℕ :=
  2 ^ (R * ∑ i ∈ range d, levelBits k0 i)

theorem stackCap_zero (k0 R : ℕ) : stackCap k0 R 0 = 1 := by
  simp [stackCap]

theorem stackCap_succ (k0 R d : ℕ) :
    stackCap k0 R (d + 1) = stackCap k0 R d * (2 ^ (R * levelBits k0 d)) := by
  simp only [stackCap, sum_range_succ, Nat.mul_add, Nat.pow_add]

/-- Core step-budget recurrence for `H = localStepExp + 2`. -/
private theorem driver_step_budget {M T : ℕ} {s : ℕ}
    (hs : s ≤ (M + 2) ^ T) :
    1 + s * (1 + (M + 2) ^ (T + 2)) ≤ (M + 2) ^ (2 * (T + 2)) := by
  set H := T + 2
  have hM2 : 2 ≤ M + 2 := by omega
  have h1_H : 1 ≤ (M + 2) ^ H := Nat.one_le_pow _ _ (by omega)
  have h1_T : 1 ≤ (M + 2) ^ T := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ (M + 2) ^ 2 := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left hM2 2
  have hinner : 1 + (M + 2) ^ H ≤ 2 * (M + 2) ^ H := by omega
  have hs1 : s + 1 ≤ 2 * (M + 2) ^ T := by omega
  calc 1 + s * (1 + (M + 2) ^ H)
    ≤ 1 + s * (2 * (M + 2) ^ H) := Nat.add_le_add_left (Nat.mul_le_mul_left s hinner) 1
    _ ≤ 2 * (M + 2) ^ H + s * (2 * (M + 2) ^ H) := Nat.add_le_add_right (by omega) _
    _ = (s + 1) * (2 * (M + 2) ^ H) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ (2 * (M + 2) ^ T) * (2 * (M + 2) ^ H) := Nat.mul_le_mul_right _ hs1
    _ = 4 * ((M + 2) ^ T * (M + 2) ^ H) := by
      rw [Nat.mul_assoc 2, ← Nat.mul_assoc ((M + 2) ^ T), Nat.mul_comm ((M + 2) ^ T) 2,
        Nat.mul_assoc 2, ← Nat.mul_assoc 2 2, show (2 : ℕ) * 2 = 4 from rfl]
    _ ≤ (M + 2) ^ 2 * ((M + 2) ^ T * (M + 2) ^ H) := Nat.mul_le_mul_right _ h4
    _ = (M + 2) ^ (2 * H) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega

/-- Helper: `stepOnceCode` is a no-op once `rDone ≠ 0`. -/
private theorem stepOnceCode_done {cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (rf : RecFSM) (E : ℕ) (regs : Fin (drvNumRegs rf) → Fin cap)
    (hdone : (regs (rDone rf)).val ≠ 0) :
    (stepOnceCode rf E).run hpos t pos regs = regs := by
  simp only [stepOnceCode, Code.run, Expr.eval, hdone, ite_false]

/-- Helper: iterating `stepOnceCode` preserves state once `rDone ≠ 0`. -/
private theorem stepOnceCode_iter_done {cap : ℕ} (hpos : 0 < cap) (t : Input) (pos : ℕ)
    (rf : RecFSM) (E : ℕ) (regs : Fin (drvNumRegs rf) → Fin cap)
    (hdone : (regs (rDone rf)).val ≠ 0) (k : ℕ) :
    ((stepOnceCode rf E).run hpos t pos)^[k] regs = regs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, stepOnceCode_done hpos t pos rf E regs hdone]

/-- Auxiliary: distinctness of fixed control registers from `rFrame rf i`. -/
private theorem ctrl_ne_frame (rf : RecFSM) (c : Fin (drvNumRegs rf)) (hc : c.val < 14)
    (i : Fin (rf.words + 1)) : c ≠ rFrame rf i := by
  intro h
  have hv : c.val = 14 + i.val := by simpa using congrArg Fin.val h
  omega

/-- Auxiliary: `rFrame rf` is injective. -/
private theorem rFrame_injective (rf : RecFSM) : Function.Injective (rFrame rf) := by
  intro a b h
  apply Fin.ext
  have hv : 14 + a.val = 14 + b.val := by simpa using congrArg Fin.val h
  omega

/-- Auxiliary: fixed control registers with index `< 5` or `≥ 11` are not in `drvFrameRegs`. -/
private theorem not_mem_drvFrameRegs (rf : RecFSM) (c : Fin (drvNumRegs rf))
    (hc : c.val < 5 ∨ (11 ≤ c.val ∧ c.val < 14)) : c ∉ drvFrameRegs rf := by
  simp only [drvFrameRegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_ofFn, not_or]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega

/-- Main driver theorem: `compileRecFSM` computes `spec fixedTag scale₀ aux₀ fixedIsBit pos'`
exactly on `headerInput scale₀ aux₀`, with zero overflow and strict `O(log N)` space. -/
theorem compileRecFSM_eval {rf : RecFSM}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {wordExp localStepExp : ℕ}
    (himp : rf.Implements spec Dom wordExp localStepExp)
    (fixedTag fixedIsBit scale₀ aux₀ pos : ℕ)
    (hdom₀ : Dom fixedTag scale₀ aux₀ fixedIsBit (if fixedIsBit = 0 then 0 else pos)) :
    (compileRecFSM rf wordExp localStepExp fixedTag fixedIsBit).eval
      (headerInput scale₀ aux₀) pos =
      spec fixedTag scale₀ aux₀ fixedIsBit (if fixedIsBit = 0 then 0 else pos) := by
  set m := compileRecFSM rf wordExp localStepExp fixedTag fixedIsBit
  set t := headerInput scale₀ aux₀
  set cap := m.capacity t.length
  have hpos_cap : 0 < cap := m.capacity_pos t.length
  set E := drvRadixExp rf wordExp
  set R := drvStackFactor rf wordExp
  set H := drvBudgetHalfExp localStepExp
  set k0 := Nat.clog 2 (scale₀ + 2)
  -- Basic capacity & parameter inequalities
  have ht_len : t.length = scale₀ + aux₀ + 2 := headerInput_length scale₀ aux₀
  have hscale0_le_t : scale₀ + 2 ≤ t.length + 2 := by omega
  have ht2_ge2 : 2 ≤ t.length + 2 := by omega
  have hE_ge_word : wordExp ≤ E := le_max_left ..
  have hE_ge_1 : 1 ≤ E := le_trans himp.wordExp_pos hE_ge_word
  have hE_clog : Nat.clog 2 (rf.maxConst + 2) + 1 ≤ E := le_max_right ..
  have hmaxC_lt_powE : rf.maxConst + 1 < 2 ^ E := by
    have h1 : rf.maxConst + 2 ≤ 2 ^ Nat.clog 2 (rf.maxConst + 2) := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ Nat.clog 2 (rf.maxConst + 2) ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hprog_lt_powE : rf.prog.length + 1 < 2 ^ E :=
    lt_of_le_of_lt (Nat.add_le_add_right rf.prog_length_le_maxConst 1) hmaxC_lt_powE
  have hexp_8R : 8 * R ≤ m.exponent := le_max_left ..
  have hexp_2H : 2 * H ≤ m.exponent := le_trans (le_max_left ..) (le_max_right ..)
  have hexp_2E : 2 * E ≤ m.exponent :=
    le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
  have hexp_tag : Nat.clog 2 (E + fixedTag + 4) + 1 ≤ m.exponent :=
    le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..)))
  have hexp_2 : 2 ≤ m.exponent :=
    le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..)))
  have hcap_eq : cap = (t.length + 2) ^ (m.exponent + 1) := rfl
  have hpow_lt_cap : ∀ e ≤ m.exponent, (t.length + 2) ^ e < cap := fun e he =>
    Nat.pow_lt_pow_right (by omega) (by omega)
  have ht2_lt_cap : t.length + 2 < cap := by
    simpa [Nat.pow_one] using hpow_lt_cap 1 (by omega)
  have hlen_lt_cap : t.length < cap := by omega
  have h2_lt_cap : 2 < cap := by
    have : 2 ^ 2 ≤ (t.length + 2) ^ 2 := Nat.pow_le_pow_left ht2_ge2 2
    have hlt := hpow_lt_cap 2 hexp_2
    omega
  have h1_lt_cap : 1 < cap := by omega
  have h2scale0_lt_cap : 2 * (scale₀ + 2) < cap := by
    have hsq : 2 * (scale₀ + 2) ≤ (t.length + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) hscale0_le_t
    exact lt_of_le_of_lt hsq (hpow_lt_cap 2 hexp_2)
  have hk0_pos : 0 < k0 :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  have hk0_le_scale0 : k0 ≤ scale₀ + 1 := clog_succ_le_self (scale₀ + 1)
  have hE_tag_lt_cap : E + fixedTag + 4 < cap := by
    have h1 : E + fixedTag + 4 ≤ 2 ^ Nat.clog 2 (E + fixedTag + 4) := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ Nat.clog 2 (E + fixedTag + 4) ≤ (t.length + 2) ^ m.exponent :=
      (Nat.pow_le_pow_left ht2_ge2 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact lt_of_le_of_lt (h1.trans h2) (hpow_lt_cap m.exponent (le_refl _))
  have hE_lt_cap : E < cap := by omega
  have htag_lt_cap : fixedTag < cap := by omega
  have hEK0_lt_cap : E * k0 < cap := by
    have hE_le : E ≤ 2 ^ E := by
      have : E + 1 ≤ 2 ^ E := by
        induction E with
        | zero => omega
        | succ n ih =>
          cases n with
          | zero => decide
          | succ n' => rw [Nat.pow_succ]; omega
      omega
    have h1 : E * k0 ≤ (t.length + 2) ^ E * (t.length + 2) :=
      Nat.mul_le_mul (hE_le.trans (Nat.pow_le_pow_left ht2_ge2 E)) (by omega)
    rw [← Nat.pow_succ] at h1
    exact lt_of_le_of_lt h1 (hpow_lt_cap (E + 1) (by omega))
  have hpowE_k0_lt_cap : 2 ^ (E * k0) < cap := by
    have h1 : 2 ^ k0 ≤ 2 * (scale₀ + 2) := two_pow_clog_le scale₀
    have h2 : 2 * (scale₀ + 2) ≤ (scale₀ + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 ^ (E * k0) ≤ (t.length + 2) ^ (2 * E) := by
      rw [Nat.mul_comm E k0, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left ((h1.trans h2).trans (Nat.pow_le_pow_left hscale0_le_t 2)) E
    exact lt_of_le_of_lt h3 (hpow_lt_cap (2 * E) hexp_2E)
  have hpowE_lt_cap : ∀ d, 2 ^ (E * levelBits k0 d) < cap := fun d =>
    lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left E (levelBits_le_self k0 d)))
      hpowE_k0_lt_cap
  have hmaxC_lt_cap : rf.maxConst + 1 < cap := by
    have h1 : 2 ^ E ≤ 2 ^ (E * k0) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right E hk0_pos)
    omega
  have hprog_lt_cap : rf.prog.length + 1 < cap :=
    lt_of_le_of_lt (Nat.add_le_add_right rf.prog_length_le_maxConst 1) hmaxC_lt_cap
  have hbudget_lt_cap : (t.length + 2) ^ (2 * H) < cap := hpow_lt_cap (2 * H) hexp_2H
  -- Strong induction on `scale` proving that ANY valid frame finishes cleanly within `(scale+2)^(2*H)` steps
  have hframe_run : ∀ (scale : ℕ),
      ∀ (tag aux isBit fpos d S : ℕ) (regs0 : Fin (drvNumRegs rf) → Fin cap),
        Dom tag scale aux isBit fpos →
        scale + 2 ≤ 2 ^ levelBits k0 d →
        d ≤ Nat.clog 2 k0 →
        S < stackCap k0 R d →
        (regs0 (rDone rf)).val = 0 →
        (regs0 (rDepth rf)).val = d →
        (regs0 (rStack rf)).val = S →
        (regs0 (rK0 rf)).val = k0 →
        (regs0 (rCurTag rf)).val = tag →
        (regs0 (rCurScale rf)).val = scale →
        (regs0 (rCurAux rf)).val = aux →
        (regs0 (rCurIsBit rf)).val = isBit →
        (regs0 (rCurPos rf)).val = fpos →
        (regs0 (rCurPc rf)).val = 0 →
        (∀ i : Fin (rf.words + 1), (regs0 (rFrame rf i)).val = 0) →
        ∃ steps ≤ (scale + 2) ^ (2 * H),
          let regsEnd := ((stepOnceCode rf E).run hpos_cap t pos)^[steps] regs0
          (d = 0 →
            (regsEnd (rDone rf)).val = 1 ∧
            (regsEnd (rFinalAns rf)).val = spec tag scale aux isBit fpos) ∧
          (∀ d' (parVals : Fin (drvNumRegs rf) → ℕ) (S_par : ℕ),
            d = d' + 1 →
            (∀ r ∈ drvFrameRegs rf, parVals r < 2 ^ (E * levelBits k0 d')) →
            S = encodeWords (2 ^ (E * levelBits k0 d')) S_par ((drvFrameRegs rf).map parVals) →
            (regsEnd (rDone rf)).val = 0 ∧
            (regsEnd (rDepth rf)).val = d' ∧
            (regsEnd (rStack rf)).val = S_par ∧
            (regsEnd (rK0 rf)).val = k0 ∧
            (regsEnd (rCurTag rf)).val = parVals (rCurTag rf) ∧
            (regsEnd (rCurScale rf)).val = parVals (rCurScale rf) ∧
            (regsEnd (rCurAux rf)).val = parVals (rCurAux rf) ∧
            (regsEnd (rCurIsBit rf)).val = parVals (rCurIsBit rf) ∧
            (regsEnd (rCurPos rf)).val = parVals (rCurPos rf) ∧
            (regsEnd (rCurPc rf)).val = parVals (rCurPc rf) ∧
            (regsEnd (rFrame rf 0)).val = spec tag scale aux isBit fpos ∧
            (∀ i : Fin (rf.words + 1), i ≠ 0 →
              (regsEnd (rFrame rf i)).val = parVals (rFrame rf i))) := by
    intro scale
    induction scale using Nat.strong_induction_on with
    | ind scale ih =>
      intro tag aux isBit fpos d S regs0 hdom hscale_lb hd_le hS_lt
        hr_done hr_depth hr_S hr_k0 hr_tag hr_scale hr_aux hr_isBit hr_pos hr_pc hr_zero
      let h_d := levelBits k0 d
      let B_d := 2 ^ (E * h_d)
      have hh_pos : 0 < h_d := levelBits_pos hk0_pos d
      have hBd_ge_word : (scale + 2) ^ wordExp ≤ B_d := by
        calc (scale + 2) ^ wordExp
          ≤ (2 ^ h_d) ^ wordExp := Nat.pow_le_pow_left hscale_lb wordExp
          _ = 2 ^ (wordExp * h_d) := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ ≤ 2 ^ (E * h_d) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right h_d hE_ge_word)
      have hBd_lt_cap : B_d < cap := hpowE_lt_cap d
      have hword_lt_cap : ∀ v, v < (scale + 2) ^ wordExp → v < cap := fun v hv =>
        lt_trans (lt_of_lt_of_le hv hBd_ge_word) hBd_lt_cap
      have hprog_lt_Bd : rf.prog.length + 1 < B_d :=
        lt_of_lt_of_le hprog_lt_powE
          (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right E hh_pos))
      obtain ⟨htag_b, hscale_b, haux_b, hisBit_b, hfpos_b⟩ := himp.dom_bounds _ _ _ _ _ hdom
      obtain ⟨s, hs_le, endRegs, ⟨hrun_end, hrun_pc, hrun_bd⟩, hend_val, hcalls⟩ :=
        himp.runs tag scale aux isBit fpos hdom
      -- Inner induction on k ≤ s: simulate the first k oracle steps
      have hsim : ∀ k ≤ s,
          let st := (rf.stepWith spec tag scale aux isBit fpos)^[k] (0, fun _ => 0)
          ∃ mSteps ≤ k * (1 + (scale + 2) ^ H),
            let rk := ((stepOnceCode rf E).run hpos_cap t pos)^[mSteps] regs0
            (rk (rDone rf)).val = 0 ∧
            (rk (rDepth rf)).val = d ∧
            (rk (rStack rf)).val = S ∧
            (rk (rK0 rf)).val = k0 ∧
            (rk (rCurTag rf)).val = tag ∧
            (rk (rCurScale rf)).val = scale ∧
            (rk (rCurAux rf)).val = aux ∧
            (rk (rCurIsBit rf)).val = isBit ∧
            (rk (rCurPos rf)).val = fpos ∧
            (rk (rCurPc rf)).val = st.1 ∧
            (∀ i : Fin (rf.words + 1), (rk (rFrame rf i)).val = st.2 i) := by
        intro k hk
        induction k with
        | zero =>
          exact ⟨0, by simp, hr_done, hr_depth, hr_S, hr_k0, hr_tag, hr_scale,
            hr_aux, hr_isBit, hr_pos, hr_pc, hr_zero⟩
        | succ k ihk =>
          obtain ⟨mSteps, hmSteps_le, hkd, hkdep, hkS, hkk0, hktag, hksc, hkaux, hkib, hkpos, hkpc, hkfr⟩ :=
            ihk (Nat.le_of_succ_le hk)
          let st := (rf.stepWith spec tag scale aux isBit fpos)^[k] (0, fun _ => 0)
          let rk := ((stepOnceCode rf E).run hpos_cap t pos)^[mSteps] regs0
          have hk_lt : k < s := hk
          have hst_pc_lt : st.1 < rf.prog.length := hrun_pc k hk_lt
          have hget : rf.prog[st.1]? = some (rf.prog[st.1]'hst_pc_lt) :=
            List.getElem?_eq_getElem hst_pc_lt
          have hmem : rf.prog[st.1]'hst_pc_lt ∈ rf.prog := List.getElem_mem hst_pc_lt
          have hvt := himp.validTargets _ hmem
          have hmc := rf.instr_maxConst_le hmem
          -- Evaluate one step of stepOnceCode on rk
          have hdisp : (stepOnceCode rf E).run hpos_cap t pos rk =
              (execRecInstrCode rf E (rf.prog[st.1]'hst_pc_lt)).run hpos_cap t pos rk := by
            unfold stepOnceCode
            simp only [Code.run, Expr.eval]
            have hc : (rk (rDone rf)).val = 0 := hkd
            simp only [hc, ite_true]
            rw [dispatchPcCode_run hpos_cap t pos (rCurPc rf) _ _ rf.prog 0 rk h1_lt_cap
              (Nat.zero_le _) (by omega)]
            have hget' : rf.prog[(rk (rCurPc rf)).val - 0]? = some (rf.prog[st.1]'hst_pc_lt) := by
              rw [show (rk (rCurPc rf)).val = st.1 from hkpc, Nat.sub_zero, hget]
            rw [hget']
          -- Also compute the next oracle state
          have hst_next :
              (rf.stepWith spec tag scale aux isBit fpos)^[k + 1] (0, fun _ => 0) =
              (rf.prog[st.1]'hst_pc_lt).execWith spec tag scale aux isBit fpos st.1 st.2 := by
            rw [Function.iterate_succ_apply']
            change rf.stepWith spec tag scale aux isBit fpos st = _
            simp only [RecFSM.stepWith, hget]
          have hst1_bd : ∀ i : Fin (rf.words + 1),
              ((rf.prog[st.1]'hst_pc_lt).execWith spec tag scale aux isBit fpos st.1 st.2).2 i <
                (scale + 2) ^ wordExp := fun i => by
            rw [← hst_next]; exact hrun_bd (k + 1) hk i
          have hpc1_lt : st.1 + 1 < cap := by omega
          -- Unified helper for the 8 instructions that update one frame register and increment PC
          have hupd_one : ∀ (dst : Fin (rf.words + 1)) (v : Fin cap) (nv : ℕ),
              v.val = nv →
              let rk' := Function.update (Function.update rk (rFrame rf dst) v) (rCurPc rf)
                ⟨((Function.update rk (rFrame rf dst) v (rCurPc rf)).val + 1 % cap) % cap,
                  Nat.mod_lt _ hpos_cap⟩
              (rk' (rDone rf)).val = 0 ∧
              (rk' (rDepth rf)).val = d ∧
              (rk' (rStack rf)).val = S ∧
              (rk' (rK0 rf)).val = k0 ∧
              (rk' (rCurTag rf)).val = tag ∧
              (rk' (rCurScale rf)).val = scale ∧
              (rk' (rCurAux rf)).val = aux ∧
              (rk' (rCurIsBit rf)).val = isBit ∧
              (rk' (rCurPos rf)).val = fpos ∧
              (rk' (rCurPc rf)).val = st.1 + 1 ∧
              (∀ i : Fin (rf.words + 1), (rk' (rFrame rf i)).val = Function.update st.2 dst nv i) := by
            intro dst v nv hv
            have hpc_upd : (Function.update rk (rFrame rf dst) v (rCurPc rf)).val = st.1 := by
              rw [Function.update_of_ne (ctrl_ne_frame rf (rCurPc rf) (by simp) dst)]; exact hkpc
            have hkeep : ∀ c : Fin (drvNumRegs rf), c.val < 14 → c ≠ rCurPc rf →
                (Function.update (Function.update rk (rFrame rf dst) v) (rCurPc rf)
                  ⟨((Function.update rk (rFrame rf dst) v (rCurPc rf)).val + 1 % cap) % cap,
                    Nat.mod_lt _ hpos_cap⟩ c).val = (rk c).val := by
              intro c hc hne
              rw [Function.update_of_ne hne, Function.update_of_ne (ctrl_ne_frame rf c hc dst)]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hkeep (rDone rf) (by simp) (by simp [Fin.ext_iff])]; exact hkd
            · rw [hkeep (rDepth rf) (by simp) (by simp [Fin.ext_iff])]; exact hkdep
            · rw [hkeep (rStack rf) (by simp) (by simp [Fin.ext_iff])]; exact hkS
            · rw [hkeep (rK0 rf) (by simp) (by simp [Fin.ext_iff])]; exact hkk0
            · rw [hkeep (rCurTag rf) (by simp) (by simp [Fin.ext_iff])]; exact hktag
            · rw [hkeep (rCurScale rf) (by simp) (by simp [Fin.ext_iff])]; exact hksc
            · rw [hkeep (rCurAux rf) (by simp) (by simp [Fin.ext_iff])]; exact hkaux
            · rw [hkeep (rCurIsBit rf) (by simp) (by simp [Fin.ext_iff])]; exact hkib
            · rw [hkeep (rCurPos rf) (by simp) (by simp [Fin.ext_iff])]; exact hkpos
            · simp only [Function.update_self, hpc_upd, Nat.mod_eq_of_lt h1_lt_cap,
                Nat.mod_eq_of_lt hpc1_lt]
            · intro i
              rw [Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurPc rf) (by simp) i))]
              by_cases hi : i = dst
              · subst hi; simp [hv]
              · rw [Function.update_of_ne (fun h => hi (rFrame_injective rf h)),
                  Function.update_of_ne hi]; exact hkfr i
          -- Unified helper for branch/jump (only updates rCurPc)
          have hupd_pc : ∀ (v : Fin cap) (npc : ℕ),
              v.val = npc →
              let rk' := Function.update rk (rCurPc rf) v
              (rk' (rDone rf)).val = 0 ∧
              (rk' (rDepth rf)).val = d ∧
              (rk' (rStack rf)).val = S ∧
              (rk' (rK0 rf)).val = k0 ∧
              (rk' (rCurTag rf)).val = tag ∧
              (rk' (rCurScale rf)).val = scale ∧
              (rk' (rCurAux rf)).val = aux ∧
              (rk' (rCurIsBit rf)).val = isBit ∧
              (rk' (rCurPos rf)).val = fpos ∧
              (rk' (rCurPc rf)).val = npc ∧
              (∀ i : Fin (rf.words + 1), (rk' (rFrame rf i)).val = st.2 i) := by
            intro v npc hv
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hkd
            · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hkdep
            · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hkS
            · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hkk0
            · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hktag
            · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hksc
            · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hkaux
            · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hkib
            · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact hkpos
            · simp [hv]
            · intro i; rw [Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurPc rf) (by simp) i))]; exact hkfr i
          -- Case split on the executed instruction
          cases hinstr : rf.prog[st.1]'hst_pc_lt with
          | setConst dst val =>
            have hval_lt : val < cap := by
              have : val ≤ rf.maxConst := by simpa [hinstr, RecInstr.maxConst] using hmc
              omega
            refine ⟨mSteps + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
            rw [Function.iterate_succ_apply', hdisp, hinstr, hst_next, hinstr]
            simpa [execRecInstrCode, codeSeq, Code.run, Expr.eval, Arith.eval, RecInstr.execWith] using
              hupd_one dst ⟨val % cap, Nat.mod_lt _ hpos_cap⟩ val (Nat.mod_eq_of_lt hval_lt)
          | copy dst src =>
            refine ⟨mSteps + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
            rw [Function.iterate_succ_apply', hdisp, hinstr, hst_next, hinstr]
            simpa [execRecInstrCode, codeSeq, Code.run, Expr.eval, Arith.eval, RecInstr.execWith] using
              hupd_one dst (rk (rFrame rf src)) (st.2 src) (hkfr src)
          | loadTag dst =>
            refine ⟨mSteps + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
            rw [Function.iterate_succ_apply', hdisp, hinstr, hst_next, hinstr]
            simpa [execRecInstrCode, codeSeq, Code.run, Expr.eval, Arith.eval, RecInstr.execWith] using
              hupd_one dst (rk (rCurTag rf)) tag hktag
          | loadScale dst =>
            refine ⟨mSteps + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
            rw [Function.iterate_succ_apply', hdisp, hinstr, hst_next, hinstr]
            simpa [execRecInstrCode, codeSeq, Code.run, Expr.eval, Arith.eval, RecInstr.execWith] using
              hupd_one dst (rk (rCurScale rf)) scale hksc
          | loadAux dst =>
            refine ⟨mSteps + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
            rw [Function.iterate_succ_apply', hdisp, hinstr, hst_next, hinstr]
            simpa [execRecInstrCode, codeSeq, Code.run, Expr.eval, Arith.eval, RecInstr.execWith] using
              hupd_one dst (rk (rCurAux rf)) aux hkaux
          | loadIsBit dst =>
            refine ⟨mSteps + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
            rw [Function.iterate_succ_apply', hdisp, hinstr, hst_next, hinstr]
            simpa [execRecInstrCode, codeSeq, Code.run, Expr.eval, Arith.eval, RecInstr.execWith] using
              hupd_one dst (rk (rCurIsBit rf)) isBit hkib
          | loadPos dst =>
            refine ⟨mSteps + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
            rw [Function.iterate_succ_apply', hdisp, hinstr, hst_next, hinstr]
            simpa [execRecInstrCode, codeSeq, Code.run, Expr.eval, Arith.eval, RecInstr.execWith] using
              hupd_one dst (rk (rCurPos rf)) fpos hkpos
          | arith op dst l r =>
            have hop_lt : op.eval (st.2 l) (st.2 r) < cap :=
              hword_lt_cap _ (by simpa [hinstr, RecInstr.execWith] using hst1_bd dst)
            refine ⟨mSteps + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
            rw [Function.iterate_succ_apply', hdisp, hinstr, hst_next, hinstr]
            simpa [execRecInstrCode, codeSeq, Code.run, Expr.eval, Arith.eval, RecInstr.execWith] using
              hupd_one dst ⟨op.eval (rk (rFrame rf l)).val (rk (rFrame rf r)).val % cap,
                Nat.mod_lt _ hpos_cap⟩ (op.eval (st.2 l) (st.2 r))
                (by dsimp only; rw [hkfr l, hkfr r, Nat.mod_eq_of_lt hop_lt])
          | branchZero c tgt =>
            have htgt_lt : tgt < cap := by
              have : tgt ≤ rf.prog.length := by simpa [hinstr] using hvt
              omega
            refine ⟨mSteps + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
            rw [Function.iterate_succ_apply', hdisp, hinstr, hst_next, hinstr]
            have hrc : ((Expr.reg (rFrame rf c)).eval hpos_cap t pos rk).val = st.2 c := hkfr c
            by_cases hc0 : st.2 c = 0
            · have hrc0 : ((Expr.reg (rFrame rf c)).eval hpos_cap t pos rk).val = 0 := by rw [hrc, hc0]
              simp only [execRecInstrCode, Code.run, hrc0, hc0, ite_true, RecInstr.execWith]
              simp only [Code.run, Expr.eval]
              exact hupd_pc ⟨tgt % cap, Nat.mod_lt _ hpos_cap⟩ tgt (Nat.mod_eq_of_lt htgt_lt)
            · have hrcnz : ((Expr.reg (rFrame rf c)).eval hpos_cap t pos rk).val ≠ 0 := by rw [hrc]; exact hc0
              simp only [execRecInstrCode, Code.run, hrcnz, hc0, ite_false, RecInstr.execWith]
              simp only [Code.run, Expr.eval, Arith.eval]
              exact hupd_pc ⟨((rk (rCurPc rf)).val + 1 % cap) % cap, Nat.mod_lt _ hpos_cap⟩
                (st.1 + 1)
                (by dsimp only; rw [hkpc, Nat.mod_eq_of_lt h1_lt_cap, Nat.mod_eq_of_lt hpc1_lt])
          | jump tgt =>
            have htgt_lt : tgt < cap := by
              have : tgt ≤ rf.prog.length := by simpa [hinstr] using hvt
              omega
            refine ⟨mSteps + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
            rw [Function.iterate_succ_apply', hdisp, hinstr, hst_next, hinstr]
            simpa [execRecInstrCode, Code.run, Expr.eval, RecInstr.execWith] using
              hupd_pc ⟨tgt % cap, Nat.mod_lt _ hpos_cap⟩ tgt (Nat.mod_eq_of_lt htgt_lt)
          | callRec tr sr ar br pr =>
            -- Recursive call! Push parent at depth d, run child at depth d+1 via strong IH!
            have hget_call : rf.prog[st.1]? = some (.callRec tr sr ar br pr) := by
              rw [hget, hinstr]
            obtain ⟨hcdom, hcontract⟩ := hcalls k hk_lt tr sr ar br pr hget_call
            let cTag := st.2 tr
            let cScale := st.2 sr
            let cAux := st.2 ar
            let cIsBit := st.2 br
            let cPos := st.2 pr
            have hcScale_lt : cScale < scale := lt_of_sq_add_two_le hcontract
            have hd_lt_clog : d < Nat.clog 2 k0 :=
              depth_lt_clog_of_contract hk0_pos hcontract hscale_lb
            have hd1_le : d + 1 ≤ Nat.clog 2 k0 := Nat.succ_le_of_lt hd_lt_clog
            have hcScale_lb : cScale + 2 ≤ 2 ^ levelBits k0 (d + 1) := by
              rw [levelBits_succ]; exact levelBits_contract hcontract hscale_lb
            have hd1_le_cap : d + 1 < cap := by
              have hcl : Nat.clog 2 k0 ≤ k0 := by
                have := clog_succ_le_self k0
                exact (Nat.clog_mono_right 2 (Nat.le_succ k0)).trans this
              omega
            -- Step 1: Execute `execRecInstrCode (.callRec ...)` on `rk`
            set rk_call := (stepOnceCode rf E).run hpos_cap t pos rk
            have hcall_eq : rk_call =
                (execRecInstrCode rf E (.callRec tr sr ar br pr)).run hpos_cap t pos rk := by
              rw [← hinstr]; exact hdisp
            -- Step 1a: computeRadixCode -> rTmp1 = h_d, rTmp2 = B_d
            set rRad := (computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E).run
              hpos_cap t pos rk
            obtain ⟨hRad_H, hRad_B, hRad_pres⟩ := computeRadixCode_run hpos_cap t pos
              (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E (by simp [Fin.ext_iff]) rk h2_lt_cap hE_lt_cap
              (by rw [hkk0]; omega) (by rw [hkk0]; exact hEK0_lt_cap)
              (by rw [hkk0, hkdep]; exact hBd_lt_cap)
            have hRad_B' : (rRad (rTmp2 rf)).val = B_d := by
              change ((computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E).run hpos_cap t pos rk (rTmp2 rf)).val = B_d
              rw [hRad_B, hkk0, hkdep]
            -- Step 1b: rCurPc := rCurPc + 1
            set rPc := Code.run hpos_cap t pos
              (.set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1))) rRad
            have hrPc_pc : (rPc (rCurPc rf)).val = st.1 + 1 := by
              simp only [rPc, Code.run, Expr.eval, Arith.eval, Function.update_self]
              rw [show rRad (rCurPc rf) = rk (rCurPc rf) from
                  hRad_pres (rCurPc rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
                hkpc, Nat.mod_eq_of_lt h1_lt_cap, Nat.mod_eq_of_lt hpc1_lt]
            have hrPc_pres : ∀ r, r ≠ rCurPc rf → r ≠ rTmp1 rf → r ≠ rTmp2 rf → rPc r = rk r := by
              intro r h1 h2 h3
              simp only [rPc, Code.run, Function.update_of_ne h1]
              exact hRad_pres r h2 h3
            have hrPc_B : (rPc (rTmp2 rf)).val = B_d := by
              simp only [rPc, Code.run, Function.update_of_ne (by simp [Fin.ext_iff] : rTmp2 rf ≠ rCurPc rf)]
              exact hRad_B'
            -- All parent frame values are < B_d
            have hpar_lt_Bd : ∀ r ∈ drvFrameRegs rf, (rPc r).val < B_d := by
              intro r hr
              simp only [drvFrameRegs, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false, List.mem_ofFn] at hr
              rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl⟩
              · rw [hrPc_pres (rCurTag rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hktag]; exact lt_of_lt_of_le htag_b hBd_ge_word
              · rw [hrPc_pres (rCurScale rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hksc]; exact lt_of_lt_of_le hscale_b hBd_ge_word
              · rw [hrPc_pres (rCurAux rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hkaux]; exact lt_of_lt_of_le haux_b hBd_ge_word
              · rw [hrPc_pres (rCurIsBit rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hkib]; exact lt_of_lt_of_le hisBit_b hBd_ge_word
              · rw [hrPc_pres (rCurPos rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hkpos]; exact lt_of_lt_of_le hfpos_b hBd_ge_word
              · rw [hrPc_pc]; omega
              · rw [hrPc_pres (rFrame rf i) (Ne.symm (ctrl_ne_frame rf (rCurPc rf) (by simp) i))
                  (Ne.symm (ctrl_ne_frame rf (rTmp1 rf) (by simp) i))
                  (Ne.symm (ctrl_ne_frame rf (rTmp2 rf) (by simp) i)), hkfr i]
                exact lt_of_lt_of_le (hrun_bd k (Nat.le_of_lt hk_lt) i) hBd_ge_word
            -- Stack capacity bound for depth d + 1
            have hcapS_succ_le : stackCap k0 R d * B_d ^ (drvFrameRegs rf).length ≤ cap := by
              rw [drvFrameRegs_length, ← Nat.pow_mul, Nat.mul_comm (E * h_d), ← Nat.mul_assoc]
              have hsc_eq : stackCap k0 R d * 2 ^ ((6 + (rf.words + 1)) * E * h_d) =
                  stackCap k0 R (d + 1) := by
                rw [stackCap_succ]; rfl
              rw [hsc_eq]
              have hd_clog_bound : d ≤ Nat.clog 2 (k0 + 1) + 1 :=
                (Nat.le_of_lt hd_lt_clog).trans
                  ((Nat.clog_mono_right 2 (Nat.le_succ k0)).trans (Nat.le_succ _))
              have hpow_le : stackCap k0 R (d + 1) ≤ (scale₀ + 2) ^ (8 * R) :=
                pow_sum_levelBits_le (M₀ := scale₀) (R := R) hd_clog_bound
              exact (hpow_le.trans (Nat.pow_le_pow_left hscale0_le_t (8 * R))).trans
                (Nat.le_of_lt (hpow_lt_cap (8 * R) hexp_8R))
            -- Step 1c: pushRegsCode -> S' = encodeWords B_d S parVals
            let parVals : Fin (drvNumRegs rf) → ℕ := fun r => (rPc r).val
            let S' := encodeWords B_d S ((drvFrameRegs rf).map parVals)
            set rPush := (pushRegsCode (rStack rf) (rTmp2 rf) (drvFrameRegs rf)).run
              hpos_cap t pos rPc
            obtain ⟨hPush_S, hPush_pres⟩ := pushRegsCode_run hpos_cap t pos
              (rStack rf) (rTmp2 rf) (drvFrameRegs rf) (by simp [Fin.ext_iff])
              (not_mem_drvFrameRegs rf (rStack rf) (Or.inl (by simp))) rPc (stackCap k0 R d)
              (by rw [hrPc_pres (rStack rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hkS]; exact hS_lt)
              (by intro r hr; rw [hrPc_B]; exact hpar_lt_Bd r hr)
              (by rw [hrPc_B]; exact hcapS_succ_le)
            have hPush_S' : (rPush (rStack rf)).val = S' := by
              change ((pushRegsCode (rStack rf) (rTmp2 rf) (drvFrameRegs rf)).run hpos_cap t pos rPc (rStack rf)).val = S'
              rw [hPush_S, hrPc_B, hrPc_pres (rStack rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hkS]
            have hS'_lt : S' < stackCap k0 R (d + 1) := by
              have hlt := encodeWords_lt hS_lt (vs := (drvFrameRegs rf).map parVals)
                (by intro v hv; rw [List.mem_map] at hv; obtain ⟨r, hr, rfl⟩ := hv; exact hpar_lt_Bd r hr)
              rw [List.length_map, drvFrameRegs_length, ← Nat.pow_mul, Nat.mul_comm (E * h_d),
                ← Nat.mul_assoc] at hlt
              rw [stackCap_succ]; exact hlt
            -- Step 1d: set depth := d + 1, load child args, pc := 0, zero frame regs
            have hrPush_fr : ∀ i : Fin (rf.words + 1), (rPush (rFrame rf i)).val = st.2 i := fun i => by
              rw [show rPush (rFrame rf i) = rPc (rFrame rf i) from
                  hPush_pres (rFrame rf i) (Ne.symm (ctrl_ne_frame rf (rStack rf) (by simp) i)),
                hrPc_pres (rFrame rf i) (Ne.symm (ctrl_ne_frame rf (rCurPc rf) (by simp) i))
                  (Ne.symm (ctrl_ne_frame rf (rTmp1 rf) (by simp) i))
                  (Ne.symm (ctrl_ne_frame rf (rTmp2 rf) (by simp) i)), hkfr i]
            have hrPush_ctrl : ∀ c : Fin (drvNumRegs rf),
                c.val < 5 → c ≠ rStack rf → rPush c = rk c := fun c hc hneS => by
              rw [show rPush c = rPc c from hPush_pres c hneS,
                hrPc_pres c (by intro h; have := congrArg Fin.val h; simp at this; omega)
                  (by intro h; have := congrArg Fin.val h; simp at this; omega)
                  (by intro h; have := congrArg Fin.val h; simp at this; omega)]
            -- Decompose execRecInstrCode (.callRec ...) into [pre] ++ [post] ++ [zero]
            have hcall_decomp : rk_call =
                (zeroFrameRegsCode rf).run hpos_cap t pos
                  ((codeSeq
                    [ .set (rDepth rf) (.arith .add (.reg (rDepth rf)) (.const 1)),
                      .set (rCurTag rf) (.reg (rFrame rf tr)),
                      .set (rCurScale rf) (.reg (rFrame rf sr)),
                      .set (rCurAux rf) (.reg (rFrame rf ar)),
                      .set (rCurIsBit rf) (.reg (rFrame rf br)),
                      .set (rCurPos rf) (.reg (rFrame rf pr)),
                      .set (rCurPc rf) (.const 0) ]).run hpos_cap t pos rPush) := by
              rw [hcall_eq]
              dsimp only [execRecInstrCode]
              have hsplit1 :
                  [ computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E,
                    .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)),
                    pushRegsCode (rStack rf) (rTmp2 rf) (drvFrameRegs rf),
                    .set (rDepth rf) (.arith .add (.reg (rDepth rf)) (.const 1)),
                    .set (rCurTag rf) (.reg (rFrame rf tr)),
                    .set (rCurScale rf) (.reg (rFrame rf sr)),
                    .set (rCurAux rf) (.reg (rFrame rf ar)),
                    .set (rCurIsBit rf) (.reg (rFrame rf br)),
                    .set (rCurPos rf) (.reg (rFrame rf pr)),
                    .set (rCurPc rf) (.const 0),
                    zeroFrameRegsCode rf ] =
                  ([ computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E,
                     .set (rCurPc rf) (.arith .add (.reg (rCurPc rf)) (.const 1)),
                     pushRegsCode (rStack rf) (rTmp2 rf) (drvFrameRegs rf) ] ++
                   [ .set (rDepth rf) (.arith .add (.reg (rDepth rf)) (.const 1)),
                     .set (rCurTag rf) (.reg (rFrame rf tr)),
                     .set (rCurScale rf) (.reg (rFrame rf sr)),
                     .set (rCurAux rf) (.reg (rFrame rf ar)),
                     .set (rCurIsBit rf) (.reg (rFrame rf br)),
                     .set (rCurPos rf) (.reg (rFrame rf pr)),
                     .set (rCurPc rf) (.const 0) ]) ++
                  [ zeroFrameRegsCode rf ] := rfl
              rw [hsplit1, codeSeq_append, codeSeq_append]
              rfl
            set rChildPre := (codeSeq
              [ .set (rDepth rf) (.arith .add (.reg (rDepth rf)) (.const 1)),
                .set (rCurTag rf) (.reg (rFrame rf tr)),
                .set (rCurScale rf) (.reg (rFrame rf sr)),
                .set (rCurAux rf) (.reg (rFrame rf ar)),
                .set (rCurIsBit rf) (.reg (rFrame rf br)),
                .set (rCurPos rf) (.reg (rFrame rf pr)),
                .set (rCurPc rf) (.const 0) ]).run hpos_cap t pos rPush
            obtain ⟨hczero, hcpres⟩ := zeroFrameRegsCode_run hpos_cap t pos rf rChildPre
            have hcall_ctrl : ∀ c : Fin (drvNumRegs rf), c.val < 14 → rk_call c = rChildPre c := fun c hc => by
              rw [hcall_decomp]; exact hcpres c hc
            -- Extract every child register value on rk_call
            have hc_done : (rk_call (rDone rf)).val = 0 := by
              rw [hcall_ctrl (rDone rf) (by simp)]
              simp only [rChildPre, codeSeq, Code.run,
                Function.update_of_ne (by simp [Fin.ext_iff] : rDone rf ≠ rCurPc rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDone rf ≠ rCurPos rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDone rf ≠ rCurIsBit rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDone rf ≠ rCurAux rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDone rf ≠ rCurScale rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDone rf ≠ rCurTag rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDone rf ≠ rDepth rf)]
              rw [hrPush_ctrl (rDone rf) (by simp) (by simp [Fin.ext_iff])]; exact hkd
            have hc_depth : (rk_call (rDepth rf)).val = d + 1 := by
              rw [hcall_ctrl (rDepth rf) (by simp)]
              simp only [rChildPre, codeSeq, Code.run, Expr.eval, Arith.eval,
                Function.update_of_ne (by simp [Fin.ext_iff] : rDepth rf ≠ rCurPc rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDepth rf ≠ rCurPos rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDepth rf ≠ rCurIsBit rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDepth rf ≠ rCurAux rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDepth rf ≠ rCurScale rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rDepth rf ≠ rCurTag rf),
                Function.update_self]
              rw [hrPush_ctrl (rDepth rf) (by simp) (by simp [Fin.ext_iff]), hkdep,
                Nat.mod_eq_of_lt h1_lt_cap, Nat.mod_eq_of_lt hd1_le_cap]
            have hc_S : (rk_call (rStack rf)).val = S' := by
              rw [hcall_ctrl (rStack rf) (by simp)]
              simp only [rChildPre, codeSeq, Code.run,
                Function.update_of_ne (by simp [Fin.ext_iff] : rStack rf ≠ rCurPc rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rStack rf ≠ rCurPos rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rStack rf ≠ rCurIsBit rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rStack rf ≠ rCurAux rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rStack rf ≠ rCurScale rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rStack rf ≠ rCurTag rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rStack rf ≠ rDepth rf)]
              exact hPush_S'
            have hc_k0 : (rk_call (rK0 rf)).val = k0 := by
              rw [hcall_ctrl (rK0 rf) (by simp)]
              simp only [rChildPre, codeSeq, Code.run,
                Function.update_of_ne (by simp [Fin.ext_iff] : rK0 rf ≠ rCurPc rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rK0 rf ≠ rCurPos rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rK0 rf ≠ rCurIsBit rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rK0 rf ≠ rCurAux rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rK0 rf ≠ rCurScale rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rK0 rf ≠ rCurTag rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rK0 rf ≠ rDepth rf)]
              rw [hrPush_ctrl (rK0 rf) (by simp) (by simp [Fin.ext_iff])]; exact hkk0
            have hc_tag : (rk_call (rCurTag rf)).val = cTag := by
              rw [hcall_ctrl (rCurTag rf) (by simp)]
              simp only [rChildPre, codeSeq, Code.run, Expr.eval,
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurTag rf ≠ rCurPc rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurTag rf ≠ rCurPos rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurTag rf ≠ rCurIsBit rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurTag rf ≠ rCurAux rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurTag rf ≠ rCurScale rf),
                Function.update_self,
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rDepth rf) (by simp) tr))]
              exact hrPush_fr tr
            have hc_scale : (rk_call (rCurScale rf)).val = cScale := by
              rw [hcall_ctrl (rCurScale rf) (by simp)]
              simp only [rChildPre, codeSeq, Code.run, Expr.eval,
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurScale rf ≠ rCurPc rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurScale rf ≠ rCurPos rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurScale rf ≠ rCurIsBit rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurScale rf ≠ rCurAux rf),
                Function.update_self,
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurTag rf) (by simp) sr)),
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rDepth rf) (by simp) sr))]
              exact hrPush_fr sr
            have hc_aux : (rk_call (rCurAux rf)).val = cAux := by
              rw [hcall_ctrl (rCurAux rf) (by simp)]
              simp only [rChildPre, codeSeq, Code.run, Expr.eval,
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurAux rf ≠ rCurPc rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurAux rf ≠ rCurPos rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurAux rf ≠ rCurIsBit rf),
                Function.update_self,
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurScale rf) (by simp) ar)),
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurTag rf) (by simp) ar)),
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rDepth rf) (by simp) ar))]
              exact hrPush_fr ar
            have hc_isBit : (rk_call (rCurIsBit rf)).val = cIsBit := by
              rw [hcall_ctrl (rCurIsBit rf) (by simp)]
              simp only [rChildPre, codeSeq, Code.run, Expr.eval,
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurIsBit rf ≠ rCurPc rf),
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurIsBit rf ≠ rCurPos rf),
                Function.update_self,
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurAux rf) (by simp) br)),
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurScale rf) (by simp) br)),
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurTag rf) (by simp) br)),
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rDepth rf) (by simp) br))]
              exact hrPush_fr br
            have hc_pos : (rk_call (rCurPos rf)).val = cPos := by
              rw [hcall_ctrl (rCurPos rf) (by simp)]
              simp only [rChildPre, codeSeq, Code.run, Expr.eval,
                Function.update_of_ne (by simp [Fin.ext_iff] : rCurPos rf ≠ rCurPc rf),
                Function.update_self,
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurIsBit rf) (by simp) pr)),
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurAux rf) (by simp) pr)),
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurScale rf) (by simp) pr)),
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurTag rf) (by simp) pr)),
                Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rDepth rf) (by simp) pr))]
              exact hrPush_fr pr
            have hc_pc : (rk_call (rCurPc rf)).val = 0 := by
              rw [hcall_ctrl (rCurPc rf) (by simp)]
              simp [rChildPre, codeSeq, Code.run, Expr.eval]
            have hc_zero : ∀ i : Fin (rf.words + 1), (rk_call (rFrame rf i)).val = 0 := fun i => by
              rw [hcall_decomp]; exact hczero i
            -- Step 2: Apply strong IH to the child call!
            obtain ⟨cSteps, hcSteps_le, _, hcRet⟩ := ih cScale hcScale_lt
              cTag cAux cIsBit cPos (d + 1) S' rk_call hcdom hcScale_lb hd1_le hS'_lt
              hc_done hc_depth hc_S hc_k0 hc_tag hc_scale hc_aux hc_isBit hc_pos hc_pc hc_zero
            obtain ⟨hret_done, hret_depth, hret_S, hret_k0, hret_tag, hret_sc, hret_aux,
              hret_ib, hret_pos, hret_pc, hret_r0, hret_ri⟩ :=
              hcRet d parVals S rfl hpar_lt_Bd rfl
            -- Step bound for child: cSteps ≤ (cScale + 2)^(2*H) ≤ (scale + 2)^H
            have hcSteps_H : cSteps ≤ (scale + 2) ^ H := by
              calc cSteps ≤ (cScale + 2) ^ (2 * H) := hcSteps_le
                _ = ((cScale + 2) ^ 2) ^ H := Nat.pow_mul ..
                _ ≤ (scale + 2) ^ H := Nat.pow_le_pow_left hcontract H
            refine ⟨mSteps + (1 + cSteps), ?_, ?_⟩
            · rw [Nat.add_mul, Nat.one_mul]; omega
            · have hiter : ((stepOnceCode rf E).run hpos_cap t pos)^[mSteps + (1 + cSteps)] regs0 =
                  ((stepOnceCode rf E).run hpos_cap t pos)^[cSteps] rk_call := by
                rw [show mSteps + (1 + cSteps) = cSteps + (1 + mSteps) by omega,
                  Function.iterate_add_apply, Function.iterate_add_apply]
                rfl
              rw [hiter, hst_next, hinstr]
              simp only [RecInstr.execWith]
              refine ⟨hret_done, hret_depth, hret_S, hret_k0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hret_tag]; dsimp only [parVals]; rw [hrPc_pres (rCurTag rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hktag]
              · rw [hret_sc]; dsimp only [parVals]; rw [hrPc_pres (rCurScale rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hksc]
              · rw [hret_aux]; dsimp only [parVals]; rw [hrPc_pres (rCurAux rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hkaux]
              · rw [hret_ib]; dsimp only [parVals]; rw [hrPc_pres (rCurIsBit rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hkib]
              · rw [hret_pos]; dsimp only [parVals]; rw [hrPc_pres (rCurPos rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hkpos]
              · rw [hret_pc]; exact hrPc_pc
              · intro i
                by_cases hi : i = 0
                · subst hi; simp [hret_r0, cTag, cScale, cAux, cIsBit, cPos]
                · have hi0 : i ≠ ⟨0, NeZero.pos (rf.words + 1)⟩ := hi
                  rw [hret_ri i hi, Function.update_of_ne hi0]
                  dsimp only [parVals]
                  rw [hrPc_pres (rFrame rf i) (Ne.symm (ctrl_ne_frame rf (rCurPc rf) (by simp) i))
                    (Ne.symm (ctrl_ne_frame rf (rTmp1 rf) (by simp) i))
                    (Ne.symm (ctrl_ne_frame rf (rTmp2 rf) (by simp) i)), hkfr i]
      -- Now apply `hsim` at `k = s` to reach `pc = rf.prog.length` and execute 1 final `handleDoneCode` step!
      obtain ⟨mSteps, hmSteps_le, hsd, hsdep, hsS, hsk0, _, _, _, _, _, hspc, hsfr⟩ :=
        hsim s (le_refl s)
      rw [hrun_end] at hspc hsfr
      set rPreDone := ((stepOnceCode rf E).run hpos_cap t pos)^[mSteps] regs0
      have htot_steps : mSteps + 1 ≤ (scale + 2) ^ (2 * H) := by
        have hbud := driver_step_budget hs_le
        dsimp only [H, drvBudgetHalfExp] at hmSteps_le ⊢
        omega
      have hdone_step : (stepOnceCode rf E).run hpos_cap t pos rPreDone =
          (handleDoneCode rf E).run hpos_cap t pos rPreDone := by
        unfold stepOnceCode
        simp only [Code.run, Expr.eval, hsd, ite_true]
        rw [dispatchPcCode_run hpos_cap t pos (rCurPc rf) _ _ rf.prog 0 rPreDone h1_lt_cap
          (Nat.zero_le _) (by omega)]
        simp only [hspc, Nat.sub_zero, List.getElem?_eq_none (le_refl _)]
      refine ⟨mSteps + 1, htot_steps, ?_, ?_⟩
      · -- Case d = 0: sets rFinalAns := endRegs 0, rDone := 1
        intro hd0
        rw [Function.iterate_succ_apply', hdone_step]
        have hdep0 : ((Expr.reg (rDepth rf)).eval hpos_cap t pos rPreDone).val = 0 := by
          rw [show ((Expr.reg (rDepth rf)).eval hpos_cap t pos rPreDone).val = d from hsdep, hd0]
        simp only [handleDoneCode, Code.run, hdep0, ite_true]
        simp only [codeSeq, Code.run, Expr.eval]
        refine ⟨by simp only [Function.update_self, Nat.mod_eq_of_lt h1_lt_cap], ?_⟩
        have hne_fd : rFinalAns rf ≠ rDone rf := fun h => Nat.zero_ne_one (congrArg Fin.val h)
        simp only [Function.update_of_ne hne_fd, Function.update_self]
        rw [hsfr 0]; exact hend_val
      · -- Case d = d' + 1: pops parent frame and writes return value into parent's rFrame 0
        intro d' parVals S_par hd_eq hpar_bd hS_enc
        rw [Function.iterate_succ_apply', hdone_step]
        unfold handleDoneCode
        simp only [Code.run, Expr.eval, hsdep, hd_eq, Nat.add_one_ne_zero, ite_false]
        -- Step A: rTmp3 := rFrame 0, rDepth := d'
        set rA := (codeSeq [.set (rTmp3 rf) (.reg (rFrame rf 0)),
          .set (rDepth rf) (.arith .sub (.reg (rDepth rf)) (.const 1))]).run hpos_cap t pos rPreDone
        have hrA_t3 : (rA (rTmp3 rf)).val = spec tag scale aux isBit fpos := by
          simp only [rA, codeSeq, Code.run, Expr.eval,
            Function.update_of_ne (by simp [Fin.ext_iff] : rTmp3 rf ≠ rDepth rf), Function.update_self]
          rw [hsfr 0]; exact hend_val
        have hrA_dep : (rA (rDepth rf)).val = d' := by
          simp only [rA, codeSeq, Code.run, Expr.eval, Arith.eval, Function.update_self,
            Function.update_of_ne (by simp [Fin.ext_iff] : rDepth rf ≠ rTmp3 rf), hsdep, hd_eq,
            Nat.mod_eq_of_lt h1_lt_cap, Nat.add_sub_cancel]
          exact Nat.mod_eq_of_lt (by have := (rPreDone (rDepth rf)).isLt; omega)
        have hrA_pres : ∀ c, c ≠ rTmp3 rf → c ≠ rDepth rf → rA c = rPreDone c := fun c h1 h2 => by
          simp only [rA, codeSeq, Code.run, Function.update_of_ne h1, Function.update_of_ne h2]
        -- Step B: computeRadixCode -> rTmp1 = levelBits k0 d', rTmp2 = B_{d'}
        let B_par := 2 ^ (E * levelBits k0 d')
        set rB := (computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E).run
          hpos_cap t pos rA
        obtain ⟨_, hrB_B, hrB_pres⟩ := computeRadixCode_run hpos_cap t pos
          (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E (by simp [Fin.ext_iff]) rA h2_lt_cap hE_lt_cap
          (by rw [hrA_pres (rK0 rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hsk0]; omega)
          (by rw [hrA_pres (rK0 rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hsk0]; exact hEK0_lt_cap)
          (by rw [hrA_pres (rK0 rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hsk0, hrA_dep]; exact hpowE_lt_cap d')
        have hrB_B' : (rB (rTmp2 rf)).val = B_par := by
          change ((computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E).run hpos_cap t pos rA (rTmp2 rf)).val = B_par
          rw [hrB_B, hrA_pres (rK0 rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hsk0, hrA_dep]
        have hrB_S : (rB (rStack rf)).val = encodeWords B_par S_par ((drvFrameRegs rf).map parVals) := by
          rw [show rB (rStack rf) = rA (rStack rf) from
              hrB_pres (rStack rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
            hrA_pres (rStack rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hsS, hS_enc]
        -- Step C: popRegsCode -> restores S_par and all drvFrameRegs
        set rPop := (popRegsCode (rStack rf) (rTmp2 rf) (drvFrameRegs rf).reverse).run
          hpos_cap t pos rB
        obtain ⟨hPop_S, hPop_fr, hPop_pres⟩ := popRegsCode_run hpos_cap t pos
          (rStack rf) (rTmp2 rf) (drvFrameRegs rf) (by simp [Fin.ext_iff])
          (not_mem_drvFrameRegs rf (rStack rf) (Or.inl (by simp)))
          (not_mem_drvFrameRegs rf (rTmp2 rf) (Or.inr (by simp)))
          (drvFrameRegs_nodup rf) rB S_par parVals
          (by rw [hrB_B']; exact Nat.pow_pos (by decide))
          (by intro r hr; rw [hrB_B']; exact hpar_bd r hr)
          (by rw [hrB_B']; exact hrB_S)
        -- Connect full handleDoneCode execution to setting rFrame 0 := rTmp3 on rPop
        have hdone_eq : (codeSeq
            [ .set (rTmp3 rf) (.reg (rFrame rf 0)),
              .set (rDepth rf) (.arith .sub (.reg (rDepth rf)) (.const 1)),
              computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E,
              popRegsCode (rStack rf) (rTmp2 rf) (drvFrameRegs rf).reverse,
              .set (rFrame rf 0) (.reg (rTmp3 rf)) ]).run hpos_cap t pos rPreDone =
            Function.update rPop (rFrame rf 0) (rPop (rTmp3 rf)) := by
          have hsp :
              [ .set (rTmp3 rf) (.reg (rFrame rf 0)),
                .set (rDepth rf) (.arith .sub (.reg (rDepth rf)) (.const 1)),
                computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E,
                popRegsCode (rStack rf) (rTmp2 rf) (drvFrameRegs rf).reverse,
                .set (rFrame rf 0) (.reg (rTmp3 rf)) ] =
              ([ .set (rTmp3 rf) (.reg (rFrame rf 0)),
                 .set (rDepth rf) (.arith .sub (.reg (rDepth rf)) (.const 1)) ] ++
               [ computeRadixCode (rK0 rf) (rDepth rf) (rTmp1 rf) (rTmp2 rf) E ]) ++
              ([ popRegsCode (rStack rf) (rTmp2 rf) (drvFrameRegs rf).reverse ] ++
               [ .set (rFrame rf 0) (.reg (rTmp3 rf)) ]) := rfl
          rw [hsp, codeSeq_append, codeSeq_append, codeSeq_append]
          rfl
        rw [hdone_eq]
        have hrPop_t3 : (rPop (rTmp3 rf)).val = spec tag scale aux isBit fpos := by
          rw [show rPop (rTmp3 rf) = rB (rTmp3 rf) from
              hPop_pres (rTmp3 rf) (by simp [Fin.ext_iff])
                (not_mem_drvFrameRegs rf (rTmp3 rf) (Or.inr (by simp))),
            show rB (rTmp3 rf) = rA (rTmp3 rf) from
              hrB_pres (rTmp3 rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrA_t3]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (ctrl_ne_frame rf (rDone rf) (by simp) 0),
            show rPop (rDone rf) = rB (rDone rf) from
              hPop_pres (rDone rf) (by simp [Fin.ext_iff])
                (not_mem_drvFrameRegs rf (rDone rf) (Or.inl (by simp))),
            show rB (rDone rf) = rA (rDone rf) from
              hrB_pres (rDone rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
            hrA_pres (rDone rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hsd]
        · rw [Function.update_of_ne (ctrl_ne_frame rf (rDepth rf) (by simp) 0),
            show rPop (rDepth rf) = rB (rDepth rf) from
              hPop_pres (rDepth rf) (by simp [Fin.ext_iff])
                (not_mem_drvFrameRegs rf (rDepth rf) (Or.inl (by simp))),
            show rB (rDepth rf) = rA (rDepth rf) from
              hrB_pres (rDepth rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrA_dep]
        · rw [Function.update_of_ne (ctrl_ne_frame rf (rStack rf) (by simp) 0)]; exact hPop_S
        · rw [Function.update_of_ne (ctrl_ne_frame rf (rK0 rf) (by simp) 0),
            show rPop (rK0 rf) = rB (rK0 rf) from
              hPop_pres (rK0 rf) (by simp [Fin.ext_iff])
                (not_mem_drvFrameRegs rf (rK0 rf) (Or.inl (by simp))),
            show rB (rK0 rf) = rA (rK0 rf) from
              hrB_pres (rK0 rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
            hrA_pres (rK0 rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hsk0]
        · rw [Function.update_of_ne (ctrl_ne_frame rf (rCurTag rf) (by simp) 0)]
          exact hPop_fr (rCurTag rf) (by simp [drvFrameRegs])
        · rw [Function.update_of_ne (ctrl_ne_frame rf (rCurScale rf) (by simp) 0)]
          exact hPop_fr (rCurScale rf) (by simp [drvFrameRegs])
        · rw [Function.update_of_ne (ctrl_ne_frame rf (rCurAux rf) (by simp) 0)]
          exact hPop_fr (rCurAux rf) (by simp [drvFrameRegs])
        · rw [Function.update_of_ne (ctrl_ne_frame rf (rCurIsBit rf) (by simp) 0)]
          exact hPop_fr (rCurIsBit rf) (by simp [drvFrameRegs])
        · rw [Function.update_of_ne (ctrl_ne_frame rf (rCurPos rf) (by simp) 0)]
          exact hPop_fr (rCurPos rf) (by simp [drvFrameRegs])
        · rw [Function.update_of_ne (ctrl_ne_frame rf (rCurPc rf) (by simp) 0)]
          exact hPop_fr (rCurPc rf) (by simp [drvFrameRegs])
        · simp only [Function.update_self, hrPop_t3]
        · intro i hi
          rw [Function.update_of_ne (fun h => hi (rFrame_injective rf h))]
          exact hPop_fr (rFrame rf i) (by rw [drvFrameRegs, List.mem_append]; exact Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩))
  -- Now trace the top-level startup of `compileRecFSM` on `t = headerInput scale₀ aux₀`!
  change ((compileRecFSM rf wordExp localStepExp fixedTag fixedIsBit).program.run hpos_cap t pos
    (fun _ => ⟨0, hpos_cap⟩) (rFinalAns rf)).val = _
  dsimp only [compileRecFSM]
  let init0 : Fin (drvNumRegs rf) → Fin cap := fun _ => ⟨0, hpos_cap⟩
  -- 1. Scan scale₀ into rCurScale
  set r1 := (scanUnaryCode (rCurScale rf) (rTmp1 rf) (.const 0)).run hpos_cap t pos init0
  obtain ⟨hr1_sc, hr1_pres⟩ := scanUnaryCode_run hpos_cap t pos (rCurScale rf) (rTmp1 rf)
    (by simp [Fin.ext_iff]) (.const 0) 0 scale₀ init0
    (fun _ _ => by simp [Expr.eval]) h1_lt_cap hlen_lt_cap (by omega) (by omega)
    (fun j hj => by simp [t, headerInput_read, hj, show j < scale₀ + 1 by omega])
    (by simp [t, headerInput_read])
  -- 2. Scan aux₀ into rCurAux
  set r2 := (scanUnaryCode (rCurAux rf) (rTmp1 rf)
    (.arith .add (.reg (rCurScale rf)) (.const 1))).run hpos_cap t pos r1
  obtain ⟨hr2_aux, hr2_pres⟩ := scanUnaryCode_run hpos_cap t pos (rCurAux rf) (rTmp1 rf)
    (by simp [Fin.ext_iff]) (.arith .add (.reg (rCurScale rf)) (.const 1)) (scale₀ + 1) aux₀ r1
    (fun r' hr' => by
      simp only [Expr.eval, Arith.eval,
        hr' (rCurScale rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        show (r1 (rCurScale rf)).val = scale₀ from hr1_sc,
        Nat.mod_eq_of_lt h1_lt_cap, Nat.mod_eq_of_lt (by omega : scale₀ + 1 < cap)])
    h1_lt_cap hlen_lt_cap (by omega) (by omega)
    (fun j hj => by
      have hge : ¬ scale₀ + 1 + j < scale₀ + 1 := by omega
      simp [t, headerInput_read, hge, hj])
    (by
      have hge : ¬ scale₀ + 1 + aux₀ < scale₀ + 1 := by omega
      simp [t, headerInput_read, hge])
  have hr2_sc : (r2 (rCurScale rf)).val = scale₀ := by
    rw [show r2 (rCurScale rf) = r1 (rCurScale rf) from
      hr2_pres (rCurScale rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    exact hr1_sc
  -- 3. Compute k0 = Nat.clog 2 (scale₀ + 2)
  set r3 := (computeK0Code (rCurScale rf) (rK0 rf) (rTmp1 rf) (rTmp2 rf)).run hpos_cap t pos r2
  obtain ⟨hr3_k0, hr3_pres⟩ := computeK0Code_run hpos_cap t pos
    (rCurScale rf) (rK0 rf) (rTmp1 rf) (rTmp2 rf) (by simp [Fin.ext_iff]) r2
    (by rw [hr2_sc]; exact h2scale0_lt_cap)
  have hr3_k0' : (r3 (rK0 rf)).val = k0 := by
    change ((computeK0Code (rCurScale rf) (rK0 rf) (rTmp1 rf) (rTmp2 rf)).run hpos_cap t pos r2 (rK0 rf)).val = k0
    rw [hr3_k0, hr2_sc]
  have hr3_sc : (r3 (rCurScale rf)).val = scale₀ := by
    rw [show r3 (rCurScale rf) = r2 (rCurScale rf) from
      hr3_pres (rCurScale rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
      hr2_sc]
  have hr3_aux : (r3 (rCurAux rf)).val = aux₀ := by
    rw [show r3 (rCurAux rf) = r2 (rCurAux rf) from
      hr3_pres (rCurAux rf) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    exact hr2_aux
  have hr3_fr : ∀ i : Fin (rf.words + 1), (r3 (rFrame rf i)).val = 0 := fun i => by
    rw [show r3 (rFrame rf i) = r2 (rFrame rf i) from
        hr3_pres (rFrame rf i) (Ne.symm (ctrl_ne_frame rf (rK0 rf) (by simp) i))
          (Ne.symm (ctrl_ne_frame rf (rTmp1 rf) (by simp) i))
          (Ne.symm (ctrl_ne_frame rf (rTmp2 rf) (by simp) i)),
      show r2 (rFrame rf i) = r1 (rFrame rf i) from
        hr2_pres (rFrame rf i) (Ne.symm (ctrl_ne_frame rf (rCurAux rf) (by simp) i))
          (Ne.symm (ctrl_ne_frame rf (rTmp1 rf) (by simp) i)),
      show r1 (rFrame rf i) = init0 (rFrame rf i) from
        hr1_pres (rFrame rf i) (Ne.symm (ctrl_ne_frame rf (rCurScale rf) (by simp) i))
          (Ne.symm (ctrl_ne_frame rf (rTmp1 rf) (by simp) i))]
  -- 4. Initialize metadata & budget
  let setupRest : List (Code (drvNumRegs rf)) :=
    [ .set (rCurTag rf) (.const fixedTag),
      .set (rCurIsBit rf) (.const fixedIsBit),
      .set (rCurPos rf) (if fixedIsBit = 0 then .const 0 else .position),
      .set (rCurPc rf) (.const 0),
      .set (rDepth rf) (.const 0),
      .set (rStack rf) (.const 0),
      .set (rDone rf) (.const 0) ]
  set r4 := (codeSeq setupRest).run hpos_cap t pos r3
  set r5 := (setPowLenPlusTwoCode (rTmp1 rf) (rTmp2 rf) (2 * H)).run hpos_cap t pos r4
  obtain ⟨hr5_bud, hr5_pres⟩ := setPowLenPlusTwoCode_run hpos_cap t pos (rTmp1 rf) (rTmp2 rf)
    (by simp [Fin.ext_iff]) (2 * H) r4 ht2_lt_cap hbudget_lt_cap
  -- Check bounds on fixedIsBit and pos0 from hdom₀
  obtain ⟨_, _, _, hib_b, hpos0_b⟩ := himp.dom_bounds _ _ _ _ _ hdom₀
  have hisBit_lt_cap : fixedIsBit < cap := by
    have h1 : (scale₀ + 2) ^ wordExp ≤ (t.length + 2) ^ E :=
      (Nat.pow_le_pow_left hscale0_le_t wordExp).trans
        (Nat.pow_le_pow_right (by omega) hE_ge_word)
    exact lt_trans (lt_of_lt_of_le hib_b h1) (hpow_lt_cap E (by omega))
  have hpos0_lt_cap : (if fixedIsBit = 0 then 0 else pos) < cap := by
    have h1 : (scale₀ + 2) ^ wordExp ≤ (t.length + 2) ^ E :=
      (Nat.pow_le_pow_left hscale0_le_t wordExp).trans
        (Nat.pow_le_pow_right (by omega) hE_ge_word)
    exact lt_trans (lt_of_lt_of_le hpos0_b h1) (hpow_lt_cap E (by omega))
  have hne_ctrl : ∀ {a b : ℕ} {ha hb}, a ≠ b →
      (⟨a, ha⟩ : Fin (drvNumRegs rf)) ≠ ⟨b, hb⟩ :=
    fun h hab => h (congrArg Fin.val hab)
  -- Verify r5 satisfies all root preconditions of hframe_run
  have hr5_done : (r5 (rDone rf)).val = 0 := by
    rw [show r5 (rDone rf) = r4 (rDone rf) from hr5_pres (rDone rf) (hne_ctrl (by decide)) (hne_ctrl (by decide))]
    simp only [r4, setupRest, codeSeq, Code.run, Expr.eval, Function.update_self, Nat.zero_mod]
  have hr5_depth : (r5 (rDepth rf)).val = 0 := by
    rw [show r5 (rDepth rf) = r4 (rDepth rf) from hr5_pres (rDepth rf) (hne_ctrl (by decide)) (hne_ctrl (by decide))]
    simp only [r4, setupRest, codeSeq, Code.run, Expr.eval,
      Function.update_of_ne (hne_ctrl (by decide) : rDepth rf ≠ rDone rf),
      Function.update_of_ne (hne_ctrl (by decide) : rDepth rf ≠ rStack rf),
      Function.update_self, Nat.zero_mod]
  have hr5_S : (r5 (rStack rf)).val = 0 := by
    rw [show r5 (rStack rf) = r4 (rStack rf) from hr5_pres (rStack rf) (hne_ctrl (by decide)) (hne_ctrl (by decide))]
    simp only [r4, setupRest, codeSeq, Code.run, Expr.eval,
      Function.update_of_ne (hne_ctrl (by decide) : rStack rf ≠ rDone rf),
      Function.update_self, Nat.zero_mod]
  have hr5_k0 : (r5 (rK0 rf)).val = k0 := by
    rw [show r5 (rK0 rf) = r4 (rK0 rf) from hr5_pres (rK0 rf) (hne_ctrl (by decide)) (hne_ctrl (by decide))]
    simp only [r4, setupRest, codeSeq, Code.run,
      Function.update_of_ne (hne_ctrl (by decide) : rK0 rf ≠ rDone rf),
      Function.update_of_ne (hne_ctrl (by decide) : rK0 rf ≠ rStack rf),
      Function.update_of_ne (hne_ctrl (by decide) : rK0 rf ≠ rDepth rf),
      Function.update_of_ne (hne_ctrl (by decide) : rK0 rf ≠ rCurPc rf),
      Function.update_of_ne (hne_ctrl (by decide) : rK0 rf ≠ rCurPos rf),
      Function.update_of_ne (hne_ctrl (by decide) : rK0 rf ≠ rCurIsBit rf),
      Function.update_of_ne (hne_ctrl (by decide) : rK0 rf ≠ rCurTag rf), hr3_k0']
  have hr5_tag : (r5 (rCurTag rf)).val = fixedTag := by
    rw [show r5 (rCurTag rf) = r4 (rCurTag rf) from hr5_pres (rCurTag rf) (hne_ctrl (by decide)) (hne_ctrl (by decide))]
    simp only [r4, setupRest, codeSeq, Code.run, Expr.eval,
      Function.update_of_ne (hne_ctrl (by decide) : rCurTag rf ≠ rDone rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurTag rf ≠ rStack rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurTag rf ≠ rDepth rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurTag rf ≠ rCurPc rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurTag rf ≠ rCurPos rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurTag rf ≠ rCurIsBit rf),
      Function.update_self, Nat.mod_eq_of_lt htag_lt_cap]
  have hr5_sc : (r5 (rCurScale rf)).val = scale₀ := by
    rw [show r5 (rCurScale rf) = r4 (rCurScale rf) from hr5_pres (rCurScale rf) (hne_ctrl (by decide)) (hne_ctrl (by decide))]
    simp only [r4, setupRest, codeSeq, Code.run,
      Function.update_of_ne (hne_ctrl (by decide) : rCurScale rf ≠ rDone rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurScale rf ≠ rStack rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurScale rf ≠ rDepth rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurScale rf ≠ rCurPc rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurScale rf ≠ rCurPos rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurScale rf ≠ rCurIsBit rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurScale rf ≠ rCurTag rf), hr3_sc]
  have hr5_aux : (r5 (rCurAux rf)).val = aux₀ := by
    rw [show r5 (rCurAux rf) = r4 (rCurAux rf) from hr5_pres (rCurAux rf) (hne_ctrl (by decide)) (hne_ctrl (by decide))]
    simp only [r4, setupRest, codeSeq, Code.run,
      Function.update_of_ne (hne_ctrl (by decide) : rCurAux rf ≠ rDone rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurAux rf ≠ rStack rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurAux rf ≠ rDepth rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurAux rf ≠ rCurPc rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurAux rf ≠ rCurPos rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurAux rf ≠ rCurIsBit rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurAux rf ≠ rCurTag rf), hr3_aux]
  have hr5_ib : (r5 (rCurIsBit rf)).val = fixedIsBit := by
    rw [show r5 (rCurIsBit rf) = r4 (rCurIsBit rf) from hr5_pres (rCurIsBit rf) (hne_ctrl (by decide)) (hne_ctrl (by decide))]
    simp only [r4, setupRest, codeSeq, Code.run, Expr.eval,
      Function.update_of_ne (hne_ctrl (by decide) : rCurIsBit rf ≠ rDone rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurIsBit rf ≠ rStack rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurIsBit rf ≠ rDepth rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurIsBit rf ≠ rCurPc rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurIsBit rf ≠ rCurPos rf),
      Function.update_self, Nat.mod_eq_of_lt hisBit_lt_cap]
  have hr5_pos : (r5 (rCurPos rf)).val = if fixedIsBit = 0 then 0 else pos := by
    rw [show r5 (rCurPos rf) = r4 (rCurPos rf) from hr5_pres (rCurPos rf) (hne_ctrl (by decide)) (hne_ctrl (by decide))]
    by_cases hfb : fixedIsBit = 0
    · simp only [r4, setupRest, codeSeq, Code.run, hfb, ite_true, Expr.eval,
        Function.update_of_ne (hne_ctrl (by decide) : rCurPos rf ≠ rDone rf),
        Function.update_of_ne (hne_ctrl (by decide) : rCurPos rf ≠ rStack rf),
        Function.update_of_ne (hne_ctrl (by decide) : rCurPos rf ≠ rDepth rf),
        Function.update_of_ne (hne_ctrl (by decide) : rCurPos rf ≠ rCurPc rf),
        Function.update_self, Nat.zero_mod]
    · have hp_lt : pos < cap := by simpa [hfb] using hpos0_lt_cap
      simp only [r4, setupRest, codeSeq, Code.run, hfb, ite_false, Expr.eval,
        Function.update_of_ne (hne_ctrl (by decide) : rCurPos rf ≠ rDone rf),
        Function.update_of_ne (hne_ctrl (by decide) : rCurPos rf ≠ rStack rf),
        Function.update_of_ne (hne_ctrl (by decide) : rCurPos rf ≠ rDepth rf),
        Function.update_of_ne (hne_ctrl (by decide) : rCurPos rf ≠ rCurPc rf),
        Function.update_self, Nat.mod_eq_of_lt hp_lt]
  have hr5_pc : (r5 (rCurPc rf)).val = 0 := by
    rw [show r5 (rCurPc rf) = r4 (rCurPc rf) from hr5_pres (rCurPc rf) (hne_ctrl (by decide)) (hne_ctrl (by decide))]
    simp only [r4, setupRest, codeSeq, Code.run, Expr.eval,
      Function.update_of_ne (hne_ctrl (by decide) : rCurPc rf ≠ rDone rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurPc rf ≠ rStack rf),
      Function.update_of_ne (hne_ctrl (by decide) : rCurPc rf ≠ rDepth rf),
      Function.update_self, Nat.zero_mod]
  have hr5_fr : ∀ i : Fin (rf.words + 1), (r5 (rFrame rf i)).val = 0 := fun i => by
    rw [show r5 (rFrame rf i) = r4 (rFrame rf i) from
      hr5_pres (rFrame rf i) (Ne.symm (ctrl_ne_frame rf (rTmp1 rf) (by simp) i))
        (Ne.symm (ctrl_ne_frame rf (rTmp2 rf) (by simp) i))]
    simp only [r4, setupRest, codeSeq, Code.run,
      Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rDone rf) (by simp) i)),
      Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rStack rf) (by simp) i)),
      Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rDepth rf) (by simp) i)),
      Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurPc rf) (by simp) i)),
      Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurPos rf) (by simp) i)),
      Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurIsBit rf) (by simp) i)),
      Function.update_of_ne (Ne.symm (ctrl_ne_frame rf (rCurTag rf) (by simp) i)),
      hr3_fr i]
  -- 5. Apply hframe_run at root depth 0!
  obtain ⟨rootSteps, hrootSteps_le, hroot_done, _⟩ := hframe_run scale₀ fixedTag aux₀ fixedIsBit
    (if fixedIsBit = 0 then 0 else pos) 0 0 r5 hdom₀ (Nat.le_pow_clog (by decide) _)
    (Nat.zero_le _) (by rw [stackCap_zero]; decide)
    hr5_done hr5_depth hr5_S hr5_k0 hr5_tag hr5_sc hr5_aux hr5_ib hr5_pos hr5_pc hr5_fr
  obtain ⟨hd1, hans⟩ := hroot_done rfl
  -- Connect full program run to iterating stepOnceCode `(t.length + 2) ^ (2 * H)` times from r5
  have hprog_eq :
      (codeSeq
        [ scanUnaryCode (rCurScale rf) (rTmp1 rf) (.const 0),
          scanUnaryCode (rCurAux rf) (rTmp1 rf) (.arith .add (.reg (rCurScale rf)) (.const 1)),
          computeK0Code (rCurScale rf) (rK0 rf) (rTmp1 rf) (rTmp2 rf),
          .set (rCurTag rf) (.const fixedTag),
          .set (rCurIsBit rf) (.const fixedIsBit),
          .set (rCurPos rf) (if fixedIsBit = 0 then .const 0 else .position),
          .set (rCurPc rf) (.const 0),
          .set (rDepth rf) (.const 0),
          .set (rStack rf) (.const 0),
          .set (rDone rf) (.const 0),
          setPowLenPlusTwoCode (rTmp1 rf) (rTmp2 rf) (2 * H),
          .repeat (.reg (rTmp1 rf)) (stepOnceCode rf E) ]).run hpos_cap t pos init0 =
      ((stepOnceCode rf E).run hpos_cap t pos)^[(t.length + 2) ^ (2 * H)] r5 := by
    have hsp :
        [ scanUnaryCode (rCurScale rf) (rTmp1 rf) (.const 0),
          scanUnaryCode (rCurAux rf) (rTmp1 rf) (.arith .add (.reg (rCurScale rf)) (.const 1)),
          computeK0Code (rCurScale rf) (rK0 rf) (rTmp1 rf) (rTmp2 rf),
          .set (rCurTag rf) (.const fixedTag),
          .set (rCurIsBit rf) (.const fixedIsBit),
          .set (rCurPos rf) (if fixedIsBit = 0 then .const 0 else .position),
          .set (rCurPc rf) (.const 0),
          .set (rDepth rf) (.const 0),
          .set (rStack rf) (.const 0),
          .set (rDone rf) (.const 0),
          setPowLenPlusTwoCode (rTmp1 rf) (rTmp2 rf) (2 * H),
          .repeat (.reg (rTmp1 rf)) (stepOnceCode rf E) ] =
        ([ scanUnaryCode (rCurScale rf) (rTmp1 rf) (.const 0) ] ++
         [ scanUnaryCode (rCurAux rf) (rTmp1 rf) (.arith .add (.reg (rCurScale rf)) (.const 1)) ]) ++
        ([ computeK0Code (rCurScale rf) (rK0 rf) (rTmp1 rf) (rTmp2 rf) ] ++ setupRest) ++
        ([ setPowLenPlusTwoCode (rTmp1 rf) (rTmp2 rf) (2 * H) ] ++
         [ .repeat (.reg (rTmp1 rf)) (stepOnceCode rf E) ]) := rfl
    rw [hsp, codeSeq_append, codeSeq_append, codeSeq_append, codeSeq_append, codeSeq_append]
    simp only [codeSeq, Code.run, Expr.eval, hr5_bud, r5, r4, r3, r2, r1]
  rw [hprog_eq]
  have hbud_ge : rootSteps ≤ (t.length + 2) ^ (2 * H) :=
    hrootSteps_le.trans (Nat.pow_le_pow_left hscale0_le_t (2 * H))
  have hsplit : (t.length + 2) ^ (2 * H) = ((t.length + 2) ^ (2 * H) - rootSteps) + rootSteps := by
    omega
  rw [hsplit, Function.iterate_add_apply,
    stepOnceCode_iter_done hpos_cap t pos rf E _ (by rw [hd1]; decide)]
  exact hans

end DriverMachine

end DepthReduction.Uniform.ContractingStack
