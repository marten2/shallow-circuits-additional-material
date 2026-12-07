module

public import DepthReduction.Uniform.Logspace
public import DepthReduction.Uniform.ContractingStackArith

/-! # Layer 2A: Flat finite-state machine IR and compiler for `Logspace.Query`

Compiles every `Logspace.Query` (`counter`, `pullback`, `pullbackAt`, `pullbackIndexed`,
`reindex`, `arithAt`, `addLengths`, `appendBits`) into a flat finite-state instruction list
`FlatFSM` with verified exact semantics, polynomial step count, and polynomial word bound.
-/

@[expose] public section

namespace DepthReduction.Uniform.ContractingStack

/-! ## Flat FSM instruction set and execution semantics -/

/-- Minimal flat instruction set with read-only length, position, and bit oracle. -/
inductive FlatInstr (w : ℕ) where
  | setConst (dst : Fin w) (val : ℕ)
  | copy (dst src : Fin w)
  | loadLen (dst : Fin w)
  | loadPos (dst : Fin w)
  | arith (op : Arith) (dst left right : Fin w)
  | askBit (dst idx : Fin w)
  | branchZero (cond : Fin w) (target : ℕ)
  | jump (target : ℕ)

/-- Single-instruction semantics on unbounded natural registers. -/
def FlatInstr.exec {w : ℕ} (len : ℕ) (bit : ℕ → Bool) (pos : ℕ)
    (pc : ℕ) (regs : Fin w → ℕ) : FlatInstr w → ℕ × (Fin w → ℕ)
  | .setConst d v => (pc + 1, Function.update regs d v)
  | .copy d s => (pc + 1, Function.update regs d (regs s))
  | .loadLen d => (pc + 1, Function.update regs d len)
  | .loadPos d => (pc + 1, Function.update regs d pos)
  | .arith op d l r => (pc + 1, Function.update regs d (op.eval (regs l) (regs r)))
  | .askBit d idx => (pc + 1, Function.update regs d (bit (regs idx)).toNat)
  | .branchZero c tgt => (if regs c = 0 then tgt else pc + 1, regs)
  | .jump tgt => (tgt, regs)

/-- Single step of a flat program. States with `pc ≥ prog.length` are fixed points. -/
def FlatProg.step {w : ℕ} (prog : List (FlatInstr w)) (len : ℕ) (bit : ℕ → Bool) (pos : ℕ)
    (st : ℕ × (Fin w → ℕ)) : ℕ × (Fin w → ℕ) :=
  match prog[st.1]? with
  | some instr => instr.exec len bit pos st.1 st.2
  | none => st

/-- A compiled flat FSM with `words + 1` registers (output in register `0`). -/
structure FlatFSM where
  words : ℕ
  prog : List (FlatInstr (words + 1))

def FlatFSM.step (f : FlatFSM) (len : ℕ) (bit : ℕ → Bool) (pos : ℕ)
    (st : ℕ × (Fin (f.words + 1) → ℕ)) : ℕ × (Fin (f.words + 1) → ℕ) :=
  FlatProg.step f.prog len bit pos st

/-- All jump targets lie within `[0, prog.length]`. -/
def FlatProg.ValidTargets {w : ℕ} (prog : List (FlatInstr w)) : Prop :=
  ∀ instr ∈ prog,
    match instr with
    | .branchZero _ tgt => tgt ≤ prog.length
    | .jump tgt => tgt ≤ prog.length
    | _ => True

def FlatFSM.ValidTargets (f : FlatFSM) : Prop := FlatProg.ValidTargets f.prog

/-! ## Slice matching and bounded execution judgments -/

/-- `sub` appears contiguously inside `big` starting at index `base`. -/
def SliceAt {α : Type} (big sub : List α) (base : ℕ) : Prop :=
  ∀ i (hi : i < sub.length), big[base + i]? = some sub[i]

theorem SliceAt.refl {α : Type} (xs : List α) : SliceAt xs xs 0 := by
  intro i hi
  simp [hi]

theorem SliceAt.append_left {α : Type} {big a b : List α} {base : ℕ}
    (h : SliceAt big (a ++ b) base) : SliceAt big a base := by
  intro i hi
  have hi' : i < (a ++ b).length := by simp; omega
  simpa [List.getElem_append_left hi] using h i hi'

theorem SliceAt.append_right {α : Type} {big a b : List α} {base : ℕ}
    (h : SliceAt big (a ++ b) base) : SliceAt big b (base + a.length) := by
  intro i hi
  have hi' : a.length + i < (a ++ b).length := by simp; omega
  have hget := h (a.length + i) hi'
  rw [← Nat.add_assoc] at hget
  rw [List.getElem_append_right (Nat.le_add_right a.length i)] at hget
  simpa using hget

theorem SliceAt.cons_head {α : Type} {big : List α} {x : α} {xs : List α} {base : ℕ}
    (h : SliceAt big (x :: xs) base) : big[base]? = some x := by
  simpa using h 0 (Nat.zero_lt_succ xs.length)

theorem SliceAt.cons_tail {α : Type} {big : List α} {x : α} {xs : List α} {base : ℕ}
    (h : SliceAt big (x :: xs) base) : SliceAt big xs (base + 1) := by
  intro i hi
  have hi' : i + 1 < (x :: xs).length := by simp; omega
  have hget := h (i + 1) hi'
  simpa [Nat.add_assoc, Nat.add_comm 1 i] using hget

theorem SliceAt.single {α : Type} {big : List α} {x : α} {base : ℕ}
    (h : SliceAt big [x] base) : big[base]? = some x :=
  h.cons_head

theorem SliceAt.cast_base {α : Type} {big sub : List α} {b1 b2 : ℕ}
    (h : SliceAt big sub b1) (heq : b1 = b2) : SliceAt big sub b2 := heq ▸ h

/-- Execution from `(startPc, regs0)` to `(endPc, regs1)` in `steps` steps,
with every intermediate register value strictly `< bound`. -/
def RunsProg {w : ℕ} (prog : List (FlatInstr w)) (len : ℕ) (bit : ℕ → Bool) (pos : ℕ)
    (bound : ℕ) (startPc endPc steps : ℕ) (regs0 regs1 : Fin w → ℕ) : Prop :=
  (FlatProg.step prog len bit pos)^[steps] (startPc, regs0) = (endPc, regs1) ∧
  ∀ k ≤ steps, ∀ r, ((FlatProg.step prog len bit pos)^[k] (startPc, regs0)).2 r < bound

theorem RunsProg.refl {w : ℕ} {prog : List (FlatInstr w)} {len : ℕ} {bit : ℕ → Bool}
    {pos bound pc : ℕ} {regs : Fin w → ℕ} (hb : ∀ r, regs r < bound) :
    RunsProg prog len bit pos bound pc pc 0 regs regs := by
  refine ⟨rfl, ?_⟩
  intro k hk r
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst hk0
  exact hb r

theorem RunsProg.single {w : ℕ} {prog : List (FlatInstr w)} {len : ℕ} {bit : ℕ → Bool}
    {pos bound pc : ℕ} {regs : Fin w → ℕ} {instr : FlatInstr w}
    (hget : prog[pc]? = some instr)
    (hb0 : ∀ r, regs r < bound)
    (hb1 : ∀ r, (instr.exec len bit pos pc regs).2 r < bound) :
    RunsProg prog len bit pos bound pc (instr.exec len bit pos pc regs).1 1 regs
      (instr.exec len bit pos pc regs).2 := by
  refine ⟨?_, ?_⟩
  · simp [FlatProg.step, hget]
  · intro k hk r
    cases k with
    | zero => exact hb0 r
    | succ k' =>
      have hk0 : k' = 0 := by omega
      subst hk0
      simpa [FlatProg.step, hget] using hb1 r

theorem RunsProg.trans {w : ℕ} {prog : List (FlatInstr w)} {len : ℕ} {bit : ℕ → Bool}
    {pos bound pc0 pc1 pc2 s1 s2 : ℕ} {r0 r1 r2 : Fin w → ℕ}
    (h1 : RunsProg prog len bit pos bound pc0 pc1 s1 r0 r1)
    (h2 : RunsProg prog len bit pos bound pc1 pc2 s2 r1 r2) :
    RunsProg prog len bit pos bound pc0 pc2 (s1 + s2) r0 r2 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm s1 s2, Function.iterate_add_apply, h1.1, h2.1]
  · intro k hk r
    by_cases hk1 : k ≤ s1
    · exact h1.2 k hk1 r
    · have hk2 : k - s1 ≤ s2 := by omega
      have hsplit : k = (k - s1) + s1 := by omega
      rw [hsplit, Function.iterate_add_apply, h1.1]
      exact h2.2 (k - s1) hk2 r

theorem RunsProg.mono_bound {w : ℕ} {prog : List (FlatInstr w)} {len : ℕ} {bit : ℕ → Bool}
    {pos b1 b2 pc0 pc1 s : ℕ} {r0 r1 : Fin w → ℕ}
    (h : RunsProg prog len bit pos b1 pc0 pc1 s r0 r1) (hle : b1 ≤ b2) :
    RunsProg prog len bit pos b2 pc0 pc1 s r0 r1 :=
  ⟨h.1, fun k hk r => (h.2 k hk r).trans_le hle⟩

/-- Top-level exact termination of a `FlatFSM`: first reaches `f.prog.length` at `steps`. -/
def FlatFSM.RunsTo (f : FlatFSM) (len : ℕ) (bit : ℕ → Bool) (pos : ℕ)
    (bound steps : ℕ) (regs0 regs1 : Fin (f.words + 1) → ℕ) : Prop :=
  RunsProg f.prog len bit pos bound 0 f.prog.length steps regs0 regs1 ∧
  ∀ k < steps, ((f.step len bit pos)^[k] (0, regs0)).1 < f.prog.length

/-- Helper to derive `RunsTo` from a `RunsProg` whose intermediate PCs stay `< prog.length`. -/
theorem FlatFSM.runsTo_of_runsProg {f : FlatFSM} {len : ℕ} {bit : ℕ → Bool} {pos bound steps : ℕ}
    {r0 r1 : Fin (f.words + 1) → ℕ}
    (h : RunsProg f.prog len bit pos bound 0 f.prog.length steps r0 r1)
    (hstay : ∀ k < steps, ((FlatProg.step f.prog len bit pos)^[k] (0, r0)).1 < f.prog.length) :
    f.RunsTo len bit pos bound steps r0 r1 :=
  ⟨h, hstay⟩

/-- If `f` runs from `0` to `f.prog.length` and every jump target is `≤ f.prog.length`,
then the first time it hits `f.prog.length` is a valid `RunsTo` with `steps' ≤ steps`. -/
theorem FlatFSM.runsTo_of_validTargets {f : FlatFSM} (hv : f.ValidTargets)
    {len : ℕ} {bit : ℕ → Bool} {pos bound steps : ℕ} {r0 r1 : Fin (f.words + 1) → ℕ}
    (h : RunsProg f.prog len bit pos bound 0 f.prog.length steps r0 r1) :
    ∃ steps' ≤ steps, f.RunsTo len bit pos bound steps' r0 r1 := by
  have hpc_le : ∀ k, ((FlatProg.step f.prog len bit pos)^[k] (0, r0)).1 ≤ f.prog.length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (FlatProg.step f.prog len bit pos)^[k] (0, r0)
      unfold FlatProg.step
      cases hget : f.prog[st.1]? with
      | none => exact ih
      | some instr =>
        have hmem : instr ∈ f.prog := List.mem_of_getElem? hget
        have hlt : st.1 < f.prog.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hget
          cases hget
        have hvi := hv instr hmem
        cases instr with
        | setConst _ _ | copy _ _ | loadLen _ | loadPos _ | arith _ _ _ _ | askBit _ _ =>
          exact hlt
        | branchZero c tgt =>
          simp only [FlatInstr.exec]
          split
          · exact hvi
          · exact hlt
        | jump tgt => exact hvi
  have hfixed : ∀ k m, ((FlatProg.step f.prog len bit pos)^[k] (0, r0)).1 = f.prog.length →
      (FlatProg.step f.prog len bit pos)^[k + m] (0, r0) =
      (FlatProg.step f.prog len bit pos)^[k] (0, r0) := by
    intro k m hAt
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
      set st := (FlatProg.step f.prog len bit pos)^[k] (0, r0)
      change FlatProg.step f.prog len bit pos st = st
      unfold FlatProg.step
      rw [hAt, List.getElem?_eq_none (le_refl _)]
  -- Find least k ≤ steps with pc = prog.length by strong induction on steps
  have hmin : ∃ s ≤ steps,
      ((FlatProg.step f.prog len bit pos)^[s] (0, r0)).1 = f.prog.length ∧
      ∀ k < s, ((FlatProg.step f.prog len bit pos)^[k] (0, r0)).1 < f.prog.length := by
    classical
    have hex : ∃ s, ((FlatProg.step f.prog len bit pos)^[s] (0, r0)).1 = f.prog.length :=
      ⟨steps, by rw [h.1]⟩
    let s := Nat.find hex
    have hs_eq : ((FlatProg.step f.prog len bit pos)^[s] (0, r0)).1 = f.prog.length :=
      Nat.find_spec hex
    have hs_le : s ≤ steps := Nat.find_min' hex (by rw [h.1])
    refine ⟨s, hs_le, hs_eq, ?_⟩
    intro k hk
    have hne : ((FlatProg.step f.prog len bit pos)^[k] (0, r0)).1 ≠ f.prog.length :=
      Nat.find_min hex hk
    have hle := hpc_le k
    omega
  obtain ⟨s, hs_le, hs_eq, hs_lt⟩ := hmin
  refine ⟨s, hs_le, ⟨⟨?_, fun k hk => h.2 k (hk.trans hs_le)⟩, hs_lt⟩⟩
  have hsum : s + (steps - s) = steps := by omega
  have hfix := hfixed s (steps - s) hs_eq
  rw [hsum, h.1] at hfix
  exact hfix.symm

/-- Arithmetic helper: `2 ≤ B → c < 2 ^ e → c < B ^ e`. -/
theorem lt_pow_of_lt_two_pow {B c e : ℕ} (hB : 2 ≤ B) (hc : c < 2 ^ e) : c < B ^ e :=
  hc.trans_le (Nat.pow_le_pow_left hB e)

/-- Arithmetic helper: any constant `c < 2 ^ (Nat.clog 2 (c + 1))`. -/
theorem lt_two_pow_clog_succ (c : ℕ) : c < 2 ^ Nat.clog 2 (c + 1) :=
  Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (c + 1))

/-- Arithmetic helper: if `2 ≤ B`, `a ≤ B^e1`, `b ≤ B^e2`, then `a + b ≤ B^(max e1 e2 + 1)`. -/
theorem add_le_pow_max_succ {B a b e1 e2 : ℕ} (hB : 2 ≤ B) (ha : a ≤ B ^ e1) (hb : b ≤ B ^ e2) :
    a + b ≤ B ^ (max e1 e2 + 1) := by
  have h1 : a ≤ B ^ max e1 e2 := ha.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have h2 : b ≤ B ^ max e1 e2 := hb.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  rw [Nat.pow_succ]
  have hmul : 2 * B ^ max e1 e2 ≤ B ^ max e1 e2 * B := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hB
  omega

/-- Arithmetic helper: `a < B^e` and `2 ≤ B` gives `a + 2 ≤ B^(e + 1)`. -/
theorem add_two_le_pow_succ {B a e : ℕ} (hB : 2 ≤ B) (ha : a < B ^ e) :
    a + 2 ≤ B ^ (e + 1) := by
  have hp : 0 < B ^ e := Nat.pow_pos (by omega)
  rw [Nat.pow_succ]
  have hmul : 2 * B ^ e ≤ B ^ e * B := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hB
  omega

/-! ## Elementary building blocks on `FlatInstr` -/

/-- Helper to update a single register and verify register-preservation. -/
theorem update_lt_bound {w bound : ℕ} {regs : Fin w → ℕ} {d : Fin w} {v : ℕ}
    (hr : ∀ r, regs r < bound) (hv : v < bound) :
    ∀ r, Function.update regs d v r < bound := by
  intro r
  by_cases h : r = d
  · subst h; simpa using hv
  · simpa [Function.update_of_ne h] using hr r

/-- Emit `dst := (len + 2) ^ exp` using scratch registers `base` and `two`. -/
def emitPowLenPlusTwo {w : ℕ} (dst base two : Fin w) (exp : ℕ) : List (FlatInstr w) :=
  [.loadLen base, .setConst two 2, .arith .add base base two, .setConst dst 1] ++
  List.replicate exp (.arith .mul dst dst base)

@[simp] theorem emitPowLenPlusTwo_length {w : ℕ} (dst base two : Fin w) (exp : ℕ) :
    (emitPowLenPlusTwo dst base two exp).length = 4 + exp := by
  simp [emitPowLenPlusTwo]; omega

private theorem emitPowLenPlusTwo_loop {w : ℕ} {prog : List (FlatInstr w)}
    {len : ℕ} {bit : ℕ → Bool} {pos bound basePc : ℕ}
    {dst base : Fin w} (hne : dst ≠ base) (exp : ℕ)
    (hslice : SliceAt prog (List.replicate exp (.arith .mul dst dst base)) basePc)
    {regs : Fin w → ℕ} (hb : ∀ r, regs r < bound)
    (hfit : ∀ k ≤ exp, regs dst * (regs base) ^ k < bound) :
    RunsProg prog len bit pos bound basePc (basePc + exp) exp regs
      (Function.update regs dst (regs dst * (regs base) ^ exp)) := by
  induction exp generalizing basePc regs with
  | zero =>
    simpa [Function.update_eq_self] using RunsProg.refl (prog := prog) (len := len)
      (bit := bit) (pos := pos) (pc := basePc) hb
  | succ exp ih =>
    rw [List.replicate_succ] at hslice
    have hhead : prog[basePc]? = some (.arith .mul dst dst base) := hslice.cons_head
    have htail : SliceAt prog (List.replicate exp (.arith .mul dst dst base)) (basePc + 1) :=
      hslice.cons_tail
    have hmul_lt : regs dst * regs base < bound := by
      simpa [Nat.pow_one] using hfit 1 (Nat.succ_le_succ (Nat.zero_le _))
    have h1 : RunsProg prog len bit pos bound basePc (basePc + 1) 1 regs
        (Function.update regs dst (regs dst * regs base)) :=
      RunsProg.single hhead hb (update_lt_bound hb hmul_lt)
    let regs1 := Function.update regs dst (regs dst * regs base)
    have hb1 : ∀ r, regs1 r < bound := update_lt_bound hb hmul_lt
    have hfit1 : ∀ k ≤ exp, regs1 dst * (regs1 base) ^ k < bound := by
      intro k hk
      have hbase1 : regs1 base = regs base := Function.update_of_ne hne.symm _ _
      have hdst1 : regs1 dst = regs dst * regs base := Function.update_self ..
      rw [hdst1, hbase1, Nat.mul_assoc, ← Nat.pow_succ']
      exact hfit (k + 1) (Nat.succ_le_succ hk)
    have h2 := ih htail hb1 hfit1
    have hcomb := h1.trans h2
    have hupd : Function.update regs1 dst (regs1 dst * (regs1 base) ^ exp) =
        Function.update regs dst (regs dst * (regs base) ^ (exp + 1)) := by
      have hbase1 : regs1 base = regs base := Function.update_of_ne hne.symm _ _
      have hdst1 : regs1 dst = regs dst * regs base := Function.update_self ..
      rw [hdst1, hbase1, Nat.mul_assoc, ← Nat.pow_succ', Function.update_idem]
    have hpc : basePc + 1 + exp = basePc + (exp + 1) := by omega
    have hs : 1 + exp = exp + 1 := by omega
    rw [hpc, hs, hupd] at hcomb
    exact hcomb

theorem emitPowLenPlusTwo_runs {w : ℕ} {prog : List (FlatInstr w)}
    {len : ℕ} {bit : ℕ → Bool} {pos bound basePc : ℕ}
    {dst base two : Fin w} (hdb : dst ≠ base) (hdt : dst ≠ two) (hbt : base ≠ two) (exp : ℕ)
    (hslice : SliceAt prog (emitPowLenPlusTwo dst base two exp) basePc)
    {regs : Fin w → ℕ} (hb : ∀ r, regs r < bound)
    (hlen2 : len + 2 < bound) (hpow : (len + 2) ^ exp < bound) :
    ∃ regs1,
      RunsProg prog len bit pos bound basePc (basePc + (4 + exp)) (4 + exp) regs regs1 ∧
      regs1 dst = (len + 2) ^ exp ∧
      ∀ r, r ≠ dst → r ≠ base → r ≠ two → regs1 r = regs r := by
  have hpref := hslice.append_left
  have hloop := hslice.append_right
  have h0 : prog[basePc]? = some (.loadLen base) := hpref.cons_head
  have h1 : prog[basePc + 1]? = some (.setConst two 2) := hpref.cons_tail.cons_head
  have h2 : prog[basePc + 2]? = some (.arith .add base base two) :=
    hpref.cons_tail.cons_tail.cons_head
  have h3 : prog[basePc + 3]? = some (.setConst dst 1) :=
    hpref.cons_tail.cons_tail.cons_tail.cons_head
  have hlen_lt : len < bound := by omega
  have h2_lt : 2 < bound := by omega
  have h1_lt : 1 < bound := by omega
  let r1 := Function.update regs base len
  let r2 := Function.update r1 two 2
  let r3 := Function.update r2 base (len + 2)
  let r4 := Function.update r3 dst 1
  have hr1 : ∀ r, r1 r < bound := update_lt_bound hb hlen_lt
  have hr2 : ∀ r, r2 r < bound := update_lt_bound hr1 h2_lt
  have hr2_base : r2 base = len := by
    simp [r2, r1, Function.update_of_ne hbt]
  have hr2_two : r2 two = 2 := by simp [r2]
  have hr3 : ∀ r, r3 r < bound := update_lt_bound hr2 hlen2
  have hr4 : ∀ r, r4 r < bound := update_lt_bound hr3 h1_lt
  have hs0 : RunsProg prog len bit pos bound basePc (basePc + 1) 1 regs r1 :=
    RunsProg.single h0 hb hr1
  have hs1 : RunsProg prog len bit pos bound (basePc + 1) (basePc + 2) 1 r1 r2 :=
    RunsProg.single h1 hr1 hr2
  have hs2 : RunsProg prog len bit pos bound (basePc + 2) (basePc + 3) 1 r2 r3 := by
    simpa [FlatInstr.exec, Arith.eval, hr2_base, hr2_two, r3] using
      RunsProg.single h2 hr2 (by
        simpa [FlatInstr.exec, Arith.eval, hr2_base, hr2_two] using hr3)
  have hs3 : RunsProg prog len bit pos bound (basePc + 3) (basePc + 4) 1 r3 r4 :=
    RunsProg.single h3 hr3 hr4
  have hprefRun : RunsProg prog len bit pos bound basePc (basePc + 4) 4 regs r4 :=
    ((hs0.trans hs1).trans hs2).trans hs3
  have hr4_dst : r4 dst = 1 := by simp [r4]
  have hr4_base : r4 base = len + 2 := by
    simp [r4, r3, Function.update_of_ne hdb.symm]
  have hfit : ∀ k ≤ exp, r4 dst * (r4 base) ^ k < bound := by
    intro k hk
    rw [hr4_dst, hr4_base, Nat.one_mul]
    exact (Nat.pow_le_pow_right (by omega) hk).trans_lt hpow
  have hloop' : SliceAt prog (List.replicate exp (.arith .mul dst dst base)) (basePc + 4) := by
    simpa using hloop
  have hsl := emitPowLenPlusTwo_loop (len := len) (bit := bit) (pos := pos) hdb exp hloop' hr4 hfit
  have htot := hprefRun.trans hsl
  have hpc : basePc + 4 + exp = basePc + (4 + exp) := by omega
  rw [hpc] at htot
  refine ⟨Function.update r4 dst (r4 dst * (r4 base) ^ exp), htot, ?_, ?_⟩
  · simp [hr4_dst, hr4_base]
  · intro r hrd hrb hrt
    simp [r4, r3, r2, r1, Function.update_of_ne hrd, Function.update_of_ne hrb,
      Function.update_of_ne hrt]

/-- Zero out a list of registers. -/
def zeroRegList {w : ℕ} : List (Fin w) → List (FlatInstr w)
  | [] => []
  | r :: rs => .setConst r 0 :: zeroRegList rs

@[simp] theorem zeroRegList_length {w : ℕ} (rs : List (Fin w)) :
    (zeroRegList rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons _ _ ih => simp [zeroRegList, ih]

theorem zeroRegList_runs {w : ℕ} {prog : List (FlatInstr w)}
    {len : ℕ} {bit : ℕ → Bool} {pos bound basePc : ℕ}
    (hbound : 0 < bound) (rs : List (Fin w))
    (hslice : SliceAt prog (zeroRegList rs) basePc)
    {regs : Fin w → ℕ} (hb : ∀ r, regs r < bound) :
    ∃ regs1,
      RunsProg prog len bit pos bound basePc (basePc + rs.length) rs.length regs regs1 ∧
      (∀ r ∈ rs, regs1 r = 0) ∧
      (∀ r, r ∉ rs → regs1 r = regs r) := by
  induction rs generalizing basePc regs with
  | nil =>
    exact ⟨regs, RunsProg.refl hb, by simp, fun _ _ => rfl⟩
  | cons r rs ih =>
    have hhead : prog[basePc]? = some (.setConst r 0) := hslice.cons_head
    have htail : SliceAt prog (zeroRegList rs) (basePc + 1) := hslice.cons_tail
    let regs1 := Function.update regs r 0
    have hb1 : ∀ x, regs1 x < bound := update_lt_bound hb hbound
    have hs1 : RunsProg prog len bit pos bound basePc (basePc + 1) 1 regs regs1 :=
      RunsProg.single hhead hb hb1
    obtain ⟨regs2, hs2, hzero, hpres⟩ := ih htail hb1
    have htot := hs1.trans hs2
    have hpc : basePc + 1 + rs.length = basePc + (r :: rs).length := by simp; omega
    have hst : 1 + rs.length = (r :: rs).length := by simp; omega
    rw [hpc, hst] at htot
    refine ⟨regs2, htot, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · by_cases hmem : x ∈ rs
        · exact hzero x hmem
        · rw [hpres x hmem]; simp [regs1]
      · exact hzero x hx
    · intro x hx
      simp only [List.mem_cons, not_or] at hx
      rw [hpres x hx.2]
      exact Function.update_of_ne hx.1 _ _

/-- Zero out an embedded bank of registers `Fin m ↪ Fin w`. -/
def zeroBank {m w : ℕ} (e : Fin m ↪ Fin w) : List (FlatInstr w) :=
  zeroRegList ((List.finRange m).map e)

@[simp] theorem zeroBank_length {m w : ℕ} (e : Fin m ↪ Fin w) :
    (zeroBank e).length = m := by
  simp [zeroBank]

theorem zeroBank_runs {m w : ℕ} {prog : List (FlatInstr w)}
    {len : ℕ} {bit : ℕ → Bool} {pos bound basePc : ℕ}
    (hbound : 0 < bound) (e : Fin m ↪ Fin w)
    (hslice : SliceAt prog (zeroBank e) basePc)
    {regs : Fin w → ℕ} (hb : ∀ r, regs r < bound) :
    ∃ regs1,
      RunsProg prog len bit pos bound basePc (basePc + m) m regs regs1 ∧
      (∀ i : Fin m, regs1 (e i) = 0) ∧
      (∀ r, r ∉ Set.range e → regs1 r = regs r) := by
  obtain ⟨regs1, hrun, hzero, hpres⟩ :=
    zeroRegList_runs hbound ((List.finRange m).map e) hslice hb
  simp only [List.length_map, List.length_finRange] at hrun
  refine ⟨regs1, hrun, ?_, ?_⟩
  · intro i
    exact hzero (e i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · intro r hr
    apply hpres r
    intro hmem
    rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
    exact hr ⟨i, rfl⟩

/-! ## Compiling `Expr`, `Code`, and `CounterMachine` into `FlatFSM` -/

/-- Maximum constant literal appearing in an expression. -/
def exprMaxConst {r : ℕ} : Expr r → ℕ
  | .const n => n
  | .reg _ | .length | .position => 0
  | .bit e => exprMaxConst e
  | .arith _ a b => max (exprMaxConst a) (exprMaxConst b)

/-- Maximum constant literal appearing in a program. -/
def codeMaxConst {r : ℕ} : Code r → ℕ
  | .skip => 0
  | .set _ e => exprMaxConst e
  | .seq a b => max (codeMaxConst a) (codeMaxConst b)
  | .branch e a b => max (exprMaxConst e) (max (codeMaxConst a) (codeMaxConst b))
  | .repeat e b => max (exprMaxConst e) (codeMaxConst b)

/-- Number of scratch registers required to evaluate `e` into a destination register. -/
def exprScratchNeed {r : ℕ} : Expr r → ℕ
  | .const _ | .reg _ | .length | .position => 0
  | .bit e => exprScratchNeed e + 1
  | .arith _ a b => max (exprScratchNeed a + 1) (exprScratchNeed b + 2)

/-- Number of scratch registers required to execute `c`. -/
def codeScratchNeed {r : ℕ} : Code r → ℕ
  | .skip => 0
  | .set _ e => exprScratchNeed e + 1
  | .seq a b => max (codeScratchNeed a) (codeScratchNeed b)
  | .branch e a b => max (exprScratchNeed e + 1) (max (codeScratchNeed a) (codeScratchNeed b))
  | .repeat e b => max (exprScratchNeed e + 1) (codeScratchNeed b + 2)

/-- Static step count of evaluating an expression. -/
def exprCompileSteps {r : ℕ} : Expr r → ℕ
  | .const _ => 2
  | .reg _ => 1
  | .length => 2
  | .position => 2
  | .bit e => exprCompileSteps e + 2
  | .arith _ a b => exprCompileSteps a + exprCompileSteps b + 2

/-- Compile an `Expr r` into `FlatInstr w`, storing `(e.eval ...) % cap` in `dst`.
Uses only `dst` and registers with index `≥ freeStart`. -/
def compileExpr {r w : ℕ} (hr : r < w) (capReg : Fin w) :
    (e : Expr r) → (dst : Fin w) → (freeStart : ℕ) → (freeStart + exprScratchNeed e ≤ w) →
    List (FlatInstr w)
  | .const n, dst, _, _ =>
      [.setConst dst n, .arith .mod dst dst capReg]
  | .reg i, dst, _, _ =>
      [.copy dst ⟨i.val, i.isLt.trans hr⟩]
  | .length, dst, _, _ =>
      [.loadLen dst, .arith .mod dst dst capReg]
  | .position, dst, _, _ =>
      [.loadPos dst, .arith .mod dst dst capReg]
  | .bit e, dst, freeStart, hfree =>
      let t1 : Fin w := ⟨freeStart, by simp [exprScratchNeed] at hfree; omega⟩
      compileExpr hr capReg e t1 (freeStart + 1) (by simp [exprScratchNeed] at hfree; omega) ++
        [.askBit dst t1, .arith .mod dst dst capReg]
  | .arith op a b, dst, freeStart, hfree =>
      let t1 : Fin w := ⟨freeStart, by simp [exprScratchNeed] at hfree; omega⟩
      let t2 : Fin w := ⟨freeStart + 1, by simp [exprScratchNeed] at hfree; omega⟩
      compileExpr hr capReg a t1 (freeStart + 1) (by simp [exprScratchNeed] at hfree; omega) ++
        compileExpr hr capReg b t2 (freeStart + 2) (by simp [exprScratchNeed] at hfree; omega) ++
        [.arith op dst t1 t2, .arith .mod dst dst capReg]

theorem compileExpr_length {r w : ℕ} (hr : r < w) (capReg : Fin w)
    (e : Expr r) (dst : Fin w) (freeStart : ℕ) (hfree : freeStart + exprScratchNeed e ≤ w) :
    (compileExpr hr capReg e dst freeStart hfree).length = exprCompileSteps e := by
  induction e generalizing dst freeStart with
  | const _ | reg _ | length | position => rfl
  | bit e ih =>
    simp [compileExpr, exprCompileSteps, ih]
  | arith op a b iha ihb =>
    simp [compileExpr, exprCompileSteps, iha, ihb, Nat.add_assoc]

theorem compileExpr_noJumps {r w : ℕ} (hr : r < w) (capReg : Fin w)
    (e : Expr r) (dst : Fin w) (freeStart : ℕ) (hfree : freeStart + exprScratchNeed e ≤ w) :
    ∀ instr ∈ compileExpr hr capReg e dst freeStart hfree,
      match instr with
      | .branchZero _ _ => False
      | .jump _ => False
      | _ => True := by
  induction e generalizing dst freeStart with
  | const _ | reg _ | length | position =>
    intro instr hmem
    simp [compileExpr] at hmem
    rcases hmem with rfl | rfl <;> trivial
  | bit e ih =>
    intro instr hmem
    simp [compileExpr] at hmem
    rcases hmem with h1 | rfl | rfl
    · exact ih _ _ _ instr h1
    · trivial
    · trivial
  | arith op a b iha ihb =>
    intro instr hmem
    simp only [compileExpr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (h1 | h2) | (rfl | rfl)
    · exact iha _ _ _ instr h1
    · exact ihb _ _ _ instr h2
    · trivial
    · trivial

theorem compileExpr_runs {r w cap : ℕ} (hr : r < w) (capReg : Fin w)
    (hcap_pos : 0 < cap) (hcap_ge2 : 2 ≤ cap)
    (e : Expr r) (dst : Fin w) (freeStart : ℕ) (hfree : freeStart + exprScratchNeed e ≤ w)
    (hdst_cap : dst ≠ capReg) (hcap_lt : capReg.val < freeStart) (hr_le : r ≤ freeStart)
    {prog : List (FlatInstr w)} {t : Input} {pos bound basePc : ℕ}
    (hslice : SliceAt prog (compileExpr hr capReg e dst freeStart hfree) basePc)
    {regs : Fin w → ℕ} (hb : ∀ j, regs j < bound)
    (hcap_reg : regs capReg = cap)
    (hregs_lt : ∀ i : Fin r, regs ⟨i.val, i.isLt.trans hr⟩ < cap)
    (hbound_sq : cap ^ 2 ≤ bound) (hbound_len : t.length < bound)
    (hbound_pos : pos < bound) (hbound_const : exprMaxConst e < bound) :
    ∃ regs1,
      RunsProg prog t.length t.read pos bound basePc (basePc + exprCompileSteps e)
        (exprCompileSteps e) regs regs1 ∧
      regs1 dst =
        (e.eval hcap_pos t pos (fun i => ⟨regs ⟨i.val, i.isLt.trans hr⟩, hregs_lt i⟩)).val ∧
      ∀ j : Fin w, j ≠ dst → j.val < freeStart → regs1 j = regs j := by
  have hcap_lt_b : cap < bound := by
    have : cap < cap ^ 2 := by
      rw [Nat.pow_two]
      calc cap = cap * 1 := (Nat.mul_one cap).symm
        _ < cap * cap := Nat.mul_lt_mul_of_pos_left (by omega) hcap_pos
    omega
  induction e generalizing dst freeStart basePc regs with
  | const n =>
    have h0 : prog[basePc]? = some (.setConst dst n) := hslice.cons_head
    have h1 : prog[basePc + 1]? = some (.arith .mod dst dst capReg) := hslice.cons_tail.cons_head
    have hn : n < bound := hbound_const
    let r1 := Function.update regs dst n
    let r2 := Function.update r1 dst (n % cap)
    have hr1 : ∀ j, r1 j < bound := update_lt_bound hb hn
    have hmod_lt : n % cap < bound := (Nat.mod_lt n hcap_pos).trans hcap_lt_b
    have hr2 : ∀ j, r2 j < bound := update_lt_bound hr1 hmod_lt
    have hs0 : RunsProg prog t.length t.read pos bound basePc (basePc + 1) 1 regs r1 :=
      RunsProg.single h0 hb hr1
    have hr1_dst : r1 dst = n := by simp [r1]
    have hr1_cap : r1 capReg = cap := by
      simp only [r1, Function.update_of_ne hdst_cap.symm]; exact hcap_reg
    have hs1 : RunsProg prog t.length t.read pos bound (basePc + 1) (basePc + 2) 1 r1 r2 := by
      simpa [FlatInstr.exec, Arith.eval, hr1_dst, hr1_cap, r2] using
        RunsProg.single h1 hr1 (by simpa [FlatInstr.exec, Arith.eval, hr1_dst, hr1_cap] using hr2)
    refine ⟨r2, hs0.trans hs1, by simp [r2, Expr.eval], ?_⟩
    intro j hj _
    simp [r2, r1, Function.update_of_ne hj]
  | reg i =>
    have h0 : prog[basePc]? = some (.copy dst ⟨i.val, i.isLt.trans hr⟩) := hslice.cons_head
    let r1 := Function.update regs dst (regs ⟨i.val, i.isLt.trans hr⟩)
    have hr1 : ∀ j, r1 j < bound := update_lt_bound hb (hb _)
    refine ⟨r1, RunsProg.single h0 hb hr1, by simp [r1, Expr.eval], ?_⟩
    intro j hj _
    simp [r1, Function.update_of_ne hj]
  | length =>
    have h0 : prog[basePc]? = some (.loadLen dst) := hslice.cons_head
    have h1 : prog[basePc + 1]? = some (.arith .mod dst dst capReg) := hslice.cons_tail.cons_head
    let r1 := Function.update regs dst t.length
    let r2 := Function.update r1 dst (t.length % cap)
    have hr1 : ∀ j, r1 j < bound := update_lt_bound hb hbound_len
    have hmod_lt : t.length % cap < bound := (Nat.mod_lt _ hcap_pos).trans hcap_lt_b
    have hr2 : ∀ j, r2 j < bound := update_lt_bound hr1 hmod_lt
    have hr1_dst : r1 dst = t.length := by simp [r1]
    have hr1_cap : r1 capReg = cap := by
      simp only [r1, Function.update_of_ne hdst_cap.symm]; exact hcap_reg
    have hs0 : RunsProg prog t.length t.read pos bound basePc (basePc + 1) 1 regs r1 :=
      RunsProg.single h0 hb hr1
    have hs1 : RunsProg prog t.length t.read pos bound (basePc + 1) (basePc + 2) 1 r1 r2 := by
      simpa [FlatInstr.exec, Arith.eval, hr1_dst, hr1_cap, r2] using
        RunsProg.single h1 hr1 (by simpa [FlatInstr.exec, Arith.eval, hr1_dst, hr1_cap] using hr2)
    refine ⟨r2, hs0.trans hs1, by simp [r2, Expr.eval], ?_⟩
    intro j hj _
    simp [r2, r1, Function.update_of_ne hj]
  | position =>
    have h0 : prog[basePc]? = some (.loadPos dst) := hslice.cons_head
    have h1 : prog[basePc + 1]? = some (.arith .mod dst dst capReg) := hslice.cons_tail.cons_head
    let r1 := Function.update regs dst pos
    let r2 := Function.update r1 dst (pos % cap)
    have hr1 : ∀ j, r1 j < bound := update_lt_bound hb hbound_pos
    have hmod_lt : pos % cap < bound := (Nat.mod_lt _ hcap_pos).trans hcap_lt_b
    have hr2 : ∀ j, r2 j < bound := update_lt_bound hr1 hmod_lt
    have hr1_dst : r1 dst = pos := by simp [r1]
    have hr1_cap : r1 capReg = cap := by
      simp only [r1, Function.update_of_ne hdst_cap.symm]; exact hcap_reg
    have hs0 : RunsProg prog t.length t.read pos bound basePc (basePc + 1) 1 regs r1 :=
      RunsProg.single h0 hb hr1
    have hs1 : RunsProg prog t.length t.read pos bound (basePc + 1) (basePc + 2) 1 r1 r2 := by
      simpa [FlatInstr.exec, Arith.eval, hr1_dst, hr1_cap, r2] using
        RunsProg.single h1 hr1 (by simpa [FlatInstr.exec, Arith.eval, hr1_dst, hr1_cap] using hr2)
    refine ⟨r2, hs0.trans hs1, by simp [r2, Expr.eval], ?_⟩
    intro j hj _
    simp [r2, r1, Function.update_of_ne hj]
  | bit e ih =>
    let t1 : Fin w := ⟨freeStart, by simp [exprScratchNeed] at hfree; omega⟩
    have ht1_cap : t1 ≠ capReg := by
      intro h; have := congrArg Fin.val h; simp [t1] at this; omega
    have hslice_e := hslice.append_left
    have hslice_tail := hslice.append_right
    rw [compileExpr_length] at hslice_tail
    obtain ⟨r1, hrun1, hval1, hpres1⟩ := ih t1 (freeStart + 1)
      (by simp [exprScratchNeed] at hfree; omega) ht1_cap (by omega) (by omega) hslice_e
      hb hcap_reg hregs_lt hbound_const
    have hb1 : ∀ j, r1 j < bound := fun j => by
      have := hrun1.2 (exprCompileSteps e) (le_refl _) j
      simpa [hrun1.1] using this
    have hr1_cap : r1 capReg = cap := by
      rw [hpres1 capReg ht1_cap.symm (by omega)]; exact hcap_reg
    have h0 : prog[basePc + exprCompileSteps e]? = some (.askBit dst t1) := hslice_tail.cons_head
    have h1 : prog[basePc + exprCompileSteps e + 1]? = some (.arith .mod dst dst capReg) :=
      hslice_tail.cons_tail.cons_head
    let bval := (t.read (r1 t1)).toNat
    have hbval_lt : bval < bound := by
      have : bval ≤ 1 := by
        dsimp only [bval]
        cases t.read (r1 t1) <;> simp
      omega
    let r2 := Function.update r1 dst bval
    let r3 := Function.update r2 dst (bval % cap)
    have hr2 : ∀ j, r2 j < bound := update_lt_bound hb1 hbval_lt
    have hmod_lt : bval % cap < bound := (Nat.mod_lt _ hcap_pos).trans hcap_lt_b
    have hr3 : ∀ j, r3 j < bound := update_lt_bound hr2 hmod_lt
    have hr2_dst : r2 dst = bval := by simp [r2]
    have hr2_cap : r2 capReg = cap := by
      simp only [r2, Function.update_of_ne hdst_cap.symm]; exact hr1_cap
    have hs0 : RunsProg prog t.length t.read pos bound (basePc + exprCompileSteps e)
        (basePc + exprCompileSteps e + 1) 1 r1 r2 :=
      RunsProg.single h0 hb1 hr2
    have hs1 : RunsProg prog t.length t.read pos bound (basePc + exprCompileSteps e + 1)
        (basePc + exprCompileSteps e + 2) 1 r2 r3 := by
      simpa [FlatInstr.exec, Arith.eval, hr2_dst, hr2_cap, r3] using
        RunsProg.single h1 hr2 (by simpa [FlatInstr.exec, Arith.eval, hr2_dst, hr2_cap] using hr3)
    have htot := (hrun1.trans hs0).trans hs1
    have hpc : basePc + exprCompileSteps e + 2 = basePc + exprCompileSteps (Expr.bit e) := by
      simp [exprCompileSteps]; omega
    have hst : exprCompileSteps e + 1 + 1 = exprCompileSteps (Expr.bit e) := by
      simp [exprCompileSteps]
    rw [hpc, hst] at htot
    refine ⟨r3, htot, ?_, ?_⟩
    · simp only [r3, Function.update_self, bval, hval1, Expr.eval]
    · intro j hj hjlt
      have hjt1 : j ≠ t1 := by intro h; subst h; simp [t1] at hjlt
      simp only [r3, r2, Function.update_of_ne hj]
      exact hpres1 j hjt1 (by omega)
  | arith op a b iha ihb =>
    let t1 : Fin w := ⟨freeStart, by simp [exprScratchNeed] at hfree; omega⟩
    let t2 : Fin w := ⟨freeStart + 1, by simp [exprScratchNeed] at hfree; omega⟩
    have ht1_cap : t1 ≠ capReg := by
      intro h; have := congrArg Fin.val h; simp [t1] at this; omega
    have ht2_cap : t2 ≠ capReg := by
      intro h; have := congrArg Fin.val h; simp [t2] at this; omega
    have ht12 : t1 ≠ t2 := by
      intro h; have := congrArg Fin.val h; simp [t1, t2] at this
    have hslice_ab := hslice.append_left
    have hslice_tail := hslice.append_right
    have hslice_a := hslice_ab.append_left
    have hslice_b := hslice_ab.append_right
    rw [compileExpr_length] at hslice_b
    simp only [List.length_append, compileExpr_length] at hslice_tail
    have hconst_a : exprMaxConst a < bound := (le_max_left _ _).trans_lt hbound_const
    have hconst_b : exprMaxConst b < bound := (le_max_right _ _).trans_lt hbound_const
    obtain ⟨r1, hrun1, hval1, hpres1⟩ := iha t1 (freeStart + 1)
      (by simp [exprScratchNeed] at hfree; omega) ht1_cap (by omega) (by omega) hslice_a
      hb hcap_reg hregs_lt hconst_a
    have hb1 : ∀ j, r1 j < bound := fun j => by
      have := hrun1.2 (exprCompileSteps a) (le_refl _) j
      simpa [hrun1.1] using this
    have hr1_cap : r1 capReg = cap := by
      rw [hpres1 capReg ht1_cap.symm (by omega)]; exact hcap_reg
    have hr1_mach : ∀ i : Fin r, r1 ⟨i.val, i.isLt.trans hr⟩ = regs ⟨i.val, i.isLt.trans hr⟩ := by
      intro i
      apply hpres1
      · intro h; have := congrArg Fin.val h; simp [t1] at this; omega
      · exact Nat.lt_of_lt_of_le i.isLt (by omega)
    have hr1_lt : ∀ i : Fin r, r1 ⟨i.val, i.isLt.trans hr⟩ < cap := fun i => by
      rw [hr1_mach i]; exact hregs_lt i
    obtain ⟨r2, hrun2, hval2, hpres2⟩ := ihb t2 (freeStart + 2)
      (by simp [exprScratchNeed] at hfree; omega) ht2_cap (by omega) (by omega) hslice_b
      hb1 hr1_cap hr1_lt hconst_b
    have hb2 : ∀ j, r2 j < bound := fun j => by
      have := hrun2.2 (exprCompileSteps b) (le_refl _) j
      simpa [hrun2.1] using this
    have hr2_cap : r2 capReg = cap := by
      rw [hpres2 capReg ht2_cap.symm (by omega)]; exact hr1_cap
    have hr2_t1 : r2 t1 = r1 t1 := hpres2 t1 ht12 (by simp [t1])
    have hmach_eq :
        (fun i : Fin r => (⟨r1 ⟨i.val, i.isLt.trans hr⟩, hr1_lt i⟩ : Fin cap)) =
        (fun i : Fin r => (⟨regs ⟨i.val, i.isLt.trans hr⟩, hregs_lt i⟩ : Fin cap)) := by
      funext i; exact Fin.ext (hr1_mach i)
    rw [hmach_eq] at hval2
    have hv1_lt : r2 t1 < cap := by rw [hr2_t1, hval1]; exact Fin.isLt _
    have hv2_lt : r2 t2 < cap := by rw [hval2]; exact Fin.isLt _
    have hop_lt : op.eval (r2 t1) (r2 t2) < bound :=
      (op.eval_lt_sq hcap_ge2 hv1_lt hv2_lt).trans_le hbound_sq
    let pMid := basePc + (exprCompileSteps a + exprCompileSteps b)
    have h0 : prog[pMid]? = some (.arith op dst t1 t2) := hslice_tail.cons_head
    have h1 : prog[pMid + 1]? = some (.arith .mod dst dst capReg) := hslice_tail.cons_tail.cons_head
    let r3 := Function.update r2 dst (op.eval (r2 t1) (r2 t2))
    let r4 := Function.update r3 dst (op.eval (r2 t1) (r2 t2) % cap)
    have hr3 : ∀ j, r3 j < bound := update_lt_bound hb2 hop_lt
    have hmod_lt : op.eval (r2 t1) (r2 t2) % cap < bound :=
      (Nat.mod_lt _ hcap_pos).trans hcap_lt_b
    have hr4 : ∀ j, r4 j < bound := update_lt_bound hr3 hmod_lt
    have hr3_dst : r3 dst = op.eval (r2 t1) (r2 t2) := by simp [r3]
    have hr3_cap : r3 capReg = cap := by
      simp only [r3, Function.update_of_ne hdst_cap.symm]; exact hr2_cap
    have hs0 : RunsProg prog t.length t.read pos bound pMid (pMid + 1) 1 r2 r3 :=
      RunsProg.single h0 hb2 hr3
    have hs1 : RunsProg prog t.length t.read pos bound (pMid + 1) (pMid + 2) 1 r3 r4 := by
      have hb_next : ∀ j, (FlatInstr.exec t.length t.read pos (pMid + 1) r3
          (.arith .mod dst dst capReg)).2 j < bound := by
        change ∀ j, Function.update r3 dst (r3 dst % r3 capReg) j < bound
        rw [hr3_dst, hr3_cap]
        exact hr4
      have hres := RunsProg.single h1 hr3 hb_next
      change RunsProg prog t.length t.read pos bound (pMid + 1) (pMid + 2) 1 r3
        (Function.update r3 dst (r3 dst % r3 capReg)) at hres
      rw [hr3_dst, hr3_cap] at hres
      exact hres
    have hrun12 : RunsProg prog t.length t.read pos bound basePc pMid
        (exprCompileSteps a + exprCompileSteps b) regs r2 := by
      have h := hrun1.trans hrun2
      have hpc : basePc + exprCompileSteps a + exprCompileSteps b = pMid := by omega
      rwa [hpc] at h
    have htot := (hrun12.trans hs0).trans hs1
    have hpc : pMid + 2 = basePc + exprCompileSteps (Expr.arith op a b) := by
      simp [pMid, exprCompileSteps]; omega
    have hst : exprCompileSteps a + exprCompileSteps b + 1 + 1 = exprCompileSteps (Expr.arith op a b) := by
      simp [exprCompileSteps]
    rw [hpc, hst] at htot
    refine ⟨r4, htot, ?_, ?_⟩
    · simp only [r4, Function.update_self, hr2_t1, hval1, hval2, Expr.eval]
    · intro j hj hjlt
      have hjt1 : j ≠ t1 := by intro h; subst h; simp [t1] at hjlt
      have hjt2 : j ≠ t2 := by intro h; subst h; simp [t2] at hjlt
      simp only [r4, r3, Function.update_of_ne hj]
      rw [hpres2 j hjt2 (by omega), hpres1 j hjt1 (by omega)]

/-- Compile a `Code r` starting at `basePc`, leaving all non-machine registers `< freeStart`
(including `capReg`) untouched. -/
def compileCode {r w : ℕ} (hr : r < w) (capReg : Fin w) :
    (c : Code r) → (basePc : ℕ) → (freeStart : ℕ) → (freeStart + codeScratchNeed c ≤ w) →
    List (FlatInstr w)
  | .skip, _, _, _ => []
  | .set i e, _, freeStart, hfree =>
      let tmp : Fin w := ⟨freeStart, by simp [codeScratchNeed] at hfree; omega⟩
      compileExpr hr capReg e tmp (freeStart + 1) (by simp [codeScratchNeed] at hfree; omega) ++
        [.copy ⟨i.val, i.isLt.trans hr⟩ tmp]
  | .seq a b, basePc, freeStart, hfree =>
      let ca := compileCode hr capReg a basePc freeStart
        (by simp [codeScratchNeed] at hfree; omega)
      let cb := compileCode hr capReg b (basePc + ca.length) freeStart
        (by simp [codeScratchNeed] at hfree; omega)
      ca ++ cb
  | .branch e nz z, basePc, freeStart, hfree =>
      let tmp : Fin w := ⟨freeStart, by simp [codeScratchNeed] at hfree; omega⟩
      let ce := compileExpr hr capReg e tmp (freeStart + 1)
        (by simp [codeScratchNeed] at hfree; omega)
      let cnz := compileCode hr capReg nz (basePc + ce.length + 1) freeStart
        (by simp [codeScratchNeed] at hfree; omega)
      let czStart := basePc + ce.length + 1 + cnz.length + 1
      let cz := compileCode hr capReg z czStart freeStart
        (by simp [codeScratchNeed] at hfree; omega)
      let endPc := czStart + cz.length
      ce ++ [.branchZero tmp czStart] ++ cnz ++ [.jump endPc] ++ cz
  | .repeat e b, basePc, freeStart, hfree =>
      let cnt : Fin w := ⟨freeStart, by simp [codeScratchNeed] at hfree; omega⟩
      let one : Fin w := ⟨freeStart + 1, by simp [codeScratchNeed] at hfree; omega⟩
      let ce := compileExpr hr capReg e cnt (freeStart + 1)
        (by simp [codeScratchNeed] at hfree; omega)
      let loopHead := basePc + ce.length
      let cb := compileCode hr capReg b (loopHead + 1) (freeStart + 2)
        (by simp [codeScratchNeed] at hfree; omega)
      let endPc := loopHead + 1 + cb.length + 3
      ce ++ [.branchZero cnt endPc] ++ cb ++
        [.setConst one 1, .arith .sub cnt cnt one, .jump loopHead]

theorem compileCode_targets_le {r w : ℕ} (hr : r < w) (capReg : Fin w)
    (c : Code r) (basePc freeStart : ℕ) (hfree : freeStart + codeScratchNeed c ≤ w) :
    ∀ instr ∈ compileCode hr capReg c basePc freeStart hfree,
      match instr with
      | .branchZero _ tgt => tgt ≤ basePc + (compileCode hr capReg c basePc freeStart hfree).length
      | .jump tgt => tgt ≤ basePc + (compileCode hr capReg c basePc freeStart hfree).length
      | _ => True := by
  induction c generalizing basePc freeStart with
  | skip => intro instr hmem; simp [compileCode] at hmem
  | set i e =>
    intro instr hmem
    simp only [compileCode, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | rfl
    · have hn := compileExpr_noJumps hr capReg e _ _ _ instr h1
      cases instr <;> first | exact hn | trivial
    · trivial
  | seq a b iha ihb =>
    intro instr hmem
    simp only [compileCode, List.mem_append, List.length_append] at hmem ⊢
    rcases hmem with ha | hb
    · have h := iha basePc freeStart _ instr ha
      cases instr <;> first | omega | exact h | trivial
    · have h := ihb _ freeStart _ instr hb
      cases instr <;> first | omega | exact h | trivial
  | branch e nz z ihnz ihz =>
    intro instr hmem
    simp only [compileCode, List.mem_append, List.mem_singleton, List.length_append,
      List.length_singleton] at hmem ⊢
    rcases hmem with (((he | rfl) | hnz) | rfl) | hz
    · have hn := compileExpr_noJumps hr capReg e _ _ _ instr he
      cases instr <;> first | exact hn | trivial
    · omega
    · have h := ihnz _ freeStart _ instr hnz
      cases instr <;> first | omega | exact h | trivial
    · omega
    · have h := ihz _ freeStart _ instr hz
      cases instr <;> first | omega | exact h | trivial
  | «repeat» e b ihb =>
    intro instr hmem
    simp only [compileCode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.length_append, List.length_cons, List.length_nil] at hmem ⊢
    rcases hmem with ((he | rfl) | hb) | rfl | rfl | rfl
    · have hn := compileExpr_noJumps hr capReg e _ _ _ instr he
      cases instr <;> first | exact hn | trivial
    · omega
    · have h := ihb _ (freeStart + 2) _ instr hb
      cases instr <;> first | omega | exact h | trivial
    · trivial
    · trivial
    · omega

/-- Step-count exponent for executing `c : Code r` with modulus exponent `e` (so `cap ≤ B^(e+1)`). -/
def codeStepExp {r : ℕ} (e : ℕ) : Code r → ℕ
  | .skip => 1
  | .set _ ex => Nat.clog 2 (exprCompileSteps ex + 2)
  | .seq a b => max (codeStepExp e a) (codeStepExp e b) + 1
  | .branch ex a b =>
      max (Nat.clog 2 (exprCompileSteps ex + 3)) (max (codeStepExp e a) (codeStepExp e b)) + 1
  | .repeat ex b =>
      (e + 1) + max (Nat.clog 2 (exprCompileSteps ex + 2)) (codeStepExp e b) + 4

theorem compileCode_runs {r w cap e : ℕ} (hr : r < w) (capReg : Fin w)
    (hcap_pos : 0 < cap) (hcap_ge2 : 2 ≤ cap)
    (c : Code r) (basePc freeStart : ℕ) (hfree : freeStart + codeScratchNeed c ≤ w)
    (hcap_lt : capReg.val < freeStart) (hr_le : r ≤ freeStart) (hcap_not_mach : r ≤ capReg.val)
    {prog : List (FlatInstr w)} {t : Input} {pos B bound : ℕ}
    (hB : 2 ≤ B) (hcap_le_B : cap ≤ B ^ (e + 1))
    (hslice : SliceAt prog (compileCode hr capReg c basePc freeStart hfree) basePc)
    {regs : Fin w → ℕ} (hb : ∀ j, regs j < bound)
    (hcap_reg : regs capReg = cap)
    (hregs_lt : ∀ i : Fin r, regs ⟨i.val, i.isLt.trans hr⟩ < cap)
    (hbound_sq : cap ^ 2 ≤ bound) (hbound_len : t.length < bound)
    (hbound_pos : pos < bound) (hbound_const : codeMaxConst c < bound) :
    ∃ steps ≤ B ^ (codeStepExp e c), ∃ regs1,
      RunsProg prog t.length t.read pos bound basePc
        (basePc + (compileCode hr capReg c basePc freeStart hfree).length) steps regs regs1 ∧
      (∀ i : Fin r,
        regs1 ⟨i.val, i.isLt.trans hr⟩ =
          (c.run hcap_pos t pos
            (fun j => ⟨regs ⟨j.val, j.isLt.trans hr⟩, hregs_lt j⟩) i).val) ∧
      (∀ j : Fin w, r ≤ j.val → j.val < freeStart → regs1 j = regs j) := by
  induction c generalizing basePc freeStart regs with
  | skip =>
    refine ⟨0, Nat.zero_le _, regs, ?_, ?_, fun _ _ _ => rfl⟩
    · simpa [compileCode] using RunsProg.refl hb
    · intro i; rfl
  | set i ex =>
    let tmp : Fin w := ⟨freeStart, by simp [codeScratchNeed] at hfree; omega⟩
    have htmp_cap : tmp ≠ capReg := by
      intro h; have := congrArg Fin.val h; simp [tmp] at this; omega
    have hslice_e := hslice.append_left
    have hslice_c := hslice.append_right
    rw [compileExpr_length] at hslice_c
    obtain ⟨r1, hrun1, hval1, hpres1⟩ := compileExpr_runs hr capReg hcap_pos hcap_ge2 ex tmp
      (freeStart + 1) (by simp [codeScratchNeed] at hfree; omega) htmp_cap (by omega)
      (by omega) hslice_e hb hcap_reg hregs_lt hbound_sq hbound_len hbound_pos hbound_const
    have hb1 : ∀ j, r1 j < bound := fun j => by
      have := hrun1.2 (exprCompileSteps ex) (le_refl _) j
      simpa [hrun1.1] using this
    let dst : Fin w := ⟨i.val, i.isLt.trans hr⟩
    have hcopy : prog[basePc + exprCompileSteps ex]? = some (.copy dst tmp) := hslice_c.single
    let r2 := Function.update r1 dst (r1 tmp)
    have hb2 : ∀ j, r2 j < bound := update_lt_bound hb1 (hb1 tmp)
    have hrun2 : RunsProg prog t.length t.read pos bound (basePc + exprCompileSteps ex)
        (basePc + exprCompileSteps ex + 1) 1 r1 r2 :=
      RunsProg.single hcopy hb1 hb2
    have htot := hrun1.trans hrun2
    have hlen : (compileCode hr capReg (.set i ex) basePc freeStart hfree).length =
        exprCompileSteps ex + 1 := by
      simp [compileCode, compileExpr_length]
    have hsteps : exprCompileSteps ex + 1 ≤ B ^ (codeStepExp e (.set i ex)) := by
      simp only [codeStepExp]
      exact (Nat.le_pow_clog (by decide) (exprCompileSteps ex + 2)).trans
        (Nat.pow_le_pow_left hB _) |>.trans' (by omega)
    refine ⟨exprCompileSteps ex + 1, hsteps, r2, ?_, ?_, ?_⟩
    · simpa [hlen, Nat.add_assoc] using htot
    · intro j
      by_cases hij : j = i
      · subst hij
        simp only [r2, dst, Function.update_self, hval1, Code.run]
      · have hne : (⟨j.val, j.isLt.trans hr⟩ : Fin w) ≠ dst := by
          intro h; apply hij; exact Fin.ext (congrArg (Fin.val : Fin w → ℕ) h)
        have hjt : (⟨j.val, j.isLt.trans hr⟩ : Fin w) ≠ tmp := by
          intro h; have := congrArg Fin.val h; simp [tmp] at this; omega
        simp only [r2, Function.update_of_ne hne, Code.run, Function.update_of_ne hij]
        exact hpres1 _ hjt (Nat.lt_of_lt_of_le j.isLt (by omega))
    · intro j hjr hjlt
      have hne : j ≠ dst := by
        intro h; subst h; simp [dst] at hjr; omega
      have hjt : j ≠ tmp := by intro h; subst h; simp [tmp] at hjlt
      simp only [r2, Function.update_of_ne hne]
      exact hpres1 j hjt (by omega)
  | seq a b iha ihb =>
    have hslice_a := hslice.append_left
    have hslice_b := hslice.append_right
    have hconst_a : codeMaxConst a < bound := (le_max_left _ _).trans_lt hbound_const
    have hconst_b : codeMaxConst b < bound := (le_max_right _ _).trans_lt hbound_const
    obtain ⟨sa, hsa, r1, hruna, hmacha, hpresa⟩ := iha basePc freeStart
      (by simp [codeScratchNeed] at hfree; omega) hcap_lt hr_le hslice_a
      hb hcap_reg hregs_lt hconst_a
    have hb1 : ∀ j, r1 j < bound := fun j => by
      have := hruna.2 sa (le_refl _) j
      simpa [hruna.1] using this
    have hr1_cap : r1 capReg = cap := by
      rw [hpresa capReg hcap_not_mach hcap_lt]; exact hcap_reg
    have hr1_lt : ∀ i : Fin r, r1 ⟨i.val, i.isLt.trans hr⟩ < cap := fun i => by
      rw [hmacha i]; exact Fin.isLt _
    obtain ⟨sb, hsb, r2, hrunb, hmachb, hpresb⟩ := ihb _ freeStart
      (by simp [codeScratchNeed] at hfree; omega) hcap_lt hr_le hslice_b
      hb1 hr1_cap hr1_lt hconst_b
    have htot := hruna.trans hrunb
    have hst : sa + sb ≤ B ^ (codeStepExp e (.seq a b)) :=
      add_le_pow_max_succ hB hsa hsb
    refine ⟨sa + sb, hst, r2, ?_, ?_, ?_⟩
    · simpa [compileCode, List.length_append, Nat.add_assoc] using htot
    · intro i
      rw [hmachb i]
      have heq : (fun j : Fin r => (⟨r1 ⟨j.val, j.isLt.trans hr⟩, hr1_lt j⟩ : Fin cap)) =
          a.run hcap_pos t pos (fun j => ⟨regs ⟨j.val, j.isLt.trans hr⟩, hregs_lt j⟩) := by
        funext j; exact Fin.ext (hmacha j)
      rw [heq]; rfl
    · intro j hjr hjlt
      rw [hpresb j hjr hjlt, hpresa j hjr hjlt]
  | branch ex nz z ihnz ihz =>
    let tmp : Fin w := ⟨freeStart, by simp [codeScratchNeed] at hfree; omega⟩
    have htmp_cap : tmp ≠ capReg := by
      intro h; have := congrArg Fin.val h; simp [tmp] at this; omega
    let ce := compileExpr hr capReg ex tmp (freeStart + 1)
      (by simp [codeScratchNeed] at hfree; omega)
    let cnz := compileCode hr capReg nz (basePc + ce.length + 1) freeStart
      (by simp [codeScratchNeed] at hfree; omega)
    let czStart := basePc + ce.length + 1 + cnz.length + 1
    let cz := compileCode hr capReg z czStart freeStart
      (by simp [codeScratchNeed] at hfree; omega)
    let endPc := czStart + cz.length
    have htotalLen : (compileCode hr capReg (.branch ex nz z) basePc freeStart hfree).length =
        ce.length + 1 + cnz.length + 1 + cz.length := by
      change (ce ++ [FlatInstr.branchZero tmp czStart] ++ cnz ++ [FlatInstr.jump endPc] ++ cz).length = _
      simp only [List.length_append, List.length_cons, List.length_nil]
    change SliceAt prog (ce ++ [FlatInstr.branchZero tmp czStart] ++ cnz ++ [FlatInstr.jump endPc] ++ cz) basePc at hslice
    have hslice_pre := hslice.append_left
    have hslice_cz := hslice.append_right
    have hslice_pre2 := hslice_pre.append_left
    have hslice_jmp := hslice_pre.append_right
    have hslice_pre3 := hslice_pre2.append_left
    have hslice_cnz := hslice_pre2.append_right
    have hslice_ce := hslice_pre3.append_left
    have hslice_br := hslice_pre3.append_right
    have hconst_e : exprMaxConst ex < bound := (le_max_left _ _).trans_lt hbound_const
    have hconst_nz : codeMaxConst nz < bound :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hbound_const
    have hconst_z : codeMaxConst z < bound :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hbound_const
    obtain ⟨r1, hrun_e, hval_e, hpres_e⟩ := compileExpr_runs hr capReg hcap_pos hcap_ge2 ex tmp
      (freeStart + 1) (by simp [codeScratchNeed] at hfree; omega) htmp_cap (by omega)
      (by omega) hslice_ce hb hcap_reg hregs_lt hbound_sq hbound_len hbound_pos hconst_e
    have hb1 : ∀ j, r1 j < bound := fun j => by
      have := hrun_e.2 (exprCompileSteps ex) (le_refl _) j
      simpa [hrun_e.1] using this
    have hr1_cap : r1 capReg = cap := by
      rw [hpres_e capReg htmp_cap.symm (by omega)]; exact hcap_reg
    have hr1_mach : ∀ i : Fin r, r1 ⟨i.val, i.isLt.trans hr⟩ = regs ⟨i.val, i.isLt.trans hr⟩ := by
      intro i
      apply hpres_e
      · intro h; have := congrArg Fin.val h; simp [tmp] at this; omega
      · exact Nat.lt_of_lt_of_le i.isLt (by omega)
    have hr1_lt : ∀ i : Fin r, r1 ⟨i.val, i.isLt.trans hr⟩ < cap := fun i => by
      rw [hr1_mach i]; exact hregs_lt i
    have hmach_eq :
        (fun i : Fin r => (⟨r1 ⟨i.val, i.isLt.trans hr⟩, hr1_lt i⟩ : Fin cap)) =
        (fun i : Fin r => (⟨regs ⟨i.val, i.isLt.trans hr⟩, hregs_lt i⟩ : Fin cap)) := by
      funext i; exact Fin.ext (hr1_mach i)
    have hbr_get : prog[basePc + ce.length]? = some (.branchZero tmp czStart) := hslice_br.single
    have hcelen : ce.length = exprCompileSteps ex := compileExpr_length ..
    by_cases hzero : r1 tmp = 0
    · -- Zero branch (`z`)
      have hs_br : RunsProg prog t.length t.read pos bound (basePc + ce.length) czStart 1 r1 r1 := by
        simpa [FlatInstr.exec, hzero] using RunsProg.single hbr_get hb1 hb1
      have hslice_cz' : SliceAt prog cz czStart :=
        hslice_cz.cast_base (by simp only [List.length_append, List.length_singleton, czStart]; omega)
      obtain ⟨sz, hsz, r2, hrun_z, hmach_z, hpres_z⟩ := ihz czStart freeStart
        (by simp [codeScratchNeed] at hfree; omega) hcap_lt hr_le hslice_cz'
        hb1 hr1_cap hr1_lt hconst_z
      have htot : RunsProg prog t.length t.read pos bound basePc endPc
          (exprCompileSteps ex + 1 + sz) regs r2 := by
        rw [← hcelen] at hrun_e
        have h := (hrun_e.trans hs_br).trans hrun_z
        simpa [endPc, hcelen] using h
      have hst : exprCompileSteps ex + 1 + sz ≤ B ^ (codeStepExp e (.branch ex nz z)) := by
        have h1 : exprCompileSteps ex + 1 ≤ B ^ Nat.clog 2 (exprCompileSteps ex + 3) :=
          (Nat.le_pow_clog (by decide) (exprCompileSteps ex + 3)).trans
            (Nat.pow_le_pow_left hB _) |>.trans' (by omega)
        have h2 : sz ≤ B ^ max (codeStepExp e nz) (codeStepExp e z) :=
          hsz.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
        exact add_le_pow_max_succ hB h1 h2
      refine ⟨exprCompileSteps ex + 1 + sz, hst, r2, ?_, ?_, ?_⟩
      · have hpc : basePc + (compileCode hr capReg (.branch ex nz z) basePc freeStart hfree).length =
            endPc := by
          rw [htotalLen]; simp [endPc, czStart]; omega
        rwa [hpc]
      · intro i
        rw [hmach_z i, hmach_eq]
        have he0 : (ex.eval hcap_pos t pos
            (fun j => ⟨regs ⟨j.val, j.isLt.trans hr⟩, hregs_lt j⟩)).val = 0 := by
          rw [← hval_e, hzero]
        simp [Code.run, he0]
      · intro j hjr hjlt
        have hjt : j ≠ tmp := by intro h; subst h; simp [tmp] at hjlt
        rw [hpres_z j hjr hjlt, hpres_e j hjt (by omega)]
    · -- Nonzero branch (`nz`)
      have hs_br : RunsProg prog t.length t.read pos bound (basePc + ce.length)
          (basePc + ce.length + 1) 1 r1 r1 := by
        simpa [FlatInstr.exec, hzero] using RunsProg.single hbr_get hb1 hb1
      have hslice_cnz' : SliceAt prog cnz (basePc + ce.length + 1) :=
        hslice_cnz.cast_base (by simp only [List.length_append, List.length_singleton]; omega)
      obtain ⟨snz, hsnz, r2, hrun_nz, hmach_nz, hpres_nz⟩ := ihnz (basePc + ce.length + 1) freeStart
        (by simp [codeScratchNeed] at hfree; omega) hcap_lt hr_le hslice_cnz'
        hb1 hr1_cap hr1_lt hconst_nz
      have hb2 : ∀ j, r2 j < bound := fun j => by
        have := hrun_nz.2 snz (le_refl _) j
        simpa [hrun_nz.1] using this
      have hjmp_get : prog[basePc + ce.length + 1 + cnz.length]? = some (.jump endPc) :=
        (hslice_jmp.cast_base (by simp only [List.length_append, List.length_singleton]; omega)).single
      have hs_jmp : RunsProg prog t.length t.read pos bound
          (basePc + ce.length + 1 + cnz.length) endPc 1 r2 r2 :=
        RunsProg.single hjmp_get hb2 hb2
      have htot : RunsProg prog t.length t.read pos bound basePc endPc
          (exprCompileSteps ex + 1 + snz + 1) regs r2 := by
        rw [← hcelen] at hrun_e
        have h := ((hrun_e.trans hs_br).trans hrun_nz).trans hs_jmp
        simpa [endPc, hcelen] using h
      have hst : exprCompileSteps ex + 1 + snz + 1 ≤ B ^ (codeStepExp e (.branch ex nz z)) := by
        have h1 : exprCompileSteps ex + 2 ≤ B ^ Nat.clog 2 (exprCompileSteps ex + 3) :=
          (Nat.le_pow_clog (by decide) (exprCompileSteps ex + 3)).trans
            (Nat.pow_le_pow_left hB _) |>.trans' (by omega)
        have h2 : snz ≤ B ^ max (codeStepExp e nz) (codeStepExp e z) :=
          hsnz.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
        have hsum := add_le_pow_max_succ hB h1 h2
        change exprCompileSteps ex + 1 + snz + 1 ≤
          B ^ (max (Nat.clog 2 (exprCompileSteps ex + 3)) (max (codeStepExp e nz) (codeStepExp e z)) + 1)
        omega
      refine ⟨exprCompileSteps ex + 1 + snz + 1, hst, r2, ?_, ?_, ?_⟩
      · have hpc : basePc + (compileCode hr capReg (.branch ex nz z) basePc freeStart hfree).length =
            endPc := by
          rw [htotalLen]; simp [endPc, czStart]; omega
        rwa [hpc]
      · intro i
        rw [hmach_nz i, hmach_eq]
        have hene : (ex.eval hcap_pos t pos
            (fun j => ⟨regs ⟨j.val, j.isLt.trans hr⟩, hregs_lt j⟩)).val ≠ 0 := by
          rw [← hval_e]; exact hzero
        simp [Code.run, hene]
      · intro j hjr hjlt
        have hjt : j ≠ tmp := by intro h; subst h; simp [tmp] at hjlt
        rw [hpres_nz j hjr hjlt, hpres_e j hjt (by omega)]
  | «repeat» ex b ihb =>
    let cnt : Fin w := ⟨freeStart, by simp [codeScratchNeed] at hfree; omega⟩
    let one : Fin w := ⟨freeStart + 1, by simp [codeScratchNeed] at hfree; omega⟩
    have hcnt_cap : cnt ≠ capReg := by
      intro h; have := congrArg Fin.val h; simp [cnt] at this; omega
    have hone_cnt : one ≠ cnt := by
      intro h; have := congrArg Fin.val h; simp [one, cnt] at this
    let ce := compileExpr hr capReg ex cnt (freeStart + 1)
      (by simp [codeScratchNeed] at hfree; omega)
    let loopHead := basePc + ce.length
    let cb := compileCode hr capReg b (loopHead + 1) (freeStart + 2)
      (by simp [codeScratchNeed] at hfree; omega)
    let endPc := loopHead + 1 + cb.length + 3
    have htotalLen : (compileCode hr capReg (.repeat ex b) basePc freeStart hfree).length =
        ce.length + 1 + cb.length + 3 := by
      change (ce ++ [FlatInstr.branchZero cnt endPc] ++ cb ++
        [FlatInstr.setConst one 1, FlatInstr.arith .sub cnt cnt one, FlatInstr.jump loopHead]).length = _
      simp only [List.length_append, List.length_cons, List.length_nil]
    change SliceAt prog (ce ++ [FlatInstr.branchZero cnt endPc] ++ cb ++
      [FlatInstr.setConst one 1, FlatInstr.arith .sub cnt cnt one, FlatInstr.jump loopHead]) basePc at hslice
    have hslice_pre := hslice.append_left
    have hslice_tail := hslice.append_right
    have hslice_pre2 := hslice_pre.append_left
    have hslice_cb := hslice_pre.append_right
    have hslice_ce := hslice_pre2.append_left
    have hslice_br := hslice_pre2.append_right
    have hconst_e : exprMaxConst ex < bound := (le_max_left _ _).trans_lt hbound_const
    have hconst_b : codeMaxConst b < bound := (le_max_right _ _).trans_lt hbound_const
    obtain ⟨r1, hrun_e, hval_e, hpres_e⟩ := compileExpr_runs hr capReg hcap_pos hcap_ge2 ex cnt
      (freeStart + 1) (by simp [codeScratchNeed] at hfree; omega) hcnt_cap (by omega)
      (by omega) hslice_ce hb hcap_reg hregs_lt hbound_sq hbound_len hbound_pos hconst_e
    have hb1 : ∀ j, r1 j < bound := fun j => by
      have := hrun_e.2 (exprCompileSteps ex) (le_refl _) j
      simpa [hrun_e.1] using this
    have hr1_cap : r1 capReg = cap := by
      rw [hpres_e capReg hcnt_cap.symm (by omega)]; exact hcap_reg
    have hr1_mach : ∀ i : Fin r, r1 ⟨i.val, i.isLt.trans hr⟩ = regs ⟨i.val, i.isLt.trans hr⟩ := by
      intro i
      apply hpres_e
      · intro h; have := congrArg Fin.val h; simp [cnt] at this; omega
      · exact Nat.lt_of_lt_of_le i.isLt (by omega)
    have hr1_lt : ∀ i : Fin r, r1 ⟨i.val, i.isLt.trans hr⟩ < cap := fun i => by
      rw [hr1_mach i]; exact hregs_lt i
    have hbr_get : prog[loopHead]? = some (.branchZero cnt endPc) := hslice_br.single
    have hslice_cb' : SliceAt prog cb (loopHead + 1) :=
      hslice_cb.cast_base (by simp only [List.length_append, List.length_singleton, loopHead]; omega)
    have hslice_tail' : SliceAt prog [.setConst one 1, .arith .sub cnt cnt one, .jump loopHead]
        (loopHead + 1 + cb.length) :=
      hslice_tail.cast_base (by simp only [List.length_append, List.length_singleton, loopHead]; omega)
    have htail0 : prog[loopHead + 1 + cb.length]? = some (.setConst one 1) := hslice_tail'.cons_head
    have htail1 : prog[loopHead + 1 + cb.length + 1]? = some (.arith .sub cnt cnt one) :=
      hslice_tail'.cons_tail.cons_head
    have htail2 : prog[loopHead + 1 + cb.length + 2]? = some (.jump loopHead) :=
      hslice_tail'.cons_tail.cons_tail.cons_head
    have h1_lt_b : 1 < bound := by
      have : 4 ≤ cap ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hcap_ge2 hcap_ge2
      omega
    -- Prove the loop invariant by induction on remaining count `n`
    have hloop : ∀ (n : ℕ) (s : Fin w → ℕ),
        (∀ j, s j < bound) →
        s capReg = cap →
        (hslt : ∀ i : Fin r, s ⟨i.val, i.isLt.trans hr⟩ < cap) →
        s cnt = n →
        ∃ sl ≤ n * (4 + B ^ (codeStepExp e b)) + 1, ∃ sEnd,
          RunsProg prog t.length t.read pos bound loopHead endPc sl s sEnd ∧
          (∀ i : Fin r,
            sEnd ⟨i.val, i.isLt.trans hr⟩ =
              ((b.run hcap_pos t pos)^[n]
                (fun j => ⟨s ⟨j.val, j.isLt.trans hr⟩, hslt j⟩) i).val) ∧
          (∀ j : Fin w, r ≤ j.val → j.val < freeStart → sEnd j = s j) := by
      intro n
      induction n with
      | zero =>
        intro s hbs _ _ hcnt0
        have hs_br : RunsProg prog t.length t.read pos bound loopHead endPc 1 s s := by
          simpa [FlatInstr.exec, hcnt0] using RunsProg.single hbr_get hbs hbs
        exact ⟨1, by omega, s, hs_br, fun _ => rfl, fun _ _ _ => rfl⟩
      | succ n ihn =>
        intro s hbs hscap hslt hcntn
        have hnz : s cnt ≠ 0 := by omega
        have hs_br : RunsProg prog t.length t.read pos bound loopHead (loopHead + 1) 1 s s := by
          simpa [FlatInstr.exec, hnz] using RunsProg.single hbr_get hbs hbs
        obtain ⟨sb, hsb, s1, hrun_b, hmach_b, hpres_b⟩ := ihb (loopHead + 1) (freeStart + 2)
          (by simp [codeScratchNeed] at hfree; omega) (by omega) (by omega) hslice_cb'
          hbs hscap hslt hconst_b
        have hbs1 : ∀ j, s1 j < bound := fun j => by
          have := hrun_b.2 sb (le_refl _) j
          simpa [hrun_b.1] using this
        have hs1_cap : s1 capReg = cap := by
          rw [hpres_b capReg hcap_not_mach (by omega)]; exact hscap
        have hs1_cnt : s1 cnt = n + 1 := by
          rw [hpres_b cnt (by simp [cnt]; omega) (by simp [cnt])]; exact hcntn
        have hs1_lt : ∀ i : Fin r, s1 ⟨i.val, i.isLt.trans hr⟩ < cap := fun i => by
          rw [hmach_b i]; exact Fin.isLt _
        let s2 := Function.update s1 one 1
        let s3 := Function.update s2 cnt n
        have hbs2 : ∀ j, s2 j < bound := update_lt_bound hbs1 h1_lt_b
        have hs2_cnt : s2 cnt = n + 1 := by
          simp only [s2, Function.update_of_ne hone_cnt.symm]; exact hs1_cnt
        have hs2_one : s2 one = 1 := by simp [s2]
        have hn_lt_b : n < bound := by
          have : n + 1 < bound := by rw [← hs1_cnt]; exact hbs1 cnt
          omega
        have hbs3 : ∀ j, s3 j < bound := update_lt_bound hbs2 hn_lt_b
        have hs_t0 : RunsProg prog t.length t.read pos bound (loopHead + 1 + cb.length)
            (loopHead + 1 + cb.length + 1) 1 s1 s2 :=
          RunsProg.single htail0 hbs1 hbs2
        have hs_t1 : RunsProg prog t.length t.read pos bound (loopHead + 1 + cb.length + 1)
            (loopHead + 1 + cb.length + 2) 1 s2 s3 := by
          simpa [FlatInstr.exec, Arith.eval, hs2_cnt, hs2_one, s3] using
            RunsProg.single htail1 hbs2 (by
              simpa [FlatInstr.exec, Arith.eval, hs2_cnt, hs2_one] using hbs3)
        have hs_t2 : RunsProg prog t.length t.read pos bound (loopHead + 1 + cb.length + 2)
            loopHead 1 s3 s3 :=
          RunsProg.single htail2 hbs3 hbs3
        have hs3_cap : s3 capReg = cap := by
          have hone_cap : capReg ≠ one := by
            intro h; have hv := congrArg Fin.val h; simp [one] at hv; omega
          simp [s3, s2, Function.update_of_ne hcnt_cap.symm, Function.update_of_ne hone_cap, hs1_cap]
        have hs3_mach : ∀ i : Fin r,
            s3 ⟨i.val, i.isLt.trans hr⟩ = s1 ⟨i.val, i.isLt.trans hr⟩ := by
          intro i
          have h1' : (⟨i.val, i.isLt.trans hr⟩ : Fin w) ≠ cnt := by
            intro h; have hv := congrArg Fin.val h; simp [cnt] at hv; omega
          have h2' : (⟨i.val, i.isLt.trans hr⟩ : Fin w) ≠ one := by
            intro h; have hv := congrArg Fin.val h; simp [one] at hv; omega
          simp [s3, s2, Function.update_of_ne h1', Function.update_of_ne h2']
        have hs3_lt : ∀ i : Fin r, s3 ⟨i.val, i.isLt.trans hr⟩ < cap := fun i => by
          rw [hs3_mach i]; exact hs1_lt i
        have hs3_cnt : s3 cnt = n := by simp [s3]
        obtain ⟨srem, hsrem, sEnd, hrun_rem, hmach_rem, hpres_rem⟩ :=
          ihn s3 hbs3 hs3_cap hs3_lt hs3_cnt
        have hiter := ((((hs_br.trans hrun_b).trans hs_t0).trans hs_t1).trans hs_t2).trans hrun_rem
        have hst : 1 + sb + 1 + 1 + 1 + srem ≤ (n + 1) * (4 + B ^ (codeStepExp e b)) + 1 := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        refine ⟨1 + sb + 1 + 1 + 1 + srem, hst, sEnd, hiter, ?_, ?_⟩
        · intro i
          rw [hmach_rem i]
          have heq : (fun j : Fin r => (⟨s3 ⟨j.val, j.isLt.trans hr⟩, hs3_lt j⟩ : Fin cap)) =
              b.run hcap_pos t pos (fun j => ⟨s ⟨j.val, j.isLt.trans hr⟩, hslt j⟩) := by
            funext j; apply Fin.ext; exact (hs3_mach j).trans (hmach_b j)
          rw [heq, ← Function.iterate_succ_apply]
        · intro j hjr hjlt
          have h1' : j ≠ cnt := by intro h; have hv := congrArg Fin.val h; simp [cnt] at hv; omega
          have h2' : j ≠ one := by intro h; have hv := congrArg Fin.val h; simp [one] at hv; omega
          rw [hpres_rem j hjr hjlt]
          simp only [s3, s2, Function.update_of_ne h1', Function.update_of_ne h2']
          exact hpres_b j hjr (by omega)
    let n0 := (ex.eval hcap_pos t pos
      (fun j => ⟨regs ⟨j.val, j.isLt.trans hr⟩, hregs_lt j⟩)).val
    have hn0_lt : n0 < cap := Fin.isLt _
    obtain ⟨sl, hsl, sEnd, hrun_l, hmach_l, hpres_l⟩ := hloop n0 r1 hb1 hr1_cap hr1_lt hval_e
    have hcelen : ce.length = exprCompileSteps ex := compileExpr_length ..
    have htot : RunsProg prog t.length t.read pos bound basePc endPc
        (exprCompileSteps ex + sl) regs sEnd := by
      rw [← hcelen] at hrun_e
      have h := hrun_e.trans hrun_l
      simpa [hcelen] using h
    -- Bound exprCompileSteps ex + sl ≤ B ^ (codeStepExp e (.repeat ex b))
    let M := max (Nat.clog 2 (exprCompileSteps ex + 2)) (codeStepExp e b)
    have hex_le : exprCompileSteps ex + 1 ≤ B ^ M := by
      have h1 : exprCompileSteps ex + 1 ≤ 2 ^ Nat.clog 2 (exprCompileSteps ex + 2) :=
        (Nat.le_pow_clog (by decide) (exprCompileSteps ex + 2)).trans' (by omega)
      exact h1.trans ((Nat.pow_le_pow_left hB _).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    have hb_le : B ^ (codeStepExp e b) ≤ B ^ M := Nat.pow_le_pow_right (by omega) (le_max_right ..)
    have hBM_pos : 1 ≤ B ^ M := Nat.one_le_pow _ _ (by omega)
    have hn0_le : n0 ≤ B ^ (e + 1) := (hn0_lt.le).trans hcap_le_B
    have hBe_pos : 1 ≤ B ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
    have hst : exprCompileSteps ex + sl ≤ B ^ (codeStepExp e (.repeat ex b)) := by
      have hinner : 4 + B ^ (codeStepExp e b) ≤ 5 * B ^ M := by omega
      have hprod : n0 * (4 + B ^ (codeStepExp e b)) ≤ 5 * (B ^ (e + 1) * B ^ M) := by
        calc n0 * (4 + B ^ (codeStepExp e b))
          ≤ B ^ (e + 1) * (5 * B ^ M) := Nat.mul_le_mul hn0_le hinner
          _ = 5 * (B ^ (e + 1) * B ^ M) := by rw [Nat.mul_left_comm]
      have hBM_le : B ^ M ≤ B ^ (e + 1) * B ^ M := Nat.le_mul_of_pos_left _ hBe_pos
      have hsum : exprCompileSteps ex + sl ≤ 6 * (B ^ (e + 1) * B ^ M) := by omega
      have h6 : 6 ≤ B ^ 4 := by
        calc 6 ≤ 2 ^ 4 := by decide
          _ ≤ B ^ 4 := Nat.pow_le_pow_left hB 4
      calc exprCompileSteps ex + sl
        ≤ 6 * (B ^ (e + 1) * B ^ M) := hsum
        _ ≤ B ^ 4 * (B ^ (e + 1) * B ^ M) := Nat.mul_le_mul_right _ h6
        _ = B ^ ((e + 1) + M + 4) := by rw [← Nat.pow_add, Nat.mul_comm (B ^ 4), ← Nat.pow_add]
    refine ⟨exprCompileSteps ex + sl, hst, sEnd, ?_, ?_, ?_⟩
    · have hpc : basePc + (compileCode hr capReg (.repeat ex b) basePc freeStart hfree).length =
          endPc := by
        rw [htotalLen]; simp [endPc, loopHead]; omega
      rwa [hpc]
    · intro i
      rw [hmach_l i]
      have heq : (fun j : Fin r => (⟨r1 ⟨j.val, j.isLt.trans hr⟩, hr1_lt j⟩ : Fin cap)) =
          (fun j : Fin r => (⟨regs ⟨j.val, j.isLt.trans hr⟩, hregs_lt j⟩ : Fin cap)) := by
        funext j; exact Fin.ext (hr1_mach j)
      rw [heq]; rfl
    · intro j hjr hjlt
      have hjt : j ≠ cnt := by intro h; subst h; simp [cnt] at hjlt
      rw [hpres_l j hjr hjlt, hpres_e j hjt (by omega)]

/-- Specification bundle for a compiled `Query`. -/
structure CompiledQuery (q : Query) where
  fsm : FlatFSM
  validTargets : fsm.ValidTargets
  wordExp : ℕ
  wordExp_pos : 1 ≤ wordExp
  stepExp : ℕ
  evaluates : ∀ (t : Input) (pos B : ℕ),
    t.length + 2 ≤ B → pos + 2 ≤ B →
    ∃ steps ≤ B ^ stepExp, ∃ regs1,
      fsm.RunsTo t.length t.read pos (B ^ wordExp) steps (fun _ => 0) regs1 ∧
      regs1 0 = q.eval t pos

/-- Compile a primitive `CounterMachine` query with full correctness and bounds. -/
def compileCounterQuery (m : CounterMachine) : CompiledQuery (.counter m) := by
  let r := m.registerCount + 1
  let scratch := max 2 (codeScratchNeed m.program)
  let w := r + 1 + scratch
  have hw : w - 1 + 1 = w := by omega
  let hr : r < w - 1 + 1 := by omega
  let capReg : Fin (w - 1 + 1) := ⟨r, by omega⟩
  let baseReg : Fin (w - 1 + 1) := ⟨r + 1, by omega⟩
  let twoReg : Fin (w - 1 + 1) := ⟨r + 2, by omega⟩
  let preamble := emitPowLenPlusTwo capReg baseReg twoReg (m.exponent + 1)
  let body := compileCode hr capReg m.program preamble.length (r + 1) (by omega)
  let fsm : FlatFSM := ⟨w - 1, preamble ++ body⟩
  let wordExp := max (2 * (m.exponent + 1) + 1) (Nat.clog 2 (codeMaxConst m.program + 1) + 1)
  let stepExp := max (Nat.clog 2 (4 + (m.exponent + 1) + 1)) (codeStepExp m.exponent m.program) + 1
  refine ⟨fsm, ?_, wordExp, by omega, stepExp, ?_⟩
  · -- ValidTargets
    intro instr hmem
    simp only [fsm, List.mem_append, List.length_append] at hmem ⊢
    rcases hmem with hpre | hbody
    · simp only [preamble, emitPowLenPlusTwo, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_replicate] at hpre
      rcases hpre with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> trivial
    · have ht := compileCode_targets_le hr capReg m.program preamble.length (r + 1) (by omega)
        instr hbody
      cases instr <;> first | exact ht | trivial
  · -- evaluates
    intro t pos B hlen hpos
    have hB : 2 ≤ B := by omega
    have hcap_pos : 0 < m.capacity t.length := m.capacity_pos t.length
    have hcap_ge2 : 2 ≤ m.capacity t.length := m.capacity_ge_two t.length
    have hcap_le : m.capacity t.length ≤ B ^ (m.exponent + 1) :=
      Nat.pow_le_pow_left hlen _
    have hbound_sq : (m.capacity t.length) ^ 2 ≤ B ^ wordExp := by
      calc (m.capacity t.length) ^ 2
        ≤ (B ^ (m.exponent + 1)) ^ 2 := Nat.pow_le_pow_left hcap_le 2
        _ = B ^ (2 * (m.exponent + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 2]
        _ ≤ B ^ wordExp := Nat.pow_le_pow_right (by omega) (by omega)
    have hbound_len2 : t.length + 2 < B ^ wordExp := by
      have : B < B ^ wordExp := by
        calc B = B ^ 1 := (Nat.pow_one B).symm
          _ < B ^ wordExp := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hbound_pow : (t.length + 2) ^ (m.exponent + 1) < B ^ wordExp := by
      calc (t.length + 2) ^ (m.exponent + 1)
        ≤ B ^ (m.exponent + 1) := hcap_le
        _ < B ^ wordExp := Nat.pow_lt_pow_right (by omega) (by omega)
    have hbound_pos : pos < B ^ wordExp := by
      have : B ≤ B ^ wordExp := (Nat.pow_one B).symm.trans_le
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hbound_const : codeMaxConst m.program < B ^ wordExp :=
      (lt_two_pow_clog_succ _).trans_le
        ((Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    have h0_lt : ∀ j : Fin (w - 1 + 1), (0 : ℕ) < B ^ wordExp := fun _ => Nat.pow_pos (by omega)
    have hslice_all : SliceAt fsm.prog (preamble ++ body) 0 := SliceAt.refl _
    have hdb : capReg ≠ baseReg := by intro h; have := congrArg Fin.val h; simp [capReg, baseReg] at this
    have hdt : capReg ≠ twoReg := by intro h; have := congrArg Fin.val h; simp [capReg, twoReg] at this
    have hbt : baseReg ≠ twoReg := by intro h; have := congrArg Fin.val h; simp [baseReg, twoReg] at this
    obtain ⟨r1, hrun1, hcap1, hpres1⟩ := emitPowLenPlusTwo_runs (len := t.length) (bit := t.read)
      (pos := pos) hdb hdt hbt (m.exponent + 1) hslice_all.append_left h0_lt hbound_len2 hbound_pow
    have hb1 : ∀ j, r1 j < B ^ wordExp := fun j => by
      have := hrun1.2 (4 + (m.exponent + 1)) (le_refl _) j
      simpa [hrun1.1] using this
    have hr1_mach : ∀ i : Fin r, r1 ⟨i.val, i.isLt.trans hr⟩ = 0 := by
      intro i
      apply hpres1
      · intro h; have := congrArg Fin.val h; simp [capReg] at this; omega
      · intro h; have := congrArg Fin.val h; simp [baseReg] at this; omega
      · intro h; have := congrArg Fin.val h; simp [twoReg] at this; omega
    have hr1_lt : ∀ i : Fin r, r1 ⟨i.val, i.isLt.trans hr⟩ < m.capacity t.length := fun i => by
      rw [hr1_mach i]; exact hcap_pos
    have hslice_body : SliceAt fsm.prog body preamble.length := by
      simpa using hslice_all.append_right
    obtain ⟨s2, hs2, r2, hrun2, hmach2, _⟩ := compileCode_runs (t := t) hr capReg hcap_pos hcap_ge2
      m.program preamble.length (r + 1) (by omega) (by simp [capReg]) (by omega) (by simp [capReg])
      hB hcap_le hslice_body hb1 hcap1 hr1_lt hbound_sq (by omega) hbound_pos hbound_const
    have hrun1' : RunsProg fsm.prog t.length t.read pos (B ^ wordExp) 0 preamble.length
        (4 + (m.exponent + 1)) (fun _ => 0) r1 := by
      simpa [preamble] using hrun1
    have htot := hrun1'.trans hrun2
    have htot' : RunsProg fsm.prog t.length t.read pos (B ^ wordExp) 0 fsm.prog.length
        (4 + (m.exponent + 1) + s2) (fun _ => 0) r2 := by
      simpa [fsm, List.length_append] using htot
    have hvalid : fsm.ValidTargets := by
      intro instr hmem
      simp only [fsm, List.mem_append, List.length_append] at hmem ⊢
      rcases hmem with hpre | hbody
      · simp only [preamble, emitPowLenPlusTwo, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_replicate] at hpre
        rcases hpre with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> trivial
      · have ht := compileCode_targets_le hr capReg m.program preamble.length (r + 1) (by omega)
          instr hbody
        cases instr <;> first | exact ht | trivial
    obtain ⟨s', hs'_le, hrunsTo⟩ := FlatFSM.runsTo_of_validTargets hvalid htot'
    have hs_pre : 4 + (m.exponent + 1) ≤ B ^ Nat.clog 2 (4 + (m.exponent + 1) + 1) :=
      (Nat.le_pow_clog (by decide) (4 + (m.exponent + 1) + 1)).trans
        (Nat.pow_le_pow_left hB _) |>.trans' (by omega)
    have hsteps : s' ≤ B ^ stepExp := hs'_le.trans (add_le_pow_max_succ hB hs_pre hs2)
    refine ⟨s', hsteps, r2, hrunsTo, ?_⟩
    have hzero : (fun j : Fin r => (⟨r1 ⟨j.val, j.isLt.trans hr⟩, hr1_lt j⟩ :
        Fin (m.capacity t.length))) = (fun _ => ⟨0, hcap_pos⟩) := by
      funext j; exact Fin.ext (hr1_mach j)
    have h0val := hmach2 ⟨0, Nat.zero_lt_succ _⟩
    rw [hzero] at h0val
    exact h0val

/-! ## Sub-FSM embedding (`inlineSub`) and return dispatch -/

/-- Relocate a `FlatInstr` into a larger register file, optionally replacing
`loadLen` / `loadPos` with register copies and shifting jump targets by `basePc`. -/
def relocateInstr {w1 w2 : ℕ} (e : Fin w1 ↪ Fin w2) (basePc progLen : ℕ)
    (lenSrc posSrc : Option (Fin w2)) : FlatInstr w1 → FlatInstr w2
  | .setConst d v => .setConst (e d) v
  | .copy d s => .copy (e d) (e s)
  | .loadLen d => match lenSrc with
      | some lr => .copy (e d) lr
      | none => .loadLen (e d)
  | .loadPos d => match posSrc with
      | some pr => .copy (e d) pr
      | none => .loadPos (e d)
  | .arith op d l r => .arith op (e d) (e l) (e r)
  | .askBit d idx => .askBit (e d) (e idx)
  | .branchZero c tgt => .branchZero (e c) (basePc + min tgt progLen)
  | .jump tgt => .jump (basePc + min tgt progLen)

/-- Inline a `FlatFSM` at `basePc` in register bank `e`. -/
def inlineSub {w : ℕ} (sub : FlatFSM) (e : Fin (sub.words + 1) ↪ Fin w)
    (basePc : ℕ) (lenSrc posSrc : Option (Fin w)) : List (FlatInstr w) :=
  sub.prog.map (relocateInstr e basePc sub.prog.length lenSrc posSrc)

@[simp] theorem inlineSub_length {w : ℕ} (sub : FlatFSM) (e : Fin (sub.words + 1) ↪ Fin w)
    (basePc : ℕ) (lenSrc posSrc : Option (Fin w)) :
    (inlineSub sub e basePc lenSrc posSrc).length = sub.prog.length := by
  simp [inlineSub]

theorem inlineSub_targets_le {w : ℕ} (sub : FlatFSM) (e : Fin (sub.words + 1) ↪ Fin w)
    (basePc : ℕ) (lenSrc posSrc : Option (Fin w)) :
    ∀ instr ∈ inlineSub sub e basePc lenSrc posSrc,
      match instr with
      | .branchZero _ tgt => tgt ≤ basePc + sub.prog.length
      | .jump tgt => tgt ≤ basePc + sub.prog.length
      | _ => True := by
  intro instr hmem
  rcases List.mem_map.mp hmem with ⟨orig, _, rfl⟩
  cases orig with
  | loadLen _ => cases lenSrc <;> trivial
  | loadPos _ => cases posSrc <;> trivial
  | branchZero _ tgt => exact Nat.add_le_add_left (Nat.min_le_right _ _) _
  | jump tgt => exact Nat.add_le_add_left (Nat.min_le_right _ _) _
  | _ => trivial

theorem inlineSub_runs {w : ℕ} {prog : List (FlatInstr w)}
    {sub : FlatFSM} (hv : sub.ValidTargets)
    (e : Fin (sub.words + 1) ↪ Fin w) (basePc : ℕ)
    (lenSrc posSrc : Option (Fin w))
    (hlen_disj : ∀ lr, lenSrc = some lr → lr ∉ Set.range e)
    (hpos_disj : ∀ pr, posSrc = some pr → pr ∉ Set.range e)
    (hslice : SliceAt prog (inlineSub sub e basePc lenSrc posSrc) basePc)
    {len : ℕ} {bit : ℕ → Bool} {pos bound steps : ℕ}
    {regs : Fin w → ℕ} {subEnd : Fin (sub.words + 1) → ℕ}
    (hb : ∀ r, regs r < bound)
    (hsub : sub.RunsTo (lenSrc.elim len regs) bit (posSrc.elim pos regs) bound steps
      (regs ∘ e) subEnd) :
    ∃ regs1,
      RunsProg prog len bit pos bound basePc (basePc + sub.prog.length) steps regs regs1 ∧
      regs1 ∘ e = subEnd ∧
      (∀ r, r ∉ Set.range e → regs1 r = regs r) := by
  let vLen := lenSrc.elim len regs
  let vPos := posSrc.elim pos regs
  -- Prove by induction on k ≤ steps that host state tracks sub state
  have htrack : ∀ k ≤ steps,
      let subSt := (sub.step vLen bit vPos)^[k] (0, regs ∘ e)
      let hostSt := (FlatProg.step prog len bit pos)^[k] (basePc, regs)
      hostSt.1 = basePc + subSt.1 ∧
      hostSt.2 ∘ e = subSt.2 ∧
      (∀ r, r ∉ Set.range e → hostSt.2 r = regs r) ∧
      (∀ r, hostSt.2 r < bound) := by
    intro k hk
    induction k with
    | zero => exact ⟨by simp, rfl, fun _ _ => rfl, hb⟩
    | succ k ih =>
      obtain ⟨hpc, hcomp, hpres, hbd⟩ := ih (Nat.le_of_succ_le hk)
      set subSt := (sub.step vLen bit vPos)^[k] (0, regs ∘ e)
      set hostSt := (FlatProg.step prog len bit pos)^[k] (basePc, regs)
      have hlt : subSt.1 < sub.prog.length := hsub.2 k hk
      have hsub_get : sub.prog[subSt.1]? = some sub.prog[subSt.1] := List.getElem?_eq_getElem hlt
      have hhost_get : prog[hostSt.1]? =
          some (relocateInstr e basePc sub.prog.length lenSrc posSrc sub.prog[subSt.1]) := by
        rw [hpc]
        have hi : subSt.1 < (inlineSub sub e basePc lenSrc posSrc).length := by
          simpa using hlt
        simpa [inlineSub] using hslice subSt.1 hi
      have hsub_bd : ∀ i : Fin (sub.words + 1),
          ((sub.step vLen bit vPos) subSt).2 i < bound := by
        intro i
        have := hsub.1.2 (k + 1) hk i
        rw [Function.iterate_succ_apply'] at this
        exact this
      have hvi := hv sub.prog[subSt.1] (List.getElem_mem hlt)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change (FlatProg.step prog len bit pos hostSt).1 =
          basePc + (sub.step vLen bit vPos subSt).1 ∧
        (FlatProg.step prog len bit pos hostSt).2 ∘ e = (sub.step vLen bit vPos subSt).2 ∧
        (∀ r, r ∉ Set.range e → (FlatProg.step prog len bit pos hostSt).2 r = regs r) ∧
        (∀ r, (FlatProg.step prog len bit pos hostSt).2 r < bound)
      have hstep_sub : sub.step vLen bit vPos subSt =
          sub.prog[subSt.1].exec vLen bit vPos subSt.1 subSt.2 := by
        simp [FlatFSM.step, FlatProg.step, hsub_get]
      have hstep_host : FlatProg.step prog len bit pos hostSt =
          (relocateInstr e basePc sub.prog.length lenSrc posSrc sub.prog[subSt.1]).exec
            len bit pos hostSt.1 hostSt.2 := by
        simp [FlatProg.step, hhost_get]
      rw [hstep_sub, hstep_host]
      have hupd_ok : ∀ (d : Fin (sub.words + 1)) (v : ℕ),
          v < bound →
          (Function.update hostSt.2 (e d) v) ∘ e = Function.update subSt.2 d v ∧
          (∀ r, r ∉ Set.range e → Function.update hostSt.2 (e d) v r = regs r) ∧
          (∀ r, Function.update hostSt.2 (e d) v r < bound) := by
        intro d v hv'
        refine ⟨?_, ?_, update_lt_bound hbd hv'⟩
        · funext j
          by_cases hj : j = d
          · subst hj; simp
          · have hne : e j ≠ e d := fun h => hj (e.injective h)
            simp [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hne,
              ← congrFun hcomp j]
        · intro r hr
          rw [Function.update_of_ne (fun h => hr ⟨d, h.symm⟩)]
          exact hpres r hr
      cases hinstr : sub.prog[subSt.1] with
      | setConst d v =>
        have hv' : v < bound := by simpa [hstep_sub, hinstr, FlatInstr.exec] using hsub_bd d
        obtain ⟨hc, hp, hbn⟩ := hupd_ok d v hv'
        exact ⟨by simp [relocateInstr, FlatInstr.exec, hpc, Nat.add_assoc], hc, hp, hbn⟩
      | copy d s =>
        have hs_eq : hostSt.2 (e s) = subSt.2 s := congrFun hcomp s
        have hv' : subSt.2 s < bound := by
          simpa [hstep_sub, hinstr, FlatInstr.exec] using hsub_bd d
        obtain ⟨hc, hp, hbn⟩ := hupd_ok d (subSt.2 s) hv'
        exact ⟨by simp [relocateInstr, FlatInstr.exec, hpc, Nat.add_assoc],
          by simpa [relocateInstr, FlatInstr.exec, hs_eq] using hc,
          by simpa [relocateInstr, FlatInstr.exec, hs_eq] using hp,
          by simpa [relocateInstr, FlatInstr.exec, hs_eq] using hbn⟩
      | loadLen d =>
        have hv' : vLen < bound := by simpa [hstep_sub, hinstr, FlatInstr.exec] using hsub_bd d
        obtain ⟨hc, hp, hbn⟩ := hupd_ok d vLen hv'
        cases hls : lenSrc with
        | none =>
          have hvlen : vLen = len := by simp [vLen, hls]
          exact ⟨by simp [relocateInstr, FlatInstr.exec, hpc, Nat.add_assoc],
            by simpa [relocateInstr, FlatInstr.exec, hvlen] using hc,
            by simpa [relocateInstr, FlatInstr.exec, hvlen] using hp,
            by simpa [relocateInstr, FlatInstr.exec, hvlen] using hbn⟩
        | some lr =>
          have hvlen : hostSt.2 lr = vLen := by
            simp only [vLen, hls, Option.elim_some]
            exact hpres lr (hlen_disj lr hls)
          exact ⟨by simp [relocateInstr, FlatInstr.exec, hpc, Nat.add_assoc],
            by simpa [relocateInstr, FlatInstr.exec, hvlen] using hc,
            by simpa [relocateInstr, FlatInstr.exec, hvlen] using hp,
            by simpa [relocateInstr, FlatInstr.exec, hvlen] using hbn⟩
      | loadPos d =>
        have hv' : vPos < bound := by simpa [hstep_sub, hinstr, FlatInstr.exec] using hsub_bd d
        obtain ⟨hc, hp, hbn⟩ := hupd_ok d vPos hv'
        cases hps : posSrc with
        | none =>
          have hvpos : vPos = pos := by simp [vPos, hps]
          exact ⟨by simp [relocateInstr, FlatInstr.exec, hpc, Nat.add_assoc],
            by simpa [relocateInstr, FlatInstr.exec, hvpos] using hc,
            by simpa [relocateInstr, FlatInstr.exec, hvpos] using hp,
            by simpa [relocateInstr, FlatInstr.exec, hvpos] using hbn⟩
        | some pr =>
          have hvpos : hostSt.2 pr = vPos := by
            simp only [vPos, hps, Option.elim_some]
            exact hpres pr (hpos_disj pr hps)
          exact ⟨by simp [relocateInstr, FlatInstr.exec, hpc, Nat.add_assoc],
            by simpa [relocateInstr, FlatInstr.exec, hvpos] using hc,
            by simpa [relocateInstr, FlatInstr.exec, hvpos] using hp,
            by simpa [relocateInstr, FlatInstr.exec, hvpos] using hbn⟩
      | arith op d l r =>
        have hl_eq : hostSt.2 (e l) = subSt.2 l := congrFun hcomp l
        have hr_eq : hostSt.2 (e r) = subSt.2 r := congrFun hcomp r
        have hv' : op.eval (subSt.2 l) (subSt.2 r) < bound := by
          simpa [hstep_sub, hinstr, FlatInstr.exec] using hsub_bd d
        obtain ⟨hc, hp, hbn⟩ := hupd_ok d (op.eval (subSt.2 l) (subSt.2 r)) hv'
        exact ⟨by simp [relocateInstr, FlatInstr.exec, hpc, Nat.add_assoc],
          by simpa [relocateInstr, FlatInstr.exec, hl_eq, hr_eq] using hc,
          by simpa [relocateInstr, FlatInstr.exec, hl_eq, hr_eq] using hp,
          by simpa [relocateInstr, FlatInstr.exec, hl_eq, hr_eq] using hbn⟩
      | askBit d idx =>
        have hi_eq : hostSt.2 (e idx) = subSt.2 idx := congrFun hcomp idx
        have hv' : (bit (subSt.2 idx)).toNat < bound := by
          simpa [hstep_sub, hinstr, FlatInstr.exec] using hsub_bd d
        obtain ⟨hc, hp, hbn⟩ := hupd_ok d (bit (subSt.2 idx)).toNat hv'
        exact ⟨by simp [relocateInstr, FlatInstr.exec, hpc, Nat.add_assoc],
          by simpa [relocateInstr, FlatInstr.exec, hi_eq] using hc,
          by simpa [relocateInstr, FlatInstr.exec, hi_eq] using hp,
          by simpa [relocateInstr, FlatInstr.exec, hi_eq] using hbn⟩
      | branchZero c tgt =>
        have hc_eq : hostSt.2 (e c) = subSt.2 c := congrFun hcomp c
        have htgt_le : tgt ≤ sub.prog.length := by simpa [hinstr] using hvi
        have hmin : min tgt sub.prog.length = tgt := Nat.min_eq_left htgt_le
        refine ⟨?_, hcomp, hpres, hbd⟩
        simp only [relocateInstr, FlatInstr.exec, hc_eq, hmin]
        split <;> omega
      | jump tgt =>
        have htgt_le : tgt ≤ sub.prog.length := by simpa [hinstr] using hvi
        have hmin : min tgt sub.prog.length = tgt := Nat.min_eq_left htgt_le
        exact ⟨by simp [relocateInstr, FlatInstr.exec, hmin], hcomp, hpres, hbd⟩
  obtain ⟨hpc, hcomp, hpres, _⟩ := htrack steps (le_refl _)
  set hostEnd := (FlatProg.step prog len bit pos)^[steps] (basePc, regs)
  have hsubEnd : (sub.step vLen bit vPos)^[steps] (0, regs ∘ e) = (sub.prog.length, subEnd) :=
    hsub.1.1
  have hpc' : hostEnd.1 = basePc + sub.prog.length := by rw [hpc, hsubEnd]
  have hcomp' : hostEnd.2 ∘ e = subEnd := by rw [hcomp, hsubEnd]
  refine ⟨hostEnd.2, ⟨?_, fun k hk => (htrack k hk).2.2.2⟩, hcomp', hpres⟩
  exact Prod.ext hpc' rfl

/-- Linear return-dispatch table: when `retReg = k` (`k < targets.length`),
jumps to `targets[k]` in `3 * k + 1` steps, leaving all registers except `retReg` and `tmpReg`
unchanged. -/
def returnDispatch {w : ℕ} (retReg tmpReg : Fin w) : List ℕ → List (FlatInstr w)
  | [] => []
  | tgt :: rest =>
      [.branchZero retReg tgt, .setConst tmpReg 1, .arith .sub retReg retReg tmpReg] ++
        returnDispatch retReg tmpReg rest

@[simp] theorem returnDispatch_length {w : ℕ} (retReg tmpReg : Fin w) (targets : List ℕ) :
    (returnDispatch retReg tmpReg targets).length = 3 * targets.length := by
  induction targets with
  | nil => rfl
  | cons _ rest ih => simp [returnDispatch, ih]; omega

theorem returnDispatch_targets_le {w : ℕ} (retReg tmpReg : Fin w) (targets : List ℕ) (M : ℕ)
    (hM : ∀ tgt ∈ targets, tgt ≤ M) :
    ∀ instr ∈ returnDispatch retReg tmpReg targets,
      match instr with
      | .branchZero _ tgt => tgt ≤ M
      | .jump tgt => tgt ≤ M
      | _ => True := by
  induction targets with
  | nil => intro instr hmem; simp [returnDispatch] at hmem
  | cons tgt rest ih =>
    intro instr hmem
    simp only [returnDispatch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (rfl | rfl | rfl) | hrest
    · exact hM tgt (by simp)
    · trivial
    · trivial
    · exact ih (fun x hx => hM x (by simp [hx])) instr hrest

theorem returnDispatch_runs {w : ℕ} {prog : List (FlatInstr w)}
    {len : ℕ} {bit : ℕ → Bool} {pos bound basePc : ℕ}
    {retReg tmpReg : Fin w} (hne : retReg ≠ tmpReg) (h1b : 1 < bound)
    (targets : List ℕ) (hslice : SliceAt prog (returnDispatch retReg tmpReg targets) basePc)
    {regs : Fin w → ℕ} (hb : ∀ r, regs r < bound)
    {k : ℕ} (hk : k < targets.length) (hret : regs retReg = k) :
    ∃ regs1,
      RunsProg prog len bit pos bound basePc targets[k] (3 * k + 1) regs regs1 ∧
      ∀ r, r ≠ retReg → r ≠ tmpReg → regs1 r = regs r := by
  induction targets generalizing basePc regs k with
  | nil => simp at hk
  | cons tgt rest ih =>
    have h0 : prog[basePc]? = some (.branchZero retReg tgt) := hslice.cons_head
    have h1 : prog[basePc + 1]? = some (.setConst tmpReg 1) := hslice.cons_tail.cons_head
    have h2 : prog[basePc + 2]? = some (.arith .sub retReg retReg tmpReg) :=
      hslice.cons_tail.cons_tail.cons_head
    have htail : SliceAt prog (returnDispatch retReg tmpReg rest) (basePc + 3) :=
      hslice.cons_tail.cons_tail.cons_tail
    cases k with
    | zero =>
      have hs0 : RunsProg prog len bit pos bound basePc tgt 1 regs regs := by
        simpa [FlatInstr.exec, hret] using RunsProg.single h0 hb hb
      exact ⟨regs, hs0, fun _ _ _ => rfl⟩
    | succ k' =>
      have hnz : regs retReg ≠ 0 := by omega
      have hs0 : RunsProg prog len bit pos bound basePc (basePc + 1) 1 regs regs := by
        simpa [FlatInstr.exec, hnz] using RunsProg.single h0 hb hb
      let r1 := Function.update regs tmpReg 1
      have hb1 : ∀ r, r1 r < bound := update_lt_bound hb h1b
      have hs1 : RunsProg prog len bit pos bound (basePc + 1) (basePc + 2) 1 regs r1 :=
        RunsProg.single h1 hb hb1
      have hr1_ret : r1 retReg = k' + 1 := by
        simp only [r1, Function.update_of_ne hne]; exact hret
      have hr1_tmp : r1 tmpReg = 1 := by simp [r1]
      have hk'_lt : k' < bound := by
        have := hb retReg; omega
      let r2 := Function.update r1 retReg k'
      have hb2 : ∀ r, r2 r < bound := update_lt_bound hb1 hk'_lt
      have hs2 : RunsProg prog len bit pos bound (basePc + 2) (basePc + 3) 1 r1 r2 := by
        simpa [FlatInstr.exec, Arith.eval, hr1_ret, hr1_tmp, r2] using
          RunsProg.single h2 hb1 (by
            simpa [FlatInstr.exec, Arith.eval, hr1_ret, hr1_tmp] using hb2)
      obtain ⟨r3, hrem, hpres⟩ := ih htail hb2 (by simp at hk; omega) (by simp [r2])
      have htot := ((hs0.trans hs1).trans hs2).trans hrem
      have hst : 1 + 1 + 1 + (3 * k' + 1) = 3 * (k' + 1) + 1 := by omega
      rw [hst] at htot
      refine ⟨r3, htot, ?_⟩
      intro r hr1' hr2'
      rw [hpres r hr1' hr2']
      simp [r2, r1, Function.update_of_ne hr1', Function.update_of_ne hr2']

/-! ## Unified virtual-tape runner (`emitVirtualRun`) for pullbacks -/

def FlatInstr.isAskBit {w : ℕ} : FlatInstr w → Bool
  | .askBit _ _ => true
  | _ => false

def FlatInstr.virtWidth {w : ℕ} : FlatInstr w → ℕ
  | .askBit _ _ => 4
  | _ => 1

/-- Starting PC offset of instruction `i` in the virtualized expansion of `prog`. -/
def virtOffset {w : ℕ} (prog : List (FlatInstr w)) (i : ℕ) : ℕ :=
  ((prog.take i).map FlatInstr.virtWidth).sum

/-- Number of `askBit` sites strictly before instruction `i`. -/
def askSiteBefore {w : ℕ} (prog : List (FlatInstr w)) (i : ℕ) : ℕ :=
  ((prog.take i).filter FlatInstr.isAskBit).length

theorem virtOffset_zero {w : ℕ} (prog : List (FlatInstr w)) : virtOffset prog 0 = 0 := rfl

theorem virtOffset_succ {w : ℕ} (prog : List (FlatInstr w)) {i : ℕ} (hi : i < prog.length) :
    virtOffset prog (i + 1) = virtOffset prog i + prog[i].virtWidth := by
  unfold virtOffset
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  simp

theorem askSiteBefore_succ {w : ℕ} (prog : List (FlatInstr w)) {i : ℕ} (hi : i < prog.length) :
    askSiteBefore prog (i + 1) =
      askSiteBefore prog i + if prog[i].isAskBit then 1 else 0 := by
  unfold askSiteBefore
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases h : prog[i].isAskBit <;> simp [h]

/-- Expand one instruction of `outer` for `emitVirtualRun`. -/
def expandVirtInstr {w1 w2 : ℕ} (eO : Fin w1 ↪ Fin w2)
    (outerStart outerLen bitHandlerPc : ℕ)
    (vLenReg outPosReg bitIdxReg retReg bitAnsReg : Fin w2)
    (offsetFn : ℕ → ℕ) (siteIdx : ℕ) : FlatInstr w1 → List (FlatInstr w2)
  | .setConst d v => [.setConst (eO d) v]
  | .copy d s => [.copy (eO d) (eO s)]
  | .loadLen d => [.copy (eO d) vLenReg]
  | .loadPos d => [.copy (eO d) outPosReg]
  | .arith op d l r => [.arith op (eO d) (eO l) (eO r)]
  | .askBit d idx =>
      [.copy bitIdxReg (eO idx),
       .setConst retReg siteIdx,
       .jump bitHandlerPc,
       .copy (eO d) bitAnsReg]
  | .branchZero c tgt => [.branchZero (eO c) (outerStart + offsetFn (min tgt outerLen))]
  | .jump tgt => [.jump (outerStart + offsetFn (min tgt outerLen))]

@[simp] theorem expandVirtInstr_length {w1 w2 : ℕ} (eO : Fin w1 ↪ Fin w2)
    (outerStart outerLen bitHandlerPc : ℕ)
    (vLenReg outPosReg bitIdxReg retReg bitAnsReg : Fin w2)
    (offsetFn : ℕ → ℕ) (siteIdx : ℕ) (instr : FlatInstr w1) :
    (expandVirtInstr eO outerStart outerLen bitHandlerPc vLenReg outPosReg
      bitIdxReg retReg bitAnsReg offsetFn siteIdx instr).length = instr.virtWidth := by
  cases instr <;> rfl

/-- Collect return target PCs (pointing to the `copy (eO d) bitAnsReg` instruction)
for all `askBit` sites in `prog`. -/
def virtReturnTargetsAux {w : ℕ} (outerStart : ℕ) :
    List (FlatInstr w) → ℕ → List ℕ
  | [], _ => []
  | instr :: rest, curOff =>
      let tail := virtReturnTargetsAux outerStart rest (curOff + instr.virtWidth)
      match instr with
      | .askBit _ _ => (outerStart + curOff + 3) :: tail
      | _ => tail

def virtExpandAux {w1 w2 : ℕ} (eO : Fin w1 ↪ Fin w2)
    (outerStart outerLen bitHandlerPc : ℕ)
    (vLenReg outPosReg bitIdxReg retReg bitAnsReg : Fin w2)
    (offsetFn : ℕ → ℕ) : List (FlatInstr w1) → ℕ → List (FlatInstr w2)
  | [], _ => []
  | instr :: rest, siteIdx =>
      expandVirtInstr eO outerStart outerLen bitHandlerPc vLenReg outPosReg
        bitIdxReg retReg bitAnsReg offsetFn siteIdx instr ++
      virtExpandAux eO outerStart outerLen bitHandlerPc vLenReg outPosReg
        bitIdxReg retReg bitAnsReg offsetFn rest
        (siteIdx + if instr.isAskBit then 1 else 0)

theorem virtExpandAux_length {w1 w2 : ℕ} (eO : Fin w1 ↪ Fin w2)
    (outerStart outerLen bitHandlerPc : ℕ)
    (vLenReg outPosReg bitIdxReg retReg bitAnsReg : Fin w2)
    (offsetFn : ℕ → ℕ) (xs : List (FlatInstr w1)) (siteIdx : ℕ) :
    (virtExpandAux eO outerStart outerLen bitHandlerPc vLenReg outPosReg
      bitIdxReg retReg bitAnsReg offsetFn xs siteIdx).length =
    (xs.map FlatInstr.virtWidth).sum := by
  induction xs generalizing siteIdx with
  | nil => rfl
  | cons x xs ih =>
    simp [virtExpandAux, ih]

theorem virtReturnTargetsAux_length {w : ℕ} (outerStart : ℕ) (xs : List (FlatInstr w)) (off : ℕ) :
    (virtReturnTargetsAux outerStart xs off).length = (xs.filter FlatInstr.isAskBit).length := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [virtReturnTargetsAux, FlatInstr.isAskBit, ih, List.filter_cons]

theorem virtReturnTargetsAux_get {w : ℕ} (outerStart : ℕ) (xs : List (FlatInstr w)) (off : ℕ)
    {i : ℕ} (hi : i < xs.length) (hask : xs[i].isAskBit = true) :
    ∃ hlt : askSiteBefore xs i < (virtReturnTargetsAux outerStart xs off).length,
      (virtReturnTargetsAux outerStart xs off)[askSiteBefore xs i]'hlt =
        outerStart + off + virtOffset xs i + 3 := by
  induction xs generalizing off i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases x with
      | askBit _ _ =>
        simp [virtReturnTargetsAux, askSiteBefore, virtOffset]
      | _ => simp [FlatInstr.isAskBit] at hask
    | succ i' =>
      have hi' : i' < xs.length := by simpa using hi
      have hask' : xs[i'].isAskBit = true := by simpa using hask
      cases hx : x with
      | askBit d idx =>
        obtain ⟨hlt', heq'⟩ := ih (off + (FlatInstr.askBit d idx).virtWidth) hi' hask'
        have hsite : askSiteBefore (.askBit d idx :: xs) (i' + 1) = askSiteBefore xs i' + 1 := by
          simp [askSiteBefore, List.filter_cons, FlatInstr.isAskBit]
        have hoff : virtOffset (.askBit d idx :: xs) (i' + 1) =
            (FlatInstr.askBit d idx).virtWidth + virtOffset xs i' := by
          simp [virtOffset]
        refine ⟨by rw [hsite]; simp only [virtReturnTargetsAux, List.length_cons]; exact Nat.succ_lt_succ hlt', ?_⟩
        simp only [virtReturnTargetsAux, hsite, List.getElem_cons_succ, heq', hoff]
        omega
      | _ =>
        obtain ⟨hlt', heq'⟩ := ih (off + x.virtWidth) hi' hask'
        have hnot : x.isAskBit = false := by simp [hx, FlatInstr.isAskBit]
        have hvr : virtReturnTargetsAux outerStart (x :: xs) off =
            virtReturnTargetsAux outerStart xs (off + x.virtWidth) := by
          cases hx <;> rfl
        have hsite : askSiteBefore (x :: xs) (i' + 1) = askSiteBefore xs i' := by
          simp [askSiteBefore, List.filter_cons, hnot]
        have hoff : virtOffset (x :: xs) (i' + 1) =
            x.virtWidth + virtOffset xs i' := by
          simp [virtOffset]
        rw [← hx, hvr]
        refine ⟨by rw [hsite]; exact hlt', ?_⟩
        simp only [hsite, hoff, heq']
        omega

theorem virtReturnTargetsAux_le {w : ℕ} (outerStart : ℕ) (xs : List (FlatInstr w)) (off : ℕ) :
    ∀ tgt ∈ virtReturnTargetsAux outerStart xs off,
      tgt ≤ outerStart + off + (xs.map FlatInstr.virtWidth).sum := by
  induction xs generalizing off with
  | nil => intro tgt h; simp [virtReturnTargetsAux] at h
  | cons x xs ih =>
    intro tgt h
    cases x with
    | askBit d idx =>
      simp only [virtReturnTargetsAux, List.mem_cons] at h
      rcases h with rfl | htail
      · simp [FlatInstr.virtWidth]; omega
      · have := ih (off + (FlatInstr.askBit d idx).virtWidth) tgt htail
        simp [FlatInstr.virtWidth] at this ⊢; omega
    | _ =>
      simp only [virtReturnTargetsAux] at h
      have := ih (off + FlatInstr.virtWidth _) tgt h
      simp [FlatInstr.virtWidth] at this ⊢; omega

theorem sliceAt_virtExpandAux {w1 w2 : ℕ} {big : List (FlatInstr w2)}
    (eO : Fin w1 ↪ Fin w2) (outerStart outerLen bitHandlerPc : ℕ)
    (vLenReg outPosReg bitIdxReg retReg bitAnsReg : Fin w2)
    (offsetFn : ℕ → ℕ) (xs : List (FlatInstr w1)) (base siteIdx : ℕ)
    (hslice : SliceAt big (virtExpandAux eO outerStart outerLen bitHandlerPc vLenReg outPosReg
      bitIdxReg retReg bitAnsReg offsetFn xs siteIdx) base)
    {i : ℕ} (hi : i < xs.length) :
    SliceAt big (expandVirtInstr eO outerStart outerLen bitHandlerPc vLenReg outPosReg
      bitIdxReg retReg bitAnsReg offsetFn (siteIdx + askSiteBefore xs i) xs[i])
      (base + virtOffset xs i) := by
  induction xs generalizing base siteIdx i with
  | nil => simp at hi
  | cons x xs ih =>
    have hhead := hslice.append_left
    have htail := hslice.append_right
    rw [expandVirtInstr_length] at htail
    cases i with
    | zero =>
      simpa [askSiteBefore, virtOffset] using hhead
    | succ i' =>
      have hi' : i' < xs.length := by simpa using hi
      have hrec := ih (base + x.virtWidth) (siteIdx + if x.isAskBit then 1 else 0) htail hi'
      have hoff : base + x.virtWidth + virtOffset xs i' = base + virtOffset (x :: xs) (i' + 1) := by
        simp [virtOffset]; omega
      have hsite : siteIdx + (if x.isAskBit then 1 else 0) + askSiteBefore xs i' =
          siteIdx + askSiteBefore (x :: xs) (i' + 1) := by
        simp only [askSiteBefore, List.take_succ_cons, List.filter_cons]
        cases x.isAskBit <;> simp <;> omega
      rw [hoff, hsite] at hrec
      simpa using hrec

theorem virtExpandAux_targets_le {w1 w2 : ℕ} (eO : Fin w1 ↪ Fin w2)
    (outerStart outerLen bitHandlerPc maxPc : ℕ)
    (vLenReg outPosReg bitIdxReg retReg bitAnsReg : Fin w2)
    (offsetFn : ℕ → ℕ) (xs : List (FlatInstr w1)) (siteIdx : ℕ)
    (hbh : bitHandlerPc ≤ maxPc)
    (hoff : ∀ k ≤ outerLen, outerStart + offsetFn k ≤ maxPc) :
    ∀ instr ∈ virtExpandAux eO outerStart outerLen bitHandlerPc vLenReg outPosReg
      bitIdxReg retReg bitAnsReg offsetFn xs siteIdx,
      match instr with
      | .branchZero _ tgt => tgt ≤ maxPc
      | .jump tgt => tgt ≤ maxPc
      | _ => True := by
  induction xs generalizing siteIdx with
  | nil => intro instr hmem; simp [virtExpandAux] at hmem
  | cons x xs ih =>
    intro instr hmem
    simp only [virtExpandAux, List.mem_append] at hmem
    rcases hmem with hx | hxs
    · cases x with
      | askBit _ _ =>
        simp only [expandVirtInstr, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> first | exact hbh | trivial
      | branchZero _ tgt =>
        simp only [expandVirtInstr, List.mem_singleton] at hx
        subst hx
        exact hoff _ (Nat.min_le_right _ _)
      | jump tgt =>
        simp only [expandVirtInstr, List.mem_singleton] at hx
        subst hx
        exact hoff _ (Nat.min_le_right _ _)
      | _ =>
        simp only [expandVirtInstr, List.mem_singleton] at hx
        subst hx; trivial
    · exact ih _ instr hxs

/-- Register bundle for `emitVirtualRun`. -/
structure VirtRegs (wO wB w : ℕ) where
  eO : Fin (wO + 1) ↪ Fin w
  eB : Fin (wB + 1) ↪ Fin w
  vLen : Fin w
  outPos : Fin w
  addrBase : Fin w
  bitIdx : Fin w
  bitPos : Fin w
  bitAns : Fin w
  retSite : Fin w
  tmp1 : Fin w
  tmp2 : Fin w
  disjOB : ∀ i j, eO i ≠ eB j
  vLen_O : vLen ∉ Set.range eO
  vLen_B : vLen ∉ Set.range eB
  outPos_O : outPos ∉ Set.range eO
  outPos_B : outPos ∉ Set.range eB
  addrBase_O : addrBase ∉ Set.range eO
  addrBase_B : addrBase ∉ Set.range eB
  bitIdx_O : bitIdx ∉ Set.range eO
  bitIdx_B : bitIdx ∉ Set.range eB
  bitPos_O : bitPos ∉ Set.range eO
  bitPos_B : bitPos ∉ Set.range eB
  bitAns_O : bitAns ∉ Set.range eO
  bitAns_B : bitAns ∉ Set.range eB
  retSite_O : retSite ∉ Set.range eO
  retSite_B : retSite ∉ Set.range eB
  tmp1_O : tmp1 ∉ Set.range eO
  tmp1_B : tmp1 ∉ Set.range eB
  tmp2_O : tmp2 ∉ Set.range eO
  tmp2_B : tmp2 ∉ Set.range eB
  scalars_nodup : [vLen, outPos, addrBase, bitIdx, bitPos, bitAns, retSite, tmp1, tmp2].Nodup

/-- Emit a unified virtual-tape evaluation of `outer` backed by `bitFSM`.
Reads `vLen`, `outPos`, and `addrBase` from `vr`; leaves final result in `vr.eO 0`
and preserves `vr.vLen`, `vr.outPos`, `vr.addrBase`, and all external registers. -/
def emitVirtualRun {w : ℕ} (outer bitFSM : FlatFSM) (vr : VirtRegs outer.words bitFSM.words w)
    (basePc : ℕ) : List (FlatInstr w) :=
  let outerStart := basePc + (outer.words + 1)
  let outerWidth := (outer.prog.map FlatInstr.virtWidth).sum
  let outerEnd := outerStart + outerWidth
  let bitHandlerPc := outerEnd + 1
  let inBoundsLen := 3 + (bitFSM.words + 1) + bitFSM.prog.length + 3
  let oobPc := bitHandlerPc + inBoundsLen
  let dispatchPc := oobPc + 1
  let retTargets := virtReturnTargetsAux outerStart outer.prog 0
  let donePc := dispatchPc + 3 * retTargets.length
  zeroBank vr.eO ++
  virtExpandAux vr.eO outerStart outer.prog.length bitHandlerPc vr.vLen vr.outPos
    vr.bitIdx vr.retSite vr.bitAns (virtOffset outer.prog) outer.prog 0 ++
  [.jump donePc] ++
  [.arith .less vr.tmp1 vr.bitIdx vr.vLen,
   .branchZero vr.tmp1 oobPc,
   .arith .add vr.bitPos vr.addrBase vr.bitIdx] ++
  zeroBank vr.eB ++
  inlineSub bitFSM vr.eB (bitHandlerPc + 3 + (bitFSM.words + 1)) none (some vr.bitPos) ++
  [.setConst vr.tmp2 2,
   .arith .mod vr.bitAns (vr.eB 0) vr.tmp2,
   .jump dispatchPc,
   .setConst vr.bitAns 0] ++
  returnDispatch vr.retSite vr.tmp1 retTargets

theorem emitVirtualRun_length {w : ℕ} (outer bitFSM : FlatFSM)
    (vr : VirtRegs outer.words bitFSM.words w) (basePc : ℕ) :
    (emitVirtualRun outer bitFSM vr basePc).length =
      (outer.words + 1) + (outer.prog.map FlatInstr.virtWidth).sum + 1 +
      (3 + (bitFSM.words + 1) + bitFSM.prog.length + 3) + 1 +
      3 * (outer.prog.filter FlatInstr.isAskBit).length := by
  simp only [emitVirtualRun, List.length_append, zeroBank_length, virtExpandAux_length,
    inlineSub_length, returnDispatch_length, virtReturnTargetsAux_length, List.length_cons,
    List.length_nil]
  omega

theorem emitVirtualRun_targets_le {w : ℕ} (outer bitFSM : FlatFSM)
    (vr : VirtRegs outer.words bitFSM.words w) (basePc : ℕ) :
    ∀ instr ∈ emitVirtualRun outer bitFSM vr basePc,
      match instr with
      | .branchZero _ tgt => tgt ≤ basePc + (emitVirtualRun outer bitFSM vr basePc).length
      | .jump tgt => tgt ≤ basePc + (emitVirtualRun outer bitFSM vr basePc).length
      | _ => True := by
  intro instr hmem
  set maxPc := basePc + (emitVirtualRun outer bitFSM vr basePc).length
  have hlen := emitVirtualRun_length outer bitFSM vr basePc
  have hmax : maxPc = basePc + ((outer.words + 1) + (outer.prog.map FlatInstr.virtWidth).sum + 1 +
      (3 + (bitFSM.words + 1) + bitFSM.prog.length + 3) + 1 +
      3 * (outer.prog.filter FlatInstr.isAskBit).length) := by
    rw [← hlen]
  simp only [emitVirtualRun, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ((((((hzO | hexp) | rfl) | (rfl | rfl | rfl)) | hzB) | hsubB) |
    (rfl | rfl | rfl | rfl)) | hdisp
  · -- zeroBank O
    have : ∀ rs : List (Fin w), ∀ x ∈ zeroRegList rs,
        match x with | .branchZero _ _ => False | .jump _ => False | _ => True := by
      intro rs; induction rs with
      | nil => intro _ h; simp [zeroRegList] at h
      | cons _ _ ih =>
        intro x hx; simp [zeroRegList] at hx
        rcases hx with rfl | hx'
        · trivial
        · exact ih x hx'
    have h := this _ instr hzO
    cases instr <;> first | exact h | trivial
  · -- virtExpandAux
    apply virtExpandAux_targets_le vr.eO _ _ _ maxPc _ _ _ _ _ _ _ _ _ _ instr hexp
    · omega
    · intro k hk
      have htake : virtOffset outer.prog k ≤ (outer.prog.map FlatInstr.virtWidth).sum := by
        unfold virtOffset
        have hdrop := List.take_append_drop k outer.prog
        have hsum : ((outer.prog.take k).map FlatInstr.virtWidth).sum +
            ((outer.prog.drop k).map FlatInstr.virtWidth).sum =
            (outer.prog.map FlatInstr.virtWidth).sum := by
          rw [← List.sum_append, ← List.map_append, hdrop]
        omega
      omega
  · -- jump donePc
    simp only [virtReturnTargetsAux_length]; omega
  · trivial
  · omega
  · trivial
  · -- zeroBank B
    have : ∀ rs : List (Fin w), ∀ x ∈ zeroRegList rs,
        match x with | .branchZero _ _ => False | .jump _ => False | _ => True := by
      intro rs; induction rs with
      | nil => intro _ h; simp [zeroRegList] at h
      | cons _ _ ih =>
        intro x hx; simp [zeroRegList] at hx
        rcases hx with rfl | hx'
        · trivial
        · exact ih x hx'
    have h := this _ instr hzB
    cases instr <;> first | exact h | trivial
  · -- inlineSub B
    have ht := inlineSub_targets_le bitFSM vr.eB _ none (some vr.bitPos) instr hsubB
    cases instr <;> first | omega | exact ht | trivial
  · trivial
  · trivial
  · omega
  · trivial
  · -- returnDispatch
    apply returnDispatch_targets_le vr.retSite vr.tmp1 _ maxPc _ instr hdisp
    intro tgt htgt
    have := virtReturnTargetsAux_le (basePc + (outer.words + 1)) outer.prog 0 tgt htgt
    omega

/-- Correctness and step/word bounds for `emitVirtualRun`. -/
theorem emitVirtualRun_runs {w : ℕ} {prog : List (FlatInstr w)}
    {outer bitFSM : FlatFSM} (hvO : outer.ValidTargets) (hvB : bitFSM.ValidTargets)
    (vr : VirtRegs outer.words bitFSM.words w) (basePc : ℕ)
    (hslice : SliceAt prog (emitVirtualRun outer bitFSM vr basePc) basePc)
    {t : Input} {pos bound outerSteps bitMaxSteps : ℕ}
    {regs : Fin w → ℕ} {outerEndRegs : Fin (outer.words + 1) → ℕ}
    (hb : ∀ r, regs r < bound)
    (hbound_const : max 2 (outer.prog.length + 1) < bound)
    (hbound_addr : regs vr.addrBase + regs vr.vLen < bound)
    {bitFn : ℕ → ℕ}
    (hbitSpec : ∀ idx < regs vr.vLen,
      ∃ sb ≤ bitMaxSteps, ∃ bEnd,
        bitFSM.RunsTo t.length t.read (regs vr.addrBase + idx) bound sb (fun _ => 0) bEnd ∧
        bEnd 0 = bitFn idx)
    (houter : outer.RunsTo (regs vr.vLen) (fun j => if j < regs vr.vLen then (bitFn j).testBit 0 else false)
      (regs vr.outPos) bound outerSteps (fun _ => 0) outerEndRegs) :
    ∃ totalSteps ≤ (outer.words + 2) +
        outerSteps * (bitFSM.words + 3 * outer.prog.length + 12 + bitMaxSteps),
    ∃ regs1,
      RunsProg prog t.length t.read pos bound basePc
        (basePc + (emitVirtualRun outer bitFSM vr basePc).length) totalSteps regs regs1 ∧
      regs1 ∘ vr.eO = outerEndRegs ∧
      regs1 vr.vLen = regs vr.vLen ∧
      regs1 vr.outPos = regs vr.outPos ∧
      regs1 vr.addrBase = regs vr.addrBase ∧
      (∀ r, r ∉ Set.range vr.eO → r ∉ Set.range vr.eB →
        r ∉ [vr.bitIdx, vr.bitPos, vr.bitAns, vr.retSite, vr.tmp1, vr.tmp2] →
        regs1 r = regs r) := by
  -- Extract pairwise distinctness of scalar registers from `vr.scalars_nodup`
  have hnd := vr.scalars_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hvl_op, hvl_ab, hvl_bi, hvl_bp, hvl_ba, hvl_rs, hvl_t1, hvl_t2⟩,
    ⟨hop_ab, hop_bi, hop_bp, hop_ba, hop_rs, hop_t1, hop_t2⟩,
    ⟨hab_bi, hab_bp, hab_ba, hab_rs, hab_t1, hab_t2⟩,
    ⟨hbi_bp, hbi_ba, hbi_rs, hbi_t1, hbi_t2⟩,
    ⟨hbp_ba, hbp_rs, hbp_t1, hbp_t2⟩,
    ⟨hba_rs, hba_t1, hba_t2⟩,
    ⟨hrs_t1, hrs_t2⟩,
    ⟨ht1_t2, _⟩⟩ := hnd
  let vLen := regs vr.vLen
  let outPos := regs vr.outPos
  let addrBase := regs vr.addrBase
  let vBit : ℕ → Bool := fun j => if j < vLen then (bitFn j).testBit 0 else false
  let outerStart := basePc + (outer.words + 1)
  let outerWidth := (outer.prog.map FlatInstr.virtWidth).sum
  let outerEnd := outerStart + outerWidth
  let bitHandlerPc := outerEnd + 1
  let inBoundsLen := 3 + (bitFSM.words + 1) + bitFSM.prog.length + 3
  let oobPc := bitHandlerPc + inBoundsLen
  let dispatchPc := oobPc + 1
  let retTargets := virtReturnTargetsAux outerStart outer.prog 0
  let donePc := dispatchPc + 3 * retTargets.length
  have hbound_pos : 0 < bound :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) ((le_max_left 2 _).trans hbound_const.le)
  have h1_lt : 1 < bound :=
    Nat.lt_of_lt_of_le (by decide : 1 < 2) ((le_max_left 2 _).trans hbound_const.le)
  have h2_lt : 2 < bound := (le_max_left 2 _).trans_lt hbound_const
  -- Slice extraction
  unfold emitVirtualRun at hslice
  have hs_pre1 := hslice.append_left
  have hs_disp := hslice.append_right
  have hs_pre2 := hs_pre1.append_left
  have hs_bitTail := hs_pre1.append_right
  have hs_pre3 := hs_pre2.append_left
  have hs_subB := hs_pre2.append_right
  have hs_pre4 := hs_pre3.append_left
  have hs_zB := hs_pre3.append_right
  have hs_pre5 := hs_pre4.append_left
  have hs_bhHead := hs_pre4.append_right
  have hs_pre6 := hs_pre5.append_left
  have hs_jmpDone := hs_pre5.append_right
  have hs_zO := hs_pre6.append_left
  have hs_exp := hs_pre6.append_right
  -- Step 0: Zero outer registers
  obtain ⟨rInit, hrunInit, hInitZero, hInitPres⟩ := zeroBank_runs (len := t.length) (bit := t.read)
    (pos := pos) hbound_pos vr.eO hs_zO hb
  have hrInit_bd : ∀ r, rInit r < bound := fun r => by
    have := hrunInit.2 (outer.words + 1) (le_refl _) r
    simpa [hrunInit.1] using this
  have hrInit_eO : rInit ∘ vr.eO = (fun _ => 0) := funext hInitZero
  have hrInit_keep : ∀ r, r ∉ Set.range vr.eO → rInit r = regs r := hInitPres
  -- Normalize slice base PCs
  have hs_exp' : SliceAt prog (virtExpandAux vr.eO outerStart outer.prog.length bitHandlerPc
      vr.vLen vr.outPos vr.bitIdx vr.retSite vr.bitAns (virtOffset outer.prog) outer.prog 0)
      outerStart :=
    hs_exp.cast_base (by simp only [outerStart, zeroBank_length])
  have hs_jmpDone' : prog[outerEnd]? = some (.jump donePc) :=
    (hs_jmpDone.cast_base (by
      simp only [outerEnd, outerStart, outerWidth, List.length_append, zeroBank_length,
        virtExpandAux_length]; omega)).single
  have hs_bhHead' : SliceAt prog [.arith .less vr.tmp1 vr.bitIdx vr.vLen,
      .branchZero vr.tmp1 oobPc, .arith .add vr.bitPos vr.addrBase vr.bitIdx] bitHandlerPc :=
    hs_bhHead.cast_base (by
      simp only [bitHandlerPc, outerEnd, outerStart, outerWidth, List.length_append,
        List.length_singleton, zeroBank_length, virtExpandAux_length]; omega)
  have hs_zB' : SliceAt prog (zeroBank vr.eB) (bitHandlerPc + 3) :=
    hs_zB.cast_base (by
      simp only [bitHandlerPc, outerEnd, outerStart, outerWidth, List.length_append,
        List.length_cons, List.length_nil, zeroBank_length, virtExpandAux_length]; omega)
  have hs_subB' : SliceAt prog (inlineSub bitFSM vr.eB (bitHandlerPc + 3 + (bitFSM.words + 1))
      none (some vr.bitPos)) (bitHandlerPc + 3 + (bitFSM.words + 1)) :=
    hs_subB.cast_base (by
      simp only [bitHandlerPc, outerEnd, outerStart, outerWidth, List.length_append,
        List.length_cons, List.length_nil, zeroBank_length, virtExpandAux_length]; omega)
  have hs_bitTail' : SliceAt prog [.setConst vr.tmp2 2,
      .arith .mod vr.bitAns (vr.eB 0) vr.tmp2, .jump dispatchPc, .setConst vr.bitAns 0]
      (bitHandlerPc + 3 + (bitFSM.words + 1) + bitFSM.prog.length) :=
    hs_bitTail.cast_base (by
      simp only [bitHandlerPc, outerEnd, outerStart, outerWidth, List.length_append,
        List.length_cons, List.length_nil, zeroBank_length, virtExpandAux_length,
        inlineSub_length]; omega)
  have hs_disp' : SliceAt prog (returnDispatch vr.retSite vr.tmp1 retTargets) dispatchPc :=
    hs_disp.cast_base (by
      simp only [dispatchPc, oobPc, inBoundsLen, bitHandlerPc, outerEnd, outerStart, outerWidth,
        List.length_append, List.length_cons, List.length_nil, zeroBank_length,
        virtExpandAux_length, inlineSub_length]; omega)
  clear hs_pre1 hs_pre2 hs_pre3 hs_pre4 hs_pre5 hs_jmpDone
    hs_bhHead hs_zB hs_subB hs_bitTail hs_disp
  -- Induct on k ≤ outerSteps: host tracks outer state
  let perStep := bitFSM.words + 3 * outer.prog.length + 12 + bitMaxSteps
  have htrack : ∀ k ≤ outerSteps,
      let oSt := (outer.step vLen vBit outPos)^[k] (0, fun _ => 0)
      ∃ s ≤ k * perStep, ∃ hRegs,
        RunsProg prog t.length t.read pos bound outerStart
          (outerStart + virtOffset outer.prog oSt.1) s rInit hRegs ∧
        hRegs ∘ vr.eO = oSt.2 ∧
        hRegs vr.vLen = vLen ∧
        hRegs vr.outPos = outPos ∧
        hRegs vr.addrBase = addrBase ∧
        (∀ r, r ∉ Set.range vr.eO → r ∉ Set.range vr.eB →
          r ∉ [vr.bitIdx, vr.bitPos, vr.bitAns, vr.retSite, vr.tmp1, vr.tmp2] →
          hRegs r = regs r) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨0, Nat.zero_le _, rInit, RunsProg.refl hrInit_bd, hrInit_eO,
        hrInit_keep vr.vLen vr.vLen_O, hrInit_keep vr.outPos vr.outPos_O,
        hrInit_keep vr.addrBase vr.addrBase_O, fun r hrO _ _ => hrInit_keep r hrO⟩
    | succ k ih =>
      obtain ⟨sk, hsk, hR, hrunK, hcompK, hvlK, hopK, habK, hkeepK⟩ :=
        ih (Nat.le_of_succ_le hk)
      set oSt := (outer.step vLen vBit outPos)^[k] (0, fun _ => 0)
      have hbK : ∀ r, hR r < bound := fun r => by
        have := hrunK.2 sk (le_refl _) r
        simpa [hrunK.1] using this
      have hlt : oSt.1 < outer.prog.length := houter.2 k hk
      have ho_get : outer.prog[oSt.1]? = some outer.prog[oSt.1] := List.getElem?_eq_getElem hlt
      have ho_step : (outer.step vLen vBit outPos)^[k + 1] (0, fun _ => 0) =
          outer.prog[oSt.1].exec vLen vBit outPos oSt.1 oSt.2 := by
        rw [Function.iterate_succ_apply']
        change FlatProg.step outer.prog vLen vBit outPos oSt = _
        simp [FlatProg.step, ho_get]
      have ho_bd : ∀ i : Fin (outer.words + 1),
          (outer.prog[oSt.1].exec vLen vBit outPos oSt.1 oSt.2).2 i < bound := by
        intro i
        have := houter.1.2 (k + 1) hk i
        change ((outer.step vLen vBit outPos)^[k + 1] (0, fun _ => 0)).2 i < bound at this
        rwa [ho_step] at this
      have hvi := hvO outer.prog[oSt.1] (List.getElem_mem hlt)
      have hslice_i := sliceAt_virtExpandAux vr.eO outerStart outer.prog.length bitHandlerPc
        vr.vLen vr.outPos vr.bitIdx vr.retSite vr.bitAns (virtOffset outer.prog)
        outer.prog outerStart 0 hs_exp' hlt
      simp only [Nat.zero_add] at hslice_i
      have hupd_step : ∀ (d : Fin (outer.words + 1)) (v : ℕ), v < bound →
          (Function.update hR (vr.eO d) v) ∘ vr.eO = Function.update oSt.2 d v ∧
          Function.update hR (vr.eO d) v vr.vLen = vLen ∧
          Function.update hR (vr.eO d) v vr.outPos = outPos ∧
          Function.update hR (vr.eO d) v vr.addrBase = addrBase ∧
          (∀ r, r ∉ Set.range vr.eO → r ∉ Set.range vr.eB →
            r ∉ [vr.bitIdx, vr.bitPos, vr.bitAns, vr.retSite, vr.tmp1, vr.tmp2] →
            Function.update hR (vr.eO d) v r = regs r) := by
        intro d v _
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · funext j
          by_cases hj : j = d
          · subst hj; simp
          · have hne : vr.eO j ≠ vr.eO d := fun h => hj (vr.eO.injective h)
            simp [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hne,
              ← congrFun hcompK j]
        · rw [Function.update_of_ne (fun h => vr.vLen_O ⟨d, h.symm⟩)]; exact hvlK
        · rw [Function.update_of_ne (fun h => vr.outPos_O ⟨d, h.symm⟩)]; exact hopK
        · rw [Function.update_of_ne (fun h => vr.addrBase_O ⟨d, h.symm⟩)]; exact habK
        · intro r hrO hrB hrS
          rw [Function.update_of_ne (fun h => hrO ⟨d, h.symm⟩)]
          exact hkeepK r hrO hrB hrS
      rw [ho_step]
      cases hinstr : outer.prog[oSt.1] with
      | setConst d v =>
        rw [hinstr] at hslice_i
        have hget : prog[outerStart + virtOffset outer.prog oSt.1]? = some (.setConst (vr.eO d) v) :=
          hslice_i.single
        have hv' : v < bound := by simpa [hinstr, FlatInstr.exec] using ho_bd d
        have hs1 : RunsProg prog t.length t.read pos bound
            (outerStart + virtOffset outer.prog oSt.1)
            (outerStart + virtOffset outer.prog oSt.1 + 1) 1 hR (Function.update hR (vr.eO d) v) :=
          RunsProg.single hget hbK (update_lt_bound hbK hv')
        have hoff : outerStart + virtOffset outer.prog oSt.1 + 1 =
            outerStart + virtOffset outer.prog (oSt.1 + 1) := by
          rw [virtOffset_succ outer.prog hlt, hinstr]; simp [FlatInstr.virtWidth]; omega
        rw [hoff] at hs1
        obtain ⟨hc, hvl, hop, hab, hkp⟩ := hupd_step d v hv'
        refine ⟨sk + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, _, hrunK.trans hs1,
          hc, hvl, hop, hab, hkp⟩
      | copy d s =>
        rw [hinstr] at hslice_i
        have hget : prog[outerStart + virtOffset outer.prog oSt.1]? =
            some (.copy (vr.eO d) (vr.eO s)) := hslice_i.single
        have hs_eq : hR (vr.eO s) = oSt.2 s := congrFun hcompK s
        have hv' : oSt.2 s < bound := by simpa [hinstr, FlatInstr.exec] using ho_bd d
        have hs1 : RunsProg prog t.length t.read pos bound
            (outerStart + virtOffset outer.prog oSt.1)
            (outerStart + virtOffset outer.prog oSt.1 + 1) 1 hR (Function.update hR (vr.eO d) (oSt.2 s)) := by
          simpa [FlatInstr.exec, hs_eq] using RunsProg.single hget hbK (by
            simpa [FlatInstr.exec, hs_eq] using update_lt_bound hbK hv')
        have hoff : outerStart + virtOffset outer.prog oSt.1 + 1 =
            outerStart + virtOffset outer.prog (oSt.1 + 1) := by
          rw [virtOffset_succ outer.prog hlt, hinstr]; simp [FlatInstr.virtWidth]; omega
        rw [hoff] at hs1
        obtain ⟨hc, hvl, hop, hab, hkp⟩ := hupd_step d (oSt.2 s) hv'
        refine ⟨sk + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, _, hrunK.trans hs1,
          hc, hvl, hop, hab, hkp⟩
      | loadLen d =>
        rw [hinstr] at hslice_i
        have hget : prog[outerStart + virtOffset outer.prog oSt.1]? =
            some (.copy (vr.eO d) vr.vLen) := hslice_i.single
        have hv' : vLen < bound := by simpa [hinstr, FlatInstr.exec] using ho_bd d
        have hs1 : RunsProg prog t.length t.read pos bound
            (outerStart + virtOffset outer.prog oSt.1)
            (outerStart + virtOffset outer.prog oSt.1 + 1) 1 hR (Function.update hR (vr.eO d) vLen) := by
          simpa [FlatInstr.exec, hvlK] using RunsProg.single hget hbK (by
            simpa [FlatInstr.exec, hvlK] using update_lt_bound hbK hv')
        have hoff : outerStart + virtOffset outer.prog oSt.1 + 1 =
            outerStart + virtOffset outer.prog (oSt.1 + 1) := by
          rw [virtOffset_succ outer.prog hlt, hinstr]; simp [FlatInstr.virtWidth]; omega
        rw [hoff] at hs1
        obtain ⟨hc, hvl, hop, hab, hkp⟩ := hupd_step d vLen hv'
        refine ⟨sk + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, _, hrunK.trans hs1,
          hc, hvl, hop, hab, hkp⟩
      | loadPos d =>
        rw [hinstr] at hslice_i
        have hget : prog[outerStart + virtOffset outer.prog oSt.1]? =
            some (.copy (vr.eO d) vr.outPos) := hslice_i.single
        have hv' : outPos < bound := by simpa [hinstr, FlatInstr.exec] using ho_bd d
        have hs1 : RunsProg prog t.length t.read pos bound
            (outerStart + virtOffset outer.prog oSt.1)
            (outerStart + virtOffset outer.prog oSt.1 + 1) 1 hR (Function.update hR (vr.eO d) outPos) := by
          simpa [FlatInstr.exec, hopK] using RunsProg.single hget hbK (by
            simpa [FlatInstr.exec, hopK] using update_lt_bound hbK hv')
        have hoff : outerStart + virtOffset outer.prog oSt.1 + 1 =
            outerStart + virtOffset outer.prog (oSt.1 + 1) := by
          rw [virtOffset_succ outer.prog hlt, hinstr]; simp [FlatInstr.virtWidth]; omega
        rw [hoff] at hs1
        obtain ⟨hc, hvl, hop, hab, hkp⟩ := hupd_step d outPos hv'
        refine ⟨sk + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, _, hrunK.trans hs1,
          hc, hvl, hop, hab, hkp⟩
      | arith op d l r =>
        rw [hinstr] at hslice_i
        have hget : prog[outerStart + virtOffset outer.prog oSt.1]? =
            some (.arith op (vr.eO d) (vr.eO l) (vr.eO r)) := hslice_i.single
        have hl_eq : hR (vr.eO l) = oSt.2 l := congrFun hcompK l
        have hr_eq : hR (vr.eO r) = oSt.2 r := congrFun hcompK r
        have hv' : op.eval (oSt.2 l) (oSt.2 r) < bound := by
          simpa [hinstr, FlatInstr.exec] using ho_bd d
        have hs1 : RunsProg prog t.length t.read pos bound
            (outerStart + virtOffset outer.prog oSt.1)
            (outerStart + virtOffset outer.prog oSt.1 + 1) 1 hR
            (Function.update hR (vr.eO d) (op.eval (oSt.2 l) (oSt.2 r))) := by
          simpa [FlatInstr.exec, hl_eq, hr_eq] using RunsProg.single hget hbK (by
            simpa [FlatInstr.exec, hl_eq, hr_eq] using update_lt_bound hbK hv')
        have hoff : outerStart + virtOffset outer.prog oSt.1 + 1 =
            outerStart + virtOffset outer.prog (oSt.1 + 1) := by
          rw [virtOffset_succ outer.prog hlt, hinstr]; simp [FlatInstr.virtWidth]; omega
        rw [hoff] at hs1
        obtain ⟨hc, hvl, hop, hab, hkp⟩ := hupd_step d (op.eval (oSt.2 l) (oSt.2 r)) hv'
        refine ⟨sk + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, _, hrunK.trans hs1,
          hc, hvl, hop, hab, hkp⟩
      | branchZero c tgt =>
        rw [hinstr] at hslice_i
        have hget : prog[outerStart + virtOffset outer.prog oSt.1]? =
            some (.branchZero (vr.eO c)
              (outerStart + virtOffset outer.prog (min tgt outer.prog.length))) := hslice_i.single
        have hc_eq : hR (vr.eO c) = oSt.2 c := congrFun hcompK c
        have htgt_le : tgt ≤ outer.prog.length := by simpa [hinstr] using hvi
        have hmin : min tgt outer.prog.length = tgt := Nat.min_eq_left htgt_le
        have hs1 := RunsProg.single (len := t.length) (bit := t.read) (pos := pos) hget hbK hbK
        have hoff : (FlatInstr.exec t.length t.read pos
            (outerStart + virtOffset outer.prog oSt.1) hR
            (.branchZero (vr.eO c)
              (outerStart + virtOffset outer.prog (min tgt outer.prog.length)))).1 =
            outerStart + virtOffset outer.prog (if oSt.2 c = 0 then tgt else oSt.1 + 1) := by
          simp only [FlatInstr.exec, hc_eq, hmin]
          split
          · rfl
          · rw [virtOffset_succ outer.prog hlt, hinstr]; simp [FlatInstr.virtWidth]; omega
        rw [hoff] at hs1
        refine ⟨sk + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, hR, hrunK.trans hs1,
          hcompK, hvlK, hopK, habK, hkeepK⟩
      | jump tgt =>
        rw [hinstr] at hslice_i
        have hget : prog[outerStart + virtOffset outer.prog oSt.1]? =
            some (.jump (outerStart + virtOffset outer.prog (min tgt outer.prog.length))) :=
          hslice_i.single
        have htgt_le : tgt ≤ outer.prog.length := by simpa [hinstr] using hvi
        have hmin : min tgt outer.prog.length = tgt := Nat.min_eq_left htgt_le
        have hs1 := RunsProg.single (len := t.length) (bit := t.read) (pos := pos) hget hbK hbK
        rw [hmin] at hs1
        refine ⟨sk + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, hR, hrunK.trans hs1,
          hcompK, hvlK, hopK, habK, hkeepK⟩
      | askBit d idx =>
        -- Full askBit call through bitHandler -> bitFSM (if in bounds) -> returnDispatch -> copy
        let pcI := outerStart + virtOffset outer.prog oSt.1
        let site := askSiteBefore outer.prog oSt.1
        have hsite_lt_len : site < outer.prog.length :=
          (List.length_filter_le _ _).trans_lt ((List.length_take_le _ _).trans_lt hlt)
        have hsite_lt_b : site < bound :=
          (Nat.lt_succ_of_lt hsite_lt_len).trans ((le_max_right 2 _).trans_lt hbound_const)
        rw [hinstr] at hslice_i
        have hslice_ask : SliceAt prog
            [.copy vr.bitIdx (vr.eO idx), .setConst vr.retSite site,
             .jump bitHandlerPc, .copy (vr.eO d) vr.bitAns] pcI := hslice_i
        have ha0 : prog[pcI]? = some (.copy vr.bitIdx (vr.eO idx)) := hslice_ask.cons_head
        have ha1 : prog[pcI + 1]? = some (.setConst vr.retSite site) :=
          hslice_ask.cons_tail.cons_head
        have ha2 : prog[pcI + 2]? = some (.jump bitHandlerPc) :=
          hslice_ask.cons_tail.cons_tail.cons_head
        have ha3 : prog[pcI + 3]? = some (.copy (vr.eO d) vr.bitAns) :=
          hslice_ask.cons_tail.cons_tail.cons_tail.cons_head
        have hidx_eq : hR (vr.eO idx) = oSt.2 idx := congrFun hcompK idx
        let rA1 := Function.update hR vr.bitIdx (oSt.2 idx)
        let rA2 := Function.update rA1 vr.retSite site
        have hbA1 : ∀ r, rA1 r < bound := update_lt_bound hbK (by rw [← hidx_eq]; exact hbK _)
        have hbA2 : ∀ r, rA2 r < bound := update_lt_bound hbA1 hsite_lt_b
        have hsA0 : RunsProg prog t.length t.read pos bound pcI (pcI + 1) 1 hR rA1 := by
          simpa [FlatInstr.exec, hidx_eq, rA1] using
            RunsProg.single ha0 hbK (by simpa [FlatInstr.exec, hidx_eq] using hbA1)
        have hsA1 : RunsProg prog t.length t.read pos bound (pcI + 1) (pcI + 2) 1 rA1 rA2 :=
          RunsProg.single ha1 hbA1 hbA2
        have hsA2 : RunsProg prog t.length t.read pos bound (pcI + 2) bitHandlerPc 1 rA2 rA2 :=
          RunsProg.single ha2 hbA2 hbA2
        have htoBH := (hsA0.trans hsA1).trans hsA2
        -- Check bitIdx < vLen at bitHandlerPc
        have hbh0 : prog[bitHandlerPc]? = some (.arith .less vr.tmp1 vr.bitIdx vr.vLen) :=
          hs_bhHead'.cons_head
        have hbh1 : prog[bitHandlerPc + 1]? = some (.branchZero vr.tmp1 oobPc) :=
          hs_bhHead'.cons_tail.cons_head
        have hbh2 : prog[bitHandlerPc + 2]? = some (.arith .add vr.bitPos vr.addrBase vr.bitIdx) :=
          hs_bhHead'.cons_tail.cons_tail.cons_head
        have hrA2_bi : rA2 vr.bitIdx = oSt.2 idx := by
          simp [rA2, rA1, Function.update_of_ne hbi_rs]
        have hrA2_vl : rA2 vr.vLen = vLen := by
          simp [rA2, rA1, Function.update_of_ne hvl_rs, Function.update_of_ne hvl_bi, hvlK]
        have hrA2_ab : rA2 vr.addrBase = addrBase := by
          simp [rA2, rA1, Function.update_of_ne hab_rs, Function.update_of_ne hab_bi, habK]
        have hrA2_rs : rA2 vr.retSite = site := by simp [rA2]
        have hlt_val : Arith.less.eval (oSt.2 idx) vLen = if oSt.2 idx < vLen then 1 else 0 := rfl
        have hcmp_lt : Arith.less.eval (oSt.2 idx) vLen < bound := by
          rw [hlt_val]; split <;> omega
        let rA3 := Function.update rA2 vr.tmp1 (Arith.less.eval (oSt.2 idx) vLen)
        have hbA3 : ∀ r, rA3 r < bound := update_lt_bound hbA2 hcmp_lt
        have hsBH0 : RunsProg prog t.length t.read pos bound bitHandlerPc (bitHandlerPc + 1) 1
            rA2 rA3 := by
          simpa [FlatInstr.exec, hrA2_bi, hrA2_vl, rA3] using
            RunsProg.single hbh0 hbA2 (by simpa [FlatInstr.exec, hrA2_bi, hrA2_vl] using hbA3)
        -- Now branch on oSt.2 idx < vLen vs not
        have htoDisp : ∃ sBH ≤ bitFSM.words + 8 + bitMaxSteps, ∃ rDisp,
            RunsProg prog t.length t.read pos bound (bitHandlerPc + 1) dispatchPc sBH rA3 rDisp ∧
            rDisp vr.bitAns = (vBit (oSt.2 idx)).toNat ∧
            rDisp vr.retSite = site ∧
            (∀ r, r ∉ Set.range vr.eB →
              r ∉ [vr.bitPos, vr.bitAns, vr.tmp2] → rDisp r = rA3 r) := by
          by_cases hin : oSt.2 idx < vLen
          · -- In bounds!
            have ht1_val : rA3 vr.tmp1 = 1 := by simp [rA3, hlt_val, hin]
            have hsBH1 : RunsProg prog t.length t.read pos bound (bitHandlerPc + 1)
                (bitHandlerPc + 2) 1 rA3 rA3 := by
              simpa [FlatInstr.exec, ht1_val] using RunsProg.single hbh1 hbA3 hbA3
            have hrA3_ab : rA3 vr.addrBase = addrBase := by
              simp [rA3, Function.update_of_ne hab_t1, hrA2_ab]
            have hrA3_bi : rA3 vr.bitIdx = oSt.2 idx := by
              simp [rA3, Function.update_of_ne hbi_t1, hrA2_bi]
            have hbp_lt : addrBase + oSt.2 idx < bound := by
              have : addrBase + oSt.2 idx < addrBase + vLen := Nat.add_lt_add_left hin _
              omega
            let rA4 := Function.update rA3 vr.bitPos (addrBase + oSt.2 idx)
            have hbA4 : ∀ r, rA4 r < bound := update_lt_bound hbA3 hbp_lt
            have hsBH2 : RunsProg prog t.length t.read pos bound (bitHandlerPc + 2)
                (bitHandlerPc + 3) 1 rA3 rA4 := by
              simpa [FlatInstr.exec, Arith.eval, hrA3_ab, hrA3_bi, rA4] using
                RunsProg.single hbh2 hbA3 (by
                  simpa [FlatInstr.exec, Arith.eval, hrA3_ab, hrA3_bi] using hbA4)
            -- Zero B registers
            obtain ⟨rA5, hsZB, hrA5_zero, hrA5_pres⟩ := zeroBank_runs (len := t.length)
              (bit := t.read) (pos := pos) hbound_pos vr.eB hs_zB' hbA4
            have hbA5 : ∀ r, rA5 r < bound := fun r => by
              have := hsZB.2 (bitFSM.words + 1) (le_refl _) r
              rw [hsZB.1] at this; exact this
            have hrA5_eB : rA5 ∘ vr.eB = (fun _ => 0) := funext hrA5_zero
            have hrA5_bp : rA5 vr.bitPos = addrBase + oSt.2 idx := by
              rw [hrA5_pres vr.bitPos vr.bitPos_B]; simp [rA4]
            -- Run bitFSM
            obtain ⟨sb, hsb, bEnd, hbitRun, hbitAns⟩ := hbitSpec (oSt.2 idx) hin
            have hbitRun' : bitFSM.RunsTo
                ((none : Option (Fin w)).elim t.length rA5) t.read
                ((some vr.bitPos).elim pos rA5) bound sb (rA5 ∘ vr.eB) bEnd := by
              simpa [hrA5_eB, hrA5_bp] using hbitRun
            obtain ⟨rA6, hsSubB, hrA6_eB, hrA6_pres⟩ := inlineSub_runs hvB vr.eB
              (bitHandlerPc + 3 + (bitFSM.words + 1)) none (some vr.bitPos)
              (by simp) (by intro pr h; cases h; exact vr.bitPos_B) hs_subB' hbA5 hbitRun'
            have hbA6 : ∀ r, rA6 r < bound := fun r => by
              have := hsSubB.2 sb (le_refl _) r
              rw [hsSubB.1] at this; exact this
            have hrA6_b0 : rA6 (vr.eB 0) = bitFn (oSt.2 idx) := by
              have := congrFun hrA6_eB 0; simpa [hbitAns] using this
            -- Tail: setConst tmp2 2, mod bitAns (eB 0) tmp2, jump dispatchPc
            let pT := bitHandlerPc + 3 + (bitFSM.words + 1) + bitFSM.prog.length
            have ht0 : prog[pT]? = some (.setConst vr.tmp2 2) := hs_bitTail'.cons_head
            have ht1 : prog[pT + 1]? = some (.arith .mod vr.bitAns (vr.eB 0) vr.tmp2) :=
              hs_bitTail'.cons_tail.cons_head
            have ht2 : prog[pT + 2]? = some (.jump dispatchPc) :=
              hs_bitTail'.cons_tail.cons_tail.cons_head
            let rA7 := Function.update rA6 vr.tmp2 2
            have hbA7 : ∀ r, rA7 r < bound := update_lt_bound hbA6 h2_lt
            have hsT0 : RunsProg prog t.length t.read pos bound pT (pT + 1) 1 rA6 rA7 :=
              RunsProg.single ht0 hbA6 hbA7
            have hrA7_b0 : rA7 (vr.eB 0) = bitFn (oSt.2 idx) := by
              simp only [rA7, Function.update_of_ne (fun h => vr.tmp2_B ⟨0, h⟩)]; exact hrA6_b0
            have hrA7_t2 : rA7 vr.tmp2 = 2 := by simp [rA7]
            have hmod2_eq : (bitFn (oSt.2 idx)) % 2 = (vBit (oSt.2 idx)).toNat := by
              simp only [vBit, hin, ite_true, Nat.testBit_zero]
              cases hmod : (bitFn (oSt.2 idx)) % 2 with
              | zero => simp
              | succ m =>
                have : bitFn (oSt.2 idx) % 2 < 2 := Nat.mod_lt _ (by decide)
                have hm : m = 0 := by omega
                subst hm; simp
            have hmod2_lt : (bitFn (oSt.2 idx)) % 2 < bound := by
              have : bitFn (oSt.2 idx) % 2 < 2 := Nat.mod_lt _ (by decide)
              omega
            let rA8 := Function.update rA7 vr.bitAns (bitFn (oSt.2 idx) % 2)
            have hbA8 : ∀ r, rA8 r < bound := update_lt_bound hbA7 hmod2_lt
            have hsT1 : RunsProg prog t.length t.read pos bound (pT + 1) (pT + 2) 1 rA7 rA8 := by
              simpa [FlatInstr.exec, Arith.eval, hrA7_b0, hrA7_t2, rA8] using
                RunsProg.single ht1 hbA7 (by
                  simpa [FlatInstr.exec, Arith.eval, hrA7_b0, hrA7_t2] using hbA8)
            have hsT2 : RunsProg prog t.length t.read pos bound (pT + 2) dispatchPc 1 rA8 rA8 :=
              RunsProg.single ht2 hbA8 hbA8
            have hcomb := (((((hsBH1.trans hsBH2).trans hsZB).trans hsSubB).trans hsT0).trans hsT1).trans hsT2
            refine ⟨1 + 1 + (bitFSM.words + 1) + sb + 1 + 1 + 1, by omega, rA8, hcomb, ?_, ?_, ?_⟩
            · simp [rA8, hmod2_eq]
            · simp only [rA8, rA7, Function.update_of_ne (Ne.symm hba_rs), Function.update_of_ne hrs_t2]
              rw [hrA6_pres vr.retSite vr.retSite_B, hrA5_pres vr.retSite vr.retSite_B]
              simp [rA4, rA3, Function.update_of_ne (Ne.symm hbp_rs), Function.update_of_ne hrs_t1, hrA2_rs]
            · intro r hrB hrS
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrS
              simp only [rA8, rA7, Function.update_of_ne hrS.2.1, Function.update_of_ne hrS.2.2]
              rw [hrA6_pres r hrB, hrA5_pres r hrB]
              simp [rA4, Function.update_of_ne hrS.1]
          · -- Out of bounds!
            have ht1_val : rA3 vr.tmp1 = 0 := by simp [rA3, hlt_val, hin]
            have hsBH1 : RunsProg prog t.length t.read pos bound (bitHandlerPc + 1) oobPc 1
                rA3 rA3 := by
              simpa [FlatInstr.exec, ht1_val] using RunsProg.single hbh1 hbA3 hbA3
            have hoob_get : prog[oobPc]? = some (.setConst vr.bitAns 0) := by
              have := hs_bitTail'.cons_tail.cons_tail.cons_tail.cons_head
              simpa [oobPc, inBoundsLen, Nat.add_assoc] using this
            let rA4 := Function.update rA3 vr.bitAns 0
            have hbA4 : ∀ r, rA4 r < bound := update_lt_bound hbA3 hbound_pos
            have hsOOB : RunsProg prog t.length t.read pos bound oobPc dispatchPc 1 rA3 rA4 := by
              simpa [FlatInstr.exec, dispatchPc, rA4] using RunsProg.single hoob_get hbA3 hbA4
            refine ⟨1 + 1, by omega, rA4, hsBH1.trans hsOOB, ?_, ?_, ?_⟩
            · simp [rA4, vBit, hin]
            · simp [rA4, rA3, Function.update_of_ne (Ne.symm hba_rs), Function.update_of_ne hrs_t1, hrA2_rs]
            · intro r _ hrS
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrS
              simp [rA4, Function.update_of_ne hrS.2.1]
        obtain ⟨sBH, hsBH, rDisp, hrunBH, hrDisp_ans, hrDisp_rs, hrDisp_pres⟩ := htoDisp
        have hbDisp : ∀ r, rDisp r < bound := fun r => by
          have := hrunBH.2 sBH (le_refl _) r
          rw [hrunBH.1] at this; exact this
        -- Run returnDispatch
        have hask_true : outer.prog[oSt.1].isAskBit = true := by simp [hinstr, FlatInstr.isAskBit]
        obtain ⟨hsite_lt_t, hret_eq⟩ := virtReturnTargetsAux_get outerStart outer.prog 0 hlt hask_true
        obtain ⟨rRet, hrunDisp, hrRet_pres⟩ := returnDispatch_runs (len := t.length) (bit := t.read)
          (pos := pos) hrs_t1 h1_lt retTargets hs_disp' hbDisp hsite_lt_t hrDisp_rs
        have hret_pc : retTargets[site]'hsite_lt_t = pcI + 3 := by
          simpa [retTargets, site, pcI] using hret_eq
        rw [hret_pc] at hrunDisp
        have hbRet : ∀ r, rRet r < bound := fun r => by
          have := hrunDisp.2 (3 * site + 1) (le_refl _) r
          rw [hrunDisp.1] at this; exact this
        have hrRet_ans : rRet vr.bitAns = (vBit (oSt.2 idx)).toNat := by
          rw [hrRet_pres vr.bitAns hba_rs hba_t1, hrDisp_ans]
        -- Execute final `copy (vr.eO d) vr.bitAns` at `pcI + 3`
        let rFinal := Function.update rRet (vr.eO d) (vBit (oSt.2 idx)).toNat
        have hbFinal : ∀ r, rFinal r < bound := update_lt_bound hbRet (by rw [← hrRet_ans]; exact hbRet _)
        have hsCopy : RunsProg prog t.length t.read pos bound (pcI + 3) (pcI + 4) 1 rRet rFinal := by
          simpa [FlatInstr.exec, hrRet_ans, rFinal] using
            RunsProg.single ha3 hbRet (by simpa [FlatInstr.exec, hrRet_ans] using hbFinal)
        have hpcNext : pcI + 4 = outerStart + virtOffset outer.prog (oSt.1 + 1) := by
          rw [virtOffset_succ outer.prog hlt, hinstr]
          simp [pcI, FlatInstr.virtWidth]; omega
        rw [hpcNext] at hsCopy
        have hstepTot := (((hrunK.trans htoBH).trans hsBH0).trans hrunBH).trans (hrunDisp.trans hsCopy)
        -- Preservation of all non-scratch registers across rRet → hR
        have hrRet_eq_hR : ∀ r, r ∉ Set.range vr.eB →
            r ∉ [vr.bitIdx, vr.bitPos, vr.bitAns, vr.retSite, vr.tmp1, vr.tmp2] →
            rRet r = hR r := by
          intro r hrB hrS
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrS
          rw [hrRet_pres r hrS.2.2.2.1 hrS.2.2.2.2.1]
          rw [hrDisp_pres r hrB (by simp [hrS.2.1, hrS.2.2.1, hrS.2.2.2.2.2])]
          simp [rA3, rA2, rA1, Function.update_of_ne hrS.2.2.2.2.1,
            Function.update_of_ne hrS.2.2.2.1, Function.update_of_ne hrS.1]
        have hstep_le : sk + (1 + 1 + 1) + 1 + sBH + (3 * site + 1 + 1) ≤ (k + 1) * perStep := by
          rw [Nat.add_mul, Nat.one_mul]
          have hadd : (1 + 1 + 1) + 1 + sBH + (3 * site + 1 + 1) ≤ perStep := by
            dsimp only [perStep]; omega
          omega
        refine ⟨sk + (1 + 1 + 1) + 1 + sBH + (3 * site + 1 + 1), hstep_le, rFinal, hstepTot,
          ?_, ?_, ?_, ?_, ?_⟩
        · funext j
          by_cases hj : j = d
          · subst hj; simp [rFinal, FlatInstr.exec]
          · have hne : vr.eO j ≠ vr.eO d := fun h => hj (vr.eO.injective h)
            have hnotB : vr.eO j ∉ Set.range vr.eB := by
              rintro ⟨b, hb⟩; exact vr.disjOB j b hb.symm
            have hnotS : vr.eO j ∉ [vr.bitIdx, vr.bitPos, vr.bitAns, vr.retSite, vr.tmp1, vr.tmp2] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              refine ⟨fun h => vr.bitIdx_O ⟨j, h⟩, fun h => vr.bitPos_O ⟨j, h⟩,
                fun h => vr.bitAns_O ⟨j, h⟩, fun h => vr.retSite_O ⟨j, h⟩,
                fun h => vr.tmp1_O ⟨j, h⟩, fun h => vr.tmp2_O ⟨j, h⟩⟩
            simp only [Function.comp_apply, rFinal, Function.update_of_ne hne,
              FlatInstr.exec, Function.update_of_ne hj]
            rw [hrRet_eq_hR (vr.eO j) hnotB hnotS]
            exact congrFun hcompK j
        · simp only [rFinal, Function.update_of_ne (fun h => vr.vLen_O ⟨d, h.symm⟩)]
          rw [hrRet_eq_hR vr.vLen vr.vLen_B (by simp [hvl_bi, hvl_bp, hvl_ba, hvl_rs, hvl_t1, hvl_t2]), hvlK]
        · simp only [rFinal, Function.update_of_ne (fun h => vr.outPos_O ⟨d, h.symm⟩)]
          rw [hrRet_eq_hR vr.outPos vr.outPos_B (by simp [hop_bi, hop_bp, hop_ba, hop_rs, hop_t1, hop_t2]), hopK]
        · simp only [rFinal, Function.update_of_ne (fun h => vr.addrBase_O ⟨d, h.symm⟩)]
          rw [hrRet_eq_hR vr.addrBase vr.addrBase_B (by simp [hab_bi, hab_bp, hab_ba, hab_rs, hab_t1, hab_t2]), habK]
        · intro r hrO hrB hrS
          simp only [rFinal, Function.update_of_ne (fun h => hrO ⟨d, h.symm⟩)]
          rw [hrRet_eq_hR r hrB hrS]
          exact hkeepK r hrO hrB hrS
  -- Conclude at k = outerSteps and jump to donePc
  obtain ⟨sMain, hsMain, rMain, hrunMain, hcompMain, hvlM, hopM, habM, hkeepM⟩ :=
    htrack outerSteps (le_refl _)
  unfold FlatFSM.step at hrunMain hcompMain
  dsimp only [vLen, vBit, outPos] at hrunMain hcompMain
  rw [houter.1.1] at hrunMain hcompMain
  have hvirtEnd : virtOffset outer.prog outer.prog.length = outerWidth := by
    simp [virtOffset, outerWidth]
  rw [hvirtEnd] at hrunMain
  have hbMain : ∀ r, rMain r < bound := fun r => by
    have := hrunMain.2 sMain (le_refl _) r
    simpa [hrunMain.1] using this
  have hsDone : RunsProg prog t.length t.read pos bound outerEnd donePc 1 rMain rMain :=
    RunsProg.single hs_jmpDone' hbMain hbMain
  have htot := (hrunInit.trans hrunMain).trans hsDone
  have hdone_eq : donePc = basePc + (emitVirtualRun outer bitFSM vr basePc).length := by
    rw [emitVirtualRun_length]
    simp [donePc, dispatchPc, oobPc, inBoundsLen, bitHandlerPc, outerEnd, outerStart, outerWidth,
      retTargets, virtReturnTargetsAux_length]
    omega
  rw [hdone_eq] at htot
  refine ⟨outer.words + 1 + sMain + 1, by dsimp only [perStep] at hsMain; omega, rMain,
    htot, hcompMain, hvlM, hopM, habM, hkeepM⟩

/-! ## Compiling all 8 constructors of `Logspace.Query` into `FlatFSM` -/

/-- Helper embedding: shift `Fin m` by offset `off` inside `Fin w`. -/
def shiftEmb {m w : ℕ} (off : ℕ) (h : off + m ≤ w) : Fin m ↪ Fin w :=
  ⟨fun i => ⟨off + i.val, by omega⟩, fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; dsimp at this; omega)⟩

theorem not_mem_range_shiftEmb {m w : ℕ} {off : ℕ} {h : off + m ≤ w} {r : Fin w}
    (hr : r.val < off ∨ off + m ≤ r.val) : r ∉ Set.range (shiftEmb off h) := by
  rintro ⟨i, hi⟩
  have hval : off + i.val = r.val := congrArg Fin.val hi
  have hilt := i.isLt
  omega

theorem disj_shiftEmb {m1 m2 w : ℕ} {o1 o2 : ℕ} {h1 : o1 + m1 ≤ w} {h2 : o2 + m2 ≤ w}
    (hd : o1 + m1 ≤ o2) (i : Fin m1) (j : Fin m2) :
    shiftEmb o1 h1 i ≠ shiftEmb o2 h2 j := by
  intro h
  have hval : o1 + i.val = o2 + j.val := congrArg Fin.val h
  have hilt := i.isLt
  omega

/-- Helper: compile any of the three pullback variants using `emitVirtualRun`. -/
def compilePullbackCore {outer l b : Query}
    (co : CompiledQuery outer) (cl : CompiledQuery l) (cb : CompiledQuery b)
    (setup : ∀ (w : ℕ) (eL : Fin (cl.fsm.words + 1) ↪ Fin w)
      (vLen outPos addrBase tmp1 tmp2 tmp3 tmp4 : Fin w), List (FlatInstr w))
    (setupValid : ∀ (w : ℕ) (eL : Fin (cl.fsm.words + 1) ↪ Fin w)
      (vLen outPos addrBase tmp1 tmp2 tmp3 tmp4 : Fin w),
      ∀ instr ∈ setup w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4,
        match instr with
        | .branchZero _ tgt => tgt ≤ (setup w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4).length
        | .jump tgt => tgt ≤ (setup w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4).length
        | _ => True)
    (setupWordExp setupStepExp vLenExp outPosExp addrExp : ℕ)
    (vLenFn outPosFn addrBaseFn : Input → ℕ → ℕ)
    (hsetup : ∀ (w : ℕ) (eL : Fin (cl.fsm.words + 1) ↪ Fin w)
      (vLen outPos addrBase tmp1 tmp2 tmp3 tmp4 : Fin w),
      vLen ∉ Set.range eL → outPos ∉ Set.range eL → addrBase ∉ Set.range eL →
      tmp1 ∉ Set.range eL → tmp2 ∉ Set.range eL → tmp3 ∉ Set.range eL → tmp4 ∉ Set.range eL →
      [vLen, outPos, addrBase, tmp1, tmp2, tmp3, tmp4].Nodup →
      ∀ (prog : List (FlatInstr w)) (t : Input) (pos B : ℕ),
        t.length + 2 ≤ B → pos + 2 ≤ B →
        SliceAt prog (setup w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4) 0 →
        ∃ s ≤ B ^ setupStepExp, ∃ r1,
          RunsProg prog t.length t.read pos (B ^ setupWordExp) 0
            (setup w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4).length s (fun _ => 0) r1 ∧
          r1 vLen = vLenFn t pos ∧
          r1 outPos = outPosFn t pos ∧
          r1 addrBase = addrBaseFn t pos ∧
          vLenFn t pos + 2 ≤ B ^ vLenExp ∧
          outPosFn t pos + 2 ≤ B ^ outPosExp ∧
          addrBaseFn t pos + vLenFn t pos + 2 ≤ B ^ addrExp)
    (q : Query)
    (hq : ∀ (t : Input) (pos : ℕ),
      q.eval t pos = outer.eval
        ⟨vLenFn t pos, fun j => (b.eval t (addrBaseFn t pos + j.val)).testBit 0⟩
        (outPosFn t pos)) :
    CompiledQuery q := by
  let wO := co.fsm.words + 1
  let wL := cl.fsm.words + 1
  let wB := cb.fsm.words + 1
  let totalW := 12 + wO + wL + wB
  let words := totalW - 1
  have htw : words + 1 = totalW := by omega
  let fin := fun (k : ℕ) (hk : k < totalW) => (⟨k, by omega⟩ : Fin (words + 1))
  let rOut : Fin (words + 1) := fin 0 (by omega)
  let rVLen : Fin (words + 1) := fin 1 (by omega)
  let rOutPos : Fin (words + 1) := fin 2 (by omega)
  let rAddrBase : Fin (words + 1) := fin 3 (by omega)
  let rBitIdx : Fin (words + 1) := fin 4 (by omega)
  let rBitPos : Fin (words + 1) := fin 5 (by omega)
  let rBitAns : Fin (words + 1) := fin 6 (by omega)
  let rRetSite : Fin (words + 1) := fin 7 (by omega)
  let rTmp1 : Fin (words + 1) := fin 8 (by omega)
  let rTmp2 : Fin (words + 1) := fin 9 (by omega)
  let rTmp3 : Fin (words + 1) := fin 10 (by omega)
  let rTmp4 : Fin (words + 1) := fin 11 (by omega)
  let eO : Fin wO ↪ Fin (words + 1) := shiftEmb 12 (by omega)
  let eL : Fin wL ↪ Fin (words + 1) := shiftEmb (12 + wO) (by omega)
  let eB : Fin wB ↪ Fin (words + 1) := shiftEmb (12 + wO + wL) (by omega)
  let vr : VirtRegs co.fsm.words cb.fsm.words (words + 1) :=
    { eO := eO, eB := eB, vLen := rVLen, outPos := rOutPos, addrBase := rAddrBase,
      bitIdx := rBitIdx, bitPos := rBitPos, bitAns := rBitAns, retSite := rRetSite,
      tmp1 := rTmp1, tmp2 := rTmp2,
      disjOB := disj_shiftEmb (by omega),
      vLen_O := not_mem_range_shiftEmb (Or.inl (by simp [rVLen, fin])),
      vLen_B := not_mem_range_shiftEmb (Or.inl (by simp [rVLen, fin]; omega)),
      outPos_O := not_mem_range_shiftEmb (Or.inl (by simp [rOutPos, fin])),
      outPos_B := not_mem_range_shiftEmb (Or.inl (by simp [rOutPos, fin]; omega)),
      addrBase_O := not_mem_range_shiftEmb (Or.inl (by simp [rAddrBase, fin])),
      addrBase_B := not_mem_range_shiftEmb (Or.inl (by simp [rAddrBase, fin]; omega)),
      bitIdx_O := not_mem_range_shiftEmb (Or.inl (by simp [rBitIdx, fin])),
      bitIdx_B := not_mem_range_shiftEmb (Or.inl (by simp [rBitIdx, fin]; omega)),
      bitPos_O := not_mem_range_shiftEmb (Or.inl (by simp [rBitPos, fin])),
      bitPos_B := not_mem_range_shiftEmb (Or.inl (by simp [rBitPos, fin]; omega)),
      bitAns_O := not_mem_range_shiftEmb (Or.inl (by simp [rBitAns, fin])),
      bitAns_B := not_mem_range_shiftEmb (Or.inl (by simp [rBitAns, fin]; omega)),
      retSite_O := not_mem_range_shiftEmb (Or.inl (by simp [rRetSite, fin])),
      retSite_B := not_mem_range_shiftEmb (Or.inl (by simp [rRetSite, fin]; omega)),
      tmp1_O := not_mem_range_shiftEmb (Or.inl (by simp [rTmp1, fin])),
      tmp1_B := not_mem_range_shiftEmb (Or.inl (by simp [rTmp1, fin]; omega)),
      tmp2_O := not_mem_range_shiftEmb (Or.inl (by simp [rTmp2, fin])),
      tmp2_B := not_mem_range_shiftEmb (Or.inl (by simp [rTmp2, fin]; omega)),
      scalars_nodup := by
        simp [rVLen, rOutPos, rAddrBase, rBitIdx, rBitPos, rBitAns, rRetSite, rTmp1, rTmp2, fin] }
  let setupProg := setup (words + 1) eL rVLen rOutPos rAddrBase rTmp1 rTmp2 rTmp3 rTmp4
  let virtProg := emitVirtualRun co.fsm cb.fsm vr setupProg.length
  let fsm : FlatFSM := ⟨words, setupProg ++ virtProg ++ [.copy rOut (eO 0)]⟩
  let oBaseExp := max 1 (max vLenExp outPosExp)
  let bBaseExp := max 1 addrExp
  let wordExp := max 1 (max setupWordExp (max (oBaseExp * co.wordExp)
    (max (bBaseExp * cb.wordExp) (max (addrExp + 1) (Nat.clog 2 (max 2 (co.fsm.prog.length + 1) + 1) + 1)))))
  let overheadExp := Nat.clog 2 (co.fsm.words + cb.fsm.words + 3 * co.fsm.prog.length + 15)
  let virtStepExp := oBaseExp * co.stepExp + max overheadExp (bBaseExp * cb.stepExp) + 3
  let stepExp := max setupStepExp virtStepExp + 2
  have hvalid : fsm.ValidTargets := by
    intro instr hmem
    simp only [fsm, List.mem_append, List.mem_singleton, List.length_append,
      List.length_singleton] at hmem ⊢
    rcases hmem with (h1 | h2) | rfl
    · have ht := setupValid (words + 1) eL rVLen rOutPos rAddrBase rTmp1 rTmp2 rTmp3 rTmp4 instr h1
      cases instr with
      | branchZero _ tgt => change tgt ≤ setupProg.length at ht; omega
      | jump tgt => change tgt ≤ setupProg.length at ht; omega
      | _ => trivial
    · have ht := emitVirtualRun_targets_le co.fsm cb.fsm vr setupProg.length instr h2
      cases instr with
      | branchZero _ tgt => change tgt ≤ setupProg.length + virtProg.length at ht; omega
      | jump tgt => change tgt ≤ setupProg.length + virtProg.length at ht; omega
      | _ => trivial
    · trivial
  refine ⟨fsm, hvalid, wordExp, by omega, stepExp, ?_⟩
  intro t pos B hlen hpos
  have hB : 2 ≤ B := by omega
  have hslice_all : SliceAt fsm.prog (setupProg ++ virtProg ++ [.copy rOut (eO 0)]) 0 :=
    SliceAt.refl _
  have hslice_pre := hslice_all.append_left
  have hslice_copy := hslice_all.append_right
  have hslice_setup := hslice_pre.append_left
  have hslice_virt := hslice_pre.append_right
  have hnd7 : [rVLen, rOutPos, rAddrBase, rTmp1, rTmp2, rTmp3, rTmp4].Nodup := by
    simp [rVLen, rOutPos, rAddrBase, rTmp1, rTmp2, rTmp3, rTmp4, fin]
  obtain ⟨s1, hs1, r1, hrun1, hr1_vl, hr1_op, hr1_ab, hvl_bd, hop_bd, hab_bd⟩ :=
    hsetup (words + 1) eL rVLen rOutPos rAddrBase rTmp1 rTmp2 rTmp3 rTmp4
      (not_mem_range_shiftEmb (Or.inl (by simp [rVLen, fin]; omega)))
      (not_mem_range_shiftEmb (Or.inl (by simp [rOutPos, fin]; omega)))
      (not_mem_range_shiftEmb (Or.inl (by simp [rAddrBase, fin]; omega)))
      (not_mem_range_shiftEmb (Or.inl (by simp [rTmp1, fin]; omega)))
      (not_mem_range_shiftEmb (Or.inl (by simp [rTmp2, fin]; omega)))
      (not_mem_range_shiftEmb (Or.inl (by simp [rTmp3, fin]; omega)))
      (not_mem_range_shiftEmb (Or.inl (by simp [rTmp4, fin]; omega)))
      hnd7 fsm.prog t pos B hlen hpos hslice_setup
  have hrun1' := hrun1.mono_bound (Nat.pow_le_pow_right (by omega) (by omega : setupWordExp ≤ wordExp))
  have hb1 : ∀ r, r1 r < B ^ wordExp := fun r => by
    have := hrun1'.2 s1 (le_refl _) r
    simpa [hrun1'.1] using this
  -- Prepare `emitVirtualRun_runs`
  let vTape : Input := ⟨vLenFn t pos, fun j => (b.eval t (addrBaseFn t pos + j.val)).testBit 0⟩
  have hvTape_read : ∀ j, vTape.read j =
      if j < r1 rVLen then (b.eval t (r1 rAddrBase + j)).testBit 0 else false := by
    intro j
    rw [hr1_vl, hr1_ab]
    unfold Input.read vTape
    by_cases h : j < vLenFn t pos <;> simp [h]
  have ho_len : vTape.length + 2 ≤ B ^ oBaseExp :=
    hvl_bd.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ho_pos : r1 rOutPos + 2 ≤ B ^ oBaseExp := by
    rw [hr1_op]; exact hop_bd.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨so, hso, oEnd, houterRun, houterVal⟩ :=
    co.evaluates vTape (r1 rOutPos) (B ^ oBaseExp) ho_len ho_pos
  have houterRun' : co.fsm.RunsTo (r1 rVLen)
      (fun j => if j < r1 rVLen then (b.eval t (r1 rAddrBase + j)).testBit 0 else false)
      (r1 rOutPos) (B ^ wordExp) so (fun _ => 0) oEnd := by
    have hbd_o : (B ^ oBaseExp) ^ co.wordExp ≤ B ^ wordExp := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hr_eq : vTape.read = fun j => if j < r1 rVLen then (b.eval t (r1 rAddrBase + j)).testBit 0 else false :=
      funext hvTape_read
    have hl_eq : vTape.length = r1 rVLen := hr1_vl.symm
    rw [hl_eq, hr_eq] at houterRun
    exact ⟨houterRun.1.mono_bound hbd_o, houterRun.2⟩
  have hbitSpec : ∀ idx < r1 rVLen,
      ∃ sb ≤ (B ^ bBaseExp) ^ cb.stepExp, ∃ bEnd,
        cb.fsm.RunsTo t.length t.read (r1 rAddrBase + idx) (B ^ wordExp) sb (fun _ => 0) bEnd ∧
        bEnd 0 = b.eval t (r1 rAddrBase + idx) := by
    intro idx hidx
    have hlenB : t.length + 2 ≤ B ^ bBaseExp :=
      hlen.trans ((Nat.pow_one B).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hposB : r1 rAddrBase + idx + 2 ≤ B ^ bBaseExp := by
      rw [hr1_ab]
      rw [hr1_vl] at hidx
      have : addrBaseFn t pos + idx + 2 ≤ addrBaseFn t pos + vLenFn t pos + 2 := by omega
      exact this.trans (hab_bd.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    obtain ⟨sb, hsb, bEnd, hrunB, hvalB⟩ :=
      cb.evaluates t (r1 rAddrBase + idx) (B ^ bBaseExp) hlenB hposB
    have hbd_b : (B ^ bBaseExp) ^ cb.wordExp ≤ B ^ wordExp := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨sb, hsb, bEnd, ⟨hrunB.1.mono_bound hbd_b, hrunB.2⟩, hvalB⟩
  have hbc : max 2 (co.fsm.prog.length + 1) < B ^ wordExp :=
    (lt_two_pow_clog_succ _).trans_le
      ((Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hba : r1 rAddrBase + r1 rVLen < B ^ wordExp := by
    rw [hr1_ab, hr1_vl]
    have h1 : addrBaseFn t pos + vLenFn t pos < B ^ addrExp := by omega
    exact h1.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hslice_virt' : SliceAt fsm.prog virtProg setupProg.length := by
    simpa using hslice_virt
  obtain ⟨s2, hs2, r2, hrun2, hcomp2, _, _, _, _⟩ := emitVirtualRun_runs (pos := pos) co.validTargets
    cb.validTargets vr setupProg.length hslice_virt' hb1 hbc hba hbitSpec houterRun'
  have hb2 : ∀ r, r2 r < B ^ wordExp := fun r => by
    have := hrun2.2 s2 (le_refl _) r
    simpa [hrun2.1] using this
  have hcopy_get : fsm.prog[setupProg.length + virtProg.length]? = some (.copy rOut (eO 0)) := by
    simpa [List.length_append] using hslice_copy.single
  let r3 := Function.update r2 rOut (r2 (eO 0))
  have hb3 : ∀ r, r3 r < B ^ wordExp := update_lt_bound hb2 (hb2 (eO 0))
  have hrun3 : RunsProg fsm.prog t.length t.read pos (B ^ wordExp)
      (setupProg.length + virtProg.length) (setupProg.length + virtProg.length + 1) 1 r2 r3 :=
    RunsProg.single hcopy_get hb2 hb3
  have htot : RunsProg fsm.prog t.length t.read pos (B ^ wordExp) 0 fsm.prog.length
      (s1 + s2 + 1) (fun _ => 0) r3 := by
    simpa [fsm, List.length_append, Nat.add_assoc] using (hrun1'.trans hrun2).trans hrun3
  obtain ⟨s', hs'_le, hrunsTo⟩ := FlatFSM.runsTo_of_validTargets hvalid htot
  -- Step bound
  have hs2_le : s2 ≤ B ^ virtStepExp := by
    have ho_le : so ≤ B ^ (oBaseExp * co.stepExp) := by
      simpa [← Nat.pow_mul] using hso
    have hb_le : (B ^ bBaseExp) ^ cb.stepExp ≤ B ^ (bBaseExp * cb.stepExp) := by
      rw [← Nat.pow_mul]
    have hov : co.fsm.words + cb.fsm.words + 3 * co.fsm.prog.length + 14 ≤ B ^ overheadExp :=
      (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_left hB _) |>.trans' (by omega)
    let M := max overheadExp (bBaseExp * cb.stepExp)
    have hBM_pos : 1 ≤ B ^ M := Nat.one_le_pow _ _ (by omega)
    have hBo_pos : 1 ≤ B ^ (oBaseExp * co.stepExp) := Nat.one_le_pow _ _ (by omega)
    have h1 : co.fsm.words + 2 ≤ B ^ M :=
      (by omega : co.fsm.words + 2 ≤ co.fsm.words + cb.fsm.words + 3 * co.fsm.prog.length + 14).trans
        (hov.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    have h2 : cb.fsm.words + 3 * co.fsm.prog.length + 12 + (B ^ bBaseExp) ^ cb.stepExp ≤
        2 * B ^ M := by
      have ha : cb.fsm.words + 3 * co.fsm.prog.length + 12 ≤ B ^ M :=
        (by omega : cb.fsm.words + 3 * co.fsm.prog.length + 12 ≤
          co.fsm.words + cb.fsm.words + 3 * co.fsm.prog.length + 14).trans
          (hov.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
      have hb' : (B ^ bBaseExp) ^ cb.stepExp ≤ B ^ M :=
        hb_le.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
      omega
    have hprod : so * (cb.fsm.words + 3 * co.fsm.prog.length + 12 + (B ^ bBaseExp) ^ cb.stepExp) ≤
        2 * (B ^ (oBaseExp * co.stepExp) * B ^ M) := by
      calc _ ≤ B ^ (oBaseExp * co.stepExp) * (2 * B ^ M) := Nat.mul_le_mul ho_le h2
        _ = 2 * (B ^ (oBaseExp * co.stepExp) * B ^ M) := by rw [Nat.mul_left_comm]
    have hBM_le : B ^ M ≤ B ^ (oBaseExp * co.stepExp) * B ^ M := Nat.le_mul_of_pos_left _ hBo_pos
    have h3 : 3 ≤ B ^ 3 := (by decide : 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hB 3)
    calc s2 ≤ (co.fsm.words + 2) + so * (cb.fsm.words + 3 * co.fsm.prog.length + 12 +
          (B ^ bBaseExp) ^ cb.stepExp) := hs2
      _ ≤ 3 * (B ^ (oBaseExp * co.stepExp) * B ^ M) := by omega
      _ ≤ B ^ 3 * (B ^ (oBaseExp * co.stepExp) * B ^ M) := Nat.mul_le_mul_right _ h3
      _ = B ^ virtStepExp := by
        dsimp only [virtStepExp, M]
        rw [← Nat.pow_add, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
  have hs_tot : s1 + s2 + 1 ≤ B ^ stepExp := by
    have h12 := add_le_pow_max_succ hB hs1 hs2_le
    have h1_le : 1 ≤ B ^ (max setupStepExp virtStepExp + 1) := Nat.one_le_pow _ _ (by omega)
    have hfin := add_le_pow_max_succ hB h12 h1_le
    simpa [stepExp, max_self] using hfin
  refine ⟨s', hs'_le.trans hs_tot, r3, hrunsTo, ?_⟩
  have hr3_0 : r3 0 = oEnd 0 := by
    have : rOut = 0 := Fin.ext rfl
    rw [← this]
    simp only [r3, Function.update_self]
    exact congrFun hcomp2 0
  rw [hr3_0, houterVal, hr1_op, hq t pos]

def compilePullback {outer l b : Query}
    (co : CompiledQuery outer) (cl : CompiledQuery l) (cb : CompiledQuery b) :
    CompiledQuery (.pullback outer l b) :=
  compilePullbackCore co cl cb
    (fun w eL vLen outPos addrBase tmp1 _ _ _ =>
      [.setConst tmp1 0] ++
      inlineSub cl.fsm eL 1 none (some tmp1) ++
      [.copy vLen (eL 0), .loadPos outPos, .setConst addrBase 0])
    (fun w eL vLen outPos addrBase tmp1 _ _ _ instr hmem => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.length_append, List.length_cons, List.length_nil, inlineSub_length] at hmem ⊢
      rcases hmem with (rfl | hsub) | (rfl | rfl | rfl)
      · trivial
      · have ht := inlineSub_targets_le cl.fsm eL 1 none (some tmp1) instr hsub
        cases instr <;> first | omega | exact ht | trivial
      · trivial
      · trivial
      · trivial)
    (max 1 cl.wordExp)
    (cl.stepExp + 3)
    (l.outputDegree + 1)
    1
    (l.outputDegree + 1)
    (fun t _ => l.eval t 0)
    (fun _ pos => pos)
    (fun _ _ => 0)
    (by
      intro w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4
        hvlE hopE habE ht1E _ _ _ hnd prog t pos B hlen hpos hslice
      have hB : 2 ≤ B := by omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      obtain ⟨⟨hvl_op, hvl_ab, hvl_t1, _⟩, ⟨hop_ab, hop_t1, _⟩, ⟨hab_t1, _⟩, _⟩ := hnd
      let bnd := B ^ max 1 cl.wordExp
      have h0_lt : ∀ r : Fin w, (0 : ℕ) < bnd := fun _ => Nat.pow_pos (by omega)
      have hpos_lt : pos < bnd := by
        have : B ≤ bnd := (Nat.pow_one B).symm.trans_le (Nat.pow_le_pow_right (by omega) (le_max_left ..))
        omega
      have hs_pre := hslice.append_left
      have hs_tail := hslice.append_right
      have hs_set0 := hs_pre.append_left
      have hs_subL := hs_pre.append_right
      have hs0 : RunsProg prog t.length t.read pos bnd 0 1 1 (fun _ => 0) (fun _ => 0) := by
        have hupd : Function.update (fun _ : Fin w => (0 : ℕ)) tmp1 0 = (fun _ => 0) := by
          funext r; by_cases h : r = tmp1 <;> simp [h]
        simpa [FlatInstr.exec, hupd] using
          RunsProg.single hs_set0.single h0_lt (by simpa [FlatInstr.exec, hupd] using h0_lt)
      obtain ⟨sL, hsL, lEnd, hlRun, hlVal⟩ := cl.evaluates t 0 B hlen (by omega)
      have hlRun' : cl.fsm.RunsTo ((none : Option (Fin w)).elim t.length (fun _ => 0)) t.read
          ((some tmp1).elim pos (fun _ => 0)) bnd sL ((fun _ => 0) ∘ eL) lEnd :=
        ⟨hlRun.1.mono_bound (Nat.pow_le_pow_right (by omega) (le_max_right ..)), hlRun.2⟩
      obtain ⟨r1, hs1, hr1_eL, _⟩ := inlineSub_runs cl.validTargets eL 1 none (some tmp1)
        (by simp) (by intro pr h; cases h; exact ht1E) hs_subL h0_lt hlRun'
      have hb1 : ∀ r, r1 r < bnd := fun r => by
        have := hs1.2 sL (le_refl _) r; simpa [hs1.1] using this
      have hr1_l0 : r1 (eL 0) = l.eval t 0 := by
        have := congrFun hr1_eL 0; simpa [hlVal] using this
      let pT := 1 + cl.fsm.prog.length
      have hs_tail' : SliceAt prog [.copy vLen (eL 0), .loadPos outPos, .setConst addrBase 0] pT :=
        hs_tail.cast_base (by simp only [pT, List.length_append, List.length_singleton, inlineSub_length]; omega)
      let r2 := Function.update r1 vLen (r1 (eL 0))
      let r3 := Function.update r2 outPos pos
      let r4 := Function.update r3 addrBase 0
      have hb2 : ∀ r, r2 r < bnd := update_lt_bound hb1 (hb1 _)
      have hb3 : ∀ r, r3 r < bnd := update_lt_bound hb2 hpos_lt
      have hb4 : ∀ r, r4 r < bnd := update_lt_bound hb3 (Nat.pow_pos (by omega))
      have ht0 : RunsProg prog t.length t.read pos bnd pT (pT + 1) 1 r1 r2 :=
        RunsProg.single hs_tail'.cons_head hb1 hb2
      have ht1 : RunsProg prog t.length t.read pos bnd (pT + 1) (pT + 2) 1 r2 r3 :=
        RunsProg.single hs_tail'.cons_tail.cons_head hb2 hb3
      have ht2 : RunsProg prog t.length t.read pos bnd (pT + 2) (pT + 3) 1 r3 r4 :=
        RunsProg.single hs_tail'.cons_tail.cons_tail.cons_head hb3 hb4
      have htot := (((hs0.trans hs1).trans ht0).trans ht1).trans ht2
      have hl_lt : l.eval t 0 < B ^ l.outputDegree :=
        (l.eval_lt t 0).trans_le (Nat.pow_le_pow_left hlen _)
      have hst : 1 + sL + 1 + 1 + 1 ≤ B ^ (cl.stepExp + 3) := by
        have h1_le : 1 ≤ B ^ cl.stepExp := Nat.one_le_pow _ _ (by omega)
        have h5 : 5 ≤ B ^ 3 := (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hB 3)
        calc 1 + sL + 1 + 1 + 1 ≤ 5 * B ^ cl.stepExp := by omega
          _ ≤ B ^ 3 * B ^ cl.stepExp := Nat.mul_le_mul_right _ h5
          _ = B ^ (cl.stepExp + 3) := by rw [Nat.mul_comm, ← Nat.pow_add]
      refine ⟨1 + sL + 1 + 1 + 1, hst, r4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hlenP : (([FlatInstr.setConst tmp1 0] ++ inlineSub cl.fsm eL 1 none (some tmp1)) ++
            [FlatInstr.copy vLen (eL 0), FlatInstr.loadPos outPos, FlatInstr.setConst addrBase 0]).length = pT + 3 := by
          simp only [pT, List.length_append, List.length_cons, List.length_nil, inlineSub_length]
        rw [hlenP]; exact htot
      · simp [r4, r3, r2, Function.update_of_ne hvl_ab, Function.update_of_ne hvl_op, hr1_l0]
      · simp [r4, r3, Function.update_of_ne hop_ab]
      · simp [r4]
      · exact add_two_le_pow_succ hB hl_lt
      · simpa [Nat.pow_one] using hpos
      · simpa [Nat.zero_add] using add_two_le_pow_succ hB hl_lt)
    (.pullback outer l b)
    (by intro t pos; simp [Query.eval])

def compilePullbackAt (k : ℕ) {outer l b : Query}
    (co : CompiledQuery outer) (cl : CompiledQuery l) (cb : CompiledQuery b) :
    CompiledQuery (.pullbackAt k outer l b) :=
  let reqExp := k + 1
  compilePullbackCore co cl cb
    (fun w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4 =>
      let p1 := emitPowLenPlusTwo tmp1 tmp3 tmp4 k
      let p2 := [.loadPos tmp3, .arith .mod tmp2 tmp3 tmp1]
      let baseL := p1.length + p2.length
      let p3 := inlineSub cl.fsm eL baseL none (some tmp2)
      let p4 := [.copy vLen (eL 0), .setConst outPos 0] ++
        emitPowLenPlusTwo tmp1 tmp3 tmp4 l.outputDegree ++
        [.arith .mul addrBase tmp2 tmp1]
      p1 ++ p2 ++ p3 ++ p4)
    (fun w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4 instr hmem => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.length_append, List.length_cons, List.length_nil, emitPowLenPlusTwo_length,
        inlineSub_length] at hmem ⊢
      rcases hmem with ((h1 | (rfl | rfl)) | h3) | (((rfl | rfl) | h4) | rfl)
      · simp only [emitPowLenPlusTwo, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_replicate] at h1
        rcases h1 with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> trivial
      · trivial
      · trivial
      · have ht := inlineSub_targets_le cl.fsm eL _ none (some tmp2) instr h3
        cases instr <;> first | omega | exact ht | trivial
      · trivial
      · trivial
      · simp only [emitPowLenPlusTwo, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_replicate] at h4
        rcases h4 with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> trivial
      · trivial)
    (max 2 (max (k + l.outputDegree + 2) (max (k + 2) (reqExp * cl.wordExp))))
    (max (Nat.clog 2 (4 + k + 4 + l.outputDegree + 10)) (reqExp * cl.stepExp) + 2)
    (l.outputDegree + 1)
    1
    (k + l.outputDegree + 1)
    (fun t pos => l.eval t (pos % (t.length + 2) ^ k))
    (fun _ _ => 0)
    (fun t pos => (pos % (t.length + 2) ^ k) * (t.length + 2) ^ l.outputDegree)
    (by
      intro w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4
        hvlE hopE habE ht1E ht2E ht3E ht4E hnd prog t pos B hlen hpos hslice
      have hB : 2 ≤ B := by omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      obtain ⟨⟨hvl_op, hvl_ab, hvl_t1, hvl_t2, hvl_t3, hvl_t4⟩,
        ⟨hop_ab, hop_t1, hop_t2, hop_t3, hop_t4⟩,
        ⟨hab_t1, hab_t2, hab_t3, hab_t4⟩,
        ⟨ht1_t2, ht1_t3, ht1_t4⟩,
        ⟨ht2_t3, ht2_t4⟩,
        ⟨ht3_t4, _⟩⟩ := hnd
      let sWord := max 2 (max (k + l.outputDegree + 2) (max (k + 2) (reqExp * cl.wordExp)))
      let bnd := B ^ sWord
      have h0_lt : ∀ r : Fin w, (0 : ℕ) < bnd := fun _ => Nat.pow_pos (by omega)
      have hB_lt : B < bnd :=
        (Nat.pow_one B).symm.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hlen2_lt : t.length + 2 < bnd := by omega
      have hpos_lt : pos < bnd := by omega
      have hpowK_lt : (t.length + 2) ^ k < bnd :=
        (Nat.pow_le_pow_left hlen k).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hpowL_lt : (t.length + 2) ^ l.outputDegree < bnd :=
        (Nat.pow_le_pow_left hlen _).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hs123 := hslice.append_left
      have hs4 := hslice.append_right
      have hs12 := hs123.append_left
      have hs3 := hs123.append_right
      have hs1 := hs12.append_left
      have hs2 := hs12.append_right
      obtain ⟨r1, hrun1, hr1_t1, hr1_pres⟩ := emitPowLenPlusTwo_runs (len := t.length) (bit := t.read)
        (pos := pos) ht1_t3 ht1_t4 ht3_t4 k hs1 h0_lt hlen2_lt hpowK_lt
      have hb1 : ∀ r, r1 r < bnd := fun r => by
        have := hrun1.2 (4 + k) (le_refl _) r; simpa [hrun1.1] using this
      have hp2_0 : prog[4 + k]? = some (.loadPos tmp3) := by
        simpa [emitPowLenPlusTwo_length] using hs2.cons_head
      have hp2_1 : prog[4 + k + 1]? = some (.arith .mod tmp2 tmp3 tmp1) := by
        simpa [emitPowLenPlusTwo_length] using hs2.cons_tail.cons_head
      let req := pos % (t.length + 2) ^ k
      have hreq_lt_pow : req < (t.length + 2) ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hreq_lt_B : req < B ^ k := hreq_lt_pow.trans_le (Nat.pow_le_pow_left hlen k)
      have hreq_lt_b : req < bnd := hreq_lt_pow.trans hpowK_lt
      let r2 := Function.update r1 tmp3 pos
      let r3 := Function.update r2 tmp2 req
      have hb2 : ∀ r, r2 r < bnd := update_lt_bound hb1 hpos_lt
      have hb3 : ∀ r, r3 r < bnd := update_lt_bound hb2 hreq_lt_b
      have hr2_t3 : r2 tmp3 = pos := by simp [r2]
      have hr2_t1 : r2 tmp1 = (t.length + 2) ^ k := by
        simp only [r2, Function.update_of_ne ht1_t3]; exact hr1_t1
      have hrun2a : RunsProg prog t.length t.read pos bnd (4 + k) (4 + k + 1) 1 r1 r2 :=
        RunsProg.single hp2_0 hb1 hb2
      have hrun2b : RunsProg prog t.length t.read pos bnd (4 + k + 1) (4 + k + 2) 1 r2 r3 := by
        simpa [FlatInstr.exec, Arith.eval, hr2_t3, hr2_t1, r3, req] using
          RunsProg.single hp2_1 hb2 (by simpa [FlatInstr.exec, Arith.eval, hr2_t3, hr2_t1, req] using hb3)
      have hr3_eL : r3 ∘ eL = (fun _ => 0) := by
        funext i
        have h1 : eL i ≠ tmp2 := fun h => ht2E ⟨i, h⟩
        have h2 : eL i ≠ tmp3 := fun h => ht3E ⟨i, h⟩
        have h3 : eL i ≠ tmp1 := fun h => ht1E ⟨i, h⟩
        have h4 : eL i ≠ tmp4 := fun h => ht4E ⟨i, h⟩
        simp [Function.comp_apply, r3, r2, Function.update_of_ne h1, Function.update_of_ne h2]
        exact hr1_pres (eL i) h3 h2 h4
      have hlenR : t.length + 2 ≤ B ^ reqExp :=
        hlen.trans ((Nat.pow_one B).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      have hreq2 : req + 2 ≤ B ^ reqExp := add_two_le_pow_succ hB hreq_lt_B
      obtain ⟨sL, hsL, lEnd, hlRun, hlVal⟩ := cl.evaluates t req (B ^ reqExp) hlenR hreq2
      have hbdL : (B ^ reqExp) ^ cl.wordExp ≤ bnd := by
        rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hr3_t2 : r3 tmp2 = req := by simp [r3]
      have hlRun' : cl.fsm.RunsTo ((none : Option (Fin w)).elim t.length r3) t.read
          ((some tmp2).elim pos r3) bnd sL (r3 ∘ eL) lEnd := by
        simpa [hr3_eL, hr3_t2] using ⟨hlRun.1.mono_bound hbdL, hlRun.2⟩
      have hbaseL : (emitPowLenPlusTwo tmp1 tmp3 tmp4 k).length +
          ([FlatInstr.loadPos tmp3, FlatInstr.arith .mod tmp2 tmp3 tmp1] : List (FlatInstr w)).length =
          4 + k + 2 := by
        simp only [emitPowLenPlusTwo_length, List.length_cons, List.length_nil]
      have hs3' : SliceAt prog (inlineSub cl.fsm eL (4 + k + 2) none (some tmp2)) (4 + k + 2) := by
        rw [← hbaseL]
        exact hs3.cast_base (by simp only [List.length_append, List.length_cons, List.length_nil, emitPowLenPlusTwo_length]; omega)
      obtain ⟨r4, hrun3, hr4_eL, hr4_pres⟩ := inlineSub_runs cl.validTargets eL (4 + k + 2)
        none (some tmp2) (by simp) (by intro pr h; cases h; exact ht2E) hs3' hb3 hlRun'
      have hb4 : ∀ r, r4 r < bnd := fun r => by
        have := hrun3.2 sL (le_refl _) r; rw [hrun3.1] at this; exact this
      have hr4_l0 : r4 (eL 0) = l.eval t req := by
        have := congrFun hr4_eL 0; simpa [hlVal] using this
      have hr4_t2 : r4 tmp2 = req := by rw [hr4_pres tmp2 ht2E]; exact hr3_t2
      let p4Start := 4 + k + 2 + cl.fsm.prog.length
      have hs4' : SliceAt prog (([.copy vLen (eL 0), .setConst outPos 0] ++
          emitPowLenPlusTwo tmp1 tmp3 tmp4 l.outputDegree) ++ [.arith .mul addrBase tmp2 tmp1])
          p4Start :=
        hs4.cast_base (by simp only [p4Start, List.length_append, List.length_cons, List.length_nil,
          emitPowLenPlusTwo_length, inlineSub_length]; omega)
      have hs4_ab := hs4'.append_left
      have hs4_mul := hs4'.append_right
      have hs4_a := hs4_ab.append_left
      have hs4_pow := hs4_ab.append_right
      let r5 := Function.update r4 vLen (l.eval t req)
      let r6 := Function.update r5 outPos 0
      have hb5 : ∀ r, r5 r < bnd := update_lt_bound hb4 (by rw [← hr4_l0]; exact hb4 _)
      have hb6 : ∀ r, r6 r < bnd := update_lt_bound hb5 (Nat.pow_pos (by omega))
      have hrun4a : RunsProg prog t.length t.read pos bnd p4Start (p4Start + 1) 1 r4 r5 := by
        simpa [FlatInstr.exec, hr4_l0, r5] using
          RunsProg.single hs4_a.cons_head hb4 (by simpa [FlatInstr.exec, hr4_l0] using hb5)
      have hrun4b : RunsProg prog t.length t.read pos bnd (p4Start + 1) (p4Start + 2) 1 r5 r6 :=
        RunsProg.single hs4_a.cons_tail.cons_head hb5 hb6
      obtain ⟨r7, hrun4pow, hr7_t1, hr7_pres⟩ := emitPowLenPlusTwo_runs (len := t.length)
        (bit := t.read) (pos := pos) ht1_t3 ht1_t4 ht3_t4 l.outputDegree hs4_pow hb6 hlen2_lt hpowL_lt
      have hb7 : ∀ r, r7 r < bnd := fun r => by
        have := hrun4pow.2 (4 + l.outputDegree) (le_refl _) r; rw [hrun4pow.1] at this; exact this
      have hr7_t2 : r7 tmp2 = req := by
        rw [hr7_pres tmp2 (Ne.symm ht1_t2) ht2_t3 ht2_t4]
        simp [r6, r5, Function.update_of_ne (Ne.symm hop_t2), Function.update_of_ne (Ne.symm hvl_t2), hr4_t2]
      have hr7_vl : r7 vLen = l.eval t req := by
        rw [hr7_pres vLen hvl_t1 hvl_t3 hvl_t4]
        simp [r6, r5, Function.update_of_ne hvl_op]
      have hr7_op : r7 outPos = 0 := by
        rw [hr7_pres outPos hop_t1 hop_t3 hop_t4]; simp [r6]
      let addr := req * (t.length + 2) ^ l.outputDegree
      have hvl_lt : l.eval t req < (t.length + 2) ^ l.outputDegree := l.eval_lt t req
      have haddr_vl_lt : addr + l.eval t req < (t.length + 2) ^ (k + l.outputDegree) := by
        rw [Nat.pow_add]
        calc addr + l.eval t req
          < req * (t.length + 2) ^ l.outputDegree + (t.length + 2) ^ l.outputDegree :=
            Nat.add_lt_add_left hvl_lt _
          _ = (req + 1) * (t.length + 2) ^ l.outputDegree := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ (t.length + 2) ^ k * (t.length + 2) ^ l.outputDegree :=
            Nat.mul_le_mul_right _ hreq_lt_pow
      have haddr_vl_B : addr + l.eval t req < B ^ (k + l.outputDegree) :=
        haddr_vl_lt.trans_le (Nat.pow_le_pow_left hlen _)
      have haddr_lt_b : addr < bnd :=
        (Nat.le_add_right addr _).trans_lt (haddr_vl_B.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      let r8 := Function.update r7 addrBase addr
      have hb8 : ∀ r, r8 r < bnd := update_lt_bound hb7 haddr_lt_b
      have hmul_get : prog[p4Start + 2 + (4 + l.outputDegree)]? =
          some (.arith .mul addrBase tmp2 tmp1) :=
        (hs4_mul.cast_base (by
          simp only [List.length_append, List.length_cons, List.length_nil, emitPowLenPlusTwo_length]; omega)).single
      have hrun4mul : RunsProg prog t.length t.read pos bnd
          (p4Start + 2 + (4 + l.outputDegree)) (p4Start + 2 + (4 + l.outputDegree) + 1) 1 r7 r8 := by
        simpa [FlatInstr.exec, Arith.eval, hr7_t2, hr7_t1, r8, addr] using
          RunsProg.single hmul_get hb7 (by simpa [FlatInstr.exec, Arith.eval, hr7_t2, hr7_t1, addr] using hb8)
      have hrun1' : RunsProg prog t.length t.read pos bnd 0 (4 + k) (4 + k) (fun _ => 0) r1 := by
        simpa [Nat.zero_add] using hrun1
      have hrun12 := (hrun1'.trans hrun2a).trans hrun2b
      have hrun123 := hrun12.trans hrun3
      have hrun4pow' : RunsProg prog t.length t.read pos bnd (p4Start + 2)
          (p4Start + 2 + (4 + l.outputDegree)) (4 + l.outputDegree) r6 r7 := by
        simpa [List.length_cons, List.length_nil] using hrun4pow
      have hrun4 := ((hrun4a.trans hrun4b).trans hrun4pow').trans hrun4mul
      have htot := hrun123.trans hrun4
      have hsL_le : sL ≤ B ^ (reqExp * cl.stepExp) := by simpa [← Nat.pow_mul] using hsL
      have hsConst : 4 + k + 1 + 1 + (1 + 1 + (4 + l.outputDegree) + 1) ≤
          B ^ Nat.clog 2 (4 + k + 4 + l.outputDegree + 10) :=
        (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_left hB _) |>.trans' (by omega)
      have hsteps : 4 + k + 1 + 1 + sL + (1 + 1 + (4 + l.outputDegree) + 1) ≤
          B ^ (max (Nat.clog 2 (4 + k + 4 + l.outputDegree + 10)) (reqExp * cl.stepExp) + 2) := by
        have hsum := add_le_pow_max_succ hB hsConst hsL_le
        have hmono : B ^ (max (Nat.clog 2 (4 + k + 4 + l.outputDegree + 10)) (reqExp * cl.stepExp) + 1) ≤
            B ^ (max (Nat.clog 2 (4 + k + 4 + l.outputDegree + 10)) (reqExp * cl.stepExp) + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      refine ⟨4 + k + 1 + 1 + sL + (1 + 1 + (4 + l.outputDegree) + 1), hsteps, r8, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hlenP : (emitPowLenPlusTwo tmp1 tmp3 tmp4 k ++
            [FlatInstr.loadPos tmp3, FlatInstr.arith .mod tmp2 tmp3 tmp1] ++
            inlineSub cl.fsm eL
              ((emitPowLenPlusTwo tmp1 tmp3 tmp4 k).length +
                ([FlatInstr.loadPos tmp3, FlatInstr.arith .mod tmp2 tmp3 tmp1] : List (FlatInstr w)).length)
              none (some tmp2) ++
            ([FlatInstr.copy vLen (eL 0), FlatInstr.setConst outPos 0] ++
              emitPowLenPlusTwo tmp1 tmp3 tmp4 l.outputDegree ++
              [FlatInstr.arith .mul addrBase tmp2 tmp1])).length = p4Start + 2 + (4 + l.outputDegree) + 1 := by
          simp only [p4Start, List.length_append, List.length_cons, List.length_nil,
            emitPowLenPlusTwo_length, inlineSub_length]; omega
        change RunsProg prog t.length t.read pos bnd 0 _ _ _ _
        rw [hlenP]; exact htot
      · simp [r8, Function.update_of_ne hvl_ab, hr7_vl, req]
      · simp [r8, Function.update_of_ne hop_ab, hr7_op]
      · simp [r8, addr, req]
      · exact add_two_le_pow_succ hB (hvl_lt.trans_le (Nat.pow_le_pow_left hlen _))
      · simp; exact hB
      · exact add_two_le_pow_succ hB haddr_vl_B)
    (.pullbackAt k outer l b)
    (by intro t pos; simp [Query.eval, Query.requestAddress])

def compilePullbackIndexed (k d : ℕ) {outer l b : Query}
    (co : CompiledQuery outer) (cl : CompiledQuery l) (cb : CompiledQuery b) :
    CompiledQuery (.pullbackIndexed k d outer l b) :=
  let reqExp := k + 1
  compilePullbackCore co cl cb
    (fun w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4 =>
      let p1 := emitPowLenPlusTwo tmp1 tmp3 tmp4 d
      let p2 := [.loadPos tmp3, .arith .mod outPos tmp3 tmp1]
      let p3 := emitPowLenPlusTwo tmp2 tmp3 tmp4 (k + d)
      let p4 := [.loadPos tmp3, .arith .mod tmp3 tmp3 tmp2, .arith .div tmp2 tmp3 tmp1]
      let baseL := p1.length + p2.length + p3.length + p4.length
      let p5 := inlineSub cl.fsm eL baseL none (some tmp2)
      let p6 := [.copy vLen (eL 0)] ++
        emitPowLenPlusTwo tmp1 tmp3 tmp4 l.outputDegree ++
        [.arith .mul addrBase tmp2 tmp1]
      p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6)
    (fun w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4 instr hmem => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.length_append, List.length_cons, List.length_nil, emitPowLenPlusTwo_length,
        inlineSub_length] at hmem ⊢
      have hpowMem : ∀ (dst b0 t0 : Fin w) (ex : ℕ) (x : FlatInstr w),
          x ∈ emitPowLenPlusTwo dst b0 t0 ex →
          match x with | .branchZero _ _ => False | .jump _ => False | _ => True := by
        intro dst b0 t0 ex x hx
        simp only [emitPowLenPlusTwo, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_replicate] at hx
        rcases hx with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> trivial
      rcases hmem with ((((h1 | (rfl | rfl)) | h3) | (rfl | rfl | rfl)) | h5) | ((rfl | h6) | rfl)
      · have h := hpowMem _ _ _ _ instr h1; cases instr <;> first | exact h | trivial
      · trivial
      · trivial
      · have h := hpowMem _ _ _ _ instr h3; cases instr <;> first | exact h | trivial
      · trivial
      · trivial
      · trivial
      · have ht := inlineSub_targets_le cl.fsm eL _ none (some tmp2) instr h5
        cases instr <;> first | omega | exact ht | trivial
      · trivial
      · have h := hpowMem _ _ _ _ instr h6; cases instr <;> first | exact h | trivial
      · trivial)
    (max 2 (max (k + l.outputDegree + 2) (max (k + d + 2) (reqExp * cl.wordExp))))
    (max (Nat.clog 2 (4 + d + 4 + (k + d) + 4 + l.outputDegree + 14)) (reqExp * cl.stepExp) + 2)
    (l.outputDegree + 1)
    (d + 1)
    (k + l.outputDegree + 1)
    (fun t pos => l.eval t ((pos % (t.length + 2) ^ (k + d)) / (t.length + 2) ^ d))
    (fun t pos => pos % (t.length + 2) ^ d)
    (fun t pos =>
      (((pos % (t.length + 2) ^ (k + d)) / (t.length + 2) ^ d) % (t.length + 2) ^ k) *
        (t.length + 2) ^ l.outputDegree)
    (by
      intro w eL vLen outPos addrBase tmp1 tmp2 tmp3 tmp4
        hvlE hopE habE ht1E ht2E ht3E ht4E hnd prog t pos B hlen hpos hslice
      have hB : 2 ≤ B := by omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      obtain ⟨⟨hvl_op, hvl_ab, hvl_t1, hvl_t2, hvl_t3, hvl_t4⟩,
        ⟨hop_ab, hop_t1, hop_t2, hop_t3, hop_t4⟩,
        ⟨hab_t1, hab_t2, hab_t3, hab_t4⟩,
        ⟨ht1_t2, ht1_t3, ht1_t4⟩,
        ⟨ht2_t3, ht2_t4⟩,
        ⟨ht3_t4, _⟩⟩ := hnd
      let sWord := max 2 (max (k + l.outputDegree + 2) (max (k + d + 2) (reqExp * cl.wordExp)))
      let bnd := B ^ sWord
      have h0_lt : ∀ r : Fin w, (0 : ℕ) < bnd := fun _ => Nat.pow_pos (by omega)
      have hB_lt : B < bnd :=
        (Nat.pow_one B).symm.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hlen2_lt : t.length + 2 < bnd := by omega
      have hpos_lt : pos < bnd := by omega
      have hpowD_lt : (t.length + 2) ^ d < bnd :=
        (Nat.pow_le_pow_left hlen d).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hpowKD_lt : (t.length + 2) ^ (k + d) < bnd :=
        (Nat.pow_le_pow_left hlen _).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hpowL_lt : (t.length + 2) ^ l.outputDegree < bnd :=
        (Nat.pow_le_pow_left hlen _).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hs12345 := hslice.append_left
      have hs6 := hslice.append_right
      have hs1234 := hs12345.append_left
      have hs5 := hs12345.append_right
      have hs123 := hs1234.append_left
      have hs4 := hs1234.append_right
      have hs12 := hs123.append_left
      have hs3 := hs123.append_right
      have hs1 := hs12.append_left
      have hs2 := hs12.append_right
      -- p1: tmp1 := (len+2)^d
      obtain ⟨r1, hrun1, hr1_t1, hr1_pres⟩ := emitPowLenPlusTwo_runs (len := t.length) (bit := t.read)
        (pos := pos) ht1_t3 ht1_t4 ht3_t4 d hs1 h0_lt hlen2_lt hpowD_lt
      have hb1 : ∀ r, r1 r < bnd := fun r => by
        have := hrun1.2 (4 + d) (le_refl _) r; simpa [hrun1.1] using this
      -- p2: outPos := pos % (len+2)^d
      let oPos := pos % (t.length + 2) ^ d
      have hoPos_lt_pow : oPos < (t.length + 2) ^ d := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hoPos_lt_b : oPos < bnd := hoPos_lt_pow.trans hpowD_lt
      have hp2_0 : prog[4 + d]? = some (.loadPos tmp3) := by
        simpa [emitPowLenPlusTwo_length] using hs2.cons_head
      have hp2_1 : prog[4 + d + 1]? = some (.arith .mod outPos tmp3 tmp1) := by
        simpa [emitPowLenPlusTwo_length] using hs2.cons_tail.cons_head
      let r2 := Function.update r1 tmp3 pos
      let r3 := Function.update r2 outPos oPos
      have hb2 : ∀ r, r2 r < bnd := update_lt_bound hb1 hpos_lt
      have hb3 : ∀ r, r3 r < bnd := update_lt_bound hb2 hoPos_lt_b
      have hr2_t3 : r2 tmp3 = pos := by simp [r2]
      have hr2_t1 : r2 tmp1 = (t.length + 2) ^ d := by
        simp only [r2, Function.update_of_ne ht1_t3]; exact hr1_t1
      have hrun2a : RunsProg prog t.length t.read pos bnd (4 + d) (4 + d + 1) 1 r1 r2 :=
        RunsProg.single hp2_0 hb1 hb2
      have hrun2b : RunsProg prog t.length t.read pos bnd (4 + d + 1) (4 + d + 2) 1 r2 r3 := by
        simpa [FlatInstr.exec, Arith.eval, hr2_t3, hr2_t1, r3, oPos] using
          RunsProg.single hp2_1 hb2 (by simpa [FlatInstr.exec, Arith.eval, hr2_t3, hr2_t1, oPos] using hb3)
      -- p3: tmp2 := (len+2)^(k+d)
      have hs3' : SliceAt prog (emitPowLenPlusTwo tmp2 tmp3 tmp4 (k + d)) (4 + d + 2) :=
        hs3.cast_base (by simp only [List.length_append, List.length_cons, List.length_nil, emitPowLenPlusTwo_length]; omega)
      obtain ⟨r4, hrun3, hr4_t2, hr4_pres⟩ := emitPowLenPlusTwo_runs (len := t.length) (bit := t.read)
        (pos := pos) ht2_t3 ht2_t4 ht3_t4 (k + d) hs3' hb3 hlen2_lt hpowKD_lt
      have hb4 : ∀ r, r4 r < bnd := fun r => by
        have := hrun3.2 (4 + (k + d)) (le_refl _) r; rw [hrun3.1] at this; exact this
      have hr4_t1 : r4 tmp1 = (t.length + 2) ^ d := by
        rw [hr4_pres tmp1 ht1_t2 ht1_t3 ht1_t4]
        simp [r3, Function.update_of_ne (Ne.symm hop_t1), hr2_t1]
      have hr4_op : r4 outPos = oPos := by
        rw [hr4_pres outPos hop_t2 hop_t3 hop_t4]; simp [r3]
      -- p4: tmp3 := pos % (len+2)^(k+d); tmp2 := tmp3 / tmp1 = req
      let p4Base := 4 + d + 2 + (4 + (k + d))
      have hs4' : SliceAt prog [.loadPos tmp3, .arith .mod tmp3 tmp3 tmp2,
          .arith .div tmp2 tmp3 tmp1] p4Base :=
        hs4.cast_base (by simp only [p4Base, List.length_append, List.length_cons, List.length_nil,
          emitPowLenPlusTwo_length]; omega)
      let remKD := pos % (t.length + 2) ^ (k + d)
      let req := remKD / (t.length + 2) ^ d
      have hrem_lt_pow : remKD < (t.length + 2) ^ (k + d) := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hrem_lt_b : remKD < bnd := hrem_lt_pow.trans hpowKD_lt
      have hreq_lt_powK : req < (t.length + 2) ^ k := by
        apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr
        rw [← Nat.pow_add]
        exact hrem_lt_pow
      have hreq_modK : req % (t.length + 2) ^ k = req := Nat.mod_eq_of_lt hreq_lt_powK
      have hreq_lt_B : req < B ^ k := hreq_lt_powK.trans_le (Nat.pow_le_pow_left hlen k)
      have hreq_lt_b : req < bnd :=
        (Nat.div_le_self remKD _).trans_lt hrem_lt_b
      let r5 := Function.update r4 tmp3 pos
      let r6 := Function.update r5 tmp3 remKD
      let r7 := Function.update r6 tmp2 req
      have hb5 : ∀ r, r5 r < bnd := update_lt_bound hb4 hpos_lt
      have hb6 : ∀ r, r6 r < bnd := update_lt_bound hb5 hrem_lt_b
      have hb7 : ∀ r, r7 r < bnd := update_lt_bound hb6 hreq_lt_b
      have hr5_t3 : r5 tmp3 = pos := by simp [r5]
      have hr5_t2 : r5 tmp2 = (t.length + 2) ^ (k + d) := by
        simp only [r5, Function.update_of_ne ht2_t3]; exact hr4_t2
      have hr6_t3 : r6 tmp3 = remKD := by simp [r6]
      have hr6_t1 : r6 tmp1 = (t.length + 2) ^ d := by
        simp [r6, r5, Function.update_of_ne ht1_t3, hr4_t1]
      have hrun4a : RunsProg prog t.length t.read pos bnd p4Base (p4Base + 1) 1 r4 r5 :=
        RunsProg.single hs4'.cons_head hb4 hb5
      have hrun4b : RunsProg prog t.length t.read pos bnd (p4Base + 1) (p4Base + 2) 1 r5 r6 := by
        simpa [FlatInstr.exec, Arith.eval, hr5_t3, hr5_t2, r6, remKD] using
          RunsProg.single hs4'.cons_tail.cons_head hb5 (by
            simpa [FlatInstr.exec, Arith.eval, hr5_t3, hr5_t2, remKD] using hb6)
      have hrun4c : RunsProg prog t.length t.read pos bnd (p4Base + 2) (p4Base + 3) 1 r6 r7 := by
        simpa [FlatInstr.exec, Arith.eval, hr6_t3, hr6_t1, r7, req] using
          RunsProg.single hs4'.cons_tail.cons_tail.cons_head hb6 (by
            simpa [FlatInstr.exec, Arith.eval, hr6_t3, hr6_t1, req] using hb7)
      -- p5: run l at req (eL is still all 0!)
      have hr7_eL : r7 ∘ eL = (fun _ => 0) := by
        funext i
        have h1 : eL i ≠ tmp1 := fun h => ht1E ⟨i, h⟩
        have h2 : eL i ≠ tmp2 := fun h => ht2E ⟨i, h⟩
        have h3 : eL i ≠ tmp3 := fun h => ht3E ⟨i, h⟩
        have h4 : eL i ≠ tmp4 := fun h => ht4E ⟨i, h⟩
        have h5 : eL i ≠ outPos := fun h => hopE ⟨i, h⟩
        simp only [Function.comp_apply, r7, r6, r5, Function.update_of_ne h2,
          Function.update_of_ne h3]
        rw [hr4_pres (eL i) h2 h3 h4]
        simp only [r3, r2, Function.update_of_ne h5, Function.update_of_ne h3]
        exact hr1_pres (eL i) h1 h3 h4
      have hlenR : t.length + 2 ≤ B ^ reqExp :=
        hlen.trans ((Nat.pow_one B).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      have hreq2 : req + 2 ≤ B ^ reqExp := add_two_le_pow_succ hB hreq_lt_B
      obtain ⟨sL, hsL, lEnd, hlRun, hlVal⟩ := cl.evaluates t req (B ^ reqExp) hlenR hreq2
      have hbdL : (B ^ reqExp) ^ cl.wordExp ≤ bnd := by
        rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hr7_t2 : r7 tmp2 = req := by simp [r7]
      have hlRun' : cl.fsm.RunsTo ((none : Option (Fin w)).elim t.length r7) t.read
          ((some tmp2).elim pos r7) bnd sL (r7 ∘ eL) lEnd := by
        simpa [hr7_eL, hr7_t2] using ⟨hlRun.1.mono_bound hbdL, hlRun.2⟩
      let p5Base := p4Base + 3
      have hbaseL : (emitPowLenPlusTwo tmp1 tmp3 tmp4 d).length +
          ([FlatInstr.loadPos tmp3, FlatInstr.arith .mod outPos tmp3 tmp1] : List (FlatInstr w)).length +
          (emitPowLenPlusTwo tmp2 tmp3 tmp4 (k + d)).length +
          ([FlatInstr.loadPos tmp3, FlatInstr.arith .mod tmp3 tmp3 tmp2,
            FlatInstr.arith .div tmp2 tmp3 tmp1] : List (FlatInstr w)).length = p5Base := by
        simp only [p5Base, p4Base, emitPowLenPlusTwo_length, List.length_cons, List.length_nil]
      have hs5' : SliceAt prog (inlineSub cl.fsm eL p5Base none (some tmp2)) p5Base := by
        rw [← hbaseL]
        exact hs5.cast_base (by simp only [p5Base, p4Base, List.length_append, List.length_cons,
          List.length_nil, emitPowLenPlusTwo_length]; omega)
      obtain ⟨r8, hrun5, hr8_eL, hr8_pres⟩ := inlineSub_runs cl.validTargets eL p5Base
        none (some tmp2) (by simp) (by intro pr h; cases h; exact ht2E) hs5' hb7 hlRun'
      have hb8 : ∀ r, r8 r < bnd := fun r => by
        have := hrun5.2 sL (le_refl _) r; rw [hrun5.1] at this; exact this
      have hr8_l0 : r8 (eL 0) = l.eval t req := by
        have := congrFun hr8_eL 0; simpa [hlVal] using this
      have hr8_t2 : r8 tmp2 = req := by rw [hr8_pres tmp2 ht2E]; exact hr7_t2
      have hr8_op : r8 outPos = oPos := by
        rw [hr8_pres outPos hopE]
        simp [r7, r6, r5, Function.update_of_ne hop_t2, Function.update_of_ne hop_t3, hr4_op]
      -- p6: copy vLen (eL 0), pow tmp1 (l.outputDegree), mul addrBase tmp2 tmp1
      let p6Base := p5Base + cl.fsm.prog.length
      have hs6' : SliceAt prog (([.copy vLen (eL 0)] ++
          emitPowLenPlusTwo tmp1 tmp3 tmp4 l.outputDegree) ++ [.arith .mul addrBase tmp2 tmp1])
          p6Base :=
        hs6.cast_base (by simp only [p6Base, p5Base, p4Base, List.length_append, List.length_cons,
          List.length_nil, emitPowLenPlusTwo_length, inlineSub_length]; omega)
      have hs6_ab := hs6'.append_left
      have hs6_mul := hs6'.append_right
      have hs6_a := hs6_ab.append_left
      have hs6_pow := hs6_ab.append_right
      let r9 := Function.update r8 vLen (l.eval t req)
      have hb9 : ∀ r, r9 r < bnd := update_lt_bound hb8 (by rw [← hr8_l0]; exact hb8 _)
      have hrun6a : RunsProg prog t.length t.read pos bnd p6Base (p6Base + 1) 1 r8 r9 := by
        simpa [FlatInstr.exec, hr8_l0, r9] using
          RunsProg.single hs6_a.single hb8 (by simpa [FlatInstr.exec, hr8_l0] using hb9)
      obtain ⟨r10, hrun6pow, hr10_t1, hr10_pres⟩ := emitPowLenPlusTwo_runs (len := t.length)
        (bit := t.read) (pos := pos) ht1_t3 ht1_t4 ht3_t4 l.outputDegree hs6_pow hb9 hlen2_lt hpowL_lt
      have hb10 : ∀ r, r10 r < bnd := fun r => by
        have := hrun6pow.2 (4 + l.outputDegree) (le_refl _) r; rw [hrun6pow.1] at this; exact this
      have hr10_t2 : r10 tmp2 = req := by
        rw [hr10_pres tmp2 (Ne.symm ht1_t2) ht2_t3 ht2_t4]
        simp [r9, Function.update_of_ne (Ne.symm hvl_t2), hr8_t2]
      have hr10_vl : r10 vLen = l.eval t req := by
        rw [hr10_pres vLen hvl_t1 hvl_t3 hvl_t4]; simp [r9]
      have hr10_op : r10 outPos = oPos := by
        rw [hr10_pres outPos hop_t1 hop_t3 hop_t4]
        simp [r9, Function.update_of_ne (Ne.symm hvl_op), hr8_op]
      let addr := req * (t.length + 2) ^ l.outputDegree
      have hvl_lt : l.eval t req < (t.length + 2) ^ l.outputDegree := l.eval_lt t req
      have haddr_vl_lt : addr + l.eval t req < (t.length + 2) ^ (k + l.outputDegree) := by
        rw [Nat.pow_add]
        calc addr + l.eval t req
          < req * (t.length + 2) ^ l.outputDegree + (t.length + 2) ^ l.outputDegree :=
            Nat.add_lt_add_left hvl_lt _
          _ = (req + 1) * (t.length + 2) ^ l.outputDegree := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ (t.length + 2) ^ k * (t.length + 2) ^ l.outputDegree :=
            Nat.mul_le_mul_right _ hreq_lt_powK
      have haddr_vl_B : addr + l.eval t req < B ^ (k + l.outputDegree) :=
        haddr_vl_lt.trans_le (Nat.pow_le_pow_left hlen _)
      have haddr_lt_b : addr < bnd :=
        (Nat.le_add_right addr _).trans_lt (haddr_vl_B.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      let r11 := Function.update r10 addrBase addr
      have hb11 : ∀ r, r11 r < bnd := update_lt_bound hb10 haddr_lt_b
      have hmul_get : prog[p6Base + 1 + (4 + l.outputDegree)]? =
          some (.arith .mul addrBase tmp2 tmp1) :=
        (hs6_mul.cast_base (by
          simp only [List.length_append, List.length_singleton, emitPowLenPlusTwo_length]; omega)).single
      have hrun6mul : RunsProg prog t.length t.read pos bnd
          (p6Base + 1 + (4 + l.outputDegree)) (p6Base + 1 + (4 + l.outputDegree) + 1) 1 r10 r11 := by
        simpa [FlatInstr.exec, Arith.eval, hr10_t2, hr10_t1, r11, addr] using
          RunsProg.single hmul_get hb10 (by simpa [FlatInstr.exec, Arith.eval, hr10_t2, hr10_t1, addr] using hb11)
      have hrun1' : RunsProg prog t.length t.read pos bnd 0 (4 + d) (4 + d) (fun _ => 0) r1 := by
        simpa [Nat.zero_add] using hrun1
      have hrun6pow' : RunsProg prog t.length t.read pos bnd (p6Base + 1)
          (p6Base + 1 + (4 + l.outputDegree)) (4 + l.outputDegree) r9 r10 := by
        simpa [List.length_singleton] using hrun6pow
      have htot := ((((((hrun1'.trans hrun2a).trans hrun2b).trans hrun3).trans
        ((hrun4a.trans hrun4b).trans hrun4c)).trans hrun5).trans
        ((hrun6a.trans hrun6pow').trans hrun6mul))
      have hsL_le : sL ≤ B ^ (reqExp * cl.stepExp) := by simpa [← Nat.pow_mul] using hsL
      have hsConst : 4 + d + 1 + 1 + (4 + (k + d)) + (1 + 1 + 1) + (1 + (4 + l.outputDegree) + 1) ≤
          B ^ Nat.clog 2 (4 + d + 4 + (k + d) + 4 + l.outputDegree + 14) :=
        (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_left hB _) |>.trans' (by omega)
      have hsteps : 4 + d + 1 + 1 + (4 + (k + d)) + (1 + 1 + 1) + sL +
            (1 + (4 + l.outputDegree) + 1) ≤
          B ^ (max (Nat.clog 2 (4 + d + 4 + (k + d) + 4 + l.outputDegree + 14))
            (reqExp * cl.stepExp) + 2) := by
        have hsum := add_le_pow_max_succ hB hsConst hsL_le
        have hmono : B ^ (max (Nat.clog 2 (4 + d + 4 + (k + d) + 4 + l.outputDegree + 14))
              (reqExp * cl.stepExp) + 1) ≤
            B ^ (max (Nat.clog 2 (4 + d + 4 + (k + d) + 4 + l.outputDegree + 14))
              (reqExp * cl.stepExp) + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      refine ⟨4 + d + 1 + 1 + (4 + (k + d)) + (1 + 1 + 1) + sL + (1 + (4 + l.outputDegree) + 1),
        hsteps, r11, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hlenP : (emitPowLenPlusTwo tmp1 tmp3 tmp4 d ++
            [FlatInstr.loadPos tmp3, FlatInstr.arith .mod outPos tmp3 tmp1] ++
            emitPowLenPlusTwo tmp2 tmp3 tmp4 (k + d) ++
            [FlatInstr.loadPos tmp3, FlatInstr.arith .mod tmp3 tmp3 tmp2, FlatInstr.arith .div tmp2 tmp3 tmp1] ++
            inlineSub cl.fsm eL
              ((emitPowLenPlusTwo tmp1 tmp3 tmp4 d).length +
                ([FlatInstr.loadPos tmp3, FlatInstr.arith .mod outPos tmp3 tmp1] : List (FlatInstr w)).length +
                (emitPowLenPlusTwo tmp2 tmp3 tmp4 (k + d)).length +
                ([FlatInstr.loadPos tmp3, FlatInstr.arith .mod tmp3 tmp3 tmp2,
                  FlatInstr.arith .div tmp2 tmp3 tmp1] : List (FlatInstr w)).length)
              none (some tmp2) ++
            ([FlatInstr.copy vLen (eL 0)] ++
              emitPowLenPlusTwo tmp1 tmp3 tmp4 l.outputDegree ++
              [FlatInstr.arith .mul addrBase tmp2 tmp1])).length = p6Base + 1 + (4 + l.outputDegree) + 1 := by
          simp only [p6Base, p5Base, p4Base, List.length_append, List.length_cons, List.length_nil,
            emitPowLenPlusTwo_length, inlineSub_length]; omega
        change RunsProg prog t.length t.read pos bnd 0 _ _ _ _
        rw [hlenP]; exact htot
      · simp [r11, Function.update_of_ne hvl_ab, hr10_vl, req, remKD]
      · simp [r11, Function.update_of_ne hop_ab, hr10_op, oPos]
      · simp only [r11, Function.update_self, addr]
        rw [hreq_modK]
      · exact add_two_le_pow_succ hB (hvl_lt.trans_le (Nat.pow_le_pow_left hlen _))
      · exact add_two_le_pow_succ hB (hoPos_lt_pow.trans_le (Nat.pow_le_pow_left hlen d))
      · rw [hreq_modK]; exact add_two_le_pow_succ hB haddr_vl_B)
    (.pullbackIndexed k d outer l b)
    (by intro t pos; simp [Query.eval, Query.requestAddress])

def compileReindex {outer index : Query}
    (co : CompiledQuery outer) (ci : CompiledQuery index) :
    CompiledQuery (.reindex outer index) := by
  let wI := ci.fsm.words + 1
  let wO := co.fsm.words + 1
  let totalW := 2 + wI + wO
  let words := totalW - 1
  have htw : words + 1 = totalW := by omega
  let rOut : Fin (words + 1) := ⟨0, by omega⟩
  let rIdx : Fin (words + 1) := ⟨1, by omega⟩
  let eI : Fin wI ↪ Fin (words + 1) := shiftEmb 2 (by omega)
  let eO : Fin wO ↪ Fin (words + 1) := shiftEmb (2 + wI) (by omega)
  let p1 := inlineSub ci.fsm eI 0 none none
  let p2 : List (FlatInstr (words + 1)) := [.copy rIdx (eI 0)]
  let p3 := inlineSub co.fsm eO (p1.length + 1) none (some rIdx)
  let p4 : List (FlatInstr (words + 1)) := [.copy rOut (eO 0)]
  let fsm : FlatFSM := ⟨words, p1 ++ p2 ++ p3 ++ p4⟩
  let oBaseExp := index.outputDegree + 1
  let wordExp := max 1 (max ci.wordExp (oBaseExp * co.wordExp))
  let stepExp := max ci.stepExp (oBaseExp * co.stepExp) + 2
  have hvalid : fsm.ValidTargets := by
    intro instr hmem
    simp only [fsm, List.mem_append, List.mem_singleton, List.length_append,
      List.length_singleton, p1, p2, p3, p4, inlineSub_length] at hmem ⊢
    rcases hmem with ((h1 | rfl) | h3) | rfl
    · have ht := inlineSub_targets_le ci.fsm eI 0 none none instr h1
      cases instr <;> first | omega | exact ht | trivial
    · trivial
    · have ht := inlineSub_targets_le co.fsm eO _ none (some rIdx) instr h3
      cases instr <;> first | omega | exact ht | trivial
    · trivial
  refine ⟨fsm, hvalid, wordExp, by omega, stepExp, ?_⟩
  intro t pos B hlen hpos
  have hB : 2 ≤ B := by omega
  let bnd := B ^ wordExp
  have h0_lt : ∀ r : Fin (words + 1), (0 : ℕ) < bnd := fun _ => Nat.pow_pos (by omega)
  have hslice := SliceAt.refl fsm.prog
  have hs123 := hslice.append_left
  have hs4 := hslice.append_right
  have hs12 := hs123.append_left
  have hs3 := hs123.append_right
  have hs1 := hs12.append_left
  have hs2 := hs12.append_right
  obtain ⟨sI, hsI, iEnd, hiRun, hiVal⟩ := ci.evaluates t pos B hlen hpos
  have hiRun' : ci.fsm.RunsTo ((none : Option (Fin (words + 1))).elim t.length (fun _ => 0)) t.read
      ((none : Option (Fin (words + 1))).elim pos (fun _ => 0)) bnd sI ((fun _ => 0) ∘ eI) iEnd :=
    ⟨hiRun.1.mono_bound (Nat.pow_le_pow_right (by omega) (by omega)), hiRun.2⟩
  obtain ⟨r1, hrun1, hr1_eI, hr1_pres⟩ := inlineSub_runs ci.validTargets eI 0 none none
    (by simp) (by simp) hs1 h0_lt hiRun'
  have hb1 : ∀ r, r1 r < bnd := fun r => by
    have := hrun1.2 sI (le_refl _) r; simpa [hrun1.1] using this
  have hr1_i0 : r1 (eI 0) = index.eval t pos := by
    have := congrFun hr1_eI 0; simpa [hiVal] using this
  let r2 := Function.update r1 rIdx (index.eval t pos)
  have hb2 : ∀ r, r2 r < bnd := update_lt_bound hb1 (by rw [← hr1_i0]; exact hb1 _)
  rw [Nat.zero_add] at hrun1
  have hrun2 : RunsProg fsm.prog t.length t.read pos bnd ci.fsm.prog.length (ci.fsm.prog.length + 1)
      1 r1 r2 := by
    have hget : fsm.prog[ci.fsm.prog.length]? = some (.copy rIdx (eI 0)) :=
      (hs2.cast_base (by simp only [p1, p2, inlineSub_length]; omega)).single
    simpa [FlatInstr.exec, hr1_i0, r2] using
      RunsProg.single hget hb1 (by simpa [FlatInstr.exec, hr1_i0] using hb2)
  have hr2_eO : r2 ∘ eO = (fun _ => 0) := by
    funext j
    have hne : eO j ≠ rIdx := fun h => by
      have hv : 2 + wI + j.val = 1 := congrArg Fin.val h; omega
    have hnotI : eO j ∉ Set.range eI := by
      rintro ⟨i, hi⟩; exact disj_shiftEmb (by omega) i j hi
    simp only [Function.comp_apply, r2, Function.update_of_ne hne]
    exact hr1_pres (eO j) hnotI
  have hidx_lt : index.eval t pos < B ^ index.outputDegree :=
    (index.eval_lt t pos).trans_le (Nat.pow_le_pow_left hlen _)
  have hlenO : t.length + 2 ≤ B ^ oBaseExp :=
    hlen.trans ((Nat.pow_one B).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  have hposO : index.eval t pos + 2 ≤ B ^ oBaseExp := add_two_le_pow_succ hB hidx_lt
  obtain ⟨sO, hsO, oEnd, hoRun, hoVal⟩ := co.evaluates t (index.eval t pos) (B ^ oBaseExp) hlenO hposO
  have hbdO : (B ^ oBaseExp) ^ co.wordExp ≤ bnd := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hr2_idx : r2 rIdx = index.eval t pos := by simp [r2]
  have hoRun' : co.fsm.RunsTo ((none : Option (Fin (words + 1))).elim t.length r2) t.read
      ((some rIdx).elim pos r2) bnd sO (r2 ∘ eO) oEnd := by
    simpa [hr2_eO, hr2_idx] using ⟨hoRun.1.mono_bound hbdO, hoRun.2⟩
  have hs3' : SliceAt fsm.prog (inlineSub co.fsm eO (ci.fsm.prog.length + 1) none (some rIdx))
      (ci.fsm.prog.length + 1) := by
    have h3eq : p3 = inlineSub co.fsm eO (ci.fsm.prog.length + 1) none (some rIdx) := by
      simp only [p3, p1, inlineSub_length]
    rw [← h3eq]
    exact hs3.cast_base (by simp only [p1, p2, List.length_append, List.length_singleton, inlineSub_length]; omega)
  obtain ⟨r3, hrun3, hr3_eO, _⟩ := inlineSub_runs co.validTargets eO (ci.fsm.prog.length + 1)
    none (some rIdx) (by simp)
    (by intro pr h; cases h; exact not_mem_range_shiftEmb (Or.inl (by simp [rIdx]; omega)))
    hs3' hb2 hoRun'
  have hb3 : ∀ r, r3 r < bnd := fun r => by
    have := hrun3.2 sO (le_refl _) r; simpa [hrun3.1] using this
  let r4 := Function.update r3 rOut (r3 (eO 0))
  have hb4 : ∀ r, r4 r < bnd := update_lt_bound hb3 (hb3 _)
  have hget4 : fsm.prog[ci.fsm.prog.length + 1 + co.fsm.prog.length]? = some (.copy rOut (eO 0)) :=
    (hs4.cast_base (by
      simp only [p1, p2, p3, p4, List.length_append, List.length_singleton, inlineSub_length]; omega)).single
  have hrun4 := RunsProg.single (len := t.length) (bit := t.read) (pos := pos) hget4 hb3 hb4
  have htot : RunsProg fsm.prog t.length t.read pos bnd 0 fsm.prog.length (sI + 1 + sO + 1)
      (fun _ => 0) r4 := by
    have hlenF : fsm.prog.length = ci.fsm.prog.length + 1 + co.fsm.prog.length + 1 := by
      simp only [fsm, p1, p2, p3, p4, List.length_append, List.length_singleton, inlineSub_length]
    rw [hlenF]
    exact ((hrun1.trans hrun2).trans hrun3).trans hrun4
  obtain ⟨s', hs'_le, hrunsTo⟩ := FlatFSM.runsTo_of_validTargets hvalid htot
  have hsO_le : sO ≤ B ^ (oBaseExp * co.stepExp) := by simpa [← Nat.pow_mul] using hsO
  have hs12_le := add_le_pow_max_succ hB hsI hsO_le
  have h2_le : 2 ≤ B ^ (max ci.stepExp (oBaseExp * co.stepExp) + 1) :=
    hB.trans ((Nat.pow_one B).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  have hst : sI + 1 + sO + 1 ≤ B ^ stepExp := by
    have h := add_le_pow_max_succ hB hs12_le h2_le
    simp only [max_self, Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl] at h
    dsimp only [stepExp]
    omega
  refine ⟨s', hs'_le.trans hst, r4, hrunsTo, ?_⟩
  have : rOut = 0 := Fin.ext rfl
  rw [← this]
  simp only [r4, Function.update_self]
  have := congrFun hr3_eO 0
  simpa [hoVal, Query.eval] using this

def compileArithAt (op : Arith) {l r : Query}
    (cl : CompiledQuery l) (cr : CompiledQuery r) :
    CompiledQuery (.arithAt op l r) := by
  let wL := cl.fsm.words + 1
  let wR := cr.fsm.words + 1
  let totalW := 3 + wL + wR
  let words := totalW - 1
  have htw : words + 1 = totalW := by omega
  let rOut : Fin (words + 1) := ⟨0, by omega⟩
  let rL : Fin (words + 1) := ⟨1, by omega⟩
  let rR : Fin (words + 1) := ⟨2, by omega⟩
  let eL : Fin wL ↪ Fin (words + 1) := shiftEmb 3 (by omega)
  let eR : Fin wR ↪ Fin (words + 1) := shiftEmb (3 + wL) (by omega)
  let p1 := inlineSub cl.fsm eL 0 none none
  let p2 : List (FlatInstr (words + 1)) := [.copy rL (eL 0)]
  let p3 := inlineSub cr.fsm eR (p1.length + 1) none none
  let p4 : List (FlatInstr (words + 1)) := [.copy rR (eR 0), .arith op rOut rL rR]
  let fsm : FlatFSM := ⟨words, p1 ++ p2 ++ p3 ++ p4⟩
  let resDeg := 2 * (max l.outputDegree r.outputDegree + 1)
  let wordExp := max 1 (max resDeg (max cl.wordExp cr.wordExp))
  let stepExp := max cl.stepExp cr.stepExp + 3
  have hvalid : fsm.ValidTargets := by
    intro instr hmem
    simp only [fsm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.length_append, List.length_cons, List.length_nil, p1, p2, p3, p4,
      inlineSub_length] at hmem ⊢
    rcases hmem with ((h1 | rfl) | h3) | (rfl | rfl)
    · have ht := inlineSub_targets_le cl.fsm eL 0 none none instr h1
      cases instr <;> first | omega | exact ht | trivial
    · trivial
    · have ht := inlineSub_targets_le cr.fsm eR _ none none instr h3
      cases instr <;> first | omega | exact ht | trivial
    · trivial
    · trivial
  refine ⟨fsm, hvalid, wordExp, by omega, stepExp, ?_⟩
  intro t pos B hlen hpos
  have hB : 2 ≤ B := by omega
  let bnd := B ^ wordExp
  have h0_lt : ∀ r : Fin (words + 1), (0 : ℕ) < bnd := fun _ => Nat.pow_pos (by omega)
  have hslice := SliceAt.refl fsm.prog
  have hs123 := hslice.append_left
  have hs4 := hslice.append_right
  have hs12 := hs123.append_left
  have hs3 := hs123.append_right
  have hs1 := hs12.append_left
  have hs2 := hs12.append_right
  obtain ⟨sL, hsL, lEnd, hlRun, hlVal⟩ := cl.evaluates t pos B hlen hpos
  have hlRun' : cl.fsm.RunsTo ((none : Option (Fin (words + 1))).elim t.length (fun _ => 0)) t.read
      ((none : Option (Fin (words + 1))).elim pos (fun _ => 0)) bnd sL ((fun _ => 0) ∘ eL) lEnd :=
    ⟨hlRun.1.mono_bound (Nat.pow_le_pow_right (by omega) (by omega)), hlRun.2⟩
  obtain ⟨r1, hrun1, hr1_eL, hr1_pres⟩ := inlineSub_runs cl.validTargets eL 0 none none
    (by simp) (by simp) hs1 h0_lt hlRun'
  have hb1 : ∀ r, r1 r < bnd := fun r => by
    have := hrun1.2 sL (le_refl _) r; simpa [hrun1.1] using this
  have hr1_l0 : r1 (eL 0) = l.eval t pos := by
    have := congrFun hr1_eL 0; simpa [hlVal] using this
  let r2 := Function.update r1 rL (l.eval t pos)
  have hb2 : ∀ r, r2 r < bnd := update_lt_bound hb1 (by rw [← hr1_l0]; exact hb1 _)
  rw [Nat.zero_add] at hrun1
  have hrun2 : RunsProg fsm.prog t.length t.read pos bnd cl.fsm.prog.length (cl.fsm.prog.length + 1)
      1 r1 r2 := by
    have hget : fsm.prog[cl.fsm.prog.length]? = some (.copy rL (eL 0)) :=
      (hs2.cast_base (by simp only [p1, p2, inlineSub_length]; omega)).single
    simpa [FlatInstr.exec, hr1_l0, r2] using
      RunsProg.single hget hb1 (by simpa [FlatInstr.exec, hr1_l0] using hb2)
  have hr2_eR : r2 ∘ eR = (fun _ => 0) := by
    funext j
    have hne : eR j ≠ rL := fun h => by
      have hv : 3 + wL + j.val = 1 := congrArg Fin.val h; omega
    have hnotL : eR j ∉ Set.range eL := by
      rintro ⟨i, hi⟩; exact disj_shiftEmb (by omega) i j hi
    simp only [Function.comp_apply, r2, Function.update_of_ne hne]
    exact hr1_pres (eR j) hnotL
  obtain ⟨sR, hsR, rEnd, hrRun, hrVal⟩ := cr.evaluates t pos B hlen hpos
  have hrRun' : cr.fsm.RunsTo ((none : Option (Fin (words + 1))).elim t.length r2) t.read
      ((none : Option (Fin (words + 1))).elim pos r2) bnd sR (r2 ∘ eR) rEnd := by
    simpa [hr2_eR] using ⟨hrRun.1.mono_bound (Nat.pow_le_pow_right (by omega) (by omega)), hrRun.2⟩
  have hs3' : SliceAt fsm.prog (inlineSub cr.fsm eR (cl.fsm.prog.length + 1) none none)
      (cl.fsm.prog.length + 1) := by
    have h3eq : p3 = inlineSub cr.fsm eR (cl.fsm.prog.length + 1) none none := by
      simp only [p3, p1, inlineSub_length]
    rw [← h3eq]
    exact hs3.cast_base (by simp only [p1, p2, List.length_append, List.length_singleton, inlineSub_length]; omega)
  obtain ⟨r3, hrun3, hr3_eR, hr3_pres⟩ := inlineSub_runs cr.validTargets eR (cl.fsm.prog.length + 1)
    none none (by simp) (by simp) hs3' hb2 hrRun'
  have hb3 : ∀ r, r3 r < bnd := fun r => by
    have := hrun3.2 sR (le_refl _) r; simpa [hrun3.1] using this
  have hr3_r0 : r3 (eR 0) = r.eval t pos := by
    have := congrFun hr3_eR 0; simpa [hrVal] using this
  have hr3_rL : r3 rL = l.eval t pos := by
    rw [hr3_pres rL (not_mem_range_shiftEmb (Or.inl (by simp [rL]; omega)))]; simp [r2]
  let p4Base := cl.fsm.prog.length + 1 + cr.fsm.prog.length
  have hs4' : SliceAt fsm.prog [.copy rR (eR 0), .arith op rOut rL rR] p4Base :=
    hs4.cast_base (by
      simp only [p4Base, p1, p2, p3, p4, List.length_append, List.length_singleton, inlineSub_length]; omega)
  let r4 := Function.update r3 rR (r.eval t pos)
  have hb4 : ∀ r, r4 r < bnd := update_lt_bound hb3 (by rw [← hr3_r0]; exact hb3 _)
  have hop_lt : op.eval (l.eval t pos) (r.eval t pos) < bnd := by
    have hq : (Query.arithAt op l r).eval t pos < (t.length + 2) ^ resDeg :=
      (Query.arithAt op l r).eval_lt t pos
    exact hq.trans_le ((Nat.pow_le_pow_left hlen resDeg).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  let r5 := Function.update r4 rOut (op.eval (l.eval t pos) (r.eval t pos))
  have hb5 : ∀ r, r5 r < bnd := update_lt_bound hb4 hop_lt
  have hr4_rL : r4 rL = l.eval t pos := by
    have hne : rL ≠ rR := by intro h; have := congrArg Fin.val h; simp [rL, rR] at this
    simp only [r4, Function.update_of_ne hne]; exact hr3_rL
  have hr4_rR : r4 rR = r.eval t pos := by simp [r4]
  have hrun4a : RunsProg fsm.prog t.length t.read pos bnd p4Base (p4Base + 1) 1 r3 r4 := by
    simpa [FlatInstr.exec, hr3_r0, r4] using
      RunsProg.single hs4'.cons_head hb3 (by simpa [FlatInstr.exec, hr3_r0] using hb4)
  have hrun4b : RunsProg fsm.prog t.length t.read pos bnd (p4Base + 1) (p4Base + 2) 1 r4 r5 := by
    simpa [FlatInstr.exec, hr4_rL, hr4_rR, r5] using
      RunsProg.single hs4'.cons_tail.cons_head hb4 (by simpa [FlatInstr.exec, hr4_rL, hr4_rR] using hb5)
  have htot : RunsProg fsm.prog t.length t.read pos bnd 0 fsm.prog.length (sL + 1 + sR + 2)
      (fun _ => 0) r5 := by
    have hlenF : fsm.prog.length = p4Base + 2 := by
      simp only [fsm, p4Base, p1, p2, p3, p4, List.length_append, List.length_cons,
        List.length_nil, inlineSub_length]
    rw [hlenF]
    simpa [Nat.add_assoc] using ((((hrun1.trans hrun2).trans hrun3).trans hrun4a).trans hrun4b)
  obtain ⟨s', hs'_le, hrunsTo⟩ := FlatFSM.runsTo_of_validTargets hvalid htot
  have hst : sL + 1 + sR + 2 ≤ B ^ stepExp := by
    let M := max cl.stepExp cr.stepExp
    have hM_pos : 1 ≤ B ^ M := Nat.one_le_pow _ _ (by omega)
    have hsL' : sL ≤ B ^ M := hsL.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
    have hsR' : sR ≤ B ^ M := hsR.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
    have h5 : 5 ≤ B ^ 3 := (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hB 3)
    calc sL + 1 + sR + 2 ≤ 5 * B ^ M := by omega
      _ ≤ B ^ 3 * B ^ M := Nat.mul_le_mul_right _ h5
      _ = B ^ (M + 3) := by rw [Nat.mul_comm, ← Nat.pow_add]
  refine ⟨s', hs'_le.trans hst, r5, hrunsTo, ?_⟩
  have : rOut = 0 := Fin.ext rfl
  rw [← this]; simp [r5, Query.eval]

def compileAddLengths {l r : Query}
    (cl : CompiledQuery l) (cr : CompiledQuery r) :
    CompiledQuery (.addLengths l r) := by
  let wL := cl.fsm.words + 1
  let wR := cr.fsm.words + 1
  let totalW := 4 + wL + wR
  let words := totalW - 1
  have htw : words + 1 = totalW := by omega
  let rOut : Fin (words + 1) := ⟨0, by omega⟩
  let rZero : Fin (words + 1) := ⟨1, by omega⟩
  let rL : Fin (words + 1) := ⟨2, by omega⟩
  let rR : Fin (words + 1) := ⟨3, by omega⟩
  let eL : Fin wL ↪ Fin (words + 1) := shiftEmb 4 (by omega)
  let eR : Fin wR ↪ Fin (words + 1) := shiftEmb (4 + wL) (by omega)
  let p0 : List (FlatInstr (words + 1)) := [.setConst rZero 0]
  let p1 := inlineSub cl.fsm eL 1 none (some rZero)
  let p2 : List (FlatInstr (words + 1)) := [.copy rL (eL 0)]
  let p3 := inlineSub cr.fsm eR (1 + p1.length + 1) none (some rZero)
  let p4 : List (FlatInstr (words + 1)) := [.copy rR (eR 0), .arith .add rOut rL rR]
  let fsm : FlatFSM := ⟨words, p0 ++ p1 ++ p2 ++ p3 ++ p4⟩
  let resDeg := max l.outputDegree r.outputDegree + 1
  let wordExp := max 1 (max resDeg (max cl.wordExp cr.wordExp))
  let stepExp := max cl.stepExp cr.stepExp + 3
  have hvalid : fsm.ValidTargets := by
    intro instr hmem
    simp only [fsm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.length_append, List.length_cons, List.length_nil, p0, p1, p2, p3, p4,
      inlineSub_length] at hmem ⊢
    rcases hmem with (((rfl | h1) | rfl) | h3) | (rfl | rfl)
    · trivial
    · have ht := inlineSub_targets_le cl.fsm eL 1 none (some rZero) instr h1
      cases instr <;> first | omega | exact ht | trivial
    · trivial
    · have ht := inlineSub_targets_le cr.fsm eR _ none (some rZero) instr h3
      cases instr <;> first | omega | exact ht | trivial
    · trivial
    · trivial
  refine ⟨fsm, hvalid, wordExp, by omega, stepExp, ?_⟩
  intro t pos B hlen hpos
  have hB : 2 ≤ B := by omega
  let bnd := B ^ wordExp
  have h0_lt : ∀ r : Fin (words + 1), (0 : ℕ) < bnd := fun _ => Nat.pow_pos (by omega)
  have hslice := SliceAt.refl fsm.prog
  have hs0123 := hslice.append_left
  have hs4 := hslice.append_right
  have hs012 := hs0123.append_left
  have hs3 := hs0123.append_right
  have hs01 := hs012.append_left
  have hs2 := hs012.append_right
  have hs0 := hs01.append_left
  have hs1 := hs01.append_right
  have hrun0 : RunsProg fsm.prog t.length t.read pos bnd 0 1 1 (fun _ => 0) (fun _ => 0) := by
    have hupd : Function.update (fun _ : Fin (words + 1) => (0 : ℕ)) rZero 0 = (fun _ => 0) := by
      funext j; by_cases h : j = rZero <;> simp [h]
    simpa [FlatInstr.exec, hupd] using
      RunsProg.single hs0.single h0_lt (by simpa [FlatInstr.exec, hupd] using h0_lt)
  obtain ⟨sL, hsL, lEnd, hlRun, hlVal⟩ := cl.evaluates t 0 B hlen (by omega)
  have hlRun' : cl.fsm.RunsTo ((none : Option (Fin (words + 1))).elim t.length (fun _ => 0)) t.read
      ((some rZero).elim pos (fun _ => 0)) bnd sL ((fun _ => 0) ∘ eL) lEnd :=
    ⟨hlRun.1.mono_bound (Nat.pow_le_pow_right (by omega) (by omega)), hlRun.2⟩
  obtain ⟨r1, hrun1, hr1_eL, hr1_pres⟩ := inlineSub_runs cl.validTargets eL 1 none (some rZero)
    (by simp) (by intro pr h; cases h; exact not_mem_range_shiftEmb (Or.inl (by simp [rZero])))
    hs1 h0_lt hlRun'
  have hb1 : ∀ r, r1 r < bnd := fun r => by
    have := hrun1.2 sL (le_refl _) r; simpa [hrun1.1] using this
  have hr1_l0 : r1 (eL 0) = l.eval t 0 := by
    have := congrFun hr1_eL 0; simpa [hlVal] using this
  let r2 := Function.update r1 rL (l.eval t 0)
  have hb2 : ∀ r, r2 r < bnd := update_lt_bound hb1 (by rw [← hr1_l0]; exact hb1 _)
  have hrun2 : RunsProg fsm.prog t.length t.read pos bnd (1 + cl.fsm.prog.length)
      (1 + cl.fsm.prog.length + 1) 1 r1 r2 := by
    have hget : fsm.prog[1 + cl.fsm.prog.length]? = some (.copy rL (eL 0)) :=
      (hs2.cast_base (by simp only [p0, p1, p2, List.length_append, List.length_singleton, inlineSub_length]; omega)).single
    simpa [FlatInstr.exec, hr1_l0, r2] using
      RunsProg.single hget hb1 (by simpa [FlatInstr.exec, hr1_l0] using hb2)
  have hr2_eR : r2 ∘ eR = (fun _ => 0) := by
    funext j
    have hne : eR j ≠ rL := fun h => by
      have hv : 4 + wL + j.val = 2 := congrArg Fin.val h; omega
    have hnotL : eR j ∉ Set.range eL := by
      rintro ⟨i, hi⟩; exact disj_shiftEmb (by omega) i j hi
    simp only [Function.comp_apply, r2, Function.update_of_ne hne]
    exact hr1_pres (eR j) hnotL
  have hr2_zero : r2 rZero = 0 := by
    have hne : rZero ≠ rL := by intro h; have := congrArg Fin.val h; simp [rZero, rL] at this
    simp only [r2, Function.update_of_ne hne]
    exact hr1_pres rZero (not_mem_range_shiftEmb (Or.inl (by simp [rZero])))
  obtain ⟨sR, hsR, rEnd, hrRun, hrVal⟩ := cr.evaluates t 0 B hlen (by omega)
  have hrRun' : cr.fsm.RunsTo ((none : Option (Fin (words + 1))).elim t.length r2) t.read
      ((some rZero).elim pos r2) bnd sR (r2 ∘ eR) rEnd := by
    simpa [hr2_eR, hr2_zero] using ⟨hrRun.1.mono_bound (Nat.pow_le_pow_right (by omega) (by omega)), hrRun.2⟩
  have hs3' : SliceAt fsm.prog (inlineSub cr.fsm eR (1 + cl.fsm.prog.length + 1) none (some rZero))
      (1 + cl.fsm.prog.length + 1) := by
    have h3eq : p3 = inlineSub cr.fsm eR (1 + cl.fsm.prog.length + 1) none (some rZero) := by
      simp only [p3, p1, inlineSub_length]
    rw [← h3eq]
    exact hs3.cast_base (by simp only [p0, p1, p2, List.length_append, List.length_singleton, inlineSub_length]; omega)
  obtain ⟨r3, hrun3, hr3_eR, hr3_pres⟩ := inlineSub_runs cr.validTargets eR
    (1 + cl.fsm.prog.length + 1) none (some rZero) (by simp)
    (by intro pr h; cases h; exact not_mem_range_shiftEmb (Or.inl (by simp [rZero]; omega)))
    hs3' hb2 hrRun'
  have hb3 : ∀ r, r3 r < bnd := fun r => by
    have := hrun3.2 sR (le_refl _) r; simpa [hrun3.1] using this
  have hr3_r0 : r3 (eR 0) = r.eval t 0 := by
    have := congrFun hr3_eR 0; simpa [hrVal] using this
  have hr3_rL : r3 rL = l.eval t 0 := by
    rw [hr3_pres rL (not_mem_range_shiftEmb (Or.inl (by simp [rL]; omega)))]; simp [r2]
  let p4Base := 1 + cl.fsm.prog.length + 1 + cr.fsm.prog.length
  have hs4' : SliceAt fsm.prog [.copy rR (eR 0), .arith .add rOut rL rR] p4Base :=
    hs4.cast_base (by
      simp only [p4Base, p0, p1, p2, p3, p4, List.length_append, List.length_singleton, inlineSub_length]; omega)
  let r4 := Function.update r3 rR (r.eval t 0)
  have hb4 : ∀ r, r4 r < bnd := update_lt_bound hb3 (by rw [← hr3_r0]; exact hb3 _)
  have hsum_lt : l.eval t 0 + r.eval t 0 < bnd := by
    have hq : (Query.addLengths l r).eval t 0 < (t.length + 2) ^ resDeg :=
      (Query.addLengths l r).eval_lt t 0
    exact hq.trans_le ((Nat.pow_le_pow_left hlen resDeg).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  let r5 := Function.update r4 rOut (l.eval t 0 + r.eval t 0)
  have hb5 : ∀ r, r5 r < bnd := update_lt_bound hb4 hsum_lt
  have hr4_rL : r4 rL = l.eval t 0 := by
    have hne : rL ≠ rR := by intro h; have := congrArg Fin.val h; simp [rL, rR] at this
    simp only [r4, Function.update_of_ne hne]; exact hr3_rL
  have hr4_rR : r4 rR = r.eval t 0 := by simp [r4]
  have hrun4a : RunsProg fsm.prog t.length t.read pos bnd p4Base (p4Base + 1) 1 r3 r4 := by
    simpa [FlatInstr.exec, hr3_r0, r4] using
      RunsProg.single hs4'.cons_head hb3 (by simpa [FlatInstr.exec, hr3_r0] using hb4)
  have hrun4b : RunsProg fsm.prog t.length t.read pos bnd (p4Base + 1) (p4Base + 2) 1 r4 r5 := by
    simpa [FlatInstr.exec, Arith.eval, hr4_rL, hr4_rR, r5] using
      RunsProg.single hs4'.cons_tail.cons_head hb4 (by
        simpa [FlatInstr.exec, Arith.eval, hr4_rL, hr4_rR] using hb5)
  have htot : RunsProg fsm.prog t.length t.read pos bnd 0 fsm.prog.length (1 + sL + 1 + sR + 2)
      (fun _ => 0) r5 := by
    have hlenF : fsm.prog.length = p4Base + 2 := by
      simp only [fsm, p4Base, p0, p1, p2, p3, p4, List.length_append, List.length_cons,
        List.length_nil, inlineSub_length]
    rw [hlenF]
    simpa [Nat.add_assoc] using (((((hrun0.trans hrun1).trans hrun2).trans hrun3).trans hrun4a).trans hrun4b)
  obtain ⟨s', hs'_le, hrunsTo⟩ := FlatFSM.runsTo_of_validTargets hvalid htot
  have hst : 1 + sL + 1 + sR + 2 ≤ B ^ stepExp := by
    let M := max cl.stepExp cr.stepExp
    have hM_pos : 1 ≤ B ^ M := Nat.one_le_pow _ _ (by omega)
    have hsL' : sL ≤ B ^ M := hsL.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
    have hsR' : sR ≤ B ^ M := hsR.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
    have h6 : 6 ≤ B ^ 3 := (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hB 3)
    calc 1 + sL + 1 + sR + 2 ≤ 6 * B ^ M := by omega
      _ ≤ B ^ 3 * B ^ M := Nat.mul_le_mul_right _ h6
      _ = B ^ (M + 3) := by rw [Nat.mul_comm, ← Nat.pow_add]
  refine ⟨s', hs'_le.trans hst, r5, hrunsTo, ?_⟩
  have : rOut = 0 := Fin.ext rfl
  rw [← this]; simp [r5, Query.eval]

def compileAppendBits {l r a b : Query}
    (cl : CompiledQuery l) (cr : CompiledQuery r)
    (ca : CompiledQuery a) (cb : CompiledQuery b) :
    CompiledQuery (.appendBits l r a b) := by
  let wL := cl.fsm.words + 1
  let wR := cr.fsm.words + 1
  let wA := ca.fsm.words + 1
  let wB := cb.fsm.words + 1
  let totalW := 8 + wL + wR + wA + wB
  let words := totalW - 1
  have htw : words + 1 = totalW := by omega
  let rOut : Fin (words + 1) := ⟨0, by omega⟩
  let rZero : Fin (words + 1) := ⟨1, by omega⟩
  let rL : Fin (words + 1) := ⟨2, by omega⟩
  let rR : Fin (words + 1) := ⟨3, by omega⟩
  let rSum : Fin (words + 1) := ⟨4, by omega⟩
  let rPos : Fin (words + 1) := ⟨5, by omega⟩
  let rOff : Fin (words + 1) := ⟨6, by omega⟩
  let rCmp : Fin (words + 1) := ⟨7, by omega⟩
  let eL : Fin wL ↪ Fin (words + 1) := shiftEmb 8 (by omega)
  let eR : Fin wR ↪ Fin (words + 1) := shiftEmb (8 + wL) (by omega)
  let eA : Fin wA ↪ Fin (words + 1) := shiftEmb (8 + wL + wR) (by omega)
  let eB : Fin wB ↪ Fin (words + 1) := shiftEmb (8 + wL + wR + wA) (by omega)
  let p0 : List (FlatInstr (words + 1)) := [.setConst rZero 0]
  let p1 := inlineSub cl.fsm eL 1 none (some rZero)
  let p2 : List (FlatInstr (words + 1)) := [.copy rL (eL 0)]
  let p3 := inlineSub cr.fsm eR (1 + p1.length + 1) none (some rZero)
  let baseCheck := 1 + p1.length + 1 + p3.length
  let leftStart := baseCheck + 7
  let pA := inlineSub ca.fsm eA leftStart none (some rPos)
  let rightStart := leftStart + pA.length + 2
  let pB := inlineSub cb.fsm eB (rightStart + 1) none (some rOff)
  let oobPc := rightStart + 1 + pB.length + 2
  let endPc := oobPc + 1
  let pCheck : List (FlatInstr (words + 1)) :=
    [.copy rR (eR 0),
     .arith .add rSum rL rR,
     .loadPos rPos,
     .arith .less rCmp rPos rSum,
     .branchZero rCmp oobPc,
     .arith .less rCmp rPos rL,
     .branchZero rCmp rightStart]
  let pLeft : List (FlatInstr (words + 1)) := pA ++ [.copy rOut (eA 0), .jump endPc]
  let pRight : List (FlatInstr (words + 1)) := [.arith .sub rOff rPos rL] ++ pB ++ [.copy rOut (eB 0), .jump endPc]
  let pOOB : List (FlatInstr (words + 1)) := [.setConst rOut 0]
  let fsm : FlatFSM := ⟨words, p0 ++ p1 ++ p2 ++ p3 ++ pCheck ++ pLeft ++ pRight ++ pOOB⟩
  let sumDeg := max l.outputDegree r.outputDegree + 1
  let wordExp := max 1 (max sumDeg (max (max cl.wordExp cr.wordExp) (max ca.wordExp cb.wordExp)))
  let stepExp := max (max cl.stepExp cr.stepExp) (max ca.stepExp cb.stepExp) + 4
  have hfsmLen : fsm.prog.length = endPc := by
    simp only [fsm, endPc, oobPc, rightStart, leftStart, baseCheck,
      p0, p1, p2, p3, pCheck, pLeft, pRight, pOOB, pA, pB,
      List.length_append, List.length_cons, List.length_nil, inlineSub_length]
    omega
  have hvalid : fsm.ValidTargets := by
    intro instr hmem
    rw [hfsmLen]
    have hEnd : ∀ x, x ≤ endPc → match instr with
        | .branchZero _ tgt => tgt ≤ x → tgt ≤ endPc
        | .jump tgt => tgt ≤ x → tgt ≤ endPc
        | _ => True := fun x hx => by
      cases instr <;> first | exact fun h => h.trans hx | trivial
    simp only [fsm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      p0, p1, p2, p3, pCheck, pLeft, pRight, pOOB] at hmem
    rcases hmem with ((((((rfl | h1) | rfl) | h3) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | (hA | rfl | rfl)) |
      ((rfl | hB) | rfl | rfl)) | rfl
    · trivial
    · have ht := inlineSub_targets_le cl.fsm eL 1 none (some rZero) instr h1
      have hle : 1 + cl.fsm.prog.length ≤ endPc := by
        dsimp only [endPc, oobPc, rightStart, leftStart, baseCheck, p1, p3, pA, pB]
        simp only [inlineSub_length]; omega
      cases instr with
      | branchZero _ _ => exact ht.trans hle
      | jump _ => exact ht.trans hle
      | _ => trivial
    · trivial
    · have ht := inlineSub_targets_le cr.fsm eR (1 + p1.length + 1) none (some rZero) instr h3
      have hle : 1 + p1.length + 1 + cr.fsm.prog.length ≤ endPc := by
        dsimp only [endPc, oobPc, rightStart, leftStart, baseCheck, p1, p3, pA, pB]
        simp only [inlineSub_length]; omega
      cases instr with
      | branchZero _ _ => exact ht.trans hle
      | jump _ => exact ht.trans hle
      | _ => trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · omega
    · trivial
    · omega
    · have ht := inlineSub_targets_le ca.fsm eA leftStart none (some rPos) instr hA
      have hle : leftStart + ca.fsm.prog.length ≤ endPc := by
        dsimp only [endPc, oobPc, rightStart, leftStart, baseCheck, p1, p3, pA, pB]
        simp only [inlineSub_length]; omega
      cases instr with
      | branchZero _ _ => exact ht.trans hle
      | jump _ => exact ht.trans hle
      | _ => trivial
    · trivial
    · omega
    · trivial
    · have ht := inlineSub_targets_le cb.fsm eB (rightStart + 1) none (some rOff) instr hB
      have hle : rightStart + 1 + cb.fsm.prog.length ≤ endPc := by
        dsimp only [endPc, oobPc, rightStart, leftStart, baseCheck, p1, p3, pA, pB]
        simp only [inlineSub_length]; omega
      cases instr with
      | branchZero _ _ => exact ht.trans hle
      | jump _ => exact ht.trans hle
      | _ => trivial
    · trivial
    · omega
    · trivial
  refine ⟨fsm, hvalid, wordExp, by omega, stepExp, ?_⟩
  intro t pos B hlen hpos
  have hB : 2 ≤ B := by omega
  let bnd := B ^ wordExp
  have h0_lt : ∀ r : Fin (words + 1), (0 : ℕ) < bnd := fun _ => Nat.pow_pos (by omega)
  have h1_lt : 1 < bnd := by
    have : 2 ≤ bnd := hB.trans ((Nat.pow_one B).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  have hpos_lt : pos < bnd := by
    have : B ≤ bnd := (Nat.pow_one B).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hslice := SliceAt.refl fsm.prog
  have hs_pre1 := hslice.append_left
  have hs_oob := hslice.append_right
  have hs_pre2 := hs_pre1.append_left
  have hs_right := hs_pre1.append_right
  have hs_pre3 := hs_pre2.append_left
  have hs_left := hs_pre2.append_right
  have hs_pre4 := hs_pre3.append_left
  have hs_check := hs_pre3.append_right
  have hs_pre5 := hs_pre4.append_left
  have hs_3 := hs_pre4.append_right
  have hs_pre6 := hs_pre5.append_left
  have hs_2 := hs_pre5.append_right
  have hs_0 := hs_pre6.append_left
  have hs_1 := hs_pre6.append_right
  -- Run p0, p1, p2, p3
  have hrun0 : RunsProg fsm.prog t.length t.read pos bnd 0 1 1 (fun _ => 0) (fun _ => 0) := by
    have hupd : Function.update (fun _ : Fin (words + 1) => (0 : ℕ)) rZero 0 = (fun _ => 0) := by
      funext j; by_cases h : j = rZero <;> simp [h]
    simpa [FlatInstr.exec, hupd] using
      RunsProg.single hs_0.single h0_lt (by simpa [FlatInstr.exec, hupd] using h0_lt)
  obtain ⟨sL, hsL, lEnd, hlRun, hlVal⟩ := cl.evaluates t 0 B hlen (by omega)
  have hlRun' : cl.fsm.RunsTo ((none : Option (Fin (words + 1))).elim t.length (fun _ => 0)) t.read
      ((some rZero).elim pos (fun _ => 0)) bnd sL ((fun _ => 0) ∘ eL) lEnd :=
    ⟨hlRun.1.mono_bound (Nat.pow_le_pow_right (by omega) (by omega)), hlRun.2⟩
  obtain ⟨r1, hrun1, hr1_eL, hr1_pres⟩ := inlineSub_runs cl.validTargets eL 1 none (some rZero)
    (by simp) (by intro pr h; cases h; exact not_mem_range_shiftEmb (Or.inl (by simp [rZero])))
    hs_1 h0_lt hlRun'
  have hb1 : ∀ r, r1 r < bnd := fun r => by
    have := hrun1.2 sL (le_refl _) r; simpa [hrun1.1] using this
  have hr1_l0 : r1 (eL 0) = l.eval t 0 := by
    have := congrFun hr1_eL 0; simpa [hlVal] using this
  let r2 := Function.update r1 rL (l.eval t 0)
  have hb2 : ∀ r, r2 r < bnd := update_lt_bound hb1 (by rw [← hr1_l0]; exact hb1 _)
  have hrun2 : RunsProg fsm.prog t.length t.read pos bnd (1 + cl.fsm.prog.length)
      (1 + cl.fsm.prog.length + 1) 1 r1 r2 := by
    have hget : fsm.prog[1 + cl.fsm.prog.length]? = some (.copy rL (eL 0)) :=
      (hs_2.cast_base (by simp only [p0, p1, p2, List.length_append, List.length_singleton, inlineSub_length]; omega)).single
    simpa [FlatInstr.exec, hr1_l0, r2] using
      RunsProg.single hget hb1 (by simpa [FlatInstr.exec, hr1_l0] using hb2)
  have hr2_eR : r2 ∘ eR = (fun _ => 0) := by
    funext j
    have hne : eR j ≠ rL := fun h => by
      have hv : 8 + wL + j.val = 2 := congrArg Fin.val h; omega
    have hnotL : eR j ∉ Set.range eL := by
      rintro ⟨i, hi⟩; exact disj_shiftEmb (by omega) i j hi
    simp only [Function.comp_apply, r2, Function.update_of_ne hne]
    exact hr1_pres (eR j) hnotL
  have hr2_zero : r2 rZero = 0 := by
    have hne : rZero ≠ rL := by intro h; have := congrArg Fin.val h; simp [rZero, rL] at this
    simp only [r2, Function.update_of_ne hne]
    exact hr1_pres rZero (not_mem_range_shiftEmb (Or.inl (by simp [rZero])))
  obtain ⟨sR, hsR, rEnd, hrRun, hrVal⟩ := cr.evaluates t 0 B hlen (by omega)
  have hrRun' : cr.fsm.RunsTo ((none : Option (Fin (words + 1))).elim t.length r2) t.read
      ((some rZero).elim pos r2) bnd sR (r2 ∘ eR) rEnd := by
    simpa [hr2_eR, hr2_zero] using ⟨hrRun.1.mono_bound (Nat.pow_le_pow_right (by omega) (by omega)), hrRun.2⟩
  have hs3' : SliceAt fsm.prog (inlineSub cr.fsm eR (1 + cl.fsm.prog.length + 1) none (some rZero))
      (1 + cl.fsm.prog.length + 1) := by
    have h3eq : p3 = inlineSub cr.fsm eR (1 + cl.fsm.prog.length + 1) none (some rZero) := by
      simp only [p3, p1, inlineSub_length]
    rw [← h3eq]
    exact hs_3.cast_base (by simp only [p0, p1, p2, List.length_append, List.length_singleton, inlineSub_length]; omega)
  obtain ⟨r3, hrun3, hr3_eR, hr3_pres⟩ := inlineSub_runs cr.validTargets eR
    (1 + cl.fsm.prog.length + 1) none (some rZero) (by simp)
    (by intro pr h; cases h; exact not_mem_range_shiftEmb (Or.inl (by simp [rZero]; omega)))
    hs3' hb2 hrRun'
  have hb3 : ∀ r, r3 r < bnd := fun r => by
    have := hrun3.2 sR (le_refl _) r; simpa [hrun3.1] using this
  have hr3_r0 : r3 (eR 0) = r.eval t 0 := by
    have := congrFun hr3_eR 0; simpa [hrVal] using this
  have hr3_rL : r3 rL = l.eval t 0 := by
    rw [hr3_pres rL (not_mem_range_shiftEmb (Or.inl (by simp [rL]; omega)))]; simp [r2]
  have hr3_eA : r3 ∘ eA = (fun _ => 0) := by
    funext j
    rw [Function.comp_apply, hr3_pres (eA j) (by rintro ⟨i, hi⟩; exact disj_shiftEmb (by omega) i j hi)]
    have hne : eA j ≠ rL := fun h => by
      have hv : 8 + wL + wR + j.val = 2 := congrArg Fin.val h; omega
    simp only [r2, Function.update_of_ne hne]
    exact hr1_pres (eA j) (by rintro ⟨i, hi⟩; exact disj_shiftEmb (by omega) i j hi)
  have hr3_eB : r3 ∘ eB = (fun _ => 0) := by
    funext j
    rw [Function.comp_apply, hr3_pres (eB j) (by rintro ⟨i, hi⟩; exact disj_shiftEmb (by omega) i j hi)]
    have hne : eB j ≠ rL := fun h => by
      have hv : 8 + wL + wR + wA + j.val = 2 := congrArg Fin.val h; omega
    simp only [r2, Function.update_of_ne hne]
    exact hr1_pres (eB j) (by rintro ⟨i, hi⟩; exact disj_shiftEmb (by omega) i j hi)
  -- Execute pCheck prefix (first 4 instructions)
  have hsCheck' : SliceAt fsm.prog pCheck baseCheck :=
    hs_check.cast_base (by
      simp only [baseCheck, p0, p1, p2, p3, List.length_append, List.length_singleton, inlineSub_length]; omega)
  let lVal := l.eval t 0
  let rVal := r.eval t 0
  have hsum_lt : lVal + rVal < bnd := by
    have hq : (Query.addLengths l r).eval t 0 < (t.length + 2) ^ sumDeg :=
      (Query.addLengths l r).eval_lt t 0
    exact hq.trans_le ((Nat.pow_le_pow_left hlen sumDeg).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  let r4 := Function.update r3 rR rVal
  let r5 := Function.update r4 rSum (lVal + rVal)
  let r6 := Function.update r5 rPos pos
  let c1 := if pos < lVal + rVal then 1 else 0
  let r7 := Function.update r6 rCmp c1
  have hb4 : ∀ r, r4 r < bnd := update_lt_bound hb3 (by
    change r.eval t 0 < bnd; rw [← hr3_r0]; exact hb3 _)
  have hb5 : ∀ r, r5 r < bnd := update_lt_bound hb4 hsum_lt
  have hb6 : ∀ r, r6 r < bnd := update_lt_bound hb5 hpos_lt
  have hb7 : ∀ r, r7 r < bnd := update_lt_bound hb6 (by dsimp [c1]; split <;> omega)
  have hc0 : RunsProg fsm.prog t.length t.read pos bnd baseCheck (baseCheck + 1) 1 r3 r4 := by
    simpa [FlatInstr.exec, hr3_r0, r4, rVal] using
      RunsProg.single hsCheck'.cons_head hb3 (by simpa [FlatInstr.exec, hr3_r0, rVal] using hb4)
  have hr4_l : r4 rL = lVal := by
    have hne : rL ≠ rR := by intro h; have := congrArg Fin.val h; simp [rL, rR] at this
    simp only [r4, Function.update_of_ne hne]
    exact hr3_rL
  have hr4_r : r4 rR = rVal := by simp [r4]
  have hc1 : RunsProg fsm.prog t.length t.read pos bnd (baseCheck + 1) (baseCheck + 2) 1 r4 r5 := by
    simpa [FlatInstr.exec, Arith.eval, hr4_l, hr4_r, r5] using
      RunsProg.single hsCheck'.cons_tail.cons_head hb4 (by
        simpa [FlatInstr.exec, Arith.eval, hr4_l, hr4_r] using hb5)
  have hc2 : RunsProg fsm.prog t.length t.read pos bnd (baseCheck + 2) (baseCheck + 3) 1 r5 r6 :=
    RunsProg.single hsCheck'.cons_tail.cons_tail.cons_head hb5 hb6
  have hr6_p : r6 rPos = pos := by simp [r6]
  have hr6_s : r6 rSum = lVal + rVal := by
    have hne : rSum ≠ rPos := by intro h; have := congrArg Fin.val h; simp [rSum, rPos] at this
    simp only [r6, Function.update_of_ne hne]
    simp [r5]
  have hc3 : RunsProg fsm.prog t.length t.read pos bnd (baseCheck + 3) (baseCheck + 4) 1 r6 r7 := by
    simpa [FlatInstr.exec, Arith.eval, hr6_p, hr6_s, r7, c1] using
      RunsProg.single hsCheck'.cons_tail.cons_tail.cons_tail.cons_head hb6 (by
        simpa [FlatInstr.exec, Arith.eval, hr6_p, hr6_s, c1] using hb7)
  have hpreRun : RunsProg fsm.prog t.length t.read pos bnd 0 (baseCheck + 4)
      (1 + sL + 1 + sR + 4) (fun _ => 0) r7 := by
    have h03 := (((hrun0.trans hrun1).trans hrun2).trans hrun3)
    have h03' : RunsProg fsm.prog t.length t.read pos bnd 0 baseCheck (1 + sL + 1 + sR)
        (fun _ => 0) r3 := by
      have hbc : 1 + cl.fsm.prog.length + 1 + cr.fsm.prog.length = baseCheck := by
        simp only [baseCheck, p1, p3, inlineSub_length]
      rwa [← hbc]
    have hcc := ((hc0.trans hc1).trans hc2).trans hc3
    simpa [Nat.add_assoc] using h03'.trans hcc
  -- Helper: bound final step count from sL, sR, and branch steps ≤ B^(max ca.stepExp cb.stepExp)
  let M := max (max cl.stepExp cr.stepExp) (max ca.stepExp cb.stepExp)
  have hM_pos : 1 ≤ B ^ M := Nat.one_le_pow _ _ (by omega)
  have hsL_M : sL ≤ B ^ M := hsL.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hsR_M : sR ≤ B ^ M := hsR.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h16 : 16 ≤ B ^ 4 := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB 4)
  have hbr_get1 : fsm.prog[baseCheck + 4]? = some (.branchZero rCmp oobPc) :=
    hsCheck'.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
  by_cases hlt_tot : pos < lVal + rVal
  · -- In bounds: check pos < lVal
    have hc1_eq : r7 rCmp = 1 := by simp [r7, c1, hlt_tot]
    have hc4 : RunsProg fsm.prog t.length t.read pos bnd (baseCheck + 4) (baseCheck + 5) 1 r7 r7 := by
      simpa [FlatInstr.exec, hc1_eq] using RunsProg.single hbr_get1 hb7 hb7
    have hr7_p : r7 rPos = pos := by
      have hne : rPos ≠ rCmp := by intro h; have := congrArg Fin.val h; simp [rPos, rCmp] at this
      simp only [r7, Function.update_of_ne hne]
      exact hr6_p
    have hr7_l : r7 rL = lVal := by
      have hne1 : rL ≠ rCmp := by intro h; have := congrArg Fin.val h; simp [rL, rCmp] at this
      have hne2 : rL ≠ rPos := by intro h; have := congrArg Fin.val h; simp [rL, rPos] at this
      have hne3 : rL ≠ rSum := by intro h; have := congrArg Fin.val h; simp [rL, rSum] at this
      simp only [r7, r6, r5, Function.update_of_ne hne1, Function.update_of_ne hne2,
        Function.update_of_ne hne3]
      exact hr4_l
    let c2 := if pos < lVal then 1 else 0
    let r8 := Function.update r7 rCmp c2
    have hb8 : ∀ r, r8 r < bnd := update_lt_bound hb7 (by dsimp [c2]; split <;> omega)
    have hc5 : RunsProg fsm.prog t.length t.read pos bnd (baseCheck + 5) (baseCheck + 6) 1 r7 r8 := by
      simpa [FlatInstr.exec, Arith.eval, hr7_p, hr7_l, r8, c2] using
        RunsProg.single hsCheck'.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head hb7 (by
          simpa [FlatInstr.exec, Arith.eval, hr7_p, hr7_l, c2] using hb8)
    have hbr_get2 : fsm.prog[baseCheck + 6]? = some (.branchZero rCmp rightStart) :=
      hsCheck'.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
    have hr8_p : r8 rPos = pos := by
      have hne : rPos ≠ rCmp := by intro h; have := congrArg Fin.val h; simp [rPos, rCmp] at this
      simp only [r8, Function.update_of_ne hne]
      exact hr7_p
    have hr8_l : r8 rL = lVal := by
      have hne : rL ≠ rCmp := by intro h; have := congrArg Fin.val h; simp [rL, rCmp] at this
      simp only [r8, Function.update_of_ne hne]
      exact hr7_l
    by_cases hlt_l : pos < lVal
    · -- Left branch (`a`)
      have hc2_eq : r8 rCmp = 1 := by simp [r8, c2, hlt_l]
      have hc6 : RunsProg fsm.prog t.length t.read pos bnd (baseCheck + 6) leftStart 1 r8 r8 := by
        simpa [FlatInstr.exec, hc2_eq, leftStart] using RunsProg.single hbr_get2 hb8 hb8
      have hr8_eA : r8 ∘ eA = (fun _ => 0) := by
        funext j
        have hno : ∀ k : Fin (words + 1), k.val < 8 → eA j ≠ k := by
          intro k hk h; have hv : 8 + wL + wR + j.val = k.val := congrArg Fin.val h; omega
        simp only [Function.comp_apply, r8, r7, r6, r5, r4,
          Function.update_of_ne (hno rCmp (by simp [rCmp])),
          Function.update_of_ne (hno rPos (by simp [rPos])),
          Function.update_of_ne (hno rSum (by simp [rSum])),
          Function.update_of_ne (hno rR (by simp [rR]))]
        exact congrFun hr3_eA j
      obtain ⟨sA, hsA, aEnd, haRun, haVal⟩ := ca.evaluates t pos B hlen hpos
      have haRun' : ca.fsm.RunsTo ((none : Option (Fin (words + 1))).elim t.length r8) t.read
          ((some rPos).elim pos r8) bnd sA (r8 ∘ eA) aEnd := by
        simpa [hr8_eA, hr8_p] using ⟨haRun.1.mono_bound (Nat.pow_le_pow_right (by omega) (by omega)), haRun.2⟩
      have hsLeft' : SliceAt fsm.prog pLeft leftStart :=
        hs_left.cast_base (by
          simp only [leftStart, baseCheck, p0, p1, p2, p3, pCheck, List.length_append,
            List.length_cons, List.length_nil, inlineSub_length]; omega)
      obtain ⟨r9, hrunA, hr9_eA, _⟩ := inlineSub_runs ca.validTargets eA leftStart none (some rPos)
        (by simp) (by intro pr h; cases h; exact not_mem_range_shiftEmb (Or.inl (by simp [rPos]; omega)))
        hsLeft'.append_left hb8 haRun'
      have hb9 : ∀ r, r9 r < bnd := fun r => by
        have := hrunA.2 sA (le_refl _) r; rw [hrunA.1] at this; exact this
      have hsLeftTail := hsLeft'.append_right
      rw [inlineSub_length] at hsLeftTail
      let r10 := Function.update r9 rOut (r9 (eA 0))
      have hb10 : ∀ r, r10 r < bnd := update_lt_bound hb9 (hb9 _)
      have hrunA1 : RunsProg fsm.prog t.length t.read pos bnd (leftStart + ca.fsm.prog.length)
          (leftStart + ca.fsm.prog.length + 1) 1 r9 r10 :=
        RunsProg.single hsLeftTail.cons_head hb9 hb10
      have hrunA2 : RunsProg fsm.prog t.length t.read pos bnd (leftStart + ca.fsm.prog.length + 1)
          endPc 1 r10 r10 :=
        RunsProg.single hsLeftTail.cons_tail.cons_head hb10 hb10
      have htot : RunsProg fsm.prog t.length t.read pos bnd 0 fsm.prog.length
          (1 + sL + 1 + sR + 4 + 1 + 1 + 1 + sA + 1 + 1) (fun _ => 0) r10 := by
        rw [hfsmLen]
        exact (((((hpreRun.trans hc4).trans hc5).trans hc6).trans hrunA).trans hrunA1).trans hrunA2
      obtain ⟨s', hs'_le, hrunsTo⟩ := FlatFSM.runsTo_of_validTargets hvalid htot
      have hsA_M : sA ≤ B ^ M := hsA.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hst : 1 + sL + 1 + sR + 4 + 1 + 1 + 1 + sA + 1 + 1 ≤ B ^ stepExp := by
        calc _ ≤ 14 * B ^ M := by omega
          _ ≤ B ^ 4 * B ^ M := Nat.mul_le_mul_right _ (by omega)
          _ = B ^ stepExp := by dsimp [stepExp, M]; rw [Nat.mul_comm, ← Nat.pow_add]
      refine ⟨s', hs'_le.trans hst, r10, hrunsTo, ?_⟩
      have : rOut = 0 := Fin.ext rfl
      rw [← this]; simp only [r10, Function.update_self]
      have h0 := congrFun hr9_eA 0
      simpa [haVal, Query.eval, lVal, rVal, hlt_tot, hlt_l] using h0
    · -- Right branch (`b`)
      have hc2_eq : r8 rCmp = 0 := by simp [r8, c2, hlt_l]
      have hc6 : RunsProg fsm.prog t.length t.read pos bnd (baseCheck + 6) rightStart 1 r8 r8 := by
        simpa [FlatInstr.exec, hc2_eq] using RunsProg.single hbr_get2 hb8 hb8
      have hsRight' : SliceAt fsm.prog pRight rightStart :=
        hs_right.cast_base (by
          simp only [rightStart, leftStart, baseCheck, p0, p1, p2, p3, pCheck, pLeft, pA,
            List.length_append, List.length_cons, List.length_nil, inlineSub_length]; omega)
      have hsR12 := hsRight'.append_left
      have hsR3 := hsRight'.append_right
      have hsR1 := hsR12.append_left
      have hsR2 := hsR12.append_right
      have hoff_lt : pos - lVal < bnd := (Nat.sub_le pos lVal).trans_lt hpos_lt
      let r9 := Function.update r8 rOff (pos - lVal)
      have hb9 : ∀ r, r9 r < bnd := update_lt_bound hb8 hoff_lt
      have hrunSub : RunsProg fsm.prog t.length t.read pos bnd rightStart (rightStart + 1) 1 r8 r9 := by
        simpa [FlatInstr.exec, Arith.eval, hr8_p, hr8_l, r9] using
          RunsProg.single hsR1.single hb8 (by simpa [FlatInstr.exec, Arith.eval, hr8_p, hr8_l] using hb9)
      have hr9_eB : r9 ∘ eB = (fun _ => 0) := by
        funext j
        have hno : ∀ k : Fin (words + 1), k.val < 8 → eB j ≠ k := by
          intro k hk h; have hv : 8 + wL + wR + wA + j.val = k.val := congrArg Fin.val h; omega
        simp only [Function.comp_apply, r9, r8, r7, r6, r5, r4,
          Function.update_of_ne (hno rOff (by simp [rOff])),
          Function.update_of_ne (hno rCmp (by simp [rCmp])),
          Function.update_of_ne (hno rPos (by simp [rPos])),
          Function.update_of_ne (hno rSum (by simp [rSum])),
          Function.update_of_ne (hno rR (by simp [rR]))]
        exact congrFun hr3_eB j
      have hr9_off : r9 rOff = pos - lVal := by simp [r9]
      obtain ⟨sB, hsB, bEnd, hbRun, hbVal⟩ := cb.evaluates t (pos - lVal) B hlen (by omega)
      have hbRun' : cb.fsm.RunsTo ((none : Option (Fin (words + 1))).elim t.length r9) t.read
          ((some rOff).elim pos r9) bnd sB (r9 ∘ eB) bEnd := by
        simpa [hr9_eB, hr9_off] using ⟨hbRun.1.mono_bound (Nat.pow_le_pow_right (by omega) (by omega)), hbRun.2⟩
      obtain ⟨r10, hrunB, hr10_eB, _⟩ := inlineSub_runs cb.validTargets eB (rightStart + 1)
        none (some rOff) (by simp)
        (by intro pr h; cases h; exact not_mem_range_shiftEmb (Or.inl (by simp [rOff]; omega)))
        hsR2 hb9 hbRun'
      have hb10 : ∀ r, r10 r < bnd := fun r => by
        have := hrunB.2 sB (le_refl _) r; rw [hrunB.1] at this; exact this
      have hsR3' : SliceAt fsm.prog [.copy rOut (eB 0), .jump endPc]
          (rightStart + 1 + cb.fsm.prog.length) :=
        hsR3.cast_base (by simp only [pB, List.length_append, List.length_singleton, inlineSub_length]; omega)
      let r11 := Function.update r10 rOut (r10 (eB 0))
      have hb11 : ∀ r, r11 r < bnd := update_lt_bound hb10 (hb10 _)
      have hrunB1 : RunsProg fsm.prog t.length t.read pos bnd (rightStart + 1 + cb.fsm.prog.length)
          (rightStart + 1 + cb.fsm.prog.length + 1) 1 r10 r11 :=
        RunsProg.single hsR3'.cons_head hb10 hb11
      have hrunB2 : RunsProg fsm.prog t.length t.read pos bnd (rightStart + 1 + cb.fsm.prog.length + 1)
          endPc 1 r11 r11 :=
        RunsProg.single hsR3'.cons_tail.cons_head hb11 hb11
      have htot : RunsProg fsm.prog t.length t.read pos bnd 0 fsm.prog.length
          (1 + sL + 1 + sR + 4 + 1 + 1 + 1 + 1 + sB + 1 + 1) (fun _ => 0) r11 := by
        rw [hfsmLen]
        exact ((((((hpreRun.trans hc4).trans hc5).trans hc6).trans hrunSub).trans hrunB).trans hrunB1).trans hrunB2
      obtain ⟨s', hs'_le, hrunsTo⟩ := FlatFSM.runsTo_of_validTargets hvalid htot
      have hsB_M : sB ≤ B ^ M := hsB.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hst : 1 + sL + 1 + sR + 4 + 1 + 1 + 1 + 1 + sB + 1 + 1 ≤ B ^ stepExp := by
        calc _ ≤ 15 * B ^ M := by omega
          _ ≤ B ^ 4 * B ^ M := Nat.mul_le_mul_right _ (by omega)
          _ = B ^ stepExp := by dsimp [stepExp, M]; rw [Nat.mul_comm, ← Nat.pow_add]
      refine ⟨s', hs'_le.trans hst, r11, hrunsTo, ?_⟩
      have : rOut = 0 := Fin.ext rfl
      rw [← this]; simp only [r11, Function.update_self]
      have h0 := congrFun hr10_eB 0
      simpa [hbVal, Query.eval, lVal, rVal, hlt_tot, hlt_l] using h0
  · -- Out of bounds: jump to oobPc, set rOut := 0
    have hc1_eq : r7 rCmp = 0 := by simp [r7, c1, hlt_tot]
    have hc4 : RunsProg fsm.prog t.length t.read pos bnd (baseCheck + 4) oobPc 1 r7 r7 := by
      simpa [FlatInstr.exec, hc1_eq] using RunsProg.single hbr_get1 hb7 hb7
    have hsOOB' : fsm.prog[oobPc]? = some (.setConst rOut 0) :=
      (hs_oob.cast_base (by
        simp only [oobPc, rightStart, leftStart, baseCheck, p0, p1, p2, p3, pCheck, pLeft, pRight,
          pA, pB, List.length_append, List.length_cons, List.length_nil, inlineSub_length]; omega)).single
    let r8 := Function.update r7 rOut 0
    have hb8 : ∀ r, r8 r < bnd := update_lt_bound hb7 (Nat.pow_pos (by omega))
    have hrunOOB : RunsProg fsm.prog t.length t.read pos bnd oobPc endPc 1 r7 r8 := by
      simpa [FlatInstr.exec, endPc, r8] using RunsProg.single hsOOB' hb7 hb8
    have htot : RunsProg fsm.prog t.length t.read pos bnd 0 fsm.prog.length
        (1 + sL + 1 + sR + 4 + 1 + 1) (fun _ => 0) r8 := by
      rw [hfsmLen]; exact (hpreRun.trans hc4).trans hrunOOB
    obtain ⟨s', hs'_le, hrunsTo⟩ := FlatFSM.runsTo_of_validTargets hvalid htot
    have hst : 1 + sL + 1 + sR + 4 + 1 + 1 ≤ B ^ stepExp := by
      calc _ ≤ 10 * B ^ M := by omega
        _ ≤ B ^ 4 * B ^ M := Nat.mul_le_mul_right _ (by omega)
        _ = B ^ stepExp := by dsimp [stepExp, M]; rw [Nat.mul_comm, ← Nat.pow_add]
    refine ⟨s', hs'_le.trans hst, r8, hrunsTo, ?_⟩
    have : rOut = 0 := Fin.ext rfl
    rw [← this]; simp [r8, Query.eval, lVal, rVal, hlt_tot]


/-- Compile ANY `Logspace.Query` into a verified `FlatFSM`. -/
def compileQuery : (q : Query) → CompiledQuery q
  | .counter m => compileCounterQuery m
  | .pullback outer l b => compilePullback (compileQuery outer) (compileQuery l) (compileQuery b)
  | .pullbackAt k outer l b => compilePullbackAt k (compileQuery outer) (compileQuery l) (compileQuery b)
  | .pullbackIndexed k d outer l b => compilePullbackIndexed k d (compileQuery outer) (compileQuery l) (compileQuery b)
  | .reindex outer index => compileReindex (compileQuery outer) (compileQuery index)
  | .arithAt op l r => compileArithAt op (compileQuery l) (compileQuery r)
  | .addLengths l r => compileAddLengths (compileQuery l) (compileQuery r)
  | .appendBits l r a b => compileAppendBits (compileQuery l) (compileQuery r) (compileQuery a) (compileQuery b)

end DepthReduction.Uniform.ContractingStack
