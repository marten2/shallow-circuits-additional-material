module

public import DepthReduction.Uniform.ContractingStackArith
public import DepthReduction.Uniform.ContractingStackFSM
public import DepthReduction.Uniform.ContractingStackDriver

/-! # Layer 3A: Structured `RecFSM` assembly library

Provides composable execution judgments (`RecRunsProg`), list-slice flattening (`SliceAt_flatMap`),
register-bank zeroing (`recZeroBank`), return/tag dispatch tables (`recReturnDispatch`),
a unified `FlatFSM → List (RecInstr W)` compiler (`expandFlatProg`), and a branchless
10-instruction `headerInput` bit-reader (`headerAskBlock`).
-/

@[expose] public section

namespace DepthReduction.Uniform.ContractingStack

/-! ## `RecProg` execution judgment with bundled `callRec` invariants -/

/-- Single step of a `RecInstr` list (fixed point once `pc ≥ prog.length`).
Definitionally equal to `RecFSM.stepWith` when `prog = rf.prog`. -/
def RecProg.step {w : ℕ} [NeZero w] (prog : List (RecInstr w))
    (spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (tag scale aux isBit pos : ℕ)
    (st : ℕ × (Fin w → ℕ)) : ℕ × (Fin w → ℕ) :=
  match prog[st.1]? with
  | some instr => instr.execWith spec tag scale aux isBit pos st.1 st.2
  | none => st

/-- Bounded execution of `prog` from `(startPc, regs0)` to `(endPc, regs1)` in `steps` steps,
maintaining `< bound` on all registers and verifying the `Dom` + contraction invariant at every
`callRec` instruction executed along the trace. -/
def RecRunsProg {w : ℕ} [NeZero w] (prog : List (RecInstr w))
    (spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (tag scale aux isBit pos bound startPc endPc steps : ℕ)
    (regs0 regs1 : Fin w → ℕ) : Prop :=
  (RecProg.step prog spec tag scale aux isBit pos)^[steps] (startPc, regs0) = (endPc, regs1) ∧
  (∀ k ≤ steps, ∀ r,
    ((RecProg.step prog spec tag scale aux isBit pos)^[k] (startPc, regs0)).2 r < bound) ∧
  (∀ k < steps, ∀ tr sr ar br pr,
    prog[((RecProg.step prog spec tag scale aux isBit pos)^[k] (startPc, regs0)).1]? =
      some (.callRec tr sr ar br pr) →
    Dom (((RecProg.step prog spec tag scale aux isBit pos)^[k] (startPc, regs0)).2 tr)
        (((RecProg.step prog spec tag scale aux isBit pos)^[k] (startPc, regs0)).2 sr)
        (((RecProg.step prog spec tag scale aux isBit pos)^[k] (startPc, regs0)).2 ar)
        (((RecProg.step prog spec tag scale aux isBit pos)^[k] (startPc, regs0)).2 br)
        (((RecProg.step prog spec tag scale aux isBit pos)^[k] (startPc, regs0)).2 pr) ∧
    (((RecProg.step prog spec tag scale aux isBit pos)^[k] (startPc, regs0)).2 sr + 2) ^ 2 ≤
      scale + 2)

theorem RecRunsProg.refl {w : ℕ} [NeZero w] {prog : List (RecInstr w)}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound pc : ℕ} {regs : Fin w → ℕ}
    (hb : ∀ r, regs r < bound) :
    RecRunsProg prog spec Dom tag scale aux isBit pos bound pc pc 0 regs regs := by
  refine ⟨rfl, ?_, fun k hk => by omega⟩
  intro k hk r
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst hk0
  exact hb r

/-- Single-step judgment for any non-`callRec` instruction. -/
theorem RecRunsProg.single {w : ℕ} [NeZero w] {prog : List (RecInstr w)}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound pc : ℕ} {regs : Fin w → ℕ} {instr : RecInstr w}
    (hget : prog[pc]? = some instr)
    (hnotCall : ∀ tr sr ar br pr, instr ≠ .callRec tr sr ar br pr)
    (hb0 : ∀ r, regs r < bound)
    (hb1 : ∀ r, (instr.execWith spec tag scale aux isBit pos pc regs).2 r < bound) :
    RecRunsProg prog spec Dom tag scale aux isBit pos bound
      pc (instr.execWith spec tag scale aux isBit pos pc regs).1 1 regs
      (instr.execWith spec tag scale aux isBit pos pc regs).2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [RecProg.step, hget]
  · intro k hk r
    cases k with
    | zero => exact hb0 r
    | succ k' =>
      have hk0 : k' = 0 := by omega
      subst hk0
      simpa [RecProg.step, hget] using hb1 r
  · intro k hk tr sr ar br pr hcall
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Function.iterate_zero_apply] at hcall
    rw [hget] at hcall
    cases hcall
    exact (hnotCall tr sr ar br pr rfl).elim

/-- Single-step judgment for a `.callRec` instruction. -/
theorem RecRunsProg.singleCall {w : ℕ} [NeZero w] {prog : List (RecInstr w)}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound pc : ℕ} {regs : Fin w → ℕ}
    {tr sr ar br pr : Fin w}
    (hget : prog[pc]? = some (.callRec tr sr ar br pr))
    (hb0 : ∀ r, regs r < bound)
    (hret_lt : spec (regs tr) (regs sr) (regs ar) (regs br) (regs pr) < bound)
    (hdom : Dom (regs tr) (regs sr) (regs ar) (regs br) (regs pr))
    (hcontract : (regs sr + 2) ^ 2 ≤ scale + 2) :
    RecRunsProg prog spec Dom tag scale aux isBit pos bound pc (pc + 1) 1 regs
      (Function.update regs ⟨0, NeZero.pos w⟩
        (spec (regs tr) (regs sr) (regs ar) (regs br) (regs pr))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [RecProg.step, hget, RecInstr.execWith]
  · intro k hk r
    cases k with
    | zero => exact hb0 r
    | succ k' =>
      have hk0 : k' = 0 := by omega
      subst hk0
      simpa [RecProg.step, hget, RecInstr.execWith] using update_lt_bound hb0 hret_lt r
  · intro k hk tr' sr' ar' br' pr' hcall
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Function.iterate_zero_apply] at hcall ⊢
    rw [hget] at hcall
    cases hcall
    exact ⟨hdom, hcontract⟩

theorem RecRunsProg.trans {w : ℕ} [NeZero w] {prog : List (RecInstr w)}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound pc0 pc1 pc2 s1 s2 : ℕ} {r0 r1 r2 : Fin w → ℕ}
    (h1 : RecRunsProg prog spec Dom tag scale aux isBit pos bound pc0 pc1 s1 r0 r1)
    (h2 : RecRunsProg prog spec Dom tag scale aux isBit pos bound pc1 pc2 s2 r1 r2) :
    RecRunsProg prog spec Dom tag scale aux isBit pos bound pc0 pc2 (s1 + s2) r0 r2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_comm s1 s2, Function.iterate_add_apply, h1.1, h2.1]
  · intro k hk r
    by_cases hk1 : k ≤ s1
    · exact h1.2.1 k hk1 r
    · have hk2 : k - s1 ≤ s2 := by omega
      have hsplit : k = (k - s1) + s1 := by omega
      rw [hsplit, Function.iterate_add_apply, h1.1]
      exact h2.2.1 (k - s1) hk2 r
  · intro k hk tr sr ar br pr hcall
    by_cases hk1 : k < s1
    · exact h1.2.2 k hk1 tr sr ar br pr hcall
    · have hk2 : k - s1 < s2 := by omega
      have hsplit : k = (k - s1) + s1 := by omega
      rw [hsplit, Function.iterate_add_apply, h1.1] at hcall ⊢
      exact h2.2.2 (k - s1) hk2 tr sr ar br pr hcall

theorem RecRunsProg.end_bound {w : ℕ} [NeZero w] {prog : List (RecInstr w)}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound pc0 pc1 s : ℕ} {r0 r1 : Fin w → ℕ}
    (h : RecRunsProg prog spec Dom tag scale aux isBit pos bound pc0 pc1 s r0 r1) :
    ∀ r, r1 r < bound := fun r => by
  have := h.2.1 s (le_refl s) r
  simpa [h.1] using this

theorem RecRunsProg.mono_bound {w : ℕ} [NeZero w] {prog : List (RecInstr w)}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos b1 b2 pc0 pc1 s : ℕ} {r0 r1 : Fin w → ℕ}
    (h : RecRunsProg prog spec Dom tag scale aux isBit pos b1 pc0 pc1 s r0 r1) (hle : b1 ≤ b2) :
    RecRunsProg prog spec Dom tag scale aux isBit pos b2 pc0 pc1 s r0 r1 :=
  ⟨h.1, fun k hk r => (h.2.1 k hk r).trans_le hle, h.2.2⟩

/-- Convert a `RecRunsProg` reaching `rf.prog.length` on a target-valid `RecFSM` into an exact
first-hit `RecFSM.RunsFrame` plus the `callRec` invariant for all steps `< s'`. -/
theorem RecFSM.runsFrame_of_validTargets {rf : RecFSM} (hv : rf.ValidTargets)
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound steps : ℕ} {r0 r1 : Fin (rf.words + 1) → ℕ}
    (h : RecRunsProg rf.prog spec Dom tag scale aux isBit pos bound 0 rf.prog.length steps r0 r1) :
    ∃ s' ≤ steps,
      rf.RunsFrame spec tag scale aux isBit pos bound s' r0 r1 ∧
      (∀ k < s',
        let st := (rf.stepWith spec tag scale aux isBit pos)^[k] (0, r0)
        ∀ tr sr ar br pr, rf.prog[st.1]? = some (.callRec tr sr ar br pr) →
          Dom (st.2 tr) (st.2 sr) (st.2 ar) (st.2 br) (st.2 pr) ∧
          (st.2 sr + 2) ^ 2 ≤ scale + 2) := by
  have hstep_eq : RecProg.step rf.prog spec tag scale aux isBit pos =
      rf.stepWith spec tag scale aux isBit pos := by
    funext st
    unfold RecProg.step RecFSM.stepWith
    cases rf.prog[st.1]? with
    | none => rfl
    | some instr => cases instr <;> rfl
  have hpc_le : ∀ k, ((rf.stepWith spec tag scale aux isBit pos)^[k] (0, r0)).1 ≤ rf.prog.length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (rf.stepWith spec tag scale aux isBit pos)^[k] (0, r0)
      unfold RecFSM.stepWith
      cases hget : rf.prog[st.1]? with
      | none => exact ih
      | some instr =>
        have hmem : instr ∈ rf.prog := List.mem_of_getElem? hget
        have hlt : st.1 < rf.prog.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hget
          cases hget
        have hvi := hv instr hmem
        cases instr with
        | branchZero _ tgt =>
          simp only [RecInstr.execWith]
          split
          · exact hvi
          · exact hlt
        | jump tgt => exact hvi
        | _ => exact hlt
  have hfixed : ∀ k m,
      ((rf.stepWith spec tag scale aux isBit pos)^[k] (0, r0)).1 = rf.prog.length →
      (rf.stepWith spec tag scale aux isBit pos)^[k + m] (0, r0) =
      (rf.stepWith spec tag scale aux isBit pos)^[k] (0, r0) := by
    intro k m hAt
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
      set st := (rf.stepWith spec tag scale aux isBit pos)^[k] (0, r0)
      unfold RecFSM.stepWith
      rw [hAt, List.getElem?_eq_none (le_refl _)]
  classical
  have h1' : (rf.stepWith spec tag scale aux isBit pos)^[steps] (0, r0) = (rf.prog.length, r1) := by
    rw [← hstep_eq]; exact h.1
  have hex : ∃ s, ((rf.stepWith spec tag scale aux isBit pos)^[s] (0, r0)).1 = rf.prog.length :=
    ⟨steps, by rw [h1']⟩
  let s' := Nat.find hex
  have hs'_eq : ((rf.stepWith spec tag scale aux isBit pos)^[s'] (0, r0)).1 = rf.prog.length :=
    Nat.find_spec hex
  have hs'_le : s' ≤ steps := Nat.find_min' hex (by rw [h1'])
  have hs'_lt : ∀ k < s', ((rf.stepWith spec tag scale aux isBit pos)^[k] (0, r0)).1 < rf.prog.length := by
    intro k hk
    have hne : ((rf.stepWith spec tag scale aux isBit pos)^[k] (0, r0)).1 ≠ rf.prog.length :=
      Nat.find_min hex hk
    have hle := hpc_le k
    omega
  have hAtEnd : (rf.stepWith spec tag scale aux isBit pos)^[s'] (0, r0) = (rf.prog.length, r1) := by
    have hsum : s' + (steps - s') = steps := by omega
    have hfix := hfixed s' (steps - s') hs'_eq
    rw [hsum, h1'] at hfix
    exact hfix.symm
  refine ⟨s', hs'_le, ⟨hAtEnd, hs'_lt, fun k hk => ?_⟩, ?_⟩
  · rw [← hstep_eq]; exact h.2.1 k (hk.trans hs'_le)
  · intro k hk
    dsimp only
    rw [← hstep_eq]
    exact h.2.2 k (lt_of_lt_of_le hk hs'_le)

/-! ## Target validity and `SliceAt` helpers -/

/-- Every jump or branch target in `prog` is `≤ M`. -/
def recValidTargets {w : ℕ} (prog : List (RecInstr w)) (M : ℕ) : Prop :=
  ∀ instr ∈ prog, match instr with
    | .branchZero _ tgt => tgt ≤ M
    | .jump tgt => tgt ≤ M
    | _ => True

theorem recValidTargets_nil {w M : ℕ} : recValidTargets ([] : List (RecInstr w)) M := by
  intro _ h; cases h

theorem recValidTargets_cons {w M : ℕ} {x : RecInstr w} {xs : List (RecInstr w)}
    (hx : match x with | .branchZero _ tgt => tgt ≤ M | .jump tgt => tgt ≤ M | _ => True)
    (hxs : recValidTargets xs M) :
    recValidTargets (x :: xs) M := by
  intro instr hmem
  rcases List.mem_cons.mp hmem with rfl | htail
  · exact hx
  · exact hxs instr htail

theorem recValidTargets_append {w M : ℕ} {a b : List (RecInstr w)}
    (ha : recValidTargets a M) (hb : recValidTargets b M) :
    recValidTargets (a ++ b) M := by
  intro instr hmem
  rcases List.mem_append.mp hmem with h | h
  · exact ha instr h
  · exact hb instr h

theorem recValidTargets_mono {w M1 M2 : ℕ} {prog : List (RecInstr w)}
    (h : recValidTargets prog M1) (hle : M1 ≤ M2) :
    recValidTargets prog M2 := by
  intro instr hmem
  have hv := h instr hmem
  cases instr with
  | branchZero _ tgt => exact le_trans hv hle
  | jump tgt => exact le_trans hv hle
  | _ => trivial

theorem recValidTargets_flatMap {α : Type} {w M : ℕ} {xs : List α} {f : α → List (RecInstr w)}
    (hf : ∀ x ∈ xs, recValidTargets (f x) M) :
    recValidTargets (xs.flatMap f) M := by
  intro instr hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨x, hx, hi⟩ := hmem
  exact hf x hx instr hi

/-- Slice extraction from a flattened list of blocks. -/
theorem SliceAt_flatMap {α β : Type} {big : List β} {xs : List α} {f : α → List β} {base : ℕ}
    (h : SliceAt big (xs.flatMap f) base) (i : ℕ) (hi : i < xs.length) :
    SliceAt big (f xs[i]) (base + ((xs.take i).map fun x => (f x).length).sum) := by
  induction xs generalizing base i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.flatMap_cons] at h
    cases i with
    | zero => simpa using h.append_left
    | succ i' =>
      have hi' : i' < xs.length := by simpa using hi
      have hrec := ih h.append_right i' hi'
      simpa [Nat.add_assoc] using hrec

/-! ## Bank zeroing and linear return/tag dispatch on `RecInstr` -/

/-- Zero every register in the range of `e`. -/
def recZeroBank {w n : ℕ} (e : Fin n ↪ Fin w) : List (RecInstr w) :=
  (List.finRange n).map fun i => .setConst (e i) 0

@[simp] theorem recZeroBank_length {w n : ℕ} (e : Fin n ↪ Fin w) :
    (recZeroBank e).length = n := by
  simp [recZeroBank]

theorem recZeroBank_targets {w n M : ℕ} (e : Fin n ↪ Fin w) :
    recValidTargets (recZeroBank e) M := by
  intro instr hmem
  simp only [recZeroBank, List.mem_map] at hmem
  obtain ⟨_, _, rfl⟩ := hmem
  trivial

theorem recZeroBank_runs {w n : ℕ} [NeZero w] {prog : List (RecInstr w)}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound basePc : ℕ}
    (e : Fin n ↪ Fin w) (hb0 : 0 < bound)
    (hslice : SliceAt prog (recZeroBank e) basePc)
    {regs : Fin w → ℕ} (hb : ∀ r, regs r < bound) :
    ∃ regs1,
      RecRunsProg prog spec Dom tag scale aux isBit pos bound basePc (basePc + n) n regs regs1 ∧
      (∀ i : Fin n, regs1 (e i) = 0) ∧
      (∀ r, r ∉ Set.range e → regs1 r = regs r) := by
  have hgen : ∀ (xs : List (Fin w)) (bp : ℕ) (r0 : Fin w → ℕ),
      SliceAt prog (xs.map fun d => RecInstr.setConst d 0) bp →
      (∀ r, r0 r < bound) →
      ∃ r1,
        RecRunsProg prog spec Dom tag scale aux isBit pos bound bp (bp + xs.length) xs.length r0 r1 ∧
        (∀ d ∈ xs, r1 d = 0) ∧
        (∀ r, r ∉ xs → r1 r = r0 r) := by
    intro xs
    induction xs with
    | nil =>
      intro bp r0 _ hr0
      exact ⟨r0, RecRunsProg.refl hr0, (fun _ h => by cases h), fun _ _ => rfl⟩
    | cons d rest ih =>
      intro bp r0 hsl hr0
      simp only [List.map_cons] at hsl
      have hhead : prog[bp]? = some (.setConst d 0) := hsl.cons_head
      have htail : SliceAt prog (rest.map fun x => RecInstr.setConst x 0) (bp + 1) := hsl.cons_tail
      let rMid := Function.update r0 d 0
      have hbMid : ∀ r, rMid r < bound := update_lt_bound hr0 hb0
      have hs1 : RecRunsProg prog spec Dom tag scale aux isBit pos bound bp (bp + 1) 1 r0 rMid :=
        RecRunsProg.single hhead (fun _ _ _ _ _ h => by cases h) hr0 hbMid
      obtain ⟨r1, hs2, hmem2, hpres2⟩ := ih (bp + 1) rMid htail hbMid
      have htot := hs1.trans hs2
      refine ⟨r1, ?_, ?_, ?_⟩
      · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using htot
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · by_cases hxr : x ∈ rest
          · exact hmem2 x hxr
          · rw [hpres2 x hxr]; simp [rMid]
        · exact hmem2 x hxt
      · intro r hr
        simp only [List.mem_cons, not_or] at hr
        rw [hpres2 r hr.2]
        simp [rMid, Function.update_of_ne hr.1]
  have hmap : recZeroBank e = ((List.finRange n).map e).map (fun d => RecInstr.setConst d 0) := by
    simp [recZeroBank, List.map_map, Function.comp_def]
  rw [hmap] at hslice
  obtain ⟨r1, hrun, hmem, hpres⟩ := hgen ((List.finRange n).map e) basePc regs hslice hb
  refine ⟨r1, ?_, ?_, ?_⟩
  · simpa using hrun
  · intro i
    exact hmem (e i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · intro r hr
    apply hpres r
    intro hmem'
    rw [List.mem_map] at hmem'
    obtain ⟨i, _, hi⟩ := hmem'
    exact hr ⟨i, hi⟩

/-- Linear jump table: when `retReg = k` (`k < targets.length`), jumps to `targets[k]`
in `3 * k + 1` steps, modifying only `retReg` and `tmpReg`. -/
def recReturnDispatch {w : ℕ} (retReg tmpReg : Fin w) : List ℕ → List (RecInstr w)
  | [] => []
  | tgt :: rest =>
      [.branchZero retReg tgt, .setConst tmpReg 1, .arith .sub retReg retReg tmpReg] ++
        recReturnDispatch retReg tmpReg rest

@[simp] theorem recReturnDispatch_length {w : ℕ} (retReg tmpReg : Fin w) (targets : List ℕ) :
    (recReturnDispatch retReg tmpReg targets).length = 3 * targets.length := by
  induction targets with
  | nil => rfl
  | cons _ rest ih => simp [recReturnDispatch, ih]; omega

theorem recReturnDispatch_targets {w : ℕ} (retReg tmpReg : Fin w) (targets : List ℕ) (M : ℕ)
    (hM : ∀ tgt ∈ targets, tgt ≤ M) :
    recValidTargets (recReturnDispatch retReg tmpReg targets) M := by
  induction targets with
  | nil => exact recValidTargets_nil
  | cons tgt rest ih =>
    apply recValidTargets_append
    · exact recValidTargets_cons (hM tgt (by simp))
        (recValidTargets_cons trivial (recValidTargets_cons trivial recValidTargets_nil))
    · exact ih (fun x hx => hM x (by simp [hx]))

theorem recReturnDispatch_runs {w : ℕ} [NeZero w] {prog : List (RecInstr w)}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound basePc : ℕ}
    {retReg tmpReg : Fin w} (hne : retReg ≠ tmpReg) (h1b : 1 < bound)
    (targets : List ℕ) (hslice : SliceAt prog (recReturnDispatch retReg tmpReg targets) basePc)
    {regs : Fin w → ℕ} (hb : ∀ r, regs r < bound)
    {k : ℕ} (hk : k < targets.length) (hret : regs retReg = k) :
    ∃ regs1,
      RecRunsProg prog spec Dom tag scale aux isBit pos bound basePc targets[k] (3 * k + 1) regs regs1 ∧
      ∀ r, r ≠ retReg → r ≠ tmpReg → regs1 r = regs r := by
  induction targets generalizing basePc regs k with
  | nil => simp at hk
  | cons tgt rest ih =>
    have h0 : prog[basePc]? = some (.branchZero retReg tgt) := hslice.cons_head
    have h1 : prog[basePc + 1]? = some (.setConst tmpReg 1) := hslice.cons_tail.cons_head
    have h2 : prog[basePc + 2]? = some (.arith .sub retReg retReg tmpReg) :=
      hslice.cons_tail.cons_tail.cons_head
    have htail : SliceAt prog (recReturnDispatch retReg tmpReg rest) (basePc + 3) :=
      hslice.cons_tail.cons_tail.cons_tail
    cases k with
    | zero =>
      have hs0 : RecRunsProg prog spec Dom tag scale aux isBit pos bound basePc tgt 1 regs regs := by
        simpa [RecInstr.execWith, hret] using
          RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
            (aux := aux) (isBit := isBit) (pos := pos) h0 (fun _ _ _ _ _ h => by cases h) hb hb
      exact ⟨regs, hs0, fun _ _ _ => rfl⟩
    | succ k' =>
      have hnz : regs retReg ≠ 0 := by omega
      have hs0 : RecRunsProg prog spec Dom tag scale aux isBit pos bound basePc (basePc + 1) 1 regs regs := by
        simpa [RecInstr.execWith, hnz] using
          RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
            (aux := aux) (isBit := isBit) (pos := pos) h0 (fun _ _ _ _ _ h => by cases h) hb hb
      let r1 := Function.update regs tmpReg 1
      have hb1 : ∀ r, r1 r < bound := update_lt_bound hb h1b
      have hs1 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 1) (basePc + 2) 1 regs r1 :=
        RecRunsProg.single h1 (fun _ _ _ _ _ h => by cases h) hb hb1
      have hr1_ret : r1 retReg = k' + 1 := by simp [r1, Function.update_of_ne hne, hret]
      have hr1_tmp : r1 tmpReg = 1 := by simp [r1]
      have hk'_lt : k' < bound := by have := hb retReg; omega
      let r2 := Function.update r1 retReg k'
      have hb2 : ∀ r, r2 r < bound := update_lt_bound hb1 hk'_lt
      have hs2 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 2) (basePc + 3) 1 r1 r2 := by
        simpa [RecInstr.execWith, Arith.eval, hr1_ret, hr1_tmp, r2] using
          RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
            (aux := aux) (isBit := isBit) (pos := pos) h2 (fun _ _ _ _ _ h => by cases h) hb1
            (by simpa [RecInstr.execWith, Arith.eval, hr1_ret, hr1_tmp] using hb2)
      have hr2_ret : r2 retReg = k' := by simp [r2]
      have hk' : k' < rest.length := by simpa using hk
      obtain ⟨rEnd, hsRest, hpresRest⟩ := ih htail hb2 hk' hr2_ret
      have htot := ((hs0.trans hs1).trans hs2).trans hsRest
      refine ⟨rEnd, ?_, ?_⟩
      · have hsteps : 1 + 1 + 1 + (3 * k' + 1) = 3 * (k' + 1) + 1 := by omega
        simpa [hsteps] using htot
      · intro r hr1 hr2
        rw [hpresRest r hr1 hr2]
        simp [r2, r1, Function.update_of_ne hr1, Function.update_of_ne hr2]

/-! ## Unified `FlatFSM → List (RecInstr W)` compiler (`expandFlatProg`) -/

/-- Expanded instruction width when `.askBit` expands to `askLen` instructions. -/
def instrWidth {w : ℕ} (askLen : ℕ) : FlatInstr w → ℕ
  | .askBit _ _ => askLen
  | _ => 1

/-- Relative PC offset of instruction `k` in the expanded `RecInstr` list. -/
def expOffset {w : ℕ} (prog : List (FlatInstr w)) (askLen : ℕ) (k : ℕ) : ℕ :=
  ((prog.take k).map (instrWidth askLen)).sum

@[simp] theorem expOffset_zero {w : ℕ} (prog : List (FlatInstr w)) (askLen : ℕ) :
    expOffset prog askLen 0 = 0 := rfl

theorem expOffset_succ {w : ℕ} (prog : List (FlatInstr w)) (askLen : ℕ)
    {k : ℕ} (hk : k < prog.length) :
    expOffset prog askLen (k + 1) = expOffset prog askLen k + instrWidth askLen prog[k] := by
  unfold expOffset
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
  simp

theorem expOffset_mono {w : ℕ} (prog : List (FlatInstr w)) (askLen : ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    expOffset prog askLen a ≤ expOffset prog askLen b := by
  have h : ∀ d, expOffset prog askLen a ≤ expOffset prog askLen (a + d) := by
    intro d
    induction d with
    | zero => exact le_refl _
    | succ d ih =>
      by_cases hlt : a + d < prog.length
      · rw [← Nat.add_assoc, expOffset_succ prog askLen hlt]
        omega
      · have heq : prog.take (a + (d + 1)) = prog.take (a + d) := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        simpa [expOffset, heq] using ih
  have hb : b = a + (b - a) := by omega
  rw [hb]; exact h (b - a)

/-- Translate a single `FlatInstr` at index `i` into `RecInstr W`. -/
def expandFlatInstr {w1 W : ℕ} (e : Fin w1 ↪ Fin W) (prog : List (FlatInstr w1))
    (basePc : ℕ) (lenReg : Fin W) (usePos : Bool)
    (askLen : ℕ) (askBlock : ℕ → Fin w1 → Fin w1 → List (RecInstr W))
    (i : ℕ) : FlatInstr w1 → List (RecInstr W)
  | .setConst d v => [.setConst (e d) v]
  | .copy d s => [.copy (e d) (e s)]
  | .loadLen d => [.copy (e d) lenReg]
  | .loadPos d => [if usePos then .loadPos (e d) else .setConst (e d) 0]
  | .arith op d l r => [.arith op (e d) (e l) (e r)]
  | .askBit d idx => askBlock i d idx
  | .branchZero c tgt => [.branchZero (e c) (basePc + expOffset prog askLen (min tgt prog.length))]
  | .jump tgt => [.jump (basePc + expOffset prog askLen (min tgt prog.length))]

theorem expandFlatInstr_length {w1 W : ℕ} (e : Fin w1 ↪ Fin W) (prog : List (FlatInstr w1))
    (basePc : ℕ) (lenReg : Fin W) (usePos : Bool)
    (askLen : ℕ) (askBlock : ℕ → Fin w1 → Fin w1 → List (RecInstr W))
    (haskLen : ∀ i d idx, (askBlock i d idx).length = askLen)
    (i : ℕ) (instr : FlatInstr w1) :
    (expandFlatInstr e prog basePc lenReg usePos askLen askBlock i instr).length =
      instrWidth askLen instr := by
  cases instr with
  | askBit d idx => exact haskLen i d idx
  | _ => rfl

/-- Translate an entire `FlatInstr` program into `RecInstr W`. -/
def expandFlatProg {w1 W : ℕ} (e : Fin w1 ↪ Fin W) (prog : List (FlatInstr w1))
    (basePc : ℕ) (lenReg : Fin W) (usePos : Bool)
    (askLen : ℕ) (askBlock : ℕ → Fin w1 → Fin w1 → List (RecInstr W)) : List (RecInstr W) :=
  (List.finRange prog.length).flatMap fun i =>
    expandFlatInstr e prog basePc lenReg usePos askLen askBlock i.val prog[i.val]

private theorem sum_finRange_take_eq {w1 W : ℕ} (e : Fin w1 ↪ Fin W) (prog : List (FlatInstr w1))
    (basePc : ℕ) (lenReg : Fin W) (usePos : Bool)
    (askLen : ℕ) (askBlock : ℕ → Fin w1 → Fin w1 → List (RecInstr W))
    (haskLen : ∀ i d idx, (askBlock i d idx).length = askLen) :
    ∀ k ≤ prog.length,
      (((List.finRange prog.length).take k).map fun i =>
        (expandFlatInstr e prog basePc lenReg usePos askLen askBlock i.val prog[i.val]).length).sum =
      expOffset prog askLen k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < prog.length := hk
    have hk_fin : k < (List.finRange prog.length).length := by simpa using hk_lt
    rw [List.take_succ_eq_append_getElem hk_fin, List.map_append, List.sum_append,
      ih (Nat.le_of_succ_le hk), expOffset_succ prog askLen hk_lt]
    simp only [List.map_singleton, List.sum_singleton, List.getElem_finRange]
    rw [expandFlatInstr_length e prog basePc lenReg usePos askLen askBlock haskLen]
    rfl

theorem expandFlatProg_length {w1 W : ℕ} (e : Fin w1 ↪ Fin W) (prog : List (FlatInstr w1))
    (basePc : ℕ) (lenReg : Fin W) (usePos : Bool)
    (askLen : ℕ) (askBlock : ℕ → Fin w1 → Fin w1 → List (RecInstr W))
    (haskLen : ∀ i d idx, (askBlock i d idx).length = askLen) :
    (expandFlatProg e prog basePc lenReg usePos askLen askBlock).length =
      expOffset prog askLen prog.length := by
  unfold expandFlatProg
  rw [List.length_flatMap]
  have h := sum_finRange_take_eq e prog basePc lenReg usePos askLen askBlock haskLen prog.length (le_refl _)
  rw [List.take_of_length_le (by simp)] at h
  exact h

theorem expandFlatProg_targets {w1 W M : ℕ} (e : Fin w1 ↪ Fin W) (prog : List (FlatInstr w1))
    (basePc : ℕ) (lenReg : Fin W) (usePos : Bool)
    (askLen : ℕ) (askBlock : ℕ → Fin w1 → Fin w1 → List (RecInstr W))
    (haskTgt : ∀ i < prog.length, ∀ d idx, recValidTargets (askBlock i d idx) M)
    (hend : basePc + expOffset prog askLen prog.length ≤ M) :
    recValidTargets (expandFlatProg e prog basePc lenReg usePos askLen askBlock) M := by
  apply recValidTargets_flatMap
  intro i _
  cases hinstr : prog[i.val] with
  | askBit d idx => exact haskTgt i.val i.isLt d idx
  | loadPos d =>
    cases usePos <;> exact recValidTargets_cons trivial recValidTargets_nil
  | branchZero c tgt =>
    apply recValidTargets_cons _ recValidTargets_nil
    exact (Nat.add_le_add_left (expOffset_mono prog askLen (Nat.min_le_right _ _)) basePc).trans hend
  | jump tgt =>
    apply recValidTargets_cons _ recValidTargets_nil
    exact (Nat.add_le_add_left (expOffset_mono prog askLen (Nat.min_le_right _ _)) basePc).trans hend
  | _ => exact recValidTargets_cons trivial recValidTargets_nil

/-- Master simulation theorem for `expandFlatProg`: simulates any `FlatFSM.RunsTo` inside a
host `RecInstr` program with any verified `.askBit` expansion. -/
theorem expandFlatProg_runs {W : ℕ} [NeZero W] {hostProg : List (RecInstr W)}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound basePc : ℕ}
    {sub : FlatFSM} (hv : sub.ValidTargets)
    (e : Fin (sub.words + 1) ↪ Fin W)
    (lenReg : Fin W) (usePos : Bool)
    (askLen askSteps : ℕ) (haskSteps_pos : 1 ≤ askSteps)
    (askBlock : ℕ → Fin (sub.words + 1) → Fin (sub.words + 1) → List (RecInstr W))
    (haskLen : ∀ i d idx, (askBlock i d idx).length = askLen)
    (Pres : Fin W → Prop)
    (hPres_disj : ∀ j, ¬ Pres (e j))
    (hPres_len : Pres lenReg)
    (hslice : SliceAt hostProg
      (expandFlatProg e sub.prog basePc lenReg usePos askLen askBlock) basePc)
    {vLen : ℕ} {vBit : ℕ → Bool} {steps : ℕ}
    {regs0 : Fin W → ℕ} {subEnd : Fin (sub.words + 1) → ℕ}
    (hb0 : ∀ r, regs0 r < bound)
    (hlenReg_eq : regs0 lenReg = vLen)
    (hsub : sub.RunsTo vLen vBit (if usePos then pos else 0) bound steps (regs0 ∘ e) subEnd)
    (hask : ∀ (i : ℕ) (hi : i < sub.prog.length) (d idx : Fin (sub.words + 1))
      (regs : Fin W → ℕ),
      sub.prog[i] = .askBit d idx →
      SliceAt hostProg (askBlock i d idx) (basePc + expOffset sub.prog askLen i) →
      (∀ r, regs r < bound) →
      (∀ r, Pres r → regs r = regs0 r) →
      ∃ sA ≤ askSteps, ∃ regs',
        RecRunsProg hostProg spec Dom tag scale aux isBit pos bound
          (basePc + expOffset sub.prog askLen i)
          (basePc + expOffset sub.prog askLen i + askLen) sA regs regs' ∧
        regs' ∘ e = Function.update (regs ∘ e) d (vBit (regs (e idx))).toNat ∧
        (∀ r, Pres r → regs' r = regs r)) :
    ∃ hostSteps ≤ steps * askSteps, ∃ regsEnd,
      RecRunsProg hostProg spec Dom tag scale aux isBit pos bound
        basePc (basePc + expOffset sub.prog askLen sub.prog.length) hostSteps regs0 regsEnd ∧
      regsEnd ∘ e = subEnd ∧
      (∀ r, Pres r → regsEnd r = regs0 r) := by
  let vPos := if usePos then pos else 0
  have htrack : ∀ k ≤ steps,
      let subSt := (sub.step vLen vBit vPos)^[k] (0, regs0 ∘ e)
      ∃ hs ≤ k * askSteps, ∃ regsK,
        RecRunsProg hostProg spec Dom tag scale aux isBit pos bound
          basePc (basePc + expOffset sub.prog askLen subSt.1) hs regs0 regsK ∧
        regsK ∘ e = subSt.2 ∧
        (∀ r, Pres r → regsK r = regs0 r) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨0, by simp, regs0, by simpa using RecRunsProg.refl hb0, rfl, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨hs, hhs_le, regsK, hrunK, hcompK, hpresK⟩ := ih (Nat.le_of_succ_le hk)
      set subSt := (sub.step vLen vBit vPos)^[k] (0, regs0 ∘ e)
      have hk_lt : k < steps := hk
      have hpc_lt : subSt.1 < sub.prog.length := hsub.2 k hk_lt
      have hsub_get : sub.prog[subSt.1]? = some sub.prog[subSt.1] :=
        List.getElem?_eq_getElem hpc_lt
      have hstep_sub : sub.step vLen vBit vPos subSt =
          sub.prog[subSt.1].exec vLen vBit vPos subSt.1 subSt.2 := by
        simp [FlatFSM.step, FlatProg.step, hsub_get]
      have hnext_eq : (sub.step vLen vBit vPos)^[k + 1] (0, regs0 ∘ e) =
          sub.prog[subSt.1].exec vLen vBit vPos subSt.1 subSt.2 := by
        rw [Function.iterate_succ_apply']; exact hstep_sub
      have hsub_bd : ∀ j : Fin (sub.words + 1),
          (sub.prog[subSt.1].exec vLen vBit vPos subSt.1 subSt.2).2 j < bound := fun j => by
        have hbd := hsub.1.2 (k + 1) hk j
        change ((sub.step vLen vBit vPos)^[k + 1] (0, regs0 ∘ e)).2 j < bound at hbd
        rw [hnext_eq] at hbd
        exact hbd
      have hbK : ∀ r, regsK r < bound := hrunK.end_bound
      have hvi := hv sub.prog[subSt.1] (List.getElem_mem hpc_lt)
      -- Extract slice for instruction `subSt.1`
      have hfin_lt : subSt.1 < (List.finRange sub.prog.length).length := by simpa using hpc_lt
      have hsl_i : SliceAt hostProg
          (expandFlatInstr e sub.prog basePc lenReg usePos askLen askBlock subSt.1 sub.prog[subSt.1])
          (basePc + expOffset sub.prog askLen subSt.1) := by
        have hsl0 := SliceAt_flatMap hslice subSt.1 hfin_lt
        have hsum := sum_finRange_take_eq e sub.prog basePc lenReg usePos askLen askBlock haskLen
          subSt.1 (Nat.le_of_lt hpc_lt)
        rw [List.getElem_finRange, hsum] at hsl0
        exact hsl0
      -- Helper for single-instruction register update on `e d`
      have hupd_ok : ∀ (d : Fin (sub.words + 1)) (v : ℕ),
          (Function.update regsK (e d) v) ∘ e = Function.update subSt.2 d v ∧
          (∀ r, Pres r → Function.update regsK (e d) v r = regs0 r) := by
        intro d v
        refine ⟨?_, ?_⟩
        · funext j
          by_cases hj : j = d
          · subst hj; simp
          · have hne : e j ≠ e d := fun h => hj (e.injective h)
            simp [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hne,
              ← congrFun hcompK j]
        · intro r hr
          have hne : r ≠ e d := fun h => hPres_disj d (h ▸ hr)
          rw [Function.update_of_ne hne]
          exact hpresK r hr
      -- Helper for next-offset after width-1 instruction
      have hoff_succ1 : ∀ (hw1 : instrWidth askLen sub.prog[subSt.1] = 1),
          basePc + expOffset sub.prog askLen (subSt.1 + 1) =
          basePc + expOffset sub.prog askLen subSt.1 + 1 := by
        intro hw1
        rw [expOffset_succ sub.prog askLen hpc_lt, hw1, Nat.add_assoc]
      cases hinstr : sub.prog[subSt.1] with
      | setConst d v =>
        rw [hinstr] at hsl_i
        have hget1 : hostProg[basePc + expOffset sub.prog askLen subSt.1]? = some (.setConst (e d) v) :=
          hsl_i.single
        have hv_lt : v < bound := by simpa [hinstr, FlatInstr.exec] using hsub_bd d
        have hs1 := RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
          (aux := aux) (isBit := isBit) (pos := pos) hget1 (fun _ _ _ _ _ h => by cases h) hbK
          (update_lt_bound hbK hv_lt)
        have hpc1 := hoff_succ1 (by simp [hinstr, instrWidth])
        obtain ⟨hcomp', hpres'⟩ := hupd_ok d v
        refine ⟨hs + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, Function.update regsK (e d) v,
          ?_, ?_, hpres'⟩
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec, RecInstr.execWith, hpc1] using hrunK.trans hs1
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec] using hcomp'
      | copy d s =>
        rw [hinstr] at hsl_i
        have hget1 : hostProg[basePc + expOffset sub.prog askLen subSt.1]? = some (.copy (e d) (e s)) :=
          hsl_i.single
        have hs_eq : regsK (e s) = subSt.2 s := congrFun hcompK s
        have hv_lt : subSt.2 s < bound := by simpa [hinstr, FlatInstr.exec] using hsub_bd d
        have hs1 := RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
          (aux := aux) (isBit := isBit) (pos := pos) hget1 (fun _ _ _ _ _ h => by cases h) hbK
          (by simpa [RecInstr.execWith, hs_eq] using update_lt_bound hbK hv_lt)
        have hpc1 := hoff_succ1 (by simp [hinstr, instrWidth])
        obtain ⟨hcomp', hpres'⟩ := hupd_ok d (subSt.2 s)
        refine ⟨hs + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, Function.update regsK (e d) (subSt.2 s),
          ?_, ?_, hpres'⟩
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec, RecInstr.execWith, hs_eq, hpc1] using hrunK.trans hs1
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec] using hcomp'
      | loadLen d =>
        rw [hinstr] at hsl_i
        have hget1 : hostProg[basePc + expOffset sub.prog askLen subSt.1]? = some (.copy (e d) lenReg) :=
          hsl_i.single
        have hl_eq : regsK lenReg = vLen := by rw [hpresK lenReg hPres_len, hlenReg_eq]
        have hv_lt : vLen < bound := by simpa [hinstr, FlatInstr.exec] using hsub_bd d
        have hs1 := RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
          (aux := aux) (isBit := isBit) (pos := pos) hget1 (fun _ _ _ _ _ h => by cases h) hbK
          (by simpa [RecInstr.execWith, hl_eq] using update_lt_bound hbK hv_lt)
        have hpc1 := hoff_succ1 (by simp [hinstr, instrWidth])
        obtain ⟨hcomp', hpres'⟩ := hupd_ok d vLen
        refine ⟨hs + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, Function.update regsK (e d) vLen,
          ?_, ?_, hpres'⟩
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec, RecInstr.execWith, hl_eq, hpc1] using hrunK.trans hs1
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec] using hcomp'
      | loadPos d =>
        rw [hinstr] at hsl_i
        have hv_lt : vPos < bound := by simpa [hinstr, FlatInstr.exec] using hsub_bd d
        have hpc1 := hoff_succ1 (by simp [hinstr, instrWidth])
        obtain ⟨hcomp', hpres'⟩ := hupd_ok d vPos
        cases hup : usePos with
        | false =>
          have hvp0 : vPos = 0 := by simp [vPos, hup]
          have hget1 : hostProg[basePc + expOffset sub.prog askLen subSt.1]? = some (.setConst (e d) 0) := by
            simpa [expandFlatInstr, hup] using hsl_i.single
          have hs1 := RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
            (aux := aux) (isBit := isBit) (pos := pos) hget1 (fun _ _ _ _ _ h => by cases h) hbK
            (by rw [← hvp0]; exact update_lt_bound hbK hv_lt)
          refine ⟨hs + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, Function.update regsK (e d) vPos,
            ?_, ?_, hpres'⟩
          · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec, RecInstr.execWith, hvp0, hpc1] using hrunK.trans hs1
          · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec] using hcomp'
        | true =>
          have hvpP : vPos = pos := by simp [vPos, hup]
          have hget1 : hostProg[basePc + expOffset sub.prog askLen subSt.1]? = some (.loadPos (e d)) := by
            simpa [expandFlatInstr, hup] using hsl_i.single
          have hs1 := RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
            (aux := aux) (isBit := isBit) (pos := pos) hget1 (fun _ _ _ _ _ h => by cases h) hbK
            (by rw [← hvpP]; exact update_lt_bound hbK hv_lt)
          refine ⟨hs + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, Function.update regsK (e d) vPos,
            ?_, ?_, hpres'⟩
          · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec, RecInstr.execWith, hvpP, hpc1] using hrunK.trans hs1
          · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec] using hcomp'
      | arith op d l r =>
        rw [hinstr] at hsl_i
        have hget1 : hostProg[basePc + expOffset sub.prog askLen subSt.1]? =
            some (.arith op (e d) (e l) (e r)) := hsl_i.single
        have hl_eq : regsK (e l) = subSt.2 l := congrFun hcompK l
        have hr_eq : regsK (e r) = subSt.2 r := congrFun hcompK r
        have hv_lt : op.eval (subSt.2 l) (subSt.2 r) < bound := by
          simpa [hinstr, FlatInstr.exec] using hsub_bd d
        have hs1 := RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
          (aux := aux) (isBit := isBit) (pos := pos) hget1 (fun _ _ _ _ _ h => by cases h) hbK
          (by simpa [RecInstr.execWith, hl_eq, hr_eq] using update_lt_bound hbK hv_lt)
        have hpc1 := hoff_succ1 (by simp [hinstr, instrWidth])
        obtain ⟨hcomp', hpres'⟩ := hupd_ok d (op.eval (subSt.2 l) (subSt.2 r))
        refine ⟨hs + 1, by rw [Nat.add_mul, Nat.one_mul]; omega,
          Function.update regsK (e d) (op.eval (subSt.2 l) (subSt.2 r)), ?_, ?_, hpres'⟩
        · rw [hnext_eq, hinstr]
          simpa [FlatInstr.exec, RecInstr.execWith, hl_eq, hr_eq, hpc1] using hrunK.trans hs1
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec] using hcomp'
      | askBit d idx =>
        rw [hinstr] at hsl_i
        have hsl_ask : SliceAt hostProg (askBlock subSt.1 d idx)
            (basePc + expOffset sub.prog askLen subSt.1) := hsl_i
        obtain ⟨sA, hsA_le, regs', hrunA, hcompA, hpresA⟩ :=
          hask subSt.1 hpc_lt d idx regsK hinstr hsl_ask hbK hpresK
        have hi_eq : regsK (e idx) = subSt.2 idx := congrFun hcompK idx
        have hpc1 : basePc + expOffset sub.prog askLen (subSt.1 + 1) =
            basePc + expOffset sub.prog askLen subSt.1 + askLen := by
          rw [expOffset_succ sub.prog askLen hpc_lt, hinstr]
          simp [instrWidth, Nat.add_assoc]
        refine ⟨hs + sA, by rw [Nat.add_mul, Nat.one_mul]; omega, regs', ?_, ?_, ?_⟩
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec, hpc1] using hrunK.trans hrunA
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec, hcompK, hi_eq] using hcompA
        · intro r hr; rw [hpresA r hr, hpresK r hr]
      | branchZero c tgt =>
        rw [hinstr] at hsl_i
        have htgt_le : tgt ≤ sub.prog.length := by simpa [hinstr] using hvi
        have hmin : min tgt sub.prog.length = tgt := Nat.min_eq_left htgt_le
        have hget1 : hostProg[basePc + expOffset sub.prog askLen subSt.1]? =
            some (.branchZero (e c) (basePc + expOffset sub.prog askLen tgt)) := by
          simpa [expandFlatInstr, hmin] using hsl_i.single
        have hc_eq : regsK (e c) = subSt.2 c := congrFun hcompK c
        have hs1 := RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
          (aux := aux) (isBit := isBit) (pos := pos) hget1 (fun _ _ _ _ _ h => by cases h) hbK hbK
        have hpc1 := hoff_succ1 (by simp [hinstr, instrWidth])
        refine ⟨hs + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, regsK, ?_, ?_, hpresK⟩
        · rw [hnext_eq, hinstr]
          by_cases hc0 : subSt.2 c = 0
          · simpa [FlatInstr.exec, RecInstr.execWith, hc_eq, hc0] using hrunK.trans hs1
          · simpa [FlatInstr.exec, RecInstr.execWith, hc_eq, hc0, hpc1] using hrunK.trans hs1
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec] using hcompK
      | jump tgt =>
        rw [hinstr] at hsl_i
        have htgt_le : tgt ≤ sub.prog.length := by simpa [hinstr] using hvi
        have hmin : min tgt sub.prog.length = tgt := Nat.min_eq_left htgt_le
        have hget1 : hostProg[basePc + expOffset sub.prog askLen subSt.1]? =
            some (.jump (basePc + expOffset sub.prog askLen tgt)) := by
          simpa [expandFlatInstr, hmin] using hsl_i.single
        have hs1 := RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
          (aux := aux) (isBit := isBit) (pos := pos) hget1 (fun _ _ _ _ _ h => by cases h) hbK hbK
        refine ⟨hs + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, regsK, ?_, ?_, hpresK⟩
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec, RecInstr.execWith] using hrunK.trans hs1
        · rw [hnext_eq, hinstr]; simpa [FlatInstr.exec] using hcompK
  obtain ⟨hs, hhs_le, regsEnd, hrunEnd, hcompEnd, hpresEnd⟩ := htrack steps (le_refl steps)
  have hend_eq : (sub.step vLen vBit vPos)^[steps] (0, regs0 ∘ e) = (sub.prog.length, subEnd) :=
    hsub.1.1
  rw [hend_eq] at hrunEnd hcompEnd
  exact ⟨hs, hhs_le, regsEnd, hrunEnd, hcompEnd, hpresEnd⟩

/-! ## Branchless 10-instruction `headerInput` bit-reader (`headerAskBlock`) -/

/-- Branchless 10-instruction reader computing `dst := ((headerInput scale aux).read idx).toNat`.
Safe even when `dst = idx`; modifies only `dst`, `rTmp1`, `rTmp2`, `rTmp3`. -/
def headerAskBlock {W : ℕ} (rTmp1 rTmp2 rTmp3 rScale1 rAux : Fin W)
    (dst idx : Fin W) : List (RecInstr W) :=
  [ .arith .less rTmp1 idx rScale1,
    .loadScale rTmp3,
    .arith .less rTmp2 idx rTmp3,
    .arith .mul rTmp2 rTmp1 rTmp2,
    .setConst rTmp3 1,
    .arith .sub rTmp3 rTmp3 rTmp1,
    .arith .sub rTmp1 idx rScale1,
    .arith .less rTmp1 rTmp1 rAux,
    .arith .mul rTmp1 rTmp3 rTmp1,
    .arith .add dst rTmp2 rTmp1 ]

@[simp] theorem headerAskBlock_length {W : ℕ} (rTmp1 rTmp2 rTmp3 rScale1 rAux dst idx : Fin W) :
    (headerAskBlock rTmp1 rTmp2 rTmp3 rScale1 rAux dst idx).length = 10 := rfl

theorem headerAskBlock_targets {W M : ℕ} (rTmp1 rTmp2 rTmp3 rScale1 rAux dst idx : Fin W) :
    recValidTargets (headerAskBlock rTmp1 rTmp2 rTmp3 rScale1 rAux dst idx) M := by
  unfold headerAskBlock
  repeat (first | exact recValidTargets_nil | apply recValidTargets_cons trivial)

theorem headerAskBlock_runs {W : ℕ} [NeZero W] {prog : List (RecInstr W)}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound basePc : ℕ}
    {rTmp1 rTmp2 rTmp3 rScale1 rAux dst idx : Fin W}
    (hnd : [rTmp1, rTmp2, rTmp3, rScale1, rAux].Nodup)
    (hidx_t1 : idx ≠ rTmp1) (hidx_t2 : idx ≠ rTmp2) (hidx_t3 : idx ≠ rTmp3)
    (hscale_lt : scale < bound) (h2_le : 2 ≤ bound)
    (hslice : SliceAt prog (headerAskBlock rTmp1 rTmp2 rTmp3 rScale1 rAux dst idx) basePc)
    {regs : Fin W → ℕ} (hb : ∀ r, regs r < bound)
    (hScale1 : regs rScale1 = scale + 1) (hAux : regs rAux = aux) :
    ∃ regs1,
      RecRunsProg prog spec Dom tag scale aux isBit pos bound basePc (basePc + 10) 10 regs regs1 ∧
      regs1 dst = ((headerInput scale aux).read (regs idx)).toNat ∧
      ∀ r, r ≠ dst → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → regs1 r = regs r := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨ht12, ht13, ht1s, ht1a⟩, ⟨ht23, ht2s, ht2a⟩, ⟨ht3s, ht3a⟩, ⟨hsa, _⟩⟩ := hnd
  have h1_lt : 1 < bound := by omega
  let i := regs idx
  have hi_lt : i < bound := hb idx
  let b1 : ℕ := if i < scale + 1 then 1 else 0
  let b2 : ℕ := if i < scale then 1 else 0
  let p1 : ℕ := b1 * b2
  let nb1 : ℕ := 1 - b1
  let d1 : ℕ := i - (scale + 1)
  let b3 : ℕ := if d1 < aux then 1 else 0
  let p2 : ℕ := nb1 * b3
  let ans : ℕ := p1 + p2
  have hb1_lt : b1 < bound := by dsimp [b1]; split <;> omega
  have hb2_lt : b2 < bound := by dsimp [b2]; split <;> omega
  have hp1_lt : p1 < bound := by dsimp [p1, b1, b2]; split <;> split <;> omega
  have hnb1_lt : nb1 < bound := by dsimp [nb1, b1]; split <;> omega
  have hd1_lt : d1 < bound := (Nat.sub_le i (scale + 1)).trans_lt hi_lt
  have hb3_lt : b3 < bound := by dsimp [b3]; split <;> omega
  have hp2_lt : p2 < bound := by dsimp [p2, nb1, b1, b3]; split <;> split <;> omega
  have hans_eq : ans = ((headerInput scale aux).read i).toNat := by
    rw [headerInput_read]
    by_cases hlt1 : i < scale + 1
    · by_cases hlt2 : i < scale <;> simp [ans, p1, p2, nb1, b1, b2, hlt1, hlt2]
    · by_cases hlt3 : i - (scale + 1) < aux <;> simp [ans, p1, p2, nb1, b1, b3, d1, hlt1, hlt3]
  have hans_lt : ans < bound := by rw [hans_eq]; cases (headerInput scale aux).read i <;> simp <;> omega
  -- Define the 10 intermediate register states
  let r1 := Function.update regs rTmp1 b1
  let r2 := Function.update r1 rTmp3 scale
  let r3 := Function.update r2 rTmp2 b2
  let r4 := Function.update r3 rTmp2 p1
  let r5 := Function.update r4 rTmp3 1
  let r6 := Function.update r5 rTmp3 nb1
  let r7 := Function.update r6 rTmp1 d1
  let r8 := Function.update r7 rTmp1 b3
  let r9 := Function.update r8 rTmp1 p2
  let r10 := Function.update r9 dst ans
  have hr1 : ∀ r, r1 r < bound := update_lt_bound hb hb1_lt
  have hr2 : ∀ r, r2 r < bound := update_lt_bound hr1 hscale_lt
  have hr3 : ∀ r, r3 r < bound := update_lt_bound hr2 hb2_lt
  have hr4 : ∀ r, r4 r < bound := update_lt_bound hr3 hp1_lt
  have hr5 : ∀ r, r5 r < bound := update_lt_bound hr4 h1_lt
  have hr6 : ∀ r, r6 r < bound := update_lt_bound hr5 hnb1_lt
  have hr7 : ∀ r, r7 r < bound := update_lt_bound hr6 hd1_lt
  have hr8 : ∀ r, r8 r < bound := update_lt_bound hr7 hb3_lt
  have hr9 : ∀ r, r9 r < bound := update_lt_bound hr8 hp2_lt
  have hr10 : ∀ r, r10 r < bound := update_lt_bound hr9 hans_lt
  -- Execute each of the 10 straight-line instructions
  have hs0 : RecRunsProg prog spec Dom tag scale aux isBit pos bound basePc (basePc + 1) 1 regs r1 := by
    simpa [RecInstr.execWith, Arith.eval, hScale1, r1, b1, i] using
      RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
        (aux := aux) (isBit := isBit) (pos := pos) hslice.cons_head (fun _ _ _ _ _ h => by cases h) hb
        (by simpa [RecInstr.execWith, Arith.eval, hScale1, b1, i] using hr1)
  have hs1 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 1) (basePc + 2) 1 r1 r2 :=
    RecRunsProg.single hslice.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hr1 hr2
  have hr2_idx : r2 idx = i := by
    simp [r2, r1, Function.update_of_ne hidx_t3, Function.update_of_ne hidx_t1, i]
  have hr2_t3 : r2 rTmp3 = scale := by simp [r2]
  have hs2 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 2) (basePc + 3) 1 r2 r3 := by
    simpa [RecInstr.execWith, Arith.eval, hr2_idx, hr2_t3, r3, b2] using
      RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
        (aux := aux) (isBit := isBit) (pos := pos) hslice.cons_tail.cons_tail.cons_head
        (fun _ _ _ _ _ h => by cases h) hr2 (by simpa [RecInstr.execWith, Arith.eval, hr2_idx, hr2_t3, b2] using hr3)
  have hr3_t1 : r3 rTmp1 = b1 := by
    simp [r3, r2, r1, Function.update_of_ne ht12, Function.update_of_ne ht13]
  have hr3_t2 : r3 rTmp2 = b2 := by simp [r3]
  have hs3 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 3) (basePc + 4) 1 r3 r4 := by
    simpa [RecInstr.execWith, Arith.eval, hr3_t1, hr3_t2, r4, p1] using
      RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
        (aux := aux) (isBit := isBit) (pos := pos) hslice.cons_tail.cons_tail.cons_tail.cons_head
        (fun _ _ _ _ _ h => by cases h) hr3 (by simpa [RecInstr.execWith, Arith.eval, hr3_t1, hr3_t2, p1] using hr4)
  have hs4 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 4) (basePc + 5) 1 r4 r5 :=
    RecRunsProg.single hslice.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
      (fun _ _ _ _ _ h => by cases h) hr4 hr5
  have hr5_t3 : r5 rTmp3 = 1 := by simp [r5]
  have hr5_t1 : r5 rTmp1 = b1 := by
    simp [r5, r4, Function.update_of_ne ht13, Function.update_of_ne ht12, hr3_t1]
  have hs5 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 5) (basePc + 6) 1 r5 r6 := by
    simpa [RecInstr.execWith, Arith.eval, hr5_t3, hr5_t1, r6, nb1] using
      RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
        (aux := aux) (isBit := isBit) (pos := pos)
        hslice.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
        (fun _ _ _ _ _ h => by cases h) hr5 (by simpa [RecInstr.execWith, Arith.eval, hr5_t3, hr5_t1, nb1] using hr6)
  have hr6_idx : r6 idx = i := by
    simp [r6, r5, r4, r3, Function.update_of_ne hidx_t3, Function.update_of_ne hidx_t2, hr2_idx]
  have hr6_s1 : r6 rScale1 = scale + 1 := by
    simp [r6, r5, r4, r3, r2, r1, Function.update_of_ne (Ne.symm ht3s),
      Function.update_of_ne (Ne.symm ht2s), Function.update_of_ne (Ne.symm ht1s), hScale1]
  have hs6 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 6) (basePc + 7) 1 r6 r7 := by
    simpa [RecInstr.execWith, Arith.eval, hr6_idx, hr6_s1, r7, d1] using
      RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
        (aux := aux) (isBit := isBit) (pos := pos)
        hslice.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
        (fun _ _ _ _ _ h => by cases h) hr6 (by simpa [RecInstr.execWith, Arith.eval, hr6_idx, hr6_s1, d1] using hr7)
  have hr7_t1 : r7 rTmp1 = d1 := by simp [r7]
  have hr7_aux : r7 rAux = aux := by
    simp [r7, r6, r5, r4, r3, r2, r1, Function.update_of_ne (Ne.symm ht1a),
      Function.update_of_ne (Ne.symm ht3a), Function.update_of_ne (Ne.symm ht2a), hAux]
  have hs7 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 7) (basePc + 8) 1 r7 r8 := by
    simpa [RecInstr.execWith, Arith.eval, hr7_t1, hr7_aux, r8, b3] using
      RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
        (aux := aux) (isBit := isBit) (pos := pos)
        hslice.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
        (fun _ _ _ _ _ h => by cases h) hr7 (by simpa [RecInstr.execWith, Arith.eval, hr7_t1, hr7_aux, b3] using hr8)
  have hr8_t3 : r8 rTmp3 = nb1 := by
    simp [r8, r7, r6, Function.update_of_ne (Ne.symm ht13)]
  have hr8_t1 : r8 rTmp1 = b3 := by simp [r8]
  have hs8 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 8) (basePc + 9) 1 r8 r9 := by
    simpa [RecInstr.execWith, Arith.eval, hr8_t3, hr8_t1, r9, p2] using
      RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
        (aux := aux) (isBit := isBit) (pos := pos)
        hslice.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
        (fun _ _ _ _ _ h => by cases h) hr8 (by simpa [RecInstr.execWith, Arith.eval, hr8_t3, hr8_t1, p2] using hr9)
  have hr9_t2 : r9 rTmp2 = p1 := by
    simp [r9, r8, r7, r6, r5, r4, Function.update_of_ne (Ne.symm ht12), Function.update_of_ne ht23]
  have hr9_t1 : r9 rTmp1 = p2 := by simp [r9]
  have hs9 : RecRunsProg prog spec Dom tag scale aux isBit pos bound (basePc + 9) (basePc + 10) 1 r9 r10 := by
    simpa [RecInstr.execWith, Arith.eval, hr9_t2, hr9_t1, r10, ans] using
      RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
        (aux := aux) (isBit := isBit) (pos := pos)
        hslice.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
        (fun _ _ _ _ _ h => by cases h) hr9 (by simpa [RecInstr.execWith, Arith.eval, hr9_t2, hr9_t1, ans] using hr10)
  have htot := ((((((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6).trans hs7).trans hs8).trans hs9
  refine ⟨r10, htot, by simp [r10, hans_eq, i], ?_⟩
  intro r hd ht1 ht2 ht3
  simp [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1,
    Function.update_of_ne hd, Function.update_of_ne ht1,
    Function.update_of_ne ht2, Function.update_of_ne ht3]

end DepthReduction.Uniform.ContractingStack
