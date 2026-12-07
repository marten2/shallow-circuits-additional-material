module

public import DepthReduction.Uniform.TerminalMergeExitAxisCount
public import DepthReduction.Uniform.TerminalMergeExitCompile
public import DepthReduction.Uniform.LinearExitCircuit

/-! # Single-round linear matrix and direct graph-edge scanners

For a single merge round, the placed extraction axes have disjoint control ports
and data targets (`ExitCompile.PortDisjoint`). Under `PortDisjoint`:
- `ExitCompile.linear us` is an involution (`(linear us).symm = linear us`),
  whose `(i, j)` entry is computed by a single counter-machine scan over the
  selected extraction axis stream.
- The phase polynomial `ExitCompile.directEdges us` is enumerated by a nested
  counter-machine scan over the same stream, providing the edge count and left
  and right endpoints directly to `GraphPhaseEmit.emit`.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode SerializedScan Manuscript Merge Paper.Composition
  ExtractionClifford ExitTransfer ExitCompile LinearExitCircuit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-! ## Pure algebra under `PortDisjoint` -/

/-- Convert a placed physical axis into its serialized code tuple. -/
def axisCodeOfAxis {n : ℕ} (a : ExitTransfer.Axis (Fin n)) : ExitAxisCode :=
  ⟨a.x, a.port.val, a.data.val⟩

/-- When control ports are disjoint from data targets, the linear transfer
map is an involution. -/
theorem linear_symm_eq_of_portDisjoint {W : Type} [DecidableEq W]
    (us : List (ExitTransfer.Axis W)) (disjoint : PortDisjoint us) :
    (ExitCompile.linear us).symm = ExitCompile.linear us := by
  have invol : ∀ y : W → Bool,
      LinearNetwork.backward (ExitCompile.linear us)
        (LinearNetwork.backward (ExitCompile.linear us) y) = y := by
    intro y
    let z := LinearNetwork.backward (ExitCompile.linear us) y
    funext j
    have mapEq : (xPorts us j).map z = (xPorts us j).map y := by
      apply List.map_congr_left
      intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      have ha' : a ∈ us := (List.mem_filter.mp ha).1
      have empty : xPorts us a.port = [] := by
        unfold xPorts
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro b hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro _ hEq
        exact disjoint a ha' b hb hEq.symm
      rw [show z a.port = LinearNetwork.backward (ExitCompile.linear us) y a.port from rfl,
        linear_coordinate us disjoint a.port y, empty]
      simp [Junction.parity]
    rw [show LinearNetwork.backward (ExitCompile.linear us) z j =
          xor (z j) (Junction.parity ((xPorts us j).map z)) from
        linear_coordinate us disjoint j z,
      mapEq,
      show z j = xor (y j) (Junction.parity ((xPorts us j).map y)) from
        linear_coordinate us disjoint j y]
    cases y j <;> cases Junction.parity ((xPorts us j).map y) <;> rfl
  apply LinearEquiv.ext
  intro v
  rw [LinearEquiv.symm_apply_eq]
  let y : W → Bool := fun w => decide (v w = 1)
  have enc : LinearNetwork.encode y = v := by
    funext w
    have all (r : ZMod 2) : r = 0 ∨ r = 1 := by decide +revert
    rcases all (v w) with h | h <;> simp [LinearNetwork.encode, y, h]
  rw [← enc]
  have h := congrArg LinearNetwork.encode (invol y)
  rw [LinearNetwork.encode_backward, LinearNetwork.encode_backward] at h
  exact h.symm

/-- Single-axis update for scanning entry `(i, j)` of `linear us`. -/
def scanLinearStep (i j : ℕ) (acc : Bool) (a : ExitAxisCode) : Bool :=
  if a.x && decide (a.control = i) && decide (a.target = j) then !acc else acc

/-- Entry `(i, j)` computed by scanning serialized extraction axes. -/
def scanLinearBit (i j : ℕ) (codes : List ExitAxisCode) : Bool :=
  codes.foldl (scanLinearStep i j) (decide (i = j))

private theorem scanLinearStep_foldl {n : ℕ} (us : List (ExitTransfer.Axis (Fin n)))
    (i j : Fin n) (acc : Bool) :
    (us.map axisCodeOfAxis).foldl (scanLinearStep i.val j.val) acc =
      xor acc (Junction.parity ((xPorts us j).map fun w => decide (w = i))) := by
  induction us generalizing acc with
  | nil => simp [xPorts, Junction.parity]
  | cons a as ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    unfold xPorts
    rw [List.filter_cons]
    by_cases hx : a.x = true
    · by_cases hd : a.data = j
      · have hd' : a.data.val = j.val := congrArg Fin.val hd
        by_cases hp : a.port = i
        · have hp' : a.port.val = i.val := congrArg Fin.val hp
          have hstep : scanLinearStep i.val j.val acc (axisCodeOfAxis a) = !acc := by
            simp [scanLinearStep, axisCodeOfAxis, hx, hd', hp']
          rw [hstep]
          simp only [hx, hd, decide_true, Bool.and_self, ite_true, List.map_cons, Junction.parity,
            List.foldr_cons, hp]
          cases acc <;> simp
        · have hp' : a.port.val ≠ i.val := fun h => hp (Fin.ext h)
          have hstep : scanLinearStep i.val j.val acc (axisCodeOfAxis a) = acc := by
            simp [scanLinearStep, axisCodeOfAxis, hx, hd', hp']
          rw [hstep]
          simp only [hx, hd, decide_true, Bool.and_self, ite_true, List.map_cons, Junction.parity,
            List.foldr_cons, hp, decide_false]
          cases acc <;> simp
      · have hd' : a.data.val ≠ j.val := fun h => hd (Fin.ext h)
        have hstep : scanLinearStep i.val j.val acc (axisCodeOfAxis a) = acc := by
          simp [scanLinearStep, axisCodeOfAxis, hx, hd']
        rw [hstep]
        simp only [hx, hd, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
    · have hxf : a.x = false := Bool.eq_false_iff.mpr hx
      have hstep : scanLinearStep i.val j.val acc (axisCodeOfAxis a) = acc := by
        simp [scanLinearStep, axisCodeOfAxis, hxf]
      rw [hstep]
      simp only [hxf, Bool.false_and, Bool.false_eq_true, ite_false]

theorem scanLinearBit_eq_coefficients {n : ℕ} (us : List (ExitTransfer.Axis (Fin n)))
    (disjoint : PortDisjoint us) (k : Incidence n) :
    let p := (finProdFinEquiv : Fin n × Fin n ≃ Incidence n).symm k
    scanLinearBit p.1.val p.2.val (us.map axisCodeOfAxis) =
      LinearExitCircuit.coefficients (ExitCompile.linear us) k := by
  intro p
  change (us.map axisCodeOfAxis).foldl (scanLinearStep p.1.val p.2.val) (decide (p.1.val = p.2.val)) =
    decide ((ExitCompile.linear us) (Pi.single p.1 1) p.2 = 1)
  rw [scanLinearStep_foldl us p.1 p.2]
  have diag : decide (p.1.val = p.2.val) = decide (p.2 = p.1) := by
    by_cases h : p.2 = p.1
    · rw [h]; simp
    · have hv : p.1.val ≠ p.2.val := fun eq => h (Fin.ext eq.symm)
      simp [h, hv]
  rw [diag]
  have ent := linear_entry us disjoint p.1 p.2
  cases hb : xor (decide (p.2 = p.1)) (Junction.parity ((xPorts us p.2).map fun w => decide (w = p.1)))
  · have hne : (ExitCompile.linear us) (Pi.single p.1 1) p.2 ≠ 1 := by
      intro h1
      have := ent.mp h1
      rw [hb] at this
      cases this
    rw [decide_eq_false hne]
  · have heq : (ExitCompile.linear us) (Pi.single p.1 1) p.2 = 1 := ent.mpr hb
    rw [decide_eq_true heq]

/-- Forward-scan enumeration of the direct CZ + later-X graph edges. -/
def scanDirectEdges {W : Type} [DecidableEq W] : List (ExitTransfer.Axis W) → List (W × W)
  | [] => []
  | a :: as => directAxisEdges a as ++ scanDirectEdges as

theorem scanDirectEdges_bit {W : Type} [DecidableEq W]
    (us : List (ExitTransfer.Axis W)) (disjoint : PortDisjoint us) (y : W → Bool) :
    PreparationGraph.bit (scanDirectEdges us) y = (ExitTransfer.transfer us y).2 := by
  have same : PreparationGraph.bit (scanDirectEdges us) y = PreparationGraph.bit (directEdges us) y := by
    clear disjoint
    induction us with
    | nil => rfl
    | cons a as ih =>
      rw [scanDirectEdges, directEdges, PreparationGraph.bit_append, PreparationGraph.bit_append, ih, Bool.xor_comm]
  exact same.trans (directEdges_bit us disjoint y)

/-- Code-level forward-scan edges for a single Z-axis and its tail. -/
def directCodeEdges (a : ExitAxisCode) (as : List ExitAxisCode) : List (ℕ × ℕ) :=
  if a.x then []
  else (a.control, a.target) ::
    (as.filter (fun b => b.x && decide (b.target = a.target))).map (fun b => (a.control, b.control))

/-- Code-level forward-scan enumeration of all direct graph edges. -/
def scanDirectCodeEdges : List ExitAxisCode → List (ℕ × ℕ)
  | [] => []
  | a :: as => directCodeEdges a as ++ scanDirectCodeEdges as

theorem directCodeEdges_map {n : ℕ} (a : ExitTransfer.Axis (Fin n)) (as : List (ExitTransfer.Axis (Fin n))) :
    directCodeEdges (axisCodeOfAxis a) (as.map axisCodeOfAxis) =
      (directAxisEdges a as).map (fun p => (p.1.val, p.2.val)) := by
  unfold directCodeEdges directAxisEdges
  cases hx : a.x
  · simp only [axisCodeOfAxis, hx, Bool.false_eq_true, ite_false, List.map_cons, xPorts,
      List.filter_map, List.map_map]
    have filt : (as.filter fun x => x.x && decide (x.data.val = a.data.val)) =
        (as.filter fun x => x.x && decide (x.data = a.data)) := by
      apply List.filter_congr
      intro b _
      simp [Fin.ext_iff]
    change (a.port.val, a.data.val) ::
        List.map (fun b : ExitTransfer.Axis (Fin n) => (a.port.val, b.port.val))
          (as.filter fun x => x.x && decide (x.data.val = a.data.val)) =
      (a.port.val, a.data.val) ::
        List.map (fun b : ExitTransfer.Axis (Fin n) => (a.port.val, b.port.val))
          (as.filter fun x => x.x && decide (x.data = a.data))
    rw [filt]
  · simp [axisCodeOfAxis, hx]

theorem scanDirectCodeEdges_map {n : ℕ} (us : List (ExitTransfer.Axis (Fin n))) :
    scanDirectCodeEdges (us.map axisCodeOfAxis) =
      (scanDirectEdges us).map (fun p => (p.1.val, p.2.val)) := by
  induction us with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, scanDirectCodeEdges, scanDirectEdges, List.map_append,
      directCodeEdges_map, ih]

theorem directCodeEdges_length_le (a : ExitAxisCode) (as : List ExitAxisCode) :
    (directCodeEdges a as).length ≤ as.length + 1 := by
  unfold directCodeEdges
  cases a.x
  · simp only [Bool.false_eq_true, ite_false, List.length_cons, List.length_map]
    exact Nat.add_le_add_right (List.length_filter_le ..) 1
  · simp

theorem scanDirectCodeEdges_length_le (codes : List ExitAxisCode) :
    (scanDirectCodeEdges codes).length ≤ codes.length * codes.length := by
  induction codes with
  | nil => simp [scanDirectCodeEdges]
  | cons a as ih =>
    rw [scanDirectCodeEdges, List.length_append, List.length_cons]
    have h1 := directCodeEdges_length_le a as
    have h2 : as.length * as.length + (as.length + 1) ≤ (as.length + 1) * (as.length + 1) := by
      rw [Nat.add_mul, Nat.mul_add]
      omega
    omega

/-! ## Inequality helper expression -/

/-- Evaluates to zero iff the two bounded sub-expressions have equal values. -/
def exprNeq {r : ℕ} (a b : Expr r) : Expr r :=
  .arith .add (.arith .sub a b) (.arith .sub b a)

theorem exprNeq_eval_eq_zero {r cap : ℕ} (pos : 0 < cap) (t : Input) (p : ℕ)
    (s : Fin r → Fin cap) (a b : Expr r) :
    ((exprNeq a b).eval pos t p s).val = 0 ↔
      (a.eval pos t p s).val = (b.eval pos t p s).val := by
  let va := (a.eval pos t p s).val
  let vb := (b.eval pos t p s).val
  have hva : va < cap := (a.eval pos t p s).isLt
  have hvb : vb < cap := (b.eval pos t p s).isLt
  have hsub1 : (va - vb) % cap = va - vb := Nat.mod_eq_of_lt (by omega)
  have hsub2 : (vb - va) % cap = vb - va := Nat.mod_eq_of_lt (by omega)
  have hsum : ((va - vb) + (vb - va)) < cap := by omega
  change (((va - vb) % cap) + ((vb - va) % cap)) % cap = 0 ↔ va = vb
  rw [hsub1, hsub2, Nat.mod_eq_of_lt hsum]
  omega

/-! ## CounterMachine 1: linear matrix entry query -/

def linPlace : Fin 5 ↪ Fin 9 := Fin.castLEEmb (by decide : 5 ≤ 9)

/-- One scan tick over an `ExitAxisCode` record for the linear matrix entry. -/
def exitLinearTick : Code 9 :=
  .branch (.arith .sub .length (.reg 0))
    (.seq (readExitAxis.place linPlace)
      (.branch (.reg 1)
        (.branch (exprNeq (.reg 2) (.reg 6)) .skip
          (.branch (exprNeq (.reg 3) (.reg 7)) .skip
            (.set 8 (.arith .sub (.const 1) (.reg 8)))))
        .skip))
    .skip

private theorem exitLinearTick_end {cap : ℕ} (input : Input) (pos : ℕ)
    (fits : input.length < cap) (s : Fin 9 → Fin cap) (atEnd : (s 0).val = input.length) :
    exitLinearTick.run (by omega : 0 < cap) input pos s = s := by
  simp [exitLinearTick, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt fits, atEnd]

private theorem exitLinearTick_one {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (fits : input.length < cap) (a : ExitAxisCode) (front rest : List Bool)
    (s : Fin 9 → Fin cap) (tape : input = Input.ofList (front ++ a.bits ++ rest))
    (atFront : (s 0).val = front.length)
    (i j : ℕ) (hi : (s 6).val = i) (hj : (s 7).val = j)
    (acc : Bool) (hacc : (s 8).val = acc.toNat) :
    let t := exitLinearTick.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + a.bits.length ∧
      (t 6).val = i ∧ (t 7).val = j ∧
      (t 8).val = (scanLinearStep i j acc a).toNat := by
  have positive : 0 < cap := by omega
  let u := (readExitAxis.place linPlace).run positive input pos s
  have step := readExitAxis_correct input pos large fits a front rest (s ∘ linPlace) tape atFront
  obtain ⟨same, frame⟩ := Code.run_place linPlace positive input pos s readExitAxis
  have u0 : (u 0).val = front.length + a.bits.length := by
    change ((u ∘ linPlace) 0).val = _; rw [same]; exact step.1
  have u1 : (u 1).val = a.opcodeValue := by
    change ((u ∘ linPlace) 1).val = _; rw [same]; exact step.2 .opcode
  have u2 : (u 2).val = a.control := by
    change ((u ∘ linPlace) 2).val = _; rw [same]; exact step.2 .control
  have u3 : (u 3).val = a.target := by
    change ((u ∘ linPlace) 3).val = _; rw [same]; exact step.2 .target
  have keep6 : u 6 = s 6 := frame 6 (by rintro ⟨k, hk⟩; have := k.isLt; have := congrArg Fin.val hk; dsimp [linPlace] at this; omega)
  have keep7 : u 7 = s 7 := frame 7 (by rintro ⟨k, hk⟩; have := k.isLt; have := congrArg Fin.val hk; dsimp [linPlace] at this; omega)
  have keep8 : u 8 = s 8 := frame 8 (by rintro ⟨k, hk⟩; have := k.isLt; have := congrArg Fin.val hk; dsimp [linPlace] at this; omega)
  have u6 : (u 6).val = i := by rw [keep6, hi]
  have u7 : (u 7).val = j := by rw [keep7, hj]
  have u8 : (u 8).val = acc.toNat := by rw [keep8, hacc]
  have inputLen : input.length = front.length + a.bits.length + rest.length := by
    rw [tape]; simp [Input.ofList]; omega
  have go : (input.length - (s 0).val) % cap ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega), atFront]
    have := a.bits_nonempty; omega
  have unfoldTick : exitLinearTick.run positive input pos s =
      (Code.branch (.reg 1)
        (.branch (exprNeq (.reg 2) (.reg 6)) .skip
          (.branch (exprNeq (.reg 3) (.reg 7)) .skip
            (.set 8 (.arith .sub (.const 1) (.reg 8)))))
        .skip).run positive input pos u := by
    simp only [exitLinearTick, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt fits, ite_eq_right go]
    rfl
  dsimp only
  rw [unfoldTick]
  cases hx : a.x
  · have hzero : (u 1).val = 0 := by rw [u1, ExitAxisCode.opcodeValue, hx]; rfl
    simp only [Code.run, Expr.eval, hzero, ite_true, scanLinearStep, hx, Bool.false_and]
    exact ⟨u0, u6, u7, u8⟩
  · have hnz : (u 1).val ≠ 0 := by rw [u1, ExitAxisCode.opcodeValue, hx]; decide
    simp only [Code.run, Expr.eval, hnz, ite_false]
    by_cases hc : a.control = i
    · have hceq : ((exprNeq (.reg 2) (.reg 6)).eval positive input pos u).val = 0 :=
        (exprNeq_eval_eq_zero positive input pos u _ _).mpr (by simp [Expr.eval, u2, u6, hc])
      simp only [hceq, ite_true]
      by_cases ht : a.target = j
      · have hteq : ((exprNeq (.reg 3) (.reg 7)).eval positive input pos u).val = 0 :=
          (exprNeq_eval_eq_zero positive input pos u _ _).mpr (by simp [Expr.eval, u3, u7, ht])
        simp only [hteq, ite_true, Arith.eval,
          Function.update_of_ne (by decide : (0 : Fin 9) ≠ 8),
          Function.update_of_ne (by decide : (6 : Fin 9) ≠ 8),
          Function.update_of_ne (by decide : (7 : Fin 9) ≠ 8),
          Function.update_self, u8, scanLinearStep, hx, hc, ht, Bool.true_and, decide_true]
        refine ⟨u0, u6, u7, ?_⟩
        rw [Nat.mod_eq_of_lt large]
        cases acc <;> simp [Nat.mod_eq_of_lt large]
      · have htne : ((exprNeq (.reg 3) (.reg 7)).eval positive input pos u).val ≠ 0 :=
          mt (exprNeq_eval_eq_zero positive input pos u _ _).mp (by simp [Expr.eval, u3, u7, ht])
        simp only [htne, ite_false, scanLinearStep, hx, hc, ht,
          Bool.true_and, decide_true, decide_false, Bool.and_false]
        exact ⟨u0, u6, u7, u8⟩
    · have hcne : ((exprNeq (.reg 2) (.reg 6)).eval positive input pos u).val ≠ 0 :=
        mt (exprNeq_eval_eq_zero positive input pos u _ _).mp (by simp [Expr.eval, u2, u6, hc])
      simp only [hcne, ite_false, scanLinearStep, hx, hc,
        Bool.true_and, decide_false, Bool.false_and]
      exact ⟨u0, u6, u7, u8⟩

private theorem exitLinearTick_walk {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (fits : input.length < cap) (codes : List ExitAxisCode) (front : List Bool)
    (s : Fin 9 → Fin cap) (tape : input = Input.ofList (front ++ codes.flatMap ExitAxisCode.bits))
    (atFront : (s 0).val = front.length)
    (i j : ℕ) (hi : (s 6).val = i) (hj : (s 7).val = j)
    (acc : Bool) (hacc : (s 8).val = acc.toNat) :
    let t := (exitLinearTick.run (by omega : 0 < cap) input pos)^[codes.length] s
    (t 0).val = input.length ∧
      (t 8).val = (codes.foldl (scanLinearStep i j) acc).toNat := by
  induction codes generalizing front s acc with
  | nil =>
    simp [tape, atFront, hacc, Input.ofList]
  | cons a codes ih =>
    have expanded : input = Input.ofList (front ++ a.bits ++ codes.flatMap ExitAxisCode.bits) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    let u := exitLinearTick.run (by omega : 0 < cap) input pos s
    obtain ⟨u0, u6, u7, u8⟩ := exitLinearTick_one input pos large fits a front _ s expanded atFront i j hi hj acc hacc
    have nextTape : input = Input.ofList ((front ++ a.bits) ++ codes.flatMap ExitAxisCode.bits) := by
      simpa only [List.append_assoc] using expanded
    obtain ⟨done, val⟩ := ih (front ++ a.bits) u nextTape (by simpa only [List.length_append] using u0)
      u6 u7 (scanLinearStep i j acc a) u8
    simp only [List.length_cons, Function.iterate_succ_apply, List.foldl_cons]
    exact ⟨done, val⟩

/-- Counter-machine program computing entry `(pos / w, pos % w)` on
`putNat w ++ putNat header ++ codes.flatMap ExitAxisCode.bits`. -/
def exitLinearProgram : Code 9 :=
  .seq (unary 0 5) <|
  .seq (unary 0 4) <|
  .seq (.set 6 (.arith .div .position (.reg 5))) <|
  .seq (.set 7 (.arith .mod .position (.reg 5))) <|
  .seq (.branch (exprNeq (.reg 6) (.reg 7)) (.set 8 (.const 0)) (.set 8 (.const 1))) <|
  .seq (.repeat .length exitLinearTick) <|
  .set 0 (.reg 8)

@[no_expose] def exitLinearBitQuery : Query := .counter ⟨8, 2, exitLinearProgram⟩

theorem exitLinearBitQuery_eval (w header : ℕ) (codes : List ExitAxisCode) (k : Incidence w) :
    let p := (finProdFinEquiv : Fin w × Fin w ≃ Incidence w).symm k
    exitLinearBitQuery.eval
      (Input.ofList (putNat w ++ putNat header ++ codes.flatMap ExitAxisCode.bits)) k.val =
      (scanLinearBit p.1.val p.2.val codes).toNat := by
  intro p
  let t := Input.ofList (putNat w ++ putNat header ++ codes.flatMap ExitAxisCode.bits)
  let cap := (t.length + 2) ^ 3
  have positive : 0 < cap := Nat.pow_pos (by omega)
  have large : 1 < cap := (by decide : 1 < 2 ^ 3).trans_le (Nat.pow_le_pow_left (by omega) 3)
  have fits : t.length < cap := by
    have h1 : t.length + 2 ≤ (t.length + 2) ^ 3 := Nat.le_self_pow (by decide) _
    omega
  have wLtLen : w < t.length := by
    simp only [t, Input.ofList, List.length_append, putNat, List.length_cons, List.length_replicate]
    omega
  have kLt : k.val < cap := by
    have hk : k.val < w * w := k.isLt
    have hsq : w * w < (t.length + 2) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    have hcub : (t.length + 2) ^ 2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have piVal : k.val / w = p.1.val := rfl
  have pjVal : k.val % w = p.2.val := rfl
  have piLt : p.1.val < cap := p.1.isLt.trans (wLtLen.trans fits)
  have pjLt : p.2.val < cap := p.2.isLt.trans (wLtLen.trans fits)
  let s0 : Fin 9 → Fin cap := fun _ => ⟨0, positive⟩
  let s1 := (unary (r := 9) 0 5).run positive t k.val s0
  have tape1 : t = Input.ofList ([] ++ putNat w ++ (putNat header ++ codes.flatMap ExitAxisCode.bits)) := by
    simp [t, List.append_assoc]
  obtain ⟨s1_0, s1_5, _⟩ := unary_correct t k.val large s0 0 5 (by decide) [] _ w tape1 fits rfl
  let s2 := (unary (r := 9) 0 4).run positive t k.val s1
  have tape2 : t = Input.ofList (putNat w ++ putNat header ++ codes.flatMap ExitAxisCode.bits) := rfl
  obtain ⟨s2_0, _, s2_frame⟩ := unary_correct t k.val large s1 0 4 (by decide) (putNat w) _ header tape2 fits
    (by simpa only [List.length_nil, Nat.zero_add] using s1_0)
  have s2_5 : (s2 5).val = w := by
    change ((unary (r := 9) 0 4).run positive t k.val s1 5).val = w
    rw [s2_frame 5 (by decide) (by decide)]; exact s1_5
  let s3 := (Code.set (6 : Fin 9) (.arith .div .position (.reg 5))).run positive t k.val s2
  have s3_0 : (s3 0).val = (putNat w ++ putNat header).length := by
    simpa [s3, Code.run, List.length_append] using s2_0
  have s3_5 : (s3 5).val = w := by simpa [s3, Code.run] using s2_5
  have s3_6 : (s3 6).val = p.1.val := by
    simp only [s3, Code.run, Expr.eval, Arith.eval, Function.update_self,
      Nat.mod_eq_of_lt kLt, s2_5, piVal, Nat.mod_eq_of_lt piLt]
  let s4 := (Code.set (7 : Fin 9) (.arith .mod .position (.reg 5))).run positive t k.val s3
  have s4_0 : (s4 0).val = (putNat w ++ putNat header).length := by simpa [s4, Code.run] using s3_0
  have s4_6 : (s4 6).val = p.1.val := by simpa [s4, Code.run] using s3_6
  have s4_7 : (s4 7).val = p.2.val := by
    simp only [s4, Code.run, Expr.eval, Arith.eval, Function.update_self,
      Nat.mod_eq_of_lt kLt, s3_5, pjVal, Nat.mod_eq_of_lt pjLt]
  let s5 := (Code.branch (exprNeq (.reg 6) (.reg 7)) (.set 8 (.const 0)) (.set 8 (.const 1))).run positive t k.val s4
  have s5_0 : (s5 0).val = (putNat w ++ putNat header).length := by
    dsimp only [s5, Code.run]
    split <;> simp [s4_0]
  have s5_6 : (s5 6).val = p.1.val := by
    dsimp only [s5, Code.run]
    split <;> simp [s4_6]
  have s5_7 : (s5 7).val = p.2.val := by
    dsimp only [s5, Code.run]
    split <;> simp [s4_7]
  have s5_8 : (s5 8).val = (decide (p.1.val = p.2.val)).toNat := by
    dsimp only [s5, Code.run]
    by_cases h : p.1.val = p.2.val
    · have hz : ((exprNeq (.reg 6) (.reg 7)).eval positive t k.val s4).val = 0 :=
        (exprNeq_eval_eq_zero positive t k.val s4 _ _).mpr (by simp [Expr.eval, s4_6, s4_7, h])
      simp [hz, h, Expr.eval, Nat.mod_eq_of_lt large]
    · have hnz : ((exprNeq (.reg 6) (.reg 7)).eval positive t k.val s4).val ≠ 0 :=
        mt (exprNeq_eval_eq_zero positive t k.val s4 _ _).mp (by simp [Expr.eval, s4_6, s4_7, h])
      simp [hnz, h, Expr.eval]
  have enough : codes.length ≤ t.length :=
    (exitAxisBits_length codes).trans (by simp [t, Input.ofList]; omega)
  obtain ⟨atEnd, resVal⟩ := exitLinearTick_walk t k.val large fits codes (putNat w ++ putNat header) s5
    rfl s5_0 p.1.val p.2.val s5_6 s5_7 (decide (p.1.val = p.2.val)) s5_8
  let s6 := (exitLinearTick.run positive t k.val)^[codes.length] s5
  have loop : (exitLinearTick.run positive t k.val)^[t.length] s5 = s6 := by
    have fuel : t.length = (t.length - codes.length) + codes.length := by omega
    rw [congrArg (fun m => (exitLinearTick.run positive t k.val)^[m] s5) fuel,
      Function.iterate_add_apply]
    exact Function.iterate_fixed (exitLinearTick_end t k.val fits s6 atEnd) _
  change ((Code.set (0 : Fin 9) (.reg 8)).run positive t k.val
    ((exitLinearTick.run positive t k.val)^[t.length % cap] s5) 0).val = _
  rw [Nat.mod_eq_of_lt fits, loop]
  simpa only [Code.run, Expr.eval, Function.update_self, scanLinearBit] using resVal

/-! ## CounterMachine 2: direct graph edge count and endpoint queries -/

inductive ExitEdgeMode where
  | count
  | left
  | right

/-- Pure fold state `(seenCount, savedAnswer)` matching registers `8` and `9`. -/
def foldEdgeAnswer (mode : ExitEdgeMode) (pos : ℕ) (acc : ℕ × ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  (acc.1 + 1,
    match mode with
    | .count => acc.2
    | .left => if acc.1 = pos then e.1 else acc.2
    | .right => if acc.1 = pos then e.2 else acc.2)

theorem foldEdgeAnswer_fst (mode : ExitEdgeMode) (pos : ℕ) (es : List (ℕ × ℕ)) (c ans : ℕ) :
    (es.foldl (foldEdgeAnswer mode pos) (c, ans)).1 = c + es.length := by
  induction es generalizing c ans with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, foldEdgeAnswer, ih, List.length_cons]
    omega

theorem foldEdgeAnswer_snd_lt (mode : ExitEdgeMode) (pos : ℕ) (es : List (ℕ × ℕ)) (c ans : ℕ)
    (past : pos < c) :
    (es.foldl (foldEdgeAnswer mode pos) (c, ans)).2 = ans := by
  induction es generalizing c ans with
  | nil => rfl
  | cons e es ih =>
    have hne : c ≠ pos := by omega
    cases mode <;> simp only [List.foldl_cons, foldEdgeAnswer, hne, ite_false] <;>
      exact ih (c + 1) ans (by omega)

theorem foldEdgeAnswer_snd_hit (mode : ExitEdgeMode) (es : List (ℕ × ℕ)) (c ans pos : ℕ)
    (lo : c ≤ pos) (hi : pos < c + es.length) :
    (es.foldl (foldEdgeAnswer mode pos) (c, ans)).2 =
      match mode with
      | .count => ans
      | .left => es[pos - c].1
      | .right => es[pos - c].2 := by
  induction es generalizing c ans with
  | nil => simp at hi; omega
  | cons e es ih =>
    simp only [List.foldl_cons, foldEdgeAnswer]
    by_cases heq : c = pos
    · subst heq
      rw [foldEdgeAnswer_snd_lt mode c es (c + 1) _ (by omega)]
      cases mode <;> simp
    · have hgt : c + 1 ≤ pos := by omega
      have hhi : pos < (c + 1) + es.length := by simp only [List.length_cons] at hi; omega
      have hidx : pos - c = (pos - (c + 1)) + 1 := by omega
      rw [ih (c + 1) _ hgt hhi]
      cases mode <;> simp [hidx]

def edgePlace : Fin 5 ↪ Fin 10 := Fin.castLEEmb (by decide : 5 ≤ 10)

/-- Emit one discovered edge `(u, v)` into `(count, answer)` registers `8` and `9`. -/
def recordEdge (mode : ExitEdgeMode) (u v : Expr 10) : Code 10 :=
  match mode with
  | .count => bump 8
  | .left => .seq (.branch (exprNeq (.reg 8) .position) .skip (.set 9 u)) (bump 8)
  | .right => .seq (.branch (exprNeq (.reg 8) .position) .skip (.set 9 v)) (bump 8)

private theorem recordEdge_correct {cap : ℕ} (mode : ExitEdgeMode) (input : Input) (pos : ℕ)
    (large : 1 < cap) (posFit : pos < cap) (s : Fin 10 → Fin cap)
    (u v : Expr 10) (room : (s 8).val + 1 < cap) :
    let uVal := (u.eval (by omega : 0 < cap) input pos s).val
    let vVal := (v.eval (by omega : 0 < cap) input pos s).val
    let t := (recordEdge mode u v).run (by omega : 0 < cap) input pos s
    (∀ r : Fin 10, r.val < 8 → t r = s r) ∧
      ((t 8).val, (t 9).val) = foldEdgeAnswer mode pos ((s 8).val, (s 9).val) (uVal, vVal) := by
  have positive : 0 < cap := by omega
  cases mode with
  | count =>
    simp only [recordEdge, bump, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt large,
      foldEdgeAnswer]
    refine ⟨fun r hr => Function.update_of_ne (fun h => by subst h; omega) _ _, ?_⟩
    simp [Function.update_self, Nat.mod_eq_of_lt room]
  | left =>
    dsimp only [recordEdge, foldEdgeAnswer]
    by_cases hit : (s 8).val = pos
    · have hz : ((exprNeq (.reg 8) .position).eval positive input pos s).val = 0 :=
        (exprNeq_eval_eq_zero positive input pos s _ _).mpr (by simp [Expr.eval, Nat.mod_eq_of_lt posFit, hit])
      simp only [Code.run, hz, ite_true, bump, Expr.eval, Arith.eval, Nat.mod_eq_of_lt large, ite_eq_left hit]
      refine ⟨fun r hr => by
        rw [Function.update_of_ne (fun h => by subst h; omega),
            Function.update_of_ne (fun h => by subst h; omega)], ?_⟩
      simp [Function.update_self, Nat.mod_eq_of_lt room]
    · have hnz : ((exprNeq (.reg 8) .position).eval positive input pos s).val ≠ 0 :=
        mt (exprNeq_eval_eq_zero positive input pos s _ _).mp (by simp [Expr.eval, Nat.mod_eq_of_lt posFit, hit])
      simp only [Code.run, hnz, ite_false, bump, Expr.eval, Arith.eval, Nat.mod_eq_of_lt large, hit]
      refine ⟨fun r hr => Function.update_of_ne (fun h => by subst h; omega) _ _, ?_⟩
      simp [Function.update_self, Nat.mod_eq_of_lt room]
  | right =>
    dsimp only [recordEdge, foldEdgeAnswer]
    by_cases hit : (s 8).val = pos
    · have hz : ((exprNeq (.reg 8) .position).eval positive input pos s).val = 0 :=
        (exprNeq_eval_eq_zero positive input pos s _ _).mpr (by simp [Expr.eval, Nat.mod_eq_of_lt posFit, hit])
      simp only [Code.run, hz, ite_true, bump, Expr.eval, Arith.eval, Nat.mod_eq_of_lt large, ite_eq_left hit]
      refine ⟨fun r hr => by
        rw [Function.update_of_ne (fun h => by subst h; omega),
            Function.update_of_ne (fun h => by subst h; omega)], ?_⟩
      simp [Function.update_self, Nat.mod_eq_of_lt room]
    · have hnz : ((exprNeq (.reg 8) .position).eval positive input pos s).val ≠ 0 :=
        mt (exprNeq_eval_eq_zero positive input pos s _ _).mp (by simp [Expr.eval, Nat.mod_eq_of_lt posFit, hit])
      simp only [Code.run, hnz, ite_false, bump, Expr.eval, Arith.eval, Nat.mod_eq_of_lt large, hit]
      refine ⟨fun r hr => Function.update_of_ne (fun h => by subst h; omega) _ _, ?_⟩
      simp [Function.update_self, Nat.mod_eq_of_lt room]

/-- Inner loop tick: inspect one subsequent axis `b` for a matching X-control. -/
def exitEdgeInnerTick (mode : ExitEdgeMode) : Code 10 :=
  .branch (.arith .sub .length (.reg 0))
    (.seq (readExitAxis.place edgePlace)
      (.branch (.reg 1)
        (.branch (exprNeq (.reg 3) (.reg 7)) .skip
          (recordEdge mode (.reg 6) (.reg 2)))
        .skip))
    .skip

private theorem exitEdgeInnerTick_end {cap : ℕ} (mode : ExitEdgeMode) (input : Input) (pos : ℕ)
    (fits : input.length < cap) (s : Fin 10 → Fin cap) (atEnd : (s 0).val = input.length) :
    (exitEdgeInnerTick mode).run (by omega : 0 < cap) input pos s = s := by
  simp [exitEdgeInnerTick, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt fits, atEnd]

private theorem exitEdgeInnerTick_one {cap : ℕ} (mode : ExitEdgeMode) (input : Input) (pos : ℕ)
    (large : 1 < cap) (fits : input.length < cap) (posFit : pos < cap)
    (b : ExitAxisCode) (front rest : List Bool) (s : Fin 10 → Fin cap)
    (tape : input = Input.ofList (front ++ b.bits ++ rest))
    (atFront : (s 0).val = front.length)
    (aPort aData : ℕ) (hPort : (s 6).val = aPort) (hData : (s 7).val = aData)
    (room : (s 8).val + 1 < cap) :
    let t := (exitEdgeInnerTick mode).run (by omega : 0 < cap) input pos s
    let emitted := if b.x && decide (b.target = aData) then [(aPort, b.control)] else []
    (t 0).val = front.length + b.bits.length ∧
      t 5 = s 5 ∧ t 6 = s 6 ∧ t 7 = s 7 ∧
      ((t 8).val, (t 9).val) = emitted.foldl (foldEdgeAnswer mode pos) ((s 8).val, (s 9).val) := by
  have positive : 0 < cap := by omega
  let u := (readExitAxis.place edgePlace).run positive input pos s
  have step := readExitAxis_correct input pos large fits b front rest (s ∘ edgePlace) tape atFront
  obtain ⟨same, frame⟩ := Code.run_place edgePlace positive input pos s readExitAxis
  have u0 : (u 0).val = front.length + b.bits.length := by
    change ((u ∘ edgePlace) 0).val = _; rw [same]; exact step.1
  have u1 : (u 1).val = b.opcodeValue := by
    change ((u ∘ edgePlace) 1).val = _; rw [same]; exact step.2 .opcode
  have u2 : (u 2).val = b.control := by
    change ((u ∘ edgePlace) 2).val = _; rw [same]; exact step.2 .control
  have u3 : (u 3).val = b.target := by
    change ((u ∘ edgePlace) 3).val = _; rw [same]; exact step.2 .target
  have keepHi (r : Fin 10) (hr : 5 ≤ r.val) : u r = s r := frame r (by
    rintro ⟨k, hk⟩; have := k.isLt; have := congrArg Fin.val hk; dsimp [edgePlace] at this; omega)
  have u5 : u 5 = s 5 := keepHi 5 (by decide)
  have u6 : u 6 = s 6 := keepHi 6 (by decide)
  have u7 : u 7 = s 7 := keepHi 7 (by decide)
  have u8 : u 8 = s 8 := keepHi 8 (by decide)
  have u9 : u 9 = s 9 := keepHi 9 (by decide)
  have inputLen : input.length = front.length + b.bits.length + rest.length := by
    rw [tape]; simp [Input.ofList]; omega
  have go : (input.length - (s 0).val) % cap ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega), atFront]
    have := b.bits_nonempty; omega
  have unfoldTick : (exitEdgeInnerTick mode).run positive input pos s =
      (Code.branch (.reg 1)
        (.branch (exprNeq (.reg 3) (.reg 7)) .skip (recordEdge mode (.reg 6) (.reg 2)))
        .skip).run positive input pos u := by
    simp only [exitEdgeInnerTick, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt fits, ite_eq_right go]
    rfl
  dsimp only
  rw [unfoldTick]
  cases hx : b.x
  · have hz : (u 1).val = 0 := by rw [u1, ExitAxisCode.opcodeValue, hx]; rfl
    simp only [Code.run, Expr.eval, hz, ite_true, Bool.false_and, Bool.false_eq_true, ite_false, List.foldl_nil]
    exact ⟨u0, u5, u6, u7, by rw [u8, u9]⟩
  · have hnz : (u 1).val ≠ 0 := by rw [u1, ExitAxisCode.opcodeValue, hx]; decide
    simp only [Code.run, Expr.eval, hnz, ite_false]
    by_cases ht : b.target = aData
    · have hteq : ((exprNeq (.reg 3) (.reg 7)).eval positive input pos u).val = 0 :=
        (exprNeq_eval_eq_zero positive input pos u _ _).mpr (by simp [Expr.eval, u3, u7, hData, ht])
      simp only [hteq, ite_true, ht, Bool.true_and, decide_true, List.foldl_cons, List.foldl_nil]
      obtain ⟨pres, pair⟩ := recordEdge_correct mode input pos large posFit u (.reg 6) (.reg 2) (by rw [u8]; exact room)
      refine ⟨by rw [pres 0 (by decide)]; exact u0,
        (pres 5 (by decide)).trans u5, (pres 6 (by decide)).trans u6, (pres 7 (by decide)).trans u7, ?_⟩
      simpa only [Expr.eval, u6, hPort, u2, u8, u9] using pair
    · have htne : ((exprNeq (.reg 3) (.reg 7)).eval positive input pos u).val ≠ 0 :=
        mt (exprNeq_eval_eq_zero positive input pos u _ _).mp (by simp [Expr.eval, u3, u7, hData, ht])
      simp only [htne, ite_false, ht, Bool.true_and, decide_false, Bool.false_eq_true, List.foldl_nil]
      exact ⟨u0, u5, u6, u7, by rw [u8, u9]⟩

private theorem exitEdgeInnerTick_walk {cap : ℕ} (mode : ExitEdgeMode) (input : Input) (pos : ℕ)
    (large : 1 < cap) (fits : input.length < cap) (posFit : pos < cap)
    (as : List ExitAxisCode) (front : List Bool) (s : Fin 10 → Fin cap)
    (tape : input = Input.ofList (front ++ as.flatMap ExitAxisCode.bits))
    (atFront : (s 0).val = front.length)
    (aPort aData : ℕ) (hPort : (s 6).val = aPort) (hData : (s 7).val = aData)
    (room : (s 8).val + as.length < cap) :
    let t := ((exitEdgeInnerTick mode).run (by omega : 0 < cap) input pos)^[as.length] s
    let edges := (as.filter (fun b => b.x && decide (b.target = aData))).map (fun b => (aPort, b.control))
    (t 0).val = input.length ∧ t 5 = s 5 ∧
      ((t 8).val, (t 9).val) = edges.foldl (foldEdgeAnswer mode pos) ((s 8).val, (s 9).val) := by
  induction as generalizing front s with
  | nil =>
    simp [tape, atFront, Input.ofList]
  | cons b as ih =>
    have expanded : input = Input.ofList (front ++ b.bits ++ as.flatMap ExitAxisCode.bits) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have stepRoom : (s 8).val + 1 < cap := by simp only [List.length_cons] at room; omega
    obtain ⟨u0, u5, u6, u7, uPair⟩ := exitEdgeInnerTick_one mode input pos large fits posFit
      b front _ s expanded atFront aPort aData hPort hData stepRoom
    let u := (exitEdgeInnerTick mode).run (by omega : 0 < cap) input pos s
    have u8Le : (u 8).val ≤ (s 8).val + 1 := by
      have h1 : (u 8).val = ((if b.x && decide (b.target = aData) then [(aPort, b.control)] else []).foldl
          (foldEdgeAnswer mode pos) ((s 8).val, (s 9).val)).1 := congrArg Prod.fst uPair
      split at h1 <;> simp [foldEdgeAnswer] at h1 <;> omega
    have nextRoom : (u 8).val + as.length < cap := by simp only [List.length_cons] at room; omega
    have nextTape : input = Input.ofList ((front ++ b.bits) ++ as.flatMap ExitAxisCode.bits) := by
      simpa only [List.append_assoc] using expanded
    have u6Val : (u 6).val = aPort := by change (((exitEdgeInnerTick mode).run _ input pos s) 6).val = _; rw [u6, hPort]
    have u7Val : (u 7).val = aData := by change (((exitEdgeInnerTick mode).run _ input pos s) 7).val = _; rw [u7, hData]
    obtain ⟨done, keep5, resPair⟩ := ih (front ++ b.bits) u nextTape
      (by simpa only [List.length_append] using u0) u6Val u7Val nextRoom
    simp only [List.length_cons, Function.iterate_succ_apply]
    refine ⟨done, keep5.trans u5, ?_⟩
    rw [resPair, show ((u 8).val, (u 9).val) = _ from uPair]
    rw [List.filter_cons]
    by_cases hhit : (b.x && decide (b.target = aData)) = true
    · simp [hhit]
    · simp [hhit]

/-- Outer loop tick: inspect one axis `a`, emit `(a.port, a.data)` and scan the
tail `as` whenever `a.x = false`. -/
def exitEdgeOuterTick (mode : ExitEdgeMode) : Code 10 :=
  .branch (.arith .sub .length (.reg 5))
    (.seq (.set 0 (.reg 5)) <|
     .seq (readExitAxis.place edgePlace) <|
     .seq (.set 5 (.reg 0)) <|
     .branch (.reg 1) .skip <|
       .seq (.set 6 (.reg 2)) <|
       .seq (.set 7 (.reg 3)) <|
       .seq (recordEdge mode (.reg 6) (.reg 7)) <|
       (.repeat .length (exitEdgeInnerTick mode)))
    .skip

private theorem exitEdgeOuterTick_end {cap : ℕ} (mode : ExitEdgeMode) (input : Input) (pos : ℕ)
    (fits : input.length < cap) (s : Fin 10 → Fin cap) (atEnd : (s 5).val = input.length) :
    (exitEdgeOuterTick mode).run (by omega : 0 < cap) input pos s = s := by
  simp [exitEdgeOuterTick, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt fits, atEnd]

private theorem exitEdgeOuterTick_one {cap : ℕ} (mode : ExitEdgeMode) (input : Input) (pos : ℕ)
    (large : 1 < cap) (fits : input.length < cap) (posFit : pos < cap)
    (a : ExitAxisCode) (as : List ExitAxisCode) (front : List Bool) (s : Fin 10 → Fin cap)
    (tape : input = Input.ofList (front ++ a.bits ++ as.flatMap ExitAxisCode.bits))
    (atFront : (s 5).val = front.length)
    (room : (s 8).val + (as.length + 1) < cap) :
    let t := (exitEdgeOuterTick mode).run (by omega : 0 < cap) input pos s
    (t 5).val = front.length + a.bits.length ∧
      ((t 8).val, (t 9).val) =
        (directCodeEdges a as).foldl (foldEdgeAnswer mode pos) ((s 8).val, (s 9).val) := by
  have positive : 0 < cap := by omega
  have inputLen : input.length = front.length + a.bits.length + (as.flatMap ExitAxisCode.bits).length := by
    rw [tape]; simp [Input.ofList]; omega
  have go : (input.length - (s 5).val) % cap ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega), atFront]
    have := a.bits_nonempty; omega
  let s1 := (Code.set (0 : Fin 10) (.reg 5)).run positive input pos s
  have s1_0 : (s1 0).val = front.length := by simp [s1, Code.run, Expr.eval, atFront]
  have s1_8 : s1 8 = s 8 := rfl
  have s1_9 : s1 9 = s 9 := rfl
  let u := (readExitAxis.place edgePlace).run positive input pos s1
  have step := readExitAxis_correct input pos large fits a front (as.flatMap ExitAxisCode.bits)
    (s1 ∘ edgePlace) tape s1_0
  obtain ⟨same, frame⟩ := Code.run_place edgePlace positive input pos s1 readExitAxis
  have u0 : (u 0).val = front.length + a.bits.length := by
    change ((u ∘ edgePlace) 0).val = _; rw [same]; exact step.1
  have u1 : (u 1).val = a.opcodeValue := by
    change ((u ∘ edgePlace) 1).val = _; rw [same]; exact step.2 .opcode
  have u2 : (u 2).val = a.control := by
    change ((u ∘ edgePlace) 2).val = _; rw [same]; exact step.2 .control
  have u3 : (u 3).val = a.target := by
    change ((u ∘ edgePlace) 3).val = _; rw [same]; exact step.2 .target
  have keepHi (r : Fin 10) (hr : 5 ≤ r.val) : u r = s1 r := frame r (by
    rintro ⟨k, hk⟩; have := k.isLt; have := congrArg Fin.val hk; dsimp [edgePlace] at this; omega)
  have u8 : u 8 = s 8 := (keepHi 8 (by decide)).trans s1_8
  have u9 : u 9 = s 9 := (keepHi 9 (by decide)).trans s1_9
  let v := (Code.set (5 : Fin 10) (.reg 0)).run positive input pos u
  have v0 : (v 0).val = front.length + a.bits.length := by simpa [v, Code.run] using u0
  have v1 : (v 1).val = a.opcodeValue := by simpa [v, Code.run] using u1
  have v2 : (v 2).val = a.control := by simpa [v, Code.run] using u2
  have v3 : (v 3).val = a.target := by simpa [v, Code.run] using u3
  have v5 : (v 5).val = front.length + a.bits.length := by simp [v, Code.run, Expr.eval, u0]
  have v8 : v 8 = s 8 := by simpa [v, Code.run] using u8
  have v9 : v 9 = s 9 := by simpa [v, Code.run] using u9
  have unfoldOuter : (exitEdgeOuterTick mode).run positive input pos s =
      (Code.branch (.reg 1) .skip <|
        .seq (.set 6 (.reg 2)) <|
        .seq (.set 7 (.reg 3)) <|
        .seq (recordEdge mode (.reg 6) (.reg 7)) <|
        (.repeat .length (exitEdgeInnerTick mode))).run positive input pos v := by
    simp only [exitEdgeOuterTick, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt fits, ite_eq_right go]
    rfl
  dsimp only
  rw [unfoldOuter]
  cases hx : a.x
  · have hz : (v 1).val = 0 := by rw [v1, ExitAxisCode.opcodeValue, hx]; rfl
    let w1 := (Code.set (6 : Fin 10) (.reg 2)).run positive input pos v
    let w2 := (Code.set (7 : Fin 10) (.reg 3)).run positive input pos w1
    let w3 := (recordEdge mode (.reg 6) (.reg 7)).run positive input pos w2
    have w2_0 : (w2 0).val = front.length + a.bits.length := by simpa [w2, w1, Code.run] using v0
    have w2_5 : (w2 5).val = front.length + a.bits.length := by simpa [w2, w1, Code.run] using v5
    have w2_6 : (w2 6).val = a.control := by simp [w2, w1, Code.run, Expr.eval, v2]
    have w2_7 : (w2 7).val = a.target := by simp [w2, w1, Code.run, Expr.eval, v3]
    have w2_8 : w2 8 = s 8 := by simpa [w2, w1, Code.run] using v8
    have w2_9 : w2 9 = s 9 := by simpa [w2, w1, Code.run] using v9
    obtain ⟨pres, pair0⟩ := recordEdge_correct mode input pos large posFit w2 (.reg 6) (.reg 7)
      (by rw [w2_8]; omega)
    have w3_0 : (w3 0).val = (front ++ a.bits).length := by
      change ((recordEdge mode (.reg 6) (.reg 7)).run positive input pos w2 0).val = _
      rw [pres 0 (by decide), w2_0, List.length_append]
    have w3_5 : (w3 5).val = front.length + a.bits.length := by
      change ((recordEdge mode (.reg 6) (.reg 7)).run positive input pos w2 5).val = _
      rw [pres 5 (by decide), w2_5]
    have w3_6 : (w3 6).val = a.control := by
      change ((recordEdge mode (.reg 6) (.reg 7)).run positive input pos w2 6).val = _
      rw [pres 6 (by decide), w2_6]
    have w3_7 : (w3 7).val = a.target := by
      change ((recordEdge mode (.reg 6) (.reg 7)).run positive input pos w2 7).val = _
      rw [pres 7 (by decide), w2_7]
    have w3_pair : ((w3 8).val, (w3 9).val) =
        foldEdgeAnswer mode pos ((s 8).val, (s 9).val) (a.control, a.target) := by
      simpa only [w3, Expr.eval, w2_6, w2_7, w2_8, w2_9] using pair0
    have w3_8 : (w3 8).val = (s 8).val + 1 := congrArg Prod.fst w3_pair
    have innerTape : input = Input.ofList ((front ++ a.bits) ++ as.flatMap ExitAxisCode.bits) := by
      simpa only [List.append_assoc] using tape
    obtain ⟨innerEnd, innerKeep5, innerPair⟩ := exitEdgeInnerTick_walk mode input pos large fits posFit
      as (front ++ a.bits) w3 innerTape w3_0 a.control a.target w3_6 w3_7 (by rw [w3_8]; omega)
    have enough : as.length ≤ input.length :=
      (exitAxisBits_length as).trans (by rw [inputLen]; omega)
    let wEnd := ((exitEdgeInnerTick mode).run positive input pos)^[as.length] w3
    have innerLoop : ((exitEdgeInnerTick mode).run positive input pos)^[input.length] w3 = wEnd := by
      have fuel : input.length = (input.length - as.length) + as.length := by omega
      rw [congrArg (fun m => ((exitEdgeInnerTick mode).run positive input pos)^[m] w3) fuel,
        Function.iterate_add_apply]
      exact Function.iterate_fixed (exitEdgeInnerTick_end mode input pos fits wEnd innerEnd) _
    have branchZero : (Code.branch (.reg 1) .skip <|
        .seq (.set 6 (.reg 2)) <|
        .seq (.set 7 (.reg 3)) <|
        .seq (recordEdge mode (.reg 6) (.reg 7)) <|
        (.repeat .length (exitEdgeInnerTick mode))).run positive input pos v =
        ((exitEdgeInnerTick mode).run positive input pos)^[input.length % cap] w3 := by
      simp only [Code.run, Expr.eval, hz, ite_true]
      rfl
    rw [branchZero, Nat.mod_eq_of_lt fits, innerLoop]
    have h5 : wEnd 5 = w3 5 := innerKeep5
    have hp : ((wEnd 8).val, (wEnd 9).val) =
        ((as.filter (fun b => b.x && decide (b.target = a.target))).map (fun b => (a.control, b.control))).foldl
          (foldEdgeAnswer mode pos) ((w3 8).val, (w3 9).val) := innerPair
    refine ⟨by rw [h5, w3_5], ?_⟩
    rw [hp, w3_pair]
    simp [directCodeEdges, hx]
  · have hnz : (v 1).val ≠ 0 := by rw [v1, ExitAxisCode.opcodeValue, hx]; decide
    simp only [Code.run, Expr.eval, hnz, ite_false, directCodeEdges, hx, ite_true, List.foldl_nil]
    exact ⟨v5, by rw [v8, v9]⟩

private theorem exitEdgeOuterTick_walk {cap : ℕ} (mode : ExitEdgeMode) (input : Input) (pos : ℕ)
    (large : 1 < cap) (fits : input.length < cap) (posFit : pos < cap)
    (codes : List ExitAxisCode) (front : List Bool) (s : Fin 10 → Fin cap)
    (tape : input = Input.ofList (front ++ codes.flatMap ExitAxisCode.bits))
    (atFront : (s 5).val = front.length)
    (room : (s 8).val + codes.length * codes.length < cap) :
    let t := ((exitEdgeOuterTick mode).run (by omega : 0 < cap) input pos)^[codes.length] s
    (t 5).val = input.length ∧
      ((t 8).val, (t 9).val) =
        (scanDirectCodeEdges codes).foldl (foldEdgeAnswer mode pos) ((s 8).val, (s 9).val) := by
  induction codes generalizing front s with
  | nil =>
    simp [tape, atFront, scanDirectCodeEdges, Input.ofList]
  | cons a as ih =>
    have expanded : input = Input.ofList (front ++ a.bits ++ as.flatMap ExitAxisCode.bits) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have boundSq : as.length * as.length + (as.length + 1) ≤ (as.length + 1) * (as.length + 1) := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    have stepRoom : (s 8).val + (as.length + 1) < cap := by
      simp only [List.length_cons] at room; omega
    obtain ⟨u5, uPair⟩ := exitEdgeOuterTick_one mode input pos large fits posFit a as front s
      expanded atFront stepRoom
    let u := (exitEdgeOuterTick mode).run (by omega : 0 < cap) input pos s
    have uPair' : ((u 8).val, (u 9).val) =
        (directCodeEdges a as).foldl (foldEdgeAnswer mode pos) ((s 8).val, (s 9).val) := uPair
    have u8Le : (u 8).val ≤ (s 8).val + (as.length + 1) := by
      have h1 := congrArg Prod.fst uPair'
      rw [foldEdgeAnswer_fst] at h1
      have h2 := directCodeEdges_length_le a as
      omega
    have nextRoom : (u 8).val + as.length * as.length < cap := by
      simp only [List.length_cons] at room; omega
    have nextTape : input = Input.ofList ((front ++ a.bits) ++ as.flatMap ExitAxisCode.bits) := by
      simpa only [List.append_assoc] using expanded
    obtain ⟨done, resPair⟩ := ih (front ++ a.bits) u nextTape
      (by simpa only [List.length_append] using u5) nextRoom
    simp only [List.length_cons, Function.iterate_succ_apply, scanDirectCodeEdges, List.foldl_append]
    exact ⟨done, resPair.trans (congrArg (fun p => List.foldl (foldEdgeAnswer mode pos) p (scanDirectCodeEdges as)) uPair')⟩

def exitEdgeOutReg : ExitEdgeMode → Fin 10
  | .count => 8
  | .left | .right => 9

/-- Counter-machine program computing direct edge count or endpoint `pos` on
`putNat header ++ codes.flatMap ExitAxisCode.bits`. -/
def exitEdgeProgram (mode : ExitEdgeMode) : Code 10 :=
  .seq (unary 0 4) <|
  .seq (.set 5 (.reg 0)) <|
  .seq (.repeat .length (exitEdgeOuterTick mode)) <|
  .set 0 (.reg (exitEdgeOutReg mode))

@[no_expose] def exitEdgeQuery (mode : ExitEdgeMode) : Query :=
  .counter ⟨9, 2, exitEdgeProgram mode⟩

private theorem exitEdgeProgram_run (mode : ExitEdgeMode) (header : ℕ)
    (codes : List ExitAxisCode) (pos : ℕ)
    (posFit : pos < ((Input.ofList (putNat header ++ codes.flatMap ExitAxisCode.bits)).length + 2) ^ 3) :
    let t := Input.ofList (putNat header ++ codes.flatMap ExitAxisCode.bits)
    let positive : 0 < (t.length + 2) ^ 3 := Nat.pow_pos (by omega)
    let res := (exitEdgeProgram mode).run positive t pos (fun _ => ⟨0, positive⟩)
    (res 0).val =
      match mode with
      | .count => (scanDirectCodeEdges codes).length
      | .left => ((scanDirectCodeEdges codes).foldl (foldEdgeAnswer .left pos) (0, 0)).2
      | .right => ((scanDirectCodeEdges codes).foldl (foldEdgeAnswer .right pos) (0, 0)).2 := by
  let t := Input.ofList (putNat header ++ codes.flatMap ExitAxisCode.bits)
  let cap := (t.length + 2) ^ 3
  have positive : 0 < cap := Nat.pow_pos (by omega)
  have large : 1 < cap := (by decide : 1 < 2 ^ 3).trans_le (Nat.pow_le_pow_left (by omega) 3)
  have fits : t.length < cap := by
    have h1 : t.length + 2 ≤ (t.length + 2) ^ 3 := Nat.le_self_pow (by decide) _
    omega
  let s0 : Fin 10 → Fin cap := fun _ => ⟨0, positive⟩
  let s1 := (unary (r := 10) 0 4).run positive t pos s0
  have tape1 : t = Input.ofList ([] ++ putNat header ++ codes.flatMap ExitAxisCode.bits) := rfl
  obtain ⟨s1_0, _, s1_frame⟩ := unary_correct t pos large s0 0 4 (by decide) [] _ header tape1 fits rfl
  let s2 := (Code.set (5 : Fin 10) (.reg 0)).run positive t pos s1
  have s2_5 : (s2 5).val = (putNat header).length := by
    simpa only [s2, Code.run, Expr.eval, Function.update_self, List.length_nil, Nat.zero_add] using s1_0
  have s2_8 : (s2 8).val = 0 := by
    change ((unary (r := 10) 0 4).run positive t pos s0 8).val = 0
    rw [s1_frame 8 (by decide) (by decide)]
  have s2_9 : (s2 9).val = 0 := by
    change ((unary (r := 10) 0 4).run positive t pos s0 9).val = 0
    rw [s1_frame 9 (by decide) (by decide)]
  have enough : codes.length ≤ t.length :=
    (exitAxisBits_length codes).trans (by simp [t, Input.ofList])
  have sqRoom : codes.length * codes.length < cap := by
    have h1 : codes.length * codes.length ≤ t.length * t.length := Nat.mul_le_mul enough enough
    have h2 : t.length * t.length < (t.length + 2) ^ 2 := by
      rw [pow_two]; exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    have h3 : (t.length + 2) ^ 2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  obtain ⟨atEnd, resPair⟩ := exitEdgeOuterTick_walk mode t pos large fits posFit
    codes (putNat header) s2 rfl s2_5 (by rw [s2_8, Nat.zero_add]; exact sqRoom)
  let s3 := ((exitEdgeOuterTick mode).run positive t pos)^[codes.length] s2
  have loop : ((exitEdgeOuterTick mode).run positive t pos)^[t.length] s2 = s3 := by
    have fuel : t.length = (t.length - codes.length) + codes.length := by omega
    rw [congrArg (fun m => ((exitEdgeOuterTick mode).run positive t pos)^[m] s2) fuel,
      Function.iterate_add_apply]
    exact Function.iterate_fixed (exitEdgeOuterTick_end mode t pos fits s3 atEnd) _
  have pairEq : ((s3 8).val, (s3 9).val) =
      (scanDirectCodeEdges codes).foldl (foldEdgeAnswer mode pos) (0, 0) := by
    simpa only [s3, s2_8, s2_9] using resPair
  change ((Code.set (0 : Fin 10) (.reg (exitEdgeOutReg mode))).run positive t pos
      (((exitEdgeOuterTick mode).run positive t pos)^[t.length % cap] s2) 0).val = _
  rw [Nat.mod_eq_of_lt fits, loop]
  cases mode
  · simp only [exitEdgeOutReg, Code.run, Expr.eval, Function.update_self]
    have h1 := congrArg Prod.fst pairEq
    rw [foldEdgeAnswer_fst, Nat.zero_add] at h1
    exact h1
  · simp only [exitEdgeOutReg, Code.run, Expr.eval, Function.update_self]
    exact congrArg Prod.snd pairEq
  · simp only [exitEdgeOutReg, Code.run, Expr.eval, Function.update_self]
    exact congrArg Prod.snd pairEq

theorem exitEdgeCountQuery_eval (header : ℕ) (codes : List ExitAxisCode) (i : ℕ) :
    (exitEdgeQuery .count).eval (Input.ofList (putNat header ++ codes.flatMap ExitAxisCode.bits)) i =
      (scanDirectCodeEdges codes).length := by
  let t := Input.ofList (putNat header ++ codes.flatMap ExitAxisCode.bits)
  let cap := (t.length + 2) ^ 3
  have positive : 0 < cap := Nat.pow_pos (by omega)
  have h := exitEdgeProgram_run .count header codes (i % cap) (Nat.mod_lt _ positive)
  have sameRun : (exitEdgeProgram .count).run positive t i (fun _ => ⟨0, positive⟩) =
      (exitEdgeProgram .count).run positive t (i % cap) (fun _ => ⟨0, positive⟩) := by
    have modExpr (e : Expr 10) (s : Fin 10 → Fin cap) :
        e.eval positive t i s = e.eval positive t (i % cap) s := by
      induction e <;> simp_all [Expr.eval]
    have modPos (c : Code 10) (s : Fin 10 → Fin cap) :
        c.run positive t i s = c.run positive t (i % cap) s := by
      induction c generalizing s with
      | skip => rfl
      | set r e => simp [Code.run, modExpr]
      | seq a b ha hb => simp [Code.run, ha, hb]
      | branch e a b ha hb => simp [Code.run, modExpr, ha, hb]
      | «repeat» e b hb =>
        simp only [Code.run, modExpr]
        generalize (e.eval positive t (i % cap) s).val = k
        induction k generalizing s with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hb, ih]
    exact modPos _ _
  change ((exitEdgeProgram .count).run positive t i (fun _ => ⟨0, positive⟩) 0).val = _
  rw [sameRun]
  exact h

theorem exitEdgeLeftQuery_eval (header : ℕ) (codes : List ExitAxisCode)
    (k : Fin (scanDirectCodeEdges codes).length) :
    (exitEdgeQuery .left).eval (Input.ofList (putNat header ++ codes.flatMap ExitAxisCode.bits)) k.val =
      (scanDirectCodeEdges codes)[k.val].1 := by
  let t := Input.ofList (putNat header ++ codes.flatMap ExitAxisCode.bits)
  have enough : codes.length ≤ t.length :=
    (exitAxisBits_length codes).trans (by simp [t, Input.ofList])
  have posFit : k.val < (t.length + 2) ^ 3 := by
    have h0 : k.val < codes.length * codes.length := k.isLt.trans_le (scanDirectCodeEdges_length_le codes)
    have h1 : codes.length * codes.length ≤ t.length * t.length := Nat.mul_le_mul enough enough
    have h2 : t.length * t.length < (t.length + 2) ^ 2 := by
      rw [pow_two]; exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    have h3 : (t.length + 2) ^ 2 ≤ (t.length + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have h := exitEdgeProgram_run .left header codes k.val posFit
  rw [foldEdgeAnswer_snd_hit .left (scanDirectCodeEdges codes) 0 0 k.val (Nat.zero_le _) (by simp)] at h
  exact h

theorem exitEdgeRightQuery_eval (header : ℕ) (codes : List ExitAxisCode)
    (k : Fin (scanDirectCodeEdges codes).length) :
    (exitEdgeQuery .right).eval (Input.ofList (putNat header ++ codes.flatMap ExitAxisCode.bits)) k.val =
      (scanDirectCodeEdges codes)[k.val].2 := by
  let t := Input.ofList (putNat header ++ codes.flatMap ExitAxisCode.bits)
  have enough : codes.length ≤ t.length :=
    (exitAxisBits_length codes).trans (by simp [t, Input.ofList])
  have posFit : k.val < (t.length + 2) ^ 3 := by
    have h0 : k.val < codes.length * codes.length := k.isLt.trans_le (scanDirectCodeEdges_length_le codes)
    have h1 : codes.length * codes.length ≤ t.length * t.length := Nat.mul_le_mul enough enough
    have h2 : t.length * t.length < (t.length + 2) ^ 2 := by
      rw [pow_two]; exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    have h3 : (t.length + 2) ^ 2 ≤ (t.length + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have h := exitEdgeProgram_run .right header codes k.val posFit
  rw [foldEdgeAnswer_snd_hit .right (scanDirectCodeEdges codes) 0 0 k.val (Nat.zero_le _) (by simp)] at h
  exact h

end

end DepthReduction.Uniform.TerminalMergeReceiver
