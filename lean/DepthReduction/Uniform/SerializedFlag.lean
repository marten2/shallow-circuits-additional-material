module

public import DepthReduction.Uniform.CliffordValidation
public import DepthReduction.Manuscript.Flag

/-! # Bounded flag-pass resource queries from native circuit tapes

A row scan subtracts the Clifford gate count from the row size. The
outer scan sums the resulting T counts and records their maximum. The
queries provide the exact manuscript flag width on accepted ordinary
source descriptions, without relying on the manuscript's choice of
numbering for auxiliary wires.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open CircuitCode

/-- All gates other than Clifford gates in a native row are T gates. -/
def rowTCount (gs : List GateCode) : ℕ :=
  gs.length - (gs.filter fun g => g.tWire.isNone).length

def countFlagRow : Code 12 :=
  .seq (unary 0 6) (.seq (.set 10 (.const 0))
    (.seq (.repeat (.reg 6) countGate) (.set 8 (.arith .sub (.reg 6) (.reg 10)))))

theorem countFlagRow_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (gs : List GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putList putGate gs ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length) (room : gs.length < cap) :
    let t := countFlagRow.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putList putGate gs).length ∧ (t 8).val = rowTCount gs ∧
      ∀ j : Fin 12, 5 ≤ j.val → j ≠ 6 → j ≠ 8 → j ≠ 10 → t j = s j := by
  have hp : 0 < cap := by omega
  let u := (unary 0 6).run hp input pos s
  let v := Function.update u 10 ⟨0, hp⟩
  let out := (countGate.run hp input pos)^[gs.length] v
  have head : input = Input.ofList (front ++ putNat gs.length ++ (gs.flatMap putGate ++ suffix)) := by
    simpa only [putList, List.append_assoc] using tape
  obtain ⟨uc, un, uf⟩ := unary_correct input pos (by omega : 1 < cap) s 0 6 (by decide)
    front (gs.flatMap putGate ++ suffix) gs.length head fits start
  have tail : input = Input.ofList ((front ++ putNat gs.length) ++ gs.flatMap putGate ++ suffix) := by
    simpa only [putList, List.append_assoc] using tape
  have vc : (v 0).val = (front ++ putNat gs.length).length := by
    simpa only [v, Function.update_of_ne (by decide : (0 : Fin 12) ≠ 10), List.length_append] using uc
  have vr : (v 10).val + gs.length < cap := by simp [v, room]
  obtain ⟨cur, kept, frame⟩ := countGates_correct input pos hcap v gs (front ++ putNat gs.length)
    suffix tail fits vc vr
  have vn : (v 6).val = gs.length := by
    simpa only [v, Function.update_of_ne (by decide : (6 : Fin 12) ≠ 10)] using un
  have on : (out 6).val = gs.length := (congrArg Fin.val (frame 6 (by decide) (by decide))).trans vn
  have ov : (out 10).val = (gs.filter fun g => g.tWire.isNone).length := by
    simpa [v] using kept
  have sub : gs.length - (gs.filter fun g => g.tWire.isNone).length < cap :=
    (Nat.sub_le ..).trans_lt room
  have run : countFlagRow.run hp input pos s =
      (Code.set 8 (.arith .sub (.reg 6) (.reg 10))).run hp input pos out := by
    change (Code.set 8 (.arith .sub (.reg 6) (.reg 10))).run hp input pos
        ((countGate.run hp input pos)^[(v 6).val] v) = _
    rw [vn]
  rw [run]
  simp only [Code.run, Expr.eval, Arith.eval, on, ov, Nat.mod_eq_of_lt sub,
    Function.update_self, Function.update_of_ne (by decide : (0 : Fin 12) ≠ 8)]
  refine ⟨by simpa only [putList,List.length_append,Nat.add_assoc] using cur, rfl, ?_⟩
  intro j hj h6 h8 h10
  rw [Function.update_of_ne h8]
  exact (frame j hj h10).trans ((Function.update_of_ne h10 _ _).trans (uf j (by
    intro h; subst j; contradiction) h6))

/-- Add the current T count to the sum and update the largest count. -/
def accumulateFlagRow : Code 12 :=
  .seq countFlagRow (.seq (.set 9 (.arith .add (.reg 9) (.reg 8)))
    (.branch (.arith .less (.reg 11) (.reg 8)) (.set 11 (.reg 8)) .skip))

theorem accumulateFlagRow_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (gs : List GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putList putGate gs ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (room : (s 9).val + gs.length < cap) :
    let t := accumulateFlagRow.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putList putGate gs).length ∧
      (t 9).val = (s 9).val + rowTCount gs ∧
      (t 11).val = max (s 11).val (rowTCount gs) ∧ t 7 = s 7 := by
  have hp : 0 < cap := by omega
  let a := countFlagRow.run hp input pos s
  obtain ⟨ac, an, frame⟩ := countFlagRow_correct input pos hcap s gs front suffix tape fits start (by omega)
  have nle : rowTCount gs ≤ gs.length := Nat.sub_le ..
  let v := Function.update a 9 ⟨(s 9).val + rowTCount gs, by omega⟩
  have a9 : (a 9).val = (s 9).val := congrArg Fin.val (frame 9 (by decide) (by decide) (by decide) (by decide))
  have vm : (v 11).val = (s 11).val := by
    simp only [v, Function.update_of_ne (by decide : (11 : Fin 12) ≠ 9)]
    exact congrArg Fin.val (frame 11 (by decide) (by decide) (by decide) (by decide))
  have vn : (v 8).val = rowTCount gs := by
    simpa only [v, Function.update_of_ne (by decide : (8 : Fin 12) ≠ 9)] using an
  have vc : (v 0).val = front.length + (putList putGate gs).length := by
    simpa only [v, Function.update_of_ne (by decide : (0 : Fin 12) ≠ 9)] using ac
  have v7 : v 7 = s 7 := by
    simp only [v, Function.update_of_ne (by decide : (7 : Fin 12) ≠ 9)]
    exact frame 7 (by decide) (by decide) (by decide) (by decide)
  have vs : (v 9).val = (s 9).val + rowTCount gs := by simp [v]
  have a8 : (a 8).val = rowTCount gs := an
  have sumEq : ((Code.set 9 (.arith .add (.reg 9) (.reg 8))).run hp input pos a) = v := by
    simp [v, Code.run, Expr.eval, Arith.eval, a9, a8,
      Nat.mod_eq_of_lt (show (s 9).val + rowTCount gs < cap by omega)]
  have run : accumulateFlagRow.run hp input pos s =
      (Code.branch (.arith .less (.reg 11) (.reg 8)) (.set 11 (.reg 8)) .skip).run hp input pos v := by
    change (Code.branch (.arith .less (.reg 11) (.reg 8)) (.set 11 (.reg 8)) .skip).run hp input pos
        ((Code.set 9 (.arith .add (.reg 9) (.reg 8))).run hp input pos a) = _
    rw [sumEq]
  rw [run]
  have b : ((Expr.arith .less (.reg 11) (.reg 8)).eval hp input pos v).val =
      if (s 11).val < rowTCount gs then 1 else 0 := by
    change (Arith.eval .less (v 11).val (v 8).val) % cap = _
    rw [vm, vn]
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt (show 1 < cap by omega)]
  simp only [Code.run, b]
  by_cases h : (s 11).val < rowTCount gs
  · simp only [h, ite_eq_left, Nat.one_ne_zero, ite_false, Expr.eval, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 12) ≠ 11),
      Function.update_of_ne (by decide : (9 : Fin 12) ≠ 11),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 11), vc, vs, vn, v7,
      Nat.max_eq_right h.le, and_self]
  · simp [h, vc, vs, vm, v7, Nat.max_eq_left (Nat.le_of_not_gt h)]

def rowsTTotal (ls : List (List GateCode)) : ℕ := (ls.map rowTCount).sum

def rowsTMax (ls : List (List GateCode)) : ℕ := (ls.map rowTCount).foldr max 0

theorem rowsTTotal_le_gateCount (ls : List (List GateCode)) :
    rowsTTotal ls ≤ (ls.map List.length).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have h : rowTCount l ≤ l.length := Nat.sub_le ..
    simpa only [rowsTTotal, List.map_cons, List.sum_cons] using
      Nat.add_le_add h ih

theorem rowsTMax_le_total (ls : List (List GateCode)) :
    rowsTMax ls ≤ rowsTTotal ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [rowsTMax, rowsTTotal, List.map_cons, List.foldr_cons, List.sum_cons]
    exact max_le (Nat.le_add_right ..) (ih.trans (Nat.le_add_left ..))

private theorem gateCount_le_payload (ls : List (List GateCode)) :
    (ls.map List.length).sum ≤ (ls.flatMap (putList putGate)).length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl : l.length ≤ (putList putGate l).length := by simp [putList, putNat]
    simpa only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append] using
      Nat.add_le_add hl ih

theorem accumulateFlagRows_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (ls : List (List GateCode)) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ ls.flatMap (putList putGate) ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (room : (s 9).val + (ls.map List.length).sum < cap) :
    let t := (accumulateFlagRow.run (by omega : 0 < cap) input pos)^[ls.length] s
    (t 0).val = front.length + (ls.flatMap (putList putGate)).length ∧
      (t 9).val = (s 9).val + rowsTTotal ls ∧
      (t 11).val = max (s 11).val (rowsTMax ls) ∧ t 7 = s 7 := by
  induction ls generalizing s front with
  | nil => simp [start,rowsTTotal,rowsTMax]
  | cons l ls ih =>
    let u := accumulateFlagRow.run (by omega : 0 < cap) input pos s
    have first : input = Input.ofList (front ++ putList putGate l ++
        (ls.flatMap (putList putGate) ++ suffix)) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    obtain ⟨uc,us,um,u7⟩ := accumulateFlagRow_correct input pos hcap s l front
      (ls.flatMap (putList putGate) ++ suffix) first fits start
      (by simp only [List.map_cons,List.sum_cons] at room; omega)
    have more : input = Input.ofList ((front ++ putList putGate l) ++
        ls.flatMap (putList putGate) ++ suffix) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    have bound : (u 9).val + (ls.map List.length).sum < cap := by
      rw [us]
      have h : rowTCount l ≤ l.length := Nat.sub_le ..
      simp only [List.map_cons,List.sum_cons] at room
      omega
    obtain ⟨vc,vs,vm,v7⟩ := ih u (front ++ putList putGate l)
      more (by simpa only [List.length_append] using uc) bound
    have us' : (u 9).val = (s 9).val + rowTCount l := us
    have um' : (u 11).val = max (s 11).val (rowTCount l) := um
    simp only [List.length_cons,Function.iterate_succ_apply]
    refine ⟨?_, ?_, ?_, v7.trans u7⟩
    · simpa only [List.flatMap_cons,List.length_append,Nat.add_assoc] using vc
    · simpa only [us',rowsTTotal,List.map_cons,List.sum_cons,Nat.add_assoc] using vs
    · simpa only [um',rowsTMax,List.map_cons,List.foldr_cons,Nat.max_assoc] using vm

/-- Retain the width in register 7, the total T count in 9, and the
largest single-clock T count in 11. -/
def scanFlagCounts : Code 12 :=
  .seq (unary 0 7) (.seq (unary 0 5) (.repeat (.reg 5) accumulateFlagRow))

def packedFlagWidth : Expr 12 :=
  .arith .add (.arith .add (.reg 7) (.const 1))
    (.arith .add (.arith .mul (.const 2) (.reg 9)) (.arith .mul (.const 4) (.reg 11)))

def flagWidthQuery : Query := .counter ⟨11,3,.seq scanFlagCounts (.set 0 packedFlagWidth)⟩

/-- The output position is the zero-based source clock. -/
def flagRowCountQuery : Query := .counter ⟨11,2,.seq (unary 0 7) (.seq (unary 0 5)
  (.seq (.repeat .position countFlagRow) (.seq countFlagRow (.set 0 (.reg 8)))))⟩

theorem flagWidthQuery_eval (c : CircuitCode) (i : ℕ) :
    flagWidthQuery.eval (Input.ofList c.bits) i =
      c.width + 1 + 2 * rowsTTotal c.clocks + 4 * rowsTMax c.clocks := by
  let input := Input.ofList c.bits
  let cap := (input.length+2)^4
  have hcap : 8 * (input.length+2) ≤ cap := by
    have h : 8 ≤ (input.length+2)^3 := Nat.pow_le_pow_left (by omega : 2 ≤ input.length+2) 3
    dsimp only [cap]
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ h
  have hc : 4 < cap := by omega
  have hp : 0 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let a := (unary 0 7).run hp input i s
  let b := (unary 0 5).run hp input i a
  have head : input = Input.ofList ([] ++ putNat c.width ++ putList (putList putGate) c.clocks) := rfl
  obtain ⟨ac,aw,af⟩ := unary_correct input i (by omega : 1 < cap) s 0 7 (by decide)
    [] (putList (putList putGate) c.clocks) c.width head (by omega) rfl
  have next : input = Input.ofList (putNat c.width ++ putNat c.clocks.length ++
      c.clocks.flatMap (putList putGate)) := by simp [input,bits,putList,List.append_assoc]
  obtain ⟨bc,bn,bf⟩ := unary_correct input i (by omega : 1 < cap) a 0 5 (by decide)
    (putNat c.width) (c.clocks.flatMap (putList putGate)) c.clocks.length next
    (by omega) (by simpa only [List.length_nil,Nat.zero_add] using ac)
  have b0 : (b 0).val = (putNat c.width ++ putNat c.clocks.length).length := by
    simpa only [List.length_append] using bc
  have b7 : (b 7).val = c.width := (congrArg Fin.val (bf 7 (by decide) (by decide))).trans aw
  have b9 : (b 9).val = 0 := congrArg Fin.val
    ((bf 9 (by decide) (by decide)).trans (af 9 (by decide) (by decide)))
  have b11 : (b 11).val = 0 := congrArg Fin.val
    ((bf 11 (by decide) (by decide)).trans (af 11 (by decide) (by decide)))
  have lengthEq : input.length = c.width + c.clocks.length + 2 +
      (c.clocks.flatMap (putList putGate)).length := by
    simp [input,Input.ofList,bits,putList,putNat]
    omega
  have lbound := gateCount_le_payload c.clocks
  have tail : input = Input.ofList ((putNat c.width ++ putNat c.clocks.length) ++
      c.clocks.flatMap (putList putGate) ++ []) := by simpa only [List.append_nil] using next
  let out := (accumulateFlagRow.run hp input i)^[c.clocks.length] b
  obtain ⟨_,ot,om,ow⟩ := accumulateFlagRows_correct input i hc b c.clocks
    (putNat c.width ++ putNat c.clocks.length) [] tail (by omega) b0 (by rw [b9]; omega)
  have w : (out 7).val = c.width := (congrArg Fin.val ow).trans b7
  have total : (out 9).val = rowsTTotal c.clocks := by simpa only [b9,Nat.zero_add] using ot
  have maximum : (out 11).val = rowsTMax c.clocks := by simpa only [b11,Nat.zero_max] using om
  have count := rowsTTotal_le_gateCount c.clocks
  have bound := rowsTMax_le_total c.clocks
  have work : scanFlagCounts.run hp input i s = out := by
    have n : (b 5).val = c.clocks.length := bn
    change (accumulateFlagRow.run hp input i)^[(b 5).val] b = _
    rw [n]
  have ew : (packedFlagWidth.eval hp input i out).val =
      c.width + 1 + 2 * rowsTTotal c.clocks + 4 * rowsTMax c.clocks := by
    have b1 : c.width + 1 < cap := by omega
    have b2 : 2 * rowsTTotal c.clocks < cap := by omega
    have b3 : 4 * rowsTMax c.clocks < cap := by omega
    have b4 : 2 * rowsTTotal c.clocks + 4 * rowsTMax c.clocks < cap := by omega
    have b5 : c.width + (1 + (2 * rowsTTotal c.clocks + 4 * rowsTMax c.clocks)) < cap := by omega
    simp [packedFlagWidth,Expr.eval,Arith.eval,w,total,maximum,Nat.add_assoc,
      Nat.mod_eq_of_lt (show 1 < cap by omega), Nat.mod_eq_of_lt (show 2 < cap by omega),
      Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt b1,Nat.mod_eq_of_lt b2,Nat.mod_eq_of_lt b3,
      Nat.mod_eq_of_lt b4,Nat.mod_eq_of_lt b5]
  change ((Code.set 0 packedFlagWidth).run hp input i (scanFlagCounts.run hp input i s) 0).val = _
  rw [work]
  simpa only [Code.run,Function.update_self] using ew

private theorem flagRowCount_shape (c : CircuitCode) (before after : List (List GateCode))
    (gs : List GateCode) (shape : c.clocks = before ++ gs :: after) :
    flagRowCountQuery.eval (Input.ofList c.bits) before.length = rowTCount gs := by
  let input := Input.ofList c.bits
  let i := before.length
  let cap := (input.length+2)^3
  have hc : 4 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have fits : input.length < cap := by
    have h : input.length+2 ≤ cap := by
      dsimp [cap]
      simpa using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3 : ℕ))
    omega
  have payload : c.clocks.flatMap (putList putGate) =
      before.flatMap (putList putGate) ++ putList putGate gs ++ after.flatMap (putList putGate) := by
    rw [shape,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have len : input.length = c.width + c.clocks.length + 2 +
      (c.clocks.flatMap (putList putGate)).length := by
    simp [input,Input.ofList,bits,putList,putNat]
    omega
  have index : i < cap := by
    have h : before.length ≤ c.clocks.length := by rw [shape]; simp
    dsimp [i]
    omega
  have bound : gs.length < cap := by
    have h : gs.length ≤ (putList putGate gs).length := by simp [putList,putNat]
    rw [payload, List.length_append,List.length_append] at len
    omega
  have priorBound : (before.map List.length).sum < cap := by
    have h := gateCount_le_payload before
    rw [payload,List.length_append,List.length_append] at len
    omega
  have hp : 0 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let a := (unary 0 7).run hp input i s
  let b := (unary 0 5).run hp input i a
  have head : input = Input.ofList ([] ++ putNat c.width ++ putList (putList putGate) c.clocks) := rfl
  obtain ⟨ac,_,_⟩ := unary_correct input i (by omega : 1 < cap) s 0 7 (by decide)
    [] (putList (putList putGate) c.clocks) c.width head fits rfl
  have next : input = Input.ofList (putNat c.width ++ putNat c.clocks.length ++
      c.clocks.flatMap (putList putGate)) := by simp [input,bits,putList,List.append_assoc]
  obtain ⟨bc,_,_⟩ := unary_correct input i (by omega : 1 < cap) a 0 5 (by decide)
    (putNat c.width) (c.clocks.flatMap (putList putGate)) c.clocks.length next fits
    (by simpa only [List.length_nil,Nat.zero_add] using ac)
  let front := putNat c.width ++ putNat c.clocks.length
  let suffix := after.flatMap (putList putGate)
  let prev := before.flatMap (putList putGate)
  have tape : input = Input.ofList (front ++ prev ++ (putList putGate gs ++ suffix)) := by
    simpa only [front,prev,suffix,payload,List.append_assoc] using next
  let out := (countFlagRow.run hp input i)^[before.length] b
  have cursor : (out 0).val = (front ++ prev).length := by
    have h := repeat_correct input i hp countFlagRow 0 (fun _ => False) (putList putGate)
      (fun ls pre rest init eq begin_ => by
        have n : ls.length < cap := by
          have l : ls.length ≤ (putList putGate ls).length := by simp [putList,putNat]
          have words : (putList putGate ls).length ≤ input.length := by
            rw [eq]; simp [Input.ofList]; omega
          omega
        exact ⟨(countFlagRow_correct input i hc init ls pre rest eq fits begin_ n).1, fun _ no => no.elim⟩)
      before front (putList putGate gs ++ suffix) b tape (by simpa only [front,List.length_append] using bc)
    simpa only [prev,List.length_append] using h.1
  have current : input = Input.ofList ((front ++ prev) ++ putList putGate gs ++ suffix) := by
    simpa only [List.append_assoc] using tape
  have value := (countFlagRow_correct input i hc out gs (front ++ prev) suffix current fits cursor bound).2.1
  change ((Code.set 0 (.reg 8)).run hp input i
    (countFlagRow.run hp input i ((countFlagRow.run hp input i)^[(i % cap)] b)) 0).val = _
  rw [Nat.mod_eq_of_lt index]
  simpa only [Code.run,Expr.eval,Function.update_self] using value

theorem flagRowCountQuery_eval (c : CircuitCode) (j : Fin c.clocks.length) :
    flagRowCountQuery.eval (Input.ofList c.bits) j.val = rowTCount c.clocks[j.val] := by
  have shape := List.take_append_drop j.val c.clocks
  rw [List.drop_eq_getElem_cons j.isLt] at shape
  have h := flagRowCount_shape c (c.clocks.take j.val) (c.clocks.drop (j.val+1)) c.clocks[j.val]
    shape.symm
  simpa only [List.length_take,Nat.min_eq_left j.isLt.le] using h

end DepthReduction.Uniform.SerializedScan

namespace DepthReduction.Uniform.SerializedScan

open Circuit CircuitCode Manuscript

private theorem decoded_lengths {w : ℕ} (gs : List GateCode) (as : List (Gate (Fin w)))
    (h : gs.mapM (GateCode.decode w) = some as) :
    gs.length = as.length ∧ (gs.filter fun g => g.tWire.isNone).length =
      (as.filter (FlagEncoding.keep (fun _ => false))).length := by
  induction gs generalizing as with
  | nil =>
    simp at h
    subst as
    simp
  | cons g gs ih =>
    cases hg : g.decode w with
    | none => simp [hg] at h
    | some a =>
      cases ht : gs.mapM (GateCode.decode w) with
      | none => simp [hg,ht] at h
      | some rest =>
        simp [hg,ht] at h
        subst as
        obtain ⟨len,cl⟩ := ih rest ht
        refine ⟨by simpa only [List.length_cons] using congrArg (·+1) len,?_⟩
        rw [List.filter_cons,List.filter_cons,GateCode.decode_keep hg]
        cases hkeep : FlagEncoding.keep (fun _ => false) a <;> simp [cl]

private theorem tWire_complement {w : ℕ} (gs : List (Gate (Fin w))) :
    (gs.filterMap FlagEncoding.tWire).length +
      (gs.filter (FlagEncoding.keep (fun _ => false))).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons a as ih =>
    rw [List.filterMap_cons,List.filter_cons]
    cases a <;> simp [FlagEncoding.keep,FlagEncoding.tWire] <;> omega

theorem decoded_rowTCount {w : ℕ} {gs : List GateCode} {l : Layer (Fin w)}
    (h : decodeClock w gs = some l) :
    rowTCount gs = (FlagEncoding.ts l).length := by
  cases hm : gs.mapM (GateCode.decode w) with
  | none => simp [decodeClock,hm] at h
  | some as =>
    simp [decodeClock,hm] at h
    obtain ⟨_, rfl⟩ := h
    obtain ⟨len,cl⟩ := decoded_lengths gs as hm
    unfold rowTCount FlagEncoding.ts
    rw [len,cl]
    change as.length - (as.filter (FlagEncoding.keep (fun _ => false))).length =
      (as.filterMap FlagEncoding.tWire).length
    have sum := tWire_complement as
    omega

theorem decoded_rowTCounts {c : CircuitCode} {p : Program (Fin c.width)}
    (h : c.decode = some p) :
    c.clocks.map rowTCount = p.map (fun l => (FlagEncoding.ts l).length) := by
  have spec (ls : List (List GateCode)) (p : Program (Fin c.width))
      (ok : ls.mapM (decodeClock c.width) = some p) :
      ls.map rowTCount = p.map (fun l => (FlagEncoding.ts l).length) := by
    induction ls generalizing p with
    | nil =>
      simp at ok
      subst p
      rfl
    | cons l ls ih =>
      cases hl : decodeClock c.width l with
      | none => simp [hl] at ok
      | some r =>
        cases ht : ls.mapM (decodeClock c.width) with
        | none => simp [hl,ht] at ok
        | some rest =>
          simp [hl,ht] at ok
          subst p
          simp [decoded_rowTCount hl,ih _ ht]
  exact spec c.clocks p h

private theorem mem_tWire {w : ℕ} (gs : List (Gate (Fin w))) (q : Fin w) :
    q ∈ gs.filterMap FlagEncoding.tWire ↔ Gate.T q ∈ gs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨g, hg, ht⟩
    cases g <;> simp [FlagEncoding.tWire] at ht
    simpa only [ht] using hg
  · intro h
    exact ⟨.T q,h,rfl⟩

private theorem nodup_tWire {w : ℕ} (gs : List (Gate (Fin w)))
    (dis : gs.Pairwise (fun a b => Disjoint a.support b.support)) :
    (gs.filterMap FlagEncoding.tWire).Nodup := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp dis
    rw [List.filterMap_cons]
    cases g with
    | H _ | S _ | cnot _ _ _ | fanout _ _ _ => exact ih tail
    | T q =>
      refine List.nodup_cons.mpr ⟨?_,ih tail⟩
      intro h
      have impossible := head (.T q) ((mem_tWire gs q).mp h)
      exact (Finset.disjoint_left.mp impossible) (show q ∈ (Gate.T q).support by simp [Gate.support])
        (show q ∈ (Gate.T q).support by simp [Gate.support])

private theorem rotation_count {w : ℕ} (l : Layer (Fin w)) :
    (Finset.univ.filter fun q => (Seed.ofPhysical l).rotation q ≠ .identity).card =
      (FlagEncoding.ts l).length := by
  have h : (Finset.univ.filter fun q => (Seed.ofPhysical l).rotation q ≠ .identity) =
      (FlagEncoding.ts l).toFinset := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset,FlagEncoding.ts,
      mem_tWire,← Seed.ofPhysical_rotates]
    simp [Seed.ofPhysical]
  rw [h]
  exact List.toFinset_card_of_nodup (nodup_tWire l.gates l.disjoint)

theorem ordinary_stage_tCount {w : ℕ} (p : Program (Fin w))
    (j : Fin (ofOrdinary p).tDepth) :
    (ofOrdinary p).tCount j.val = (FlagEncoding.ts (p[j.val]'(by
      simpa only [ofOrdinary_tDepth] using j.isLt))).length := by
  rw [Source.tCount_fin]
  have rot : ((ofOrdinary p).stage j).rot = (Seed.ofPhysical (p[j.val]'(by
      simpa only [ofOrdinary_tDepth] using j.isLt))).rotation := by
    change ((p.map ordinaryStage)[j.val]'(by
      simpa only [List.length_map,ofOrdinary_tDepth] using j.isLt)).rot = _
    rw [List.getElem_map]
    rfl
  rw [rot,rotation_count]

private theorem foldMax_le (xs : List ℕ) (k : ℕ) :
    xs.foldr max 0 ≤ k ↔ ∀ x ∈ xs, x ≤ k := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons,Nat.max_le,ih,List.mem_cons]
    constructor
    · rintro ⟨ha,hs⟩ x (rfl | hx)
      · exact ha
      · exact hs x hx
    · exact fun h => ⟨h a (Or.inl rfl),fun x hx => h x (Or.inr hx)⟩

private theorem ordinary_decoded_counts {w : ℕ} (p : Program (Fin w)) :
    (p.map fun l => (FlagEncoding.ts l).length).sum = Fintype.card (ofOrdinary p).TSite ∧
      (p.map fun l => (FlagEncoding.ts l).length).foldr max 0 = (ofOrdinary p).tMax := by
  let s := ofOrdinary p
  let f (i : Fin p.length) := (FlagEncoding.ts p[i.val]).length
  let e : Fin s.tDepth ≃ Fin p.length := finCongr (ofOrdinary_tDepth p)
  have per (j : Fin s.tDepth) : s.tCount j.val = f (e j) := ordinary_stage_tCount p j
  have list : List.ofFn f = p.map (fun l => (FlagEncoding.ts l).length) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [f]
  constructor
  · rw [s.card_TSite, ← list, List.sum_ofFn]
    symm
    exact Finset.sum_equiv e (by simp) (fun j _ => per j)
  · change (p.map fun l => (FlagEncoding.ts l).length).foldr max 0 = s.tMax
    apply le_antisymm
    · apply (foldMax_le _ _).2
      intro k hk
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
      obtain ⟨i, hi, get⟩ := List.getElem_of_mem hl
      let j := e.symm ⟨i,hi⟩
      have eq : e j = ⟨i,hi⟩ := e.apply_symm_apply _
      have q := s.tCount_le_tMax j
      rw [per j,eq] at q
      simpa only [f,get] using q
    · unfold Source.tMax
      apply Finset.sup_le
      intro j _
      rw [per j]
      apply (foldMax_le _ _).1 (Nat.le_refl _) _
      exact List.mem_map.mpr ⟨p[(e j).val],List.getElem_mem _,rfl⟩

theorem flagWidthQuery_decoded {c : CircuitCode} {p : Program (Fin c.width)}
    (h : c.decode = some p) (i : ℕ) :
    flagWidthQuery.eval (Input.ofList c.bits) i = Flag.width (ofOrdinary p) := by
  rw [flagWidthQuery_eval,Flag.width_eq]
  unfold rowsTTotal rowsTMax
  rw [decoded_rowTCounts h]
  obtain ⟨total,maximum⟩ := ordinary_decoded_counts p
  rw [total,maximum]

/-- The fixed bounded query computes the flag-pass width from every
accepted native description. It does not need canonical fanout lists. -/
theorem flagWidthQuery_accepted {bs : List Bool} {src : NumberedProgram}
    (h : CircuitCode.read bs = some src) (i : ℕ) :
    flagWidthQuery.eval (Input.ofList bs) i = Flag.width (ofOrdinary src.2) := by
  cases hp : parse bs with
  | none => simp [CircuitCode.read,hp] at h
  | some c =>
    cases hd : c.decode with
    | none => simp [CircuitCode.read,hp,hd] at h
    | some p =>
      have e : ⟨c.width,p⟩ = src := by simpa [CircuitCode.read,hp,hd] using h
      subst src
      rw [parse_consumes hp]
      exact flagWidthQuery_decoded hd i

theorem flagRowCountQuery_decoded {c : CircuitCode} {p : Program (Fin c.width)}
    (ok : c.decode = some p) (j : Fin (ofOrdinary p).tDepth) :
    flagRowCountQuery.eval (Input.ofList c.bits) j.val = (ofOrdinary p).tCount j.val := by
  have counts := decoded_rowTCounts ok
  have length : c.clocks.length = p.length := by
    simpa only [List.length_map] using congrArg List.length counts
  have pFit : j.val < p.length := by simpa only [ofOrdinary_tDepth] using j.isLt
  have cFit : j.val < c.clocks.length := by rwa [length]
  have per := congrArg (fun xs : List ℕ => xs[j.val]?) counts
  simp only [List.getElem?_map, List.getElem?_eq_getElem cFit, List.getElem?_eq_getElem pFit,
    Option.map_some, Option.some.injEq] at per
  exact (flagRowCountQuery_eval c ⟨j.val,cFit⟩).trans (per.trans (ordinary_stage_tCount p j).symm)

theorem flagRowCountQuery_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) (j : Fin (ofOrdinary src.2).tDepth) :
    flagRowCountQuery.eval (Input.ofList bs) j.val = (ofOrdinary src.2).tCount j.val := by
  cases hp : parse bs with
  | none => simp [CircuitCode.read,hp] at ok
  | some c =>
    cases hd : c.decode with
    | none => simp [CircuitCode.read,hp,hd] at ok
    | some p =>
      have e : ⟨c.width,p⟩ = src := by simpa [CircuitCode.read,hp,hd] using ok
      subst src
      rw [parse_consumes hp]
      exact flagRowCountQuery_decoded hd j

end DepthReduction.Uniform.SerializedScan
