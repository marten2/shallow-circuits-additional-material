module

public import DepthReduction.Uniform.TerminalOrigins

/-! # Locating the origin of a flat native bank slot

The input carries the logical width and the raw lists of monomial
literals. A single scan computes the postorder block widths from the
bounded arities and finds the term and its local slot. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOriginTape

open CircuitCode SerializedScan TerminalOrigins

/-- A term is a length followed by its unary literal identifiers. -/
def putTerm : List ℕ → List Bool := putList putNat

def rawTape (n : ℕ) (bank : List (List ℕ)) : Input :=
  Input.ofList (putNat n ++ putList putTerm bank)

def blockWidth (t : List ℕ) : ℕ := (monomialSlots t).length

def bankWidth (bank : List (List ℕ)) : ℕ := (bankSlots bank).length

@[simp] theorem bankWidth_nil : bankWidth [] = 0 := rfl

@[simp] theorem bankWidth_cons (t : List ℕ) (bank : List (List ℕ)) :
    bankWidth (t::bank) = blockWidth t + bankWidth bank := by
  simp only [bankWidth, blockWidth, bankSlots, List.flatMap_cons, List.length_append]

theorem bankWidth_append (a b : List (List ℕ)) :
    bankWidth (a++b) = bankWidth a + bankWidth b := by
  simp only [bankWidth, bankSlots, List.flatMap_append, List.length_append]

private theorem unaryFields_length_lower (t : List ℕ) :
    t.length ≤ (t.flatMap putNat).length := by
  induction t with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, putNat,
      List.length_replicate]
    omega

theorem blockWidth_bound (t : List ℕ) : blockWidth t ≤ 2 * (putTerm t).length := by
  have h₁ := monomialSlots_length_le t
  have h₂ := unaryFields_length_lower t
  simp only [blockWidth, putTerm, putList, putNat, List.length_append, List.length_replicate,
    List.length_singleton] at *
  omega

theorem bankWidth_bound (bank : List (List ℕ)) :
    bankWidth bank ≤ 2 * (bank.flatMap putTerm).length := by
  induction bank with
  | nil => simp
  | cons t bank ih =>
    have h := blockWidth_bound t
    simp only [bankWidth_cons, List.flatMap_cons, List.length_append]
    omega

private theorem fieldsLength (bank : List (List ℕ)) :
    bank.length ≤ (bank.flatMap putTerm).length := by
  induction bank with
  | nil => simp
  | cons t bank ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, putTerm, putList,
      putNat, List.length_replicate] at *
    omega

/-- Register 6 receives the width of the canonical local block. -/
def widthCode : Code 10 :=
  codeAt (.reg 1) (List.ofFn fun d : Fin 13 => .set 6 (.const (originTemplate d.val).length))

private theorem widthCode_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 10 → Fin cap) (t : List ℕ) (arity : t.length ≤ 12)
    (d : (s 1).val = t.length) (room : blockWidth t < cap) :
    widthCode.run (by omega : 0 < cap) input pos s =
      Function.update s 6 ⟨blockWidth t, room⟩ := by
  have h : t.length < (List.ofFn (fun i : Fin 13 =>
      (Code.set 6 (.const (originTemplate i.val).length) : Code 10))).length := by
    simp; omega
  rw [widthCode, codeAt_run input pos hcap s (.reg 1) _ ⟨t.length, h⟩ d]
  have len : (originTemplate t.length).length = blockWidth t := by
    simp only [blockWidth, ← originTemplate_map t, List.length_map]
  simp only [List.get_eq_getElem, List.getElem_ofFn, Code.run, Expr.eval, len, Nat.mod_eq_of_lt room]

/-- Save the containing term, the cursor of its length field, and the
requested slot. Register 3 counts preceding slots and register 4 counts
preceding terms. The scan visits each term even after finding its answer. -/
def remember : Code 10 :=
  .seq (.set 5 (.reg 4)) (.seq (.set 7 (.reg 9))
    (.set 8 (.arith .sub .position (.reg 3))))

def advance : Code 10 :=
  .seq (.set 3 (.arith .add (.reg 3) (.reg 6))) (bump 4)

def scanTerm : Code 10 :=
  .seq (.set 9 (.reg 0)) (.seq (natFields 0 1 2) (.seq widthCode
    (.seq (.branch (.arith .less .position (.reg 3)) .skip
      (.branch (.arith .less .position (.arith .add (.reg 3) (.reg 6))) remember .skip)) advance)))

set_option maxHeartbeats 800000 in
private theorem scanTerm_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 10 → Fin cap) (t : List ℕ) (pre post : List Bool) (arity : t.length ≤ 12)
    (tape : input = Input.ofList (pre ++ putTerm t ++ post))
    (fits : input.length < cap) (posFit : pos < cap) (start : (s 0).val = pre.length)
    (room : (s 3).val + blockWidth t < cap) (next : (s 4).val + 1 < cap) :
    let v := scanTerm.run (by omega : 0 < cap) input pos s
    (v 0).val = pre.length + (putTerm t).length ∧
    (v 3).val = (s 3).val + blockWidth t ∧ (v 4).val = (s 4).val + 1 ∧
    (if (s 3).val ≤ pos ∧ pos < (s 3).val + blockWidth t then
      (v 5).val = (s 4).val ∧ (v 7).val = pre.length ∧ (v 8).val = pos - (s 3).val
    else v 5 = s 5 ∧ v 7 = s 7 ∧ v 8 = s 8) := by
  let hp : 0 < cap := by omega
  let a := Function.update s 9 (s 0)
  let b := (natFields (0 : Fin 10) 1 2).run hp input pos a
  let c := Function.update b 6 ⟨blockWidth t, by omega⟩
  obtain ⟨bc, bn, frame⟩ := natFields_correct input pos hcap a 0 1 2
    (by decide) (by decide) (by decide) pre post t tape fits
    (by simpa [a, Function.update_of_ne (by decide : (0 : Fin 10) ≠ 9)] using start)
  have cw : widthCode.run hp input pos b = c :=
    widthCode_run input pos hcap b t arity bn (by omega)
  have cKeep {k : Fin 10} (hk : 3 ≤ k.val) (h₆ : k ≠ 6) (h₉ : k ≠ 9) :
      c k = s k := by
    calc
      c k = b k := Function.update_of_ne h₆ ..
      _ = a k := frame k
        (by intro e; subst k; change 3 ≤ 0 at hk; omega)
        (by intro e; subst k; change 3 ≤ 1 at hk; omega)
        (by intro e; subst k; change 3 ≤ 2 at hk; omega)
      _ = s k := Function.update_of_ne h₉ ..
  have c₃ := cKeep (k := 3) (by decide) (by decide) (by decide)
  have c₄ := cKeep (k := 4) (by decide) (by decide) (by decide)
  have c₅ := cKeep (k := 5) (by decide) (by decide) (by decide)
  have c₇ := cKeep (k := 7) (by decide) (by decide) (by decide)
  have c₈ := cKeep (k := 8) (by decide) (by decide) (by decide)
  have c₀ : (c 0).val = pre.length + (putTerm t).length := by
    rw [show c 0 = b 0 by exact Function.update_of_ne (by decide : (0 : Fin 10) ≠ 6) ..]
    exact bc
  have c₆ : (c 6).val = blockWidth t := by simp [c]
  have c₉ : (c 9).val = pre.length := by
    rw [show c 9 = b 9 by exact Function.update_of_ne (by decide : (9 : Fin 10) ≠ 6) ..,
      show b 9 = a 9 from frame _ (by decide) (by decide) (by decide)]
    simpa [a] using start
  have hpSub : pos - (s 3).val < cap := (Nat.sub_le ..).trans_lt posFit
  have decomp : scanTerm.run hp input pos s =
      advance.run hp input pos
        ((Code.branch (.arith .less .position (.reg 3)) .skip
          (.branch (.arith .less .position (.arith .add (.reg 3) (.reg 6))) remember .skip)).run
            hp input pos (widthCode.run hp input pos b)) := rfl
  change let v := scanTerm.run hp input pos s
    (v 0).val = _ ∧ (v 3).val = _ ∧ (v 4).val = _ ∧ _
  rw [decomp, cw]
  simp only [Code.run, Expr.eval, Arith.eval, c₃, c₆, Nat.mod_eq_of_lt posFit, Nat.mod_eq_of_lt room]
  by_cases low : pos < (s 3).val
  · simp only [low, ite_true, Nat.mod_eq_of_lt hcap, Nat.one_ne_zero, ite_false]
    have h : ¬ (s 3).val ≤ pos := by omega
    simp [advance, bump, Code.run, Expr.eval, Arith.eval, c₀, c₃, c₄, c₅, c₆, c₇, c₈, h,
      Nat.mod_eq_of_lt room, Nat.mod_eq_of_lt next, Nat.mod_eq_of_lt hcap]
  · have h : (s 3).val ≤ pos := by omega
    by_cases high : pos < (s 3).val + blockWidth t
    · simp only [low, high, h, ite_false, ite_true, Nat.zero_mod, Nat.mod_eq_of_lt hcap,
        Nat.one_ne_zero, and_self]
      simp [advance, bump, remember, Code.run, Expr.eval, Arith.eval, c₀, c₃, c₄, c₆, c₉,
        Nat.mod_eq_of_lt room, Nat.mod_eq_of_lt next, Nat.mod_eq_of_lt hcap,
        Nat.mod_eq_of_lt posFit, Nat.mod_eq_of_lt hpSub]
    · simp only [low, high, h, ite_false, Nat.zero_mod, and_false, ite_true]
      simp [advance, bump, Code.run, Expr.eval, Arith.eval, c₀, c₃, c₄, c₅, c₆, c₇, c₈,
        Nat.mod_eq_of_lt room, Nat.mod_eq_of_lt next, Nat.mod_eq_of_lt hcap]

private theorem scanOutside_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 10 → Fin cap) (bank : List (List ℕ)) (pre post : List Bool)
    (arity : ∀ t ∈ bank, (t : List ℕ).length ≤ 12)
    (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fits : input.length < cap) (posFit : pos < cap) (start : (s 0).val = pre.length)
    (room : (s 3).val + bankWidth bank < cap) (next : (s 4).val + bank.length < cap)
    (outside : pos < (s 3).val ∨ (s 3).val + bankWidth bank ≤ pos) :
    let v := (scanTerm.run (by omega : 0 < cap) input pos)^[bank.length] s
    (v 0).val = pre.length + (bank.flatMap putTerm).length ∧
    (v 3).val = (s 3).val + bankWidth bank ∧ (v 4).val = (s 4).val + bank.length ∧
    v 5 = s 5 ∧ v 7 = s 7 ∧ v 8 = s 8 := by
  induction bank generalizing s pre with
  | nil => simp [start]
  | cons t bank ih =>
    have head : input = Input.ofList (pre ++ putTerm t ++ (bank.flatMap putTerm ++ post)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have tail : input = Input.ofList ((pre ++ putTerm t) ++ bank.flatMap putTerm ++ post) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    let v := scanTerm.run (by omega : 0 < cap) input pos s
    simp only [bankWidth_cons, List.length_cons] at room next outside
    obtain ⟨vc, vw, vn, h⟩ := scanTerm_run input pos hcap s t pre (bank.flatMap putTerm ++ post)
      (arity t (by simp)) head fits posFit start (by omega) (by omega)
    have notHere : ¬ ((s 3).val ≤ pos ∧ pos < (s 3).val + blockWidth t) := by omega
    obtain ⟨v₅, v₇, v₈⟩ : v 5 = s 5 ∧ v 7 = s 7 ∧ v 8 = s 8 := by
      simpa only [notHere, ite_false] using h
    obtain ⟨uc, uw, un, u₅, u₇, u₈⟩ := ih v (pre ++ putTerm t)
      (fun a ha => arity a (by simp [ha])) tail (by simpa using vc)
      (by rw [vw]; omega)
      (by rw [vn]; omega)
      (by rw [vw]; omega)
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, bankWidth_cons]
    refine ⟨by simpa only [List.length_append, Nat.add_assoc] using uc, ?_, ?_,
      u₅.trans v₅, u₇.trans v₇, u₈.trans v₈⟩
    · change ((scanTerm.run (by omega : 0 < cap) input pos)^[bank.length] v 3).val = _
      rw [uw]
      change (v 3).val = _ at vw
      rw [vw, Nat.add_assoc]
    · change ((scanTerm.run (by omega : 0 < cap) input pos)^[bank.length] v 4).val = _
      rw [un]
      change (v 4).val = _ at vn
      rw [vn]
      omega

def scanBank : Code 10 :=
  .seq (unary 0 1) (.seq (unary 0 1) (.repeat (.reg 1) scanTerm))

/-- A read-only query into the scan state can select the total
width, term number, raw term cursor or local ordinal. -/
def flatQuery (r : Fin 10) : Query := .counter ⟨9, 5, .seq scanBank (.set 0 (.reg r))⟩

theorem scanBank_run {cap : ℕ} (n : ℕ) (pre post : List (List ℕ)) (t : List ℕ) (j : ℕ)
    (arity : ∀ row ∈ pre ++ t :: post, (row : List ℕ).length ≤ 12)
    (slot : j < blockWidth t) (s : Fin 10 → Fin cap)
    (fits : (rawTape n (pre ++ t :: post)).length < cap) (hcap : 1 < cap)
    (widthFits : bankWidth (pre ++ t :: post) < cap)
    (start : (s 0).val = 0) (widthZero : (s 3).val = 0) (termZero : (s 4).val = 0) :
    let bank := pre ++ t :: post
    let p := bankWidth pre + j
    let v := scanBank.run (by omega : 0 < cap) (rawTape n bank) p s
    (v 3).val = bankWidth bank ∧ (v 5).val = pre.length ∧
    (v 7).val = (putNat n ++ putNat bank.length ++ pre.flatMap putTerm).length ∧
    (v 8).val = j := by
  let bank := pre ++ t :: post
  let p := bankWidth pre + j
  let input := rawTape n bank
  change input.length < cap at fits
  change bankWidth bank < cap at widthFits
  let hp : 0 < cap := by omega
  let hdr := putNat n ++ putNat bank.length
  let u := (unary (0 : Fin 10) 1).run hp input p s
  let v := (unary (0 : Fin 10) 1).run hp input p u
  have h₁ : input = Input.ofList ([] ++ putNat n ++ putList putTerm bank) := by rfl
  obtain ⟨uc, _, uf⟩ := unary_correct input p hcap s 0 1 (by decide)
    [] (putList putTerm bank) n h₁ fits start
  have h₂ : input = Input.ofList (putNat n ++ putNat bank.length ++ bank.flatMap putTerm) := by
    simp [input, rawTape, putList, List.append_assoc]
  obtain ⟨vc, vn, vf⟩ := unary_correct input p hcap u 0 1 (by decide)
    (putNat n) (bank.flatMap putTerm) bank.length h₂ fits (by simpa using uc)
  have vc' : (v 0).val = hdr.length := by simpa [hdr] using vc
  have vw : (v 3).val = 0 := by
    rw [show v 3 = u 3 from vf 3 (by decide) (by decide),
      show u 3 = s 3 from uf 3 (by decide) (by decide), widthZero]
  have vr : (v 4).val = 0 := by
    rw [show v 4 = u 4 from vf 4 (by decide) (by decide),
      show u 4 = s 4 from uf 4 (by decide) (by decide), termZero]
  have width : bankWidth bank = bankWidth pre + blockWidth t + bankWidth post := by
    simp only [bank, bankWidth_append, bankWidth_cons, Nat.add_assoc]
  have count : bank.length = post.length + (pre.length + 1) := by simp [bank]; omega
  have len : bank.length < cap := by
    have h := fieldsLength bank
    have hf : (bank.flatMap putTerm).length ≤ input.length := by
      rw [h₂]
      simp [Input.ofList]
      omega
    omega
  have posFit : p < cap := by unfold p; omega
  have tapePre : input = Input.ofList (hdr ++ pre.flatMap putTerm ++ (putTerm t ++ post.flatMap putTerm)) := by
    simpa [hdr, bank, List.flatMap_append, List.append_assoc] using h₂
  let a := (scanTerm.run hp input p)^[pre.length] v
  obtain ⟨ac, aw, an, _, _, _⟩ := scanOutside_run input p hcap v pre hdr
    (putTerm t ++ post.flatMap putTerm) (fun row hr => arity row (by simp [hr]))
    tapePre fits posFit vc' (by rw [vw]; omega) (by rw [vr]; omega)
    (Or.inr (by unfold p; rw [vw]; omega))
  have atTerm : input = Input.ofList ((hdr ++ pre.flatMap putTerm) ++ putTerm t ++ post.flatMap putTerm) := by
    simpa only [List.append_assoc] using tapePre
  change (a 0).val = _ at ac
  change (a 3).val = _ at aw
  change (a 4).val = _ at an
  let b := scanTerm.run hp input p a
  have hasTerm : t ∈ pre ++ t :: post := by simp
  obtain ⟨bc, bw, bn, here⟩ := scanTerm_run input p hcap a t (hdr ++ pre.flatMap putTerm)
    (post.flatMap putTerm) (arity t hasTerm) atTerm fits posFit (by simpa using ac)
    (by rw [aw, vw]; omega) (by rw [an, vr]; omega)
  change (b 0).val = _ at bc
  change (b 3).val = _ at bw
  change (b 4).val = _ at bn
  have cond : (a 3).val ≤ p ∧ p < (a 3).val + blockWidth t := by
    unfold p
    rw [aw, vw]
    omega
  obtain ⟨b₅, b₇, b₈⟩ : (b 5).val = (a 4).val ∧
      (b 7).val = (hdr ++ pre.flatMap putTerm).length ∧ (b 8).val = p - (a 3).val := by
    rw [ite_eq_left cond] at here
    exact here
  let c := (scanTerm.run hp input p)^[post.length] b
  have tail : input = Input.ofList (((hdr ++ pre.flatMap putTerm) ++ putTerm t) ++ post.flatMap putTerm ++ []) := by
    simpa only [List.append_nil] using atTerm
  obtain ⟨_, cw, _, c₅, c₇, c₈⟩ := scanOutside_run input p hcap b post
    ((hdr ++ pre.flatMap putTerm) ++ putTerm t) []
    (fun row hr => arity row (by simp [hr])) tail fits posFit (by simpa only [List.length_append] using bc)
    (by rw [bw, aw, vw]; omega) (by rw [bn, an, vr]; omega)
    (Or.inl (by rw [bw, aw, vw]; unfold p; omega))
  have out : scanBank.run hp input p s = c := by
    change (scanTerm.run hp input p)^[(v 1).val] v = c
    rw [show (v 1).val = bank.length from vn, count, Function.iterate_add_apply,
      Function.iterate_succ_apply']
  change (c 3).val = _ at cw
  change c 5 = b 5 at c₅
  change c 7 = b 7 at c₇
  change c 8 = b 8 at c₈
  change let out := scanBank.run hp input p s
    (out 3).val = _ ∧ (out 5).val = _ ∧ (out 7).val = _ ∧ (out 8).val = _
  rw [out]
  change (c 3).val = bankWidth bank ∧ (c 5).val = pre.length ∧
    (c 7).val = (hdr ++ pre.flatMap putTerm).length ∧ (c 8).val = j
  exact ⟨by rw [cw, bw, aw, vw, width]; omega,
    by rw [c₅, b₅, an, vr, Nat.zero_add],
    by rw [c₇, b₇],
    by rw [c₈, b₈, aw, vw, Nat.zero_add]; exact Nat.add_sub_cancel_left _ _⟩

/-- A fixed bounded scan recovers the exact containing term and private
slot for a flat canonical wire number. It also recovers the position of
the raw term's first field on the input tape. -/
theorem flatQuery_eval (n : ℕ) (pre post : List (List ℕ)) (t : List ℕ) (j : ℕ)
    (arity : ∀ row ∈ pre ++ t :: post, (row : List ℕ).length ≤ 12)
    (slot : j < blockWidth t) :
    let bank := pre ++ t :: post
    let tape := rawTape n bank
    let p := bankWidth pre + j
    (flatQuery 3).eval tape p = bankWidth bank ∧
    (flatQuery 5).eval tape p = pre.length ∧
    (flatQuery 7).eval tape p = (putNat n ++ putNat bank.length ++ pre.flatMap putTerm).length ∧
    (flatQuery 8).eval tape p = j := by
  let bank := pre ++ t :: post
  let input := rawTape n bank
  let cap := (input.length+2)^6
  let p := bankWidth pre + j
  have hc : 32 * (input.length+2) ≤ cap := by
    change 32 * (input.length + 2) ≤ (input.length + 2)^6
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ input.length + 2) 5)
  have h₁ : (bank.flatMap putTerm).length ≤ input.length := by
    simp [input, rawTape, Input.ofList, putList]
    omega
  have hw := bankWidth_bound bank
  obtain ⟨r₃, r₅, r₇, r₈⟩ := scanBank_run n pre post t j arity slot
    (fun _ => (⟨0, by omega⟩ : Fin cap)) (by change input.length < cap; omega)
    (by omega) (by change bankWidth bank < cap; omega) rfl rfl rfl
  exact ⟨r₃, r₅, r₇, r₈⟩

def liftExpr {r v : ℕ} (e : Fin r ↪ Fin v) : Expr r → Expr v
  | .reg i => .reg (e i)
  | .const n => .const n
  | .length => .length
  | .position => .position
  | .bit exp => .bit (liftExpr e exp)
  | .arith op a b => .arith op (liftExpr e a) (liftExpr e b)

theorem liftExpr_eval {r v cap : ℕ} (e : Fin r ↪ Fin v) (exp : Expr r)
    (h : 0 < cap) (t : Input) (p : ℕ) (s : Fin v → Fin cap) :
    (liftExpr e exp).eval h t p s = exp.eval h t p (s ∘ e) := by
  induction exp <;> simp_all [liftExpr, Expr.eval]

def liftCode {r v : ℕ} (e : Fin r ↪ Fin v) : Code r → Code v
  | .skip => .skip
  | .set i exp => .set (e i) (liftExpr e exp)
  | .seq a b => .seq (liftCode e a) (liftCode e b)
  | .branch exp a b => .branch (liftExpr e exp) (liftCode e a) (liftCode e b)
  | .repeat exp a => .repeat (liftExpr e exp) (liftCode e a)

theorem liftCode_run {r v cap : ℕ} (e : Fin r ↪ Fin v) (code : Code r)
    (h : 0 < cap) (t : Input) (p : ℕ) (s : Fin v → Fin cap) :
    ((liftCode e code).run h t p s) ∘ e = code.run h t p (s ∘ e) := by
  induction code generalizing s with
  | skip => rfl
  | set i exp =>
    funext j
    simp only [liftCode, Code.run, Function.comp_apply, liftExpr_eval]
    by_cases eq : j = i
    · subst j
      simp
    · rw [Function.update_of_ne (fun h => eq (e.injective h)), Function.update_of_ne eq]
      rfl
  | seq a b ia ib =>
    simp only [liftCode, Code.run, ib, ia]
  | branch exp a b ia ib =>
    simp only [liftCode, Code.run, liftExpr_eval]
    split <;> simp only [ia, ib]
  | «repeat» exp a ia =>
    have it (n : ℕ) :
        (((liftCode e a).run h t p)^[n] s) ∘ e =
          (a.run h t p)^[n] (s ∘ e) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ia, ih]
    simpa only [liftCode, Code.run, liftExpr_eval] using it ((exp.eval h t p (s ∘ e)).val)

def termRegisters : Fin 3 ↪ Fin 10 :=
  ⟨Fin.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun x : Fin 10 => x.val) h)⟩

/-- Restart the compiled local-origin decoder at the term found by the
scan. The slot selector chooses among finitely many fixed code fragments. -/
def decodeLocated : Code 10 :=
  .seq (.set 0 (.reg 7)) (codeAt (.reg 8)
    (List.ofFn fun j : Fin 32 => liftCode termRegisters (termCode (.const j.val))))

def flatOriginCode : Code 10 := .seq scanBank decodeLocated

def flatOriginQuery : Query := .counter ⟨9, 5, flatOriginCode⟩

theorem flatOriginCode_run_split {cap : ℕ} (n : ℕ) (pre post : List (List ℕ)) (t : List ℕ) (j : ℕ)
    (arity : ∀ row ∈ pre ++ t :: post, (row : List ℕ).length ≤ 12)
    (slot : j < (monomialSlots t).length) (s : Fin 10 → Fin cap)
    (fits : (rawTape n (pre ++ t :: post)).length < cap) (hcap : 1 < cap)
    (widthFits : bankWidth (pre ++ t :: post) < cap)
    (start : (s 0).val = 0) (widthZero : (s 3).val = 0) (termZero : (s 4).val = 0) :
    ((flatOriginCode.run (by omega : 0 < cap) (rawTape n (pre ++ t :: post)) (bankWidth pre + j) s) 0).val =
      ((monomialSlots t)[j]).elim 0 (· + 1) := by
  let bank := pre ++ t :: post
  let input := rawTape n bank
  let pos := bankWidth pre + j
  let front := putNat n ++ putNat bank.length ++ pre.flatMap putTerm
  have arityT : t.length ≤ 12 := arity t (by simp)
  have hp : 0 < cap := by omega
  change bankWidth bank < cap at widthFits
  have width : bankWidth pre + (monomialSlots t).length ≤ bankWidth bank := by
    simp only [bank, bankWidth_append, bankWidth_cons, blockWidth]
    omega
  let u := scanBank.run hp input pos s
  obtain ⟨_, _, cursor, index⟩ := scanBank_run n pre post t j arity slot s
    fits hcap widthFits start widthZero termZero
  change (u 7).val = front.length at cursor
  change (u 8).val = j at index
  let v := Function.update u 0 (u 7)
  have hv : (v 8).val = j := by
    rw [show v 8 = u 8 by exact Function.update_of_ne (by decide : (8 : Fin 10) ≠ 0) .., index]
  have start : ((v ∘ termRegisters) 0).val = front.length := by
    change (Function.update u 0 (u 7) 0).val = _
    rw [Function.update_self, cursor]
  have jsmall : j < 32 := by have h := monomialSlots_length_le t; omega
  have ht : j < (List.ofFn fun k : Fin 32 => liftCode termRegisters (termCode (.const k.val))).length := by
    simpa using jsmall
  have choose := codeAt_run input pos (by omega) v (.reg 8) _ ⟨j, ht⟩ hv
  change (Code.run hp input pos (codeAt (.reg 8) _) v 0).val = _
  rw [choose]
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  have lift := congrFun (liftCode_run termRegisters (termCode (.const j)) hp input pos v) 0
  change Code.run hp input pos (liftCode termRegisters (termCode (.const j))) v 0 =
    Code.run hp input pos (termCode (.const j)) (v ∘ termRegisters) 0 at lift
  rw [lift]
  have tape : input = Input.ofList (front ++ putList putNat t ++ post.flatMap putTerm) := by
    simp [input, rawTape, bank, front, putTerm, putList, List.flatMap_append, List.append_assoc]
  exact termCode_run input pos (by omega) (v ∘ termRegisters) front (post.flatMap putTerm)
    t (.const j) j arityT slot (fun _ => by simp [Expr.eval, Nat.mod_eq_of_lt (show j < cap by omega)])
    tape fits start

private theorem exists_located (bank : List (List ℕ)) (pos : ℕ) (hp : pos < bankWidth bank) :
    ∃ pre t post j, bank = pre ++ t :: post ∧ pos = bankWidth pre + j ∧ j < blockWidth t := by
  induction bank generalizing pos with
  | nil => simp at hp
  | cons t bank ih =>
    by_cases h : pos < blockWidth t
    · exact ⟨[], t, bank, pos, rfl, by simp, h⟩
    · have lo : blockWidth t ≤ pos := by omega
      have hi : pos - blockWidth t < bankWidth bank := by
        rw [bankWidth_cons] at hp
        omega
      obtain ⟨pre, row, post, j, rest, loc, hj⟩ := ih _ hi
      refine ⟨t :: pre, row, post, j, by rw [rest]; rfl, ?_, hj⟩
      rw [bankWidth_cons]
      omega

/-- The fixed query returns the canonical numbered origin at any valid
flat wire index and reads only the bank's literal input encoding. -/
theorem flatOriginCode_run {cap : ℕ} (n : ℕ) (bank : List (List ℕ)) (pos : ℕ)
    (arity : ∀ row ∈ bank, (row : List ℕ).length ≤ 12)
    (slot : pos < (bankSlots bank).length) (s : Fin 10 → Fin cap)
    (fits : (rawTape n bank).length < cap) (hcap : 1 < cap)
    (widthFits : bankWidth bank < cap)
    (start : (s 0).val = 0) (widthZero : (s 3).val = 0) (termZero : (s 4).val = 0) :
    ((flatOriginCode.run (by omega : 0 < cap) (rawTape n bank) pos s) 0).val = ((bankSlots bank)[pos]).elim 0 (· + 1) := by
  have hp : pos < bankWidth bank := slot
  obtain ⟨pre, t, post, j, hb, hj, localSlot⟩ := exists_located bank pos hp
  subst bank pos
  change j < (monomialSlots t).length at localSlot
  change (bankSlots pre).length + j < (bankSlots (pre ++ t :: post)).length at slot
  have h := flatOriginCode_run_split n pre post t j arity localSlot s fits hcap widthFits start widthZero termZero
  rw [h]
  have hslots : bankSlots (pre ++ t :: post) =
      bankSlots pre ++ (monomialSlots t ++ bankSlots post) := by
    simp only [bankSlots, List.flatMap_append, List.flatMap_cons]
  have hget := List.getElem_of_eq hslots slot
  change ((monomialSlots t)[j]).elim 0 (· + 1) =
    ((bankSlots (pre ++ t :: post))[(bankSlots pre).length + j]'slot).elim 0 (· + 1)
  rw [hget]
  have getActual : (bankSlots pre ++ (monomialSlots t ++ bankSlots post))[(bankSlots pre).length+j]'(by simp only [List.length_append]; omega) = (monomialSlots t)[j] := by
    rw [List.getElem_append_right (by omega : (bankSlots pre).length ≤ (bankSlots pre).length+j)]
    simp only [Nat.add_sub_cancel_left, List.getElem_append_left localSlot]
  exact congrArg (fun o : Option ℕ => o.elim 0 (· + 1)) getActual.symm

theorem flatOriginQuery_eval (n : ℕ) (bank : List (List ℕ)) (pos : ℕ)
    (arity : ∀ row ∈ bank, (row : List ℕ).length ≤ 12)
    (slot : pos < (bankSlots bank).length) :
    flatOriginQuery.eval (rawTape n bank) pos = ((bankSlots bank)[pos]).elim 0 (· + 1) := by
  let input := rawTape n bank
  let cap := (input.length+2)^6
  have hc : 32 * (input.length+2) ≤ cap := by
    change 32 * (input.length + 2) ≤ (input.length + 2)^6
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ input.length + 2) 5)
  have hw := bankWidth_bound bank
  have h₁ : (bank.flatMap putTerm).length ≤ input.length := by
    simp [input, rawTape, Input.ofList, putList]
    omega
  exact flatOriginCode_run n bank pos arity slot
    (fun _ => (⟨0, by omega⟩ : Fin cap)) (by change input.length < cap; omega)
    (by omega) (by omega) rfl rfl rfl

theorem flatOriginQuery_eval_split (n : ℕ) (pre post : List (List ℕ)) (t : List ℕ) (j : ℕ)
    (arity : ∀ row ∈ pre ++ t :: post, (row : List ℕ).length ≤ 12)
    (slot : j < (monomialSlots t).length) :
    flatOriginQuery.eval (rawTape n (pre ++ t :: post)) (bankWidth pre + j) =
      ((monomialSlots t)[j]).elim 0 (· + 1) := by
  let bank := pre ++ t :: post
  let input := rawTape n bank
  let cap := (input.length+2)^6
  have hc : 32 * (input.length+2) ≤ cap := by
    change 32 * (input.length + 2) ≤ (input.length + 2)^6
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ input.length + 2) 5)
  have hw := bankWidth_bound bank
  have h₁ : (bank.flatMap putTerm).length ≤ input.length := by
    simp [input, rawTape, Input.ofList, putList]
    omega
  exact flatOriginCode_run_split n pre post t j arity slot
    (fun _ => (⟨0, by omega⟩ : Fin cap)) (by change input.length < cap; omega)
    (by omega) (by change bankWidth bank < cap; omega) rfl rfl rfl

theorem flatOriginQuery_workspace :
    ∃ C : ℕ, ∀ size, flatOriginQuery.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, flatOriginQuery.workspaceBits_le⟩

/-- An index beyond the bank still scans its arity headers. This is useful
for obtaining the serialized record count, including for the empty bank. -/
theorem scanBank_width_run {cap : ℕ} (n : ℕ) (bank : List (List ℕ)) (pos : ℕ)
    (arity : ∀ row ∈ bank, (row : List ℕ).length ≤ 12) (s : Fin 10 → Fin cap)
    (fits : (rawTape n bank).length < cap) (hcap : 1 < cap)
    (posFits : pos < cap) (above : bankWidth bank ≤ pos)
    (start : (s 0).val = 0) (widthZero : (s 3).val = 0) (termZero : (s 4).val = 0) :
    ((scanBank.run (by omega : 0 < cap) (rawTape n bank) pos s) 3).val = bankWidth bank := by
  let input := rawTape n bank
  let hp : 0 < cap := by omega
  let hdr := putNat n ++ putNat bank.length
  let u := (unary (0 : Fin 10) 1).run hp input pos s
  let v := (unary (0 : Fin 10) 1).run hp input pos u
  have h₁ : input = Input.ofList ([] ++ putNat n ++ putList putTerm bank) := by rfl
  obtain ⟨uc, _, uf⟩ := unary_correct input pos hcap s 0 1 (by decide)
    [] (putList putTerm bank) n h₁ fits start
  have h₂ : input = Input.ofList (putNat n ++ putNat bank.length ++ bank.flatMap putTerm) := by
    simp [input, rawTape, putList, List.append_assoc]
  obtain ⟨vc, vn, vf⟩ := unary_correct input pos hcap u 0 1 (by decide)
    (putNat n) (bank.flatMap putTerm) bank.length h₂ fits (by simpa using uc)
  have vc' : (v 0).val = hdr.length := by simpa [hdr] using vc
  have vw : (v 3).val = 0 := by
    rw [show v 3 = u 3 from vf 3 (by decide) (by decide),
      show u 3 = s 3 from uf 3 (by decide) (by decide), widthZero]
  have vr : (v 4).val = 0 := by
    rw [show v 4 = u 4 from vf 4 (by decide) (by decide),
      show u 4 = s 4 from uf 4 (by decide) (by decide), termZero]
  have len : bank.length < cap := by
    have h := fieldsLength bank
    have hf : (bank.flatMap putTerm).length ≤ input.length := by
      rw [h₂]
      simp [Input.ofList]
      omega
    change input.length < cap at fits
    omega
  have tape : input = Input.ofList (hdr ++ bank.flatMap putTerm ++ []) := by simpa [hdr] using h₂
  obtain ⟨_, uw, _, _, _, _⟩ := scanOutside_run input pos hcap v bank hdr []
    arity tape fits posFits vc' (by rw [vw]; omega) (by rw [vr]; omega)
    (Or.inr (by rw [vw]; omega))
  change ((scanTerm.run hp input pos)^[(v 1).val] v 3).val = _
  rw [show (v 1).val = bank.length from vn, uw, vw, Nat.zero_add]

/-- Replace the fixed external position with a preserved register when
calling a bounded query as the body of an enclosing loop. -/
def redirectExpr {r v : ℕ} (e : Fin r ↪ Fin v) (position : Fin v) : Expr r → Expr v
  | .reg i => .reg (e i)
  | .const n => .const n
  | .length => .length
  | .position => .reg position
  | .bit exp => .bit (redirectExpr e position exp)
  | .arith op a b => .arith op (redirectExpr e position a) (redirectExpr e position b)

theorem redirectExpr_eval {r v cap : ℕ} (e : Fin r ↪ Fin v) (position : Fin v) (exp : Expr r)
    (h : 0 < cap) (t : Input) (p : ℕ) (s : Fin v → Fin cap) :
    (redirectExpr e position exp).eval h t p s = exp.eval h t (s position).val (s ∘ e) := by
  induction exp with
  | position => exact Fin.ext (Nat.mod_eq_of_lt (s position).isLt).symm
  | const | reg | length | bit | arith => simp_all [redirectExpr, Expr.eval]

def redirectCode {r v : ℕ} (e : Fin r ↪ Fin v) (position : Fin v) : Code r → Code v
  | .skip => .skip
  | .set i exp => .set (e i) (redirectExpr e position exp)
  | .seq a b => .seq (redirectCode e position a) (redirectCode e position b)
  | .branch exp a b => .branch (redirectExpr e position exp)
      (redirectCode e position a) (redirectCode e position b)
  | .repeat exp a => .repeat (redirectExpr e position exp) (redirectCode e position a)

theorem redirectCode_run {r v cap : ℕ} (e : Fin r ↪ Fin v) (position : Fin v)
    (disjoint : ∀ i, e i ≠ position) (code : Code r) (h : 0 < cap)
    (t : Input) (p : ℕ) (s : Fin v → Fin cap) :
    let u := (redirectCode e position code).run h t p s
    u ∘ e = code.run h t (s position).val (s ∘ e) ∧
      ∀ i, (∀ j, e j ≠ i) → u i = s i := by
  induction code generalizing s with
  | skip => exact ⟨rfl, fun _ _ => rfl⟩
  | set i exp =>
    simp only [redirectCode, Code.run, redirectExpr_eval]
    refine ⟨?_, fun j free => Function.update_of_ne (free i).symm ..⟩
    funext j
    simp only [Function.comp_apply]
    by_cases eq : j = i
    · subst j
      simp
    · rw [Function.update_of_ne (fun h => eq (e.injective h)), Function.update_of_ne eq]
      rfl
  | seq a b ia ib =>
    simp only [redirectCode, Code.run]
    let x := (redirectCode e position a).run h t p s
    obtain ⟨xa, frameA⟩ := ia s
    obtain ⟨xb, frameB⟩ := ib x
    change (x ∘ e) = _ at xa
    change ((redirectCode e position b).run h t p x) ∘ e = _ at xb
    change ((redirectCode e position b).run h t p x) ∘ e = _ ∧ _
    refine ⟨?_, fun j free => (frameB j free).trans (frameA j free)⟩
    rw [xb, show x position = s position from frameA position disjoint, xa]
  | branch exp a b ia ib =>
    simp only [redirectCode, Code.run, redirectExpr_eval]
    split
    · exact ib s
    · exact ia s
  | «repeat» exp a ia =>
    let step := (redirectCode e position a).run h t p
    have it (n : ℕ) :
        ((step^[n] s) ∘ e) = (a.run h t (s position).val)^[n] (s ∘ e) ∧
          ∀ i, (∀ j, e j ≠ i) → step^[n] s i = s i := by
      induction n with
      | zero => exact ⟨rfl, fun _ _ => rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        obtain ⟨h₁, h₂⟩ := ia (step^[n] s)
        change (step (step^[n] s)) ∘ e = _ at h₁
        refine ⟨?_, fun j free => (h₂ j free).trans (ih.2 j free)⟩
        rw [h₁, ih.2 position disjoint, ih.1]
    simpa only [redirectCode, Code.run, redirectExpr_eval] using
      it ((exp.eval h t (s position).val (s ∘ e)).val)

namespace Serialization

open TerminalSource

/-- Read or count one emitted unary field. Register 1 holds the next
output position, register 5 the field value, and register 0 the bit. -/
def emitField : Code 16 :=
  .seq (.branch (.arith .less .position (.reg 1)) .skip
    (.branch (.arith .less .position (.arith .add (.reg 1) (.reg 5)))
      (.set 0 (.const 1)) .skip))
    (.set 1 (.arith .add (.arith .add (.reg 1) (.reg 5)) (.const 1)))

private theorem emitField_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 16 → Fin cap) (posFit : pos < cap) (room : (s 1).val + (s 5).val + 1 < cap) :
    let v := emitField.run (by omega : 0 < cap) input pos s
    (v 1).val = (s 1).val + (s 5).val + 1 ∧
    (v 0).val = (if (s 1).val ≤ pos ∧ pos < (s 1).val + (s 5).val then 1 else (s 0).val) ∧
    ∀ k, k ≠ 0 → k ≠ 1 → v k = s k := by
  have sumFit : (s 1).val + (s 5).val < cap := by omega
  simp only [emitField, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt hcap,
    Nat.mod_eq_of_lt posFit, Nat.mod_eq_of_lt sumFit]
  by_cases below : pos < (s 1).val
  · have h : ¬ (s 1).val ≤ pos := by omega
    simp [below, h, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt room, Nat.mod_eq_of_lt posFit]
    intro k _ hk
    exact Function.update_of_ne hk ..
  · have h : (s 1).val ≤ pos := by omega
    by_cases active : pos < (s 1).val + (s 5).val
    · simp [below, h, active, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt room, Nat.mod_eq_of_lt posFit,
        Nat.mod_eq_of_lt sumFit]
      intro k h₀ h₁
      rw [Function.update_of_ne h₁, Function.update_of_ne h₀]
    · simp [below, h, active, Nat.mod_eq_of_lt room, Nat.mod_eq_of_lt posFit]
      intro k _ hk
      exact Function.update_of_ne hk ..

private theorem emitField_read (pre : List Bool) (a pos : ℕ) :
    (Input.ofList (pre ++ putNat a)).read pos =
      if pre.length ≤ pos ∧ pos < pre.length + a then true else (Input.ofList pre).read pos := by
  rw [← Input.append_ofList, Input.read_append]
  by_cases hp : pos < pre.length
  · have h : ¬ pre.length ≤ pos := by omega
    simp [Input.ofList, hp, h]
  · have h : pre.length ≤ pos := by omega
    rw [ite_eq_right (show ¬ pos < (Input.ofList pre).length from hp)]
    change (Input.ofList (putNat a)).read (pos - pre.length) = _
    by_cases lo : pos - pre.length ≤ a
    · have b : (Input.ofList (putNat a)).read (pos - pre.length) = decide (pos - pre.length < a) := by
        simpa only [List.length_nil, Nat.zero_add, List.nil_append, List.append_nil] using
          read_unary_field [] [] a (pos - pre.length) lo
      by_cases hh : pos < pre.length + a
      · have z : pos - pre.length < a := by omega
        simp [h, hh, b, z]
      · have z : ¬ pos - pre.length < a := by omega
        rw [b]
        simp [Input.read, Input.ofList, hp, hh, z]
    · have hz : ¬ pos < pre.length + a := by omega
      have hlen : ¬ pos - pre.length < (putNat a).length := by
        simp only [putNat, List.length_append, List.length_replicate, List.length_singleton]
        omega
      simp [Input.read, Input.ofList, hp, hz, hlen]

private theorem emitField_preserves {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 16 → Fin cap) (posFit : pos < cap) (pre : List Bool) (a : ℕ)
    (cur : (s 1).val = pre.length) (field : (s 5).val = a)
    (bit : (s 0).val = ((Input.ofList pre).read pos).toNat)
    (room : (pre ++ putNat a).length < cap) :
    let v := emitField.run (by omega : 0 < cap) input pos s
    (v 1).val = (pre ++ putNat a).length ∧
    (v 0).val = ((Input.ofList (pre ++ putNat a)).read pos).toNat ∧
    ∀ k, k ≠ 0 → k ≠ 1 → v k = s k := by
  have len : (pre ++ putNat a).length = pre.length + a + 1 := by
    simp [putNat, Nat.add_assoc]
  obtain ⟨cv, vb, vf⟩ := emitField_run input pos hcap s posFit (by rw [cur, field, ← len]; exact room)
  rw [cur, field, ← len] at cv
  rw [cur, field, bit] at vb
  refine ⟨cv, ?_, vf⟩
  rw [emitField_read]
  by_cases active : pre.length ≤ pos ∧ pos < pre.length + a <;> simpa [active] using vb

def originRegisters : Fin 10 ↪ Fin 16 :=
  ⟨Fin.natAdd 6, fun _ _ h => Fin.ext (by have z := congrArg (fun q : Fin 16 => q.val) h; simpa using z)⟩

private theorem originRegisters_lt (i : Fin 10) : 6 ≤ (originRegisters i).val := by
  change 6 ≤ 6 + i.val
  omega

private theorem originRegisters_ne (i : Fin 10) {k : Fin 16} (h : k.val < 6) :
    originRegisters i ≠ k := by
  intro eq
  have hi := originRegisters_lt i
  rw [eq] at hi
  omega

def clearScan : Code 16 :=
  .seq (.set (originRegisters 0) (.const 0)) (.seq (.set (originRegisters 3) (.const 0))
    (.set (originRegisters 4) (.const 0)))

private theorem clearScan_run {cap : ℕ} (input : Input) (pos : ℕ) (h : 0 < cap)
    (s : Fin 16 → Fin cap) :
    let u := clearScan.run h input pos s
    (u (originRegisters 0)).val = 0 ∧ (u (originRegisters 3)).val = 0 ∧
    (u (originRegisters 4)).val = 0 ∧ ∀ k : Fin 16, k.val < 6 → u k = s k := by
  simp only [clearScan, Code.run, Expr.eval, Nat.zero_mod]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [originRegisters]
  · simp [originRegisters]
  · simp
  intro k hk
  change (Function.update (Function.update (Function.update s (originRegisters 0) _) (originRegisters 3) _)
    (originRegisters 4) _) k = s k
  rw [Function.update_of_ne (originRegisters_ne 4 hk).symm,
    Function.update_of_ne (originRegisters_ne 3 hk).symm, Function.update_of_ne (originRegisters_ne 0 hk).symm]

/-- Load the exact origin label at the flat ordinal in register 4. -/
def loadOrigin : Code 16 :=
  .seq clearScan (.seq (redirectCode originRegisters 4 flatOriginCode)
    (.set 5 (.reg (originRegisters 0))))

def labels (bank : List (List ℕ)) : List ℕ :=
  (bankSlots bank).map (fun o => o.elim 0 (· + 1))

@[simp] theorem labels_length (bank : List (List ℕ)) : (labels bank).length = bankWidth bank := by
  simp [labels, bankWidth]

private theorem loadOrigin_run {cap : ℕ} (n : ℕ) (bank : List (List ℕ)) (pos : ℕ)
    (arity : ∀ row ∈ bank, (row : List ℕ).length ≤ 12) (s : Fin 16 → Fin cap)
    (hcap : 1 < cap) (fits : (rawTape n bank).length < cap) (widthFit : bankWidth bank < cap)
    (j : Fin (labels bank).length) (idx : (s 4).val = j.val) :
    let v := loadOrigin.run (by omega : 0 < cap) (rawTape n bank) pos s
    (v 5).val = (labels bank).get j ∧ ∀ k : Fin 16, k.val < 5 → v k = s k := by
  let hp : 0 < cap := by omega
  let input := rawTape n bank
  let u := clearScan.run hp input pos s
  let v := (redirectCode originRegisters 4 flatOriginCode).run hp input pos u
  obtain ⟨u₀, u₃, u₄, uf⟩ := clearScan_run input pos hp s
  obtain ⟨same, frame⟩ := redirectCode_run originRegisters 4
    (fun i => originRegisters_ne i (by decide)) flatOriginCode hp input pos u
  have posEq : (u 4).val = j.val := by rw [show u 4 = s 4 from uf _ (by decide), idx]
  have h := flatOriginCode_run n bank j.val arity (by simpa [labels] using j.isLt) (u ∘ originRegisters)
    fits hcap widthFit u₀ u₃ u₄
  have valEq : (v (originRegisters 0)).val = (labels bank).get j := by
    have eq := congrArg Fin.val (congrFun same 0)
    change (v (originRegisters 0)).val = ((flatOriginCode.run hp input (u 4).val (u ∘ originRegisters)) 0).val at eq
    rw [eq, posEq, h]
    have hmap : j.val < ((bankSlots bank).map (fun o => o.elim 0 (· + 1))).length := j.isLt
    change _ = ((bankSlots bank).map (fun o => o.elim 0 (· + 1)))[j.val]'hmap
    rw [List.getElem_map]
  change (Function.update v 5 (v (originRegisters 0)) 5).val = _ ∧ _
  refine ⟨by rwa [Function.update_self], ?_⟩
  intro k hk
  have ne : k ≠ 5 := by intro e; subst k; change 5 < 5 at hk; omega
  change Function.update v 5 (v (originRegisters 0)) k = s k
  rw [Function.update_of_ne ne, show v k = u k from frame k (fun i => originRegisters_ne i (by omega))]
  exact uf k (by omega)

def emitRecord : Code 16 := .seq loadOrigin (.seq emitField (bump 4))

theorem emitRecords_run {cap : ℕ} (n : ℕ) (bank : List (List ℕ)) (pos : ℕ)
    (arity : ∀ row ∈ bank, (row : List ℕ).length ≤ 12)
    (s : Fin 16 → Fin cap) (hcap : 1 < cap) (fits : (rawTape n bank).length < cap)
    (widthFit : bankWidth bank < cap) (posFit : pos < cap)
    (written : List Bool) (prior pending : List ℕ)
    (raw : labels bank = prior ++ pending)
    (cursor : (s 1).val = written.length)
    (flag : (s 0).val = ((Input.ofList written).read pos).toNat)
    (index : (s 4).val = prior.length)
    (room : (written ++ pending.flatMap putNat).length < cap) :
    let input := rawTape n bank
    let v := (emitRecord.run (by omega : 0 < cap) input pos)^[pending.length] s
    (v 1).val = (written ++ pending.flatMap putNat).length ∧
    (v 0).val = ((Input.ofList (written ++ pending.flatMap putNat)).read pos).toNat := by
  induction pending generalizing s written prior with
  | nil => simpa using And.intro cursor flag
  | cons a rest ih =>
    let input := rawTape n bank
    let hp : 0 < cap := by omega
    have pₗ : prior.length < (labels bank).length := by rw [raw]; simp
    have pₛ : prior.length+1 < cap := by
      have h : prior.length+1 ≤ (labels bank).length := pₗ
      rw [labels_length] at h
      omega
    let u := loadOrigin.run hp input pos s
    let v := emitField.run hp input pos u
    let w := (bump 4).run hp input pos v
    obtain ⟨value, frame⟩ := loadOrigin_run n bank pos arity s hcap fits widthFit ⟨prior.length, pₗ⟩ index
    have getEq : (labels bank).get ⟨prior.length, pₗ⟩ = a := by
      change (labels bank)[prior.length]'pₗ = a
      rw [List.getElem_of_eq raw pₗ, List.getElem_append_right (Nat.le_refl prior.length)]
      simp
    have ux : (u 5).val = a := value.trans getEq
    have uc : (u 1).val = written.length := by rw [show u 1 = s 1 from frame _ (by decide), cursor]
    have ub : (u 0).val = ((Input.ofList written).read pos).toNat := by
      rw [show u 0 = s 0 from frame _ (by decide), flag]
    have fieldFit : (written ++ putNat a).length < cap := by
      simp only [List.flatMap_cons, List.length_append] at room ⊢
      omega
    obtain ⟨vc, vb, vf⟩ := emitField_preserves input pos hcap u posFit written a uc ux ub fieldFit
    have v₄ : (v 4).val = prior.length := by
      rw [show v 4 = u 4 from vf _ (by decide) (by decide), show u 4 = s 4 from frame _ (by decide), index]
    have wc : (w 1).val = (written ++ putNat a).length := by
      simpa only [w, bump, Code.run, Function.update_of_ne (by decide : (1 : Fin 16) ≠ 4)] using vc
    have wb : (w 0).val = ((Input.ofList (written ++ putNat a)).read pos).toNat := by
      simpa only [w, bump, Code.run, Function.update_of_ne (by decide : (0 : Fin 16) ≠ 4)] using vb
    have w₄ : (w 4).val = (prior ++ [a]).length := by
      simp [w, bump, Code.run, Expr.eval, Arith.eval, v₄, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt pₛ]
    have tail : labels bank = (prior ++ [a]) ++ rest := by simpa [List.append_assoc] using raw
    have room' : (written ++ putNat a ++ rest.flatMap putNat).length < cap := by
      simpa only [List.flatMap_cons, List.append_assoc] using room
    have result := ih w (written ++ putNat a) (prior ++ [a]) tail wc wb w₄ room'
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    change ((emitRecord.run hp input pos)^[rest.length] w 1).val = _ ∧
      ((emitRecord.run hp input pos)^[rest.length] w 0).val = _
    simpa only [List.append_assoc] using result

/-- Get the count using the range-external scan, read the logical width
from the raw header, and reset the loop's flat index. -/
def readHeaders : Code 16 :=
  .seq (.set 4 (.arith .mul (.const 2) .length)) (.seq clearScan
    (.seq (redirectCode originRegisters 4 scanBank) (.seq (.set 2 (.reg (originRegisters 3)))
      (.seq (.set (originRegisters 0) (.const 0))
        (.seq (unary (originRegisters 0) 3) (.set 4 (.const 0)))))))

private theorem raw_field_bound (n : ℕ) (bank : List (List ℕ)) :
    (bank.flatMap putTerm).length ≤ (rawTape n bank).length := by
  simp [rawTape, Input.ofList, putList]
  omega

private theorem raw_width_bound (n : ℕ) (bank : List (List ℕ)) :
    bankWidth bank ≤ 2 * (rawTape n bank).length :=
  (bankWidth_bound bank).trans (Nat.mul_le_mul_left _ (raw_field_bound n bank))

private theorem readHeaders_run {cap : ℕ} (n : ℕ) (bank : List (List ℕ)) (pos : ℕ)
    (arity : ∀ row ∈ bank, (row : List ℕ).length ≤ 12)
    (s : Fin 16 → Fin cap) (hcap : 2 < cap)
    (fits : 2 * (rawTape n bank).length < cap) :
    let v := readHeaders.run (by omega : 0 < cap) (rawTape n bank) pos s
    (v 2).val = bankWidth bank ∧ (v 3).val = n ∧ (v 4).val = 0 ∧
      v 0 = s 0 ∧ v 1 = s 1 := by
  let input := rawTape n bank
  let hp : 0 < cap := by omega
  change 2 * input.length < cap at fits
  let a := Function.update s 4 ⟨2 * input.length, fits⟩
  let b := clearScan.run hp input pos a
  let c := (redirectCode originRegisters 4 scanBank).run hp input pos b
  let d := Function.update c 2 (c (originRegisters 3))
  let e := Function.update d (originRegisters 0) ⟨0, hp⟩
  let f := (unary (originRegisters 0) 3).run hp input pos e
  let out := Function.update f 4 ⟨0, hp⟩
  have arun : (Code.set 4 (.arith .mul (.const 2) .length)).run hp input pos s = a := by
    simp [Code.run, Expr.eval, Arith.eval, a, Nat.mod_eq_of_lt hcap,
      Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (show input.length < cap by omega)]
  obtain ⟨b₀, b₃, b₄, bf⟩ := clearScan_run input pos hp a
  have bpos : (b 4).val = 2 * input.length := by
    rw [show b 4 = a 4 from bf _ (by decide)]
    simp [a]
  obtain ⟨same, cf⟩ := redirectCode_run originRegisters 4
    (fun j => originRegisters_ne j (by decide)) scanBank hp input pos b
  have wc := congrArg Fin.val (congrFun same 3)
  change (c (originRegisters 3)).val =
    ((scanBank.run hp input (b 4).val (b ∘ originRegisters)) 3).val at wc
  have cwidth : (c (originRegisters 3)).val = bankWidth bank := by
    rw [wc, bpos]
    exact scanBank_width_run n bank (2 * input.length) arity (b ∘ originRegisters) (by change input.length < cap; omega)
      (by omega) fits (raw_width_bound n bank) b₀ b₃ b₄
  have raw : input = Input.ofList ([] ++ putNat n ++ putList putTerm bank) := by rfl
  have e₀ : (e (originRegisters 0)).val = 0 := by simp [e]
  obtain ⟨_, fw, ff⟩ := unary_correct input pos (by omega) e (originRegisters 0) 3
    (originRegisters_ne 0 (by decide)) [] (putList putTerm bank) n raw (by omega) e₀
  have fw' : (f 3).val = n := fw
  have carry (k : Fin 16) (hk : k.val < 6) (h₃ : k ≠ 3) (h₂ : k ≠ 2) (h₄ : k ≠ 4) :
      out k = s k := calc
    out k = f k := Function.update_of_ne h₄ ..
    _ = e k := ff k (fun eq => originRegisters_ne 0 hk eq.symm) h₃
    _ = d k := Function.update_of_ne (originRegisters_ne 0 hk).symm ..
    _ = c k := Function.update_of_ne h₂ ..
    _ = b k := cf k (fun i => originRegisters_ne i hk)
    _ = a k := bf k hk
    _ = s k := Function.update_of_ne h₄ ..
  have hw : (out 2).val = bankWidth bank := by
    rw [show out 2 = f 2 by exact Function.update_of_ne (by decide : (2 : Fin 16) ≠ 4) ..,
      show f 2 = e 2 from ff 2 (originRegisters_ne 0 (by decide)).symm (by decide),
      show e 2 = d 2 by exact Function.update_of_ne (originRegisters_ne 0 (by decide)).symm ..]
    simpa only [d, Function.update_self] using cwidth
  have out3 : (out 3).val = n := by simpa only [out, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 4)] using fw'
  have eq : readHeaders.run hp input pos s = out := by
    change _ = out
    simp only [readHeaders]
    change (Code.set 4 (.const 0)).run hp input pos
      ((unary (originRegisters 0) 3).run hp input pos
        ((Code.set (originRegisters 0) (.const 0)).run hp input pos
          ((Code.set 2 (.reg (originRegisters 3))).run hp input pos
            ((redirectCode originRegisters 4 scanBank).run hp input pos
              (clearScan.run hp input pos
                ((Code.set 4 (.arith .mul (.const 2) .length)).run hp input pos s)))))) = out
    rw [arun]
    simp only [Code.run, Expr.eval, Nat.zero_mod]
    rfl
  change let v := readHeaders.run hp input pos s
    (v 2).val = _ ∧ (v 3).val = _ ∧ (v 4).val = _ ∧ v 0 = _ ∧ v 1 = _
  rw [eq]
  exact ⟨hw, out3, by simp only [out, Function.update_self], carry 0 (by decide) (by decide) (by decide) (by decide),
    carry 1 (by decide) (by decide) (by decide) (by decide)⟩

/-- The same complete scan returns either a length (field 1) or the bit
at a requested position (field 0). -/
def serialize : Code 16 :=
  .seq readHeaders (.seq (.set 5 (.reg 3)) (.seq emitField (.seq (.set 5 (.reg 2))
    (.seq emitField (.repeat (.reg 2) emitRecord)))))

def originSerializer : Transducer where
  lengthQuery := .counter ⟨15, 5, .seq serialize (.set 0 (.reg 1))⟩
  bitQuery := .counter ⟨15, 5, serialize⟩

private theorem emitFrom_preserves {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 16 → Fin cap) (posFit : pos < cap) (written : List Bool) (r : Fin 16)
    (cur : (s 1).val = written.length) (bit : (s 0).val = ((Input.ofList written).read pos).toNat)
    (room : (written ++ putNat (s r).val).length < cap) :
    let v := (Code.seq (.set 5 (.reg r)) emitField).run (by omega : 0 < cap) input pos s
    (v 1).val = (written ++ putNat (s r).val).length ∧
    (v 0).val = ((Input.ofList (written ++ putNat (s r).val)).read pos).toNat ∧
    v 2 = s 2 ∧ v 4 = s 4 := by
  let u := Function.update s 5 (s r)
  let v := emitField.run (by omega : 0 < cap) input pos u
  have u1 : u 1 = s 1 := Function.update_of_ne (by decide : (1 : Fin 16) ≠ 5) ..
  have u0 : u 0 = s 0 := Function.update_of_ne (by decide : (0 : Fin 16) ≠ 5) ..
  obtain ⟨v₁, v₀, vf⟩ := emitField_preserves input pos hcap u posFit written (s r).val
    (by rw [u1, cur]) (by simp [u]) (by rw [u0, bit]) room
  change (v 1).val = _ ∧ (v 0).val = _ ∧ v 2 = _ ∧ v 4 = _
  exact ⟨v₁, v₀,
    (vf 2 (by decide) (by decide)).trans (Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5) ..),
    (vf 4 (by decide) (by decide)).trans (Function.update_of_ne (by decide : (4 : Fin 16) ≠ 5) ..)⟩

theorem serialize_run {cap : ℕ} (n : ℕ) (bank : List (List ℕ)) (pos : ℕ)
    (arity : ∀ row ∈ bank, (row : List ℕ).length ≤ 12)
    (s : Fin 16 → Fin cap) (hcap : 2 < cap) (fits : 2 * (rawTape n bank).length < cap)
    (posFits : pos < cap) (room : (originTape n (labels bank)).length < cap)
    (blank : (s 0).val = 0) (start : (s 1).val = 0) :
    let v := serialize.run (by omega : 0 < cap) (rawTape n bank) pos s
    (v 1).val = (originTape n (labels bank)).length ∧
    (v 0).val = ((originTape n (labels bank)).read pos).toNat := by
  let input := rawTape n bank
  let hp : 0 < cap := by omega
  let m := bankWidth bank
  let out := originTape n (labels bank)
  let written := putNat n ++ putNat m
  change out.length < cap at room
  have he : out = Input.ofList (written ++ (labels bank).flatMap putNat) := by
    simp [out, originTape, written, putList, m, List.append_assoc]
  have hlen : written.length + ((labels bank).flatMap putNat).length < cap := by
    simpa only [he, Input.ofList, List.length_append] using room
  let u := readHeaders.run hp input pos s
  obtain ⟨u₂, u₃, u₄, u₀, u₁⟩ := readHeaders_run n bank pos arity s hcap fits
  change (u 2).val = m at u₂
  change (u 3).val = n at u₃
  change (u 4).val = 0 at u₄
  change u 0 = s 0 at u₀
  change u 1 = s 1 at u₁
  have canN : (putNat n).length < cap := by
    simp only [written, List.length_append] at hlen
    omega
  let q := (Code.seq (.set 5 (.reg 3)) emitField).run hp input pos u
  obtain ⟨q₁, q₀, q₂, q₄⟩ := emitFrom_preserves input pos (by omega) u posFits [] 3
    (by rw [u₁, start]; rfl) (by rw [u₀, blank]; simp [Input.read, Input.ofList])
    (by rw [u₃, List.nil_append]; exact canN)
  change (q 1).val = ([] ++ putNat (u 3).val).length at q₁
  change (q 0).val = ((Input.ofList ([] ++ putNat (u 3).val)).read pos).toNat at q₀
  rw [u₃, List.nil_append] at q₁ q₀
  have qm : (q 2).val = m := by rw [show q 2 = u 2 from q₂, u₂]
  let v := (Code.seq (.set 5 (.reg 2)) emitField).run hp input pos q
  obtain ⟨v₁, v₀, v₂, v₄⟩ := emitFrom_preserves input pos (by omega) q posFits (putNat n) 2
    q₁ q₀ (by rw [qm]; change written.length < cap; omega)
  change (v 1).val = (putNat n ++ putNat (q 2).val).length at v₁
  change (v 0).val = ((Input.ofList (putNat n ++ putNat (q 2).val)).read pos).toNat at v₀
  rw [qm] at v₁ v₀
  have index : (v 4).val = 0 := by
    rw [show v 4 = q 4 from v₄, show q 4 = u 4 from q₄, u₄]
  have w : (v 2).val = (labels bank).length := by rw [show v 2 = q 2 from v₂, qm, labels_length]
  obtain ⟨uLen, uBit⟩ := emitRecords_run n bank pos arity v (by omega) (by omega)
    ((raw_width_bound n bank).trans_lt fits) posFits written [] (labels bank) rfl v₁ v₀ index
    (by rw [List.length_append]; exact hlen)
  change let result := (emitRecord.run hp input pos)^[(v 2).val] v
    (result 1).val = out.length ∧ (result 0).val = (out.read pos).toNat
  rw [w]
  exact ⟨by rw [he]; exact uLen, by rw [he]; exact uBit⟩

private theorem labelBound (n : ℕ) (bank : List (List ℕ))
    (wellFormed : ∀ t ∈ bank, ∀ a ∈ (t : List ℕ), a < n) :
    ∀ a ∈ labels bank, a ≤ n := by
  intro a ha
  obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp ha
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hs
  rw [← originTemplate_map t] at hs
  obtain ⟨cell, _, rfl⟩ := List.mem_map.mp hs
  cases cell with
  | none => exact Nat.zero_le n
  | some i => exact wellFormed t ht (t.get i) (List.get_mem t i)

private theorem serialLength_bound (n : ℕ) (bank : List (List ℕ))
    (wellFormed : ∀ t ∈ bank, ∀ a ∈ (t : List ℕ), a < n) :
    (originTape n (labels bank)).length ≤
      (n+1) + (bankWidth bank+1) + bankWidth bank * (n+1) := by
  have hall := labelBound n bank wellFormed
  have helper (l : List ℕ) (h : ∀ a ∈ l, a ≤ n) :
      (l.flatMap putNat).length ≤ l.length * (n+1) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := h a (by simp)
      have hl := ih (fun a ha => h a (by simp [ha]))
      simp only [List.flatMap_cons, List.length_append, putNat, List.length_replicate, List.length_cons,
        Nat.add_mul, Nat.one_mul, List.length_nil]
      omega
  have h := helper (labels bank) hall
  rw [labels_length] at h
  simp only [originTape, Input.ofList, putList, List.length_append, labels_length]
  simp only [putNat, List.length_append, List.length_replicate, List.length_singleton]
  omega

set_option maxHeartbeats 600000 in
/-- The stream is exactly the existing scatter emitter's input grammar. -/
theorem originSerializer_run (n : ℕ) (bank : List (List ℕ))
    (arity : ∀ row ∈ bank, (row : List ℕ).length ≤ 12)
    (wellFormed : ∀ t ∈ bank, ∀ a ∈ (t : List ℕ), a < n) :
    originSerializer.output (rawTape n bank) = originTape n (labels bank) := by
  let input := rawTape n bank
  let out := originTape n (labels bank)
  let cap := (input.length+2)^6
  have two : 2 * (input.length+2) ≤ cap := by
    have h := Nat.pow_le_pow_left (by omega : 2 ≤ input.length + 2) 5
    change 2*(input.length+2) ≤ (input.length+2)^6
    rw [Nat.pow_succ]
    apply Nat.mul_le_mul_right
    omega
  have nlen : n ≤ input.length := by simp [input, rawTape, Input.ofList, putNat]
  have wlen : bankWidth bank ≤ 2 * input.length := raw_width_bound n bank
  have maxLen := serialLength_bound n bank wellFormed
  change out.length ≤ _ at maxLen
  have hprod := Nat.mul_le_mul wlen (Nat.add_le_add_right nlen 1)
  have hcubic : (input.length + 2)^3 ≤ cap :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have room : out.length < cap := by
    have h : (input.length+1)+(2*input.length+1)+(2*input.length)*(input.length+1) <
        (input.length+2)^3 := by nlinarith
    omega
  let hp : 0 < cap := by omega
  let state : Fin 16 → Fin cap := fun _ => ⟨0, hp⟩
  have value (pos : ℕ) (posFit : pos < cap) :=
    serialize_run n bank pos arity state (by omega) (by change 2 * input.length < cap; omega) posFit room rfl rfl
  have len : (originSerializer.output input).length = out.length := by
    let u := serialize.run hp input 0 state
    change (Function.update u 0 (u 1) 0).val = _
    rw [Function.update_self]
    exact (value 0 hp).1
  apply Input.eq_of_read len
  intro pos
  by_cases here : pos < out.length
  · have bit := (value pos (here.trans room)).2
    have h₁ : pos < (originSerializer.output input).length := by rwa [len]
    simp only [Input.read, dite_eq_left h₁]
    change (originSerializer.bitQuery.eval input pos).testBit 0 = out.read pos
    change ((serialize.run hp input pos state) 0).val.testBit 0 = _
    rw [bit]
    cases out.read pos <;> rfl
  · have h₁ : ¬ pos < (originSerializer.output input).length := by simpa only [len] using here
    simp only [Input.read, dite_eq_right h₁, dite_eq_right here]

def generatedScatterQuery (r : Fin 8) : Query :=
  .pullback (scatterQuery r) originSerializer.lengthQuery originSerializer.bitQuery

theorem generatedScatterQuery_eval (r : Fin 8) (n : ℕ) (bank : List (List ℕ)) (pos : ℕ)
    (arity : ∀ row ∈ bank, (row : List ℕ).length ≤ 12)
    (wellFormed : ∀ t ∈ bank, ∀ a ∈ (t : List ℕ), a < n) :
    (generatedScatterQuery r).eval (rawTape n bank) pos =
      (scatterQuery r).eval (originTape n (labels bank)) pos := by
  change (scatterQuery r).eval (originSerializer.output (rawTape n bank)) pos = _
  rw [originSerializer_run n bank arity wellFormed]

private theorem bankSlots_map {α β : Type} (f : α → β) (bank : List (List α)) :
    bankSlots (bank.map (List.map f)) = (bankSlots bank).map (Option.map f) := by
  induction bank with
  | nil => rfl
  | cons t bank ih =>
    change monomialSlots (t.map f) ++ bankSlots (bank.map (List.map f)) =
      (monomialSlots t ++ bankSlots bank).map (Option.map f)
    rw [monomialSlots_map,ih,List.map_append]

/-- The literal tape of a numbered native bank emits the exact input
to the scatter compiler for that bank's actual structural origins. -/
theorem originSerializer_nativeBank {n : ℕ} (bank : List (List (Fin n)))
    (arity : ∀ t ∈ bank, (t : List (Fin n)).length ≤ 12) :
    originSerializer.output (rawTape n (bank.map (List.map Fin.val))) =
      originTape n (originRecords
        (fun j => Circuit.NativeBank.origin bank ((bankNumbering bank).symm j))) := by
  rw [originSerializer_run]
  · rw [originRecords_bankNumbering, labels, bankSlots_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro value _
    cases value <;> rfl
  · intro t ht
    obtain ⟨t, h, rfl⟩ := List.mem_map.mp ht
    simpa only [List.length_map] using arity t h
  · intro t ht a ha
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
    exact a.isLt

/-- The length and bit programs together use logarithmic workspace in
the raw bank tape size. -/
theorem originSerializer_workspace :
    ∃ C : ℕ, ∀ size, originSerializer.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, originSerializer.workspaceBits_le⟩

theorem generatedScatterQuery_workspace (r : Fin 8) :
    ∃ C : ℕ, ∀ size, (generatedScatterQuery r).workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, (generatedScatterQuery r).workspaceBits_le⟩

end Serialization

end DepthReduction.Uniform.TerminalOriginTape
