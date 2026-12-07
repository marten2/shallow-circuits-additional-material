module

public import DepthReduction.Uniform.SerializedSeedNames
public import DepthReduction.Uniform.TerminalNameFlatten

/-! # Emitting cut names from the numeric relay bank tape

Read all original occurrences. At each boundary the first pass counts
the names in the cut and the second pass emits precisely those names.
Repeated occurrences are permitted in the downstream cut record.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedSeedCutEmit

open CircuitCode SerializedScan CounterEmission TerminalNameFlatten SerializedSeedNames

def cutNames (width boundary : ℕ) (names : List ℕ) : List ℕ :=
  names.filter (numericCut width boundary)

def cutRows (width first count : ℕ) (names : List ℕ) : List (List ℕ) :=
  (List.range' first count).map (fun boundary => cutNames width boundary names)

private def neg (x : Expr 12) : Expr 12 := .arith .sub (.const 1) x
private def less (x y : Expr 12) : Expr 12 := .arith .less x y
private def equal (x y : Expr 12) : Expr 12 :=
  .arith .mul (neg (less x y)) (neg (less y x))

private def cutTest : Expr 12 :=
  let base := .arith .add (.arith .mul (.const 12) (.reg 1)) (.const 1)
  let half := .arith .div (.reg 10) (.const 2)
  let clock := .arith .add (.arith .div half base) (.const 1)
  let field := .arith .mod half base
  .arith .mul
    (.arith .mul (equal (.arith .mod (.reg 10) (.const 2)) (.const 0)) (equal (.reg 6) clock))
    (neg (less field (.arith .mul (.const 2) (.reg 1))))

private theorem eval_less {cap : ℕ} (input : Input) (pos : ℕ) (h : 1 < cap)
    (s : Fin 12 → Fin cap) (a b : Expr 12) :
    ((less a b).eval (by omega : 0 < cap) input pos s).val =
      (decide ((a.eval (by omega : 0 < cap) input pos s).val <
        (b.eval (by omega : 0 < cap) input pos s).val)).toNat := by
  unfold less
  simp only [Expr.eval, Arith.eval]
  split <;> simp [*, Nat.mod_eq_of_lt h]

private theorem eval_neg {cap : ℕ} (input : Input) (pos : ℕ) (h : 1 < cap)
    (s : Fin 12 → Fin cap) (x : Expr 12) (b : Bool)
    (value : (x.eval (by omega : 0 < cap) input pos s).val = b.toNat) :
    ((neg x).eval (by omega : 0 < cap) input pos s).val = (!b).toNat := by
  change (1%cap-(x.eval (by omega : 0 < cap) input pos s).val)%cap = _
  rw [value, Nat.mod_eq_of_lt h]
  cases b <;> simp [Nat.mod_eq_of_lt h]

private theorem eval_equal {cap : ℕ} (input : Input) (pos : ℕ) (h : 1 < cap)
    (s : Fin 12 → Fin cap) (a b : Expr 12) :
    ((equal a b).eval (by omega : 0 < cap) input pos s).val =
      (decide ((a.eval (by omega : 0 < cap) input pos s).val =
        (b.eval (by omega : 0 < cap) input pos s).val)).toNat := by
  unfold equal
  simp only [Expr.eval, Arith.eval]
  rw [eval_neg input pos h s _ _ (eval_less input pos h s a b),
    eval_neg input pos h s _ _ (eval_less input pos h s b a)]
  rcases lt_trichotomy (a.eval (by omega : 0 < cap) input pos s).val
      (b.eval (by omega : 0 < cap) input pos s).val with ab | same | ba
  · simp [ab, ab.ne, Nat.not_lt_of_ge ab.le]
  · simp [same, Nat.mod_eq_of_lt h]
  · simp [ba, ba.ne.symm, Nat.not_lt_of_ge ba.le]

private theorem eval_cutTest {cap : ℕ} (input : Input) (pos : ℕ) (hc : 12 < cap)
    (s : Fin 12 → Fin cap) (widthFit : stride (s 1).val < cap) :
    (cutTest.eval (by omega : 0 < cap) input pos s).val =
      (numericCut (s 1).val (s 6).val (s 10).val).toNat := by
  let n := (s 1).val
  let m := (s 10).val
  let b := (s 6).val
  have wide : 12*n+1 < cap := widthFit
  have mul12 : 12*n < cap := by omega
  have mul2 : 2*n < cap := by omega
  have half : m/2 < cap := (Nat.div_le_self _ _).trans_lt (s 10).isLt
  have clock : (m/2)/(12*n+1)+1 < cap := by
    have q := Nat.div_le_self (m/2) (12*n+1)
    have h := (s 10).isLt
    change m < cap at h
    omega
  have fld : (m/2)%(12*n+1) < cap := (Nat.mod_lt _ (by omega)).trans wide
  have d₂ : m%2 < cap := (Nat.mod_lt _ (by decide : 0 < 2)).trans (by omega)
  have one : 1 < cap := by omega
  have zero : 0 < cap := by omega
  have two : 2 < cap := by omega
  unfold cutTest
  simp only [Expr.eval, Arith.eval, eval_equal input pos one,
    eval_neg input pos one _ _ _ (eval_less input pos one _ _ _),
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt zero, Nat.mod_eq_of_lt two,
    show (s 1).val = n from rfl, show (s 6).val = b from rfl, show (s 10).val = m from rfl,
    Nat.mod_eq_of_lt mul12, Nat.mod_eq_of_lt mul2, Nat.mod_eq_of_lt wide, Nat.mod_eq_of_lt half,
    Nat.mod_eq_of_lt (show (m/2)/(12*n+1) < cap by omega), Nat.mod_eq_of_lt clock,
    Nat.mod_eq_of_lt fld, Nat.mod_eq_of_lt d₂, numericCut, SerializedSeedNames.stride]
  by_cases hm : m%2 = 0 <;> by_cases hb : b = (m/2)/(12*n+1)+1 <;>
    by_cases hf : (m/2)%(12*n+1) < 2*n <;>
    simp [hm,hb,hf, Nat.not_le_of_lt, Nat.le_of_not_gt, Nat.mod_eq_of_lt one]

/-- Decode one name. A selected name either increments the row count
or extends the unary output prefix. -/
@[no_expose] def visitName (copy : Bool) : Code 12 :=
  .seq (unary 0 10)
    (.branch cutTest (if copy then emitUnary else .set 3 (.arith .add (.reg 3) (.const 1))) .skip)

private def kept {cap : ℕ} (s : Fin 12 → Fin cap) := numericCut (s 1).val (s 6).val

private def NamePass {cap : ℕ} (copy : Bool) (front : List Bool) (pos : ℕ)
    (found : List ℕ) (s : Fin 12 → Fin cap) : Prop :=
  Captured (if copy then front ++ literalFields found else front) pos s ∧
    (copy = false → (s 3).val = found.length)

private theorem visitName_correct {cap : ℕ} (copy : Bool) (input : Input) (pos : ℕ)
    (hcap : 12 < cap) (hp : pos < cap) (fits : input.length < cap)
    (s : Fin 12 → Fin cap) (pre post front : List Bool) (found : List ℕ) (a : ℕ)
    (tape : input = Input.ofList (pre ++ putNat a ++ post))
    (cursor : (s 0).val = pre.length) (out : NamePass copy front pos found s)
    (widthFit : stride (s 1).val < cap)
    (more : found.length+1 < cap)
    (room : front.length + (literalFields found).length + (putNat a).length < cap) :
    let t := (visitName copy).run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length+(putNat a).length ∧
      NamePass copy front pos (found ++ [a].filter (kept s)) t ∧
      ∀ k, k ≠ 0 → k ≠ 3 → k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  let ok : 0 < cap := by omega
  let u := (unary (0 : Fin 12) 10).run ok input pos s
  obtain ⟨cur, val, frame⟩ := unary_correct input pos (by omega) s 0 10 (by decide)
    pre post a tape fits cursor
  have uWidth : u 1 = s 1 := frame 1 (by decide) (by decide)
  have uBoundary : u 6 = s 6 := frame 6 (by decide) (by decide)
  have uName : (u 10).val = a := val
  have uOut : NamePass copy front pos found u := by
    simpa only [NamePass, Captured, u, frame 3 (by decide) (by decide),
      frame 5 (by decide) (by decide), frame 7 (by decide) (by decide)] using out
  have flag : (cutTest.eval ok input pos u).val = (kept s a).toNat := by
    rw [eval_cutTest input pos hcap u (by rw [uWidth]; exact widthFit),
      uWidth, uBoundary, uName]
    rfl
  have run : (visitName copy).run ok input pos s =
      (if (kept s a) then
        (if copy then emitUnary else .set 3 (.arith .add (.reg 3) (.const 1))).run ok input pos u
       else u) := by
    change (if (cutTest.eval ok input pos u).val = 0 then u else
      (if copy then emitUnary else .set 3 (.arith .add (.reg 3) (.const 1))).run ok input pos u) = _
    rw [flag]
    cases kept s a <;> rfl
  simp only [run]
  cases chosen : kept s a with
  | false =>
    simp only [chosen, Bool.false_eq_true, ite_false, List.filter_cons, List.filter_nil, List.append_nil]
    exact ⟨cur, uOut, fun k h₀ _ _ _ h₁₀ => frame k h₀ h₁₀⟩
  | true =>
    simp only [chosen, ite_true, List.filter_cons, List.filter_nil]
    cases copy with
    | false =>
      have old : (u 3).val = found.length := uOut.2 rfl
      simp only [Bool.false_eq_true, ite_false, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt (by omega : 1 < cap), old,
        Nat.mod_eq_of_lt more, Function.update_of_ne (by decide : (0 : Fin 12) ≠ 3)]
      refine ⟨cur, ⟨?_, ?_⟩, fun k h₀ h₃ _ _ h₁₀ => (Function.update_of_ne h₃ ..).trans (frame k h₀ h₁₀)⟩
      · simpa only [Captured, ite_false, Bool.false_eq_true,
          Function.update_of_ne (by decide : (5 : Fin 12) ≠ 3),
          Function.update_of_ne (by decide : (7 : Fin 12) ≠ 3)] using uOut.1
      · intro _
        simp
    | true =>
      obtain ⟨add, keep⟩ := emitUnary_correct input pos (by omega) hp u
        (front ++ literalFields found) (by simpa only [ite_true] using uOut.1)
        (by simpa only [uName, List.length_append] using room)
      exact ⟨(congrArg Fin.val (keep 0 (by decide) (by decide))).trans cur,
        ⟨by simpa only [ite_true, uName, literalFields, List.flatMap_append,
          List.flatMap_singleton, List.append_assoc] using add, by intro h; cases h⟩,
        fun k h₀ _ h₅ h₇ h₁₀ => (keep k h₅ h₇).trans (frame k h₀ h₁₀)⟩

private theorem visitNames_iterate {cap : ℕ} (copy : Bool) (input : Input) (pos : ℕ)
    (hcap : 12 < cap) (hp : pos < cap) (fits : input.length < cap)
    (s : Fin 12 → Fin cap) (pre post front : List Bool) (found names : List ℕ)
    (tape : input = Input.ofList (pre ++ literalFields names ++ post))
    (cursor : (s 0).val = pre.length) (out : NamePass copy front pos found s)
    (widthFit : stride (s 1).val < cap) (more : found.length+names.length < cap)
    (room : front.length + (literalFields found).length + (literalFields names).length < cap) :
    let t := ((visitName copy).run (by omega : 0 < cap) input pos)^[names.length] s
    (t 0).val = pre.length+(literalFields names).length ∧
      NamePass copy front pos (found ++ names.filter (kept s)) t ∧
      ∀ k, k ≠ 0 → k ≠ 3 → k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  induction names generalizing found pre s with
  | nil => simpa [cursor, literalFields] using out
  | cons a names ih =>
    let u := (visitName copy).run (by omega : 0 < cap) input pos s
    have total : front.length + (literalFields found).length + (putNat a).length +
        (literalFields names).length < cap := by
      simpa only [literalFields, List.flatMap_cons, List.length_append, Nat.add_assoc] using room
    have more' : found.length+1+names.length < cap := by
      simp only [List.length_cons] at more
      omega
    have head : input = Input.ofList (pre ++ putNat a ++ (literalFields names ++ post)) := by
      simpa only [literalFields, List.flatMap_cons, List.append_assoc] using tape
    have tail : input = Input.ofList ((pre ++ putNat a) ++ literalFields names ++ post) := by
      simpa only [literalFields, List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨uc, uout, uf⟩ := visitName_correct copy input pos hcap hp fits s pre
      (literalFields names ++ post) front found a head cursor out widthFit (by omega) (by omega)
    have keepWidth : u 1 = s 1 := uf 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have keepBoundary : u 6 = s 6 := uf 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have same : kept u = kept s := by simp only [kept, keepWidth, keepBoundary]
    have len : ([a].filter (kept s)).length ≤ 1 := List.length_filter_le _ _
    have size : (literalFields ([a].filter (kept s))).length ≤ (putNat a).length := by
      cases yes : kept s a <;> simp [yes, literalFields]
    obtain ⟨vc, vout, vf⟩ := ih u (pre ++ putNat a) (found ++ [a].filter (kept s)) tail
      (by simpa only [List.length_append] using uc) uout (by rwa [keepWidth])
      (by simp only [List.length_append]; omega)
      (by simp only [literalFields, List.flatMap_append, List.length_append] at size total ⊢; omega)
    simp only [List.length_cons, Function.iterate_succ_apply]
    exact ⟨by simpa only [literalFields, List.flatMap_cons, List.length_append, Nat.add_assoc] using vc,
      by simpa only [same, List.append_assoc, ← List.filter_append, List.singleton_append] using vout,
      fun k h₀ h₃ h₅ h₇ h₁₀ => (vf k h₀ h₃ h₅ h₇ h₁₀).trans (uf k h₀ h₃ h₅ h₇ h₁₀)⟩

/-- One boundary, with flat input metadata retained in registers 1, 2,
6 and 8. Register 3 accumulates a count before the emission pass. -/
def emitCutRow : Code 12 :=
  .seq (.set 0 (.reg 8))
    (.seq (.set 3 (.const 0))
      (.seq (.repeat (.reg 2) (visitName false))
        (.seq (.set 10 (.reg 3))
          (.seq emitUnary (.seq (.set 0 (.reg 8)) (.repeat (.reg 2) (visitName true)))))))

private theorem emitCutRow_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 12 < cap) (hp : pos < cap) (fits : input.length < cap)
    (s : Fin 12 → Fin cap) (pre post front : List Bool) (names : List ℕ)
    (tape : input = Input.ofList (pre ++ literalFields names ++ post))
    (atNames : (s 8).val = pre.length) (count : (s 2).val = names.length)
    (out : Captured front pos s) (widthFit : stride (s 1).val < cap)
    (namesFit : names.length < cap)
    (room : front.length + (putNat (names.filter (kept s)).length).length +
      (literalFields names).length < cap) :
    let t := emitCutRow.run (by omega : 0 < cap) input pos s
    Captured (front ++ putTerm (names.filter (kept s))) pos t ∧
      ∀ k, k ≠ 0 → k ≠ 3 → k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  let ok : 0 < cap := by omega
  let first := visitName false
  let second := visitName true
  let u := Function.update (Function.update s 0 (s 8)) 3 ⟨0,ok⟩
  have uFrame (k : Fin 12) (h₀ : k ≠ 0) (h₃ : k ≠ 3) : u k = s k :=
    (Function.update_of_ne h₃ ..).trans (Function.update_of_ne h₀ ..)
  have uKeep : kept u = kept s := by
    simp only [kept, uFrame 1 (by decide) (by decide), uFrame 6 (by decide) (by decide)]
  have uCount : (u 2).val = names.length := by rwa [uFrame 2 (by decide) (by decide)]
  have start : (u 0).val = pre.length := by
    simpa [u, Function.update_of_ne (by decide : (0 : Fin 12) ≠ 3)] using atNames
  have init : NamePass false front pos [] u := by
    refine ⟨?_, by intro _; simp [u]⟩
    simpa only [Captured, Bool.false_eq_true, ite_false, uFrame 5 (by decide) (by decide),
      uFrame 7 (by decide) (by decide)] using out
  let v := (first.run ok input pos)^[names.length] u
  obtain ⟨_, pass, vf⟩ := visitNames_iterate false input pos hcap hp fits u pre post front [] names
    tape start init (by rwa [uFrame 1 (by decide) (by decide)]) (by simpa using namesFit)
    (by simp only [literalFields, List.flatMap_nil, List.length_nil, Nat.add_zero] at room ⊢; omega)
  have computed : (v 3).val = (names.filter (kept s)).length := by
    simpa only [uKeep, List.nil_append] using pass.2 rfl
  have capV : Captured front pos v := pass.1
  have vFrame (k : Fin 12) (h₀ : k ≠ 0) (h₃ : k ≠ 3)
      (h₅ : k ≠ 5) (h₇ : k ≠ 7) (h₁₀ : k ≠ 10) : v k = s k :=
    (vf k h₀ h₃ h₅ h₇ h₁₀).trans (uFrame k h₀ h₃)
  let w := Function.update v 10 (v 3)
  have wVal : (w 10).val = (names.filter (kept s)).length := by simpa only [w, Function.update_self]
  have capW : Captured front pos w := by
    simpa only [Captured, w, Function.update_of_ne (by decide : (5 : Fin 12) ≠ 10),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 10)] using capV
  let a := emitUnary.run ok input pos w
  obtain ⟨hdr, af⟩ := emitUnary_correct input pos (by omega) hp w front capW
    (by rw [wVal]; omega)
  let x := Function.update a 0 (a 8)
  have xFrame (k : Fin 12) (h₀ : k ≠ 0) (h₃ : k ≠ 3)
      (h₅ : k ≠ 5) (h₇ : k ≠ 7) (h₁₀ : k ≠ 10) : x k = s k :=
    (Function.update_of_ne h₀ ..).trans ((af k h₅ h₇).trans
      ((Function.update_of_ne h₁₀ ..).trans (vFrame k h₀ h₃ h₅ h₇ h₁₀)))
  have a₈ : a 8 = s 8 := (af 8 (by decide) (by decide)).trans
    ((Function.update_of_ne (by decide : (8 : Fin 12) ≠ 10) ..).trans
      (vFrame 8 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have x₀ : (x 0).val = pre.length := by simp [x, a₈, atNames]
  have xCount : (x 2).val = names.length := by
    rwa [xFrame 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have xKeep : kept x = kept s := by
    simp only [kept, xFrame 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      xFrame 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
  let header := putNat (names.filter (kept s)).length
  have capX : Captured (front ++ header) pos x := by
    simpa only [Captured, x, header, Function.update_of_ne (by decide : (5 : Fin 12) ≠ 0),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 0), wVal] using hdr
  have prep : NamePass true (front ++ header) pos [] x := by
    simp [NamePass, literalFields, capX]
  obtain ⟨_, done, keep⟩ := visitNames_iterate true input pos hcap hp fits x pre post
    (front ++ header) [] names tape x₀ prep
    (by rwa [xFrame 1 (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by simpa using namesFit)
    (by simpa only [header, literalFields, List.flatMap_nil, List.length_nil, List.length_append,
      Nat.add_zero] using room)
  have run : emitCutRow.run ok input pos s = (second.run ok input pos)^[names.length] x := by
    unfold emitCutRow
    simp only [Code.run, Expr.eval, Nat.zero_mod]
    have countRun : (first.run ok input pos)^[(u 2).val] u = v := by
      rw [uCount]
    rw [show ((visitName false).run ok input pos)^[(u 2).val] u = v from countRun]
    change (second.run ok input pos)^[(x 2).val] x = _
    rw [xCount]
  simp only [run]
  exact ⟨by simpa only [xKeep, List.nil_append, ite_true, header, putTerm, putList,
    literalFields, List.append_assoc] using done.1,
    fun k h₀ h₃ h₅ h₇ h₁₀ => (keep k h₀ h₃ h₅ h₇ h₁₀).trans (xFrame k h₀ h₃ h₅ h₇ h₁₀)⟩

private def rowBudget (names : List ℕ) : ℕ :=
  (putNat names.length).length + (literalFields names).length

private theorem filteredFields_le (names : List ℕ) (keep : ℕ → Bool) :
    (literalFields (names.filter keep)).length ≤ (literalFields names).length := by
  induction names with
  | nil => rfl
  | cons name names ih =>
    cases h : keep name <;> simp [literalFields, h] at ih ⊢ <;> omega

private theorem cut_row_budget (names : List ℕ) (keep : ℕ → Bool) :
    (putTerm (names.filter keep)).length ≤ rowBudget names := by
  have len := List.length_filter_le keep names
  have bytes := filteredFields_le names keep
  simp only [putTerm, putList, rowBudget, putNat, List.length_append, List.length_replicate,
    List.length_singleton, literalFields] at bytes ⊢
  omega

private def emitNextCut : Code 12 := .seq emitCutRow (.set 6 (.arith .add (.reg 6) (.const 1)))

private theorem emitNextCut_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 12 < cap) (hp : pos < cap) (fits : input.length < cap)
    (s : Fin 12 → Fin cap) (pre post front : List Bool) (names : List ℕ)
    (tape : input = Input.ofList (pre ++ literalFields names ++ post))
    (atNames : (s 8).val = pre.length) (count : (s 2).val = names.length)
    (out : Captured front pos s) (widthFit : stride (s 1).val < cap)
    (namesFit : names.length < cap) (next : (s 6).val + 1 < cap)
    (room : front.length + rowBudget names < cap) :
    let t := emitNextCut.run (by omega : 0 < cap) input pos s
    Captured (front ++ putTerm (names.filter (kept s))) pos t ∧ (t 6).val = (s 6).val+1 ∧
      t 1 = s 1 ∧ t 2 = s 2 ∧ t 8 = s 8 := by
  let u := emitCutRow.run (by omega : 0 < cap) input pos s
  have grow : (putNat (names.filter (kept s)).length).length ≤ (putNat names.length).length := by
    have len := List.length_filter_le (kept s) names
    simp only [putNat, List.length_append, List.length_replicate, List.length_singleton]
    omega
  obtain ⟨capU, uf⟩ := emitCutRow_correct input pos hcap hp fits s pre post front names
    tape atNames count out widthFit namesFit (by unfold rowBudget at room; omega)
  have u₆ : u 6 = s 6 := uf 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have run : emitNextCut.run (by omega : 0 < cap) input pos s =
      Function.update u 6 ⟨(s 6).val+1,next⟩ := by
    change (Code.set (6 : Fin 12) (.arith .add (.reg 6) (.const 1))).run
      (by omega : 0 < cap) input pos u = _
    simp only [Code.run, Expr.eval, Arith.eval, u₆, Nat.mod_eq_of_lt (by omega : 1 < cap),
      Nat.mod_eq_of_lt next]
  simp only [run, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 12) ≠ 6),
    Function.update_of_ne (by decide : (2 : Fin 12) ≠ 6),
    Function.update_of_ne (by decide : (8 : Fin 12) ≠ 6)]
  exact ⟨by simpa only [Captured, Function.update_of_ne (by decide : (5 : Fin 12) ≠ 6),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 6)] using capU,
    True.intro, uf 1 (by decide) (by decide) (by decide) (by decide) (by decide),
    uf 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    uf 8 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem emitCuts_iterate {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 12 < cap) (hp : pos < cap) (fits : input.length < cap)
    (s : Fin 12 → Fin cap) (pre post front : List Bool) (names : List ℕ) (count : ℕ)
    (tape : input = Input.ofList (pre ++ literalFields names ++ post))
    (atNames : (s 8).val = pre.length) (nameCount : (s 2).val = names.length)
    (out : Captured front pos s) (widthFit : stride (s 1).val < cap)
    (namesFit : names.length < cap) (next : (s 6).val + count < cap)
    (room : front.length + count*rowBudget names < cap) :
    let t := (emitNextCut.run (by omega : 0 < cap) input pos)^[count] s
    Captured (front ++ (cutRows (s 1).val (s 6).val count names).flatMap putTerm) pos t := by
  induction count generalizing s front with
  | zero => simpa [cutRows] using out
  | succ count ih =>
    let u := emitNextCut.run (by omega : 0 < cap) input pos s
    have total : front.length + rowBudget names + count*rowBudget names < cap := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (count*rowBudget names),
        ← Nat.add_assoc] at room
      exact room
    obtain ⟨out', uBoundary, uWidth, uCount, uStart⟩ := emitNextCut_correct input pos hcap hp fits s
      pre post front names tape atNames nameCount out widthFit namesFit (by omega) (by omega)
    have u₆ : (u 6).val = (s 6).val+1 := uBoundary
    have firstLen := cut_row_budget names (kept s)
    have more : (front ++ putTerm (names.filter (kept s))).length +
        count*rowBudget names < cap := by rw [List.length_append]; omega
    have result := ih u (front ++ putTerm (names.filter (kept s)))
      (by rwa [show u 8 = s 8 from uStart]) (by rwa [show u 2 = s 2 from uCount]) out'
      (by rwa [show u 1 = s 1 from uWidth]) (by rw [u₆]; omega) more
    simp only [Function.iterate_succ_apply, cutRows, List.range'_succ, List.map_cons, List.flatMap_cons]
    simpa only [cutRows, u₆, show u 1 = s 1 from uWidth, kept, cutNames, List.append_assoc] using result

def cutTableInput (width count : ℕ) (names : List ℕ) : Input :=
  Input.ofList (putNat width ++ putNat count ++ putList putNat names)

@[no_expose] def emitCutTable (first : ℕ) : Code 12 :=
  .seq (unary 0 1) (.seq (unary 0 4) (.seq (unary 0 2)
    (.seq (.set 8 (.reg 0)) (.seq (.set 6 (.const first))
      (.seq (.set 10 (.reg 4)) (.seq emitUnary (.repeat (.reg 4) emitNextCut)))))))

def cutTableSerializer (first : ℕ) : Transducer where
  lengthQuery := .counter ⟨11,3,.seq (emitCutTable first) (.set 0 (.reg 5))⟩
  bitQuery := .counter ⟨11,3,.seq (emitCutTable first) (.set 0 (.reg 7))⟩

private theorem emitCutTable_correct {cap : ℕ} (width first count : ℕ)
    (names : List ℕ) (pos : ℕ) (hcap : 12 < cap) (hp : pos < cap)
    (s : Fin 12 → Fin cap) (start : (s 0).val = 0) (out : Captured [] pos s)
    (fit : (cutTableInput width count names).length < cap)
    (wide : stride width < cap) (last : first+count < cap)
    (room : (putNat count).length + count*rowBudget names < cap) :
    Captured (putBank (cutRows width first count names)) pos
      ((emitCutTable first).run (by omega : 0 < cap) (cutTableInput width count names) pos s) := by
  let input := cutTableInput width count names
  let ok : 0 < cap := by omega
  let a := (unary (0 : Fin 12) 1).run ok input pos s
  let b := (unary (0 : Fin 12) 4).run ok input pos a
  let c := (unary (0 : Fin 12) 2).run ok input pos b
  let pre := putNat width ++ putNat count ++ putNat names.length
  let u := Function.update (Function.update (Function.update c 8 (c 0)) 6
    ⟨first, by omega⟩) 10 (c 4)
  have t₁ : input = Input.ofList ([] ++ putNat width ++ (putNat count ++ putList putNat names)) := by
    simp only [input, cutTableInput, List.nil_append, List.append_assoc]
  obtain ⟨ac, an, af⟩ := unary_correct input pos (by omega) s 0 1 (by decide)
    [] (putNat count ++ putList putNat names) width t₁ fit start
  have t₂ : input = Input.ofList (putNat width ++ putNat count ++ putList putNat names) := rfl
  obtain ⟨bc, bn, bf⟩ := unary_correct input pos (by omega) a 0 4 (by decide)
    (putNat width) (putList putNat names) count t₂ fit (by simpa only [List.length_nil,Nat.zero_add] using ac)
  have t₃ : input = Input.ofList ((putNat width ++ putNat count) ++ putNat names.length ++ literalFields names) := by
    simp only [input, cutTableInput, putList, literalFields, List.append_assoc]
  obtain ⟨cc, cn, cf⟩ := unary_correct input pos (by omega) b 0 2 (by decide)
    (putNat width ++ putNat count) (literalFields names) names.length t₃ fit
    (by simpa only [List.length_append] using bc)
  have u₁ : (u 1).val = width := by
    calc
      (u 1).val = (c 1).val := rfl
      _ = (b 1).val := congrArg Fin.val (cf 1 (by decide) (by decide))
      _ = (a 1).val := congrArg Fin.val (bf 1 (by decide) (by decide))
      _ = _ := an
  have u₂ : (u 2).val = names.length := cn
  have u₄ : (u 4).val = count := (congrArg Fin.val (cf 4 (by decide) (by decide))).trans bn
  have u₆ : (u 6).val = first := rfl
  have u₈ : (u 8).val = pre.length := by
    simpa only [pre, u, Function.update_of_ne (by decide : (8 : Fin 12) ≠ 10),
      Function.update_of_ne (by decide : (8 : Fin 12) ≠ 6), Function.update_self, List.length_append]
      using cc
  have u₁₀ : (u 10).val = count := u₄
  have keep (k : Fin 12) (hk : k = 5 ∨ k = 7) : u k = s k := by
    rcases hk with rfl | rfl
    · exact (cf 5 (by decide) (by decide)).trans ((bf 5 (by decide) (by decide)).trans
        (af 5 (by decide) (by decide)))
    · exact (cf 7 (by decide) (by decide)).trans ((bf 7 (by decide) (by decide)).trans
        (af 7 (by decide) (by decide)))
  have outU : Captured [] pos u := by
    simpa only [Captured, keep 5 (by decide), keep 7 (by decide)] using out
  let v := emitUnary.run ok input pos u
  obtain ⟨header, vf⟩ := emitUnary_correct input pos (by omega) hp u [] outU (by rw [u₁₀]; simp; omega)
  have headV : Captured (putNat count) pos v := by simpa only [u₁₀, List.nil_append] using header
  have vk (k : Fin 12) (h₅ : k ≠ 5) (h₇ : k ≠ 7) : v k = u k := vf k h₅ h₇
  have v₁ : (v 1).val = width := by rw [vk 1 (by decide) (by decide), u₁]
  have v₄ : (v 4).val = count := by rw [vk 4 (by decide) (by decide), u₄]
  have v₆ : (v 6).val = first := by rw [vk 6 (by decide) (by decide), u₆]
  have framed : input = Input.ofList (pre ++ literalFields names ++ []) := by
    simpa only [pre, List.append_nil] using t₃
  have namesFit : names.length < cap := by have h := (u 2).isLt; rwa [u₂] at h
  have final := emitCuts_iterate input pos hcap hp fit v pre [] (putNat count) names count
    framed (by rw [vk 8 (by decide) (by decide), u₈])
    (by rw [vk 2 (by decide) (by decide), u₂])
    headV (by rwa [v₁]) namesFit (by rwa [v₆]) room
  have run : (emitCutTable first).run ok input pos s = (emitNextCut.run ok input pos)^[count] v := by
    unfold emitCutTable
    simp only [Code.run, Expr.eval, Nat.mod_eq_of_lt (by omega : first < cap)]
    change (emitNextCut.run ok input pos)^[(v 4).val] v = _
    rw [v₄]
  change Captured _ pos ((emitCutTable first).run ok input pos s)
  rw [run]
  simpa only [v₁, v₆, putBank, putList, cutRows, List.length_map, List.length_range'] using final

private theorem cut_table_budget (width first count : ℕ) (names : List ℕ) :
    (putBank (cutRows width first count names)).length ≤ (putNat count).length + count*rowBudget names := by
  have rows : (cutRows width first count names).length = count := by simp [cutRows]
  have per : ∀ row ∈ cutRows width first count names, (putTerm row).length ≤ rowBudget names := by
    intro row member
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp member
    exact cut_row_budget names (numericCut width b)
  have sum : ((cutRows width first count names).flatMap putTerm).length ≤
      (cutRows width first count names).length*rowBudget names := by
    let cuts := cutRows width first count names
    change (cuts.flatMap putTerm).length ≤ cuts.length*rowBudget names
    change ∀ row ∈ cuts, (putTerm row).length ≤ rowBudget names at per
    revert per
    induction cuts with
    | nil => simp
    | cons a as ih =>
      intro per
      simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.add_comm] using Nat.add_le_add (per a (by simp)) (ih (fun b hb => per b (by simp [hb])))
  simpa only [putBank, putList, List.length_append, rows] using Nat.add_le_add_left sum (putNat count).length

theorem cutTableSerializer_output (width first count : ℕ) (names : List ℕ) (small : first ≤ 1) :
    (cutTableSerializer first).output (cutTableInput width count names) =
      Input.ofList (putBank (cutRows width first count names)) := by
  let input := cutTableInput width count names
  let out := Input.ofList (putBank (cutRows width first count names))
  let L := input.length
  let cap := (L+2)^4
  have repr : L = width+1+(count+1) + rowBudget names := by
    simp only [L, input, cutTableInput, Input.ofList, putList, rowBudget, literalFields, putNat,
      List.length_append, List.length_replicate, List.length_singleton]
  have l₃ : 3 ≤ L := by
    have h : 1 ≤ rowBudget names := by simp [rowBudget, putNat]; omega
    omega
  have wide : 12*L+1 < cap := by
    have cub : (L+2)^3 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
    have sq : 25 ≤ (L+2)^2 := (by decide : 25 ≤ 5^2).trans (Nat.pow_le_pow_left (by omega) 2)
    have mult : 25*(L+2) ≤ (L+2)^3 := by
      rw [show 3 = 2+1 by decide, Nat.pow_succ]
      exact Nat.mul_le_mul_right _ sq
    omega
  have wt : stride width < cap := by
    change 12*width+1 < cap
    omega
  have room : (putNat count).length + count*rowBudget names < cap := by
    have mul : count*rowBudget names ≤ L*L := Nat.mul_le_mul (by omega) (by omega)
    have quad : (L+2)^2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
    have strict : L+1 + L*L < (L+2)^2 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add]
      omega
    simp only [putNat, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hcap : 12 < cap := by omega
  have outFit : out.length < cap := (cut_table_budget width first count names).trans_lt room
  let ok : 0 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,ok⟩
  have value (pos : ℕ) (hp : pos < cap) := emitCutTable_correct width first count names pos
    hcap hp s rfl (by simp [Captured,s]) (by change L < cap; omega) wt (by omega) room
  have len : ((cutTableSerializer first).output input).length = out.length := by
    let t := (emitCutTable first).run ok input 0 s
    change (Function.update t 0 (t 5) 0).val = _
    rw [Function.update_self]
    exact (value 0 ok).1
  apply Input.eq_of_read len
  intro pos
  by_cases here : pos < out.length
  · have inOutput : pos < ((cutTableSerializer first).output input).length := by rwa [len]
    have bit := (value pos (here.trans outFit)).2 here
    simp only [Input.read, dite_eq_left inOutput]
    change (((emitCutTable first).run ok input pos s) 7).val.testBit 0 = out.read pos
    rw [bit]
    cases out.read pos <;> rfl
  · have outOfOutput : ¬ pos < ((cutTableSerializer first).output input).length := by
      simpa only [len] using here
    simp only [Input.read, dite_eq_right here, dite_eq_right outOfOutput]

theorem cutTableSerializer_workspace (first : ℕ) :
    ∃ c : ℕ, ∀ size, (cutTableSerializer first).workspaceBits size ≤ c * Nat.clog 2 (size+2) :=
  ⟨_, (cutTableSerializer first).workspaceBits_le⟩

end DepthReduction.Uniform.SerializedSeedCutEmit
