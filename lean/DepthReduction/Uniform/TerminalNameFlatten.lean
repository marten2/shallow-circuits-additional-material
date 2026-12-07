module

public import DepthReduction.Uniform.TerminalNameRank
public import DepthReduction.Uniform.CounterEmission

/-! # Bounded flattening of named bank records

Read the list of banks, each bank's list of monomials, and each
monomial's unary names. A first scan obtains the total number of
names from the monomial headers. The emission pass writes this count
and copies just the literal fields, preserving every occurrence and
its order. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNameFlatten

open CircuitCode SerializedScan CounterEmission TerminalNameRank

abbrev NamedBanks := List (List (List ℕ))

def putTerm : List ℕ → List Bool := putList putNat

def putBank : List (List ℕ) → List Bool := putList putTerm

def nestedNameTape (banks : NamedBanks) : Input :=
  Input.ofList (putList putBank banks)

def flatNames (banks : NamedBanks) : List ℕ :=
  banks.flatMap List.flatten

def literalFields (names : List ℕ) : List Bool := names.flatMap putNat

private theorem fields_append (a b : List ℕ) :
    literalFields (a++b) = literalFields a ++ literalFields b := List.flatMap_append

private theorem name_bound (names : List ℕ) : names.length ≤ (literalFields names).length := by
  induction names with
  | nil => simp [literalFields]
  | cons a names ih =>
    simp only [literalFields, List.flatMap_cons, List.length_append, List.length_cons, putNat,
      List.length_replicate] at *
    omega

theorem term_payload_bound (term : List ℕ) : (literalFields term).length ≤ (putTerm term).length := by
  simp [literalFields, putTerm, putList]

private theorem record_payload_bound {α : Type} (record : α → List Bool) (content : α → List ℕ)
    (localBound : ∀ a, (literalFields (content a)).length ≤ (record a).length) (rows : List α) :
    (literalFields (rows.flatMap content)).length ≤ (rows.flatMap record).length := by
  induction rows with
  | nil => simp [literalFields]
  | cons a as ih =>
    simp only [List.flatMap_cons, fields_append, List.length_append]
    exact Nat.add_le_add (localBound a) ih

theorem bank_payload_bound (bank : List (List ℕ)) :
    (literalFields bank.flatten).length ≤ (putBank bank).length := by
  have h := record_payload_bound putTerm id term_payload_bound bank
  rw [List.flatMap_id] at h
  exact h.trans (by simp [putBank, putList])

theorem nested_payload_bound (banks : NamedBanks) :
    (literalFields (flatNames banks)).length ≤ (nestedNameTape banks).length := by
  have h := record_payload_bound putBank List.flatten bank_payload_bound banks
  exact h.trans (by simp [nestedNameTape, Input.ofList, putList])

/-- Both scans use the same literal order. In the counting scan the
ghost prefix measures occurrences, and in the copying scan it measures
the actual serialized output already traversed. -/
def Accumulated {cap : ℕ} (copy : Bool) (front : List Bool) (pos : ℕ) (names : List ℕ)
    (s : Fin 12 → Fin cap) : Prop :=
  if copy then Captured (front ++ literalFields names) pos s else (s 10).val = names.length

private theorem accumulate_congr {cap : ℕ} (copy : Bool) (front : List Bool) (pos : ℕ)
    (names : List ℕ) (s t : Fin 12 → Fin cap)
    (out : t 5 = s 5) (bit : t 7 = s 7) (count : t 10 = s 10) :
    Accumulated copy front pos names s → Accumulated copy front pos names t := by
  cases copy <;> simp [Accumulated, Captured, out, bit, count]

/-- Body contracts distinguish a ghost record payload from its header
bytes, and retain whichever enclosing loop counters are live. -/
def ScansRecord {α : Type} {cap : ℕ} (copy : Bool) (input : Input) (pos : ℕ) (hp : 0 < cap)
    (body : Code 12) (record : α → List Bool) (content : α → List ℕ)
    (keep : Fin 12 → Prop) (front : List Bool) : Prop :=
  ∀ (a : α) (pre post : List Bool) (prior : List ℕ) (s : Fin 12 → Fin cap),
    input = Input.ofList (pre ++ record a ++ post) →
    (s 0).val = pre.length → Accumulated copy front pos prior s →
    front.length + (literalFields prior).length + (record a).length < cap →
    let t := body.run hp input pos s
    (t 0).val = pre.length + (record a).length ∧
      Accumulated copy front pos (prior ++ content a) t ∧
      ∀ j, keep j → t j = s j

private theorem scansRepeat {α : Type} {cap : ℕ} (copy : Bool) (input : Input) (pos : ℕ)
    (hp : 0 < cap) (body : Code 12) (record : α → List Bool) (content : α → List ℕ)
    (keep : Fin 12 → Prop) (front : List Bool)
    (bodyOK : ScansRecord copy input pos hp body record content keep front)
    (bound : ∀ a, (literalFields (content a)).length ≤ (record a).length)
    (rows : List α) (pre post : List Bool) (prior : List ℕ) (s : Fin 12 → Fin cap)
    (tape : input = Input.ofList (pre ++ rows.flatMap record ++ post))
    (cursor : (s 0).val = pre.length) (out : Accumulated copy front pos prior s)
    (room : front.length + (literalFields prior).length + (rows.flatMap record).length < cap) :
    let t := (body.run hp input pos)^[rows.length] s
    (t 0).val = pre.length + (rows.flatMap record).length ∧
      Accumulated copy front pos (prior ++ rows.flatMap content) t ∧
      ∀ j, keep j → t j = s j := by
  induction rows generalizing pre prior s with
  | nil => simp [cursor, out]
  | cons a rows ih =>
    let u := body.run hp input pos s
    have head : input = Input.ofList (pre ++ record a ++ (rows.flatMap record ++ post)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have tail : input = Input.ofList ((pre ++ record a) ++ rows.flatMap record ++ post) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have charge := bound a
    simp only [List.flatMap_cons, List.length_append] at room
    obtain ⟨uc, uout, uf⟩ := bodyOK a pre (rows.flatMap record ++ post) prior s
      head cursor out (by omega)
    obtain ⟨tc, tout, tf⟩ := ih (pre ++ record a) (prior ++ content a) u
      tail (by simpa only [List.length_append] using uc) uout
      (by simp only [fields_append, List.length_append]; omega)
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    exact ⟨by simpa only [List.length_append, Nat.add_assoc] using tc,
      by simpa only [List.append_assoc] using tout,
      fun j hj => (tf j hj).trans (uf j hj)⟩

/-- A list header chooses a bounded iteration count. -/
def scanList (counter : Fin 12) (body : Code 12) : Code 12 :=
  .seq (unary 0 counter) (.repeat (.reg counter) body)

private theorem scansList {α : Type} {cap : ℕ} (copy : Bool) (input : Input) (pos : ℕ)
    (hc : 1 < cap) (fits : input.length < cap) (counter : Fin 12)
    (c₀ : counter ≠ 0) (c₅ : counter ≠ 5) (c₇ : counter ≠ 7) (c₁₀ : counter ≠ 10)
    (body : Code 12) (record : α → List Bool) (content : α → List ℕ)
    (keep : Fin 12 → Prop) (keepZero : ¬ keep 0) (keepCounter : ¬ keep counter)
    (front : List Bool)
    (bodyOK : ScansRecord copy input pos (by omega : 0 < cap) body record content keep front)
    (bound : ∀ a, (literalFields (content a)).length ≤ (record a).length) :
    ScansRecord copy input pos (by omega : 0 < cap) (scanList counter body)
      (putList record) (List.flatMap content) keep front := by
  intro rows pre post prior s tape cursor out room
  let hp : 0 < cap := by omega
  let u := (unary (0 : Fin 12) counter).run hp input pos s
  have head : input = Input.ofList (pre ++ putNat rows.length ++ (rows.flatMap record ++ post)) := by
    simpa only [putList, List.append_assoc] using tape
  have tail : input = Input.ofList ((pre ++ putNat rows.length) ++ rows.flatMap record ++ post) := by
    simpa only [putList, List.append_assoc] using tape
  obtain ⟨uc, un, uf⟩ := unary_correct input pos hc s 0 counter c₀.symm pre
    (rows.flatMap record ++ post) rows.length head fits cursor
  have u₅ : u 5 = s 5 := uf 5 (by decide) c₅.symm
  have u₇ : u 7 = s 7 := uf 7 (by decide) c₇.symm
  have u₁₀ : u 10 = s 10 := uf 10 (by decide) c₁₀.symm
  have uout := accumulate_congr copy front pos prior s u u₅ u₇ u₁₀ out
  obtain ⟨tc, tout, tf⟩ := scansRepeat copy input pos hp body record content keep front bodyOK bound
    rows (pre ++ putNat rows.length) post prior u tail (by simpa only [List.length_append] using uc) uout
    (by simp only [putList, List.length_append] at room; omega)
  change let t := (body.run hp input pos)^[(u counter).val] u
    (t 0).val = pre.length + (putList record rows).length ∧
      Accumulated copy front pos (prior ++ rows.flatMap content) t ∧ ∀ j, keep j → t j = s j
  rw [show (u counter).val = rows.length from un]
  exact ⟨by simpa only [putList, List.length_append, Nat.add_assoc] using tc, tout,
    fun j hj => (tf j hj).trans (uf j (fun h => keepZero (h ▸ hj)) (fun h => keepCounter (h ▸ hj)))⟩

/-- Read a term length, save the start of its literal fields, and
advance through precisely those fields. -/
def walkTerm : Code 12 :=
  .seq (unary 0 3) (.seq (.set 8 (.reg 0)) (.repeat (.reg 3) (unary 0 4)))

private theorem walkTerm_run {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (s : Fin 12 → Fin cap) (pre post : List Bool) (term : List ℕ)
    (tape : input = Input.ofList (pre ++ putTerm term ++ post))
    (fits : input.length < cap) (start : (s 0).val = pre.length) :
    let t := walkTerm.run (by omega : 0 < cap) input pos s
    (t 8).val = (pre ++ putNat term.length).length ∧
    (t 0).val = (pre ++ putNat term.length).length + (literalFields term).length ∧
    (t 3).val = term.length ∧
      ∀ k, k ≠ 0 → k ≠ 3 → k ≠ 4 → k ≠ 8 → t k = s k := by
  let hp : 0 < cap := by omega
  let u := (unary (0 : Fin 12) 3).run hp input pos s
  let v := Function.update u 8 (u 0)
  have head : input = Input.ofList (pre ++ putNat term.length ++ (term.flatMap putNat ++ post)) := by
    simpa only [putTerm, putList, List.append_assoc] using tape
  have tail : input = Input.ofList ((pre ++ putNat term.length) ++ term.flatMap putNat ++ post) := by
    simpa only [putTerm, putList, List.append_assoc] using tape
  obtain ⟨uc, un, uf⟩ := unary_correct input pos hc s 0 3 (by decide) pre
    (term.flatMap putNat ++ post) term.length head fits start
  have vc : (v 0).val = (pre ++ putNat term.length).length := by
    simpa only [v, Function.update_of_ne (by decide : (0 : Fin 12) ≠ 8), List.length_append] using uc
  have vn : (v 3).val = term.length := by
    simpa only [v, Function.update_of_ne (by decide : (3 : Fin 12) ≠ 8)] using un
  have v₈ : (v 8).val = (pre ++ putNat term.length).length := by
    simpa only [v, Function.update_self, List.length_append] using uc
  obtain ⟨tc, tf⟩ := repeat_correct input pos hp (unary 0 4) 0
    (fun k => k ≠ 0 ∧ k ≠ 4) putNat (fun a p q state h cur => by
      obtain ⟨done, _, frame⟩ := unary_correct input pos hc state 0 4 (by decide) p q a h fits cur
      exact ⟨done, fun _ hk => frame _ hk.1 hk.2⟩)
    term (pre ++ putNat term.length) post v tail vc
  change let t := ((unary (0 : Fin 12) 4).run hp input pos)^[(v 3).val] v
    (t 8).val = (pre ++ putNat term.length).length ∧
    (t 0).val = (pre ++ putNat term.length).length + (literalFields term).length ∧
    (t 3).val = term.length ∧
      ∀ k, k ≠ 0 → k ≠ 3 → k ≠ 4 → k ≠ 8 → t k = s k
  rw [vn]
  exact ⟨by rw [tf 8 (by decide)]; exact v₈, tc,
    by rw [tf 3 (by decide)]; exact vn,
    fun k k₀ k₃ k₄ k₈ => (tf k ⟨k₀, k₄⟩).trans
      ((Function.update_of_ne k₈ ..).trans (uf k k₀ k₃))⟩

/-- Counting and copying both traverse the term's exact grammar. -/
def processTerm (copy : Bool) : Code 12 :=
  .seq walkTerm (if copy then emitRaw else .set 10 (.arith .add (.reg 10) (.reg 3)))

private theorem processTerm_run {cap : ℕ} (copy : Bool) (input : Input) (pos : ℕ)
    (hc : 1 < cap) (posFit : pos < cap) (fits : input.length < cap) (front : List Bool) :
    ScansRecord copy input pos (by omega : 0 < cap) (processTerm copy)
      putTerm id (fun j => j = 1 ∨ j = 2) front := by
  intro term pre post prior s tape cursor out room
  let hp : 0 < cap := by omega
  let u := walkTerm.run hp input pos s
  obtain ⟨u₈, uc, u₃, uf⟩ := walkTerm_run input pos hc s pre post term tape fits cursor
  have u₅ : u 5 = s 5 := uf _ (by decide) (by decide) (by decide) (by decide)
  have u₇ : u 7 = s 7 := uf _ (by decide) (by decide) (by decide) (by decide)
  have u₁₀ : u 10 = s 10 := uf _ (by decide) (by decide) (by decide) (by decide)
  have keep (k : Fin 12) (hk : k = 1 ∨ k = 2) : u k = s k := by
    rcases hk with rfl | rfl <;> exact uf _ (by decide) (by decide) (by decide) (by decide)
  have ur : (u 0).val = pre.length + (putTerm term).length := by
    simp only [putTerm, putList, literalFields, List.length_append, Nat.add_assoc] at uc ⊢
    exact uc
  have uout := accumulate_congr copy front pos prior s u u₅ u₇ u₁₀ out
  have charge := term_payload_bound term
  cases copy with
  | false =>
    simp only [Accumulated, Bool.false_eq_true, ite_false] at uout
    have sumFit : (u 10).val + (u 3).val < cap := by
      rw [uout, show (u 3).val = term.length from u₃]
      have p := name_bound prior
      have t := name_bound term
      omega
    have sum : (Code.set 10 (.arith .add (.reg 10) (.reg 3))).run hp input pos u =
        Function.update u 10 ⟨(u 10).val + (u 3).val, sumFit⟩ := by
      simp [Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt sumFit]
    change let t := (Code.set 10 (.arith .add (.reg 10) (.reg 3))).run hp input pos u
      (t 0).val = pre.length + (putTerm term).length ∧
      Accumulated false front pos (prior ++ term) t ∧ ∀ j, j = 1 ∨ j = 2 → t j = s j
    rw [sum]
    simp only [Function.update_of_ne (by decide : (0 : Fin 12) ≠ 10), Accumulated,
      Bool.false_eq_true, ite_false, Function.update_self, List.length_append, ur, uout,
      show (u 3).val = term.length from u₃, true_and]
    intro k hk
    rcases hk with rfl | rfl
    · exact (Function.update_of_ne (by decide : (1 : Fin 12) ≠ 10) ..).trans (keep 1 (Or.inl rfl))
    · exact (Function.update_of_ne (by decide : (2 : Fin 12) ≠ 10) ..).trans (keep 2 (Or.inr rfl))
  | true =>
    have split : input = Input.ofList ((pre ++ putNat term.length) ++ literalFields term ++ post) := by
      simpa only [putTerm, putList, literalFields, List.append_assoc] using tape
    have accumulated : Captured (front ++ literalFields prior) pos u := uout
    obtain ⟨capOut, frame⟩ := emitRaw_correct_on_append input pos hc posFit u
      (front ++ literalFields prior) (pre ++ putNat term.length) (literalFields term) post
      split accumulated u₈ uc (by simp only [List.length_append]; omega)
    change let t := emitRaw.run hp input pos u
      (t 0).val = pre.length + (putTerm term).length ∧
      Accumulated true front pos (prior ++ term) t ∧ ∀ j, j = 1 ∨ j = 2 → t j = s j
    refine ⟨?_, ?_, ?_⟩
    · rw [frame 0 (by decide) (by decide)]
      exact ur
    · simpa only [Accumulated, ite_true, fields_append, List.append_assoc] using capOut
    · intro k hk
      rcases hk with rfl | rfl
      · exact (frame _ (by decide) (by decide)).trans (keep _ (Or.inl rfl))
      · exact (frame _ (by decide) (by decide)).trans (keep _ (Or.inr rfl))

def processBank (copy : Bool) : Code 12 := scanList 2 (processTerm copy)
def processBanks (copy : Bool) : Code 12 := scanList 1 (processBank copy)

private theorem processBank_run {cap : ℕ} (copy : Bool) (input : Input) (pos : ℕ)
    (hc : 1 < cap) (posFit : pos < cap) (fits : input.length < cap) (front : List Bool) :
    ScansRecord copy input pos (by omega : 0 < cap) (processBank copy)
      putBank List.flatten (· = 1) front := by
  have term : ScansRecord copy input pos (by omega : 0 < cap) (processTerm copy)
      putTerm id (· = 1) front := by
    intro a p q prev s tape cur out room
    obtain ⟨h₁, h₂, h₃⟩ := processTerm_run copy input pos hc posFit fits front
      a p q prev s tape cur out room
    exact ⟨h₁, h₂, fun k hk => h₃ k (Or.inl hk)⟩
  have h : (List.flatMap id : List (List ℕ) → List ℕ) = List.flatten := funext (fun _ => List.flatMap_id)
  change ScansRecord copy input pos _ (scanList 2 (processTerm copy))
      (putList putTerm) List.flatten (· = 1) front
  rw [← h]
  exact scansList copy input pos hc fits 2 (by decide) (by decide)
    (by decide) (by decide) (processTerm copy) putTerm id (· = 1) (by decide) (by decide)
    front term term_payload_bound

private theorem processBanks_run {cap : ℕ} (copy : Bool) (banks : NamedBanks) (pos : ℕ)
    (hc : 1 < cap) (posFit : pos < cap) (s : Fin 12 → Fin cap)
    (fits : (nestedNameTape banks).length < cap) (front : List Bool) (start : (s 0).val = 0)
    (out : Accumulated copy front pos [] s)
    (room : front.length + (nestedNameTape banks).length < cap) :
    Accumulated copy front pos (flatNames banks)
      ((processBanks copy).run (by omega : 0 < cap) (nestedNameTape banks) pos s) := by
  let input := nestedNameTape banks
  have bank : ScansRecord copy input pos (by omega : 0 < cap) (processBank copy)
      putBank List.flatten (fun _ => False) front := by
    intro a p q prev s tape cur out room
    obtain ⟨h₁, h₂, _⟩ := processBank_run copy input pos hc posFit fits front
      a p q prev s tape cur out room
    exact ⟨h₁, h₂, fun _ h => False.elim h⟩
  have scanner := scansList copy input pos hc fits 1 (by decide) (by decide) (by decide)
    (by decide) (processBank copy) putBank List.flatten (fun _ => False)
    (by decide) (by decide) front bank bank_payload_bound
  have tape : input = Input.ofList ([] ++ putList putBank banks ++ []) := by
    simp [input, nestedNameTape]
  have mem := scanner banks [] [] [] s tape start out (by simpa [literalFields, input, nestedNameTape, Input.ofList] using room)
  exact mem.2.1

/-- Count all name fields, emit their single flat header, rewind, and
copy each term's literal-field span. -/
def flattenCode : Code 12 :=
  .seq (processBanks false) (.seq (.set 5 (.const 0))
    (.seq emitUnary (.seq (.set 0 (.const 0)) (processBanks true))))

def flattenNameTape : Transducer where
  lengthQuery := .counter ⟨11, 2, .seq flattenCode (.set 0 (.reg 5))⟩
  bitQuery := .counter ⟨11, 2, .seq flattenCode (.set 0 (.reg 7))⟩

private theorem flattenCode_run {cap : ℕ} (banks : NamedBanks) (pos : ℕ) (hc : 1 < cap)
    (posFit : pos < cap) (fits : (nestedNameTape banks).length < cap)
    (bound : (putNat (flatNames banks).length).length + (nestedNameTape banks).length < cap) :
    let hp : 0 < cap := by omega
    let t := flattenCode.run hp (nestedNameTape banks) pos (fun _ => ⟨0,hp⟩)
    Captured (putList putNat (flatNames banks)) pos t := by
  let hp : 0 < cap := by omega
  let input := nestedNameTape banks
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (processBanks false).run hp input pos s
  have count := processBanks_run false banks pos hc posFit s fits [] rfl (by simp [Accumulated, s])
    (by simpa only [List.length_nil, Nat.zero_add] using fits)
  have terms : (u 10).val = (flatNames banks).length := count
  let v := Function.update u 5 ⟨0, hp⟩
  have vcap : Captured [] pos v := by simp [Captured, v]
  have v₁₀ : (v 10).val = (flatNames banks).length := by
    rw [show v 10 = u 10 from Function.update_of_ne (by decide : (10 : Fin 12) ≠ 5) ..]
    exact terms
  let front := putNat (flatNames banks).length
  let w := emitUnary.run hp input pos v
  have room : ([] : List Bool).length + (putNat (v 10).val).length < cap := by
    simp only [v₁₀, List.length_nil, Nat.zero_add]
    omega
  obtain ⟨wc, _⟩ := emitUnary_correct input pos hc posFit v [] vcap room
  change Captured ([] ++ putNat (v 10).val) pos w at wc
  rw [List.nil_append, v₁₀] at wc
  let t := Function.update w 0 ⟨0, hp⟩
  have start : (t 0).val = 0 := by simp [t]
  have out : Accumulated true front pos [] t := by
    have left : t 5 = w 5 := Function.update_of_ne (by decide : (5 : Fin 12) ≠ 0) ..
    have bit : t 7 = w 7 := Function.update_of_ne (by decide : (7 : Fin 12) ≠ 0) ..
    simpa only [Accumulated, ite_true, literalFields, List.flatMap_nil, List.append_nil,
      Captured, left, bit] using wc
  have scan := processBanks_run true banks pos hc posFit t fits front start out bound
  change Captured (putList putNat (flatNames banks)) pos ((processBanks true).run hp input pos t)
  exact scan

/-- The virtual stream is the unary literal list accepted by the
repeat-scan rank and width queries. No supplied count or map occurs
on the input. -/
theorem flattenNameTape_run (banks : NamedBanks) :
    flattenNameTape.output (nestedNameTape banks) = nameTape (flatNames banks) := by
  let input := nestedNameTape banks
  let out := nameTape (flatNames banks)
  let cap := (input.length+2)^3
  have hc : 2 * (input.length+2) ≤ cap := by
    change 2 * (input.length+2) ≤ (input.length+2)^3
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (by have h := Nat.pow_le_pow_left (by omega : 2 ≤ input.length+2) 2; omega)
  have hcap : 1 < cap := by omega
  have hp : 0 < cap := by omega
  have fits : (nestedNameTape banks).length < cap := by change input.length < cap; omega
  have raw := nested_payload_bound banks
  have count := name_bound (flatNames banks)
  have headFit : (putNat (flatNames banks).length).length + (nestedNameTape banks).length < cap := by
    have h : (putNat (flatNames banks).length).length = (flatNames banks).length+1 := by
      simp [putNat]
    rw [h]
    change (flatNames banks).length+1 + input.length < cap
    change (literalFields (flatNames banks)).length ≤ input.length at raw
    omega
  have tapeFit : out.length < cap := by
    change (putList putNat (flatNames banks)).length < cap
    simp only [putList, List.length_append]
    change (putNat (flatNames banks).length).length + (literalFields (flatNames banks)).length < cap
    exact (Nat.add_le_add_left raw _).trans_lt headFit
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  have run (pos : ℕ) (h : pos < cap) :
      Captured (putList putNat (flatNames banks)) pos (flattenCode.run hp input pos s) :=
    flattenCode_run banks pos hcap h fits headFit
  have len : (flattenNameTape.output input).length = out.length := by
    let v := flattenCode.run hp input 0 s
    change (Function.update v 0 (v 5) 0).val = _
    rw [Function.update_self]
    exact (run 0 hp).1
  apply Input.eq_of_read len
  intro pos
  by_cases inside : pos < out.length
  · have hv : pos < (flattenNameTape.output input).length := by rwa [len]
    have bit := (run pos (inside.trans tapeFit)).2 inside
    simp only [Input.read, dite_eq_left hv]
    let v := flattenCode.run hp input pos s
    change (Function.update v 0 (v 7) 0).val.testBit 0 = out.read pos
    rw [Function.update_self]
    change (v 7).val = (out.read pos).toNat at bit
    rw [bit]
    cases out.read pos <;> rfl
  · have hv : ¬ pos < (flattenNameTape.output input).length := by rwa [len]
    simp only [Input.read, dite_eq_right hv, dite_eq_right inside]

theorem flattenNameTape_workspace :
    ∃ C : ℕ, ∀ size, flattenNameTape.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, flattenNameTape.workspaceBits_le⟩

/-- Query the compact ID of any raw occurrence without materializing
the flattened name list. -/
def nestedNameRankQuery : Query :=
  .pullback nameRankQuery flattenNameTape.lengthQuery flattenNameTape.bitQuery

def nestedNameCountQuery : Query :=
  .pullback nameCountQuery flattenNameTape.lengthQuery flattenNameTape.bitQuery

theorem nestedNameRankQuery_eval (banks : NamedBanks) (i : Fin (flatNames banks).length) :
    nestedNameRankQuery.eval (nestedNameTape banks) i.val =
      (flatNames banks).dedup.idxOf ((flatNames banks).get i) := by
  change nameRankQuery.eval (flattenNameTape.output (nestedNameTape banks)) i.val = _
  rw [flattenNameTape_run, nameRankQuery_eval]

theorem nestedNameCountQuery_eval (banks : NamedBanks) :
    nestedNameCountQuery.eval (nestedNameTape banks) 0 = (flatNames banks).dedup.length := by
  change nameCountQuery.eval (flattenNameTape.output (nestedNameTape banks)) 0 = _
  rw [flattenNameTape_run, nameCountQuery_eval]

theorem nestedNameRankQuery_workspace :
    ∃ C : ℕ, ∀ size, nestedNameRankQuery.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, nestedNameRankQuery.workspaceBits_le⟩

theorem nestedNameCountQuery_workspace :
    ∃ C : ℕ, ∀ size, nestedNameCountQuery.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, nestedNameCountQuery.workspaceBits_le⟩

/-- Encode the actual named banks, before restriction to their finite
support and before replacement of names by compact wire ordinals. -/
def activeBanksTape (c : ActiveChain) (code : c.Name → ℕ) : Input :=
  nestedNameTape (c.banks.map (List.map (List.map code)))

private theorem flatNames_map {α : Type} (xs : List (List (List α))) (f : α → ℕ) :
    flatNames (xs.map (List.map (List.map f))) = (xs.flatMap List.flatten).map f := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    simp only [List.map_cons, flatNames, List.flatMap_cons, List.map_append, List.map_flatten]
    rw [← ih]
    rfl

theorem flattenNameTape_active (c : ActiveChain) (code : c.Name → ℕ) :
    flattenNameTape.output (activeBanksTape c code) = activeNameTape c code := by
  rw [activeBanksTape, flattenNameTape_run, flatNames_map, activeNameTape]

theorem nestedNameRankQuery_active (c : ActiveChain) (code : c.Name → ℕ)
    (inj : Function.Injective code)
    (i : Fin (c.banks.flatMap List.flatten).length) (a : c.Register)
    (literal : (c.banks.flatMap List.flatten).get i = a.val) :
    nestedNameRankQuery.eval (activeBanksTape c code) i.val = (TerminalInput.activeDepthLayout c a).val := by
  change nameRankQuery.eval (flattenNameTape.output (activeBanksTape c code)) i.val = _
  rw [flattenNameTape_active, nameRankQuery_active c code inj i a literal]

theorem nestedNameCountQuery_active (c : ActiveChain) (code : c.Name → ℕ)
    (inj : Function.Injective code) :
    nestedNameCountQuery.eval (activeBanksTape c code) 0 = (TerminalInput.activeNames c).length := by
  change nameCountQuery.eval (flattenNameTape.output (activeBanksTape c code)) 0 = _
  rw [flattenNameTape_active, nameCountQuery_active c code inj]

end DepthReduction.Uniform.TerminalNameFlatten
