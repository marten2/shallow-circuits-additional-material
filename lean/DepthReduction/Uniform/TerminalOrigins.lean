module

public import DepthReduction.Uniform.TerminalRouting

/-! # Origin numbering for native terminal monomials

Postorder names follow the actual binary and three-root monomial
layouts. The origin at a leaf is its copied literal, and an internal
or constant-sign scratch wire has no source. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrigins

open Circuit NativeBank TerminalSource

variable {α β : Type}

/-- Number a concatenation by the usual sum of ordinal blocks. -/
def concatNumbering (l r : List α) : Fin l.length ⊕ Fin r.length ≃ Fin (l++r).length :=
  finSumFinEquiv.trans (finCongr (List.length_append (as := l) (bs := r)).symm)

@[simp] theorem concatNumbering_get_left (l r : List α) (i : Fin l.length) :
    (l++r).get (concatNumbering l r (.inl i)) = l.get i := by
  change (l++r)[i.val]'(by simp; omega) = l[i.val]
  exact List.getElem_append_left i.isLt

@[simp] theorem concatNumbering_get_right (l r : List α) (i : Fin r.length) :
    (l++r).get (concatNumbering l r (.inr i)) = r.get i := by
  change (l++r)[l.length+i.val]'(by simp) = r[i.val]
  simp only [List.getElem_append_right (by omega : l.length ≤ l.length+i.val),
    Nat.add_sub_cancel_left]

/-- Private wire origins in left-to-right postorder. -/
def treeSlots : AndTree α → List (Option α)
  | .leaf a => [some a]
  | .node l r => (treeSlots l ++ treeSlots r) ++ [none]

def treeNumbering : (t : AndTree α) → t.Wires ≃ Fin (treeSlots t).length
  | .leaf _ => finOneEquiv.symm
  | .node l r =>
    let children := (Equiv.sumCongr (treeNumbering l) (treeNumbering r)).trans
      (concatNumbering (treeSlots l) (treeSlots r))
    (Equiv.sumCongr children finOneEquiv.symm).trans (concatNumbering _ [none])

theorem treeNumbering_origin (t : AndTree α) (i : t.Wires) :
    (treeSlots t).get (treeNumbering t i) = t.origin i := by
  induction t with
  | leaf a => rfl
  | node l r hl hr =>
    rcases i with (i|i)|⟨⟩
    · change ((treeSlots l ++ treeSlots r) ++ [none]).get
        (concatNumbering _ _ (.inl (concatNumbering _ _ (.inl (treeNumbering l i))))) = l.origin i
      rw [concatNumbering_get_left, concatNumbering_get_left, hl]
    · change ((treeSlots l ++ treeSlots r) ++ [none]).get
        (concatNumbering _ _ (.inl (concatNumbering _ _ (.inr (treeNumbering r i))))) = r.origin i
      rw [concatNumbering_get_left, concatNumbering_get_right, hr]
    · change ((treeSlots l ++ treeSlots r) ++ [none]).get
        (concatNumbering _ _ (.inr (finOneEquiv.symm ()))) = none
      rw [concatNumbering_get_right]
      rfl

def tripleSlots (s : AndTree.Triple α) : List (Option α) :=
  (treeSlots s.first ++ treeSlots s.second) ++ treeSlots s.third

def tripleNumbering (s : AndTree.Triple α) : s.Wires ≃ Fin (tripleSlots s).length :=
  let firstTwo := (Equiv.sumCongr (treeNumbering s.first) (treeNumbering s.second)).trans
    (concatNumbering (treeSlots s.first) (treeSlots s.second))
  (Equiv.sumCongr firstTwo (treeNumbering s.third)).trans (concatNumbering _ _)

theorem tripleNumbering_origin (s : AndTree.Triple α) (i : s.Wires) :
    (tripleSlots s).get (tripleNumbering s i) = s.origin i := by
  rcases i with (i|i)|i
  · change ((treeSlots s.first ++ treeSlots s.second) ++ treeSlots s.third).get
      (concatNumbering _ _ (.inl (concatNumbering _ _ (.inl (treeNumbering s.first i))))) =
        s.first.origin i
    rw [concatNumbering_get_left, concatNumbering_get_left, treeNumbering_origin]
  · change ((treeSlots s.first ++ treeSlots s.second) ++ treeSlots s.third).get
      (concatNumbering _ _ (.inl (concatNumbering _ _ (.inr (treeNumbering s.second i))))) =
        s.second.origin i
    rw [concatNumbering_get_left, concatNumbering_get_right, treeNumbering_origin]
  · change ((treeSlots s.first ++ treeSlots s.second) ++ treeSlots s.third).get (concatNumbering _ _ (.inr (treeNumbering s.third i))) =
      s.third.origin i
    rw [concatNumbering_get_right, treeNumbering_origin]

/-- A finite numbering whose ordered records agree with a native origin map. -/
structure OriginChart {W : Type} (origin : W → Option α) where
  slots : List (Option α)
  number : W ≃ Fin slots.length
  origin_eq : ∀ i, slots.get (number i) = origin i

def binaryChart (a : α) (t : List α) (h) :
    OriginChart (MonomialCircuit.binary a t h).origin :=
  ⟨treeSlots _, treeNumbering _, treeNumbering_origin _⟩

def tripleChart (a b c : α) (t : List α) (h₁ h₂) :
    OriginChart (MonomialCircuit.triple a b c t h₁ h₂).origin :=
  ⟨tripleSlots _, tripleNumbering _, tripleNumbering_origin _⟩

/-- Choose a chart along with the corresponding dependent circuit branch. -/
def chartDite {t : List α} (p : Prop) [dec : Decidable p]
    (a : p → MonomialCircuit t) (b : ¬p → MonomialCircuit t)
    (ac : ∀ h, OriginChart (a h).origin) (bc : ∀ h, OriginChart (b h).origin) :
    OriginChart (dite p a b).origin :=
  match dec with
  | .isTrue h => ac h
  | .isFalse h => bc h

theorem chartDite_slots {t : List α} (p : Prop) [dec : Decidable p]
    (a : p → MonomialCircuit t) (b : ¬p → MonomialCircuit t)
    (ac : ∀ h, OriginChart (a h).origin) (bc : ∀ h, OriginChart (b h).origin) :
    (chartDite p a b ac bc).slots = dite p (fun h => (ac h).slots) (fun h => (bc h).slots) := by
  cases dec <;> rfl

/-- The numbering follows each actual witness of `NativeBank.MonomialCircuit.ofList`. -/
def monomialChart : (term : List α) → OriginChart (localOrigin term)
  | [] => ⟨[none], finOneEquiv.symm, fun _ => rfl⟩
  | [a] => binaryChart a [] (.inl (by decide : 1 ≤ 8))
  | [a,b] => binaryChart a [b] (.inl (by decide : 2 ≤ 8))
  | [a,b,c] => tripleChart a b c [] (.inl rfl) (Nat.zero_le 9)
  | a :: b :: c :: d :: t =>
    chartDite (6 ≤ (d::t).length ∧ (d::t).length ≤ 9)
      (fun h => MonomialCircuit.triple a b c (d::t) (Or.inr h.1) h.2)
      (fun _ => MonomialCircuit.binary a (b::c::d::t) (by simp only [List.length_cons] at *; omega))
      (fun h => tripleChart a b c (d::t) (Or.inr h.1) h.2)
      (fun _ => binaryChart a (b::c::d::t) (by simp only [List.length_cons] at *; omega))

def monomialSlots (term : List α) : List (Option α) := (monomialChart term).slots

def monomialNumbering (term : List α) : NativeBank.Local term ≃ Fin (monomialSlots term).length :=
  (monomialChart term).number

theorem monomialNumbering_origin (term : List α) (i : NativeBank.Local term) :
    (monomialSlots term).get (monomialNumbering term i) = NativeBank.localOrigin term i :=
  (monomialChart term).origin_eq i

/-- The full bank concatenates the private wire blocks in bank order. -/
def bankSlots (bank : Bank.Poly α) : List (Option α) := bank.flatMap monomialSlots

def bankNumbering : (bank : Bank.Poly α) → NativeBank.Work bank ≃ Fin (bankSlots bank).length
  | [] => finZeroEquiv.symm
  | term :: bank =>
    (Equiv.sumCongr (monomialNumbering term) (bankNumbering bank)).trans
      (concatNumbering (monomialSlots term) (bankSlots bank))

theorem bankNumbering_origin (bank : Bank.Poly α) (i : NativeBank.Work bank) :
    (bankSlots bank).get (bankNumbering bank i) = NativeBank.origin bank i := by
  induction bank with
  | nil => cases i
  | cons term bank ih =>
    rcases i with i | i
    · change (monomialSlots term ++ bankSlots bank).get
        (concatNumbering _ _ (.inl (monomialNumbering term i))) = localOrigin term i
      rw [concatNumbering_get_left, monomialNumbering_origin]
    · change (monomialSlots term ++ bankSlots bank).get
        (concatNumbering _ _ (.inr (bankNumbering bank i))) = origin bank i
      rw [concatNumbering_get_right, ih]

/-- The ordinal type required by the terminal routing interface. -/
def routingNumbering (bank : Bank.Poly α) :
    NativeBank.Work bank ≃ Fin (Fintype.card (NativeBank.Work bank)) :=
  (bankNumbering bank).trans (finCongr (by simpa using (Fintype.card_congr (bankNumbering bank)).symm))

/-- On the canonical chart, the external scatter records are precisely
the numbered structural origins of the native bank. -/
theorem originRecords_bankNumbering {n : ℕ} (bank : Bank.Poly (Fin n)) :
    originRecords (fun j => NativeBank.origin bank ((bankNumbering bank).symm j)) =
      (bankSlots bank).map (fun o => o.elim 0 (fun a => a.val+1)) := by
  unfold originRecords
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < (bankSlots bank).length := by simpa using h₁
    let j : Fin (bankSlots bank).length := ⟨i, hi⟩
    have h := bankNumbering_origin bank ((bankNumbering bank).symm j)
    rw [Equiv.apply_symm_apply] at h
    simp only [List.getElem_ofFn, List.getElem_map]
    change (NativeBank.origin bank ((bankNumbering bank).symm j)).elim _ _ =
      ((bankSlots bank).get j).elim _ _
    rw [h]

def mapTree (f : α → β) : AndTree α → AndTree β
  | .leaf a => .leaf (f a)
  | .node l r => .node (mapTree f l) (mapTree f r)

theorem mapTree_insert (f : α → β) (a : α) (t : AndTree α) :
    mapTree f (t.insert a) = (mapTree f t).insert (f a) := by
  induction t with
  | leaf b => rfl
  | node l r hl hr => simp only [AndTree.insert, mapTree, hr]

theorem mapTree_ofList (f : α → β) (a : α) (t : List α) :
    mapTree f (AndTree.ofList a t) = AndTree.ofList (f a) (t.map f) := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => simp only [AndTree.ofList, mapTree_insert, ih, List.map_cons]

theorem treeSlots_mapTree (f : α → β) (t : AndTree α) :
    treeSlots (mapTree f t) = (treeSlots t).map (Option.map f) := by
  induction t with
  | leaf a => rfl
  | node l r hl hr => simp [mapTree, treeSlots, hl, hr]

theorem treeSlots_ofList_map (f : α → β) (a : α) (t : List α) :
    treeSlots (AndTree.ofList (f a) (t.map f)) =
      (treeSlots (AndTree.ofList a t)).map (Option.map f) := by
  rw [← mapTree_ofList, treeSlots_mapTree]

theorem tripleSlots_ofList_map (f : α → β) (a b c : α) (t : List α) :
    tripleSlots (AndTree.Triple.ofList (f a) (f b) (f c) (t.map f)) =
      (tripleSlots (AndTree.Triple.ofList a b c t)).map (Option.map f) := by
  simp only [tripleSlots, AndTree.Triple.ofList, List.length_map, ← List.map_take,
    ← List.map_drop, treeSlots_ofList_map, List.map_append]

theorem monomialSlots_map (f : α → β) (t : List α) :
    monomialSlots (t.map f) = (monomialSlots t).map (Option.map f) := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,t⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · exact tripleSlots_ofList_map f a b c []
  · change monomialSlots (f a :: f b :: f c :: f d :: t.map f) = _
    simp only [monomialSlots, monomialChart, chartDite_slots]
    by_cases h : 6 ≤ (d::t).length ∧ (d::t).length ≤ 9
    · have hm : 6 ≤ (f d :: t.map f).length ∧ (f d :: t.map f).length ≤ 9 := by
        simpa only [List.length_cons, List.length_map] using h
      simp only [dite_eq_left h, dite_eq_left hm, tripleChart]
      exact tripleSlots_ofList_map f a b c (d::t)
    · have hm : ¬ (6 ≤ (f d :: t.map f).length ∧ (f d :: t.map f).length ≤ 9) := by
        simpa only [List.length_cons, List.length_map] using h
      simp only [dite_eq_right h, dite_eq_right hm, binaryChart]
      exact treeSlots_ofList_map f a (b::c::d::t)

/-- The static shape records distinguish scratch from the actual literal ordinal. -/
def originTemplate (arity : ℕ) : List (Option (Fin arity)) :=
  monomialSlots (List.finRange arity)

theorem originTemplate_map (t : List α) :
    (originTemplate t.length).map (Option.map t.get) = monomialSlots t := by
  rw [originTemplate, ← monomialSlots_map]
  congr 1
  simp [List.finRange, List.map_ofFn, Function.comp_def]


section Query

open CircuitCode SerializedScan

/-- Dispatch to one of finitely many code fragments. The table is part of
the machine syntax and contains no input-derived tape. -/
def codeAt {r : ℕ} (index : Expr r) : List (Code r) → Code r
  | [] => .skip
  | c :: cs => .branch index (codeAt (.arith .sub index (.const 1)) cs) c

theorem codeAt_run {r cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin r → Fin cap) (index : Expr r) (programs : List (Code r)) (i : Fin programs.length)
    (idx : (index.eval (by omega : 0 < cap) input pos s).val = i.val) :
    (codeAt index programs).run (by omega : 0 < cap) input pos s =
      (programs.get i).run (by omega : 0 < cap) input pos s := by
  induction programs generalizing index with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => simp only [codeAt, Code.run, idx, ite_true, List.get]
    | succ i =>
      have hv : i < cap := by
        have h := (index.eval (by omega : 0 < cap) input pos s).isLt
        change (index.eval (by omega : 0 < cap) input pos s).val = i+1 at idx
        omega
      simp only [codeAt, Code.run, idx, Nat.succ_ne_zero, ite_false, List.get]
      apply ih (.arith .sub index (.const 1)) ⟨i, by simpa using hi⟩
      simp [Expr.eval, Arith.eval, Nat.mod_eq_of_lt hcap, idx, Nat.mod_eq_of_lt hv]

/-- A leaf reads its indicated literal via a fixed number of unary scans. -/
def readLiteral (i : ℕ) : Code 3 :=
  .seq (.repeat (.const i) (unary 0 2))
    (.seq (unary 0 2) (.set 0 (.arith .add (.reg 2) (.const 1))))

private theorem readLiteral_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 3 → Fin cap) (pre post : List Bool) (t : List ℕ) (i : Fin t.length)
    (tape : input = Input.ofList (pre ++ t.flatMap putNat ++ post))
    (fits : input.length < cap) (start : (s 0).val = pre.length) :
    ((readLiteral i.val).run (by omega : 0 < cap) input pos s 0).val = t.get i + 1 := by
  have ti := i.isLt
  have split : t.take i.val ++ t.get i :: t.drop (i.val + 1) = t := by
    change t.take i.val ++ t[i.val] :: t.drop (i.val + 1) = t
    rw [← List.drop_eq_getElem_cons ti, List.take_append_drop]
  have tape' : input = Input.ofList
      (pre ++ (t.take i.val).flatMap putNat ++ (putNat (t.get i) ++
        (t.drop (i.val+1)).flatMap putNat ++ post)) := by
    have hs := congrArg (List.flatMap putNat) split
    simp only [List.flatMap_append, List.flatMap_cons] at hs
    refine tape.trans ?_
    simpa only [List.append_assoc] using
      congrArg (fun fields => Input.ofList (pre ++ fields ++ post)) hs.symm
  obtain ⟨hcur, _⟩ := repeat_correct input pos (by omega : 0 < cap) (unary 0 2) 0
    (fun _ => False) putNat (fun a p q state h hs =>
      ⟨(unary_correct input pos hcap state 0 2 (by decide) p q a h fits hs).1,
        fun _ hk => False.elim hk⟩)
    (t.take i.val) pre (putNat (t.get i) ++ (t.drop (i.val+1)).flatMap putNat ++ post) s tape' start
  have hlen : (t.take i.val).length = i.val := by simp
  rw [hlen] at hcur
  have tape'' : input = Input.ofList
    ((pre ++ (t.take i.val).flatMap putNat) ++ putNat (t.get i) ++
      ((t.drop (i.val+1)).flatMap putNat ++ post)) := by
    simpa only [List.append_assoc] using tape'
  obtain ⟨_, hv, _⟩ := unary_correct input pos hcap
    ((Code.run (by omega : 0 < cap) input pos (unary (0 : Fin 3) 2))^[i.val] s)
    0 2 (by decide) (pre ++ (t.take i.val).flatMap putNat)
    ((t.drop (i.val+1)).flatMap putNat ++ post) (t.get i) tape'' fits (by simpa using hcur)
  have ip : i.val < cap := by
    have hp (xs : List ℕ) : xs.length ≤ (xs.flatMap putNat).length := by
      induction xs with
      | nil => simp
      | cons a as ih => simp only [List.length_cons, List.flatMap_cons, List.length_append, putNat]
                        simp only [List.length_replicate]
                        omega
    have h := hp (t.take i.val)
    rw [hlen] at h
    have ht : ((t.take i.val).flatMap putNat).length ≤ input.length := by
      rw [tape']
      simp [Input.ofList]
      omega
    omega
  have last : t.get i + 1 < cap := by
    have hfield : (putNat (t.get i)).length ≤ input.length := by
      rw [tape'']
      simp [Input.ofList]
      omega
    simpa [putNat] using hfield.trans_lt fits
  simp only [readLiteral, Code.run, Expr.eval, Arith.eval, Function.update_self,
    Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt ip]
  rw [hv, Nat.mod_eq_of_lt last]

/-- The arity determines a finite static dispatch table. A zero entry is
scratch. Every nonzero entry reads the corresponding input literal. -/
def slotCode (index : Expr 3) (d : ℕ) : Code 3 :=
  codeAt index ((originTemplate d).map
    (fun o => o.elim (.set 0 (.const 0)) (fun i => readLiteral i.val)))

/-- Read the term arity and select the static postorder template.
This code covers the arity bound of the terminal native compiler. -/
def termCode (index : Expr 3) : Code 3 :=
  .seq (unary 0 1) (codeAt (.reg 1) (List.ofFn fun i : Fin 13 => slotCode index i.val))

theorem termCode_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 3 → Fin cap) (pre post : List Bool) (t : List ℕ) (index : Expr 3) (j : ℕ)
    (arity : t.length ≤ 12) (slot : j < (monomialSlots t).length)
    (idx : ∀ state, (index.eval (by omega : 0 < cap) input pos state).val = j)
    (tape : input = Input.ofList (pre ++ putList putNat t ++ post))
    (fits : input.length < cap) (start : (s 0).val = pre.length) :
    (((termCode index).run (by omega : 0 < cap) input pos s) 0).val =
      ((monomialSlots t)[j]).elim 0 (· + 1) := by
  have head : input = Input.ofList (pre ++ putNat t.length ++ (t.flatMap putNat ++ post)) := by
    simpa only [putList, List.append_assoc] using tape
  let u := (unary (0 : Fin 3) 1).run (by omega : 0 < cap) input pos s
  obtain ⟨hcur, hu, _⟩ := unary_correct input pos hcap s 0 1 (by decide)
    pre (t.flatMap putNat ++ post) t.length head fits start
  have ht : t.length < (List.ofFn (fun i : Fin 13 => slotCode index i.val)).length := by
    simp; omega
  have table := codeAt_run input pos hcap u (.reg 1) _ ⟨t.length, ht⟩ hu
  have count : (monomialSlots t).length = (originTemplate t.length).length := by
    rw [← originTemplate_map t, List.length_map]
  have hp : j < ((originTemplate t.length).map
    (fun o => (o.elim (.set 0 (.const 0)) (fun i => readLiteral i.val) : Code 3))).length := by
    simpa only [List.length_map, ← count] using slot
  have unroll := codeAt_run input pos hcap u index _ ⟨j, hp⟩ (idx u)
  have suffix : input = Input.ofList ((pre ++ putNat t.length) ++ t.flatMap putNat ++ post) := by
    simpa only [List.append_assoc] using head
  change ((codeAt (.reg 1) _).run (by omega : 0 < cap) input pos u 0).val = _
  rw [table]
  simp only [List.get_eq_getElem, List.getElem_ofFn, slotCode]
  rw [unroll]
  have origin : (monomialSlots t)[j] =
      ((originTemplate t.length)[j]'(count ▸ slot)).map t.get := by
    have h := originTemplate_map t
    have hm : j < ((originTemplate t.length).map (Option.map t.get)).length := by rw [h]; exact slot
    exact (List.getElem_of_eq h hm).symm.trans (by simp)
  rw [origin]
  simp only [List.get_eq_getElem, List.getElem_map]
  cases opt : (originTemplate t.length)[j]'(count ▸ slot) with
  | none => simp [Code.run, Expr.eval]
  | some i =>
    simp only [Option.map_some, Option.elim_some]
    exact readLiteral_run input pos hcap u (pre ++ putNat t.length) post t i suffix fits
      (by simpa only [List.length_append] using hcur)

/-- The input contains just the literal identifiers, with the normal
length header. Origin labels are generated by the fixed code. -/
def termTape (t : List ℕ) : Input := Input.ofList (putList putNat t)

def termOriginQuery : Query := .counter ⟨2, 4, termCode .position⟩

theorem termOriginQuery_eval (t : List ℕ) (pos : ℕ) (arity : t.length ≤ 12)
    (slot : pos < (monomialSlots t).length) :
    termOriginQuery.eval (termTape t) pos = ((monomialSlots t)[pos]).elim 0 (· + 1) := by
  let m : CounterMachine := ⟨2, 4, termCode .position⟩
  let tape := termTape t
  have width : (monomialSlots t).length ≤ 2 * t.length + 1 := by
    have h := Fintype.card_congr (monomialNumbering t)
    simpa using h.symm.trans_le (MonomialCircuit.ofList t).width_le
  have minCap : 32 ≤ m.capacity tape.length := by
    exact Nat.pow_le_pow_left (by omega : 2 ≤ tape.length + 2) 5
  have fits : tape.length < m.capacity tape.length := by
    have h : tape.length + 2 ≤ m.capacity tape.length := by
      exact Nat.le_self_pow (by decide : 5 ≠ 0) _
    omega
  exact termCode_run tape pos (by omega) (fun _ => ⟨0, m.capacity_pos tape.length⟩)
    [] [] t .position pos arity slot (by intro; simp [Expr.eval, Nat.mod_eq_of_lt (by omega : pos < m.capacity tape.length)])
    (by simp [tape, termTape]) fits (by rfl)

/-- Pack a term ordinal and its local private-wire ordinal. The latter
fits in five bits by the native monomial width bound. -/
def bankOriginPosition (term slot : ℕ) : ℕ := 32 * term + slot

/-- No origin labels occur in this tape. It stores the bank's list of
lists of literal identifiers. -/
def bankTape (bank : List (List ℕ)) : Input :=
  Input.ofList (putList (putList putNat) bank)

def bankOriginCode : Code 3 :=
  .seq (unary 0 1)
    (.seq (.repeat (.arith .div .position (.const 32)) (natFields 0 1 2))
      (termCode (.arith .mod .position (.const 32))))

def bankOriginQuery : Query := .counter ⟨2, 5, bankOriginCode⟩

theorem monomialSlots_length_le (t : List α) : (monomialSlots t).length ≤ 2 * t.length + 1 := by
  have h := Fintype.card_congr (monomialNumbering t)
  simpa using h.symm.trans_le (MonomialCircuit.ofList t).width_le

/-- The bank query locates the selected term on the actual input tape
and returns the origin of its local private-wire ordinal. -/
theorem bankOriginQuery_eval (pre post : List (List ℕ)) (t : List ℕ) (j : ℕ)
    (arity : t.length ≤ 12) (slot : j < (monomialSlots t).length) :
    bankOriginQuery.eval (bankTape (pre ++ t :: post)) (bankOriginPosition pre.length j) =
      ((monomialSlots t)[j]).elim 0 (· + 1) := by
  let fields := putList putNat
  let bank := pre ++ t :: post
  let tape := bankTape bank
  let pos := bankOriginPosition pre.length j
  let m : CounterMachine := ⟨2, 5, bankOriginCode⟩
  let cap := m.capacity tape.length
  have degree : j < 32 := by have h := monomialSlots_length_le t; omega
  have minCap : 32 * (tape.length + 2) ≤ cap := by
    change 32 * (tape.length + 2) ≤ (tape.length + 2)^6
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ tape.length + 2) 5)
  have enough : pre.length ≤ tape.length := by
    simp only [tape, bankTape, Input.ofList, putList, List.length_append, bank, putNat,
      List.length_replicate, List.length_cons]
    omega
  have fits : tape.length < cap := by omega
  have posFits : pos < cap := by unfold pos bankOriginPosition; omega
  have base : 32 < cap := by omega
  let s : Fin 3 → Fin cap := fun _ => ⟨0, by omega⟩
  let u := (unary (0 : Fin 3) 1).run (by omega : 0 < cap) tape pos s
  let hdr := putNat bank.length
  have head : tape = Input.ofList ([] ++ putNat bank.length ++ bank.flatMap fields) := by rfl
  have uc : (u 0).val = hdr.length := by
    simpa only [hdr, List.length_nil, Nat.zero_add] using
      (unary_correct tape pos (by omega) s 0 1 (by decide)
        [] (bank.flatMap fields) bank.length head fits (by rfl)).1
  have records : tape = Input.ofList (hdr ++ pre.flatMap fields ++ (fields t ++ post.flatMap fields)) := by
    simp [tape, bankTape, bank, putList, hdr, fields, List.flatMap_append, List.append_assoc]
  have keep := repeat_correct tape pos (by omega : 0 < cap) (natFields 0 1 2) 0
    (fun _ => False) fields (fun row p q state h hs =>
      ⟨(natFields_correct tape pos (by omega) state 0 1 2 (by decide) (by decide) (by decide)
        p q row h fits hs).1, fun _ hk => False.elim hk⟩)
    pre hdr (fields t ++ post.flatMap fields) u records uc
  let v := ((natFields (0 : Fin 3) 1 2).run (by omega : 0 < cap) tape pos)^[pre.length] u
  have vc : (v 0).val = (hdr ++ pre.flatMap fields).length := by
    simpa only [List.length_append] using keep.1
  have hdiv : pos / 32 = pre.length := by
    unfold pos bankOriginPosition
    omega
  have hmod : pos % 32 = j := by
    unfold pos bankOriginPosition
    omega
  have evalDiv : ((Expr.arith .div .position (.const 32)).eval
      (by omega : 0 < cap) tape pos u).val = pre.length := by
    simp only [Expr.eval, Arith.eval, Nat.mod_eq_of_lt posFits, Nat.mod_eq_of_lt base,
      hdiv, Nat.mod_eq_of_lt (enough.trans_lt fits)]
  have evalMod (state : Fin 3 → Fin cap) :
      ((Expr.arith .mod .position (.const 32)).eval
        (by omega : 0 < cap) tape pos state).val = j := by
    simp only [Expr.eval, Arith.eval, Nat.mod_eq_of_lt posFits, Nat.mod_eq_of_lt base,
      hmod, Nat.mod_eq_of_lt (degree.trans base)]
  have body := termCode_run tape pos (by omega) v (hdr ++ pre.flatMap fields) (post.flatMap fields)
    t (.arith .mod .position (.const 32)) j arity slot evalMod
    (by simpa only [List.append_assoc] using records) fits vc
  change ((bankOriginCode.run (by omega : 0 < cap) tape pos s) 0).val = _
  simp only [bankOriginCode, Code.run]
  change ((termCode (.arith .mod .position (.const 32))).run (by omega : 0 < cap) tape pos
      (((natFields (0 : Fin 3) 1 2).run (by omega : 0 < cap) tape pos)^[
        ((Expr.arith .div .position (.const 32)).eval (by omega : 0 < cap) tape pos u).val] u) 0).val = _
  rw [evalDiv]
  exact body

theorem bankSlots_prefix_lt (pre post : Bank.Poly α) (t : List α)
    {j : ℕ} (slot : j < (monomialSlots t).length) :
    (bankSlots pre).length + j < (bankSlots (pre ++ t :: post)).length := by
  simp only [bankSlots, List.flatMap_append, List.flatMap_cons, List.length_append]
  omega

/-- Recover the canonical global origin at the corresponding ordinal
of a bank over actual circuit-wire identifiers. -/
theorem bankOriginQuery_numbering {n : ℕ}
    (pre post : Bank.Poly (Fin n)) (t : List (Fin n)) (j : ℕ)
    (arity : t.length ≤ 12) (slot : j < (monomialSlots t).length) :
    let bank := pre ++ t :: post
    let ordinal : Fin (bankSlots bank).length :=
      ⟨(bankSlots pre).length + j, bankSlots_prefix_lt pre post t slot⟩
    bankOriginQuery.eval (bankTape (bank.map (List.map Fin.val))) (bankOriginPosition pre.length j) =
      (NativeBank.origin bank ((bankNumbering bank).symm ordinal)).elim 0 (fun i => i.val+1) := by
  dsimp only
  have h := bankOriginQuery_eval (pre.map (List.map Fin.val)) (post.map (List.map Fin.val))
    (t.map Fin.val) j (by simpa using arity) (by simpa only [monomialSlots_map, List.length_map] using slot)
  simp only [List.map_append, List.map_cons, List.length_map] at h ⊢
  rw [h]
  let k : Fin (bankSlots (pre ++ t :: post)).length :=
    ⟨(bankSlots pre).length + j, bankSlots_prefix_lt pre post t slot⟩
  change _ = (NativeBank.origin (pre ++ t :: post) ((bankNumbering (pre ++ t :: post)).symm k)).elim _ _
  have hr := bankNumbering_origin (pre ++ t :: post) ((bankNumbering (pre ++ t :: post)).symm k)
  rw [Equiv.apply_symm_apply] at hr
  rw [← hr]
  have hslots : monomialSlots (t.map Fin.val) = (monomialSlots t).map (Option.map Fin.val) :=
    monomialSlots_map Fin.val t
  have hget := List.getElem_of_eq hslots (by simpa only [hslots, List.length_map] using slot)
  rw [hget, List.getElem_map]
  have hbank : bankSlots (pre ++ t :: post) =
      bankSlots pre ++ (monomialSlots t ++ bankSlots post) := by
    simp only [bankSlots, List.flatMap_append, List.flatMap_cons]
  have hk := List.getElem_of_eq hbank k.isLt
  change ((monomialSlots t)[j].map Fin.val).elim 0 (· + 1) =
    ((bankSlots (pre ++ t :: post))[k.val]'k.isLt).elim 0 (fun i => i.val + 1)
  rw [hk]
  change ((monomialSlots t)[j].map Fin.val).elim 0 (· + 1) =
    ((bankSlots pre ++ (monomialSlots t ++ bankSlots post))[(bankSlots pre).length + j]'
      (by simp only [List.length_append]; omega)).elim 0 (fun i => i.val + 1)
  rw [List.getElem_append_right (by omega : (bankSlots pre).length ≤ (bankSlots pre).length + j)]
  simp only [Nat.add_sub_cancel_left, List.getElem_append_left slot]
  cases (monomialSlots t)[j] <;> rfl

/-- The origin query uses a fixed logarithmic workspace bound in the
size of the raw bank tape. -/
theorem bankOriginQuery_workspace :
    ∃ C : ℕ, ∀ size, bankOriginQuery.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, bankOriginQuery.workspaceBits_le⟩

end Query

end DepthReduction.Uniform.TerminalOrigins
