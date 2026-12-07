module

public import DepthReduction.Uniform.TerminalInput

/-! # Bounded name ranks on a raw literal tape

A query reads the name at a requested occurrence. It finds that
name's last position by a scan, then counts the earlier positions
which are themselves last occurrences. Each membership test rewinds
the same read-only tape. Only a fixed set of counters is retained. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNameRank

open CircuitCode SerializedScan TerminalInput

/-- The input is one unary length followed by that many unary name
identifiers. No distinct-name table or name ranks are supplied. -/
def nameTape (names : List ℕ) : Input := Input.ofList (putList putNat names)

def lastFrom (name : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, answer, [] => answer
  | pos, answer, a :: rest => lastFrom name (pos+1) (if a = name then pos else answer) rest

def lastIndex (names : List ℕ) (name : ℕ) : ℕ := lastFrom name 0 0 names

private theorem lastFrom_append (name pos ans : ℕ) (pre post : List ℕ) :
    lastFrom name pos ans (pre++post) =
      lastFrom name (pos+pre.length) (lastFrom name pos ans pre) post := by
  induction pre generalizing pos ans with
  | nil => simp [lastFrom]
  | cons a pre ih =>
    simp only [List.cons_append, lastFrom, List.length_cons, ih]
    congr 1
    omega

private theorem lastFrom_absent (name pos ans : ℕ) (rest : List ℕ) (h : name ∉ rest) :
    lastFrom name pos ans rest = ans := by
  induction rest generalizing pos with
  | nil => rfl
  | cons a rest ih =>
    have ha : a ≠ name := by
      intro eq
      subst a
      exact h (by simp)
    simp only [lastFrom, ha, ite_false]
    exact ih _ (fun ht => h (by simp [ht]))

private theorem lastIndex_of_split (name : ℕ) (pre post : List ℕ) (h : name ∉ post) :
    lastIndex (pre ++ name :: post) name = pre.length := by
  rw [lastIndex, lastFrom_append]
  simp only [Nat.zero_add, lastFrom, ite_true]
  exact lastFrom_absent _ _ _ _ h

private theorem exists_last_split (names : List ℕ) (a : ℕ) (ha : a ∈ names) :
    ∃ pre post, names = pre ++ a :: post ∧ a ∉ post := by
  induction names with
  | nil => simp at ha
  | cons b names ih =>
    by_cases there : a ∈ names
    · obtain ⟨pre, post, eq, h⟩ := ih there
      exact ⟨b :: pre, post, congrArg (b::·) eq, h⟩
    · have eq : a = b := (List.mem_cons.mp ha).resolve_right there
      exact ⟨[], names, by simp [eq], there⟩

private theorem lastIndex_last (names : List ℕ) (a : ℕ) (ha : a ∈ names) :
    (a, lastIndex names a) ∈ lastOccurrences names := by
  obtain ⟨pre, post, rfl, h⟩ := exists_last_split names a ha
  rw [lastIndex_of_split _ _ _ h, mem_lastOccurrences]
  simp [List.drop_append, List.drop_eq_nil_of_le (by omega : pre.length ≤ pre.length+1), h]

private theorem lastIndex_iff_last (names : List ℕ) (a i : ℕ) (h : names[i]? = some a) :
    lastIndex names a = i ↔ (a, i) ∈ lastOccurrences names := by
  have ha : a ∈ names := List.mem_of_getElem? h
  constructor
  · intro e
    rw [← e]
    exact lastIndex_last names a ha
  · intro hi
    have repeatless : a ∉ names.drop (i+1) := (mem_lastOccurrences _ _ _).mp hi |>.2
    have hi' : i < names.length := (List.getElem?_eq_some_iff.mp h).1
    have getter := (List.getElem?_eq_some_iff.mp h).2
    have shape : names.take i ++ a :: names.drop (i+1) = names := by
      rw [← getter, ← List.drop_eq_getElem_cons hi', List.take_append_drop]
    have e := lastIndex_of_split a (names.take i) (names.drop (i+1)) repeatless
    rw [shape, List.length_take, Nat.min_eq_left hi'.le] at e
    exact e

def rankCount (names : List ℕ) (limit start : ℕ) (rows : List ℕ) : ℕ :=
  ((rows.zipIdx start).filter fun p => decide (p.2 < limit ∧ lastIndex names p.1 = p.2)).length

private theorem rankCount_eq (names : List ℕ) (a : ℕ) (ha : a ∈ names) :
    rankCount names (lastIndex names a) 0 names = names.dedup.idxOf a := by
  rw [lastOccurrences_rank names a (lastIndex names a) (lastIndex_last names a ha)]
  unfold rankCount lastOccurrences
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  rintro ⟨val, j⟩ hj
  have read := List.mk_mem_zipIdx_iff_getElem?.mp hj
  have hl := lastIndex_iff_last names val j read
  rw [mem_lastOccurrences] at hl
  simp only [read, true_and] at hl
  simp only [Bool.decide_and, hl, Bool.and_comm]

/-- A branch selecting its first body exactly when two counters agree. -/
def whenEqual {r : ℕ} (a b : Fin r) (body : Code r) : Code r :=
  .branch (.arith .less (.reg a) (.reg b)) .skip
    (.branch (.arith .less (.reg b) (.reg a)) .skip body)

private theorem whenEqual_run {r cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin r → Fin cap) (a b : Fin r) (body : Code r) :
    (whenEqual a b body).run (by omega : 0 < cap) input pos s =
      if (s a).val = (s b).val then body.run (by omega : 0 < cap) input pos s else s := by
  simp only [whenEqual, Code.run, Expr.eval, Arith.eval]
  by_cases ab : (s a).val < (s b).val
  · simp [ab, ne_of_lt ab, Nat.mod_eq_of_lt hcap]
  · by_cases ba : (s b).val < (s a).val
    · simp [ab, ba, ne_of_gt ba, Nat.mod_eq_of_lt hcap]
    · have eq : (s a).val = (s b).val := by omega
      simp [eq]

private theorem bump_run {r cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin r → Fin cap) (i : Fin r) (room : (s i).val+1 < cap) :
    (bump i).run (by omega : 0 < cap) input pos s =
      Function.update s i ⟨(s i).val+1, room⟩ := by
  simp [bump, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt room]

/-- The inner cursor is register 1, searched name register 6, and
current and last matching ordinals registers 4 and 8. -/
def lastStep : Code 12 :=
  .seq (unary 1 7) (.seq (whenEqual 7 6 (.set 8 (.reg 4))) (bump 4))

private theorem lastStep_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (pre post : List Bool) (name : ℕ)
    (tape : input = Input.ofList (pre ++ putNat name ++ post)) (fits : input.length < cap)
    (cursor : (s 1).val = pre.length) (room : (s 4).val+1 < cap) :
    let u := lastStep.run (by omega : 0 < cap) input pos s
    (u 1).val = pre.length + (putNat name).length ∧ (u 4).val = (s 4).val+1 ∧
    (u 8).val = (if name = (s 6).val then (s 4).val else (s 8).val) ∧
      ∀ j, j ≠ 1 → j ≠ 4 → j ≠ 7 → j ≠ 8 → u j = s j := by
  let hp : 0 < cap := by omega
  let t := (unary (1 : Fin 12) 7).run hp input pos s
  obtain ⟨tc, tv, frame⟩ := unary_correct input pos hcap s 1 7 (by decide)
    pre post name tape fits cursor
  have kept {j : Fin 12} (j₁ : j ≠ 1) (j₇ : j ≠ 7) : t j = s j := frame j j₁ j₇
  have t₄ : t 4 = s 4 := kept (by decide) (by decide)
  have t₆ : t 6 = s 6 := kept (by decide) (by decide)
  have t₈ : t 8 = s 8 := kept (by decide) (by decide)
  have step : lastStep.run hp input pos s =
      (bump 4).run hp input pos ((whenEqual 7 6 (.set 8 (.reg 4))).run hp input pos t) := rfl
  rw [step, whenEqual_run input pos hcap t 7 6, show (t 7).val = name from tv, t₆]
  by_cases h : name = (s 6).val
  · simp only [ite_eq_left h]
    let v := Function.update t 8 (t 4)
    have v₄ : v 4 = s 4 :=
      (Function.update_of_ne (by decide : (4 : Fin 12) ≠ 8) ..).trans t₄
    change let u := (bump (4 : Fin 12)).run hp input pos v
      (u 1).val = pre.length + (putNat name).length ∧
      (u 4).val = (s 4).val+1 ∧ (u 8).val = (s 4).val ∧
      ∀ j, j ≠ 1 → j ≠ 4 → j ≠ 7 → j ≠ 8 → u j = s j
    rw [bump_run input pos hcap v 4 (by rw [v₄]; exact room)]
    simp only [Function.update_of_ne (by decide : (1 : Fin 12) ≠ 4),
      Function.update_of_ne (by decide : (8 : Fin 12) ≠ 4), Function.update_self, v₄]
    have v₁ : v 1 = t 1 := Function.update_of_ne (by decide : (1 : Fin 12) ≠ 8) ..
    have v₈ : v 8 = t 4 := Function.update_self ..
    exact ⟨by rw [v₁]; exact tc, trivial, by rw [v₈, t₄],
      fun j j₁ j₄ j₇ j₈ => by
        rw [Function.update_of_ne j₄, show v j = t j from Function.update_of_ne j₈ ..]
        exact kept j₁ j₇⟩
  · simp only [ite_eq_right h]
    rw [bump_run input pos hcap t 4 (by rw [t₄]; exact room)]
    simp only [Function.update_of_ne (by decide : (1 : Fin 12) ≠ 4),
      Function.update_of_ne (by decide : (8 : Fin 12) ≠ 4), Function.update_self, t₄, t₈]
    exact ⟨tc, trivial, trivial, fun j j₁ j₄ j₇ _ => by rw [Function.update_of_ne j₄]; exact kept j₁ j₇⟩

private theorem lastSteps_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (pre post : List Bool) (names : List ℕ)
    (tape : input = Input.ofList (pre ++ names.flatMap putNat ++ post)) (fits : input.length < cap)
    (start : (s 1).val = pre.length) (room : (s 4).val+names.length < cap) :
    let out := (lastStep.run (by omega : 0 < cap) input pos)^[names.length] s
    (out 1).val = pre.length + (names.flatMap putNat).length ∧
    (out 4).val = (s 4).val+names.length ∧
    (out 8).val = lastFrom (s 6).val (s 4).val (s 8).val names ∧
      ∀ j, j ≠ 1 → j ≠ 4 → j ≠ 7 → j ≠ 8 → out j = s j := by
  induction names generalizing pre s with
  | nil => simp [start, lastFrom]
  | cons a names ih =>
    let t := lastStep.run (by omega : 0 < cap) input pos s
    have head : input = Input.ofList (pre ++ putNat a ++ (names.flatMap putNat ++ post)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have tail : input = Input.ofList ((pre ++ putNat a) ++ names.flatMap putNat ++ post) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨tc, ti, ta, tf⟩ := lastStep_run input pos hcap s pre (names.flatMap putNat ++ post) a
      head fits start (by simp only [List.length_cons] at room; omega)
    change (t 1).val = _ at tc
    change (t 4).val = _ at ti
    change (t 8).val = _ at ta
    have tv : t 6 = s 6 := tf 6 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨uc, ui, ua, uf⟩ := ih t (pre ++ putNat a) tail
      (by rw [tc, List.length_append]) (by rw [ti]; simp only [List.length_cons] at room; omega)
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, lastFrom]
    refine ⟨by simpa only [List.length_append, Nat.add_assoc] using uc, ?_, ?_,
      fun j j₁ j₄ j₇ j₈ => (uf j j₁ j₄ j₇ j₈).trans (tf j j₁ j₄ j₇ j₈)⟩
    · change ((lastStep.run (by omega : 0 < cap) input pos)^[names.length] t 4).val = _
      rw [ui, ti]
      omega
    · change ((lastStep.run (by omega : 0 < cap) input pos)^[names.length] t 8).val = _
      rw [ua, tv, ti, ta]

/-- Rescan all names for the last occurrence of register 6.
The tape header length is retained in register 11. -/
def scanLast : Code 12 :=
  .seq (.set 1 (.reg 11)) (.seq (.set 4 (.const 0)) (.seq (.set 8 (.const 0))
    (.repeat (.reg 3) lastStep)))

private theorem scanLast_run {cap : ℕ} (names : List ℕ) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (fits : (nameTape names).length < cap) (len : names.length < cap)
    (header : (s 11).val = (putNat names.length).length) (count : (s 3).val = names.length) :
    let out := scanLast.run (by omega : 0 < cap) (nameTape names) pos s
    (out 8).val = lastIndex names (s 6).val ∧
      ∀ j, j ≠ 1 → j ≠ 4 → j ≠ 7 → j ≠ 8 → out j = s j := by
  let hp : 0 < cap := by omega
  let input := nameTape names
  let t := Function.update (Function.update (Function.update s 1 (s 11)) 4 ⟨0, hp⟩) 8 ⟨0, hp⟩
  have tf (j : Fin 12) (j₁ : j ≠ 1) (j₄ : j ≠ 4) (j₈ : j ≠ 8) : t j = s j := by
    simp only [t, Function.update_of_ne j₁, Function.update_of_ne j₄, Function.update_of_ne j₈]
  have t₁ : (t 1).val = (putNat names.length).length := by simp [t, header]
  have t₄ : (t 4).val = 0 := by simp [t]
  have t₈ : (t 8).val = 0 := by simp [t]
  have t₃ : (t 3).val = names.length := by rw [tf 3 (by decide) (by decide) (by decide), count]
  have t₆ : t 6 = s 6 := tf 6 (by decide) (by decide) (by decide)
  have tape : input = Input.ofList (putNat names.length ++ names.flatMap putNat ++ []) := by
    simp only [input, nameTape, putList, List.append_nil]
  obtain ⟨_, _, ans, frame⟩ := lastSteps_run input pos hcap t (putNat names.length) [] names
    tape fits t₁ (by rwa [t₄, Nat.zero_add])
  have scan : scanLast.run hp input pos s = (lastStep.run hp input pos)^[(t 3).val] t := by
    simp only [scanLast, Code.run, Expr.eval, Nat.zero_mod]
    rfl
  rw [scan, t₃]
  constructor
  · rw [ans, t₆, t₄, t₈]
    rfl
  · intro j j₁ j₄ j₇ j₈
    exact (frame j j₁ j₄ j₇ j₈).trans (tf j j₁ j₄ j₈)

/-- Count a scanned position only when its own last position is the
current position and it precedes the selected name's last position. -/
def countIfLast : Code 12 :=
  .branch (.arith .less (.reg 5) (.reg 9)) (whenEqual 8 5 (bump 10)) .skip

private theorem countIfLast_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (room : (s 10).val+1 < cap) :
    (countIfLast.run (by omega : 0 < cap) input pos s) =
      if (s 5).val < (s 9).val ∧ (s 8).val = (s 5).val then
        Function.update s 10 ⟨(s 10).val+1, room⟩ else s := by
  simp only [countIfLast, Code.run, Expr.eval, Arith.eval]
  by_cases lo : (s 5).val < (s 9).val
  · simp only [lo, ite_true, Nat.mod_eq_of_lt hcap, Nat.one_ne_zero, ite_false, true_and]
    rw [whenEqual_run input pos hcap s, bump_run input pos hcap s 10 room]
  · simp [lo]

/-- The outer cursor is register 2, outer ordinal register 5, and the
selected last position register 9. Each outer step rescans the tape
with the independent inner counters. -/
def rankStep : Code 12 :=
  .seq (unary 2 6) (.seq scanLast (.seq countIfLast (bump 5)))

private theorem rankStep_run {cap : ℕ} (names : List ℕ) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (pre post : List Bool) (a : ℕ)
    (tape : nameTape names = Input.ofList (pre ++ putNat a ++ post))
    (fits : (nameTape names).length < cap) (len : names.length < cap)
    (header : (s 11).val = (putNat names.length).length) (count : (s 3).val = names.length)
    (cursor : (s 2).val = pre.length) (indexRoom : (s 5).val+1 < cap) (rankRoom : (s 10).val+1 < cap) :
    let out := rankStep.run (by omega : 0 < cap) (nameTape names) pos s
    (out 2).val = pre.length + (putNat a).length ∧ (out 5).val = (s 5).val+1 ∧
    (out 10).val = (s 10).val +
      (if (s 5).val < (s 9).val ∧ lastIndex names a = (s 5).val then 1 else 0) ∧
      out 3 = s 3 ∧ out 9 = s 9 ∧ out 11 = s 11 := by
  let hp : 0 < cap := by omega
  let input := nameTape names
  let t := (unary (2 : Fin 12) 6).run hp input pos s
  obtain ⟨tc, ta, frame⟩ := unary_correct input pos hcap s 2 6 (by decide)
    pre post a tape fits cursor
  have tf (j : Fin 12) (j₂ : j ≠ 2) (j₆ : j ≠ 6) : t j = s j := frame j j₂ j₆
  have th : (t 11).val = (putNat names.length).length := by rw [tf 11 (by decide) (by decide), header]
  have tn : (t 3).val = names.length := by rw [tf 3 (by decide) (by decide), count]
  let u := scanLast.run hp input pos t
  obtain ⟨ans, frame'⟩ := scanLast_run names pos hcap t fits len th tn
  have uf (j : Fin 12) (j₁ : j ≠ 1) (j₄ : j ≠ 4) (j₇ : j ≠ 7) (j₈ : j ≠ 8) :
      u j = t j := frame' j j₁ j₄ j₇ j₈
  have u₂ : (u 2).val = pre.length + (putNat a).length := by
    rw [uf 2 (by decide) (by decide) (by decide) (by decide)]
    exact tc
  have kept (j : Fin 12) (j₁ : j ≠ 1) (j₂ : j ≠ 2) (j₄ : j ≠ 4) (j₆ : j ≠ 6)
      (j₇ : j ≠ 7) (j₈ : j ≠ 8) : u j = s j :=
    (uf j j₁ j₄ j₇ j₈).trans (tf j j₂ j₆)
  have u₃ : u 3 = s 3 := kept 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have u₅ : u 5 = s 5 := kept 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have u₈ : (u 8).val = lastIndex names a := by
    rw [show (u 8).val = lastIndex names (t 6).val from ans, show (t 6).val = a from ta]
  have u₉ : u 9 = s 9 := kept 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have u₁₀ : u 10 = s 10 :=
    kept 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have u₁₁ : u 11 = s 11 :=
    kept 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have uRoom : (u 10).val+1 < cap := by rwa [u₁₀]
  let w := if (s 5).val < (s 9).val ∧ lastIndex names a = (s 5).val then
              Function.update u 10 ⟨(u 10).val+1, uRoom⟩ else u
  have w_eq : countIfLast.run hp input pos u = w := by
    rw [countIfLast_run input pos hcap u uRoom]
    simp only [u₅, u₈, u₉, w, u₁₀]
  have wf (j : Fin 12) (ne : j ≠ 10) : w j = u j := by
    unfold w
    split
    · exact Function.update_of_ne ne ..
    · rfl
  have rank : (w 10).val = (s 10).val +
      (if (s 5).val < (s 9).val ∧ lastIndex names a = (s 5).val then 1 else 0) := by
    unfold w
    split <;> simp [u₁₀]
  have w₅ : w 5 = s 5 := (wf _ (by decide)).trans u₅
  have oEq : rankStep.run hp input pos s = (bump 5).run hp input pos w := by
    change (bump 5).run hp input pos (countIfLast.run hp input pos u) = _
    rw [w_eq]
  change let out := rankStep.run hp input pos s
    (out 2).val = _ ∧ (out 5).val = _ ∧ (out 10).val = _ ∧ out 3 = _ ∧ out 9 = _ ∧ out 11 = _
  rw [oEq, bump_run input pos hcap w 5 (by rwa [w₅])]
  simp only [Function.update_of_ne (by decide : (2 : Fin 12) ≠ 5),
    Function.update_of_ne (by decide : (3 : Fin 12) ≠ 5),
    Function.update_of_ne (by decide : (9 : Fin 12) ≠ 5),
    Function.update_of_ne (by decide : (10 : Fin 12) ≠ 5),
    Function.update_of_ne (by decide : (11 : Fin 12) ≠ 5), Function.update_self,
    wf 2 (by decide), wf 3 (by decide), wf 9 (by decide), wf 11 (by decide),
    u₂, w₅, rank, u₃, u₉, u₁₁, and_self]

private theorem rankSteps_run {cap : ℕ} (names : List ℕ) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (pre post : List Bool) (rows : List ℕ)
    (tape : nameTape names = Input.ofList (pre ++ rows.flatMap putNat ++ post))
    (fits : (nameTape names).length < cap) (len : names.length < cap)
    (header : (s 11).val = (putNat names.length).length) (count : (s 3).val = names.length)
    (cursor : (s 2).val = pre.length)
    (indexRoom : (s 5).val+rows.length < cap) (rankRoom : (s 10).val+rows.length < cap) :
    let out := (rankStep.run (by omega : 0 < cap) (nameTape names) pos)^[rows.length] s
    (out 10).val = (s 10).val + rankCount names (s 9).val (s 5).val rows := by
  induction rows generalizing s pre with
  | nil => simp [rankCount]
  | cons a rows ih =>
    let u := rankStep.run (by omega : 0 < cap) (nameTape names) pos s
    have head : nameTape names = Input.ofList (pre ++ putNat a ++ (rows.flatMap putNat ++ post)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have tail : nameTape names = Input.ofList ((pre ++ putNat a) ++ rows.flatMap putNat ++ post) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    simp only [List.length_cons] at indexRoom rankRoom
    obtain ⟨uc, ui, ur, u₃, u₉, u₁₁⟩ := rankStep_run names pos hcap s pre
      (rows.flatMap putNat ++ post) a head fits len header count cursor (by omega) (by omega)
    have uh : (u 11).val = (putNat names.length).length := by rw [show u 11 = s 11 from u₁₁, header]
    have un : (u 3).val = names.length := by rw [show u 3 = s 3 from u₃, count]
    change (u 2).val = _ at uc
    change (u 5).val = _ at ui
    change (u 10).val = _ at ur
    have h := ih u (pre ++ putNat a) tail uh un
      (by rw [uc, List.length_append]) (by rw [ui]; omega)
      (by rw [ur]; split <;> omega)
    simp only [List.length_cons, Function.iterate_succ_apply]
    change ((rankStep.run (by omega : 0 < cap) (nameTape names) pos)^[rows.length] u 10).val = _
    rw [h, ur, ui, show u 9 = s 9 from u₉]
    simp only [rankCount, List.zipIdx_cons, List.filter_cons, decide_eq_true_eq]
    split <;> simp_all
    omega

/-- Read the name at the input occurrence index supplied as the query
position. Register 11 saves the beginning of the literal fields. -/
def selectName : Code 12 :=
  .seq (unary 1 3) (.seq (.set 11 (.reg 1)) (.seq (.repeat .position (unary 1 7)) (unary 1 6)))

private theorem selectName_run {cap : ℕ} (names : List ℕ) (i : Fin names.length)
    (hcap : 1 < cap) (s : Fin 12 → Fin cap) (fits : (nameTape names).length < cap)
    (posFit : i.val < cap) (start : (s 1).val = 0) :
    let out := selectName.run (by omega : 0 < cap) (nameTape names) i.val s
    (out 6).val = names.get i ∧ (out 3).val = names.length ∧
      (out 11).val = (putNat names.length).length := by
  let hp : 0 < cap := by omega
  let input := nameTape names
  let hdr := putNat names.length
  let pos := i.val
  let u := (unary (1 : Fin 12) 3).run hp input pos s
  let t := Function.update u 11 (u 1)
  have head : input = Input.ofList ([] ++ putNat names.length ++ names.flatMap putNat) := rfl
  obtain ⟨uc, un, _⟩ := unary_correct input pos hcap s 1 3 (by decide)
    [] (names.flatMap putNat) names.length head fits start
  have tc : (t 1).val = hdr.length := by
    rw [show t 1 = u 1 from Function.update_of_ne (by decide : (1 : Fin 12) ≠ 11) ..]
    simpa only [List.length_nil, Nat.zero_add] using uc
  have tn : (t 3).val = names.length := by
    rw [show t 3 = u 3 from Function.update_of_ne (by decide : (3 : Fin 12) ≠ 11) ..]
    exact un
  have th : (t 11).val = hdr.length := by
    rw [show t 11 = u 1 from Function.update_self ..]
    simpa only [List.length_nil, Nat.zero_add] using uc
  have hi := i.isLt
  have split : names.take pos ++ names.get i :: names.drop (pos+1) = names := by
    change names.take i.val ++ names[i.val] :: names.drop (i.val+1) = names
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  let pre := names.take pos
  let post := names.drop (pos+1)
  have fields : names.flatMap putNat = pre.flatMap putNat ++ putNat (names.get i) ++ post.flatMap putNat := by
    simpa only [pre, post, List.flatMap_append, List.flatMap_cons, List.append_assoc] using
      congrArg (List.flatMap putNat) split.symm
  have tape : input = Input.ofList (hdr ++ pre.flatMap putNat ++ (putNat (names.get i) ++ post.flatMap putNat)) := by
    change input = Input.ofList (hdr ++ names.flatMap putNat) at head
    rw [fields] at head
    simpa only [List.append_assoc] using head
  obtain ⟨vc, vf⟩ := repeat_correct input pos hp (unary 1 7) 1
    (fun j => j ≠ 1 ∧ j ≠ 7) putNat (fun a p q state h st => by
      obtain ⟨cur, _, keep⟩ := unary_correct input pos hcap state 1 7 (by decide) p q a h fits st
      exact ⟨cur, fun j hj => keep j hj.1 hj.2⟩)
    pre hdr (putNat (names.get i) ++ post.flatMap putNat) t tape tc
  have countPre : pre.length = pos := by simp [pre, pos]
  let v := ((unary (1 : Fin 12) 7).run hp input pos)^[pos] t
  rw [countPre] at vc vf
  have tape' : input = Input.ofList ((hdr ++ pre.flatMap putNat) ++ putNat (names.get i) ++ post.flatMap putNat) := by
    simpa only [List.append_assoc] using tape
  let w := (unary (1 : Fin 12) 6).run hp input pos v
  obtain ⟨_, out, wf⟩ := unary_correct input pos hcap v 1 6 (by decide)
    (hdr ++ pre.flatMap putNat) (post.flatMap putNat) (names.get i) tape' fits
    (by simpa only [List.length_append] using vc)
  have final : selectName.run hp input pos s = w := by
    change (unary (1 : Fin 12) 6).run hp input pos
      (((unary (1 : Fin 12) 7).run hp input pos)^[pos % cap] t) = _
    rw [Nat.mod_eq_of_lt posFit]
  change let out := selectName.run hp input pos s
    (out 6).val = _ ∧ (out 3).val = _ ∧ (out 11).val = _
  rw [final]
  exact ⟨out, by rw [show w 3 = v 3 from wf _ (by decide) (by decide), show v 3 = t 3 from vf 3 (by decide), tn],
    by rw [show w 11 = v 11 from wf _ (by decide) (by decide), show v 11 = t 11 from vf 11 (by decide), th]⟩

/-- Select a name, find its last position, and count compact wire IDs
strictly before that position. -/
def rankCode : Code 12 :=
  .seq selectName (.seq scanLast (.seq (.set 9 (.reg 8)) (.seq (.set 2 (.reg 11))
    (.seq (.set 5 (.const 0)) (.seq (.set 10 (.const 0))
      (.seq (.repeat (.reg 3) rankStep) (.set 0 (.reg 10))))))))

theorem rankCode_run {cap : ℕ} (names : List ℕ) (i : Fin names.length)
    (hcap : 1 < cap) (s : Fin 12 → Fin cap) (fits : (nameTape names).length < cap)
    (len : names.length < cap) (start : (s 1).val = 0) :
    ((rankCode.run (by omega : 0 < cap) (nameTape names) i.val s) 0).val =
      names.dedup.idxOf (names.get i) := by
  let hp : 0 < cap := by omega
  let input := nameTape names
  let pos := i.val
  let hdr := putNat names.length
  let u := selectName.run hp input pos s
  obtain ⟨ua, un, uh⟩ := selectName_run names i hcap s fits (i.isLt.trans len) start
  change (u 6).val = _ at ua
  change (u 3).val = _ at un
  change (u 11).val = _ at uh
  let v := scanLast.run hp input pos u
  obtain ⟨vlast, vf⟩ := scanLast_run names pos hcap u fits len uh un
  have vl : (v 8).val = lastIndex names (names.get i) := by
    change (v 8).val = lastIndex names (u 6).val at vlast
    rw [vlast, ua]
  have v₁₁ : (v 11).val = hdr.length := by
    rw [show v 11 = u 11 from vf _ (by decide) (by decide) (by decide) (by decide), uh]
  have v₃ : (v 3).val = names.length := by
    rw [show v 3 = u 3 from vf _ (by decide) (by decide) (by decide) (by decide), un]
  let w := Function.update (Function.update (Function.update
    (Function.update v 9 (v 8)) 2 (v 11)) 5 ⟨0,hp⟩) 10 ⟨0,hp⟩
  have frame (j : Fin 12) (j₉ : j ≠ 9) (j₂ : j ≠ 2) (j₅ : j ≠ 5) (j₁₀ : j ≠ 10) :
      w j = v j := by
    simp only [w, Function.update_of_ne j₉, Function.update_of_ne j₂,
      Function.update_of_ne j₅, Function.update_of_ne j₁₀]
  have w₃ : (w 3).val = names.length := by
    rw [frame 3 (by decide) (by decide) (by decide) (by decide), v₃]
  have w₁₁ : (w 11).val = hdr.length := by
    rw [frame 11 (by decide) (by decide) (by decide) (by decide), v₁₁]
  have w₂ : (w 2).val = hdr.length := by simp [w, v₁₁]
  have w₅ : (w 5).val = 0 := by simp [w]
  have w₉ : (w 9).val = lastIndex names (names.get i) := by simp [w, vl]
  have w₁₀ : (w 10).val = 0 := by simp [w]
  have tape : input = Input.ofList (hdr ++ names.flatMap putNat ++ []) := by
    simp only [input, nameTape, hdr, putList, List.append_nil]
  have rank := rankSteps_run names pos hcap w hdr [] names tape fits len w₁₁ w₃ w₂
    (by rwa [w₅, Nat.zero_add]) (by rwa [w₁₀, Nat.zero_add])
  have e : rankCode.run hp input pos s =
      (Code.set 0 (.reg 10)).run hp input pos ((rankStep.run hp input pos)^[(w 3).val] w) := by
    simp only [rankCode, Code.run, Expr.eval, Nat.zero_mod]
    rfl
  change ((rankCode.run hp input pos s) 0).val = _
  rw [e, w₃]
  simp only [Code.run, Expr.eval, Function.update_self]
  rw [rank, w₁₀, w₅, w₉, Nat.zero_add]
  exact rankCount_eq names (names.get i) (List.get_mem _ _)

def nameRankQuery : Query := .counter ⟨11, 2, rankCode⟩

private theorem names_length_bound (names : List ℕ) :
    names.length ≤ (nameTape names).length := by
  simp [nameTape, Input.ofList, putList, putNat]

/-- For any valid occurrence, the same code computes its true compact
name identifier in last-occurrence order. -/
theorem nameRankQuery_eval (names : List ℕ) (i : Fin names.length) :
    nameRankQuery.eval (nameTape names) i.val = names.dedup.idxOf (names.get i) := by
  let m : CounterMachine := ⟨11, 2, rankCode⟩
  let input := nameTape names
  let cap := m.capacity input.length
  have hc : input.length+2 ≤ cap := by
    exact Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hlen := names_length_bound names
  exact rankCode_run names i (by omega) (fun _ => (⟨0, by omega⟩ : Fin cap))
    (by change input.length < cap; omega) (by change names.length ≤ input.length at hlen; omega) rfl

theorem nameRankQuery_workspace :
    ∃ C : ℕ, ∀ size, nameRankQuery.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, nameRankQuery.workspaceBits_le⟩

private theorem idxOf_map_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (inj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases equal : b = a
    · subst b
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (inj.ne equal), List.idxOf_cons_ne _ equal, ih]

/-- The exact raw input at the named manuscript boundary, after
encoding the already generated names as natural identifiers. -/
def activeNameTape (c : ActiveChain) (code : c.Name → ℕ) : Input :=
  nameTape ((c.banks.flatMap List.flatten).map code)

/-- Any injective encoding of already generated names yields exactly
the numbered active position used by the retained terminal compiler. -/
theorem nameRankQuery_active (c : ActiveChain) (code : c.Name → ℕ) (inj : Function.Injective code)
    (i : Fin (c.banks.flatMap List.flatten).length) (a : c.Register)
    (literal : (c.banks.flatMap List.flatten).get i = a.val) :
    nameRankQuery.eval (activeNameTape c code) i.val = (activeDepthLayout c a).val := by
  let raw := c.banks.flatMap List.flatten
  let j : Fin (raw.map code).length := ⟨i.val, by simpa [raw] using i.isLt⟩
  change nameRankQuery.eval (nameTape (raw.map code)) j.val = _
  rw [nameRankQuery_eval, activeDepthLayout_val]
  have entry : (raw.map code).get j = code a.val := by
    change (raw.map code)[i.val]'j.isLt = code a.val
    rw [List.getElem_map]
    exact congrArg code literal
  rw [entry, List.dedup_map_of_injective inj, idxOf_map_injective code inj]
  rfl

/-- Count all distinct names by running the same repeat-scan row
counter with the selected-position threshold set to the input length
in fields. The empty input stream of names returns zero. -/
def countCode : Code 12 :=
  .seq (unary 1 3) (.seq (.set 11 (.reg 1)) (.seq (.set 2 (.reg 1))
    (.seq (.set 9 (.reg 3)) (.seq (.set 5 (.const 0)) (.seq (.set 10 (.const 0))
      (.seq (.repeat (.reg 3) rankStep) (.set 0 (.reg 10))))))))

def nameCountQuery : Query := .counter ⟨11, 2, countCode⟩

private theorem rankCount_full (names : List ℕ) :
    rankCount names names.length 0 names = names.dedup.length := by
  rw [← lastOccurrences_names, List.length_map]
  unfold rankCount lastOccurrences
  congr 1
  apply List.filter_congr
  rintro ⟨val, j⟩ hj
  have read := List.mk_mem_zipIdx_iff_getElem?.mp hj
  have hlt := (List.getElem?_eq_some_iff.mp read).1
  have hl := lastIndex_iff_last names val j read
  rw [mem_lastOccurrences] at hl
  simp only [read, true_and] at hl
  simp [hlt, hl]

/-- Return the exact logical active width from the same raw name
encoding. This does not need a requested valid occurrence. -/
theorem nameCountQuery_eval (names : List ℕ) :
    nameCountQuery.eval (nameTape names) 0 = names.dedup.length := by
  let input := nameTape names
  let m : CounterMachine := ⟨11, 2, countCode⟩
  let cap := m.capacity input.length
  have hc : input.length+2 ≤ cap := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hcap : 1 < cap := by omega
  have fits : input.length < cap := by omega
  have len : names.length < cap := (names_length_bound names).trans_lt fits
  let hp : 0 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0, hp⟩
  let hdr := putNat names.length
  let u := (unary (1 : Fin 12) 3).run hp input 0 s
  have head : input = Input.ofList ([] ++ putNat names.length ++ names.flatMap putNat) := rfl
  obtain ⟨uc, un, _⟩ := unary_correct input 0 hcap s 1 3 (by decide)
    [] (names.flatMap putNat) names.length head fits rfl
  have uh : (u 1).val = hdr.length := by simpa only [List.length_nil, Nat.zero_add] using uc
  have ul : (u 3).val = names.length := un
  let t := Function.update (Function.update (Function.update (Function.update (Function.update
    u 11 (u 1)) 2 (u 1)) 9 (u 3)) 5 ⟨0,hp⟩) 10 ⟨0,hp⟩
  have th : (t 11).val = hdr.length := by simp [t, uh]
  have tn : (t 3).val = names.length := by simp [t, ul]
  have tc : (t 2).val = hdr.length := by simp [t, uh]
  have ti : (t 5).val = 0 := by simp [t]
  have tl : (t 9).val = names.length := by simp [t, ul]
  have tr : (t 10).val = 0 := by simp [t]
  have tape : input = Input.ofList (hdr ++ names.flatMap putNat ++ []) := by
    simp only [input, nameTape, hdr, putList, List.append_nil]
  have rank := rankSteps_run names 0 hcap t hdr [] names tape fits len th tn tc
    (by rwa [ti, Nat.zero_add]) (by rwa [tr, Nat.zero_add])
  have e : countCode.run hp input 0 s =
      (Code.set 0 (.reg 10)).run hp input 0 ((rankStep.run hp input 0)^[(t 3).val] t) := by
    simp only [countCode, Code.run, Expr.eval, Nat.zero_mod]
    rfl
  change ((countCode.run hp input 0 s) 0).val = _
  rw [e, tn]
  simp only [Code.run, Expr.eval, Function.update_self]
  rw [rank, tr, tl, ti, Nat.zero_add, rankCount_full]

theorem nameCountQuery_active (c : ActiveChain) (code : c.Name → ℕ) (inj : Function.Injective code) :
    nameCountQuery.eval (activeNameTape c code) 0 = (activeNames c).length := by
  rw [activeNameTape, nameCountQuery_eval, List.dedup_map_of_injective inj, List.length_map]
  rfl

theorem nameCountQuery_workspace :
    ∃ C : ℕ, ∀ size, nameCountQuery.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, nameCountQuery.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalNameRank
