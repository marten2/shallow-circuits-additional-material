module

public import DepthReduction.Uniform.TerminalNameFlatten

/-! # Replaying named bank headers with ranked literals

The two-cursor pass accepts a flat unary replacement tape followed by
the nested named bank tape. It reads every header from the nested tape
and replaces each old literal with the next field from the replacement
tape. Neither cursor retains a record across an enclosing loop. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedBankEmit

open CircuitCode SerializedScan CounterEmission TerminalNameFlatten TerminalNameRank

def rankedBanks (rank : ℕ → ℕ) (banks : NamedBanks) : NamedBanks :=
  banks.map (List.map (List.map rank))

/-- Cursor 0 traverses the old tree, cursor 6 traverses the flat ranks.
The emitter consumes the old field and writes the replacement field. -/
def replayLiteral : Code 12 := .seq (unary 0 4) (.seq (unary 6 10) emitUnary)

def replayList (counter : Fin 12) (body : Code 12) : Code 12 :=
  .seq (unary 0 counter) (.seq (.set 10 (.reg counter))
    (.seq emitUnary (.repeat (.reg counter) body)))

def replayTerm : Code 12 := replayList 3 replayLiteral
def replayBank : Code 12 := replayList 2 replayTerm
def replayBanks : Code 12 := replayList 1 replayBank

/-- Both cursors advance through the exact input records and the output
depends only on the replacement record. The read-only tape can contain
both sequences, so the invariant describes it from both cursors. -/
def ReplaysRecord {α : Type} {cap : ℕ} (input : Input) (pos : ℕ) (hp : 0 < cap)
    (body : Code 12) (old ranks written : α → List Bool) (keep : Fin 12 → Prop) : Prop :=
  ∀ (a : α) (pre post rankPre rankPost out : List Bool) (s : Fin 12 → Fin cap),
    input = Input.ofList (pre ++ old a ++ post) →
    input = Input.ofList (rankPre ++ ranks a ++ rankPost) →
    (s 0).val = pre.length → (s 6).val = rankPre.length → Captured out pos s →
    out.length + (written a).length < cap →
    let t := body.run hp input pos s
    (t 0).val = pre.length + (old a).length ∧
    (t 6).val = rankPre.length + (ranks a).length ∧
    Captured (out ++ written a) pos t ∧ ∀ j, keep j → t j = s j

private theorem replayLiteral_run {cap : ℕ} (rank : ℕ → ℕ) (input : Input) (pos : ℕ)
    (hc : 1 < cap) (fits : input.length < cap) (posFit : pos < cap) :
    ReplaysRecord input pos (by omega : 0 < cap) replayLiteral putNat
      (putNat ∘ rank) (putNat ∘ rank) (fun j => j = 1 ∨ j = 2 ∨ j = 3) := by
  intro a pre post rankPre rankPost out s oldTape rankTape oldCursor rankCursor outCap room
  let hp : 0 < cap := by omega
  let u := (unary (0 : Fin 12) 4).run hp input pos s
  let v := (unary (6 : Fin 12) 10).run hp input pos u
  obtain ⟨uc, _, uf⟩ := unary_correct input pos hc s 0 4 (by decide) pre post a oldTape fits oldCursor
  have u₆ : (u 6).val = rankPre.length := by
    rw [show u 6 = s 6 from uf 6 (by decide) (by decide), rankCursor]
  obtain ⟨vc, vr, vf⟩ := unary_correct input pos hc u 6 10 (by decide)
    rankPre rankPost (rank a) rankTape fits u₆
  have keep (j : Fin 12) (h₀ : j ≠ 0) (h₄ : j ≠ 4) (h₆ : j ≠ 6) (h₁₀ : j ≠ 10) :
      v j = s j :=
    (vf j h₆ h₁₀).trans (uf j h₀ h₄)
  have vcap : Captured out pos v := by
    rcases outCap with ⟨length, bit⟩
    refine ⟨?_, fun hp => ?_⟩
    · rw [keep 5 (by decide) (by decide) (by decide) (by decide), length]
    · rw [keep 7 (by decide) (by decide) (by decide) (by decide), bit hp]
  have value : (v 10).val = rank a := vr
  obtain ⟨tc, tf⟩ := emitUnary_correct input pos hc posFit v out vcap (by rwa [value])
  change let t := emitUnary.run hp input pos v
    (t 0).val = pre.length + (putNat a).length ∧
    (t 6).val = rankPre.length + (putNat (rank a)).length ∧
    Captured (out ++ putNat (rank a)) pos t ∧
    ∀ j, j = 1 ∨ j = 2 ∨ j = 3 → t j = s j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tf 0 (by decide) (by decide), show v 0 = u 0 from vf _ (by decide) (by decide)]
    exact uc
  · rw [tf 6 (by decide) (by decide)]
    exact vc
  · rwa [value] at tc
  · intro j hj
    rcases hj with rfl | rfl | rfl
    · exact (tf 1 (by decide) (by decide)).trans (keep 1 (by decide) (by decide) (by decide) (by decide))
    · exact (tf 2 (by decide) (by decide)).trans (keep 2 (by decide) (by decide) (by decide) (by decide))
    · exact (tf 3 (by decide) (by decide)).trans (keep 3 (by decide) (by decide) (by decide) (by decide))

private theorem replayRepeat_run {α : Type} {cap : ℕ} (input : Input) (pos : ℕ) (hp : 0 < cap)
    (body : Code 12) (old ranks written : α → List Bool) (keep : Fin 12 → Prop)
    (spec : ReplaysRecord input pos hp body old ranks written keep)
    (rows : List α) (pre post rankPre rankPost out : List Bool) (s : Fin 12 → Fin cap)
    (oldTape : input = Input.ofList (pre ++ rows.flatMap old ++ post))
    (rankTape : input = Input.ofList (rankPre ++ rows.flatMap ranks ++ rankPost))
    (oldCursor : (s 0).val = pre.length) (rankCursor : (s 6).val = rankPre.length)
    (outCap : Captured out pos s) (room : out.length + (rows.flatMap written).length < cap) :
    let t := (body.run hp input pos)^[rows.length] s
    (t 0).val = pre.length + (rows.flatMap old).length ∧
    (t 6).val = rankPre.length + (rows.flatMap ranks).length ∧
    Captured (out ++ rows.flatMap written) pos t ∧ ∀ j, keep j → t j = s j := by
  induction rows generalizing pre rankPre out s with
  | nil => simp [oldCursor, rankCursor, outCap]
  | cons a rows ih =>
    let u := body.run hp input pos s
    have oldHead : input = Input.ofList (pre ++ old a ++ (rows.flatMap old ++ post)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using oldTape
    have rankHead : input = Input.ofList (rankPre ++ ranks a ++ (rows.flatMap ranks ++ rankPost)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using rankTape
    have oldTail : input = Input.ofList ((pre ++ old a) ++ rows.flatMap old ++ post) := by
      simpa only [List.flatMap_cons, List.append_assoc] using oldTape
    have rankTail : input = Input.ofList ((rankPre ++ ranks a) ++ rows.flatMap ranks ++ rankPost) := by
      simpa only [List.flatMap_cons, List.append_assoc] using rankTape
    simp only [List.flatMap_cons, List.length_append] at room
    obtain ⟨uc, ur, ucap, uf⟩ := spec a pre (rows.flatMap old ++ post) rankPre
      (rows.flatMap ranks ++ rankPost) out s oldHead rankHead oldCursor rankCursor outCap (by omega)
    obtain ⟨tc, tr, tcap, tf⟩ := ih (pre ++ old a) (rankPre ++ ranks a) (out ++ written a)
      u oldTail rankTail (by simpa only [List.length_append] using uc)
      (by simpa only [List.length_append] using ur) ucap (by simp only [List.length_append]; omega)
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    exact ⟨by simpa only [List.length_append, Nat.add_assoc] using tc,
      by simpa only [List.length_append, Nat.add_assoc] using tr,
      by simpa only [List.append_assoc] using tcap,
      fun j hj => (tf j hj).trans (uf j hj)⟩

private theorem replayList_run {α : Type} {cap : ℕ} (input : Input) (pos : ℕ)
    (hc : 1 < cap) (fits : input.length < cap) (posFit : pos < cap) (counter : Fin 12)
    (c₀ : counter ≠ 0) (c₅ : counter ≠ 5) (c₆ : counter ≠ 6) (c₇ : counter ≠ 7) (c₁₀ : counter ≠ 10)
    (body : Code 12) (old ranks written : α → List Bool) (keep : Fin 12 → Prop)
    (separate : ∀ k, keep k → k ≠ 0 ∧ k ≠ counter ∧ k ≠ 5 ∧ k ≠ 7 ∧ k ≠ 10)
    (spec : ReplaysRecord input pos (by omega : 0 < cap) body old ranks written keep) :
    ReplaysRecord input pos (by omega : 0 < cap)
      (replayList counter body) (putList old) (List.flatMap ranks) (putList written) keep := by
  intro rows pre post rankPre rankPost out s oldTape rankTape oldCursor rankCursor outCap room
  let hp : 0 < cap := by omega
  let u := (unary (0 : Fin 12) counter).run hp input pos s
  let v := Function.update u 10 (u counter)
  let w := emitUnary.run hp input pos v
  let header := putNat rows.length
  have head : input = Input.ofList (pre ++ putNat rows.length ++ (rows.flatMap old ++ post)) := by
    simpa only [putList, List.append_assoc] using oldTape
  have tail : input = Input.ofList ((pre ++ header) ++ rows.flatMap old ++ post) := by
    simpa only [header, putList, List.append_assoc] using oldTape
  obtain ⟨uc, un, uf⟩ := unary_correct input pos hc s 0 counter c₀.symm pre
    (rows.flatMap old ++ post) rows.length head fits oldCursor
  have len : (v 10).val = rows.length := by simp only [v, Function.update_self, show (u counter).val = _ from un]
  have go (k : Fin 12) (h₀ : k ≠ 0) (hcounter : k ≠ counter) (h₁₀ : k ≠ 10) :
      v k = s k := (Function.update_of_ne h₁₀ ..).trans (uf _ h₀ hcounter)
  have vcap : Captured out pos v := by
    rcases outCap with ⟨outLen, bit⟩
    exact ⟨by rw [go 5 (by decide) c₅.symm (by decide), outLen],
      fun hp => by rw [go 7 (by decide) c₇.symm (by decide), bit hp]⟩
  simp only [putList, List.length_append] at room
  obtain ⟨wcap, wf⟩ := emitUnary_correct input pos hc posFit v out vcap (by rw [len]; omega)
  change Captured (out ++ putNat (v 10).val) pos w at wcap
  rw [len] at wcap
  have wc : (w 0).val = (pre ++ header).length := by
    rw [show w 0 = v 0 from wf _ (by decide) (by decide),
      show v 0 = u 0 from Function.update_of_ne (by decide : (0 : Fin 12) ≠ 10) ..]
    simpa only [header, List.length_append] using uc
  have wr : (w 6).val = rankPre.length := by
    rw [show w 6 = v 6 from wf _ (by decide) (by decide), go 6 (by decide) c₆.symm (by decide), rankCursor]
  have wn : (w counter).val = rows.length := by
    rw [show w counter = v counter from wf _ c₅ c₇,
      show v counter = u counter from Function.update_of_ne c₁₀ ..]
    exact un
  obtain ⟨tc, tr, capOut, tf⟩ := replayRepeat_run input pos hp body old ranks written keep spec
    rows (pre ++ header) post rankPre rankPost (out ++ header) w tail rankTape wc wr
    wcap (by simp only [header, List.length_append]; omega)
  change let t := (body.run hp input pos)^[(w counter).val] w
    (t 0).val = pre.length + (putList old rows).length ∧
    (t 6).val = rankPre.length + (rows.flatMap ranks).length ∧
    Captured (out ++ putList written rows) pos t ∧ ∀ j, keep j → t j = s j
  rw [wn]
  refine ⟨?_, tr, ?_, ?_⟩
  · simpa only [header, putList, List.length_append, Nat.add_assoc] using tc
  · simpa only [header, putList, List.append_assoc] using capOut
  · intro k hk
    obtain ⟨h₀, hn, h₅, h₇, h₁₀⟩ := separate k hk
    exact (tf k hk).trans ((wf _ h₅ h₇).trans (go _ h₀ hn h₁₀))

private theorem putList_map {α β : Type} (emit : β → List Bool) (f : α → β) (xs : List α) :
    putList emit (xs.map f) = putList (emit ∘ f) xs := by
  simp only [putList, List.length_map, List.flatMap_map, Function.comp_def]

private def rankFields (rank : ℕ → ℕ) (term : List ℕ) : List Bool :=
  term.flatMap (putNat ∘ rank)

private def bankRankFields (rank : ℕ → ℕ) (bank : List (List ℕ)) : List Bool :=
  bank.flatMap (rankFields rank)

private theorem bankRankFields_eq (rank : ℕ → ℕ) (bank : List (List ℕ)) :
    bankRankFields rank bank = (bank.flatten.map rank).flatMap putNat := by
  induction bank with
  | nil => rfl
  | cons t bank ih =>
    simp only [bankRankFields, List.flatMap_cons, List.flatten_cons, List.map_append,
      List.flatMap_append, List.flatMap_map] at ih ⊢
    rw [← ih]
    rfl

private theorem rankFields_eq (rank : ℕ → ℕ) (banks : NamedBanks) :
    banks.flatMap (bankRankFields rank) = ((flatNames banks).map rank).flatMap putNat := by
  induction banks with
  | nil => rfl
  | cons b banks ih =>
    simp only [flatNames, List.flatMap_cons, List.map_append, List.flatMap_append]
    rw [bankRankFields_eq, ih]
    rfl

private theorem replayTerm_run {cap : ℕ} (rank : ℕ → ℕ) (input : Input) (pos : ℕ)
    (hc : 1 < cap) (fits : input.length < cap) (posFit : pos < cap) :
    ReplaysRecord input pos (by omega : 0 < cap) replayTerm putTerm
      (rankFields rank) (putTerm ∘ List.map rank) (fun j => j = 1 ∨ j = 2) := by
  have lit : ReplaysRecord input pos (by omega : 0 < cap) replayLiteral putNat
      (putNat ∘ rank) (putNat ∘ rank) (fun j => j = 1 ∨ j = 2) := by
    intro a pre post rp rs out s oldTape rankTape oc rc capOut room
    obtain ⟨tc, tr, cout, tf⟩ := replayLiteral_run rank input pos hc fits posFit
      a pre post rp rs out s oldTape rankTape oc rc capOut room
    exact ⟨tc, tr, cout, fun j hj => tf j (hj.imp_right Or.inl)⟩
  have rewritten : putTerm ∘ List.map rank = putList (putNat ∘ rank) := by
    funext xs
    exact putList_map putNat rank xs
  unfold replayTerm
  rw [rewritten]
  exact replayList_run input pos hc fits posFit 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) replayLiteral putNat (putNat ∘ rank)
    (putNat ∘ rank) (fun j => j = 1 ∨ j = 2)
    (by intro k h; rcases h with rfl | rfl <;> decide) lit

private theorem replayBank_run {cap : ℕ} (rank : ℕ → ℕ) (input : Input) (pos : ℕ)
    (hc : 1 < cap) (fits : input.length < cap) (posFit : pos < cap) :
    ReplaysRecord input pos (by omega : 0 < cap) replayBank putBank
      (bankRankFields rank) (putBank ∘ List.map (List.map rank)) (· = 1) := by
  have term : ReplaysRecord input pos (by omega : 0 < cap) replayTerm putTerm
      (rankFields rank) (putTerm ∘ List.map rank) (· = 1) := by
    intro a pre post rp rs out s oldTape rankTape oc rc capOut room
    obtain ⟨tc, tr, cout, tf⟩ := replayTerm_run rank input pos hc fits posFit
      a pre post rp rs out s oldTape rankTape oc rc capOut room
    exact ⟨tc, tr, cout, fun j hj => tf j (Or.inl hj)⟩
  have rewritten : putBank ∘ List.map (List.map rank) = putList (putTerm ∘ List.map rank) := by
    funext xs
    exact putList_map putTerm (List.map rank) xs
  unfold replayBank
  rw [rewritten]
  exact replayList_run input pos hc fits posFit 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) replayTerm putTerm (rankFields rank)
    (putTerm ∘ List.map rank) (· = 1) (by intro k h; subst k; decide) term

private theorem replayBanks_run {cap : ℕ} (rank : ℕ → ℕ) (input : Input) (pos : ℕ)
    (hc : 1 < cap) (fits : input.length < cap) (posFit : pos < cap) :
    ReplaysRecord input pos (by omega : 0 < cap) replayBanks (putList putBank)
      (List.flatMap (bankRankFields rank)) (putList putBank ∘ rankedBanks rank) (fun _ => False) := by
  have bank : ReplaysRecord input pos (by omega : 0 < cap) replayBank putBank
      (bankRankFields rank) (putBank ∘ List.map (List.map rank)) (fun _ => False) := by
    intro a pre post rp rs out s oldTape rankTape oc rc capOut room
    obtain ⟨tc, tr, cout, _⟩ := replayBank_run rank input pos hc fits posFit
      a pre post rp rs out s oldTape rankTape oc rc capOut room
    exact ⟨tc, tr, cout, fun _ h => False.elim h⟩
  have rewritten : putList putBank ∘ rankedBanks rank = putList (putBank ∘ List.map (List.map rank)) := by
    funext xs
    exact putList_map putBank (List.map (List.map rank)) xs
  unfold replayBanks
  rw [rewritten]
  exact replayList_run input pos hc fits posFit 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) replayBank putBank (bankRankFields rank)
    (putBank ∘ List.map (List.map rank)) (fun _ => False) (fun _ h => False.elim h) bank

/-- The physical replay program first finds the end of the replacement
tape, retaining a second cursor at its first literal. -/
def replayCode : Code 12 :=
  .seq (unary 0 1) (.seq (.set 6 (.reg 0)) (.seq (.repeat (.reg 1) (unary 0 4)) replayBanks))

/-- The paired input consists of a flat rank list followed by the
original nested named banks. -/
def replayInput (rank : ℕ → ℕ) (banks : NamedBanks) : Input :=
  (nameTape ((flatNames banks).map rank)).append (nestedNameTape banks)

def replayBankTape : Transducer where
  lengthQuery := .counter ⟨11, 2, .seq replayCode (.set 0 (.reg 5))⟩
  bitQuery := .counter ⟨11, 2, .seq replayCode (.set 0 (.reg 7))⟩

private theorem replayCode_run {cap : ℕ} (rank : ℕ → ℕ) (banks : NamedBanks) (pos : ℕ)
    (hc : 1 < cap) (fits : (replayInput rank banks).length < cap) (posFit : pos < cap)
    (room : (nestedNameTape (rankedBanks rank banks)).length < cap) :
    let hp : 0 < cap := by omega
    let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
    Captured (putList putBank (rankedBanks rank banks)) pos
      (replayCode.run hp (replayInput rank banks) pos s) := by
  let hp : 0 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let input := replayInput rank banks
  let ranks := (flatNames banks).map rank
  let hdr := putNat ranks.length
  let old := putList putBank banks
  let left := putList putNat ranks
  have h₀ : input = Input.ofList (left ++ old) := by
    simp only [input, replayInput, nameTape, nestedNameTape, Input.append_ofList, left, old, ranks]
  have head : input = Input.ofList ([] ++ putNat ranks.length ++ (ranks.flatMap putNat ++ old)) := by
    simpa only [left, putList, List.nil_append, List.append_assoc] using h₀
  let u := (unary (0 : Fin 12) 1).run hp input pos s
  obtain ⟨uc, un, uf⟩ := unary_correct input pos hc s 0 1 (by decide)
    [] (ranks.flatMap putNat ++ old) ranks.length head fits rfl
  let v := Function.update u 6 (u 0)
  have vc : (v 0).val = hdr.length := by
    simpa only [v, hdr, Function.update_of_ne (by decide : (0 : Fin 12) ≠ 6), List.length_nil, Nat.zero_add] using uc
  have vn : (v 1).val = ranks.length := by
    simpa only [v, Function.update_of_ne (by decide : (1 : Fin 12) ≠ 6)] using un
  have vr : (v 6).val = hdr.length := by
    simpa only [v, hdr, Function.update_self, List.length_nil, Nat.zero_add] using uc
  have v₅ : v 5 = s 5 := (Function.update_of_ne (by decide : (5 : Fin 12) ≠ 6) ..).trans
    (uf 5 (by decide) (by decide))
  have skipTape : input = Input.ofList (hdr ++ ranks.flatMap putNat ++ old) := by
    simpa only [left, putList, hdr] using h₀
  obtain ⟨wc, wf⟩ := repeat_correct input pos hp (unary 0 4) 0
    (fun k => k ≠ 0 ∧ k ≠ 4) putNat (fun a p q state eq cur => by
      obtain ⟨done, _, frame⟩ := unary_correct input pos hc state 0 4 (by decide) p q a eq fits cur
      exact ⟨done, fun k hk => frame k hk.1 hk.2⟩)
    ranks hdr old v skipTape vc
  let w := ((unary (0 : Fin 12) 4).run hp input pos)^[ranks.length] v
  have wo : (w 0).val = left.length := by
    simpa only [left, putList, hdr, List.length_append] using wc
  have wr : (w 6).val = hdr.length := by rw [show w 6 = v 6 from wf 6 (by decide), vr]
  have wcap : Captured [] pos w := by
    have h : w 5 = s 5 := (wf 5 (by decide)).trans v₅
    simp [Captured, h, s]
  have oldTape : input = Input.ofList (left ++ putList putBank banks ++ []) := by
    simpa only [old, List.append_nil] using h₀
  have rankTape : input = Input.ofList (hdr ++ banks.flatMap (bankRankFields rank) ++ old) := by
    rwa [rankFields_eq]
  have scan := replayBanks_run rank input pos hc fits posFit banks left [] hdr old [] w
    oldTape rankTape wo wr wcap (by simpa only [List.length_nil, Nat.zero_add, nestedNameTape, Input.ofList, Function.comp_apply] using room)
  have code : replayCode.run hp input pos s = replayBanks.run hp input pos w := by
    change replayBanks.run hp input pos (((unary (0 : Fin 12) 4).run hp input pos)^[(v 1).val] v) = _
    rw [vn]
  change Captured (putList putBank (rankedBanks rank banks)) pos (replayCode.run hp input pos s)
  rw [code]
  simpa only [Function.comp_apply, List.nil_append] using scan.2.2.1

private theorem replay_length_bound {α : Type} (old ranks written : α → List Bool) (xs : List α)
    (h : ∀ x, (written x).length ≤ (old x).length + (ranks x).length) :
    (putList written xs).length ≤ (putList old xs).length + (xs.flatMap ranks).length := by
  have sum : (xs.flatMap written).length ≤ (xs.flatMap old).length + (xs.flatMap ranks).length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ha := h a
      simp only [List.flatMap_cons, List.length_append]
      omega
  simp only [putList, List.length_append]
  omega

private theorem replay_room (rank : ℕ → ℕ) (banks : NamedBanks) :
    (nestedNameTape (rankedBanks rank banks)).length ≤ (replayInput rank banks).length := by
  have term (xs : List ℕ) : (putTerm (xs.map rank)).length ≤ (putTerm xs).length + (rankFields rank xs).length := by
    rw [putTerm, putList_map]
    exact replay_length_bound putNat (putNat ∘ rank) (putNat ∘ rank) xs (by intro; omega)
  have bank (xs : List (List ℕ)) :
      (putBank (xs.map (List.map rank))).length ≤ (putBank xs).length + (bankRankFields rank xs).length := by
    rw [putBank, putList_map]
    exact replay_length_bound putTerm (rankFields rank) (putTerm ∘ List.map rank) xs term
  have top := replay_length_bound putBank (bankRankFields rank) (putBank ∘ List.map (List.map rank)) banks bank
  rw [rankFields_eq] at top
  change (putList putBank (banks.map (List.map (List.map rank)))).length ≤
    (putList putNat ((flatNames banks).map rank)).length + (putList putBank banks).length
  rw [putList_map]
  have enough : (((flatNames banks).map rank).flatMap putNat).length ≤
      (putList putNat ((flatNames banks).map rank)).length := by simp [putList]
  omega

/-- The replay program has exactly the original nested header structure
and the replacement literal value at every occurrence. -/
theorem replayBankTape_run (rank : ℕ → ℕ) (banks : NamedBanks) :
    replayBankTape.output (replayInput rank banks) = nestedNameTape (rankedBanks rank banks) := by
  let input := replayInput rank banks
  let out := nestedNameTape (rankedBanks rank banks)
  let cap := (input.length+2)^3
  have hcap : input.length+2 ≤ cap := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hc : 1 < cap := by omega
  have hp : 0 < cap := by omega
  have fit : input.length < cap := by omega
  have room : out.length < cap := (replay_room rank banks).trans_lt fit
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  have run (pos : ℕ) (h : pos < cap) :
      Captured (putList putBank (rankedBanks rank banks)) pos (replayCode.run hp input pos s) :=
    replayCode_run rank banks pos hc fit h room
  have len : (replayBankTape.output input).length = out.length := by
    let v := replayCode.run hp input 0 s
    change (Function.update v 0 (v 5) 0).val = _
    rw [Function.update_self]
    exact (run 0 hp).1
  apply Input.eq_of_read len
  intro pos
  by_cases inside : pos < out.length
  · have hv : pos < (replayBankTape.output input).length := by rwa [len]
    have bit := (run pos (inside.trans room)).2 inside
    simp only [Input.read, dite_eq_left hv]
    let v := replayCode.run hp input pos s
    change (Function.update v 0 (v 7) 0).val.testBit 0 = out.read pos
    rw [Function.update_self]
    change (v 7).val = (out.read pos).toNat at bit
    rw [bit]
    cases out.read pos <;> rfl
  · have hv : ¬ pos < (replayBankTape.output input).length := by rwa [len]
    simp only [Input.read, dite_eq_right hv, dite_eq_right inside]

theorem replayBankTape_workspace :
    ∃ C : ℕ, ∀ size, replayBankTape.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, replayBankTape.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalNamedBankEmit
