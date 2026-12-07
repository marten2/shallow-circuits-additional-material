module

public import DepthReduction.Uniform.TerminalMergeCollectedRoundOrigins

/-! # Read one scalar from a runtime-selected tagged origin table -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver
open Circuit CircuitCode MergeViewDriver TransferExecutor TerminalSeedSerialize TerminalNameRank TerminalInput
  Manuscript

set_option backward.isDefEq.respectTransparency false

/-- Skip completed unary fields, then count the selected field only. -/
inductive UnaryCursor where
  | scanning (skip value : ℕ)
  | done (value : ℕ)

def UnaryCursor.accept : UnaryCursor → Bool → UnaryCursor
  | .done v, _ => .done v
  | .scanning 0 v, true => .scanning 0 (v+1)
  | .scanning 0 v, false => .done v
  | .scanning (r+1) _, true => .scanning (r+1) 0
  | .scanning (r+1) _, false => .scanning r 0

/-- Take one padded writer step and consume its bit, if present. -/
def findFieldStep {s c j : ℕ}
    (tick : Padded.Phase s c j → Option (Padded.Event s c j)) :
    Option (Padded.Phase s c j) × UnaryCursor → Call (Option (Padded.Phase s c j) × UnaryCursor)
  | (_, .done v) => .return v
  | (none, .scanning ..) => .stuck
  | (some p, cursor@(.scanning ..)) =>
    match tick p with
    | some (.next q) => .continue (some q,cursor)
    | some (.emit bit q) => .continue (q,cursor.accept bit)
    | _ => .stuck

private theorem fold_done (v : ℕ) (bs : List Bool) :
    bs.foldl UnaryCursor.accept (.done v) = .done v := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem cursorTrace {s c j : ℕ}
    {tick : Padded.Phase s c j → Option (Padded.Event s c j)}
    {q : Option (Padded.Phase s c j)} {bs : List Bool} (run : Padded.Writes tick q bs)
    {cursor : UnaryCursor} {v : ℕ} (capture : bs.foldl UnaryCursor.accept cursor = .done v) :
    CallRuns (findFieldStep tick) (q,cursor) v := by
  induction run generalizing cursor with
  | done =>
    change cursor = .done v at capture
    subst cursor
    exact .ret rfl
  | finish _ =>
    change cursor = .done v at capture
    subst cursor
    exact .ret rfl
  | more h _ ih =>
    cases cursor with
    | done a =>
      rw [fold_done,UnaryCursor.done.injEq] at capture
      subst a
      exact .ret rfl
    | scanning r a => exact .more (by simp only [findFieldStep,h]) (ih capture)
  | emit h _ ih =>
    cases cursor with
    | done a =>
      rw [fold_done,UnaryCursor.done.injEq] at capture
      subst a
      exact .ret rfl
    | scanning r a => exact .more (by simp only [findFieldStep,h]) (ih capture)

private theorem fold_skip (r v : ℕ) :
    (putNat v).foldl UnaryCursor.accept (.scanning (r+1) 0) = .scanning r 0 := by
  induction v with
  | zero => rfl
  | succ v ih => simpa only [putNat,List.replicate_succ,List.cons_append,List.foldl_cons,UnaryCursor.accept] using ih

private theorem fold_selected (v a : ℕ) :
    (putNat v).foldl UnaryCursor.accept (.scanning 0 a) = .done (a+v) := by
  induction v generalizing a with
  | zero => simp [putNat,UnaryCursor.accept]
  | succ v ih =>
    simpa only [putNat,List.replicate_succ,List.cons_append,List.foldl_cons,UnaryCursor.accept,
      Nat.add_assoc,Nat.add_comm 1 v] using ih (a+1)

private theorem fold_field (xs : List ℕ) (r : Fin xs.length) :
    (xs.flatMap putNat).foldl UnaryCursor.accept (.scanning r.val 0) = .done xs[r.val] := by
  induction xs with
  | nil => exact r.elim0
  | cons x xs ih =>
    cases r using Fin.cases with
    | zero =>
      change ((x::xs).flatMap putNat).foldl UnaryCursor.accept (.scanning 0 0) = .done x
      rw [List.flatMap_cons,List.foldl_append,fold_selected,fold_done,Nat.zero_add]
    | succ r =>
      change ((x::xs).flatMap putNat).foldl UnaryCursor.accept (.scanning (r.val+1) 0) = .done xs[r.val]
      rw [List.flatMap_cons,List.foldl_append,fold_skip]
      exact ih r

/-- The selected scalar comes from the source trace, retaining only an ordinal
and a unary count alongside the underlying padded cursor. -/
theorem findOriginField_exact {s c j : ℕ}
    {tick : Padded.Phase s c j → Option (Padded.Event s c j)}
    {q : Option (Padded.Phase s c j)} (xs : List ℕ) (r : Fin xs.length)
    (run : Padded.Writes tick q (putList putNat xs)) :
    CallRuns (findFieldStep tick) (q,.scanning (r.val+1) 0) xs[r.val] := by
  apply cursorTrace run
  rw [putList,List.foldl_append,fold_skip]
  exact fold_field xs r

/-- The selected numeric tag and rank are read directly from the source trace. -/
theorem ordinaryPaddedOriginField_exact (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ (i : Fin (j+1)) (r : Fin (ordinaryRoundOriginRecords p ord i.val).length),
        CallRuns (findFieldStep (paddedLocalOutputTick (successorOriginTape 12 exteriorOldCount) C E j root i))
          (some (Padded.initial (compilerGraphTarget j)),.scanning (r.val+1) 0)
          (ordinaryRoundOriginRecords p ord i.val)[r.val] := by
  obtain ⟨C,E,h⟩ := ordinaryPaddedRoundOrigins_stream K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j i r
  exact findOriginField_exact _ r (by simpa only [nameTape,Input.toList_ofList] using h p ord shallow i)

/-- A tag-zero record carries the old active rank required for the next lookup. -/
theorem ordinaryOriginField_previous_rank {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : ℕ)
    (a : (ordinaryRoundOriginOperand p ord i).state.chain.Register) :
    Nat.unpair (ordinarySuccessorOriginRecord p ord i (.inl (.inl a))) =
      (0,(activeDepthLayout (ordinaryRoundOriginOperand p ord i).state.chain a).val) := by
  rw [ordinarySuccessorOriginRecord,Nat.unpair_pair,retainedLayout_inl]
  rfl

/-- Every inherited old wire in an ordinary compact operand gives a legal
active rank in its parent. The spectator summand is empty. -/
theorem ordinaryOriginField_previous_inRange {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : ℕ)
    (w : (ordinaryRoundOriginOperand p ord i).state.old.Wire) :
    ∃ r : Fin (activeNames (ordinaryRoundOriginOperand p ord i).state.chain).length,
      Nat.unpair (ordinarySuccessorOriginRecord p ord i (.inl w)) = (0,r.val) := by
  rcases w with a | empty
  · exact ⟨activeDepthLayout _ a,ordinaryOriginField_previous_rank p ord i a⟩
  · exact PEmpty.elim empty

end DepthReduction.Uniform.TerminalMergeReceiver
