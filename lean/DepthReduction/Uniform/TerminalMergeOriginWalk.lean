module

public import DepthReduction.Uniform.TerminalMergeOriginCursor
public import DepthReduction.Uniform.TerminalMergeOriginCut

/-! # Follow ordinary wire origins backwards with one live table reader -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Manuscript Paper.Composition TerminalSeedSerialize TerminalInput
  TerminalOrdinaryElimination TerminalMergeRecords MergeViewDriver TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The origin of a compact old port. Resource and copy rounds identify the
parent round which allocated the wire. Seed uses the original relay/copy
source descriptor. -/
inductive GlobalOrigin where
  | seed (rank descriptor : ℕ)
  | resource (round localRank : ℕ)
  | copy (round localRank : ℕ)
  deriving DecidableEq, Repr

namespace OriginWalk

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)

abbrev Rank (i : ℕ) := Fin (activeNames (ordinaryRoundOriginOperand p ord i).state.chain).length

theorem tableLength (i : ℕ) :
    (ordinaryRoundOriginRecords p ord i).length = (activeNames (ordinaryRoundOriginOperand p ord (i+1)).state.chain).length := by
  rw [(ordinaryRoundOriginStep p ord i).sameChain]
  simp only [ordinaryRoundOriginRecords,List.length_map,List.length_finRange]

/-- A rank in the compact child is the same ordinal in the emitted parent
origin table. -/
def tableIndex (i : ℕ) (r : Rank p ord (i+1)) : Fin (ordinaryRoundOriginRecords p ord i).length :=
  Fin.cast (tableLength p ord i).symm r

def record (i : ℕ) (r : Rank p ord (i+1)) : ℕ :=
  (ordinaryRoundOriginRecords p ord i).get (tableIndex p ord i r)

/-- Active ordinary successor records are already terminal. -/
theorem record_positive_terminal (i : ℕ) (r : Rank p ord (i+1)) :
    (record p ord i r).unpair.1 = 1 ∨ (record p ord i r).unpair.1 = 2 :=
  ordinaryRoundOriginRecords_active_tag p ord i _ (List.get_mem _ _)

/-- Reading a child rank selects the row for the corresponding typed child
wire, on the actual parent chart. -/
theorem record_eq (i : ℕ) (r : Rank p ord (i+1)) :
    let c := ordinaryOriginChildChain p ord i
    let h := (ordinaryRoundOriginStep p ord i).sameChain
    let idx : Fin (activeNames c).length := Fin.cast (congrArg (fun c : ActiveChain => (activeNames c).length) h) r
    let v := (activeDepthLayout c).symm idx
    record p ord i r = ordinarySuccessorOriginRecord p ord i
      (ordinarySuccessorOriginEmbedding p ord i (ordinaryOriginChildWire p ord i v)) := by
  intro c h idx v
  change (ordinaryRoundOriginRecords p ord i)[(tableIndex p ord i r).val] = _
  simp only [ordinaryRoundOriginRecords,List.getElem_map,List.getElem_finRange]
  rfl

/-- The tag and payload read at each legal child rank are one of the three
actual parent sectors, with a bounded coordinate in that sector. -/
theorem record_cases (i : ℕ) (r : Rank p ord (i+1)) :
    (∃ q : Rank p ord i, Nat.unpair (record p ord i r) = (0,q.val)) ∨
    (∃ q : Fin (ordinaryRoundOriginOperand p ord i).freshWidth,
      Nat.unpair (record p ord i r) = (1,q.val)) ∨
    (∃ q : ordinaryOriginCopies p i, Nat.unpair (record p ord i r) = (2,q.val)) := by
  let c := ordinaryOriginChildChain p ord i
  let h := (ordinaryRoundOriginStep p ord i).sameChain
  let idx : Fin (activeNames c).length := Fin.cast (congrArg (fun c : ActiveChain => (activeNames c).length) h) r
  let v := (activeDepthLayout c).symm idx
  let origin := ordinarySuccessorOriginEmbedding p ord i (ordinaryOriginChildWire p ord i v)
  have get : record p ord i r = ordinarySuccessorOriginRecord p ord i origin := record_eq p ord i r
  rw [get]
  cases origin with
  | inl w => exact Or.inl (ordinaryOriginField_previous_inRange p ord i w)
  | inr side =>
    cases side with
    | inl w =>
      right; left
      let a := ordinaryRoundOriginOperand p ord i
      let step := ordinaryRoundOriginStep p ord i
      let old := fun w : a.state.chain.Register => a.name w.val
      have oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
      let fresh := extractionFreshNumbering step.permutation (factorExpandedBanks step.permutation)
        (factorExpandedBanks_perm step.permutation) old oldInj
      refine ⟨fresh w,?_⟩
      rw [ordinarySuccessorOriginRecord,Nat.unpair_pair]
    | inr w =>
      right; right
      exact ⟨w,by simp only [ordinarySuccessorOriginRecord,Nat.unpair_pair]⟩

/-- Each constructor records one actual table observation. At round zero
the seed label is the numeric descriptor read directly from the source. -/
inductive Resolves : (i : ℕ) → Rank p ord i → GlobalOrigin → Prop where
  | seed (r : Rank p ord 0) : Resolves 0 r
      (.seed r.val (ordinarySeedOldNameQuery.eval (Input.ofList (encode p).bits) r.val))
  | inherit {i : ℕ} {r : Rank p ord (i+1)} {q : Rank p ord i} {origin : GlobalOrigin} :
      Nat.unpair (record p ord i r) = (0,q.val) → Resolves i q origin → Resolves (i+1) r origin
  | resource {i : ℕ} {r : Rank p ord (i+1)} {q : Fin (ordinaryRoundOriginOperand p ord i).freshWidth} :
      Nat.unpair (record p ord i r) = (1,q.val) → Resolves (i+1) r (.resource i q.val)
  | copy {i : ℕ} {r : Rank p ord (i+1)} {q : ordinaryOriginCopies p i} :
      Nat.unpair (record p ord i r) = (2,q.val) → Resolves (i+1) r (.copy i q.val)

theorem resolves_exists (i : ℕ) (r : Rank p ord i) : ∃ origin, Resolves p ord i r origin := by
  induction i with
  | zero => exact ⟨_,.seed r⟩
  | succ i ih =>
    rcases record_cases p ord i r with ⟨q,h⟩|⟨q,h⟩|⟨q,h⟩
    · obtain ⟨origin,resolve⟩ := ih q
      exact ⟨origin,.inherit h resolve⟩
    · exact ⟨_,.resource h⟩
    · exact ⟨_,.copy h⟩

/-- A resolved label contains a source seed rank and its descriptor, or a
bounded local rank in a resource interval allocated strictly earlier. -/
theorem resolves_bounds {i : ℕ} {r : Rank p ord i} {out : GlobalOrigin}
    (h : Resolves p ord i r out) :
    match out with
    | .seed rank descriptor =>
      ∃ a : (ordinaryBodyState p).chain.Register,
        (activeDepthLayout (ordinaryBodyState p).chain a).val = rank ∧ ordinaryBodyName p a.val = descriptor
    | .resource i' r' => i' < i ∧ r' < (ordinaryRoundOriginOperand p ord i').freshWidth
    | .copy i' r' => i' < i ∧ r' < Fintype.card (ordinaryOriginCopies p i') := by
  induction h with
  | seed r =>
    have same : (ordinaryRoundOriginOperand p ord 0).state.chain = (ordinaryBodyState p).chain := by
      change (compactPreparationOperand (compactMergeRun (ordinaryCompactSeed p ord) 0)).state.chain = _
      rw [compactMergeRun_zero]
      rfl
    let c := (ordinaryBodyState p).chain
    let r' : Fin (activeNames c).length := Fin.cast (congrArg (fun c : ActiveChain => (activeNames c).length) same) r
    let a := (activeDepthLayout c).symm r'
    have rank : (activeDepthLayout c a).val = r.val := congrArg Fin.val ((activeDepthLayout c).apply_symm_apply r')
    refine ⟨a,rank,?_⟩
    have label := ordinarySeedOldNameQuery_eval p ord a
    change ordinarySeedOldNameQuery.eval _ (activeDepthLayout c a).val = _ at label
    rw [rank] at label
    exact label.symm
  | @inherit i _ _ out _ _ ih =>
    cases out with
    | seed _ _ => exact ih
    | resource _ _ => exact ⟨Nat.lt_succ_of_lt ih.1,ih.2⟩
    | copy _ _ => exact ⟨Nat.lt_succ_of_lt ih.1,ih.2⟩
  | @resource i _ q _ => exact ⟨Nat.lt_succ_self _,q.isLt⟩
  | @copy i _ q _ =>
    exact ⟨Nat.lt_succ_self _,by simpa only [ordinaryOriginCopies,Fintype.card_fin] using q.isLt⟩

/-- The first actual successor field determines both the terminal sector
and its local rank. No parent-rank lookup is needed on ordinary inputs. -/
theorem resolves_positive {i : ℕ} {r : Rank p ord (i+1)} {out : GlobalOrigin}
    (h : Resolves p ord (i+1) r out) :
    ((record p ord i r).unpair.1 = 1 ∧ out = .resource i (record p ord i r).unpair.2) ∨
    ((record p ord i r).unpair.1 = 2 ∧ out = .copy i (record p ord i r).unpair.2) := by
  cases h with
  | inherit tag _ =>
    rcases record_positive_terminal p ord i r with h|h <;> simp [tag] at h
  | resource tag => exact Or.inl (by simp [tag])
  | copy tag => exact Or.inr (by simp [tag])

end OriginWalk

namespace OriginWalk

/-- The cursor starts a local read or holds exactly one running padded
reader. It never keeps the earlier reader when following a tag zero. -/
inductive State (slots cap j : ℕ) where
  | seek (round rank : ℕ)
  | read (parent : Fin (j+1)) (cursor : Option (Padded.Phase slots cap (2*j+2)) × UnaryCursor)

inductive Result (S : Type) where
  | next (s : S)
  | found (origin : GlobalOrigin)
  | stuck

abbrev emitter := successorOriginTape 12 exteriorOldCount
abbrev code (C E : ℕ) := paddedLocalOutputCode emitter C E
abbrev slots (C E : ℕ) := paddedTableSlots (code C E)
abbrev capacity (C E N : ℕ) := paddedTableCapacity (code C E) (paddedViewBound C E N)

def receive {s c j : ℕ} (parent : Fin (j+1)) (v : ℕ) : Result (State s c j) :=
  match Nat.unpair v with
  | (0,r) => .next (.seek parent.val r)
  | (1,r) => .found (.resource parent.val r)
  | (2,r) => .found (.copy parent.val r)
  | _ => .stuck

/-- The `seek` branch replaces the old round and rank. The `read` branch
runs the same fixed stage at every chosen parent. -/
def tick (C E j : ℕ) (root : Input) :
    State (slots C E) (capacity C E root.length) j → Result (State (slots C E) (capacity C E root.length) j)
  | .seek 0 rank => .found (.seed rank (ordinarySeedOldNameQuery.eval root rank))
  | .seek (i+1) rank =>
    if fit : i < j+1 then
      .next (.read ⟨i,fit⟩ (some (Padded.initial (compilerGraphTarget j)),.scanning (rank+1) 0))
    else .stuck
  | .read parent cursor =>
    match findFieldStep (paddedLocalOutputTick emitter C E j root parent) cursor with
    | .continue q => .next (.read parent q)
    | .stuck => .stuck
    | .return v => receive parent v

inductive Runs {S : Type} (step : S → Result S) : S → GlobalOrigin → Prop where
  | found {s out} : step s = .found out → Runs step s out
  | more {s t out} : step s = .next t → Runs step t out → Runs step s out

theorem Runs.unique {S : Type} {step : S → Result S} {s : S} {a b : GlobalOrigin}
    (first : Runs step s a) (second : Runs step s b) : a = b := by
  induction first generalizing b with
  | found h =>
    cases second with
    | found h' => exact Result.found.inj (h.symm.trans h')
    | more h' _ => cases h.symm.trans h'
  | more h _ tail =>
    cases second with
    | found h' => cases h.symm.trans h'
    | more h' rest => exact tail (Result.next.inj (h'.symm.trans h) ▸ rest)

private theorem liftRead (C E j : ℕ) (root : Input) (parent : Fin (j+1))
    {cursor : Option (Padded.Phase (slots C E) (capacity C E root.length) (2*j+2)) × UnaryCursor}
    {v : ℕ} {out : GlobalOrigin}
    (call : CallRuns (findFieldStep (paddedLocalOutputTick emitter C E j root parent)) cursor v)
    (finish : ∀ q,
      findFieldStep (paddedLocalOutputTick emitter C E j root parent) q = .return v →
        Runs (tick C E j root) (.read parent q) out) :
    Runs (tick C E j root) (.read parent cursor) out := by
  induction call with
  | ret h => exact finish _ h
  | more h _ tail => exact .more (by simp only [tick,h]) (tail finish)

/-- Lower a proved origin path to the actual small-step trace. This works
for all legal initial ranks and any available prefix of the compact run. -/
theorem ordinaryOriginWalk_exact (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ i, i ≤ j+1 → ∀ r : Rank p ord i,
        ∃ out, Resolves p ord i r out ∧ Runs (tick C E j root) (.seek i r.val) out := by
  obtain ⟨C,E,h⟩ := ordinaryPaddedOriginField_exact K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j i fit r
  have run {i : ℕ} {r : Rank p ord i} {out : GlobalOrigin} (path : Resolves p ord i r out) :
      i ≤ j+1 → Runs (tick C E j root) (.seek i r.val) out := by
    have readStep (i : ℕ) (r : Rank p ord (i+1)) (fit : i+1 ≤ j+1) (out : GlobalOrigin)
        (finish : ∀ q, findFieldStep
          (paddedLocalOutputTick emitter C E j root ⟨i,by omega⟩) q = .return (record p ord i r) →
            Runs (tick C E j root) (.read ⟨i,by omega⟩ q) out) :
        Runs (tick C E j root) (.seek (i+1) r.val) out := by
      let parent : Fin (j+1) := ⟨i,by omega⟩
      apply Runs.more (t := .read parent (some (Padded.initial (compilerGraphTarget j)),.scanning (r.val+1) 0))
      · rw [tick,dite_eq_left (show i < j+1 by omega)]
      · exact liftRead C E j root parent (h p ord shallow parent (tableIndex p ord i r)) finish
    induction path with
    | seed r => exact fun _ => .found rfl
    | @inherit i r q out tag _ ih =>
      intro fit
      apply readStep i r fit out
      intro cursor ret
      exact .more (by simp only [tick,ret,receive,tag]) (ih (by omega))
    | @resource i r q tag =>
      intro fit
      apply readStep i r fit (.resource i q.val)
      intro cursor ret
      exact .found (by simp only [tick,ret,receive,tag])
    | @copy i r q tag =>
      intro fit
      apply readStep i r fit (.copy i q.val)
      intro cursor ret
      exact .found (by simp only [tick,ret,receive,tag])
  obtain ⟨out,path⟩ := resolves_exists p ord i r
  exact ⟨out,path,run path fit⟩

/-- For a positive ordinary round the source walk starts one padded read
and finishes from that reader's answer. The answer fixes both the sector
and the local coordinate in that parent round. -/
theorem ordinaryOriginWalk_singleLookup (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ (parent : Fin (j+1)) (r : Rank p ord (parent.val+1)),
        ∃ out, Resolves p ord (parent.val+1) r out ∧
          CallRuns (findFieldStep (paddedLocalOutputTick emitter C E j root parent))
            (some (Padded.initial (compilerGraphTarget j)),.scanning (r.val+1) 0) (record p ord parent.val r) ∧
          Runs (tick C E j root) (.seek (parent.val+1) r.val) out := by
  obtain ⟨C,E,h⟩ := ordinaryPaddedOriginField_exact K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j parent r
  let init : Option (Padded.Phase (slots C E) (capacity C E root.length) (2*j+2)) × UnaryCursor :=
    (some (Padded.initial (compilerGraphTarget j)),.scanning (r.val+1) 0)
  have read := h p ord shallow parent (tableIndex p ord parent.val r)
  obtain ⟨out,path⟩ := resolves_exists p ord (parent.val+1) r
  refine ⟨out,path,read,?_⟩
  apply Runs.more (t := .read parent init)
  · have start (i rank : ℕ) (fit : i < j+1) :
        tick C E j root (.seek (i+1) rank) =
          .next (.read ⟨i,fit⟩ (some (Padded.initial (compilerGraphTarget j)),.scanning (rank+1) 0)) := by
      rw [tick,dite_eq_left fit]
    exact start parent.val r.val parent.isLt
  · apply liftRead C E j root parent read
    intro q ret
    change findFieldStep (paddedLocalOutputTick emitter C E j root parent) q = .return (record p ord parent.val r) at ret
    apply Runs.found
    rcases resolves_positive p ord path with ⟨tag,rfl⟩|⟨tag,rfl⟩
    · have value : (record p ord parent.val r).unpair = (1,(record p ord parent.val r).unpair.2) :=
        Prod.ext tag rfl
      rw [tick,ret]
      change receive parent (record p ord parent.val r) = _
      unfold receive
      rw [value]
      rfl
    · have value : (record p ord parent.val r).unpair = (2,(record p ord parent.val r).unpair.2) :=
        Prod.ext tag rfl
      rw [tick,ret]
      change receive parent (record p ord parent.val r) = _
      unfold receive
      rw [value]
      rfl

/-- Source-computable capacity for the local writer in the walk. -/
def budgetCapacityQuery (C E : ℕ) : Query :=
  paddedPowerQuery (.arithAt .add (paddedViewBoundQuery C E) (smallQuery 2))
    (paddedTableDegree (code C E)+1)

theorem budgetCapacityQuery_eval (C E : ℕ) (root : Input) (i : ℕ) :
    (budgetCapacityQuery C E).eval root i = capacity C E root.length := by
  rw [budgetCapacityQuery,paddedPowerQuery_eval]
  change ((paddedViewBoundQuery C E).eval root i+(smallQuery 2).eval root i)^_ = _
  rw [paddedViewBoundQuery_eval,smallQuery_eval]
  rfl

/-- Charge one padded packet, a runtime round and a constant number of
capacity-bounded scalar cells for the cursor, origin tag and rank. Setup
and the fixed seed query are also included. -/
def walkBudget (C E N j : ℕ) : ℕ :=
  let cap := capacity C E N
  Padded.Packet.bits (slots C E) cap (2*j+2) +
    8*(Nat.clog 2 cap+1) + 2*Nat.clog 2 (2*j+3) +
    ordinaryMergeRoundCount.workspaceBits N + (paddedSizeQuery C E).workspaceBits N +
    (budgetCapacityQuery C E).workspaceBits N + ordinarySeedOldNameQuery.workspaceBits N

/-- The charged register representation is linear in the number of padded
rounds. This is a resource bound on the packet and scalar allocation. -/
theorem walkBudget_le (C E : ℕ) :
    ∃ B, ∀ N j, j ≤ N+1 → walkBudget C E N j ≤ B*(j+1)*Nat.clog 2 (N+2) := by
  obtain ⟨A,capacityBits⟩ := paddedCapacity_wordBits C E
  let d := paddedTableDegree (code C E)+1
  let D := A*d
  let m := slots C E
  let charge := fun q : Query => q.workWords*q.workDegree
  let setup := charge ordinaryMergeRoundCount + charge (paddedSizeQuery C E) +
    charge (budgetCapacityQuery C E) + charge ordinarySeedOldNameQuery
  refine ⟨29+(3*m+11)*D+setup,?_⟩
  intro N j rounds
  let H := Nat.clog 2 (N+2)
  let L := j+1
  let s := 2*j+2
  let sz := paddedViewBound C E N
  let cap := capacity C E N
  let W := Nat.clog 2 cap
  let baseCap := paddedTableCapacity (paddedStage C E) sz
  have hpos : 1 ≤ H := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2
    (show 2^0 < N+2 by omega)
  have hL : 1 ≤ L := by dsimp [L]; omega
  have capLower : sz+2 ≤ baseCap := Nat.le_self_pow (Nat.succ_ne_zero (paddedTableDegree (paddedStage C E))) _
  have word : W ≤ D*H := by
    apply Nat.clog_le_of_le_pow
    calc
      cap = (sz+2)^d := rfl
      _ ≤ baseCap^d := Nat.pow_le_pow_left capLower _
      _ ≤ (2^(A*H))^d := Nat.pow_le_pow_left
        ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
          (Nat.pow_le_pow_right (by decide) (capacityBits N))) _
      _ = 2^(D*H) := by rw [← Nat.pow_mul]; congr 1; dsimp [D]; ring
  have size : s+1 ≤ (N+2)^3 := by
    have twice := Nat.mul_le_mul_right (N+2) (show 2 ≤ N+2 by omega)
    have thrice := Nat.mul_le_mul_right (N+2) twice
    dsimp [s]
    nlinarith
  have address : Nat.clog 2 (s+1) ≤ 3*H := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,Nat.pow_mul]
    exact size.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have graph : Nat.clog 2 s ≤ 3*H := (Nat.clog_mono_right 2 (Nat.le_succ s)).trans address
  have count : s+1 ≤ 3*L := by dsimp [s,L]; omega
  have regs : (s+1)*m+11 ≤ (3*m+11)*L := by nlinarith [Nat.mul_le_mul_right m count]
  have counterBits : (s+1)*Nat.clog 2 s+3*Nat.clog 2 (s+1)+11 ≤ 29*L*H := by
    calc
      _ ≤ (3*L)*(3*H)+3*(3*H)+11 := Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul count graph) (Nat.mul_le_mul_left _ address)) _
      _ ≤ _ := by nlinarith [Nat.mul_le_mul hL hpos,Nat.mul_le_mul_right H hL]
  have setupBits : ordinaryMergeRoundCount.workspaceBits N + (paddedSizeQuery C E).workspaceBits N +
      (budgetCapacityQuery C E).workspaceBits N + ordinarySeedOldNameQuery.workspaceBits N ≤ setup*H := by
    simp only [setup,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Query.workspaceBits_le _ _) (Query.workspaceBits_le _ _))
      (Query.workspaceBits_le _ _)) (Query.workspaceBits_le _ _)
  change (s+1)*Nat.clog 2 s+Nat.clog 2 (s+1)+3+((s+1)*m+3)*W + 8*(W+1)+
    2*Nat.clog 2 (s+1)+ordinaryMergeRoundCount.workspaceBits N+(paddedSizeQuery C E).workspaceBits N+
    (budgetCapacityQuery C E).workspaceBits N+ordinarySeedOldNameQuery.workspaceBits N ≤ _
  calc
    _ = ((s+1)*Nat.clog 2 s+3*Nat.clog 2 (s+1)+11)+((s+1)*m+11)*W+
        (ordinaryMergeRoundCount.workspaceBits N+(paddedSizeQuery C E).workspaceBits N+
         (budgetCapacityQuery C E).workspaceBits N+ordinarySeedOldNameQuery.workspaceBits N) := by ring
    _ ≤ 29*L*H+((3*m+11)*L)*(D*H)+setup*H :=
      Nat.add_le_add (Nat.add_le_add counterBits (Nat.mul_le_mul regs word)) setupBits
    _ ≤ (29+(3*m+11)*D+setup)*L*H := by
      have grow := Nat.mul_le_mul_left setup (Nat.mul_le_mul_right H hL)
      nlinarith

end OriginWalk

end
end DepthReduction.Uniform.TerminalMergeReceiver
