module

public import DepthReduction.Uniform.TerminalNameRank
public import DepthReduction.Uniform.TerminalMergeVirtualQuery

/-! # Replay a suspended native name-rank scan

The checkpoint stores an instruction ordinal. The fixed rank routine
reconstructs the exact suspended instruction from its original flat name
tape and selected occurrence. Proof traces contain states; the replay
itself retains only one routine state and the remaining number of steps.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNameRank.Replay

open VirtualOperand VirtualOperand.Local

set_option backward.isDefEq.respectTransparency false

variable {cap : ℕ} {In Out : Type}

/-- Read one bit only when the routine requests it. A completed routine
has no continuation. -/
def advance (p : Routine cap In Out) (t : Input) (s : p.State) : Option p.State :=
  match p.step s with
  | .internal next => some next
  | .read i resume => some (p.answer resume (t.read i.val))
  | .done _ => none

/-- Restart and finish exactly `remaining` instructions, stopping
before the next one. This recursion is a tail loop. -/
def seek (p : Routine cap In Out) (t : Input) (s : p.State) : ℕ → Option p.State
  | 0 => some s
  | remaining+1 => match advance p t s with
    | none => none
    | some next => seek p t next remaining

/-- The state list is proof data. It does not enter the execution of
`seek`, `advance`, or any read instruction. -/
inductive Complete {State : Type} (next : State → Option State) : State → List State → Prop where
  | stop {s} : next s = none → Complete next s [s]
  | more {s u tail} : next s = some u → Complete next u tail → Complete next s (s::tail)

theorem Complete.unique {State : Type} {next : State → Option State} {s : State} {a b : List State}
    (first : Complete next s a) (second : Complete next s b) : a = b := by
  induction first generalizing b with
  | stop h =>
    cases second with
    | stop => rfl
    | more bad _ => rw [h] at bad; contradiction
  | more h _ ih =>
    cases second with
    | stop bad => rw [h] at bad; contradiction
    | more next tail =>
      have same := Option.some.inj (h.symm.trans next)
      cases same
      rw [ih tail]

theorem Complete.suffix {State : Type} {next : State → Option State} {s : State} {xs : List State}
    (path : Complete next s xs) (u : State) (member : u ∈ xs) :
    ∃ ys : List State, Complete next u ys ∧ ys.length ≤ xs.length := by
  induction path with
  | stop h =>
    have same : u = _ := List.mem_singleton.mp member
    subst u
    exact ⟨_,.stop h,le_rfl⟩
  | more h path ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨_,.more h path,le_rfl⟩
    · obtain ⟨ys,exactYS,small⟩ := ih tail
      exact ⟨ys,exactYS,small.trans (Nat.le_succ _)⟩

/-- A deterministic terminating trace cannot revisit the same full
state. Otherwise a shorter suffix starting there is the same trace. -/
theorem Complete.nodup {State : Type} {next : State → Option State} {s : State} {xs : List State}
    (path : Complete next s xs) : xs.Nodup := by
  induction path with
  | stop => simp
  | @more s u tail h hTail nodup =>
    refine List.nodup_cons.mpr ⟨?_,nodup⟩
    intro repeats
    obtain ⟨ys,exactYS,small⟩ := hTail.suffix s repeats
    have same := exactYS.unique (Complete.more h hTail)
    rw [same,List.length_cons] at small
    omega

theorem Complete.seek_exact (p : Routine cap In Out) (t : Input) {s : p.State} {xs : List p.State}
    (path : Complete (advance p t) s xs) (i : ℕ) (fits : i < xs.length) :
    seek p t s i = some xs[i] := by
  induction path generalizing i with
  | stop h =>
    have zero : i = 0 := by simpa using fits
    subst i
    rfl
  | @more s u tail h hTail ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have inside : i < tail.length := by simp at fits; omega
      simpa only [seek,h,List.getElem_cons_succ] using ih i inside

theorem Complete.card_bound (p : Routine cap In Out) (t : Input) {s : p.State} {xs : List p.State}
    (path : Complete (advance p t) s xs) : xs.length ≤ cap^p.layout.slots := by
  classical
  have inj : Function.Injective p.layout.save := fun a b eq => by
    simpa only [p.layout.reload] using congrArg p.layout.load eq
  have nodup : (xs.map p.layout.save).Nodup := path.nodup.map inj
  have bound := nodup.length_le_card
  simpa only [List.length_map,Fintype.card_fun,Fintype.card_fin] using bound

/-- Recover a complete instruction trace from the checked local runner
specification, including the actual declared return instruction. -/
theorem routine_trace (p : Routine cap In Out) (t : Input) {s : p.State} {result : Out}
    (run : p.Runs t s result) : ∃ xs : List p.State, Complete (advance p t) s xs ∧
      ∃ last : p.State, xs.getLast? = some last ∧ p.step last = .done result := by
  induction run with
  | @done state result h => exact ⟨[state],.stop (by simp [advance,h]),state,rfl,h⟩
  | @internal s u result h _ ih =>
    obtain ⟨xs,trace,final,last,done⟩ := ih
    refine ⟨s::xs,.more (by simp [advance,h]) trace,final,?_,done⟩
    cases xs with
    | nil => simp at last
    | cons hd tail => exact last
  | @read s i u result h _ ih =>
    obtain ⟨xs,trace,final,last,done⟩ := ih
    refine ⟨s::xs,.more (by simp [advance,h]) trace,final,?_,done⟩
    cases xs with
    | nil => simp at last
    | cons hd tail => exact last

/-- The actual code from the name-rank scanner. It is also the primitive
counter underlying the rank-tape serializer. -/
def rankMachine : CounterMachine := ⟨11,2,rankCode⟩

def WordCapacity (length : ℕ) : ℕ := rankMachine.capacity length+1

theorem wordCapacity_enough (length : ℕ) : 2 ≤ WordCapacity length :=
  (rankMachine.capacity_ge_two length).trans (Nat.le_succ _)

def rankRoutine (length : ℕ) : QueryRoutine (WordCapacity length) :=
  counterRoutine (wordCapacity_enough length) rankMachine

/-- No bound or transcript of past reads is stored here. The fixed
layout has finitely many register packets at the given width. -/
def OrdinalCapacity (length : ℕ) : ℕ := (WordCapacity length) ^ (rankRoutine length).layout.slots

def Checkpoint (length : ℕ) := Fin (OrdinalCapacity length)

def checkpointBits (length : ℕ) : ℕ := Nat.clog 2 (OrdinalCapacity length)

def encodeCheckpoint (length : ℕ) (checkpoint : Checkpoint length) : BitVec (checkpointBits length) :=
  encodeWord checkpoint

theorem encodeCheckpoint_injective (length : ℕ) : Function.Injective (encodeCheckpoint length) :=
  encodeWord_injective

theorem checkpointBits_le (length : ℕ) :
    checkpointBits length ≤ (rankRoutine length).layout.slots * (4*Nat.clog 2 (length+2)) := by
  have width : WordCapacity length ≤ (length+2)^4 := by
    change (length+2)^3+1 ≤ (length+2)^4
    rw [show (length+2)^4 = (length+2)^3*(length+2) from rfl,Nat.mul_add]
    have positive : 0 < (length+2)^3 := Nat.pow_pos (by omega)
    omega
  let slots := (rankRoutine length).layout.slots
  apply Nat.clog_le_of_le_pow
  change (WordCapacity length)^slots ≤ 2^(slots*(4*Nat.clog 2 (length+2)))
  calc
    _ ≤ ((length+2)^4)^slots := Nat.pow_le_pow_left width _
    _ ≤ ((2^Nat.clog 2 (length+2))^4)^slots := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _) _
    _ = _ := by
      rw [← Nat.pow_mul,← Nat.pow_mul]
      congr 1
      ac_rfl

/-- Both length and selected occurrence are input parameters, not part of
one replay return record. The selected occurrence is in this flat tape. -/
def rankStartOn (input : Input) (occ : ℕ) : (rankRoutine input.length).State :=
  let length := input.length
  (rankRoutine length).start
    (wrap (wordCapacity_enough length) length,wrap (wordCapacity_enough length) occ)

def rankStart (names : List ℕ) (occ : Fin names.length) : (rankRoutine (nameTape names).length).State :=
  rankStartOn (nameTape names) occ.val

/-- The instruction to issue when a reconstructed state is paused at a read. -/
def requestedRead (p : Routine cap In Out) (s : p.State) : Option (Fin cap × p.State) :=
  match p.step s with
  | .read i k => some (i,k)
  | _ => none

/-- The runtime receives a read-only input view. It can be a reconstructed
virtual tape. No named list or emitted prefix is an argument. -/
def replayReadOn (input : Input) (occ : ℕ) (atIndex : Checkpoint input.length) :
    Option (Fin (WordCapacity input.length) × (rankRoutine input.length).State) :=
  match seek (rankRoutine input.length) input (rankStartOn input occ) atIndex.val with
  | some before => requestedRead (rankRoutine input.length) before
  | none => none

/-- The exact next request and its saved local continuation. Only the
returned bit need cross the virtual-read boundary. -/
def replayRead (names : List ℕ) (occ : Fin names.length) (atIndex : Checkpoint (nameTape names).length) :
    Option (Fin (WordCapacity (nameTape names).length) × (rankRoutine (nameTape names).length).State) :=
  replayReadOn (nameTape names) occ.val atIndex

def replayReplyOn (input : Input) (occ : ℕ) (atIndex : Checkpoint input.length) :
    Option (Bool × (rankRoutine input.length).State) := do
  let p := rankRoutine input.length
  let (i,k) ← replayReadOn input occ atIndex
  let bit := input.read i.val
  pure (bit,p.answer k bit)

def replayReply (names : List ℕ) (occ : Fin names.length) (atIndex : Checkpoint (nameTape names).length) :
    Option (Bool × (rankRoutine (nameTape names).length).State) :=
  replayReplyOn (nameTape names) occ.val atIndex

theorem nameTape_occurs_length (names : List ℕ) : names.length ≤ (nameTape names).length := by
  simp [nameTape,Input.ofList,CircuitCode.putList,CircuitCode.putNat]

/-- The actual local code terminates and the final primitive instruction
returns the same rank as the manuscript tape query. -/
theorem rank_complete (names : List ℕ) (occ : Fin names.length) :
    let input := nameTape names
    let p := rankRoutine input.length
    ∃ (xs : List p.State) (result : Fin (WordCapacity input.length)),
      Complete (advance p input) (rankStart names occ) xs ∧
      (∃ last : p.State, xs.getLast? = some last ∧ p.step last = .done result) ∧
      result.val = names.dedup.idxOf (names.get occ) := by
  let input := nameTape names
  let p := rankRoutine input.length
  let enough := wordCapacity_enough input.length
  have fit : rankMachine.capacity input.length < WordCapacity input.length := Nat.lt_succ_self _
  have tLen : input.length < WordCapacity input.length := by
    change input.length < (input.length+2)^3+1
    have big : input.length+2 ≤ (input.length+2)^3 := Nat.le_self_pow (by decide) _
    omega
  let n := wrap enough input.length
  let i := wrap enough occ.val
  have iFits : occ.val < WordCapacity input.length := occ.isLt.trans_le (nameTape_occurs_length names) |>.trans tLen
  have nExact : n.val = input.length := Nat.mod_eq_of_lt tLen
  have iExact : i.val = occ.val := Nat.mod_eq_of_lt iFits
  obtain ⟨v,run,eq⟩ := counterRoutine_exact enough rankMachine input n i nExact fit
  obtain ⟨xs,trace,final⟩ := routine_trace p input run
  refine ⟨xs,v,trace,final,?_⟩
  rw [eq,iExact]
  exact nameRankQuery_eval names occ

/-- For every actual suspended read, replay reconstructs its exact
instruction address and continuation. The bit returned to the resume
instruction is the bit at that same address of the flat literal tape. -/
theorem suspendedRank_replay (names : List ℕ) (occ : Fin names.length)
    {xs : List (rankRoutine (nameTape names).length).State}
    (trace : Complete (advance (rankRoutine (nameTape names).length) (nameTape names)) (rankStart names occ) xs)
    (i : Fin xs.length) (request : Fin (WordCapacity (nameTape names).length))
    (continuation : (rankRoutine (nameTape names).length).State)
    (read : (rankRoutine (nameTape names).length).step (xs.get i) = .read request continuation) :
    ∃ cp : Checkpoint (nameTape names).length, cp.val = i.val ∧
      replayRead names occ cp = some (request,continuation) ∧
      replayReply names occ cp = some ((nameTape names).read request.val,
        (rankRoutine (nameTape names).length).answer continuation ((nameTape names).read request.val)) := by
  let cp : Checkpoint (nameTape names).length := ⟨i.val,i.isLt.trans_le (trace.card_bound _ _)⟩
  have exactSeek := trace.seek_exact (rankRoutine (nameTape names).length) (nameTape names) i.val i.isLt
  have req : replayRead names occ cp = some (request,continuation) := by
    change replayReadOn (nameTape names) occ.val cp = _
    dsimp only [replayReadOn]
    rw [show (rankStartOn (nameTape names) occ.val) = rankStart names occ from rfl,show cp.val = i.val from rfl,exactSeek]
    rw [show xs[i.val] = xs.get i from rfl]
    change requestedRead (rankRoutine (nameTape names).length) (xs.get i) = _
    rw [requestedRead,read]
  refine ⟨cp,rfl,req,?_⟩
  change replayReplyOn (nameTape names) occ.val cp = _
  unfold replayReplyOn
  rw [← show replayRead names occ cp = replayReadOn (nameTape names) occ.val cp from rfl,req]
  rfl

/-- Execute the first actual local instruction after accepting the bit.
The instruction has the same branch tag, request and result as the one
in the uninterrupted run. -/
def replayNextOn (input : Input) (occ : ℕ) (cp : Checkpoint input.length) :
    Option (Bool × Pulse (WordCapacity input.length)
      (rankRoutine input.length).State (Fin (WordCapacity input.length))) :=
  (replayReplyOn input occ cp).map fun x => (x.1,(rankRoutine input.length).step x.2)

def replayNext (names : List ℕ) (occ : Fin names.length) (cp : Checkpoint (nameTape names).length) :
    Option (Bool × Pulse (WordCapacity (nameTape names).length)
      (rankRoutine (nameTape names).length).State (Fin (WordCapacity (nameTape names).length))) :=
  replayNextOn (nameTape names) occ.val cp

theorem suspendedRank_next (names : List ℕ) (occ : Fin names.length)
    {xs : List (rankRoutine (nameTape names).length).State}
    (trace : Complete (advance (rankRoutine (nameTape names).length) (nameTape names)) (rankStart names occ) xs)
    (i : Fin xs.length) (request : Fin (WordCapacity (nameTape names).length))
    (continuation : (rankRoutine (nameTape names).length).State)
    (read : (rankRoutine (nameTape names).length).step (xs.get i) = .read request continuation) :
    let t := nameTape names
    let p := rankRoutine t.length
    let bit := t.read request.val
    ∃ cp : Checkpoint t.length, cp.val = i.val ∧
      replayNext names occ cp = some (bit,p.step (p.answer continuation bit)) := by
  obtain ⟨cp,index,_,reply⟩ := suspendedRank_replay names occ trace i request continuation read
  exact ⟨cp,index,by simp [replayNext,replayNextOn,← show replayReply names occ cp = replayReplyOn (nameTape names) occ.val cp from rfl,reply]⟩

end DepthReduction.Uniform.TerminalNameRank.Replay
