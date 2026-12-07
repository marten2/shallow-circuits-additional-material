module

public import DepthReduction.Uniform.TerminalMergeVirtualOperand
public import DepthReduction.Uniform.TerminalMergeVirtualPair

/-! # A bounded stack for read-only two-view recursion

A local query can read an earlier output or the unary-length frame of two
earlier outputs. The driver stores only lengths, bounded register files and
return addresses. The tape values in its correctness theorem are semantic
objects and are absent from its state.
-/

@[expose] public section

namespace DepthReduction.Uniform.MergeViewDriver

open VirtualOperand TerminalMergeVirtualPair

/-- At stage v, a previous coordinate is strictly below v. An empty
coordinate selects the original immutable input. -/
abbrev Atom (v : ℕ) := Option (Fin v)

inductive View (v : ℕ) where
  | plain (a : Atom v)
  | paired (left right : Atom v)

variable {stages slots cap : ℕ}

def previous (v : Fin stages) (i : Fin v.val) : Fin stages := Fin.castLE v.isLt.le i

def Atom.tape (v : Fin stages) (a : Atom v.val) (root : Input) (out : Fin stages → Input) : Input :=
  match a with
  | none => root
  | some i => out (previous v i)

def View.tape (v : Fin stages) (view : View v.val) (root : Input) (out : Fin stages → Input) : Input :=
  match view with
  | .plain a => a.tape v root out
  | .paired a b => frame (a.tape v root out) (b.tape v root out)

abbrev Cache (stages cap : ℕ) := Fin stages → Fin cap

def Atom.length (v : Fin stages) (a : Atom v.val) (root : Input) (cache : Cache stages cap) : ℕ :=
  match a with
  | none => root.length
  | some i => (cache (previous v i)).val

def View.length (v : Fin stages) (view : View v.val) (root : Input) (cache : Cache stages cap) : ℕ :=
  match view with
  | .plain a => a.length v root cache
  | .paired a b => a.length v root cache+1+a.length v root cache+b.length v root cache

def Cache.ExactBelow (cache : Cache stages cap) (out : Fin stages → Input) (rank : ℕ) : Prop :=
  ∀ v, v.val < rank → (cache v).val = (out v).length

private theorem Atom.length_exact (v : Fin stages) (a : Atom v.val) (root : Input) (cache : Cache stages cap)
    (out : Fin stages → Input) (correct : cache.ExactBelow out v.val) :
    a.length v root cache = (a.tape v root out).length := by
  cases a with
  | none => rfl
  | some i => exact correct (previous v i) i.isLt

theorem View.length_exact (v : Fin stages) (view : View v.val) (root : Input) (cache : Cache stages cap)
    (out : Fin stages → Input) (correct : cache.ExactBelow out v.val) :
    view.length v root cache = (view.tape v root out).length := by
  cases view with
  | plain a => exact a.length_exact v root cache out correct
  | paired a b =>
    simp only [View.length,View.tape,frame_length,a.length_exact v root cache out correct,
      b.length_exact v root cache out correct]

/-- A local input request either reads a known bit or requests one
bounded address of an earlier virtual output. -/
inductive Fetch (v cap : ℕ) where
  | literal (bit : Bool)
  | query (source : Fin v) (position : Fin cap)

def Fetch.read (v : Fin stages) (f : Fetch v.val cap) (out : Fin stages → Input) : Bool :=
  match f with
  | .literal b => b
  | .query u i => (out (previous v u)).read i.val

def Atom.fetch (v : Fin stages) (a : Atom v.val) (root : Input) (i : Fin cap) : Fetch v.val cap :=
  match a with
  | none => .literal (root.read i.val)
  | some u => .query u i

private theorem Atom.fetch_exact (v : Fin stages) (a : Atom v.val) (root : Input) (i : Fin cap)
    (out : Fin stages → Input) : (a.fetch v root i).read v out = (a.tape v root out).read i.val := by
  cases a <;> rfl

/-- Address the unary header and payload using their true offsets. The
subtracted address fits in the same word as the incoming index. -/
def View.fetch (v : Fin stages) (view : View v.val) (root : Input) (cache : Cache stages cap)
    (i : Fin cap) : Fetch v.val cap :=
  match view with
  | .plain a => a.fetch v root i
  | .paired a b =>
    let k := a.length v root cache
    if i.val ≤ k then .literal (decide (i.val < k))
    else if i.val < k+1+k then
      a.fetch v root ⟨i.val-(k+1),(Nat.sub_le ..).trans_lt i.isLt⟩
    else b.fetch v root ⟨i.val-(k+1+k),(Nat.sub_le ..).trans_lt i.isLt⟩

theorem View.fetch_exact (v : Fin stages) (view : View v.val) (root : Input) (cache : Cache stages cap)
    (i : Fin cap) (out : Fin stages → Input) (correct : cache.ExactBelow out v.val) :
    (view.fetch v root cache i).read v out = (view.tape v root out).read i.val := by
  cases view with
  | plain a => exact a.fetch_exact v root i out
  | paired a b =>
    let l := a.tape v root out
    let r := b.tape v root out
    simp only [View.fetch,View.tape,a.length_exact v root cache out correct]
    change (if i.val ≤ l.length then Fetch.literal (decide (i.val < l.length))
      else if i.val < l.length+1+l.length then a.fetch v root ⟨i.val-(l.length+1),_⟩
      else b.fetch v root ⟨i.val-(l.length+1+l.length),_⟩).read v out = (frame l r).read i.val
    split
    · exact (frame_read_header l r i.val ‹i.val ≤ l.length›).symm
    · rename_i after
      split
      · rename_i inside
        rw [Atom.fetch_exact]
        have address : i.val = l.length+1+(i.val-(l.length+1)) := by omega
        conv_rhs => rw [address]
        exact (frame_read_left l r (i.val-(l.length+1)) (by omega)).symm
      · rename_i past
        rw [Atom.fetch_exact]
        have address : i.val = l.length+1+l.length+(i.val-(l.length+1+l.length)) := by omega
        conv_rhs => rw [address]
        exact (frame_read_right l r (i.val-(l.length+1+l.length))).symm

/-- All suspended callers resume strictly above the current stage.
The order proof is erased and the caller ordinal is a bounded word. -/
inductive Callers (slots cap stages : ℕ) : Fin stages → Type where
  | empty (v : Fin stages) : Callers slots cap stages v
  | push {v p : Fin stages} (earlier : v.val < p.val) (regs : Registers slots cap)
      (rest : Callers slots cap stages p) : Callers slots cap stages v

def Callers.depth {v : Fin stages} : Callers slots cap stages v → ℕ
  | .empty _ => 0
  | .push _ _ rest => rest.depth+1

theorem Callers.depth_lt {v : Fin stages} (s : Callers slots cap stages v) :
    v.val+s.depth < stages := by
  induction s with
  | empty v => simp [depth]
  | push earlier regs rest ih => simp only [depth]; omega

structure State (slots cap stages : ℕ) where
  vertex : Fin stages
  task : VirtualOperand.Task slots cap
  stack : Callers slots cap stages vertex

structure Plan (slots cap stages : ℕ) where
  machine : Fin stages → LocalMachine slots cap
  input : (v : Fin stages) → View v.val

def State.enter (v : Fin stages) (r : Request cap) (stack : Callers slots cap stages v) :
    State slots cap stages := ⟨v,.request r,stack⟩

def inputLengthWord (enough : 2 ≤ cap) (n : ℕ) : Fin cap := ⟨n % cap,Nat.mod_lt _ (by omega)⟩

/-- A step either executes one local instruction or changes one active
frame. The only tape examined at runtime is the original input. -/
def step (p : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input) (cache : Cache stages cap)
    (s : State slots cap stages) : Option (State slots cap stages) :=
  match s with
  | ⟨v,.request r,stack⟩ =>
    if VirtualOperand.outOfBounds (cache v) r then some ⟨v,.answered (zeroWord enough),stack⟩
    else some ⟨v,.local ((p.machine v).start (inputLengthWord enough ((p.input v).length v root cache)) r),stack⟩
  | ⟨v,.local regs,stack⟩ =>
    match (p.machine v).step regs with
    | .internal next => some ⟨v,.local next,stack⟩
    | .done value => some ⟨v,.answered value,stack⟩
    | .read i resume =>
      match (p.input v).fetch v root cache i with
      | .literal bit => some ⟨v,.local ((p.machine v).answer resume bit),stack⟩
      | .query j i =>
        some ⟨previous v j,.request (.bit i),.push j.isLt resume stack⟩
  | ⟨_,.answered _,.empty _⟩ => none
  | ⟨_,.answered value,.push (p := parent) _ resume stack⟩ =>
    some ⟨parent,.local ((p.machine parent).answer resume (value.val.testBit 0)),stack⟩

inductive Runs (next : State slots cap stages → Option (State slots cap stages)) :
    State slots cap stages → State slots cap stages → Prop where
  | refl (s) : Runs next s s
  | more {a b c} : next a = some b → Runs next b c → Runs next a c

theorem Runs.trans {next : State slots cap stages → Option (State slots cap stages)}
    {a b c : State slots cap stages} (ab : Runs next a b) (bc : Runs next b c) : Runs next a c := by
  induction ab with
  | refl => exact bc
  | more h _ ih => exact .more h (ih bc)

private theorem local_run (p : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input)
    (cache : Cache stages cap) (out : Fin stages → Input) (v : Fin stages)
    (correct : cache.ExactBelow out v.val) (stack : Callers slots cap stages v)
    (descend : ∀ (j : Fin v.val) (i : Fin cap) (resume : Registers slots cap),
      ∃ value : Fin cap, value.val = ((out (previous v j)).read i.val).toNat ∧
        Runs (step p enough root cache)
          ⟨previous v j,.request (.bit i),.push j.isLt resume stack⟩
          ⟨previous v j,.answered value,.push j.isLt resume stack⟩)
    {regs : Registers slots cap} {value : Fin cap}
    (run : LocalRuns (p.machine v) ((p.input v).tape v root out) regs value) :
    Runs (step p enough root cache) ⟨v,.local regs,stack⟩ ⟨v,.answered value,stack⟩ := by
  induction run with
  | done h => exact .more (by simp [step,h]) (.refl _)
  | internal h _ tail => exact .more (by simp [step,h]) tail
  | @read start i resume value h _ tail =>
    have exactBit := (p.input v).fetch_exact v root cache i out correct
    cases read : (p.input v).fetch v root cache i with
    | literal b =>
      rw [read] at exactBit
      change b = ((p.input v).tape v root out).read i.val at exactBit
      exact .more (by simp [step,h,read,exactBit]) tail
    | query j pos =>
      rw [read] at exactBit
      change (out (previous v j)).read pos.val = ((p.input v).tape v root out).read i.val at exactBit
      obtain ⟨result,answer,trace⟩ := descend j pos resume
      have bit : result.val.testBit 0 = ((p.input v).tape v root out).read i.val := by
        rw [answer,exactBit]
        cases ((p.input v).tape v root out).read i.val <;> rfl
      refine .more (show step p enough root cache ⟨v,.local start,stack⟩ =
        some ⟨previous v j,.request (.bit pos),.push j.isLt resume stack⟩ by simp [step,h,read])
        (trace.trans (.more ?_ tail))
      simp [step,bit]

/-- The fixed local instruction plans realize byte queries, conditional
on their input and output lengths fitting the bounded word. A length
query for the current stage never reads its own cached length. -/
theorem request_exact (p : Plan slots cap stages) (emit : Fin stages → Transducer)
    (ok : Fin stages → Input → Prop)
    (implements : ∀ v, (p.machine v).Realizes (emit v) (ok v)) (enough : 2 ≤ cap)
    (root : Input) (cache : Cache stages cap) (out : Fin stages → Input)
    (spec : ∀ v, out v = (emit v).output ((p.input v).tape v root out))
    (admissible : ∀ v, ok v ((p.input v).tape v root out))
    (inputFits : ∀ v, ((p.input v).tape v root out).length < cap)
    (outputFits : ∀ v, (out v).length < cap)
    (v : Fin stages) (r : Request cap) (stack : Callers slots cap stages v)
    (earlier : cache.ExactBelow out v.val)
    (self : ∀ i, r = .bit i → (cache v).val = (out v).length) :
    ∃ value : Fin cap, value.val = answerAt (out v) r ∧
      Runs (step p enough root cache) ⟨v,.request r,stack⟩ ⟨v,.answered value,stack⟩ := by
  generalize rankEq : v.val = rank
  induction rank using Nat.strong_induction_on generalizing v r with
  | ind rank ih =>
    by_cases outside : VirtualOperand.outOfBounds (cache v) r = true
    · have value : answerAt (out v) r = 0 := by
        cases r with
        | length => simp [VirtualOperand.outOfBounds] at outside
        | bit i =>
          simp [answerAt,Input.read,Nat.not_lt_of_ge (self i rfl ▸ of_decide_eq_true outside)]
      exact ⟨zeroWord enough,value.symm,.more (by simp [step,outside]) (.refl _)⟩
    · let source := (p.input v).tape v root out
      let length := inputLengthWord enough ((p.input v).length v root cache)
      have lengthEq : length.val = source.length := by
        change ((p.input v).length v root cache)%cap = _
        rw [(p.input v).length_exact v root cache out earlier,Nat.mod_eq_of_lt (inputFits v)]
      have valFits : answerAt (out v) r < cap := by
        cases r with
        | length => exact outputFits v
        | bit i => exact (Bool.toNat_le _).trans_lt (by omega)
      have within : ∀ i, r = .bit i → i.val < (out v).length := by
        intro i yes
        subst r
        simpa [VirtualOperand.outOfBounds,self i rfl,not_le] using outside
      obtain ⟨value,run,eq⟩ := implements v source length r lengthEq (admissible v)
        (by rw [← spec v]; exact valFits) (by rw [← spec v]; exact within)
      refine ⟨value,eq.trans (congrArg (fun t => answerAt t r) (spec v).symm),.more
        (b := ⟨v,.local ((p.machine v).start length r),stack⟩)
        (by simp [step,outside,length]) (local_run p enough root cache out v earlier stack ?_ run)⟩
      intro j i resume
      let w := previous v j
      have small : w.val < v.val := j.isLt
      have old : cache.ExactBelow out w.val := fun a ha => earlier a (ha.trans small)
      have known : (cache w).val = (out w).length := earlier w small
      exact ih w.val (rankEq ▸ small) w (.bit i) (.push j.isLt resume stack) old (fun _ _ => known) rfl

/-- Pending initialization recomputes lengths in the same increasing
vertex order used by the graph. The cache starts entirely zero. -/
structure Bootstrap (slots cap stages : ℕ) where
  cache : Cache stages cap
  pending : State slots cap stages

def Bootstrap.initial (enough : 2 ≤ cap) (pos : 0 < stages) : Bootstrap slots cap stages :=
  ⟨fun _ => zeroWord enough, .enter ⟨0,pos⟩ .length (.empty ⟨0,pos⟩)⟩

def Bootstrap.next (p : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input)
    (s : Bootstrap slots cap stages) :
    Option (Except (Bootstrap slots cap stages) (Cache stages cap)) :=
  match step p enough root s.cache s.pending with
  | some pending => some (.error ⟨s.cache,pending⟩)
  | none =>
    match s.pending with
    | ⟨v,.answered value,.empty _⟩ =>
      let cache := Function.update s.cache v value
      if next : v.val+1 < stages then
        some (.error ⟨cache,.enter ⟨v.val+1,next⟩ .length (.empty ⟨v.val+1,next⟩)⟩)
      else some (.ok cache)
    | _ => none

inductive Bootstrap.Finishes (next : Bootstrap slots cap stages →
    Option (Except (Bootstrap slots cap stages) (Cache stages cap))) :
    Bootstrap slots cap stages → Cache stages cap → Prop where
  | last {s cache} : next s = some (.ok cache) → Finishes next s cache
  | more {s s' cache} : next s = some (.error s') → Finishes next s' cache → Finishes next s cache

private theorem Bootstrap.Finishes.lift (p : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input)
    {cache out : Cache stages cap} {a b : State slots cap stages}
    (trace : Runs (step p enough root cache) a b)
    (tail : Bootstrap.Finishes (Bootstrap.next p enough root) ⟨cache,b⟩ out) :
    Bootstrap.Finishes (Bootstrap.next p enough root) ⟨cache,a⟩ out := by
  induction trace with
  | refl => exact tail
  | more h _ ih => exact .more (by simp [Bootstrap.next,h]) (ih tail)

theorem Bootstrap.exact (p : Plan slots cap stages) (emit : Fin stages → Transducer)
    (ok : Fin stages → Input → Prop) (implements : ∀ v, (p.machine v).Realizes (emit v) (ok v))
    (enough : 2 ≤ cap) (root : Input) (out : Fin stages → Input)
    (spec : ∀ v, out v = (emit v).output ((p.input v).tape v root out))
    (admissible : ∀ v, ok v ((p.input v).tape v root out))
    (inputFits : ∀ v, ((p.input v).tape v root out).length < cap)
    (outputFits : ∀ v, (out v).length < cap)
    (pos : 0 < stages) :
    ∃ cache : Cache stages cap,
      Bootstrap.Finishes (Bootstrap.next p enough root) (Bootstrap.initial enough pos) cache ∧
        cache.ExactBelow out stages := by
  suffices next : ∀ (remain : ℕ) (v : Fin stages) (cache : Cache stages cap),
      stages-(v.val+1) = remain → cache.ExactBelow out v.val →
      ∃ output : Cache stages cap, Bootstrap.Finishes (Bootstrap.next p enough root)
        ⟨cache,State.enter v .length (.empty v)⟩ output ∧ output.ExactBelow out stages by
    exact next (stages-1) ⟨0,pos⟩ _ rfl (by intro k h; change k.val < 0 at h; omega)
  intro remain
  induction remain with
  | zero =>
    intro v cache last prior
    obtain ⟨value,e,trace⟩ := request_exact p emit ok implements enough root cache out spec admissible
      inputFits outputFits v .length (.empty v) prior (by intro i h; cases h)
    let filled : Cache stages cap := Function.update cache v value
    have final : ¬v.val+1 < stages := by omega
    refine ⟨filled,Bootstrap.Finishes.lift p enough root trace (.last ?_),?_⟩
    · simp [Bootstrap.next,step,final,filled]
    · intro k fit
      by_cases same : k = v
      · subst k
        simpa [filled,answerAt] using e
      · have diff : k.val ≠ v.val := fun h => same (Fin.ext h)
        simpa [filled,same] using prior k (by omega)
  | succ remain ih =>
    intro v cache active prior
    obtain ⟨value,e,trace⟩ := request_exact p emit ok implements enough root cache out spec admissible
      inputFits outputFits v .length (.empty v) prior (by intro i h; cases h)
    let filled : Cache stages cap := Function.update cache v value
    have more : v.val+1 < stages := by omega
    let w : Fin stages := ⟨v.val+1,more⟩
    have filledExact : filled.ExactBelow out w.val := by
      intro k fit
      by_cases same : k = v
      · subst k
        simpa [filled,answerAt] using e
      · have diff : k.val ≠ v.val := fun h => same (Fin.ext h)
        simpa [filled,same] using prior k (by change k.val < v.val+1 at fit; omega)
    obtain ⟨outCache,rest,exactOut⟩ := ih w filled (by dsimp [w]; omega) filledExact
    refine ⟨outCache,Bootstrap.Finishes.lift p enough root trace (.more ?_ rest),exactOut⟩
    simp [Bootstrap.next,step,more,w,filled]

def Callers.list {v : Fin stages} : Callers slots cap stages v → List (Fin stages × Registers slots cap)
  | .empty _ => []
  | .push (p := v) _ regs tail => (v,regs)::tail.list

/-- Cache bits, saved caller ordinals, fixed sized register files, active
task, and a single write-only output cursor all fit this packet. -/
structure Packet (slots cap stages : ℕ) where
  vertex : BitVec (Nat.clog 2 stages)
  stackDepth : BitVec (Nat.clog 2 (stages+1))
  callers : Fin stages → BitVec (Nat.clog 2 stages)
  savedRegs : Fin stages → Fin slots → BitVec (Nat.clog 2 cap)
  activeRegs : Fin slots → BitVec (Nat.clog 2 cap)
  lengths : Fin stages → BitVec (Nat.clog 2 cap)
  taskTag : BitVec 2
  payload : BitVec (Nat.clog 2 cap)
  outputOffset : BitVec (Nat.clog 2 cap)

def Packet.bits (slots cap stages : ℕ) : ℕ :=
  (stages+1)*Nat.clog 2 stages+Nat.clog 2 (stages+1)+2+
    ((slots+1)*(stages+1)+1)*Nat.clog 2 cap

def State.encode (enough : 2 ≤ cap) (cache : Cache stages cap) (s : State slots cap stages)
    (cursor : Fin cap) : Packet slots cap stages where
  vertex := encodeWord s.vertex
  stackDepth := encodeWord (⟨s.stack.depth,by have lt := s.stack.depth_lt; omega⟩ : Fin (stages+1))
  callers i := encodeWord ((s.stack.list[i.val]?).getD (s.vertex,fun _ => zeroWord enough)).1
  savedRegs i j := encodeWord (((s.stack.list[i.val]?).getD (s.vertex,fun _ => zeroWord enough)).2 j)
  activeRegs i := encodeWord (match s.task with | .local regs => regs i | _ => zeroWord enough)
  lengths i := encodeWord (cache i)
  taskTag := match s.task with
    | .request .length => 0
    | .request (.bit _) => 1
    | .local _ => 2
    | .answered _ => 3
  payload := encodeWord (match s.task with
    | .request (.bit i) | .answered i => i
    | _ => zeroWord enough)
  outputOffset := encodeWord cursor

/-- In a polynomial word capacity the total stack charge grows only
linearly with the number of stage vertices. -/
theorem Packet.bits_le (slots cap stages scale d : ℕ) (fit : cap ≤ (scale+2)^d) :
    Packet.bits slots cap stages ≤ (stages+1)*Nat.clog 2 stages+Nat.clog 2 (stages+1)+2+
      ((slots+1)*(stages+1)+1)*d*Nat.clog 2 (scale+2) := by
  have word : Nat.clog 2 cap ≤ d*Nat.clog 2 (scale+2) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm d,Nat.pow_mul]
    exact fit.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  rw [Packet.bits,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ word) _

/-- Running one target bit at a time leaves the output on its write-only
stream. This state retains only the next offset and the query driver. -/
structure Writer (slots cap stages : ℕ) where
  offset : Fin cap
  pending : State slots cap stages

inductive WriteEvent (slots cap stages : ℕ) where
  | continue (next : Writer slots cap stages)
  | emit (bit : Bool) (next : Option (Writer slots cap stages))

def Writer.initial (enough : 2 ≤ cap) (target : Fin stages) (cache : Cache stages cap) :
    Option (Writer slots cap stages) :=
  if (cache target).val = 0 then none
  else some ⟨zeroWord enough,.enter target (.bit (zeroWord enough)) (.empty target)⟩

def Writer.next (p : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input) (cache : Cache stages cap)
    (target : Fin stages) (s : Writer slots cap stages) : Option (WriteEvent slots cap stages) :=
  match step p enough root cache s.pending with
  | some pending => some (.continue ⟨s.offset,pending⟩)
  | none =>
    match s.pending with
    | ⟨_,.answered value,.empty _⟩ =>
      if live : s.offset.val+1 < (cache target).val then
        let j : Fin cap := ⟨s.offset.val+1,live.trans (cache target).isLt⟩
        some (.emit (value.val.testBit 0) (some ⟨j,.enter target (.bit j) (.empty target)⟩))
      else some (.emit (value.val.testBit 0) none)
    | _ => none

/-- The output list occurs only in a trace proposition. The transition
function cannot read it or retain its prefix. -/
inductive Writer.Writes (next : Writer slots cap stages → Option (WriteEvent slots cap stages)) :
    Option (Writer slots cap stages) → List Bool → Prop where
  | done : Writes next none []
  | next {s t bs} : next s = some (.continue t) → Writes next (some t) bs → Writes next (some s) bs
  | emit {s t b bs} : next s = some (.emit b t) → Writes next t bs → Writes next (some s) (b::bs)

private theorem Writer.Writes.lift (p : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input)
    (cache : Cache stages cap) (target : Fin stages) (i : Fin cap)
    {a b : State slots cap stages} {bs : List Bool}
    (trace : Runs (step p enough root cache) a b)
    (tail : Writer.Writes (Writer.next p enough root cache target) (some ⟨i,b⟩) bs) :
    Writer.Writes (Writer.next p enough root cache target) (some ⟨i,a⟩) bs := by
  induction trace with
  | refl => exact tail
  | more h _ ih => exact .next (by simp [Writer.next,h]) (ih tail)

theorem Writer.exact (p : Plan slots cap stages) (emit : Fin stages → Transducer)
    (ok : Fin stages → Input → Prop) (implements : ∀ v, (p.machine v).Realizes (emit v) (ok v))
    (enough : 2 ≤ cap) (root : Input) (out : Fin stages → Input) (cache : Cache stages cap)
    (spec : ∀ v, out v = (emit v).output ((p.input v).tape v root out))
    (admissible : ∀ v, ok v ((p.input v).tape v root out))
    (inputFits : ∀ v, ((p.input v).tape v root out).length < cap)
    (outputFits : ∀ v, (out v).length < cap)
    (correct : cache.ExactBelow out stages) (target : Fin stages) :
    Writer.Writes (Writer.next p enough root cache target) (Writer.initial enough target cache) (out target).toList := by
  let tape := out target
  have length : (cache target).val = tape.length := correct target target.isLt
  have earlier : cache.ExactBelow out target.val := fun a ha => correct a (ha.trans target.isLt)
  have tail : ∀ j : ℕ, j < tape.length → ∀ i : Fin cap, i.val = j →
      Writer.Writes (Writer.next p enough root cache target)
        (some ⟨i,.enter target (.bit i) (.empty target)⟩) (tape.toList.drop j) := by
    suffices finish : ∀ remain j : ℕ, tape.length-j = remain → j < tape.length → ∀ i : Fin cap, i.val = j →
      Writer.Writes (Writer.next p enough root cache target)
        (some ⟨i,.enter target (.bit i) (.empty target)⟩) (tape.toList.drop j) by
      exact fun j fit i eq => finish _ _ rfl fit i eq
    intro remain
    induction remain with
    | zero => intro j h fit; omega
    | succ remain ih =>
      intro j dist fit i il
      obtain ⟨value,e,trace⟩ := request_exact p emit ok implements enough root cache out spec admissible
        inputFits outputFits target (.bit i) (.empty target) earlier (fun _ _ => length)
      have bit : value.val.testBit 0 = tape.read j := by
        rw [show value.val = (tape.read i.val).toNat from e,il]
        cases tape.read j <;> rfl
      have present : j < tape.toList.length := by simpa [Input.toList] using fit
      have head : tape.toList[j] = tape.read j := by simp [Input.toList,Input.read,fit]
      rw [List.drop_eq_getElem_cons present,head]
      apply Writer.Writes.lift p enough root cache target i trace
      by_cases last : j+1 < tape.length
      · let k : Fin cap := ⟨j+1,last.trans (outputFits target)⟩
        apply Writer.Writes.emit _ (ih _ (by omega) last k rfl)
        simp [Writer.next,step,il,length,last,bit,k]
      · have rest : tape.toList.drop (j+1) = [] :=
          List.drop_eq_nil_of_le (by simpa [Input.toList] using show tape.length ≤ j+1 by omega)
        rw [rest]
        apply Writer.Writes.emit _ .done
        simp [Writer.next,step,il,length,last,bit]
  rw [Writer.initial,length]
  by_cases nil : tape.length = 0
  · rw [ite_eq_left nil,show (out target).toList = [] from List.length_eq_zero_iff.mp
      (by simpa [Input.toList] using nil)]
    exact .done
  · rw [ite_eq_right nil]
    exact tail 0 (by omega) (zeroWord enough) rfl

end DepthReduction.Uniform.MergeViewDriver
