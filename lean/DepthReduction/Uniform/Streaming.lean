module

public import DepthReduction.Uniform.Logspace

/-! # Write-only execution of bounded transducers

The streaming driver keeps a length and a cursor, both stored in bounded
words. A step returns one output bit and its next state. The list of bits
in the trace is an observer's record and is never used by a transition.
-/

@[expose] public section

namespace DepthReduction.Uniform.Input

/-- The final head position is the end marker. A tape read implementation
only needs the current head position and the bounded requested index. -/
def Head (t : Input) := Fin (t.length + 1)

def headStart (t : Input) : t.Head := ⟨0, by omega⟩

def headRight (t : Input) (h : t.Head) : t.Head :=
  ⟨min (h.val + 1) t.length, (min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩

def readHead (t : Input) (h : t.Head) : Bool :=
  if inside : h.val < t.length then t.bit ⟨h.val, inside⟩ else false

theorem headRight_iterate_val (t : Input) (steps : ℕ) :
    ((t.headRight)^[steps] t.headStart).val = min steps t.length := by
  induction steps with
  | zero =>
    change 0 = min 0 t.length
    simp
  | succ steps ih =>
    rw [Function.iterate_succ_apply']
    change min (((t.headRight)^[steps] t.headStart).val + 1) t.length =
      min (steps + 1) t.length
    rw [ih]
    omega

/-- Indexed reads can be implemented on a sequential read-only tape,
stopping at the end marker. The implementation never retains a prefix
of the tape. -/
theorem read_via_head (t : Input) (i : ℕ) :
    t.readHead ((t.headRight)^[min i t.length] t.headStart) = t.read i := by
  unfold readHead read
  rw [headRight_iterate_val, min_assoc, min_self]
  by_cases h : i < t.length
  · simp [min_eq_left h.le]
  · simp [min_eq_right (Nat.le_of_not_gt h), h]

/-- The head counter includes the end marker and has a binary
representation with logarithmic width. -/
theorem head_fits_word (t : Input) (h : t.Head) :
    h.val < 2 ^ Nat.clog 2 (t.length + 1) :=
  h.isLt.trans_le (Nat.le_pow_clog (by decide) _)

end DepthReduction.Uniform.Input

namespace DepthReduction.Uniform.Transducer

def streamCapacity (m : Transducer) (n : ℕ) : ℕ :=
  (n + 2) ^ m.lengthQuery.outputDegree

def streamWordBits (m : Transducer) (n : ℕ) : ℕ :=
  Nat.clog 2 (m.streamCapacity n)

/-- The only driver state between query calls. In particular the state
does not include the previously emitted output. -/
structure StreamState (m : Transducer) (t : Input) where
  limit : Fin (m.streamCapacity t.length)
  position : Fin (m.streamCapacity t.length)
  within : position.val ≤ limit.val

def initial (m : Transducer) (t : Input) : m.StreamState t :=
  ⟨⟨(m.output t).length, m.output_length_lt t⟩,
    ⟨0, Nat.pow_pos (by omega)⟩, Nat.zero_le _⟩

namespace StreamState

variable {m : Transducer} {t : Input}

def done (s : m.StreamState t) : Prop := s.position.val = s.limit.val

def encode (s : m.StreamState t) :
    BitVec (m.streamWordBits t.length) × BitVec (m.streamWordBits t.length) :=
  (encodeWord s.limit, encodeWord s.position)

theorem encode_injective : Function.Injective (@encode m t) := by
  intro a b h
  obtain ⟨l, i, _⟩ := a
  obtain ⟨l', i', _⟩ := b
  have hl : l = l' := encodeWord_injective (congrArg Prod.fst h)
  have hi : i = i' := encodeWord_injective (congrArg Prod.snd h)
  subst l'
  subst i'
  rfl

def next (s : m.StreamState t) (h : s.position.val < s.limit.val) : m.StreamState t :=
  ⟨s.limit, ⟨s.position.val + 1, (Nat.succ_le_of_lt h).trans_lt s.limit.isLt⟩,
    Nat.succ_le_of_lt h⟩

/-- Output is delivered to the caller as a write event. The previous
output is absent from the step's input. -/
def step (s : m.StreamState t) : Option (Bool × m.StreamState t) :=
  if h : s.position.val < s.limit.val then
    some ((m.bitQuery.eval t s.position.val).testBit 0, s.next h)
  else none

@[simp] theorem step_eq_none (s : m.StreamState t) : s.step = none ↔ s.done := by
  unfold step done
  split
  · rename_i h
    simp [ne_of_lt h]
  · rename_i h
    simp [Nat.le_antisymm s.within (Nat.le_of_not_gt h)]

theorem step_spec {a b : m.StreamState t} {v : Bool} (h : a.step = some (v, b)) :
    b.limit = a.limit ∧ b.position.val = a.position.val + 1 ∧
      v = (m.bitQuery.eval t a.position.val).testBit 0 := by
  unfold step at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl, rfl⟩
  · simp at h

end StreamState

/-- The write trace is a relation on driver states. Its bit list is
observable evidence and does not enter any call to `StreamState.step`. -/
inductive Writes (m : Transducer) (t : Input) :
    m.StreamState t → List Bool → m.StreamState t → Prop where
  | nil (s : m.StreamState t) : Writes m t s [] s
  | cons {s a f : m.StreamState t} {v : Bool} {rest : List Bool} :
      s.step = some (v, a) → Writes m t a rest f → Writes m t s (v :: rest) f

namespace Writes

variable {m : Transducer} {t : Input}

theorem positions {s f : m.StreamState t} {out : List Bool} (h : Writes m t s out f) :
    f.limit = s.limit ∧ f.position.val = s.position.val + out.length := by
  induction h with
  | nil => simp
  | cons step tail ih =>
    have one := StreamState.step_spec step
    exact ⟨ih.1.trans one.1, by simp only [List.length_cons]; omega⟩

/-- The next position only depends on the previous position. The output
prefix is the consecutive slice of the query, including for a resumed
driver state. -/
theorem bit_at {s f : m.StreamState t} {out : List Bool} (h : Writes m t s out f)
    (i : Fin out.length) :
    out.get i = (m.bitQuery.eval t (s.position.val + i.val)).testBit 0 := by
  induction h with
  | nil => exact Fin.elim0 i
  | @cons s a f v rest step tail ih =>
    have hs := StreamState.step_spec step
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [List.get_cons_zero, Fin.val_zero, Nat.add_zero] using hs.2.2
    · change rest.get j = (m.bitQuery.eval t (s.position.val + (j.val + 1))).testBit 0
      rw [ih j]
      exact congrArg (fun k => (m.bitQuery.eval t k).testBit 0) (by omega)

/-- Every state has a complete deterministic write trace, including
zero-length output. The induction counter bounds the remaining writes. -/
theorem terminates (s : m.StreamState t) :
    ∃ out f, Writes m t s out f ∧ f.done := by
  suffices ∀ k, ∀ a : m.StreamState t, a.limit.val - a.position.val = k →
      ∃ out f, Writes m t a out f ∧ f.done by
    exact this _ s rfl
  intro k
  induction k with
  | zero =>
    intro a eq
    exact ⟨[], a, .nil a, Nat.le_antisymm a.within (by omega)⟩
  | succ k ih =>
    intro a eq
    have advance : a.position.val < a.limit.val := by omega
    let b := a.next advance
    have nextEq : b.limit.val - b.position.val = k := by
      change a.limit.val - (a.position.val + 1) = k
      omega
    obtain ⟨out, f, tail, done⟩ := ih b nextEq
    exact ⟨(m.bitQuery.eval t a.position.val).testBit 0 :: out, f,
      .cons (by simp [StreamState.step, advance, b]) tail, done⟩

theorem length_le {s f : m.StreamState t} {out : List Bool} (h : Writes m t s out f) :
    out.length ≤ s.limit.val - s.position.val := by
  have hs := h.positions
  have limit := congrArg Fin.val hs.1
  have within := f.within
  omega

theorem initial_length_lt {f : m.StreamState t} {out : List Bool}
    (h : Writes m t (m.initial t) out f) : out.length < m.streamCapacity t.length := by
  have length := h.length_le
  change out.length ≤ (m.output t).length - 0 at length
  exact (length.trans (Nat.sub_le _ _)).trans_lt (m.output_length_lt t)

/-- Starting at position zero and running to completion observes exactly
the specified output. The proof compares at each emitted position. -/
theorem output_eq {f : m.StreamState t} {out : List Bool}
    (h : Writes m t (m.initial t) out f) (done : f.done) :
    out = (m.output t).toList := by
  have hs := h.positions
  have limit := congrArg Fin.val hs.1
  have pos := hs.2
  have length : out.length = (m.output t).length := by
    change f.limit.val = (m.output t).length at limit
    change f.position.val = 0 + out.length at pos
    change f.position.val = f.limit.val at done
    omega
  apply List.ext_get
  · simpa [Input.toList] using length
  · intro i hOut hEq
    simpa [initial, Input.toList, Transducer.output] using h.bit_at ⟨i, hOut⟩

end Writes

/-- Instantiate the driver with two explicit words in addition to the
length and bit query workspaces. -/
def streamingWorkspaceBits (m : Transducer) (n : ℕ) : ℕ :=
  m.workspaceBits n + m.streamWordBits n

theorem streamingWorkspaceBits_le (m : Transducer) (n : ℕ) :
    m.streamingWorkspaceBits n ≤
      (m.lengthQuery.workWords * m.lengthQuery.workDegree +
        m.bitQuery.workWords * m.bitQuery.workDegree + 2 * m.lengthQuery.outputDegree) *
        Nat.clog 2 (n + 2) := by
  have word : m.streamWordBits n ≤ m.lengthQuery.outputDegree * Nat.clog 2 (n + 2) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm m.lengthQuery.outputDegree, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  have total := Nat.add_le_add (m.workspaceBits_le n) word
  simp only [streamingWorkspaceBits, Nat.add_mul, Nat.two_mul] at total ⊢
  omega

/-- During composition, the original-input budget covers the streaming
driver on the virtual tape and the work for both of its oracle queries.
This accounts for the retained caller state during a virtual read. -/
theorem comp_streaming_workspace (outer inner : Transducer) (t : Input) :
    outer.streamingWorkspaceBits (inner.output t).length +
      inner.lengthQuery.workspaceBits t.length + inner.bitQuery.workspaceBits t.length ≤
        (outer.comp inner).streamingWorkspaceBits t.length := by
  have len := Query.pullback_workspace_le outer.lengthQuery inner.lengthQuery inner.bitQuery t
  have bit := Query.pullback_workspace_le outer.bitQuery inner.lengthQuery inner.bitQuery t
  have words : outer.streamWordBits (inner.output t).length ≤
      (outer.comp inner).streamWordBits t.length := by
    apply Nat.clog_mono_right
    let e := inner.lengthQuery.outputDegree
    have small : (inner.output t).length < (t.length + 2) ^ e := inner.output_length_lt t
    have positive : 0 < (t.length + 2) ^ e := Nat.pow_pos (by omega)
    have grows : (inner.output t).length + 2 ≤ (t.length + 2) ^ (e + 1) := by
      rw [Nat.pow_succ, Nat.mul_add]
      omega
    change ((inner.output t).length + 2) ^ outer.lengthQuery.outputDegree ≤
      (t.length + 2) ^ ((e + 1) * outer.lengthQuery.outputDegree)
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left grows _
  change outer.lengthQuery.workspaceBits (inner.output t).length +
      inner.lengthQuery.workspaceBits t.length + inner.bitQuery.workspaceBits t.length ≤
    (outer.comp inner).lengthQuery.workspaceBits t.length at len
  change outer.bitQuery.workspaceBits (inner.output t).length +
      inner.lengthQuery.workspaceBits t.length + inner.bitQuery.workspaceBits t.length ≤
    (outer.comp inner).bitQuery.workspaceBits t.length at bit
  simp only [streamingWorkspaceBits, workspaceBits, streamWordBits, streamCapacity] at words ⊢
  omega

/-- Every composed execution has a finite write-only trace against the
original input. Its terminal output agrees with sequential functional
composition, with no materialized inner tape in the machine state. -/
theorem comp_streams (outer inner : Transducer) (t : Input) :
    ∃ f, Writes (outer.comp inner) t ((outer.comp inner).initial t)
      ((outer.output (inner.output t)).toList) f ∧ f.done := by
  obtain ⟨out, f, h, done⟩ := Writes.terminates ((outer.comp inner).initial t)
  have eq := h.output_eq done
  rw [comp_output] at eq
  exact ⟨f, eq ▸ h, done⟩

end DepthReduction.Uniform.Transducer
