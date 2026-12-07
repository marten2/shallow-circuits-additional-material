module

public import DepthReduction.Uniform.ShorCarryLookaheadFlagEmit
public import DepthReduction.Uniform.ShorCarryLookaheadFactorEmit
public import DepthReduction.Uniform.ShorCarryLookaheadReadout
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Uniform.SerializedCircuitSerial

/-! # Source-derived common chart for carry lookahead

The chart has five flag-preparation banks (including the three logical
words), two pad ports, the literal copies, the term bits, and any work of
the conjunction stage. The forward and reverse outer clocks are both
emitted directly from the word length.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookahead

open Circuit CircuitCode ShorUniform
open ShorFrameSerial TerminalSeedSerialize TerminalSource
open ShorWideCorrectionTape ShorParityEmit SerializedCircuitRoute SerializedCircuitSerial

noncomputable section

abbrev termBase (n : ℕ) := 5*n+2+factorWidth n
abbrev joinWidth (n s : ℕ) := termBase n+n*n+s

abbrev conjunctionWidth (n s : ℕ) := factorWidth n+n*n+s

/-- The AND producer sees only factor rows, term bits and its own scratch.
It has no ports on the adder inputs, flags, or output word. -/
def conjunctionPorts (n s : ℕ) : Fin (conjunctionWidth n s) ↪ Fin (joinWidth n s) where
  toFun j := ⟨5*n+2+j.val, by
    have := j.isLt
    simp only [conjunctionWidth,joinWidth,termBase] at *
    omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have h' := congrArg Fin.val h
    dsimp at h'
    omega

def joinedFlagPorts (n s : ℕ) : Fin (5*n) ↪ Fin (joinWidth n s) where
  toFun j := j.castLE (by simp only [joinWidth,termBase]; omega)
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : Fin (joinWidth n s) => z.val) h

def padPort (n s : ℕ) : Fin 1 ↪ Fin (joinWidth n s) where
  toFun j := ⟨5*n+1+j.val, by have := j.isLt; simp only [joinWidth,termBase]; omega⟩
  inj' := by intro i j h; apply Fin.ext; have h' := congrArg Fin.val h; dsimp at h'; omega

def factorPorts (n s : ℕ) : Fin (inputWidth n+factorWidth n) ↪ Fin (joinWidth n s) where
  toFun j := ⟨3*n+j.val, by
    have hj := j.isLt
    simp only [inputWidth] at hj
    simp only [joinWidth,termBase]
    omega⟩
  inj' := by intro i j h; apply Fin.ext; have h' := congrArg Fin.val h; dsimp at h'; omega

def readoutAddress (n j : ℕ) : ℕ :=
  if j < n then 4*n+j else if j < n+n*n then termBase n+(j-n) else 2*n+(j-(n+n*n))

def readoutPorts (n s : ℕ) : Fin (readoutWidth n) ↪ Fin (joinWidth n s) where
  toFun j := ⟨readoutAddress n j.val, by
    have hj := j.isLt
    simp only [readoutWidth] at hj
    simp only [joinWidth,readoutAddress]
    split
    · simp only [termBase]; omega
    · split
      · omega
      · simp only [termBase]; omega⟩
  inj' := by
    intro a b h
    have h' := congrArg Fin.val h
    change readoutAddress n a.val = readoutAddress n b.val at h'
    unfold readoutAddress at h'
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    simp only [readoutWidth] at ha hb
    by_cases h₁ : a.val < n <;> by_cases h₂ : b.val < n <;>
      by_cases h₃ : a.val < n+n*n <;> by_cases h₄ : b.val < n+n*n <;>
      simp only [h₁,h₂,h₃,h₄,ite_true,ite_false,termBase] at h' <;> omega

private def N := smallQuery
private def len : Query := .counter ⟨0,0,.set 0 .length⟩
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def choose (a b yes no : Query) : Query := chooseQuery (lessQuery a b) yes no

private theorem len_eval (t : Input) (i : ℕ) : len.eval t i = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

private theorem choose_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (choose a b yes no).eval t i =
      if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  have bit : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [choose,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
  split <;> simp_all

private def rows := mul len len
private def flags := mul (N 5) len
private def termStart := add (add flags (N 2)) (mul rows (add len (N 1)))

/-- The extra work dimension is computed by the same source query as
the conjunction bank. -/
@[no_expose] def joinSize (scratch : Query) : Query := add (add termStart rows) scratch

theorem joinSize_eval (scratch : Query) (t : Input) (s : ℕ)
    (hs : ∀ i, scratch.eval t i = s) (i : ℕ) :
    (joinSize scratch).eval t i = joinWidth t.length s := by
  simp [joinSize,termStart,flags,rows,add,mul,N,Query.eval,Arith.eval,len_eval,hs]

private def readoutAt (q : Query) : Query :=
  let endTerms := add len rows
  choose q len (add (mul (N 4) len) q)
    (choose q endTerms (add termStart (sub q len)) (add (mul (N 2) len) (sub q endTerms)))

private theorem readoutAt_eval (q : Query) (t : Input) (i : ℕ) :
    (readoutAt q).eval t i = readoutAddress t.length (q.eval t i) := by
  simp [readoutAt,readoutAddress,choose_eval,termStart,flags,rows,add,sub,mul,N,
    Query.eval,Arith.eval,len_eval]

private def bounded (w : Query) (f : Query → Query) (q : Query) : Query :=
  choose (f q) w (f q) (N 0)

/-- Route a checked local stream into the common chart, retaining only
valid physical addresses. -/
private theorem bounded_read (m : Transducer) (scratch : Query) (f : Query → Query)
    (t : Input) (s : ℕ) (c : CircuitCode) (addr : ℕ → ℕ) (p : Program (Fin c.width))
    (e : Fin c.width ↪ Fin (joinWidth t.length s))
    (hs : ∀ i, scratch.eval t i = s)
    (eval : ∀ q i, (f q).eval t i = addr (q.eval t i))
    (agree : ∀ j, addr j.val = (e j).val)
    (out : m.output t = Input.ofList c.bits) (dec : c.decode = some p) :
    read ((routeCircuit m (joinSize scratch) (bounded (joinSize scratch) f)).output t).toList =
      some ⟨_,p.map (Layer.rename e)⟩ := by
  let w := joinWidth t.length s
  let route := fun j => if addr j < w then addr j else 0
  apply routeCircuit_read m (joinSize scratch) _ t c w route p e out (joinSize_eval scratch t s hs)
  · intro q i
    simp [bounded,choose_eval,joinSize_eval scratch t s hs,eval,route,w,N,smallQuery_eval]
  · intro j _
    unfold route
    split <;> omega
  · intro j
    have fit : addr j.val < w := agree j ▸ (e j).isLt
    exact (ite_eq_left fit).trans (agree j)
  · exact dec

private def conjunctionAt (q : Query) := add (add flags (N 2)) q

/-- Relocate a locally numbered conjunction producer into the physical
adder chart without assuming an oracle for its bytes. -/
@[no_expose] def emitPlacedConjunction (scratch : Query) (conjunction : Transducer) : Transducer :=
  routeCircuit conjunction (joinSize scratch) (bounded (joinSize scratch) conjunctionAt)

theorem emitPlacedConjunction_read (scratch : Query) (conjunction : Transducer) (t : Input)
    (s : ℕ) (hs : ∀ i, scratch.eval t i = s) (c : CircuitCode)
    (hc : c.width = conjunctionWidth t.length s) (p : Program (Fin c.width))
    (bytes : conjunction.output t = Input.ofList c.bits) (dec : c.decode = some p) :
    read ((emitPlacedConjunction scratch conjunction).output t).toList =
      some ⟨_,p.map (Layer.rename ((finCongr hc).toEmbedding.trans (conjunctionPorts t.length s)))⟩ := by
  apply bounded_read _ _ _ t s c (fun j => 5*t.length+2+j) p _ hs
  · intro q i
    simp [conjunctionAt,flags,add,mul,N,Query.eval,Arith.eval,len_eval]
  · intro j
    rfl
  · exact bytes
  · exact dec


private def factorAt (q : Query) := add (mul (N 3) len) q
private def padAt (q : Query) := add (add flags (N 1)) q

def placedFlags (n s : ℕ) := (flagProgram n).map (Layer.rename (joinedFlagPorts n s))
def placedPad (n s : ℕ) :=
  (NativePauli.program (fun _ : Fin 1 => true) (fun _ => false)).map (Layer.rename (padPort n s))
def placedFactors (n s : ℕ) := (factorProgram n).map (Layer.rename (factorPorts n s))
def placedReadout (n s : ℕ) := (addReadoutProgram n).map (Layer.rename (readoutPorts n s))

@[no_expose] def emitPlacedFlags (scratch : Query) :=
  routeCircuit emitFlags (joinSize scratch) (bounded (joinSize scratch) id)
@[no_expose] def emitPlacedPad (scratch : Query) :=
  routeCircuit (emitAllX (N 1)) (joinSize scratch) (bounded (joinSize scratch) padAt)
@[no_expose] def emitPlacedFactors (scratch : Query) :=
  routeCircuit emitFactors (joinSize scratch) (bounded (joinSize scratch) factorAt)
@[no_expose] def emitPlacedReadout (scratch : Query) :=
  routeCircuit emitAddReadout (joinSize scratch) (bounded (joinSize scratch) readoutAt)

theorem emitPlacedFlags_read (scratch : Query) (t : Input) (s : ℕ) (hs : ∀ i, scratch.eval t i = s) :
    read ((emitPlacedFlags scratch).output t).toList = some ⟨_,placedFlags t.length s⟩ := by
  exact bounded_read _ _ _ t s (encode (flagProgram t.length)) id _ (joinedFlagPorts t.length s)
    hs (fun _ _ => rfl) (fun _ => rfl) (by rw [emitFlags_output,flagCode_encode]) (decode_encode _)

theorem emitPlacedPad_read (scratch : Query) (t : Input) (s : ℕ) (hs : ∀ i, scratch.eval t i = s) :
    read ((emitPlacedPad scratch).output t).toList = some ⟨_,placedPad t.length s⟩ := by
  apply bounded_read _ _ _ t s (encode (NativePauli.program (fun _ : Fin 1 => true) (fun _ => false)))
    (fun j => 5*t.length+1+j) _ (padPort t.length s) hs
  · intro q i
    simp [padAt,flags,add,mul,N,Query.eval,Arith.eval,len_eval]
  · intro j
    rfl
  · apply emitAllX_output _ _ _ (smallQuery_eval 1 _ _)
    have h : 2^4 ≤ (t.length+2)^4 := Nat.pow_le_pow_left (by omega) _
    omega
  · exact decode_encode _

theorem emitPlacedFactors_read (scratch : Query) (t : Input) (s : ℕ) (hs : ∀ i, scratch.eval t i = s) :
    read ((emitPlacedFactors scratch).output t).toList = some ⟨_,placedFactors t.length s⟩ := by
  apply bounded_read _ _ _ t s (encode (factorProgram t.length)) (3*t.length+·) _
    (factorPorts t.length s) hs
  · intro q i
    simp [factorAt,add,mul,N,Query.eval,Arith.eval,len_eval]
  · intro j
    rfl
  · exact emitFactors_output t
  · exact decode_encode _

theorem emitPlacedReadout_read (scratch : Query) (t : Input) (s : ℕ) (hs : ∀ i, scratch.eval t i = s) :
    read ((emitPlacedReadout scratch).output t).toList = some ⟨_,placedReadout t.length s⟩ := by
  exact bounded_read _ _ _ t s (addReadoutCode t.length) (readoutAddress t.length) _
    (readoutPorts t.length s) hs (fun _ _ => readoutAt_eval ..) (fun _ => rfl)
    (emitAddReadout_output t) (addReadoutCode_decode _)

/-- The only supplied stream is the actual row-conjunction stage, already
occupying the common chart. The same XOR-write is used again to erase
the term bits after the readout. -/
@[no_expose] def emitJoin (scratch : Query) (conjunction : Transducer) : Transducer :=
  serialGen (emitPlacedFlags scratch) <|
  serialGen (emitPlacedPad scratch) <|
  serialGen (emitPlacedFactors scratch) <|
  serialGen conjunction <|
  serialGen (emitPlacedReadout scratch) <|
  serialGen conjunction <|
  serialGen (emitPlacedFactors scratch) <|
  serialGen (emitPlacedPad scratch) (emitPlacedFlags scratch)

def joinProgram (n s : ℕ) (conjunction : Program (Fin (joinWidth n s))) :
    Program (Fin (joinWidth n s)) :=
  placedFlags n s ++ (placedPad n s ++ (placedFactors n s ++
    (conjunction ++ (placedReadout n s ++ (conjunction ++ (placedFactors n s ++
      (placedPad n s ++ placedFlags n s)))))))

theorem emitJoin_read (scratch : Query) (conjunction : Transducer) (t : Input) (s : ℕ)
    (hs : ∀ i, scratch.eval t i = s) (p : Program (Fin (joinWidth t.length s)))
    (hp : read (conjunction.output t).toList = some ⟨_,p⟩) :
    read ((emitJoin scratch conjunction).output t).toList = some ⟨_,joinProgram t.length s p⟩ := by
  exact serialGen_read _ _ _ _ _ _ (emitPlacedFlags_read scratch t s hs) <|
    serialGen_read _ _ _ _ _ _ (emitPlacedPad_read scratch t s hs) <|
    serialGen_read _ _ _ _ _ _ (emitPlacedFactors_read scratch t s hs) <|
    serialGen_read _ _ _ _ _ _ hp <|
    serialGen_read _ _ _ _ _ _ (emitPlacedReadout_read scratch t s hs) <|
    serialGen_read _ _ _ _ _ _ hp <|
    serialGen_read _ _ _ _ _ _ (emitPlacedFactors_read scratch t s hs) <|
    serialGen_read _ _ _ _ _ _ (emitPlacedPad_read scratch t s hs) (emitPlacedFlags_read scratch t s hs)

/-- The non-conjunction clocks cost a fixed 42 ticks on this chart. -/
theorem joinProgram_depth (n s : ℕ) (p : Program (Fin (joinWidth n s))) :
    depth (joinProgram n s p) ≤ 42 + 2 * depth p := by
  have f := flagProgram_depth n
  have readout := addReadoutProgram_depth n
  have pad : depth (NativePauli.program (fun _ : Fin 1 => true) (fun _ => false)) = 6 := rfl
  change (flagProgram n).length = _ at f
  change (addReadoutProgram n).length = _ at readout
  change (NativePauli.program (fun _ : Fin 1 => true) (fun _ => false)).length = _ at pad
  simp only [joinProgram,placedFlags,placedPad,placedFactors,placedReadout,depth,
    List.length_append,List.length_map,factorProgram,List.length_singleton,f,readout,pad]
  unfold flagClockCount
  split <;> omega

theorem emitJoin_workspace (scratch : Query) (conjunction : Transducer) :
    ∃ C, ∀ n, (emitJoin scratch conjunction).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitJoin scratch conjunction).workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorCarryLookahead
