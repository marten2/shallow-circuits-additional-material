module

public import DepthReduction.Uniform.TerminalMergePaddedDriver

/-! # Exact storage for the uniform-length merge driver

The padding length comes from the source-wide plan. A live packet only
stores the measured final length and the write-only cursor. -/

@[expose] public section

namespace DepthReduction.Uniform.MergeViewDriver.Padded

open VirtualOperand

variable {slots cap stages : ℕ}

/-- A fixed-width representation of the registers and control of the
two-phase driver. Unused rows and fields are zero or duplicate the current
vertex. -/
structure Packet (slots cap stages : ℕ) where
  vertex : BitVec (Nat.clog 2 stages)
  stackDepth : BitVec (Nat.clog 2 (stages+1))
  callers : Fin stages → BitVec (Nat.clog 2 stages)
  savedRegs : Fin stages → Fin slots → BitVec (Nat.clog 2 cap)
  activeRegs : Fin slots → BitVec (Nat.clog 2 cap)
  taskTag : BitVec 2
  payload : BitVec (Nat.clog 2 cap)
  writing : Bool
  finalLength : BitVec (Nat.clog 2 cap)
  outputOffset : BitVec (Nat.clog 2 cap)

def Packet.bits (slots cap stages : ℕ) : ℕ :=
  (stages+1)*Nat.clog 2 stages+Nat.clog 2 (stages+1)+3+
    ((stages+1)*slots+3)*Nat.clog 2 cap

def pendingPacket (enough : 2 ≤ cap) (s : MergeViewDriver.State slots cap stages)
    (writing : Bool) (len offset : Fin cap) : Packet slots cap stages where
  vertex := encodeWord s.vertex
  stackDepth := encodeWord (⟨s.stack.depth,by have lt := s.stack.depth_lt; omega⟩ : Fin (stages+1))
  callers i := encodeWord ((s.stack.list[i.val]?).getD (s.vertex,fun _ => zeroWord enough)).1
  savedRegs i j := encodeWord (((s.stack.list[i.val]?).getD (s.vertex,fun _ => zeroWord enough)).2 j)
  activeRegs i := encodeWord (match s.task with | .local regs => regs i | _ => zeroWord enough)
  taskTag := match s.task with
    | .request .length => 0
    | .request (.bit _) => 1
    | .local _ => 2
    | .answered _ => 3
  payload := encodeWord (match s.task with
    | .request (.bit i) | .answered i => i
    | _ => zeroWord enough)
  writing := writing
  finalLength := encodeWord len
  outputOffset := encodeWord offset

def Phase.encode (enough : 2 ≤ cap) : Phase slots cap stages → Packet slots cap stages
  | .measure s => pendingPacket enough s false (zeroWord enough) (zeroWord enough)
  | .write len s => pendingPacket enough s.pending true len s.offset

private theorem list_length {v : Fin stages} (stack : Callers slots cap stages v) :
    stack.list.length = stack.depth := by
  induction stack with
  | empty => rfl
  | push _ _ _ ih => simp [Callers.list,Callers.depth,ih]

private def readWord (bound : ℕ) (word : BitVec (Nat.clog 2 bound)) : Option (Fin bound) :=
  if fit : word.toNat < bound then some ⟨word.toNat,fit⟩ else none

private theorem readWord_encode (word : Fin cap) :
    readWord cap (encodeWord word) = some word := by
  simp [readWord,word.isLt]

private def readDataWord (enough : 2 ≤ cap) (word : BitVec (Nat.clog 2 cap)) : Fin cap :=
  inputLengthWord enough word.toNat

private theorem readDataWord_encode (enough : 2 ≤ cap) (word : Fin cap) :
    readDataWord enough (encodeWord word) = word := by
  apply Fin.ext
  simp [readDataWord,inputLengthWord,Nat.mod_eq_of_lt word.isLt]

private def Packet.readRow (enough : 2 ≤ cap) (packet : Packet slots cap stages) (i : ℕ) :
    Option (Fin stages × Registers slots cap) :=
  if fit : i < stages then do
    let row : Fin stages := ⟨i,fit⟩
    let parent ← readWord stages (packet.callers row)
    pure (parent,fun j => readDataWord enough (packet.savedRegs row j))
  else none

private theorem pendingPacket_readRow (enough : 2 ≤ cap) (s : MergeViewDriver.State slots cap stages)
    (writing : Bool) (len off : Fin cap) (i : ℕ) (live : i < s.stack.depth) :
    (pendingPacket enough s writing len off).readRow enough i = s.stack.list[i]? := by
  have fit : i < stages := by have d := s.stack.depth_lt; omega
  have atList : i < s.stack.list.length := by simpa only [list_length] using live
  simp [Packet.readRow,fit,pendingPacket,List.getElem?_eq_getElem atList,readWord_encode,readDataWord_encode]

private def readCallers (rows : ℕ → Option (Fin stages × Registers slots cap)) :
    (len : ℕ) → (vertex : Fin stages) → (i : ℕ) → Option (Callers slots cap stages vertex)
  | 0, v, _ => some (.empty v)
  | len+1, v, i => do
    let (parent,registers) ← rows i
    if later : v.val < parent.val then
      (readCallers rows len parent (i+1)).map (.push later registers)
    else none

private theorem readCallers_exact {vertex : Fin stages} (stack : Callers slots cap stages vertex)
    (rows : ℕ → Option (Fin stages × Registers slots cap)) (i : ℕ)
    (rowEq : ∀ j, j < stack.depth → rows (i+j) = stack.list[j]?) :
    readCallers rows stack.depth vertex i = some stack := by
  induction stack generalizing i with
  | empty => rfl
  | @push v p earlier regs rest ih =>
    have head : rows i = some (p,regs) := by
      simpa [Callers.list] using rowEq 0 (by simp [Callers.depth])
    have restRows : ∀ j, j < rest.depth → rows (i+1+j) = rest.list[j]? := by
      intro j live
      simpa [Callers.list,Nat.add_left_comm,Nat.add_comm] using
        rowEq (j+1) (by simp only [Callers.depth]; omega)
    simp [Callers.depth,readCallers,head,ih (i+1) restRows,show v < p from earlier]

private def Packet.readTask (enough : 2 ≤ cap) (p : Packet slots cap stages) : Task slots cap :=
  match p.taskTag.toNat with
  | 0 => .request .length
  | 1 => .request (.bit (readDataWord enough p.payload))
  | 2 => .local (fun j => readDataWord enough (p.activeRegs j))
  | _ => .answered (readDataWord enough p.payload)

private theorem pendingPacket_readTask (enough : 2 ≤ cap) (s : MergeViewDriver.State slots cap stages)
    (writing : Bool) (len off : Fin cap) :
    (pendingPacket enough s writing len off).readTask enough = s.task := by
  rcases s with ⟨v,(r | r) | r | r,stack⟩ <;> simp [Packet.readTask,pendingPacket,readDataWord_encode]

private def Packet.readPending (enough : 2 ≤ cap) (packet : Packet slots cap stages) :
    Option (MergeViewDriver.State slots cap stages) := do
  let vertex ← readWord stages packet.vertex
  let stack ← readCallers (packet.readRow enough) packet.stackDepth.toNat vertex 0
  pure ⟨vertex,packet.readTask enough,stack⟩

private theorem pendingPacket_readPending (enough : 2 ≤ cap)
    (s : MergeViewDriver.State slots cap stages) (writing : Bool) (len off : Fin cap) :
    (pendingPacket enough s writing len off).readPending enough = some s := by
  have stack := readCallers_exact s.stack ((pendingPacket enough s writing len off).readRow enough) 0
    (by simpa only [Nat.zero_add] using pendingPacket_readRow enough s writing len off)
  simp only [Packet.readPending, (show (pendingPacket enough s writing len off).vertex = encodeWord s.vertex from rfl),
    readWord_encode]
  change (readCallers ((pendingPacket enough s writing len off).readRow enough)
    (encodeWord (⟨s.stack.depth,_⟩ : Fin (stages+1))).toNat s.vertex 0).bind _ = _
  rw [encodeWord_toNat,stack,Option.bind_some,pendingPacket_readTask]
  cases s
  rfl

/-- Decode only the live stack rows and the active control words. Every
read has an explicit field and the caller recursion is fuel-bounded. -/
@[no_expose] def Packet.decode (enough : 2 ≤ cap) (p : Packet slots cap stages) :
    Option (Phase slots cap stages) := do
  let pending ← p.readPending enough
  if p.writing then
    pure (.write (readDataWord enough p.finalLength)
      ⟨readDataWord enough p.outputOffset,pending⟩)
  else pure (.measure pending)

@[simp] theorem Phase.decode_encode (enough : 2 ≤ cap) (s : Phase slots cap stages) :
    (s.encode enough).decode enough = some s := by
  cases s <;> simp [Phase.encode,Packet.decode,pendingPacket_readPending,
    (show ∀ (s : MergeViewDriver.State slots cap stages) w l o,
      (pendingPacket enough s w l o).writing = w from fun _ _ _ _ => rfl)]
  rename_i a b
  cases b
  simp [pendingPacket,readDataWord_encode]

theorem Phase.encode_injective (enough : 2 ≤ cap) :
    Function.Injective (Phase.encode (slots := slots) (stages := stages) enough) := by
  intro a b h
  have encoded := congrArg (Packet.decode enough) h
  simpa only [Phase.decode_encode,Option.some.injEq] using encoded

/-- Observable events with only the finite packet on internal edges. -/
inductive PacketEvent (slots cap stages : ℕ) where
  | next (s : Packet slots cap stages)
  | finish
  | emit (bit : Bool) (next : Option (Packet slots cap stages))

def Event.encode (enough : 2 ≤ cap) : Event slots cap stages → PacketEvent slots cap stages
  | .next s => .next (s.encode enough)
  | .finish => .finish
  | .emit bit following => .emit bit (following.map (Phase.encode enough))

/-- The arithmetic and local accesses of the original transition are
unchanged. No virtual view or stage-indexed length array is supplied
to the decoder or step. -/
def tickPacket (plan : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input)
    (padding : Fin cap) (target : Fin stages) (packet : Packet slots cap stages) :
    Option (PacketEvent slots cap stages) := do
  let s ← packet.decode enough
  (tick plan enough root padding target s).map (Event.encode enough)

theorem tickPacket_encode (plan : Plan slots cap stages) (enough : 2 ≤ cap) (root : Input)
    (padding : Fin cap) (target : Fin stages) (s : Phase slots cap stages) :
    tickPacket plan enough root padding target (s.encode enough) =
      (tick plan enough root padding target s).map (Event.encode enough) := by
  simp [tickPacket]

theorem Packet.bits_le (slots cap stages scale d : ℕ) (fit : cap ≤ (scale+2)^d) :
    Packet.bits slots cap stages ≤ (stages+1)*Nat.clog 2 stages+Nat.clog 2 (stages+1)+3+
      ((stages+1)*slots+3)*d*Nat.clog 2 (scale+2) := by
  have word : Nat.clog 2 cap ≤ d*Nat.clog 2 (scale+2) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm d,Nat.pow_mul]
    exact fit.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  rw [Packet.bits,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ word) _

private def appendBits {m n : ℕ} (a : Fin m → Bool) (b : Fin n → Bool) :
    Fin (m+n) → Bool := fun i => Sum.elim a b (finSumFinEquiv.symm i)

private theorem appendBits_eq {m n : ℕ} {a a' : Fin m → Bool} {b b' : Fin n → Bool} :
    appendBits a b = appendBits a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa [appendBits] using congrFun h (finSumFinEquiv (.inl i)),
      funext fun i => by simpa [appendBits] using congrFun h (finSumFinEquiv (.inr i))⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private def rowBits {m n : ℕ} (r : Fin m → Fin n → Bool) : Fin (m*n) → Bool :=
  fun i => let (j,k) := finProdFinEquiv.symm i; r j k

private theorem rowBits_eq {m n : ℕ} {a b : Fin m → Fin n → Bool} :
    rowBits a = rowBits b ↔ a = b := by
  constructor
  · intro h
    exact funext fun j => funext fun k => by simpa [rowBits] using congrFun h (finProdFinEquiv (j,k))
  · rintro rfl
    rfl

private theorem getLsb_eq {n : ℕ} {a b : BitVec n} : a.getLsb = b.getLsb ↔ a = b := by
  constructor
  · intro h
    exact BitVec.eq_of_getLsbD_eq fun i hi => congrFun h ⟨i,hi⟩
  · rintro rfl
    rfl

local infixl:65 " ++ᵦ " => appendBits

private abbrev rawPacketBits (slots cap stages : ℕ) : ℕ :=
  Nat.clog 2 stages + Nat.clog 2 (stages+1) + stages * Nat.clog 2 stages +
    stages * (slots * Nat.clog 2 cap) + slots * Nat.clog 2 cap + 2 +
    Nat.clog 2 cap + 1 + Nat.clog 2 cap + Nat.clog 2 cap

private theorem rawPacketBits_eq (slots cap stages : ℕ) :
    rawPacketBits slots cap stages = Packet.bits slots cap stages := by
  unfold rawPacketBits Packet.bits
  ring

private def Packet.raw (s : Packet slots cap stages) : Fin (rawPacketBits slots cap stages) → Bool :=
  s.vertex.getLsb ++ᵦ s.stackDepth.getLsb ++ᵦ rowBits (fun i => (s.callers i).getLsb) ++ᵦ
    rowBits (fun i => rowBits (fun j => (s.savedRegs i j).getLsb)) ++ᵦ
    rowBits (fun j => (s.activeRegs j).getLsb) ++ᵦ s.taskTag.getLsb ++ᵦ s.payload.getLsb ++ᵦ
    (fun _ : Fin 1 => s.writing) ++ᵦ s.finalLength.getLsb ++ᵦ s.outputOffset.getLsb

private theorem Packet.raw_injective :
    Function.Injective (Packet.raw (slots := slots) (cap := cap) (stages := stages)) := by
  intro a b h
  unfold Packet.raw at h
  simp only [appendBits_eq,rowBits_eq,getLsb_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨vertex,depth⟩,callers⟩,saved⟩,active⟩,tag⟩,payload⟩,writing⟩,len⟩,offset⟩ := h
  have callersEq := funext fun i => getLsb_eq.mp (congrFun callers i)
  have savedEq := funext fun i => rowBits_eq.mp (congrFun saved i)
  have savedRegsEq := funext fun i => funext fun j => getLsb_eq.mp (congrFun (congrFun savedEq i) j)
  have activeEq := funext fun i => getLsb_eq.mp (congrFun active i)
  have writingEq := congrFun writing (0 : Fin 1)
  cases a
  cases b
  simp_all

/-- Flat row-major work tape with exactly the displayed number of chargeable bits. -/
@[no_expose] def Packet.serialize (s : Packet slots cap stages) :
    Fin (Packet.bits slots cap stages) → Bool :=
  fun i => s.raw (Fin.cast (rawPacketBits_eq slots cap stages).symm i)

theorem Packet.serialize_injective :
    Function.Injective (Packet.serialize (slots := slots) (cap := cap) (stages := stages)) := by
  intro a b h
  apply Packet.raw_injective
  funext i
  exact congrFun h (Fin.cast (rawPacketBits_eq slots cap stages) i)

def Phase.bits (enough : 2 ≤ cap) (s : Phase slots cap stages) :
    Fin (Packet.bits slots cap stages) → Bool := (s.encode enough).serialize

theorem Phase.bits_injective (enough : 2 ≤ cap) :
    Function.Injective (Phase.bits (slots := slots) (stages := stages) enough) :=
  Packet.serialize_injective.comp (Phase.encode_injective enough)

end DepthReduction.Uniform.MergeViewDriver.Padded
