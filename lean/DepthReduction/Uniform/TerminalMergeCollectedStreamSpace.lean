module

public import DepthReduction.Uniform.TerminalMergeCollectedStreamJoin

/-! # Workspace of serial native stream composition

A frame stores a tag, at most three scalar words, and one producer
packet. The same bound applies during the initial header scans. A
uniform bound on the offered producer packets and on numeric fields
gives the bit bound for this join, with no copy of either output tape.
-/

@[expose] public section

namespace DepthReduction.Uniform.CollectedStream

open ExitCompile.ByteJoin TerminalMergeReceiver.ExitBytes TerminalMergeReceiver.ExitStart

abbrev SerialState (A B : Type) :=
  TerminalMergeReceiver.ExitStart.State (HeaderScan × A) (HeaderScan × B)
    (fun _ _ => HeaderState (ExitCompile.ByteJoin.State A B))

/-- The compiler frame retains one producer state. The saved first and
second header pairs are polynomially bounded paired natural numbers. -/
def serialPacket {A B : Type} : SerialState A B → Fin 9 × ℕ × ℕ × ℕ × Option (A ⊕ B)
  | .start => (0,0,0,0,none)
  | .width (.width w,a) => (1,w,0,0,some (.inl a))
  | .width (.depth w d,a) => (2,w,d,0,some (.inl a))
  | .count left (.width w,b) => (3,left,w,0,some (.inr b))
  | .count left (.depth w d,b) => (4,left,w,d,some (.inr b))
  | .write left right (.width rem) => (5,left,right,rem,none)
  | .write left right (.depth rem) => (6,left,right,rem,none)
  | .write left right (.payload (.first skip a)) => (7,left,right,skip,some (.inl a))
  | .write left right (.payload (.second skip b)) => (8,left,right,skip,some (.inr b))

def serialUnpack {A B : Type} : Fin 9 × ℕ × ℕ × ℕ × Option (A ⊕ B) → Option (SerialState A B)
  | (tag,x,y,z,live) =>
    match tag.val,live with
    | 0,none => some .start
    | 1,some (.inl a) => some (.width (.width x,a))
    | 2,some (.inl a) => some (.width (.depth x y,a))
    | 3,some (.inr b) => some (.count x (.width y,b))
    | 4,some (.inr b) => some (.count x (.depth y z,b))
    | 5,none => some (.write x y (.width z))
    | 6,none => some (.write x y (.depth z))
    | 7,some (.inl a) => some (.write x y (.payload (.first z a)))
    | 8,some (.inr b) => some (.write x y (.payload (.second z b)))
    | _,_ => none

theorem serialUnpack_packet {A B : Type} (s : SerialState A B) :
    serialUnpack (serialPacket s) = some s := by
  cases s with
  | start => rfl
  | width state =>
    obtain ⟨header,_⟩ := state
    cases header <;> rfl
  | count w state =>
    obtain ⟨header,_⟩ := state
    cases header <;> rfl
  | write _ _ state =>
    cases state with
    | width | depth => rfl
    | payload s => cases s <;> rfl

theorem serialPacket_injective (A B : Type) :
    Function.Injective (serialPacket (A := A) (B := B)) := by
  intro s t eq
  have restored := congrArg serialUnpack eq
  simpa only [serialUnpack_packet,Option.some.injEq] using restored

/-- Both child types are permitted to share the same packet size.
A finite packet for this join adds just a tag and three bounded integers. -/
def PackedSerial (scalar producer : ℕ) :=
  Fin 9 × Fin scalar × Fin scalar × Fin scalar × Option (Sum (Fin producer) (Fin producer))

def SerialFits {A B : Type} (scalar : ℕ) (s : SerialState A B) : Prop :=
  (serialPacket s).2.1 < scalar ∧ (serialPacket s).2.2.1 < scalar ∧
    (serialPacket s).2.2.2.1 < scalar

def packSerial {A B : Type} {cap child : ℕ}
    (a : A ↪ Fin child) (b : B ↪ Fin child) :
    {s : SerialState A B // SerialFits cap s} ↪ PackedSerial cap child where
  toFun s :=
    let p := serialPacket s.val
    (p.1, ⟨p.2.1,s.property.1⟩, ⟨p.2.2.1,s.property.2.1⟩, ⟨p.2.2.2.1,s.property.2.2⟩,
      p.2.2.2.2.map (Sum.map a b))
  inj' s t eq := by
    have head := congrArg Prod.fst eq
    have x := congrArg (fun z : PackedSerial cap child => z.2.1.val) eq
    have y := congrArg (fun z : PackedSerial cap child => z.2.2.1.val) eq
    have z := congrArg (fun z : PackedSerial cap child => z.2.2.2.1.val) eq
    have live := congrArg (fun z : PackedSerial cap child => z.2.2.2.2) eq
    have mapInj : Function.Injective (Sum.map a b) := (a.sumMap b).injective
    have same := (Option.map_injective mapInj) live
    apply Subtype.ext
    apply serialPacket_injective
    exact Prod.ext head (Prod.ext x (Prod.ext y (Prod.ext z same)))

instance (cap child : ℕ) : Fintype (PackedSerial cap child) :=
  inferInstanceAs (Fintype (Fin 9 × Fin cap × Fin cap × Fin cap × Option (Sum (Fin child) (Fin child))))

theorem packedSerial_card (cap child : ℕ) :
    Fintype.card (PackedSerial cap child) = 9*cap^3*(2*child+1) := by
  change Fintype.card (Fin 9 × Fin cap × Fin cap × Fin cap × Option (Sum (Fin child) (Fin child))) = _
  simp [pow_succ]
  ring

/-- The combined packet is bounded by the maximum producer workspace and
three scalar counters, with a fixed number of tag bits. -/
theorem packedSerial_bits (cap child : ℕ) :
    Nat.clog 2 (Fintype.card (PackedSerial cap child)) ≤
      6 + 3*Nat.clog 2 cap + Nat.clog 2 (child+1) := by
  apply Nat.clog_le_of_le_pow
  rw [packedSerial_card]
  have hc := Nat.le_pow_clog (by decide : 1 < 2) cap
  have hs := Nat.le_pow_clog (by decide : 1 < 2) (child+1)
  have size : 2*child+1 ≤ 2*(child+1) := by omega
  calc
    9*cap^3*(2*child+1) ≤ 9*(2^Nat.clog 2 cap)^3*(2*(2^Nat.clog 2 (child+1))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hc _))
        (size.trans (Nat.mul_le_mul_left 2 hs))
    _ ≤ 2^(6+3*Nat.clog 2 cap+Nat.clog 2 (child+1)) := by
      rw [pow_add,pow_add,Nat.mul_comm 3,pow_mul]
      have h : 9*(2^Nat.clog 2 cap)^3*(2*2^Nat.clog 2 (child+1)) =
          18*((2^Nat.clog 2 cap)^3*2^Nat.clog 2 (child+1)) := by ring
      rw [h, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)

/-- Polynomially bounded header words preserve the producer's round factor.
The premise prices its one live packet, including its own suspended state. -/
theorem packedSerial_replay_bits (cap child B D N j : ℕ)
    (words : cap ≤ (N+2)^D)
    (producer : Nat.clog 2 (child+1) ≤ B*(j+1)*Nat.clog 2 (N+2)) :
    Nat.clog 2 (Fintype.card (PackedSerial cap child)) ≤
      (6+3*D+B)*(j+1)*Nat.clog 2 (N+2) := by
  let L := Nat.clog 2 (N+2)
  have one : 1 ≤ L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  have digits : Nat.clog 2 cap ≤ D*L := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm D L,pow_mul]
    exact words.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have c := packedSerial_bits cap child
  have temp : Nat.clog 2 (Fintype.card (PackedSerial cap child)) ≤
      (6+3*D)*L + B*(j+1)*L := by
    have front : 6+3*Nat.clog 2 cap ≤ (6+3*D)*L := by
      rw [Nat.add_mul, Nat.mul_assoc]
      exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left 6 one) (Nat.mul_le_mul_left 3 digits)
    exact c.trans (Nat.add_le_add front producer)
  calc
    _ ≤ _ := temp
    _ ≤ (6+3*D)*(j+1)*L+B*(j+1)*L := by
      have h := Nat.mul_le_mul_right L (Nat.le_mul_of_pos_right (6+3*D) (by omega : 0 < j+1))
      exact Nat.add_le_add_right h _
    _ = _ := by ring

end DepthReduction.Uniform.CollectedStream
