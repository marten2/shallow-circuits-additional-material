module

public import DepthReduction.Uniform.TerminalMergePaddedCallerIndex
public import DepthReduction.Uniform.TerminalMergePaddedPacket

/-! # Exact markerless packet for both phases of the fixed-target driver -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open MergeViewDriver
open VirtualOperand (zeroWord)

set_option backward.isDefEq.respectTransparency false

/-- The measured length and the output cursor are the only length
words. There are no per-vertex lengths, per-caller ordinals or markers. -/
structure PaddedCallerlessPacket (slots cap stages : ℕ) where
  vertex : BitVec (Nat.clog 2 stages)
  stackDepth : BitVec (Nat.clog 2 (stages+1))
  savedRegs : Fin stages → Fin slots → BitVec (Nat.clog 2 cap)
  activeRegs : Fin slots → BitVec (Nat.clog 2 cap)
  taskTag : BitVec 2
  payload : BitVec (Nat.clog 2 cap)
  writing : Bool
  finalLength : BitVec (Nat.clog 2 cap)
  outputOffset : BitVec (Nat.clog 2 cap)

def PaddedCallerlessPacket.bits (slots cap stages : ℕ) : ℕ :=
  Nat.clog 2 stages+Nat.clog 2 (stages+1)+3+((stages+1)*slots+3)*Nat.clog 2 cap

def PaddedCallerlessPacket.erase {slots cap stages : ℕ} (p : Padded.Packet slots cap stages) :
    PaddedCallerlessPacket slots cap stages :=
  ⟨p.vertex,p.stackDepth,p.savedRegs,p.activeRegs,p.taskTag,p.payload,p.writing,p.finalLength,p.outputOffset⟩

def encodePaddedCallerless {slots cap stages : ℕ} (enough : 2 ≤ cap) (s : Padded.Phase slots cap stages) :
    PaddedCallerlessPacket slots cap stages := PaddedCallerlessPacket.erase (s.encode enough)

def PaddedCallerlessPacket.callerAt {slots cap : ℕ} (j : ℕ) (target : MergeVertex j)
    (p : PaddedCallerlessPacket slots cap (2*j+2)) (i : MergeVertex j) : BitVec (Nat.clog 2 (2*j+2)) :=
  if i.val < p.stackDepth.toNat then
    BitVec.ofNat _ (returnOrdinal j p.vertex.toNat
      (returnMarkerFromTop j p.vertex.toNat p.stackDepth.toNat target.val) i.val)
  else p.vertex

private theorem encodedPhase_vertex {slots cap stages : ℕ} (enough : 2 ≤ cap) (s : Padded.Phase slots cap stages) :
    (s.encode enough).vertex = encodeWord (phasePending s).vertex := by cases s <;> rfl

private theorem encodedPhase_depth {slots cap stages : ℕ} (enough : 2 ≤ cap) (s : Padded.Phase slots cap stages) :
    (s.encode enough).stackDepth = encodeWord (⟨(phasePending s).stack.depth,by
      have := (phasePending s).stack.depth_lt
      omega⟩ : Fin (stages+1)) := by cases s <;> rfl

private theorem encodedPhase_caller {slots cap stages : ℕ} (enough : 2 ≤ cap) (s : Padded.Phase slots cap stages)
    (i : Fin stages) : (s.encode enough).callers i = encodeWord
      (((phasePending s).stack.list[i.val]?).getD ((phasePending s).vertex,fun _ => zeroWord enough)).1 := by
  cases s <;> rfl

/-- The projections of the old packet's caller array are recoverable
without consulting any lengths or saved register values. -/
theorem encodePaddedCallerless_caller {slots cap : ℕ} (j : ℕ) (target : MergeVertex j)
    (enough : 2 ≤ cap) (s : Padded.Phase slots cap (2*j+2)) (valid : PaddedGoodAt j target s) (i : MergeVertex j) :
    (encodePaddedCallerless enough s).callerAt j target i = (s.encode enough).callers i := by
  obtain ⟨shape,top⟩ := valid
  simp only [PaddedCallerlessPacket.callerAt,encodePaddedCallerless,PaddedCallerlessPacket.erase,
    encodedPhase_vertex,encodedPhase_depth,encodedPhase_caller,encodeWord_toNat]
  by_cases live : i.val < (phasePending s).stack.depth
  · have row : i.val < (phasePending s).stack.list.length := by simpa only [Callers.list_length] using live
    rw [ite_eq_left live,List.getElem?_eq_getElem row,Option.getD_some,
      fixedTargetCaller_exact j (phasePending s).stack shape top i.val row]
    rfl
  · have off : (phasePending s).stack.list.length ≤ i.val := by simpa only [Callers.list_length] using Nat.le_of_not_gt live
    rw [ite_eq_right live,List.getElem?_eq_none off]
    rfl

/-- Specification-level expansion of an old packet. An evaluator has no
need to perform this expansion, since each pop uses only the header. -/
def PaddedCallerlessPacket.expand {slots cap : ℕ} (j : ℕ) (target : MergeVertex j)
    (p : PaddedCallerlessPacket slots cap (2*j+2)) : Padded.Packet slots cap (2*j+2) :=
  ⟨p.vertex,p.stackDepth,p.callerAt j target,p.savedRegs,p.activeRegs,p.taskTag,p.payload,p.writing,p.finalLength,p.outputOffset⟩

theorem encodePaddedCallerless_expand {slots cap : ℕ} (j : ℕ) (target : MergeVertex j)
    (enough : 2 ≤ cap) (s : Padded.Phase slots cap (2*j+2)) (valid : PaddedGoodAt j target s) :
    (encodePaddedCallerless enough s).expand j target = s.encode enough := by
  have same := funext (encodePaddedCallerless_caller j target enough s valid)
  unfold PaddedCallerlessPacket.expand
  rw [same]
  cases s <;> rfl

/-- Erasing the old caller fields preserves injectivity on actual live
states, including both measurement and writing phases. -/
theorem encodePaddedCallerless_injective {slots cap : ℕ} (j : ℕ) (target : MergeVertex j) (enough : 2 ≤ cap) :
    Function.Injective (fun s : {s : Padded.Phase slots cap (2*j+2) // PaddedGoodAt j target s} =>
      encodePaddedCallerless enough s.val) := by
  intro a b eq
  apply Subtype.ext
  apply Padded.Phase.encode_injective enough
  rw [← encodePaddedCallerless_expand j target enough a.val a.property,
    ← encodePaddedCallerless_expand j target enough b.val b.property]
  exact congrArg (fun p : PaddedCallerlessPacket slots cap (2*j+2) => p.expand j target) eq

theorem paddedReach_encoding_injective {slots cap : ℕ} (j : ℕ) (target : MergeVertex j)
    (plan : Plan slots cap (2*j+2)) (view : plan.input = compilerGraphView j) (enough : 2 ≤ cap)
    (root : Input) (padding : Fin cap) :
    Function.Injective (fun s : {s : Padded.Phase slots cap (2*j+2) //
      PaddedReach (Padded.tick plan enough root padding target) (Padded.initial target) s} =>
      encodePaddedCallerless enough s.val) := by
  intro a b eq
  have same := encodePaddedCallerless_injective j target enough
    (a₁ := ⟨a.val,paddedReach_good j target plan view enough root padding a.property⟩)
    (a₂ := ⟨b.val,paddedReach_good j target plan view enough root padding b.property⟩) eq
  exact Subtype.ext (congrArg (fun s : {s : Padded.Phase slots cap (2*j+2) // PaddedGoodAt j target s} => s.val) same)

/-- The cacheless, markerless representation removes exactly the old
caller-address array and retains the same bounded register words. -/
theorem paddedCallerlessPacket_bits_eq (slots cap stages : ℕ) :
    PaddedCallerlessPacket.bits slots cap stages+stages*Nat.clog 2 stages = Padded.Packet.bits slots cap stages := by
  simp only [PaddedCallerlessPacket.bits,Padded.Packet.bits,Nat.add_mul,Nat.one_mul]
  omega

end DepthReduction.Uniform.TerminalMergeReceiver
