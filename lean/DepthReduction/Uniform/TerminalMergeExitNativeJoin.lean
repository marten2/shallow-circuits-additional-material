module

public import DepthReduction.Uniform.TerminalMergeExitByteJoin
public import DepthReduction.Uniform.ShorIntervalFrameDecode

/-! # Join the native pre, linear and phase clocks on one wire prefix -/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile.NativeJoin

open Circuit CircuitCode ByteJoin

abbrev PayloadState (A B C : Type) := ByteJoin.State A (ByteJoin.State B C)

def payloadStep {A B C : Type}
    (a : A → Option (Option Bool × A)) (b : B → Option (Option Bool × B)) (c : C → Option (Option Bool × C))
    (startB : B) (startC : C) (skipB skipC : ℕ) :=
  ByteJoin.next a (ByteJoin.next b c startC skipC) (.first skipB startB) 0

def step {A B C : Type}
    (a : A → Option (Option Bool × A)) (b : B → Option (Option Bool × B)) (c : C → Option (Option Bool × C))
    (startA : A) (startB : B) (startC : C) (skipA skipB skipC depth : ℕ) :=
  ByteJoin.withHeaderStep depth (payloadStep a b c startB startC skipB skipC) (.first skipA startA)

def code (width : ℕ) (pre lin phase : CircuitCode) : CircuitCode :=
  ⟨width,pre.clocks ++ lin.clocks ++ phase.clocks⟩

theorem writes {A B C : Type}
    (a : A → Option (Option Bool × A)) (b : B → Option (Option Bool × B)) (c : C → Option (Option Bool × C))
    {a₀ a₁ : A} {b₀ b₁ : B} {c₀ c₁ : C} (w : ℕ) (pre lin phase : CircuitCode)
    (pa : ByteJoin.Writes a a₀ pre.bits a₁) (doneA : a a₁ = none)
    (pb : ByteJoin.Writes b b₀ lin.bits b₁) (doneB : b b₁ = none)
    (pc : ByteJoin.Writes c c₀ phase.bits c₁) (doneC : c c₁ = none) :
    let skipA := (header pre.width pre.clocks.length).length
    let skipB := (header lin.width lin.clocks.length).length
    let skipC := (header phase.width phase.clocks.length).length
    let out := code w pre lin phase
    let runTick := step a b c a₀ b₀ c₀ skipA skipB skipC out.clocks.length
    ∃ last, ByteJoin.Writes runTick (.width w) out.bits last ∧ runTick last = none := by
  intro skipA skipB skipC out runTick
  have bc := ByteJoin.joined b c pb doneB pc skipB skipC
  have abc := ByteJoin.joined a (ByteJoin.next b c c₀ skipC) pa doneA bc skipA 0
  simp only [List.drop_zero,payload_drop,skipA,skipB,skipC] at abc
  have outCode : out.bits = header w out.clocks.length ++
      (payload pre ++ (payload lin ++ payload phase)) := by
    rw [bits_header_payload]
    simp [out,code,payload,List.flatMap_append,List.append_assoc]
  have emit := ByteJoin.withHeader_writes w out.clocks.length
    (payloadStep a b c b₀ c₀ skipB skipC) abc
  rw [← outCode] at emit
  refine ⟨_,emit,?_⟩
  apply ByteJoin.withHeader_done
  exact ByteJoin.joined_done _ _ _ _ _ _ (ByteJoin.joined_done _ _ _ _ _ _ doneC)

private theorem widened {w v : ℕ} (p : CircuitCode) (hp : p.width = w) (fits : w ≤ v)
    (q : Program (Fin w)) (decoded : (CircuitCode.mk w p.clocks).decode = some q) :
    (CircuitCode.mk v p.clocks).decode = some (q.map (Layer.rename (Fin.castLEEmb fits))) := by
  have h := ShorIntervalSource.clocks_decode_rename (Fin.castLEEmb fits) id (fun _ => rfl) p.clocks q decoded
  have idGate : GateCode.mapWires id = id := by
    funext g
    cases g <;> simp [GateCode.mapWires]
  simpa only [CircuitCode.decode,idGate,List.map_id_fun,List.map_id] using h

/-- Only the width header changes. Both earlier byte streams already use
the data prefix of the phase circuit, so no gate address is rewritten. -/
theorem read_joined {w v z : ℕ} (pre lin phase : CircuitCode)
    (hpw : pre.width = w) (hlw : lin.width = v) (hgw : phase.width = z)
    (wp : w ≤ z) (wl : v ≤ z)
    (p : Program (Fin w)) (l : Program (Fin v)) (g : Program (Fin z))
    (hp : (CircuitCode.mk w pre.clocks).decode = some p)
    (hl : (CircuitCode.mk v lin.clocks).decode = some l)
    (hg : (CircuitCode.mk z phase.clocks).decode = some g) :
    read (code z pre lin phase).bits =
      some ⟨z,p.map (Layer.rename (Fin.castLEEmb wp)) ++ l.map (Layer.rename (Fin.castLEEmb wl)) ++ g⟩ := by
  have a := widened pre hpw wp p hp
  have b := widened lin hlw wl l hl
  rw [read_bits]
  change ((CircuitCode.mk z ((pre.clocks++lin.clocks)++phase.clocks)).decode.map (fun q : Program (Fin z) => (⟨z,q⟩ : Σ n, Program (Fin n)))) = _
  unfold CircuitCode.decode at a b hg ⊢
  simp only [List.mapM_append,a,b,hg]
  rfl

end DepthReduction.Uniform.ExitCompile.NativeJoin
