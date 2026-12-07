module

public import DepthReduction.Uniform.TerminalMergeRuntimePreparationFields
public import DepthReduction.Uniform.TerminalMergeRuntimePreparationOverlay

/-! # Route all runtime preparation fields to the ordinary staging prefix -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationOverlay

open CircuitCode TransferExecutor ShorCountTree ShorResidueSource SerializedScan
  SerializedNativeGateRows MergeViewDriver TerminalSerializedChain

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def standardStart {Q} (localRead : Handler RuntimePreparationRead.Request Q) : RuntimePreparationOverlay.Request → Option Q
  | .width => none
  | .gateCount _ r => some (localRead.start (.clocks r))
  | .fieldCount c r g => some (localRead.start (.fieldCount r c g))
  | .field c r g _ => some (localRead.start (.field r c g 0))

inductive ReaderState (Q A B : Type) where
  | invalid
  | width (state : A)
  | deciding (request : Request) (state : Q)
  | scalar (state : Q)
  | value (round field tag : ℕ) (state : Q)
  | offset (value : ℕ) (state : B)

def reader {Q A B : Type} (localRead : Handler RuntimePreparationRead.Request Q)
    (address : Handler RuntimeAddress.Request A) (offset : Handler RuntimeAddress.ScalarRequest B)
    (live k : ℕ) : Handler Request (ReaderState Q A B) where
  start
    | .width => .width (address.start (.width k))
    | req => (standardStart localRead req).elim .invalid (.deciding req)
  step
    | .invalid => .stuck
    | .width s => RuntimeAddress.liftCall ReaderState.width (address.step s)
    | .scalar s => RuntimeAddress.liftCall ReaderState.scalar (localRead.step s)
    | .offset value s =>
      match offset.step s with
      | .return b => .return (live+b+value)
      | .continue next => .continue (.offset value next)
      | .stuck => .stuck
    | .value r f tag s =>
      match localRead.step s with
      | .return value =>
        if isWireField tag f then .continue (.offset value (offset.start (.width .declared r)))
        else .return value
      | .continue next => .continue (.value r f tag next)
      | .stuck => .stuck
    | .deciding req s =>
      match localRead.step s with
      | .return v =>
        match req with
        | .gateCount c r =>
          if c < v then .continue (.scalar (localRead.start (.count r c))) else .return 0
        | .fieldCount .. => .return v
        | .field c r g f => .continue (.value r f v (localRead.start (.field r c g f)))
        | .width => .stuck
      | .continue next => .continue (.deciding req next)
      | .stuck => .stuck

private theorem attachReader {S T : Type} (small : S → Call S) (big : T → Call T)
    (wrap : S → T) (value out : ℕ) {s : S}
    (h : CallRuns small s value)
    (next : ∀ s, small s = .return value → CallRuns big (wrap s) out)
    (step : ∀ s s', small s = .continue s' → big (wrap s) = .continue (wrap s')) :
    CallRuns big (wrap s) out := by
  induction h with
  | ret h => exact next _ h
  | more h _ ih => exact .more (step _ _ h) (ih next)

def mappedRow {k : ℕ} (source : Fin k → CircuitCode) (addr : Fin k → ℕ → ℕ)
    (c r : ℕ) : List GateCode :=
  if h : r < k then (((source ⟨r,h⟩).clocks[c]?).getD []).map (GateCode.mapWires (addr ⟨r,h⟩))
  else []

/-- The runtime protocol changes precisely the native wire fields.
Fanout lengths are copied unchanged; target records are read individually. -/
theorem reader_realizes {Q A B : Type} {W d k live : ℕ}
    (localRead : Handler RuntimePreparationRead.Request Q)
    (address : Handler RuntimeAddress.Request A) (offset : Handler RuntimeAddress.ScalarRequest B)
    (source : Fin k → CircuitCode) (basis : Fin k → ℕ)
    (width : CallRuns address.step (address.start (.width k)) W)
    (startWidth : ∀ i : Fin k, CallRuns offset.step (offset.start (.width .declared i.val)) (basis i))
    (depths : ∀ i : Fin k, CallRuns localRead.step (localRead.start (.clocks i.val)) (source i).clocks.length)
    (counts : ∀ (i : Fin k) (c : Fin (source i).clocks.length),
      CallRuns localRead.step (localRead.start (.count i.val c.val)) (source i).clocks[c.val].length)
    (fields : ∀ (i : Fin k) (c : Fin (source i).clocks.length)
      (g : Fin (source i).clocks[c.val].length),
      CallRuns localRead.step (localRead.start (.fieldCount i.val c.val g.val))
        (nativeGateFields (source i).clocks[c.val][g.val]).length)
    (values : ∀ (i : Fin k) (c : Fin (source i).clocks.length)
      (g : Fin (source i).clocks[c.val].length)
      (f : Fin (nativeGateFields (source i).clocks[c.val][g.val]).length),
      CallRuns localRead.step (localRead.start (.field i.val c.val g.val f.val))
        (nativeGateFields (source i).clocks[c.val][g.val])[f.val]) :
    (reader localRead address offset live k).Realizes (boundedAnswer W d k
      (mappedRow source (fun i x => live + basis i + x))) := by
  let read := reader localRead address offset live k
  let rows := mappedRow source (fun i x => live + basis i + x)
  have scalar {s v} (h : CallRuns localRead.step s v) :
      CallRuns read.step (.scalar s) v :=
    attachReader _ _ _ _ _ h (by intro s ret; exact .ret (by simp [read,reader,ret,RuntimeAddress.liftCall]))
      (by intro s s' next; simp [read,reader,next,RuntimeAddress.liftCall])
  have decide {req s v o} (h : CallRuns localRead.step s v)
      (ret : ∀ s, localRead.step s = .return v → CallRuns read.step (.deciding req s) o) :
      CallRuns read.step (.deciding req s) o :=
    attachReader _ _ _ _ _ h ret (by intro s s' next; simp [read,reader,next])
  intro req out reply
  have valid : inRange d k req := by
    by_contra no
    simp [boundedAnswer,no] at reply
  rw [boundedAnswer,ite_eq_left valid] at reply
  change answer W rows req = some out at reply
  cases req with
  | width =>
    have eq : W = out := Option.some.inj reply
    subst out
    change CallRuns read.step (.width (address.start (.width k))) W
    exact attachReader _ _ ReaderState.width _ _ width (by
      intro s ret
      exact .ret (by simp [read,reader,ret,RuntimeAddress.liftCall])) (by
      intro s s' next
      simp [read,reader,next,RuntimeAddress.liftCall])
  | gateCount c r =>
    obtain ⟨_,hr⟩ := valid
    let i : Fin k := ⟨r,hr⟩
    change some (rows c r).length = some out at reply
    rw [← Option.some.inj reply]
    change CallRuns read.step (.deciding (.gateCount c r) (localRead.start (.clocks r))) _
    apply decide (depths i)
    intro s ret
    by_cases hc : c < (source i).clocks.length
    · have hrow : (rows c r).length = (source i).clocks[c].length := by
        simp [rows,mappedRow,hr,i,List.getElem?_eq_getElem hc]
      rw [hrow]
      have q : CallRuns localRead.step (localRead.start (.count r c)) (source i).clocks[c].length :=
        counts i ⟨c,hc⟩
      exact .more (by simp [read,reader,ret,hc]) (scalar q)
    · have hrow : (rows c r).length = 0 := by
        change (mappedRow source (fun i x => live+basis i+x) c r).length = _
        rw [mappedRow,dite_eq_left hr]
        change ((((source i).clocks[c]?).getD []).map _).length = _
        rw [List.getElem?_eq_none (Nat.le_of_not_gt hc)]
        rfl
      rw [hrow]
      exact .ret (by simp [read,reader,ret,hc])
  | fieldCount c r g =>
    obtain ⟨_,hr⟩ := valid
    let i : Fin k := ⟨r,hr⟩
    by_cases hc : c < (source i).clocks.length
    · let j : Fin (source i).clocks.length := ⟨c,hc⟩
      have rowEq : rows c r = (source i).clocks[c].map (GateCode.mapWires (fun x => live+basis i+x)) := by
        change mappedRow source (fun i x => live+basis i+x) c r = _
        rw [mappedRow,dite_eq_left hr]
        change (((source i).clocks[c]?).getD []).map _ = _
        rw [List.getElem?_eq_getElem hc]
        rfl
      by_cases hg : g < (source i).clocks[c].length
      · let a : Fin (source i).clocks[c].length := ⟨g,hg⟩
        simp only [answer,rowEq,List.getElem?_map,List.getElem?_eq_getElem hg,Option.map_some,
          nodeGateFields_length_map,Option.some.injEq] at reply
        subst out
        change CallRuns read.step (.deciding (.fieldCount c r g) (localRead.start (.fieldCount r c g))) _
        have exactFields : CallRuns localRead.step (localRead.start (.fieldCount r c g))
            (nativeGateFields (source i).clocks[c][g]).length := fields i j a
        exact decide exactFields (by intro s ret; exact .ret (by simp [read,reader,ret]))
      · simp [answer,rowEq,List.getElem?_eq_none (Nat.le_of_not_gt hg)] at reply
    · have rowEq : rows c r = [] := by
        change mappedRow source (fun i x => live+basis i+x) c r = _
        rw [mappedRow,dite_eq_left hr]
        change (((source i).clocks[c]?).getD []).map _ = _
        rw [List.getElem?_eq_none (Nat.le_of_not_gt hc)]
        rfl
      simp [answer,rowEq] at reply
  | field c r g f =>
    obtain ⟨_,hr⟩ := valid
    let i : Fin k := ⟨r,hr⟩
    by_cases hc : c < (source i).clocks.length
    · let j : Fin (source i).clocks.length := ⟨c,hc⟩
      have rowEq : rows c r = (source i).clocks[c].map (GateCode.mapWires (fun x => live+basis i+x)) := by
        change mappedRow source (fun i x => live+basis i+x) c r = _
        rw [mappedRow,dite_eq_left hr]
        change (((source i).clocks[c]?).getD []).map _ = _
        rw [List.getElem?_eq_getElem hc]
        rfl
      by_cases hg : g < (source i).clocks[c].length
      · let a : Fin (source i).clocks[c].length := ⟨g,hg⟩
        let gate := (source i).clocks[c][g]
        have len : 0 < (nativeGateFields gate).length := by simp [nativeGateFields]
        by_cases hf : f < (nativeGateFields gate).length
        · let field : Fin (nativeGateFields gate).length := ⟨f,hf⟩
          let place := fun x => live + basis i + x
          have fit : f < (nativeGateFields (gate.mapWires place)).length := by
            rwa [nodeGateFields_length_map]
          have result : out = if isWireField (opcode gate) f then place (nativeGateFields gate)[f]
              else (nativeGateFields gate)[f] := by
            symm
            rw [← nodeGateFields_map _ _ _ hf]
            exact Option.some.inj (by
              simpa [answer,rowEq,place,gate,List.getElem?_eq_getElem hg,List.getElem?_eq_getElem fit]
                using reply)
          rw [result]
          change CallRuns read.step (.deciding (.field c r g f) (localRead.start (.field r c g 0))) _
          have tag : CallRuns localRead.step (localRead.start (.field r c g 0)) (opcode gate) :=
            values i j a ⟨0,len⟩
          apply decide tag
          intro s ret
          apply CallRuns.more (r := .value r f (opcode gate) (localRead.start (.field r c g f)))
            (by simp [read,reader,ret])
          have seq : CallRuns localRead.step (localRead.start (.field r c g f))
              (nativeGateFields gate)[f] := values i j a field
          apply attachReader _ _ (ReaderState.value r f (opcode gate)) _ _ seq
          · intro s fieldRet
            by_cases wire : isWireField (opcode gate) f
            · rw [ite_eq_left wire]
              apply CallRuns.more
                (r := .offset (nativeGateFields gate)[f] (offset.start (.width .declared r)))
                (by simp [read,reader,fieldRet,wire])
              have addr : CallRuns offset.step (offset.start (.width .declared r)) (basis i) := startWidth i
              exact attachReader _ _ (ReaderState.offset (nativeGateFields gate)[f]) _ _ addr
                (by intro z h; exact .ret (by simp [read,reader,h,place]))
                (by intro z z' h; simp [read,reader,h])
            · rw [ite_eq_right wire]
              exact .ret (by simp [read,reader,fieldRet,wire])
          · intro s s' next
            simp [read,reader,next]
        · have bad : ¬ f < (nativeGateFields (gate.mapWires (fun x => live+basis i+x))).length := by
            rwa [nodeGateFields_length_map]
          rw [answer,rowEq,List.getElem?_map,List.getElem?_eq_getElem hg,Option.map_some] at reply
          change (nativeGateFields (gate.mapWires (fun x => live+basis i+x)))[f]? = some out at reply
          rw [List.getElem?_eq_none (Nat.le_of_not_gt bad)] at reply
          contradiction
      · simp [answer,rowEq,List.getElem?_eq_none (Nat.le_of_not_gt hg)] at reply
    · have rowEq : rows c r = [] := by
        change mappedRow source (fun i x => live+basis i+x) c r = _
        rw [mappedRow,dite_eq_left hr]
        change (((source i).clocks[c]?).getD []).map _ = _
        rw [List.getElem?_eq_none (Nat.le_of_not_gt hc)]
        rfl
      simp [answer,rowEq] at reply

end

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationOverlay
