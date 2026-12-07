module

public import DepthReduction.Uniform.TerminalMergeOverlayHandler
public import DepthReduction.Uniform.TerminalMergeCompactEntryAlphabet

/-! # Exact scalar and port replies for the source overlay -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeEntryOverlay

open Circuit CircuitCode TransferExecutor ShorCountTree

set_option backward.isDefEq.respectTransparency false

/-- The transfer rows precede the three source entry rows. Renaming a
source entry leaves its clock and gate order unchanged. -/
def sourceRows {k W : ℕ} {N : Fin k → ℕ} (value : PreparationWidthField → ℕ → ℕ) (live : ℕ)
    (src : (i : Fin k) → Program (Fin (N i))) (e : (i : Fin k) → Fin (N i) ↪ Fin W)
    (c r : ℕ) : List GateCode :=
  if c < 3 then transferClockBlock value live k c r
  else if h : r < k then
    ((encode ((src ⟨r,h⟩).map (Layer.rename (e ⟨r,h⟩)))).clocks[c-3]?).getD []
  else []

/-- Every emitted gate belongs to the controller's two-opcode alphabet. -/
theorem sourceRows_legal {k W : ℕ} {N : Fin k → ℕ}
    (value : PreparationWidthField → ℕ → ℕ) (live : ℕ)
    (src : (i : Fin k) → Program (Fin (N i))) (e : (i : Fin k) → Fin (N i) ↪ Fin W)
    (alphabet : ∀ i l, l ∈ src i → ∀ g ∈ l.gates, CompactEntryGate g)
    (c r : ℕ) (hr : r < k) {g : GateCode} (member : g ∈ sourceRows value live src e c r) :
    Legal g := by
  by_cases left : c < 3
  · rw [sourceRows, ite_eq_left left] at member
    exact RuntimeTransfer.transferClockBlock_legal value live k c r member
  · rw [sourceRows, ite_eq_right left, dite_eq_left hr] at member
    let i : Fin k := ⟨r, hr⟩
    cases clock : (encode ((src i).map (Layer.rename (e i)))).clocks[c-3]? with
    | none =>
      change g ∈ ((encode ((src i).map (Layer.rename (e i)))).clocks[c-3]?).getD [] at member
      rw [clock] at member
      cases member
    | some row =>
      change g ∈ ((encode ((src i).map (Layer.rename (e i)))).clocks[c-3]?).getD [] at member
      rw [clock] at member
      exact compactEntry_renamed_clocks_legal (src i) (alphabet i) (e i) (List.mem_of_getElem? clock) member

private theorem transfer_answer {k W live : ℕ} {N : Fin k → ℕ}
    (value : PreparationWidthField → ℕ → ℕ)
    (src : (i : Fin k) → Program (Fin (N i))) (e : (i : Fin k) → Fin (N i) ↪ Fin W)
    (req : Request) (ok : RuntimeTransfer.admitted k req) :
    RuntimeTransfer.answer value live k req = boundedAnswer W k (sourceRows value live src e) req := by
  cases req with
  | width => cases ok
  | gateCount c r | opcode c r _ | first c r _ | second c r _ =>
    change c < 3 ∧ r < k at ok
    have admitted : c < 6 ∧ r < k := ⟨by omega, ok.2⟩
    simp [RuntimeTransfer.answer, RuntimeTransfer.admitted, ok, boundedAnswer, inRange, admitted,
      answer, sourceRows]

section Entry

variable {k W : ℕ} {N : Fin k → ℕ}
    (value : PreparationWidthField → ℕ → ℕ) (live : ℕ)
    (src : (i : Fin k) → Program (Fin (N i))) (e : (i : Fin k) → Fin (N i) ↪ Fin W)

private theorem localRow {c : ℕ} (i : Fin k) {l : Layer (Fin (N i))}
    (found : (src i)[c]? = some l) :
    (encode (src i)).clocks[c]? = some (l.gates.map GateCode.encode) := by
  simp [encode, found]

private theorem placedRow {c : ℕ} (right : ¬ c < 3) (i : Fin k) {l : Layer (Fin (N i))}
    (found : (src i)[c-3]? = some l) :
    sourceRows value live src e c i.val = l.gates.map (fun g => GateCode.encode (g.rename (e i))) := by
  simp [sourceRows, right, i.isLt, encode, found, Layer.rename, List.map_map, Function.comp_def]

private theorem localLayer {c : ℕ} (i : Fin k)
    (three : depth (src i) = 3) (right : ¬ c < 3) (short : c < 6) :
    ∃ l ∈ src i, (src i)[c-3]? = some l := by
  have fit : c-3 < (src i).length := by
    change (src i).length = 3 at three
    omega
  exact ⟨(src i)[c-3], List.getElem_mem _, List.getElem?_eq_getElem fit⟩

end Entry

/-- A successful overlay request returns precisely the selected source
field, using the global address reader only for wire operands. -/
theorem sourceHandler_realizes {A T L R : Type} {k W : ℕ}
    (address : Handler RuntimeAddress.Request A) (transfer : Handler Request T)
    (localRead : Handler R L) (count : ℕ → ℕ → R) (field : ℕ → ℕ → ℕ → ℕ → R)
    (value : PreparationWidthField → ℕ → ℕ) (live : ℕ)
    (N : Fin k → ℕ) (src : (i : Fin k) → Program (Fin (N i)))
    (e : (i : Fin k) → Fin (N i) ↪ Fin W)
    (three : ∀ i, depth (src i) = 3)
    (alphabet : ∀ i l, l ∈ src i → ∀ g ∈ l.gates, CompactEntryGate g)
    (width : CallRuns address.step (address.start (.width k)) W)
    (port : ∀ (i : Fin k) (x : Fin (N i)),
      CallRuns address.step (address.start (.port k i.val x.val)) (e i x).val)
    (transferExact : transfer.Realizes (RuntimeTransfer.answer value live k))
    (countExact : ∀ (i : Fin k) (c : ℕ) {row : List GateCode},
      (encode (src i)).clocks[c]? = some row →
      CallRuns localRead.step (localRead.start (count i.val c)) row.length)
    (fieldExact : ∀ (i : Fin k) (c g j : ℕ) {row : List GateCode} {gate : GateCode} {v : ℕ},
      (encode (src i)).clocks[c]? = some row → row[g]? = some gate →
      (nativeGateFields gate)[j]? = some v →
      CallRuns localRead.step (localRead.start (field i.val c g j)) v) :
    (sourceHandler address transfer localRead count field k).Realizes
      (boundedAnswer W k (sourceRows value live src e)) := by
  intro req v reply
  have valid : inRange k req := by
    by_contra invalid
    simp [boundedAnswer, invalid] at reply
  have forwardTransfer (admitted : RuntimeTransfer.admitted k req) :=
    sourceHandler_transfer address transfer localRead count field k
      (transferExact req v ((transfer_answer value src e req admitted).trans reply))
  have inRow := reply
  rw [boundedAnswer, ite_eq_left valid] at inRow
  cases req with
  | width =>
    have eq : W = v := Option.some.inj inRow
    exact eq ▸ sourceHandler_address address transfer localRead count field k width
  | gateCount c r =>
    obtain ⟨hc, hr⟩ := valid
    by_cases left : c < 3
    · simpa only [sourceHandler, left, ite_true] using forwardTransfer ⟨left, hr⟩
    · let i : Fin k := ⟨r, hr⟩
      obtain ⟨l, _, layer⟩ := localLayer src i (three i) left hc
      have countRuns := countExact i (c-3) (localRow src i layer)
      change some (sourceRows value live src e c i.val).length = some v at inRow
      rw [placedRow value live src e left i layer, List.length_map] at inRow
      have eq := Option.some.inj inRow
      simp only [sourceHandler, left, ite_false]
      exact sourceHandler_scalar address transfer localRead count field k
        (by simpa only [List.length_map, eq] using countRuns)
  | opcode c r g | first c r g | second c r g =>
    obtain ⟨hc, hr⟩ := valid
    by_cases left : c < 3
    · simpa only [sourceHandler, left, ite_true] using forwardTransfer ⟨left, hr⟩
    · let i : Fin k := ⟨r, hr⟩
      obtain ⟨l, mem, layer⟩ := localLayer src i (three i) left hc
      have raw := localRow src i layer
      have placed := placedRow value live src e left i layer
      have existsGate : ∃ a : Gate (Fin (N i)), l.gates[g]? = some a := by
        cases seen : l.gates[g]? with
        | none =>
          simp only [answer] at inRow
          rw [placed, List.getElem?_map, seen] at inRow
          cases inRow
        | some a => exact ⟨a, rfl⟩
      obtain ⟨a, gate⟩ := existsGate
      have rawGate : (l.gates.map GateCode.encode)[g]? = some (GateCode.encode a) := by
        simp [List.getElem?_map, gate]
      have good := alphabet i l mem a (List.mem_of_getElem? gate)
      have runField (j x : ℕ) (atField : (nativeGateFields (GateCode.encode a))[j]? = some x) :=
        fieldExact i (c-3) g j raw rawGate atField
      simp only [answer] at inRow
      rw [placed, List.getElem?_map, gate] at inRow
      rcases good with ⟨q,rfl⟩ | ⟨q,t,neq,rfl⟩
      all_goals
        simp only [sourceHandler, left, ite_false]
        first
        | change none = some v at inRow
          cases inRow
        | change some 0 = some v at inRow
          have eq := Option.some.inj inRow
          exact eq ▸ sourceHandler_scalar address transfer localRead count field k (runField 0 0 rfl)
        | change some 3 = some v at inRow
          have eq := Option.some.inj inRow
          exact eq ▸ sourceHandler_scalar address transfer localRead count field k (runField 0 3 rfl)
        | change some (e i q).val = some v at inRow
          have eq := Option.some.inj inRow
          exact eq ▸ sourceHandler_wire address transfer localRead count field k r
            (runField 1 q.val rfl) (port i q)
        | change some (e i t).val = some v at inRow
          have eq := Option.some.inj inRow
          exact eq ▸ sourceHandler_wire address transfer localRead count field k r
            (runField 2 t.val rfl) (port i t)

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeEntryOverlay
