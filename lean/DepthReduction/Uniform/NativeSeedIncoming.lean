module

public import DepthReduction.Uniform.NativeTransferSource

/-! # The incoming seed term at an arbitrary transfer ordinal

A seed record can use any occupied entry of a growing native row. The
preceding frame key is still queried on the original gate tape. -/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedIncoming

open Circuit Seed CircuitCode SerializedSeedNames TerminalSeedSerialize NativeTransferSource

open SerializedSeedNames in
@[no_expose] def nativeIncomingTerm (degree : ℕ) (clock wire slot : Query) (axis : Axis)
    (k : Fin 6) : TermQuery :=
  let transfer := blockRowValue degree clock wire slot axis
  let previous := Query.arithAt .sub clock (smallQuery 1)
  let target := Query.arithAt .div transfer (smallQuery 2)
  let even := eqQuery (.arithAt .mod transfer (smallQuery 2)) (smallQuery 0)
  let rot := blockRotationQuery previous target
  let selected := TermQuery.select even
    (frameTermQuery sourceWidthQuery previous target rot .X k)
    (frameTermQuery sourceWidthQuery previous target rot .Z k)
  let live := .arithAt .mul (lessQuery (smallQuery 0) clock)
    (lessQuery slot (blockRowLength degree clock wire axis))
  selected.guard live

open SerializedSeedNames in
theorem nativeIncomingTerm_matches {n : ℕ} (p : Program (Fin n)) (j : ℕ) (q : Fin n)
    (axis : Axis) (degree : ℕ) (clock wire slot : Query) (pos s : ℕ)
    (ok : pos < ((encode p).bits.length+2)^degree)
    (ss : slot.eval (Input.ofList (encode p).bits) pos = s)
    (cx : clock.eval (Input.ofList (encode p).bits) pos = j)
    (wx : wire.eval (Input.ofList (encode p).bits) pos = q.val)
    (k : Fin 6) :
    (nativeIncomingTerm degree clock wire slot axis k).Matches (Input.ofList (encode p).bits) pos wireName
      (((ordinaryBlock p j).transfer (q,axis))[s]?.bind
        (fun i => (ordinaryPrevious p j i)[k.val]?)) := by
  let t := Input.ofList (encode p).bits
  let transfer := blockRowValue degree clock wire slot axis
  let previous := Query.arithAt .sub clock (smallQuery 1)
  let target := Query.arithAt .div transfer (smallQuery 2)
  let even := eqQuery (.arithAt .mod transfer (smallQuery 2)) (smallQuery 0)
  let rot := blockRotationQuery previous target
  let xterm := frameTermQuery sourceWidthQuery previous target rot .X k
  let zterm := frameTermQuery sourceWidthQuery previous target rot .Z k
  let live := Query.arithAt .mul (lessQuery (smallQuery 0) clock)
    (lessQuery slot (blockRowLength degree clock wire axis))
  have bw : sourceWidthQuery.eval t pos = n := by
    simpa [t, encode] using (sourceHeader_eval (encode p) pos).1
  have bj : previous.eval t pos = j-1 := by
    change clock.eval t pos - (smallQuery 1).eval t pos = _
    rw [smallQuery_eval, show clock.eval t pos = j from cx]
  have rows := blockRow_exact p degree j q axis clock wire pos ok cx wx
  have count := rows.1
  have mask : live.eval t pos =
      (decide (0 < j) && decide (s < ((ordinaryBlock p j).transfer (q,axis)).length)).toNat := by
    change (lessQuery (smallQuery 0) clock).eval t pos *
      (lessQuery slot (blockRowLength degree clock wire axis)).eval t pos = _
    rw [lessQuery_eval, lessQuery_eval, smallQuery_eval, show slot.eval t pos = s from ss,
      show clock.eval t pos = j from cx,
      show (blockRowLength degree clock wire axis).eval t pos = _ from count]
    cases (decide (0 < j)) <;>
      cases (decide (s < ((ordinaryBlock p j).transfer (q,axis)).length)) <;> decide
  change (TermQuery.guard live (TermQuery.select even xterm zterm)).Matches t pos wireName _
  cases lookup : ((ordinaryBlock p j).transfer (q,axis))[s]? with
  | none =>
    have out := List.getElem?_eq_none_iff.mp lookup
    simp [TermQuery.guard, TermQuery.Matches, Query.eval, Arith.eval, mask, Nat.not_lt_of_ge out]
  | some i =>
    have inBounds := (List.getElem?_eq_some_iff.mp lookup).1
    by_cases zero : j = 0
    · simp [TermQuery.guard, TermQuery.Matches, ordinaryPrevious, zero, Query.eval, Arith.eval, mask]
    · have yes : live.eval t pos = true.toNat := by simp [mask, Nat.pos_of_ne_zero zero, inBounds]
      have which := (List.getElem?_eq_some_iff.mp lookup).2
      have code := rows.2 slot ⟨s,inBounds⟩ ss
      rw [which] at code
      have dest : target.eval t pos = i.1.val := by
        change transfer.eval t pos / (smallQuery 2).eval t pos = _
        rw [smallQuery_eval, code]
        obtain ⟨w,a⟩ := i
        cases a <;> simp [TerminalSeedTransfer.coordCode, TerminalSeedTransfer.coordinate,
          TerminalSeedTransfer.axisBit]; omega
      have mode : even.eval t pos = (decide (i.2 = .X)).toNat := by
        dsimp only [even]
        rw [eqQuery_eval]
        change (decide (transfer.eval t pos % (smallQuery 2).eval t pos = (smallQuery 0).eval t pos)).toNat = _
        rw [smallQuery_eval, smallQuery_eval, code]
        obtain ⟨w,a⟩ := i
        cases a <;> simp [TerminalSeedTransfer.coordCode, TerminalSeedTransfer.coordinate,
          TerminalSeedTransfer.axisBit]
      have rd := blockRotationQuery_eval p (j-1) i.1 previous target pos bj dest
      have hx := frameTermQuery_matches (ordinaryBlock p (j-1)) (j-1) i.1 .X k
        sourceWidthQuery previous target rot t pos bw bj dest rd
      have hz := frameTermQuery_matches (ordinaryBlock p (j-1)) (j-1) i.1 .Z k
        sourceWidthQuery previous target rot t pos bw bj dest rd
      have selected := TermQuery.select_matches t pos wireName even (decide (i.2 = .X)) mode
        xterm zterm _ _ hx hz
      have chosen := TermQuery.guard_matches t pos wireName live _ true _ yes selected
      obtain ⟨w,a⟩ := i
      cases a <;> simpa [ordinaryPrevious, zero] using chosen


end DepthReduction.Uniform.NativeSeedIncoming
