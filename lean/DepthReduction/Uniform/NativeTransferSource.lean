module

public import DepthReduction.Uniform.NativeTransferIndexedRow

/-! # Encoded source to native transfer row

Every source block is queried on the original raw tape. A supporting gate
is found by a scan of the selected clock, and its ordered row is read at
one ordinal. An untouched wire and the final write-only block each use
the identity row. -/

@[expose] public section

namespace DepthReduction.Uniform.NativeTransferSource

open Circuit Seed CircuitCode SerializedScan TerminalSeedSerialize TerminalSeedTransfer
  NativePhysicalTransferRows NativeTransferScan NativeTransferGate NativeTransferIndexedRow

@[no_expose] def identityAt (wire : Query) (a : Axis) : Query :=
  .arithAt .add (.arithAt .mul (smallQuery 2) wire) (smallQuery (axisBit a))

theorem identityAt_eval (t : Input) (r : ℕ) {n : ℕ} (q : Fin n) (wire : Query) (a : Axis)
    (w : wire.eval t r = q.val) : (identityAt wire a).eval t r = coordCode (q,a) := by
  simp [identityAt,Query.eval,Arith.eval,w,coordCode,coordinate]

@[no_expose] def clockRowLength (degree : ℕ) (clock wire : Query) (a : Axis) : Query :=
  ifEq (existsSupportingGate degree clock wire) (smallQuery 1)
    (gateRowLengthAt degree clock (firstSupportingGate degree clock wire) wire a) (smallQuery 1)

@[no_expose] def clockRowValue (degree : ℕ) (clock wire index : Query) (a : Axis) : Query :=
  ifEq (existsSupportingGate degree clock wire) (smallQuery 1)
    (gateRowValueAt clock (firstSupportingGate degree clock wire) wire index a) (identityAt wire a)

private theorem encodedGate_eq {n : ℕ} (p : Program (Fin n)) (j : Fin p.length)
    (i : ℕ) (hi : i < p[j.val].gates.length) :
    let c := encode p
    let k : Fin c.clocks.length := ⟨j.val, by simp [c,encode]⟩
    c.clocks[k.val][i]'(by simpa [c,k,encode] using hi) =
      GateCode.encode p[j.val].gates[i] := by
  simp [encode]

/-- The two indexed queries agree with the exact ordered row of the
original clock, including fanout with a number of targets growing with width. -/
theorem clockRow_exact {n : ℕ} (p : Program (Fin n)) (degree : ℕ) (j : Fin p.length)
    (q : Fin n) (a : Axis) (clock wire : Query) (r : ℕ)
    (ok : r < ((encode p).bits.length+2)^degree)
    (cj : clock.eval (Input.ofList (encode p).bits) r = j.val)
    (wq : wire.eval (Input.ofList (encode p).bits) r = q.val) :
    let t := Input.ofList (encode p).bits
    let row := (Seed.ofPhysical p[j.val]).transfer (q,a)
    (clockRowLength degree clock wire a).eval t r = row.length ∧
      ∀ index : Query, ∀ i : Fin row.length, index.eval t r = i.val →
        (clockRowValue degree clock wire index a).eval t r = coordCode row[i.val] := by
  let c := encode p
  let t := Input.ofList c.bits
  let l := p[j.val]
  let k : Fin c.clocks.length := ⟨j.val,by simp [c,encode]⟩
  let row := (Seed.ofPhysical l).transfer (q,a)
  have rows : c.clocks[k.val] = l.gates.map GateCode.encode := by simp [c,k,l,encode]
  have eqLen : c.clocks[k.val].length = l.gates.length := by simp [rows]
  have support (i : ℕ) (hi : i < l.gates.length) :
      supports (c.clocks[k.val][i]'(eqLen.symm ▸ hi)) q.val ↔ q ∈ l.gates[i].support := by
    rw [encodedGate_eq p j i hi]
    exact supports_encode _ _
  have any : (existsSupportingGate degree clock wire).eval t r =
      (decide (∃ g ∈ l.gates, q ∈ g.support)).toNat := by
    have read := existsSupportingGate_eval degree c k clock wire r q.val ok cj wq
    have equivalent : (∃ g ∈ c.clocks[k.val], supports g q.val) ↔ ∃ g ∈ l.gates, q ∈ g.support := by
      simp [rows,List.mem_map,supports_encode]
    rw [read]
    simp [equivalent]
  change (clockRowLength degree clock wire a).eval t r = row.length ∧ _
  by_cases hit : ∃ g ∈ l.gates, q ∈ g.support
  · obtain ⟨g,gm,gs⟩ := hit
    obtain ⟨slot,slotFit,code⟩ := List.mem_iff_getElem.mp gm
    let selected : Fin c.clocks[k.val].length := ⟨slot,eqLen.symm ▸ slotFit⟩
    have selectedHit : supports c.clocks[k.val][selected.val] q.val := (support slot slotFit).2 (code ▸ gs)
    have before (i : ℕ) (hi : i < selected.val) (iFit : i < c.clocks[k.val].length) :
        ¬ supports c.clocks[k.val][i] q.val := by
      have small : i < l.gates.length := eqLen ▸ iFit
      intro overlap
      have ds := List.pairwise_iff_getElem.mp l.disjoint i slot small slotFit hi
      exact Finset.disjoint_left.mp ds ((support i small).1 overlap) (code ▸ gs)
    have scanner := firstSupportingGate_eval degree c k clock wire r q.val ok cj wq selected selectedHit before
    have source : (rowCodes c.clocks[k.val][selected.val] q.val a) = row.map coordCode := by
      rw [encodedGate_eq p j slot slotFit,code,rowCodes_eq_localRow]
      change _ = ((Seed.ofPhysical l).transfer (q,a)).map coordCode
      rw [transfer_of_gate l (q,a) g gm gs]
    have live : (existsSupportingGate degree clock wire).eval t r = 1 := by
      rw [any]
      simp [show ∃ g ∈ l.gates, q ∈ g.support from ⟨g,gm,gs⟩]
    constructor
    · rw [clockRowLength,ifEq_eval,smallQuery_eval,live,ite_eq_left rfl]
      rw [gateRowLengthAt_eval degree c k selected clock _ wire a r q.val ok cj scanner wq,source]
      simp
    · intro index i hi
      change (clockRowValue degree clock wire index a).eval t r = coordCode row[i.val]
      rw [clockRowValue,ifEq_eval,smallQuery_eval,live,ite_eq_left rfl]
      have fit : i.val < (rowCodes c.clocks[k.val][selected.val] q.val a).length := by
        rw [source,List.length_map]
        exact i.isLt
      have value := gateRowValueAt_eval c k selected clock _ wire index a r q.val i.val cj scanner wq hi fit
      rw [value]
      simp [source,List.getElem_map]
  · have off : ∀ g ∈ l.gates, q ∉ g.support := by simpa only [not_exists,not_and] using hit
    have idle : row = [(q,a)] := transfer_of_untouched l (q,a) off
    have inactive : (existsSupportingGate degree clock wire).eval t r = 0 := by simp [any,hit]
    constructor
    · rw [clockRowLength,ifEq_eval,smallQuery_eval,inactive,ite_eq_right (by decide),idle]
      rfl
    · intro index i _
      change (clockRowValue degree clock wire index a).eval t r = coordCode row[i.val]
      rw [clockRowValue,ifEq_eval,smallQuery_eval,inactive,ite_eq_right (by decide),identityAt_eval t r q wire a wq]
      have i0 : i.val = 0 := by have fit := i.isLt; change _ < row.length at fit; simp [idle] at fit; omega
      simp [idle,i0]

@[no_expose] def blockRowLength (degree : ℕ) (clock wire : Query) (a : Axis) : Query :=
  ifEq (lessQuery clock sourceDepthQuery) (smallQuery 1) (clockRowLength degree clock wire a) (smallQuery 1)

@[no_expose] def blockRowValue (degree : ℕ) (clock wire index : Query) (a : Axis) : Query :=
  ifEq (lessQuery clock sourceDepthQuery) (smallQuery 1) (clockRowValue degree clock wire index a) (identityAt wire a)

/-- Includes the compiler's write-only block. Its row is the identity
irrespective of the target arity profile of source fanouts. -/
theorem blockRow_exact {n : ℕ} (p : Program (Fin n)) (degree j : ℕ)
    (q : Fin n) (a : Axis) (clock wire : Query) (r : ℕ)
    (ok : r < ((encode p).bits.length+2)^degree)
    (cj : clock.eval (Input.ofList (encode p).bits) r = j)
    (wq : wire.eval (Input.ofList (encode p).bits) r = q.val) :
    let t := Input.ofList (encode p).bits
    let row := (ordinaryBlock p j).transfer (q,a)
    (blockRowLength degree clock wire a).eval t r = row.length ∧
      ∀ index : Query, ∀ i : Fin row.length, index.eval t r = i.val →
        (blockRowValue degree clock wire index a).eval t r = coordCode row[i.val] := by
  let t := Input.ofList (encode p).bits
  let row := (ordinaryBlock p j).transfer (q,a)
  have depth : sourceDepthQuery.eval t r = p.length := by
    simpa [t,encode] using (sourceHeader_eval (encode p) r).2
  change clock.eval t r = j at cj
  have mask : (lessQuery clock sourceDepthQuery).eval t r = (decide (j < p.length)).toNat := by
    simp [lessQuery_eval,cj,depth]
  change (blockRowLength degree clock wire a).eval t r = row.length ∧ _
  by_cases atClock : j < p.length
  · have both := clockRow_exact p degree ⟨j,atClock⟩ q a clock wire r ok cj wq
    have present : (lessQuery clock sourceDepthQuery).eval t r = 1 := by simp [mask,atClock]
    constructor
    · rw [blockRowLength,ifEq_eval,smallQuery_eval,present,ite_eq_left rfl]
      simpa only [row,ordinaryBlock,dite_eq_left atClock] using both.1
    · have eqRow : row = (Seed.ofPhysical p[j]).transfer (q,a) := by simp [row,ordinaryBlock,atClock]
      intro index i hi
      change (blockRowValue degree clock wire index a).eval t r = coordCode row[i.val]
      rw [blockRowValue,ifEq_eval,smallQuery_eval,present,ite_eq_left rfl]
      have value := both.2 index ⟨i.val,eqRow ▸ i.isLt⟩ hi
      simpa only [eqRow] using value
  · have idle : row = [(q,a)] := by simp [row,ordinaryBlock,atClock]
    have absent : (lessQuery clock sourceDepthQuery).eval t r = 0 := by simp [mask,atClock]
    constructor
    · rw [blockRowLength,ifEq_eval,smallQuery_eval,absent,ite_eq_right (by decide),idle]
      rfl
    · intro index i _
      change (blockRowValue degree clock wire index a).eval t r = coordCode row[i.val]
      rw [blockRowValue,ifEq_eval,smallQuery_eval,absent,ite_eq_right (by decide),identityAt_eval t r q wire a wq]
      have i0 : i.val = 0 := by have fit := i.isLt; change _ < row.length at fit; simp [idle] at fit; omega
      simp [idle,i0]

end DepthReduction.Uniform.NativeTransferSource
