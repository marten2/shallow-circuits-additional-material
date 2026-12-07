module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationCutOld

/-! # Predecessor coordinates for private cut entries

A copied literal belongs to the boundary immediately after its own
monomial bank. Enumerate that bank's runtime monomial rectangle and
test each occupied literal against the source cut table.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode Manuscript TerminalNameFlatten TerminalSeedSerialize SerializedSeedNames
  TerminalSourceOrdinaryFrame TerminalSourceNamedFrame ShorProductCoefficientStream ShorProductExtensionPacking

open scoped Classical

def priorBoundary (boundary : Query) : Query := .arithAt .sub boundary (smallQuery 1)

def copySlots (k : ℕ) : Query :=
  let b := positionQuery k
  chooseQuery (eqQuery b (smallQuery 0)) (smallQuery 0)
    (.arithAt .mul (bankSizeQuery k (priorBoundary b)) (smallQuery 12))

def cutCopyField (k : ℕ) (keep : Bool) : Query :=
  let d := (copySlots k).outputDegree
  let bank := priorBoundary (packedRequest k d)
  let slot := packedOffset k d
  let mono := Query.arithAt .div slot (smallQuery 12)
  let literal := Query.arithAt .mod slot (smallQuery 12)
  let raw := sourceLiteralQuery (k+d) bank mono literal
  if keep then
    .arithAt .mul (lessQuery literal (arityQuery (k+d) bank mono))
      (eqQuery (.reindex ordinaryAnyCut raw) (smallQuery 0))
  else eliminatedLiteralQuery raw bank mono

theorem copySlots_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k : ℕ) (b : Fin ((tapeRelayBanks p).length+1))
    (room : b.val < ((encode p).bits.length+2)^k) :
    (copySlots k).eval (Input.ofList (encode p).bits) b.val =
      if h : b.val = 0 then 0 else
        ((tapeRelayBanks p)[b.val-1]'(by have := b.isLt; omega)).length * 12 := by
  let t := Input.ofList (encode p).bits
  let q := positionQuery k
  have request : q.eval t b.val = b.val := positionQuery_eval _ _ _ room
  let test := eqQuery q (smallQuery 0)
  have flag : test.eval t b.val = (decide (b.val = 0)).toNat := by
    simp only [test,eqQuery_eval,request,smallQuery_eval]
  change (chooseQuery test (smallQuery 0)
    (.arithAt .mul (bankSizeQuery k (priorBoundary q)) (smallQuery 12))).eval t b.val = _
  rw [chooseQuery_eval _ _ _ _ _ (flag ▸ Bool.toNat_le _),flag]
  by_cases h : b.val = 0
  · simp [h]
  · have predVal : (priorBoundary q).eval t b.val = b.val-1 := by
      simp only [priorBoundary,Query.eval,Arith.eval,request,smallQuery_eval]
    have predFit : b.val - 1 < (tapeRelayBanks p).length := by have := b.isLt; omega
    have predNum : b.val-1 < (numericSeedBanks (tapeRelayBanks p)).length := by
      simpa only [numericSeedBanks,List.length_map] using predFit
    have bankSize := bankSizeQuery_eval p ordinary k (priorBoundary q) b.val (b.val-1) room predVal predNum
    simp only [h,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false,dite_false]
    change (bankSizeQuery k (priorBoundary q)).eval t b.val * (smallQuery 12).eval t b.val = _
    rw [bankSize,smallQuery_eval]
    simp only [numericSeedBanks,List.getElem_map,List.length_map]

theorem cutCopyField_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k : ℕ) (b : Fin ((tapeRelayBanks p).length+1))
    (room : b.val < ((encode p).bits.length+2)^k) (j : ℕ)
    (fits : j < (copySlots k).eval (Input.ofList (encode p).bits) b.val) :
    let t := Input.ofList (encode p).bits
    let pos := addressOf t (copySlots k).outputDegree b.val j
    let pred : Fin (tapeRelayBanks p).length := ⟨b.val-1, by
      have bound := b.isLt
      have h := copySlots_eval p ordinary k b room
      by_cases hz : b.val = 0
      · rw [h,dite_eq_left hz] at fits
        omega
      · omega⟩
    let mono : Fin ((tapeRelayBanks p).get pred).length := ⟨j/12, by
      have h := copySlots_eval p ordinary k b room
      split at h
      · omega
      · change j/12 < ((tapeRelayBanks p)[b.val-1]'(show b.val-1 < _ from pred.isLt)).length
        rw [h] at fits
        omega⟩
    let term := OccurrenceGraph.term (orderedRelayChain p).banks ⟨pred,mono⟩
    (cutCopyField k true).eval t pos = (if h : j%12 < term.length then
      (decide (Elim.ReadOnly (orderedRelayChain p) term[j%12])).toNat else 0) ∧
      ∀ h : j%12 < term.length, (cutCopyField k false).eval t pos =
        eliminatedName wireName (Elim.lit (orderedRelayChain p) ⟨pred,mono⟩ ⟨term[j%12],List.getElem_mem h⟩) := by
  classical
  let t := Input.ofList (encode p).bits
  let d := (copySlots k).outputDegree
  let pos := addressOf t d b.val j
  let banks := numericSeedBanks (tapeRelayBanks p)
  have nz : b.val ≠ 0 := by
    intro bad
    rw [copySlots_eval p ordinary k b room,dite_eq_left bad] at fits
    omega
  have predFit : b.val-1 < (tapeRelayBanks p).length := by have := b.isLt; omega
  let pred : Fin (tapeRelayBanks p).length := ⟨b.val-1,predFit⟩
  have monoFit : j/12 < ((tapeRelayBanks p).get pred).length := by
    rw [copySlots_eval p ordinary k b room,dite_eq_right nz] at fits
    change j/12 < ((tapeRelayBanks p)[b.val-1]'predFit).length
    omega
  let mono : Fin ((tapeRelayBanks p).get pred).length := ⟨j/12,monoFit⟩
  let v : OccurrenceGraph.Site (orderedRelayChain p).banks := ⟨pred,mono⟩
  let term := OccurrenceGraph.term (orderedRelayChain p).banks v
  change (cutCopyField k true).eval t pos = (if h : j%12 < term.length then
    (decide (Elim.ReadOnly (orderedRelayChain p) term[j%12])).toNat else 0) ∧
      ∀ h : j%12 < term.length, (cutCopyField k false).eval t pos =
        eliminatedName wireName (Elim.lit (orderedRelayChain p) v ⟨term[j%12],List.getElem_mem h⟩)
  let bank := priorBoundary (packedRequest k d)
  let slot := packedOffset k d
  let m := Query.arithAt .div slot (smallQuery 12)
  let a := Query.arithAt .mod slot (smallQuery 12)
  let raw := sourceLiteralQuery (k+d) bank m a
  have jFit : j < (t.length+2)^d := fits.trans ((copySlots k).eval_lt _ _)
  have loc := packedSplit_eval k d t b.val j room jFit
  have pFit : pos < (t.length+2)^(k+d) := by
    have roomT : b.val < (t.length+2)^k := room
    simpa only [pos,addressOf,Query.requestAddress,Nat.mod_eq_of_lt roomT] using
      Query.requestAddress_lt (degree := k) (request := b.val) jFit
  have bankVal : bank.eval t pos = b.val-1 := by
    simp only [bank,priorBoundary,Query.eval,Arith.eval,pos,loc.1,smallQuery_eval]
  have mVal : m.eval t pos = j/12 := by simp only [m,Query.eval,Arith.eval,slot,pos,loc.2,smallQuery_eval]
  have aVal : a.eval t pos = j%12 := by simp only [a,Query.eval,Arith.eval,slot,pos,loc.2,smallQuery_eval]
  have rawBank : b.val-1 < banks.length := by
    simpa only [banks,numericSeedBanks,List.length_map] using predFit
  have rawMono : j/12 < banks[b.val-1].length := by
    simpa only [banks,numericSeedBanks,List.getElem_map,List.get_eq_getElem,List.length_map,pred] using monoFit
  have sameTerm : banks[b.val-1][j/12] = term.map wireName := bankCoordinate_equality p v
  have arity : (arityQuery (k+d) bank m).eval t pos = term.length := by
    rw [arityQuery_eval p ordinary _ _ _ _ _ _ pFit bankVal mVal rawBank rawMono,sameTerm,List.length_map]
  have rawVal (ha : j%12 < term.length) : raw.eval t pos = wireName term[j%12] := by
    have ha' : j%12 < banks[b.val-1][j/12].length := by simpa [sameTerm] using ha
    dsimp only [raw]
    rw [sourceLiteralQuery_eval p ordinary _ _ _ _ _ _ _ _ pFit bankVal mVal aVal rawBank rawMono ha',
      List.getElem_of_eq sameTerm,List.getElem_map]
  constructor
  · change (lessQuery a (arityQuery (k+d) bank m)).eval t pos *
      (eqQuery (.reindex ordinaryAnyCut raw) (smallQuery 0)).eval t pos = _
    rw [lessQuery_eval,aVal,arity,eqQuery_eval,smallQuery_eval]
    by_cases live : j%12 < term.length
    · simp only [live,decide_true,Bool.toNat_true,one_mul,dite_true]
      change (decide (ordinaryAnyCut.eval t (raw.eval t pos) = 0)).toNat = _
      rw [rawVal live]
      have mem : term[j%12] ∈ (relayChain (ofOrdinary p)).wires := by
        rw [← orderedRelay_wires p ordinary]
        exact Elim.wire_of_term (List.getElem_mem live)
      have readOnly : ordinaryAnyCut.eval t (wireName term[j%12]) = 0 ↔
          Elim.ReadOnly (orderedRelayChain p) term[j%12] :=
        ordinaryAnyCut_eval p ordinary ⟨term[j%12],mem⟩
      exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using readOnly))
    · simp [live]
  · intro live
    exact eliminatedLiteralQuery_ordered p ordinary v ⟨term[j%12],List.getElem_mem live⟩
      raw bank m pos (rawVal live) bankVal mVal

end DepthReduction.Uniform.TerminalOrdinaryElimination
