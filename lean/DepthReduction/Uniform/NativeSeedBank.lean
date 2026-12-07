module

public import DepthReduction.Uniform.NativeSeedTerm
public import DepthReduction.Uniform.NativeSeedGrid
public import DepthReduction.Uniform.TerminalMergeBankIndexed

/-! # Emit seed banks directly from the native source

Each wire-axis position has a polynomial candidate grid sized from the
original source width. The serializer counts and emits the occupied rows
in order, preserving repeated occurrences. -/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedBank

open Circuit Seed CircuitCode Bank SerializedScan SerializedSeedNames TerminalSeedSerialize TerminalNameFlatten
  NativePhysicalTransferRows NativeSeedTerm NativeSeedGrid ShorProductCoefficientStream
  ShorProductExtensionPacking TerminalMergeSchedule

def axisSlots (n : ℕ) : ℕ := ((2*n)*6+1)*9

@[no_expose] def axisSlotsAt : Query :=
  .arithAt .mul (.arithAt .add (.arithAt .mul (.arithAt .mul (smallQuery 2) sourceWidthQuery)
    (smallQuery 6)) (smallQuery 1)) (smallQuery 9)

@[no_expose] def candidateCount : Query :=
  .arithAt .mul (.arithAt .mul (smallQuery 2) sourceWidthQuery) axisSlotsAt

@[no_expose] def nativeCandidate (degree : ℕ) (clock slot : Query) : TermQuery :=
  let coordinate := Query.arithAt .div slot axisSlotsAt
  let wire := Query.arithAt .div coordinate (smallQuery 2)
  let template := Query.arithAt .mod slot axisSlotsAt
  let x := eqQuery (.arithAt .mod coordinate (smallQuery 2)) (smallQuery 0)
  TermQuery.select x (nativeTermAt degree clock wire template .X)
    (nativeTermAt degree clock wire template .Z)

def candidateSpec {n : ℕ} (p : Program (Fin n)) (j s : ℕ) : Option (List (Wire n)) :=
  let coordinate := s/axisSlots n
  if h : coordinate/2 < n then
    termSlot (ordinaryBlock p j) j (⟨coordinate/2,h⟩,if coordinate%2 = 0 then .X else .Z)
      (ordinaryPrevious p j) (s%axisSlots n)
  else none

private theorem width_eq {n : ℕ} (p : Program (Fin n)) (r : ℕ) :
    sourceWidthQuery.eval (Input.ofList (encode p).bits) r = n := by
  simpa [encode] using (sourceHeader_eval (encode p) r).1

private theorem axisSlotsAt_eval {n : ℕ} (p : Program (Fin n)) (r : ℕ) :
    axisSlotsAt.eval (Input.ofList (encode p).bits) r = axisSlots n := by
  simp [axisSlotsAt,axisSlots,Query.eval,Arith.eval,smallQuery_eval,width_eq p]

theorem candidateCount_eval {n : ℕ} (p : Program (Fin n)) (r : ℕ) :
    candidateCount.eval (Input.ofList (encode p).bits) r = (2*n)*axisSlots n := by
  change (smallQuery 2).eval _ _ * sourceWidthQuery.eval _ _ * axisSlotsAt.eval _ _ = _
  rw [smallQuery_eval,width_eq p,axisSlotsAt_eval p]

theorem nativeCandidate_matches {n : ℕ} (p : Program (Fin n)) (degree j : ℕ) (clock slot : Query)
    (r s : ℕ) (fit : r < ((encode p).bits.length+2)^degree) (inside : s < (2*n)*axisSlots n)
    (cj : clock.eval (Input.ofList (encode p).bits) r = j)
    (ss : slot.eval (Input.ofList (encode p).bits) r = s) :
    (nativeCandidate degree clock slot).Matches (Input.ofList (encode p).bits) r wireName (candidateSpec p j s) := by
  let t := Input.ofList (encode p).bits
  let coordinate := Query.arithAt .div slot axisSlotsAt
  let wire := Query.arithAt .div coordinate (smallQuery 2)
  let template := Query.arithAt .mod slot axisSlotsAt
  let x := eqQuery (.arithAt .mod coordinate (smallQuery 2)) (smallQuery 0)
  change slot.eval t r = s at ss
  have coord : coordinate.eval t r = s/axisSlots n := by
    change slot.eval t r / axisSlotsAt.eval t r = _
    rw [ss,axisSlotsAt_eval p]
  have port : wire.eval t r = (s/axisSlots n)/2 := by
    change coordinate.eval t r / (smallQuery 2).eval t r = _
    rw [coord,smallQuery_eval]
  have subslot : template.eval t r = s%axisSlots n := by
    change slot.eval t r % axisSlotsAt.eval t r = _
    rw [ss,axisSlotsAt_eval p]
  have nonzero : 0 < axisSlots n := by simp [axisSlots]
  have addr := (Nat.div_lt_iff_lt_mul nonzero).2 inside
  have portFit : (s/axisSlots n)/2 < n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by omega)
  let q : Fin n := ⟨(s/axisSlots n)/2,portFit⟩
  have axisFlag : x.eval t r = (decide (s/axisSlots n%2 = 0)).toNat := by
    rw [eqQuery_eval,smallQuery_eval]
    change (decide (coordinate.eval t r % (smallQuery 2).eval t r = 0)).toNat = _
    rw [coord,smallQuery_eval]
  have xx := nativeTermAt_matches p degree j q .X clock wire template r (s%axisSlots n) fit cj port subslot
  have zz := nativeTermAt_matches p degree j q .Z clock wire template r (s%axisSlots n) fit cj port subslot
  have matchPick := TermQuery.select_matches t r wireName x (decide (s/axisSlots n%2 = 0))
    axisFlag _ _ _ _ xx zz
  by_cases even : s/axisSlots n%2 = 0 <;> simpa [nativeCandidate,candidateSpec,q,portFit,even] using matchPick

private theorem transferLength_le {n : ℕ} (l : Layer (Fin n)) (i : Coord n) :
    ((ofPhysical l).transfer i).length ≤ 2*n := by
  have h : ((ofPhysical l).transfer i).toFinset ⊆ (coords n).toFinset := by
    intro j hj
    obtain ⟨q,a⟩ := j
    cases a <;> simp [coords,List.mem_flatMap]
  rw [← List.toFinset_card_of_nodup (physicalRow_nodup l i)]
  refine (Finset.card_le_card h).trans ((List.toFinset_card_le _).trans ?_)
  have len : (coords n).length = n*2 := by
    rw [coords,List.length_flatMap]
    simp
  omega

private theorem previousBound {n : ℕ} (p : Program (Fin n)) (j : ℕ) (i : Coord n) :
    (ordinaryPrevious p j i).length ≤ 6 := by
  by_cases z : j = 0
  · simp [ordinaryPrevious,z]
  · unfold ordinaryPrevious
    rw [ite_eq_right z,SerializedSeedFrame.frame_length]
    split <;> (try split) <;> decide

theorem nativeCandidate_bank {n : ℕ} (p : Program (Fin n)) (hn : 0 < n) (j : ℕ) :
    (List.range ((2*n)*axisSlots n)).filterMap (candidateSpec p j) =
      Seed.bank (ordinaryBlock p j) j (ordinaryPrevious p j) := by
  let l := ordinaryBlock p j
  let prev := ordinaryPrevious p j
  have cap (i : Coord n) : (l.transfer i).length ≤ 2*n := by
    unfold l ordinaryBlock
    split
    · exact transferLength_le _ _
    · simp; omega
  let term (q : Fin n) (a : Axis) :=
    mul (lit (.source j (q,a)) ++ sum ((l.transfer (q,a)).map prev)) (Seed.phase l j (q,a))
  let lookup (i k : ℕ) : Option (List (Wire n)) :=
    if h : i/2 < n then termSlot l j (⟨i/2,h⟩,if i%2 = 0 then .X else .Z) prev k else none
  have positive : 0 < axisSlots n := by simp [axisSlots]
  change (List.range ((2*n)*axisSlots n)).filterMap (fun s => lookup (s/axisSlots n) (s%axisSlots n)) = _
  rw [filterMap_grouped (2*n) (axisSlots n) positive lookup]
  let coordsAt (i : ℕ) : List (List (Wire n)) :=
    if h : i/2 < n then term ⟨i/2,h⟩ (if i%2 = 0 then .X else .Z) else []
  have each (i : ℕ) (hi : i ∈ List.range (2*n)) :
      (List.range (axisSlots n)).filterMap (lookup i) = coordsAt i := by
    have bound : i/2 < n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by simpa [Nat.mul_comm] using List.mem_range.mp hi)
    simp only [lookup,coordsAt,dite_eq_left bound,axisSlots]
    exact nativeTermSlots_exact l j _ prev (2*n) (cap _) (previousBound p j)
  rw [List.flatMap_congr each]
  have indexing (q : ℕ) (hq : q < n) :
      coordsAt (2*q) ++ coordsAt (2*q+1) = term ⟨q,hq⟩ .X ++ term ⟨q,hq⟩ .Z := by
    have h₀ : (2*q)/2 = q := by omega
    have h₁ : (2*q+1)/2 = q := by omega
    have h₂ : (2*q)%2 = 0 := by omega
    simp [coordsAt,h₀,h₁,h₂,hq]
  have grouped (m : ℕ) : (List.range (2*m)).flatMap coordsAt =
      (List.range m).flatMap (fun k => coordsAt (2*k) ++ coordsAt (2*k+1)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ,List.range_add,List.flatMap_append,ih]
      conv_rhs => rw [List.range_succ,List.flatMap_append]
      rw [show List.range 2 = [0,1] by decide]
      simp
  rw [grouped n]
  simp only [Seed.bank,Seed.coords,sum,← List.flatMap_def,List.flatMap_assoc]
  have portOrder : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [← portOrder,List.flatMap_map]
  apply List.flatMap_congr
  intro q _
  simpa [term,l,prev,Bank.sum,← List.flatMap_def] using indexing q.val q.isLt

@[no_expose] def emitBank (degree : ℕ) : Transducer :=
  indexedCandidateBank degree candidateCount
    (nativeCandidate (degree+candidateCount.outputDegree)
      (packedRequest degree candidateCount.outputDegree) (packedOffset degree candidateCount.outputDegree))

private theorem bankAddress_lt (k d : ℕ) (t : Input) (j s : ℕ)
    (ok : j < (t.length+2)^k) (enough : s < (t.length+2)^d) :
    addressOf t d j s < (t.length+2)^(k+d) := by
  have atAddress := @Query.requestAddress_lt k d t.length j s enough
  change (j%(t.length+2)^k)*(t.length+2)^d+s < _ at atAddress
  rw [Nat.mod_eq_of_lt ok] at atAddress
  exact atAddress

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The gate tape and clock ordinal alone determine the serialized native
seed bank. The final write-only block is supported by the same machine. -/
theorem emitBank_read {n : ℕ} (p : Program (Fin n)) (hn : 0 < n) (degree j : ℕ)
    (ok : j < ((encode p).bits.length+2)^degree) :
    indexedOutput degree (emitBank degree) (Input.ofList (encode p).bits) j =
      Input.ofList (putBank ((Seed.bank (ordinaryBlock p j) j (ordinaryPrevious p j)).map (List.map wireName))) := by
  let t := Input.ofList (encode p).bits
  let d := candidateCount.outputDegree
  let c := nativeCandidate (degree+d) (packedRequest degree d) (packedOffset degree d)
  have entry (s : ℕ) (hs : s < (2*n)*axisSlots n) :
      c.Matches t (addressOf t d j s) wireName (candidateSpec p j s) := by
    have enough : s < (t.length+2)^d := hs.trans (candidateCount_eval p j ▸ candidateCount.eval_lt t j)
    have packed := packedSplit_eval degree d t j s ok enough
    exact nativeCandidate_matches p (degree+d) j (packedRequest degree d) (packedOffset degree d)
      (addressOf t d j s) s (bankAddress_lt degree d t j s ok enough) hs packed.1 packed.2
  have serialized := indexedCandidateBank_output degree candidateCount c t j ((2*n)*axisSlots n)
    ok (candidateSpec p j) wireName (candidateCount_eval p j) entry
  exact serialized.trans (congrArg (fun terms => Input.ofList (putBank (terms.map (List.map wireName))))
    (nativeCandidate_bank p hn j))

end DepthReduction.Uniform.NativeSeedBank
