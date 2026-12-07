module

public import DepthReduction.Uniform.TerminalMergeExteriorNames
public import DepthReduction.Uniform.TerminalMergeRetireEmit
public import DepthReduction.Manuscript.MergePassAux1

/-! # Emit the source-determined routing Hadamards on old data -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalNameRank TerminalNamedCut TerminalSeedSerialize TerminalSerializedChain
  TerminalMergeSchedule TerminalSourceNamedFrame ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The right-only test on the old wire at one potential preceding pair. -/
@[no_expose] def oldRoutingPairQuery (pair wire : Query) : Query :=
  .reindex (andQuery (atPairRow true false 2) (notQuery inPairQuery)) (clockWireAddress pair wire)

theorem oldRoutingPairQuery_eval (pair wire : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : c.Register) (i : ℕ)
    (pVal : pair.eval (mergeTape cuts (encodedBanks c name)) i = J.val)
    (wVal : wire.eval (mergeTape cuts (encodedBanks c name)) i = name a.val) :
    (oldRoutingPairQuery pair wire).eval (mergeTape cuts (encodedBanks c name)) i =
      (c.cut (2*J.val+2) a.val && !inPair c J.val a.val).toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  let addr := mergePosition t J.val (name a.val)
  have cap := encodedPairIndex_fits c name cuts J
  have fit := encodedName_fits c name cuts a
  have atCut : (atPairRow true false 2).eval t addr = (c.cut (2*J.val+2) a.val).toNat := by
    have check := atPairRow_eval cuts (encodedBanks c name) true false 2 J.val (name a.val) cap fit (by decide)
    simpa only [pairRowIndex,Bool.false_eq_true,ite_false,Bool.true_eq,ite_true,table _ a,t,addr] using check
  have inside := inPairQuery_encoded c name inj cuts table J a
  have check := andQuery_eval atCut (notQuery_eval inside)
  rw [oldRoutingPairQuery,Query.eval,clockWireAddress_eval,pVal,wVal]
  exact check

private def oldRoutePairAt (k : ℕ) : Query :=
  let d := mergePairCount.outputDegree
  let rk := packedRequest k d
  let code := compactRankNameQuery k exteriorOldNames (positionQuery k)
  oldRoutingPairQuery (packedOffset k d) (.reindex code rk)

/-- One if the incoming data ordinal receives a right-only routing H. -/
@[no_expose] def oldRoutingMask (k : ℕ) : Query :=
  andQuery (lessQuery (positionQuery k) (.reindex exteriorOldCount (smallQuery 0)))
    (lessQuery (smallQuery 0) (indexedAllocationSum k mergePairCount (oldRoutePairAt k)))

theorem exteriorPositiveNatBools {n : ℕ} (f : Fin n → Bool) :
    (0 < ∑ j : Fin n, (f j).toNat) ↔ ∃ j, f j = true := by
  constructor
  · intro yes
    by_contra absent
    have zero (j : Fin n) : (f j).toNat = 0 := by
      cases h : f j
      · rfl
      · exact False.elim (absent ⟨j,h⟩)
    simp only [zero,Finset.sum_const_zero,Nat.lt_irrefl] at yes
  · rintro ⟨j,hj⟩
    have lower := Finset.single_le_sum (f := fun i : Fin n => (f i).toNat)
      (fun a _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hj,Bool.toNat_true] at lower
    omega

set_option maxHeartbeats 480000 in
theorem oldRoutingMask_eval (k : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    (oldRoutingMask k).eval (mergeTape cuts (encodedBanks c name)) r =
      (if live : r < (activeNames c).length then
        cInHadamard c (.inl ((activeDepthLayout c).symm ⟨r,live⟩)) else false).toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  have limit : (.reindex exteriorOldCount (smallQuery 0) : Query).eval t r = (activeNames c).length := by
    change exteriorOldCount.eval t ((smallQuery 0).eval t r) = _
    rw [smallQuery_eval,exteriorOldCount_eval c name inj cuts]
  change (andQuery (lessQuery (positionQuery k) (.reindex exteriorOldCount (smallQuery 0))) _).eval t r = _
  have guard : (lessQuery (positionQuery k) (.reindex exteriorOldCount (smallQuery 0))).eval t r =
      (decide (r < (activeNames c).length)).toNat := by
    rw [lessQuery_eval,positionQuery_eval _ _ _ room,limit]
  by_cases live : r < (activeNames c).length
  · let a := (activeDepthLayout c).symm ⟨r,live⟩
    let d := mergePairCount.outputDegree
    let f := fun J : Fin (nPairs c) => c.cut (2*J.val+2) a.val && !inPair c J.val a.val
    have pairCount : mergePairCount.eval t r = nPairs c := by
      change mergePairCount.eval t 0 = _
      rw [mergePairCount_eval,encodedBanks,List.length_map]
      rfl
    have pairScan (J : Fin (nPairs c)) :
        (oldRoutePairAt k).eval t (addressOf t d r J.val) = (f J).toNat := by
      have fit : J.val < (t.length+2)^d := J.isLt.trans (pairCount ▸ mergePairCount.eval_lt t r)
      obtain ⟨parent,slot⟩ := packedSplit_eval k d t r J.val room fit
      have lookup := compactRankOldName_eval k (positionQuery k) c name inj cuts r room ⟨r,live⟩
        (positionQuery_eval _ _ _ room)
      unfold oldRoutePairAt
      apply oldRoutingPairQuery_eval _ _ c name inj cuts table J a _ slot
      change (compactRankNameQuery k exteriorOldNames (positionQuery k)).eval t
        ((packedRequest k d).eval t (addressOf t d r J.val)) = _
      rw [parent]
      exact lookup
    have total : (indexedAllocationSum k mergePairCount (oldRoutePairAt k)).eval t r = ∑ J, (f J).toNat := by
      rw [indexedAllocationSum_eval _ _ _ _ _ room,pairCount,← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun J _ => pairScan J
    have routed : (lessQuery (smallQuery 0) (indexedAllocationSum k mergePairCount (oldRoutePairAt k))).eval t r =
        (cInHadamard c (.inl a)).toNat := by
      rw [lessQuery_eval,smallQuery_eval,total]
      apply congrArg Bool.toNat
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,exteriorPositiveNatBools,cIn_old c hd]
      constructor
      · rintro ⟨J,hJ⟩
        exact List.any_eq_true.mpr ⟨J.val,List.mem_range.mpr J.isLt,hJ⟩
      · intro any
        obtain ⟨j,mem,hj⟩ := List.any_eq_true.mp any
        exact ⟨⟨j,List.mem_range.mp mem⟩,hj⟩
    rw [andQuery_eval guard routed,dite_eq_left live]
    simp [live,a]
  · change (lessQuery (positionQuery k) (.reindex exteriorOldCount (smallQuery 0))).eval t r * _ = _
    rw [guard,decide_eq_false live,dite_eq_right live]
    simp only [Bool.toNat_false,Nat.zero_mul]

def physicalOldRoutingCut (c : ActiveChain) (n : ℕ) (i : Fin n) : Bool :=
  if live : i.val < (activeNames c).length then
    cInHadamard c (.inl ((activeDepthLayout c).symm ⟨i.val,live⟩)) else false

/-- The mask is evaluated at each physical coordinate and serialized as
one sorted native H layer. -/
def exteriorMaskRowSerializer (width mask : Query) : Transducer :=
  hadamardRowSerializer.comp ⟨width,mask⟩

set_option maxHeartbeats 480000 in
theorem exteriorMaskRowSerializer_output (width bitMask : Query) (t : Input) (n : ℕ)
    (size : width.eval t 0 = n) (cut : Fin n → Bool)
    (maskEval : ∀ i : Fin n, bitMask.eval t i.val = (cut i).toNat) :
    (exteriorMaskRowSerializer width bitMask).output t = Input.ofList (putList putGate (sortedBoundaryRow cut)) := by
  let mask : Transducer := ⟨width,bitMask⟩
  let ranks := ((List.finRange n).filter cut).map Fin.val
  have maskSize : (mask.output t).length = n := size
  have output : mask.output t = cutMask n ranks := by
    apply Input.eq_of_read maskSize
    intro j
    by_cases fit : j < n
    · rw [Input.read,dite_eq_left (maskSize.symm ▸ fit)]
      change (bitMask.eval t j).testBit 0 = (cutMask n ranks).read j
      rw [maskEval ⟨j,fit⟩]
      have rank : j ∈ ranks ↔ cut ⟨j,fit⟩ = true := by
        simp only [ranks,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
        constructor
        · rintro ⟨i,yes,ha⟩
          exact (show i = (⟨j,fit⟩ : Fin n) from Fin.ext ha) ▸ yes
        · exact fun yes => ⟨⟨j,fit⟩,yes,rfl⟩
      change ((cut ⟨j,fit⟩).toNat).testBit 0 = if _ : j < n then decide (j ∈ ranks) else false
      rw [dite_eq_left fit,decide_eq_decide.mpr rank]
      have bit (b : Bool) : b.toNat.testBit 0 = decide (b = true) := by cases b <;> rfl
      exact bit _
    · rw [Input.read,dite_eq_right (maskSize ▸ fit)]
      change false = if _ : j < n then decide (j ∈ ranks) else false
      rw [dite_eq_right fit]
  change (hadamardRowSerializer.comp mask).output t = _
  rw [Transducer.comp_output,output,hadamardRowSerializer_output,hadamardRow_sorted]
  congr 2
  apply congrArg sortedBoundaryRow
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,ranks,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,yes,ha⟩
    exact (show i = j from Fin.ext ha) ▸ yes
  · exact fun yes => ⟨j,yes,rfl⟩

/-- A legal sorted native H row for the old-wire component of `C_in`. -/
def oldRoutingRowSerializer (width : Query) : Transducer :=
  exteriorMaskRowSerializer width (oldRoutingMask width.outputDegree)

theorem oldRoutingRowSerializer_output (width : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (n : ℕ) (size : width.eval (mergeTape cuts (encodedBanks c name)) 0 = n) :
    (oldRoutingRowSerializer width).output (mergeTape cuts (encodedBanks c name)) =
      Input.ofList (putList putGate (sortedBoundaryRow (physicalOldRoutingCut c n))) := by
  apply exteriorMaskRowSerializer_output _ _ _ _ size
  intro i
  have cap := size ▸ width.eval_lt (mergeTape cuts (encodedBanks c name)) 0
  exact oldRoutingMask_eval _ c name inj cuts table hd i.val (i.isLt.trans cap)

end

end DepthReduction.Uniform.TerminalMergeReceiver
