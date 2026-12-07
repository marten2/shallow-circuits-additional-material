module

public import DepthReduction.Uniform.TerminalMergeInnerGraphSource

/-! # Enumerate and count physical graph edges of one source catalyst -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private theorem graphEdge_even {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (e : GraphEdges hk S) : 2 * (e.val.1.val/2) = e.val.1.val := by
  have found : e.val ∈ bEdges hk S := (bEdges_perm hk S).mem_iff.mpr (Finset.mem_toList.mpr e.property)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp found
  have len : (bEdges hk S).length = 2^k/2 := by simp [bEdges,evenCoords]
  have fit : 2*i.val < 2^k := by have := i.isLt; omega
  have exactVal : 2*i.val = e.val.1.val := by
    have vv := congrArg (fun p : ZMod (2^k) × ZMod (2^k) => p.1.val) hi
    simpa only [bEdges,evenCoords,List.get_eq_getElem,List.getElem_map,List.getElem_range,
      ZMod.val_natCast,Nat.mod_eq_of_lt fit] using vv
  omega

private theorem graphEdge_half_pos {k : ℕ} (hk : 1 ≤ k) : 0 < 2^k/2 := by
  have atLeast : 2 ≤ 2^k := Nat.le_induction (by decide : 2 ≤ 2^1) (fun j _ h => by rw [pow_succ]; omega) k hk
  omega

/-- The mask and the even endpoint are recovered by quotient and
remainder of the local graph-edge ordinal. -/
theorem catalystGraphRank_decode {k : ℕ} (hk : 1 ≤ k)
    (e : Σ S : CatalystSplitting.Subsets k, GraphEdges hk S) :
    let i := (catalystGraphRank hk e).val
    i/(2^k/2)+1 = subsetName e.1 ∧ 2*(i%(2^k/2)) = e.2.val.1.val := by
  have ltCoord : e.2.val.1.val/2 < 2^k/2 := by
    rw [← graphEdgeLocalRank_val hk e.1 e.2]
    exact (graphEdgeLocalRank hk e.1 e.2).isLt
  have mask := subsetName_positive e.1
  have even := graphEdge_even hk e.1 e.2
  dsimp only
  rw [catalystGraphRank_val, Nat.mul_comm (subsetName e.1-1) (2^k/2),
    Nat.mul_add_div (graphEdge_half_pos hk),Nat.div_eq_of_lt ltCoord,Nat.mul_add_mod,Nat.mod_eq_of_lt ltCoord]
  omega

@[no_expose] def catalystGraphCount (modulus : Query) : Query :=
  .arithAt .mul (.arithAt .sub modulus (smallQuery 1)) (.arithAt .div modulus (smallQuery 2))

/-- Iterate exactly the nonempty masks and their even endpoints, testing
each emitted graph key against the requested physical-order boundary. -/
@[no_expose] def catalystGraphCountBefore (degree : ℕ) (modulus target : Query)
    (key : Query → Query → Query → Query) : Query :=
  let C := catalystGraphCount modulus
  let d := C.outputDegree
  let source := packedRequest degree d
  let slot := packedOffset degree d
  let half := Query.arithAt .div (.reindex modulus source) (smallQuery 2)
  let mask := Query.arithAt .add (.arithAt .div slot half) (smallQuery 1)
  let even := Query.arithAt .mul (smallQuery 2) (.arithAt .mod slot half)
  indexedAllocationSum degree C (lessQuery (key source mask even) (.reindex target source))

theorem catalystGraphCountBefore_eval {k : ℕ} (hk : 1 ≤ k) (degree : ℕ) (modulus target : Query)
    (key : Query → Query → Query → Query)
    (t : Input) (r : ℕ) (fits : r < (t.length+2)^degree) (width : modulus.eval t r = 2^k)
    (physical : (Σ S : CatalystSplitting.Subsets k, GraphEdges hk S) → ℕ)
    (keyExact : ∀ (source mask even : Query) i (e : Σ S : CatalystSplitting.Subsets k, GraphEdges hk S),
      i < (t.length+2)^(degree+(catalystGraphCount modulus).outputDegree) →
      source.eval t i = r → mask.eval t i = subsetName e.1 → even.eval t i = e.2.val.1.val →
        (key source mask even).eval t i = physical e) :
    (catalystGraphCountBefore degree modulus target key).eval t r =
      (Finset.univ.filter fun e => physical e < target.eval t r).card := by
  let C := catalystGraphCount modulus
  let d := C.outputDegree
  let source := packedRequest degree d
  let slot := packedOffset degree d
  let half := Query.arithAt .div (.reindex modulus source) (smallQuery 2)
  let mask := Query.arithAt .add (.arithAt .div slot half) (smallQuery 1)
  let even := Query.arithAt .mul (smallQuery 2) (.arithAt .mod slot half)
  let keep := lessQuery (key source mask even) (.reindex target source)
  have size : C.eval t r = (2^k-1)*(2^k/2) := by
    change (modulus.eval t r - (smallQuery 1).eval t r)*(modulus.eval t r/(smallQuery 2).eval t r) = _
    rw [width,smallQuery_eval,smallQuery_eval]
  change (indexedAllocationSum degree C keep).eval t r = _
  rw [indexedAllocationSum_eval _ _ _ _ _ fits,size,← Fin.sum_univ_eq_sum_range,
    ← (catalystGraphRank hk).sum_comp (fun j => keep.eval t (addressOf t d r j.val))]
  have emit (e : Σ S : CatalystSplitting.Subsets k, GraphEdges hk S) :
      keep.eval t (addressOf t d r (catalystGraphRank hk e).val) = (decide (physical e < target.eval t r)).toNat := by
    let j := catalystGraphRank hk e
    let i := addressOf t d r j.val
    have room : j.val < (t.length+2)^d := j.isLt.trans (size ▸ C.eval_lt t r)
    obtain ⟨req,off⟩ := packedSplit_eval degree d t r j.val fits room
    have inside : i < (t.length+2)^(degree+d) := by
      simpa only [i,addressOf,Query.requestAddress,Nat.mod_eq_of_lt fits] using
        Query.requestAddress_lt (degree := degree) (request := r) room
    have decoder := catalystGraphRank_decode hk e
    have halfVal : half.eval t i = 2^k/2 := by
      change modulus.eval t (source.eval t i)/(smallQuery 2).eval t i = _
      rw [show source.eval t i = r from req,width,smallQuery_eval]
    have mVal : mask.eval t i = subsetName e.1 := by
      change slot.eval t i / half.eval t i + (smallQuery 1).eval t i = _
      rw [show slot.eval t i = j.val from off,halfVal,smallQuery_eval]
      exact decoder.1
    have eVal : even.eval t i = e.2.val.1.val := by
      change (smallQuery 2).eval t i * (slot.eval t i % half.eval t i) = _
      rw [show slot.eval t i = j.val from off,halfVal,smallQuery_eval]
      exact decoder.2
    change keep.eval t i = _
    rw [show keep = lessQuery (key source mask even) (.reindex target source) by rfl,lessQuery_eval,
      keyExact source mask even i e inside req mVal eVal]
    change (decide (physical e < target.eval t (source.eval t i))).toNat = _
    rw [show source.eval t i = r from req]
  rw [Finset.sum_congr rfl (fun e _ => emit e)]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hit : physical e < target.eval t r <;> simp [hit]

theorem catalystGraphCountBefore_workspace (degree : ℕ) (modulus target : Query)
    (key : Query → Query → Query → Query) :
    ∃ C, ∀ n, (catalystGraphCountBefore degree modulus target key).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(catalystGraphCountBefore degree modulus target key).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
