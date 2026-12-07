module

public import DepthReduction.Uniform.TerminalMergeCombinedPairScan
public import DepthReduction.Uniform.TerminalMergeCombinedOuterRanks

/-! # Exact multiplicity of the source pair scan -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank CircuitCode Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks TerminalNameFlatten TerminalSeedSerialize
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

open scoped Classical

def outerFromSlot (P : PairData) (b a : ℕ) : Option P.TauIdx :=
  let r := 2^b
  nativeOuterAddress P (a/r^2) (a/r%r) (a%r)

private def outerSlot (P : PairData) (b : ℕ) (w : P.TauIdx) : ℕ :=
  let r := 2^b
  r*(r*w.1.val.val+subsetName w.2.1)+w.2.2.val.val

private theorem outerSlot_decode (P : PairData) (b : ℕ) (w : P.TauIdx)
    (bound : P.k2 w.1 ≤ b) :
    outerFromSlot P b (outerSlot P b w) = some w ∧ outerSlot P b w < P.D2.length*(2^b)^2 := by
  let r := 2^b
  let m := w.1.val.val
  let s := subsetName w.2.1
  let u := w.2.2.val.val
  have pos : 0 < r := Nat.two_pow_pos _
  have cap : 2^P.k2 w.1 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) bound
  have hs : s < r := (subsetName_lt w.2.1).trans_le cap
  have hu : u < r := w.2.2.val.val_lt.trans_le cap
  have dm : (r*(r*m+s)+u)/r = r*m+s := by rw [Nat.mul_add_div pos,Nat.div_eq_of_lt hu,Nat.add_zero]
  have mm : (r*(r*m+s)+u)%r = u := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hu]
  have ds : (r*(r*m+s)+u)/r%r = s := by rw [dm,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]
  have dr : (r*(r*m+s)+u)/r^2 = m := by
    rw [pow_two,← Nat.div_div_eq_div_mul,dm,Nat.mul_add_div pos,Nat.div_eq_of_lt hs,Nat.add_zero]
  constructor
  · change nativeOuterAddress P ((r*(r*m+s)+u)/r^2) ((r*(r*m+s)+u)/r%r)
      ((r*(r*m+s)+u)%r) = _
    rw [dr,ds,mm]
    exact nativeOuterAddress_encode P w
  · change r*(r*m+s)+u < P.D2.length*r^2
    have step : r*m+s+1 ≤ r*(m+1) := by
      rw [Nat.mul_succ,Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.succ_le_of_lt hs) _
    calc
      _ < r*(r*m+s)+r := Nat.add_lt_add_left hu _
      _ = r*(r*m+s+1) := (Nat.mul_succ _ _).symm
      _ ≤ r*(r*(m+1)) := Nat.mul_le_mul_left _ step
      _ ≤ r*(r*P.D2.length) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w.1.val.isLt)
      _ = _ := by ring

private theorem outerFromSlot_injective (P : PairData) (b i j : ℕ) (w : P.TauIdx)
    (h : outerFromSlot P b i = some w) (h' : outerFromSlot P b j = some w) :
    i = j := by
  let r := 2^b
  obtain ⟨il,im,ir⟩ := nativeOuterAddress_decode P _ _ _ _ h
  obtain ⟨jl,jm,jr⟩ := nativeOuterAddress_decode P _ _ _ _ h'
  have l : i/r/r = j/r/r := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_two]
    exact il.symm.trans jl
  have m : i/r%r = j/r%r := im.symm.trans jm
  have v : i%r = j%r := ir.symm.trans jr
  have inner : i/r = j/r := by
    rw [← Nat.div_add_mod (i/r) r,← Nat.div_add_mod (j/r) r,l,m]
  rw [← Nat.div_add_mod i r,← Nat.div_add_mod j r,inner,v]

theorem outerSlots_perm (P : PairData) (b : ℕ) (arity : ∀ a : P.T2, P.k2 a ≤ b) :
    ((List.range (P.D2.length*((2^b)^2))).filterMap (outerFromSlot P b)).Perm
      (Finset.univ : Finset P.TauIdx).toList := by
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · intro w
    simp only [Finset.mem_toList,Finset.mem_univ,iff_true,List.mem_filterMap,List.mem_range]
    exact ⟨outerSlot P b w,(outerSlot_decode P b w (arity w.1)).2,(outerSlot_decode P b w (arity w.1)).1⟩
  · apply List.nodup_range.filterMap
    intro i j w hi hj
    exact outerFromSlot_injective P b i j w (Option.mem_def.mp hi) (Option.mem_def.mp hj)

private theorem pairRangeBlocks (count stride : ℕ) :
    List.range (count*stride) =
      (List.range count).flatMap fun i => (List.range stride).map (fun r => i*stride+r) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← ih,Nat.succ_mul,List.range_add]

private theorem nativeOrderedTerm_empty_ge (c : ActiveChain) (J : Fin (nPairs c))
    (w : (pairData c J).TauIdx) (bound n : ℕ)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (large : (orderedFactors (pairData c J) w.1 w.2.1 bound).length * 32 ≤ n) :
    nativeOrderedTerm c J w.1 w.2.1 w.2.2 bound left n = none := by
  have miss : ¬ n/32 < (orderedFactors (pairData c J) w.1 w.2.1 bound).length := by omega
  exact dite_eq_right miss

private theorem nativeOrderedTerms_large_perm (c : ActiveChain) (J : Fin (nPairs c))
    (w : (pairData c J).TauIdx) (bound n : ℕ)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (large : (orderedFactors (pairData c J) w.1 w.2.1 bound).length * 32 ≤ n) :
    ((List.range n).filterMap (nativeOrderedTerm c J w.1 w.2.1 w.2.2 bound left)).Perm
      (nativeOuterReference c J w) := by
  let qty := (orderedFactors (pairData c J) w.1 w.2.1 bound).length * 32
  have drop : (List.range (n-qty)).filterMap
      (nativeOrderedTerm c J w.1 w.2.1 w.2.2 bound left ∘ (qty+·)) = [] := by
    have zero : nativeOrderedTerm c J w.1 w.2.1 w.2.2 bound left ∘ (qty+·) = fun _ => none := by
      funext a
      exact nativeOrderedTerm_empty_ge c J w bound (qty+a) left (Nat.le_add_right _ _)
    rw [zero,List.filterMap_none]
  rw [← Nat.add_sub_of_le large,List.range_add,List.filterMap_append,List.filterMap_map,drop,List.append_nil]
  exact nativeOrderedTerms_perm c J w.1 w.2.1 w.2.2 bound left

theorem nativePairTerms_perm (c : ActiveChain) (J : Fin (nPairs c)) (b stride : ℕ)
    (arity : ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ b)
    (left : ∀ m : (pairData c J).T1, (pairData c J).k1 m ≤ b)
    (pos : 0 < stride)
    (cap : ∀ w : (pairData c J).TauIdx,
      (orderedFactors (pairData c J) w.1 w.2.1 b).length * 32 ≤ stride) :
    ((List.range ((pairData c J).D2.length*((2^b)^2)*stride)).filterMap
      (nativePairTerm c J b stride left)).Perm (nativeInnerPart c J) := by
  let P := pairData c J
  let blocks := List.range (P.D2.length*((2^b)^2))
  let address := outerFromSlot P b
  let piece := fun w : P.TauIdx => nativeOuterReference c J w
  rw [pairRangeBlocks,List.filterMap_flatMap]
  apply List.Perm.trans (l₂ := blocks.flatMap fun a => ((address a).toList).flatMap piece)
  · apply (List.Perm.refl blocks).flatMap
    intro a _
    rw [List.filterMap_map]
    have eq (s : ℕ) (hs : s ∈ List.range stride) :
        (nativePairTerm c J b stride left ∘ (a*stride+·)) s =
          (address a).bind (fun w => nativeOrderedTerm c J w.1 w.2.1 w.2.2 b left s) := by
      have fit := List.mem_range.mp hs
      unfold nativePairTerm
      change (outerFromSlot P b ((a*stride+s)/stride)).bind (fun w =>
        nativeOrderedTerm c J w.1 w.2.1 w.2.2 b left ((a*stride+s)%stride)) = _
      rw [Nat.mul_comm a, Nat.mul_add_div pos,Nat.div_eq_of_lt fit,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt fit]
    rw [List.filterMap_congr eq]
    cases hit : address a with
    | none => simp
    | some w =>
      simpa only [hit,Option.bind_some,Option.toList_some,List.flatMap_singleton,piece] using
        nativeOrderedTerms_large_perm c J w b stride left (cap w)
  · have eq : blocks.flatMap (fun a => (address a).toList.flatMap piece) =
        (blocks.filterMap address).flatMap piece := by
      induction blocks with
      | nil => rfl
      | cons a xs ih => cases h : address a <;> simp [h,ih]
    rw [eq]
    exact ((outerSlots_perm P b arity).flatMap (fun w _ => List.Perm.refl (piece w))).trans
      (nativePairReference_perm c J)

set_option maxHeartbeats 650000 in
theorem nativePairScanSerializer_whole_output (degree bound : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (jVal : pair.eval t r = J.val)
    (arity : ∀ w : (pairData c J).T2, (pairData c J).k2 w ≤ bound)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) :
    ∃ emitted : Poly (Sym c), emitted.Perm (nativeInnerPart c J) ∧
      indexedOutput degree (nativePairScanSerializer degree bound pair) t r =
        Input.ofList (putBank (emitted.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let P := pairData c J
  let d := (nativeOuterCount degree bound pair).outputDegree
  let q := nativePairFields degree bound pair
  let inner := nativePairInnerCount degree bound pair
  let stride := (t.length+2)^inner.outputDegree
  have cap (w : P.TauIdx) : (orderedFactors P w.1 w.2.1 bound).length*32 ≤ stride := by
    let a := outerSlot P bound w
    let b := addressOf t d r a
    have size : (nativeOuterCount degree bound pair).eval t r = P.D2.length*((2^bound)^2) := by
      change (nativeRightBankSize degree pair).eval t r * (smallQuery ((2^bound)^2)).eval t r = _
      rw [nativeRightBankSize_eval _ _ c name cuts hd hro J t r raw room jVal,smallQuery_eval]
    obtain ⟨encoded,fit⟩ := outerSlot_decode P bound w (arity w.1)
    have addr : a < (t.length+2)^d := fit.trans (size ▸ (nativeOuterCount degree bound pair).eval_lt t r)
    have boundAddr : b < (t.length+2)^(degree+d) := by
      simpa only [b,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := degree) (request := r) addr
    obtain ⟨m,s,_⟩ := nativeOuterAddress_decode P _ _ _ _ encoded
    obtain ⟨pj,pm,ps,_⟩ := nativePairFields_eval degree bound pair t r a room addr
    have qty : inner.eval t b = (orderedFactors P w.1 w.2.1 bound).length*32 := by
      change (rightFactorCount (degree+d) bound q.1 q.2.1 q.2.2.1).eval t b * (smallQuery 32).eval t b = _
      rw [rightFactorCount_eval _ _ _ _ _ c name inj cuts table hd hro J w.1 w.2.1 t b raw boundAddr
        (arity w.1) (pj.trans jVal) (pm.trans m.symm) (ps.trans s.symm),smallQuery_eval]
    exact (qty ▸ inner.eval_lt t b).le
  exact ⟨_,nativePairTerms_perm c J bound stride arity left (Nat.pow_pos (by omega)) cap,
    nativePairScanSerializer_output degree bound pair c name inj cuts table hd hro J t r raw room jVal arity left⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule
