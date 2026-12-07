module

public import DepthReduction.Uniform.TerminalMergeAllocationSum
public import DepthReduction.Uniform.TerminalMergeRetiredWidth

/-! # Count a request-dependent predicate over the raw registered pair sites -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeBanks
  TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain CircuitCode
  ShorProductCoefficientStream ShorProductExtensionPacking

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

noncomputable section

/-- Count a Boolean test given a packed external request and raw pair position.
Only registered names contribute. -/
@[no_expose] def indexedRawPairCount (k : ℕ) (field : Query) : Query :=
  indexedAllocationSum k rawPairSlots
    (andQuery (.reindex probeRegister (packedOffset k rawPairSlots.outputDegree)) field)

theorem indexedRawPairCount_eval (k : ℕ) (field : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (pred : (J : Fin (nPairs c)) → c.Register → Bool)
    (fieldMatches : let t := mergeTape cuts (encodedBanks c name)
      ∀ J a, field.eval t (addressOf t rawPairSlots.outputDegree r (mergePosition t J.val (name a.val))) =
        (pred J a).toNat) :
    (indexedRawPairCount k field).eval (mergeTape cuts (encodedBanks c name)) r =
      Fintype.card (Σ J : Fin (nPairs c), {a : c.Register // pred J a = true}) := by
  classical
  let t := mergeTape cuts (encodedBanks c name)
  let d := rawPairSlots.outputDegree
  let σ := Σ J : Fin (nPairs c), {a : c.Register // pred J a = true}
  let f : σ → ℕ := fun x => mergePosition t x.1.val (name x.2.val.val)
  have length : rawPairSlots.eval t r = nPairs c*(t.length+1) := rawPairSlots_eval c name cuts
  have fit (J : Fin (nPairs c)) (a : c.Register) : mergePosition t J.val (name a.val) < rawPairSlots.eval t r := by
    have room : name a.val < t.length+1 := encodedName_fits c name cuts a
    rw [length]
    change J.val*(t.length+1)+name a.val < _
    calc
      _ < (J.val+1)*(t.length+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ J.isLt
  have pos_div (J : Fin (nPairs c)) (a : c.Register) :
      mergePosition t J.val (name a.val)/(t.length+1) = J.val := by
    have fit := encodedName_fits c name cuts a
    unfold mergePosition
    rw [Nat.mul_comm J.val,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt fit,Nat.zero_add]
  have pos_mod (J : Fin (nPairs c)) (a : c.Register) :
      mergePosition t J.val (name a.val)%(t.length+1) = name a.val := by
    have fit := encodedName_fits c name cuts a
    unfold mergePosition
    rw [Nat.mul_comm J.val,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit]
  have faithful : Function.Injective f := by
    intro x y he
    have eq : x.1 = y.1 := by
      apply Fin.ext
      simpa only [f,pos_div] using congrArg (fun i => i/(t.length+1)) he
    rcases x with ⟨j,x⟩
    rcases y with ⟨k,y⟩
    change j = k at eq
    subst k
    have aEq : x.val.val = y.val.val := inj (by
      simpa only [f,pos_mod] using congrArg (fun i => i%(t.length+1)) he)
    exact congrArg (Sigma.mk j) (Subtype.ext (Subtype.ext aEq))
  let support := (Finset.univ : Finset σ).image f
  have subset : support ⊆ Finset.range (rawPairSlots.eval t r) := by
    intro i hi
    obtain ⟨⟨j,a,ha⟩,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (fit j a)
  have packed (i : ℕ) (within : i < rawPairSlots.eval t r) :
      (andQuery (.reindex probeRegister (packedOffset k d)) field).eval t (addressOf t d r i) =
        if i ∈ support then 1 else 0 := by
    have budget : i < (t.length+2)^d := within.trans (rawPairSlots.eval_lt t r)
    rw [andQuery,Query.eval,Arith.eval,Query.eval,(packedSplit_eval k d t r i room budget).2]
    -- Only a name already present in an input bank contributes.
    let j := i/(t.length+1)
    let w := i%(t.length+1)
    have hw : w < t.length+1 := Nat.mod_lt _ (by omega)
    have hj : j < nPairs c := (Nat.div_lt_iff_lt_mul (by omega)).2 (length ▸ within)
    let J : Fin (nPairs c) := ⟨j,hj⟩
    have enough : j ≤ t.length := encodedPairIndex_fits c name cuts J
    have unpack : mergePosition t j w = i := by
      unfold mergePosition
      simpa only [j,w,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div i (t.length+1)
    have reg := probeRegister_eval cuts (encodedBanks c name) j w hw (mergePosition_bound t j w (by omega) hw)
    change probeRegister.eval t (mergePosition t j w) = _ at reg
    rw [unpack] at reg
    rw [reg]
    by_cases registered : (encodedBanks c name).any (usesBank w) = true
    · obtain ⟨a,ha⟩ := (register_name_iff c name w).mp registered
      have enc : mergePosition t J.val (name a.val) = i := by rw [ha]; exact unpack
      have value : field.eval t (addressOf t d r i) = (pred J a).toNat := by rw [← enc]; exact fieldMatches J a
      have live : i ∈ support ↔ pred J a = true := by
        simp only [support,Finset.mem_image,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨⟨K,b,hb⟩,hb'⟩
          change mergePosition t K.val (name b.val) = i at hb'
          have eq := hb'.trans enc.symm
          have sameJ : K = J := Fin.ext (by
            simpa only [pos_div] using congrArg (fun m => m/(t.length+1)) eq)
          subst K
          have sameA : b = a := Subtype.ext (inj (by
            simpa only [pos_mod] using congrArg (fun m => m%(t.length+1)) eq))
          exact sameA ▸ hb
        · intro use
          exact ⟨⟨J,a,use⟩,enc⟩
      rw [registered,value]
      simp only [Bool.toNat_true,Nat.one_mul,live]
      cases y : pred J a <;> simp [y]
    · have off : i ∉ support := by
        intro hit
        obtain ⟨⟨J,a,ha⟩,_,eq⟩ := Finset.mem_image.mp hit
        have key : name a.val = w := by
          change mergePosition t J.val (name a.val) = i at eq
          simpa only [pos_mod] using congrArg (fun m => m%(t.length+1)) eq
        exact registered ((register_name_iff c name w).mpr ⟨a,key⟩)
      rw [Bool.eq_false_iff.mpr registered,ite_eq_right off,Bool.toNat_false,Nat.zero_mul]
  change (indexedAllocationSum k rawPairSlots _).eval t r = Fintype.card σ
  rw [indexedAllocationSum_eval _ _ _ _ _ room]
  calc
    _ = ∑ i ∈ Finset.range (rawPairSlots.eval t r), if i ∈ support then 1 else 0 :=
      Finset.sum_congr rfl fun i hi => packed i (Finset.mem_range.mp hi)
    _ = support.card := by
      rw [← Finset.card_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subset]
    _ = _ := by
      change ((Finset.univ : Finset σ).image f).card = Fintype.card σ
      rw [Finset.card_image_of_injective _ faithful,Finset.card_univ]

end

end DepthReduction.Uniform.TerminalMergeReceiver
