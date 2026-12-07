module

public import DepthReduction.Uniform.TerminalMergeAllocationSum
public import DepthReduction.Uniform.TerminalMergeRetiredWidth
public import DepthReduction.Uniform.TerminalMergeFreshWidth
public import DepthReduction.Uniform.TerminalMergeSecondSchedule
public import DepthReduction.Manuscript.MergePassAuxW

/-! # Exact source counts for outer-catalyst allocations

Sizes are summed over the original monomials of both banks of every
pair. Absent entries and constant monomials allocate zero wires.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open CircuitCode TerminalSeedSerialize TerminalSerializedChain TerminalMergeRecords TerminalMergeSchedule
  TerminalNameFlatten TerminalNamedCut TerminalMergeBanks TerminalOrdinaryElimination
  TerminalSourceOrdinaryFrame SerializedSeedNames ShorProductExtensionPacking
  ShorProductCoefficientStream ShorWideStream
  Manuscript Merge Manuscript.Pair PairData

set_option maxHeartbeats 280000

def allocationBank (right : Bool) (P : PairData) : List (List P.Y) :=
  if right then P.D2 else P.D1

@[no_expose] def allocationBankTape (right : Bool) (degree : ℕ) (pair : Query) : Transducer :=
  if right then secondMergeBankTape degree pair else mergeBankTape degree pair

theorem allocationBankTape_output (right : Bool) (degree : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : ℕ) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : i < (t.length+2)^degree) (jVal : pair.eval t i = J) :
    let bank := (allocationBank right (pairData c J)).map (List.map fun a => name a.val.val)
    indexedOutput degree (allocationBankTape right degree pair) t i =
      Input.ofList (((encodedBanks c name)[2*J+right.toNat]?).map putBank |>.getD []) ∧
    ((encodedBanks c name)[2*J+right.toNat]?).getD [] = bank := by
  cases right
  · simpa only [allocationBankTape,allocationBank,Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.add_zero] using
      And.intro (mergeBankTape_output degree pair cuts (encodedBanks c name) i J t raw fits jVal)
        (firstSourceBank_eq c hd hro name J)
  · simpa only [allocationBankTape,allocationBank,ite_true,Bool.toNat_true] using
      And.intro (secondMergeBankTape_output degree pair cuts (encodedBanks c name) i J t raw fits jVal)
        (secondSourceBank_eq c hd hro name J)

@[no_expose] def allocationBankSize (right : Bool) (degree : ℕ) (pair : Query) : Query :=
  let b := allocationBankTape right degree pair
  .pullbackAt degree logicalWidthQuery b.lengthQuery b.bitQuery

private theorem empty_header : logicalWidthQuery.eval (Input.ofList []) 0 = 0 := by decide

private theorem allocationBankSize_eval (right : Bool) (degree : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : ℕ) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : i < (t.length+2)^degree) (jVal : pair.eval t i = J) :
    (allocationBankSize right degree pair).eval t i = (allocationBank right (pairData c J)).length := by
  let bs := encodedBanks c name
  let q := 2*J+right.toNat
  obtain ⟨bytes,shape⟩ := allocationBankTape_output right degree pair c name cuts hd hro J t i raw fits jVal
  change logicalWidthQuery.eval (indexedOutput degree (allocationBankTape right degree pair) t i) 0 = _
  rw [bytes]
  have len := congrArg List.length shape
  rw [List.length_map] at len
  change ((bs[q]?).getD []).length = _ at len
  change logicalWidthQuery.eval (Input.ofList ((bs[q]?).map putBank |>.getD [])) 0 = _
  cases h : bs[q]? with
  | none => simpa [h,empty_header] using len
  | some bank =>
    rw [Option.map_some,Option.getD_some]
    change logicalWidthQuery.eval (Input.ofList (putNat bank.length++bank.flatMap putTerm)) 0 = _
    rw [unaryHeader_eval]
    simpa [h] using len

private def allocationTermTape (right : Bool) (degree : ℕ) (pair mono : Query) : Transducer :=
  indexedComp degree (framedRecord TerminalNamedCut.walkTerm)
    (indexedJoin degree (indexedUnaryValue degree mono) (allocationBankTape right degree pair))

@[no_expose] def allocationTermArity (right : Bool) (degree : ℕ) (pair mono : Query) : Query :=
  let record := allocationTermTape right degree pair mono
  let stored := Query.pullbackAt degree logicalWidthQuery record.lengthQuery record.bitQuery
  chooseQuery (lessQuery mono (allocationBankSize right degree pair)) stored (smallQuery 0)

theorem allocationTermArity_eval (right : Bool) (degree : ℕ) (pair mono : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : ℕ) (t : Input) (i m : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : i < (t.length+2)^degree) (jVal : pair.eval t i = J) (mVal : mono.eval t i = m) :
    (allocationTermArity right degree pair mono).eval t i =
      (((allocationBank right (pairData c J))[m]?).getD []).length := by
  let P := pairData c J
  let original := allocationBank right P
  let bs := encodedBanks c name
  let q := 2*J+right.toNat
  let record := allocationTermTape right degree pair mono
  have guard : (lessQuery mono (allocationBankSize right degree pair)).eval t i =
      (decide (m<original.length)).toNat := by
    rw [lessQuery_eval,mVal,allocationBankSize_eval right degree pair c name cuts hd hro J t i raw fits jVal]
  change (allocationTermArity right degree pair mono).eval t i = (original[m]?.getD []).length
  rw [allocationTermArity,chooseQuery_eval _ _ _ _ _ (by rw [guard]; exact Bool.toNat_le _),guard]
  by_cases hit : m < original.length
  · simp only [hit,decide_true,Bool.toNat_true,ite_true,List.getElem?_eq_getElem hit,Option.getD_some]
    obtain ⟨bytes,shape⟩ := allocationBankTape_output right degree pair c name cuts hd hro J t i raw fits jVal
    change ((bs[q]?).getD []) = original.map (List.map fun a => name a.val.val) at shape
    cases bank : bs[q]? with
    | none =>
      have len := congrArg List.length shape
      simp only [bank,Option.getD_none,List.length_nil,List.length_map] at len
      omega
    | some old =>
      have equal : old = original.map (List.map fun a => name a.val.val) := by simpa [bank] using shape
      have mFit : m < old.length := by simpa [equal] using hit
      have recordBytes : indexedOutput degree record t i = Input.ofList (putTerm old[m]) := by
        dsimp only [record,allocationTermTape]
        rw [indexedComp_output _ _ _ _ _ fits,indexedJoin_output _ _ _ _ _ fits,
          indexedUnaryValue_output _ _ _ _ fits,mVal,bytes]
        change (framedRecord TerminalNamedCut.walkTerm).output
          ((Input.ofList (putNat m)).append (Input.ofList ((bs[q]?).map putBank |>.getD []))) = _
        rw [bank,Option.map_some,Option.getD_some,Input.append_ofList]
        exact framedRecord_output putTerm TerminalNamedCut.walkTerm TerminalNamedCut.walkTerm_scans old m mFit
      change logicalWidthQuery.eval (indexedOutput degree record t i) 0 = _
      rw [recordBytes,putTerm,putList,unaryHeader_eval,List.getElem_of_eq equal,List.getElem_map,List.length_map]
  · simp only [hit,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false,smallQuery_eval,
      List.getElem?_eq_none (Nat.le_of_not_gt hit),Option.getD_none,List.length_nil]

/-- Both the left and right monomial widths are recomputed by addressing
the original pair and monomial position. -/
@[no_expose] def rawOuterAllocation (right : Bool) (weight : Query → Query) : Query :=
  let arity := allocationTermArity right 4 pairIndexValue pairNameValue
  allocationSum rawPairSlots (weight arity)

private theorem flatMap_length_ge_of_mem {α β : Type} (f : α → List β) (xs : List α)
    (a : α) (h : a ∈ xs) : (f a).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have lo := ih h
      omega

theorem allocationBank_fits (right : Bool) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (J : ℕ) :
    (allocationBank right (pairData c J)).length ≤ (mergeTape cuts (encodedBanks c name)).length := by
  let bs := encodedBanks c name
  let q := 2*J+right.toNat
  let orig := allocationBank right (pairData c J)
  have shape : (bs[q]?).getD [] = orig.map (List.map fun a => name a.val.val) := by
    cases right
    · simpa only [q,orig,allocationBank,Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.add_zero] using
        firstSourceBank_eq c hd hro name J
    · simpa only [q,orig,allocationBank,ite_true,Bool.toNat_true] using secondSourceBank_eq c hd hro name J
  change orig.length ≤ _
  cases found : bs[q]? with
  | none =>
    have eq := congrArg List.length shape
    simp only [found,Option.getD_none,List.length_nil,List.length_map] at eq
    omega
  | some bank =>
    have len : bank.length = orig.length := by
      have eq := congrArg List.length shape
      simpa only [found,Option.getD_some,List.length_map] using eq
    rw [← len]
    have member : bank ∈ cuts::bs := List.mem_cons_of_mem _ (List.mem_of_getElem? found)
    have room := flatMap_length_ge_of_mem putBank (cuts::bs) bank member
    change bank.length ≤ (putList putBank (cuts::bs)).length
    simp only [putBank,putList,putNat,List.length_append,List.length_replicate,List.length_singleton] at room ⊢
    omega

theorem rawOuterAllocation_eval (right : Bool) (weight : Query → Query) (W : ℕ → ℕ)
    (zero : W 0 = 0) (weightEval : ∀ a t i, (weight a).eval t i = W (a.eval t i))
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) :
    (rawOuterAllocation right weight).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), ∑ m : Fin (allocationBank right (pairData c J)).length,
        W (((allocationBank right (pairData c J)).get m).length) := by
  let t := mergeTape cuts (encodedBanks c name)
  let w := weight (allocationTermArity right 4 pairIndexValue pairNameValue)
  let S := t.length+1
  change (allocationSum rawPairSlots w).eval t 0 = _
  rw [allocationSum_eval,rawPairSlots_eval c name cuts,← Fin.sum_univ_eq_sum_range]
  have rect : (∑ i : Fin (nPairs c*S), w.eval t i.val) =
      ∑ J : Fin (nPairs c), ∑ m : Fin S, w.eval t (mergePosition t J.val m.val) := by
    rw [← (finProdFinEquiv (m := nPairs c) (n := S)).sum_comp (fun i => w.eval t i.val),
      Fintype.sum_prod_type]
    simp only [finProdFinEquiv_apply_val,S,mergePosition,Nat.mul_comm,Nat.add_comm]
  change (∑ i : Fin (nPairs c*S), _) = _
  rw [rect]
  apply Finset.sum_congr rfl
  intro J _
  let orig := allocationBank right (pairData c J)
  have fit : orig.length ≤ S := (allocationBank_fits right c name cuts hd hro J.val).trans
    (Nat.le_succ t.length)
  have field (m : ℕ) (hm : m < S) :
      w.eval t (mergePosition t J.val m) = W ((orig[m]?.getD []).length) := by
    have jFit : J.val ≤ t.length := encodedPairIndex_fits c name cuts J
    obtain ⟨pair,mono⟩ := pairKey_eval t J.val m jFit hm
    rw [show w = weight (allocationTermArity right 4 pairIndexValue pairNameValue) from rfl,weightEval]
    exact congrArg W (allocationTermArity_eval right 4 pairIndexValue pairNameValue c name cuts hd hro
      J.val t _ m rfl (mergePosition_bound t J.val m (by omega) hm) pair mono)
  change (∑ m : Fin S, _) = ∑ m : Fin orig.length, W (orig.get m).length
  calc
    _ = ∑ m : Fin S, W ((orig[m.val]?.getD []).length) :=
      Finset.sum_congr rfl fun m _ => field m.val m.isLt
    _ = ∑ m : Fin orig.length, W ((orig[m.val]?.getD []).length) := by
      rw [Fin.sum_univ_eq_sum_range (fun m => W ((orig[m]?.getD []).length)) S,
        Fin.sum_univ_eq_sum_range (fun m => W ((orig[m]?.getD []).length)) orig.length]
      symm
      apply Finset.sum_subset (Finset.range_mono fit)
      intro m _ new
      rw [List.getElem?_eq_none (Nat.le_of_not_gt fun h => new (Finset.mem_range.mpr h))]
      simpa only [Option.getD_none,List.length_nil] using zero
    _ = _ := Finset.sum_congr rfl fun m _ => by
      rw [List.getElem?_eq_getElem m.isLt,Option.getD_some,List.get_eq_getElem]

private theorem sum_nonempty {A : Type} [DecidableEq A] (ls : List (List A)) (W : ℕ → ℕ) (zero : W 0 = 0) :
    (∑ i : Fin ls.length, W (ls.get i).length) =
      ∑ i : {i : Fin ls.length // ls.get i ≠ []}, W (ls.get i.val).length := by
  have h := Finset.sum_subtype (p := fun i : Fin ls.length => ls.get i ≠ []) (F := inferInstance)
    ((Finset.univ : Finset (Fin ls.length)).filter (fun i => ls.get i ≠ []))
    (fun x => by simp) (fun i => W (ls.get i).length)
  rw [← h,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rfl
  · rename_i h
    rw [not_ne_iff.mp h]
    exact zero

/-- Restrict a contribution to the finite arity range chosen at
compiler construction time, including on unused source addresses. -/
@[no_expose] def cappedArity (bound : ℕ) (arity : Query) : Query :=
  chooseQuery (lessQuery (numeral bound) arity) (smallQuery 0) arity

theorem cappedArity_eval (bound : ℕ) (arity : Query) (t : Input) (i : ℕ) :
    (cappedArity bound arity).eval t i = if arity.eval t i ≤ bound then arity.eval t i else 0 := by
  rw [cappedArity,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
    lessQuery_eval,numeral_eval,smallQuery_eval]
  by_cases fit : arity.eval t i ≤ bound
  · simp [fit,Nat.not_lt_of_ge fit]
  · simp [fit, Nat.lt_of_not_ge fit]

@[no_expose] def outerCatalystAllocation (bound : ℕ) (weight : Query → Query) : Query :=
  .addLengths (rawOuterAllocation false (weight ∘ cappedArity bound))
    (rawOuterAllocation true (weight ∘ cappedArity bound))

theorem outerCatalystAllocation_eval (bound : ℕ) (weight : Query → Query) (W : ℕ → ℕ)
    (zero : W 0 = 0) (weightEval : ∀ a t i, a.eval t i ≤ bound → (weight a).eval t i = W (a.eval t i))
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) :
    (outerCatalystAllocation bound weight).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), (
        (∑ i : (pairData c J).T1, W ((pairData c J).k1 i)) +
        (∑ i : (pairData c J).T2, W ((pairData c J).k2 i))) := by
  let t := mergeTape cuts (encodedBanks c name)
  let boundedWeight := fun k => if k ≤ bound then W k else 0
  have z : boundedWeight 0 = 0 := by simp [boundedWeight,zero]
  have eval (q : Query) (t' : Input) (i : ℕ) :
      ((weight ∘ cappedArity bound) q).eval t' i = boundedWeight (q.eval t' i) := by
    have cap := cappedArity_eval bound q t' i
    change (weight (cappedArity bound q)).eval t' i = _
    rw [weightEval _ _ _ (by rw [cap]; split <;> omega),cap]
    split <;> simp_all [boundedWeight]
  change (rawOuterAllocation false (weight ∘ cappedArity bound)).eval t 0 +
    (rawOuterAllocation true (weight ∘ cappedArity bound)).eval t 0 = _
  rw [rawOuterAllocation_eval _ _ _ z eval c name cuts hd hro,
    rawOuterAllocation_eval _ _ _ z eval c name cuts hd hro,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _
  let P := pairData c J
  change (∑ m : Fin P.D1.length, boundedWeight (P.D1.get m).length) +
    (∑ m : Fin P.D2.length, boundedWeight (P.D2.get m).length) = _
  rw [sum_nonempty P.D1 boundedWeight z,sum_nonempty P.D2 boundedWeight z]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have fit : P.k1 i ≤ bound := Width.k1_le bounded J.val i
    change boundedWeight (P.k1 i) = W (P.k1 i)
    simp [boundedWeight,fit]
  · apply Finset.sum_congr rfl
    intro i _
    have fit : P.k2 i ≤ bound := Width.k2_le bounded J.val i
    change boundedWeight (P.k2 i) = W (P.k2 i)
    simp [boundedWeight,fit]

@[no_expose] def catalystWireWeight (bound : ℕ) (arity : Query) : Query :=
  let modulus := modulusQuery bound arity
  .arithAt .mul (.arithAt .sub modulus (smallQuery 1)) modulus

private theorem wireCard (k : ℕ) :
    Fintype.card (CatalystSplitting.Reg k) = (2^k-1)*2^k := by
  convert CatalystSplitting.card_reg k using 2

theorem catalystWireWeight_eval (bound : ℕ) (arity : Query) (t : Input) (i : ℕ)
    (fit : arity.eval t i ≤ bound) :
    (catalystWireWeight bound arity).eval t i =
      Fintype.card (CatalystSplitting.Reg (arity.eval t i)) := by
  change ((modulusQuery bound arity).eval t i - (smallQuery 1).eval t i) *
    (modulusQuery bound arity).eval t i = _
  rw [modulusQuery_eval _ _ _ _ fit,smallQuery_eval]
  exact (wireCard _).symm

theorem rawOuterCatalystWireWidth_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (bounded : DegreeLE c bound) :
    (outerCatalystAllocation bound (catalystWireWeight bound)).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), (
        (∑ i : (pairData c J).T1, Fintype.card (CatalystSplitting.Reg ((pairData c J).k1 i))) +
        (∑ i : (pairData c J).T2, Fintype.card (CatalystSplitting.Reg ((pairData c J).k2 i)))) :=
  outerCatalystAllocation_eval bound _ (fun k => Fintype.card (CatalystSplitting.Reg k))
    ((wireCard 0).trans rfl) (catalystWireWeight_eval bound) c name cuts hd hro bounded

theorem rawOuterCatalystAncWidth_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (bounded : DegreeLE c bound) :
    (outerCatalystAllocation bound (fun arity => catalystAncWidthQuery arity bound)).eval
      (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), (
        (∑ i : (pairData c J).T1, chosenCatalystAncWidth ((pairData c J).k1 i)) +
        (∑ i : (pairData c J).T2, chosenCatalystAncWidth ((pairData c J).k2 i))) :=
  outerCatalystAllocation_eval bound _ chosenCatalystAncWidth (by simp [chosenCatalystAncWidth])
    (fun arity t i fit => catalystAncWidthQuery_eval arity bound t i fit) c name cuts hd hro bounded

theorem ordinaryEliminated_degree {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    DegreeLE (Elim.elimChain (orderedRelayChain p)) 4 := by
  apply Elim.elim_degree
  intro bank mem
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
  have perm := List.forall₂_iff_get.mp (tapeRelayBanks_perm p ordinary)
  have related := perm.2 i.val i.isLt (perm.1 ▸ i.isLt)
  rw [← hi]
  intro xs hxs
  exact relayChain_degreeLE (ofOrdinary p) _ (List.get_mem _ _) _ (related.mem_iff.mp hxs)

@[no_expose] def ordinaryOuterCatalystAllocation (weight : Query → Query) : Query :=
  queryThrough (outerCatalystAllocation 4 weight) ordinaryEliminatedRaw

theorem ordinaryOuterCatalystAllocation_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (weight : Query → Query) (W : ℕ → ℕ) (zero : W 0 = 0)
    (weightEval : ∀ a t i, a.eval t i ≤ 4 → (weight a).eval t i = W (a.eval t i)) :
    let c := Elim.elimChain (orderedRelayChain p)
    (ordinaryOuterCatalystAllocation weight).eval (Input.ofList (encode p).bits) 0 =
      ∑ J : Fin (nPairs c), (
        (∑ i : (pairData c J).T1, W ((pairData c J).k1 i)) +
        (∑ i : (pairData c J).T2, W ((pairData c J).k2 i))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  let cuts := emittedEliminatedCuts p
  have tap : raw = mergeTape cuts (encodedBanks c name) := ordinaryEliminatedRaw_output p ordinary
  have hd : IsHD c := orderedEliminated_isHD p ordinary
  have hro : NoReadOnly c := orderedEliminated_noReadOnly p
  change (outerCatalystAllocation 4 weight).eval raw 0 = _
  rw [tap]
  exact outerCatalystAllocation_eval 4 weight W zero weightEval c name cuts hd hro
    (ordinaryEliminated_degree p ordinary)

end DepthReduction.Uniform.TerminalMergeReceiver
