module

public import DepthReduction.Uniform.TerminalMergeInnerAllocation
public import DepthReduction.Uniform.TerminalMergeOuterWidth
public import DepthReduction.Uniform.TerminalMergeEndpointWidth

/-! # Source enumeration of inner-catalyst allocation costs

A live slot is the original pair index, second-bank monomial ordinal
and nonzero in-range subset mask. The source gives the mask's modulus,
the number of swap pairs and the six-lane factor descriptor stream.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalOrdinaryElimination TerminalSourceOrdinaryFrame
  CircuitCode SerializedSeedNames ShorProductCoefficientStream

set_option maxHeartbeats 450000

@[no_expose] def mappedInnerPieceWidth (degree bound : ℕ) (pair mono subset : Query) (weight : Query → Query) : Query :=
  let arity := cappedArity bound (allocationTermArity true degree pair mono)
  let modulus := modulusQuery bound arity
  let card := maskCardQuery bound subset
  let live := andQuery (lessQuery (smallQuery 0) subset) (lessQuery subset modulus)
  let size := Query.arithAt .mul (selectedSwapCount degree modulus card)
    (mappedInnerFactorAllocation degree bound pair mono subset weight)
  chooseQuery live size (smallQuery 0)

noncomputable def mappedPieceWidthSpec (P : PairData) (W : Lit P → ℕ) (ordinal mask : ℕ) : ℕ :=
  if available : ordinal < P.D2.length then
    let i : Fin P.D2.length := ⟨ordinal,available⟩
    if live : P.D2.get i ≠ [] then
      let m : P.T2 := ⟨i,live⟩
      if good : 0 < mask ∧ mask < 2^P.k2 m then
        let S := subsetFromName _ mask good.1 good.2
        ∑ x : Σ _ : P.Tau m S, Fin (P.hPrime m S).length, W (P.litOf ⟨m,S,x⟩)
      else 0
    else 0
  else 0

theorem mappedInnerPieceWidth_eval (degree bound : ℕ) (pair mono subset : Query) (weight : Query → Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (J : Fin (nPairs c))
    (t : Input) (r ordinal mask : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (jVal : pair.eval t r = J.val)
    (mVal : mono.eval t r = ordinal) (sVal : subset.eval t r = mask)
    (W : Lit (pairData c J) → ℕ)
    (weightEval : ∀ (f : Lit (pairData c J)) a i,
      a.eval t i = factorName (fun y : ActiveY c J => name y.val.val) f →
        (weight a).eval t i = W f) :
    (mappedInnerPieceWidth degree bound pair mono subset weight).eval t r =
      mappedPieceWidthSpec (pairData c J) W ordinal mask := by
  let P := pairData c J
  let a := allocationTermArity true degree pair mono
  let arity := cappedArity bound a
  let N := modulusQuery bound arity
  let card := maskCardQuery bound subset
  let active := andQuery (lessQuery (smallQuery 0) subset) (lessQuery subset N)
  let size := Query.arithAt .mul (selectedSwapCount degree N card)
    (mappedInnerFactorAllocation degree bound pair mono subset weight)
  have read : a.eval t r = ((P.D2[ordinal]?).getD []).length :=
    allocationTermArity_eval true degree pair mono c name cuts hd hro J.val t r ordinal raw room jVal mVal
  have bit : active.eval t r = (decide (0 < mask ∧ mask < N.eval t r)).toNat := by
    change (andQuery (lessQuery (smallQuery 0) subset) (lessQuery subset N)).eval t r = _
    have positive : (lessQuery (smallQuery 0) subset).eval t r = (decide (0 < mask)).toNat := by
      rw [lessQuery_eval,smallQuery_eval,sVal]
    have fits : (lessQuery subset N).eval t r = (decide (mask < N.eval t r)).toNat := by
      rw [lessQuery_eval,sVal]
    rw [andQuery_eval positive fits,Bool.decide_and]
  have eval := chooseQuery_eval t r active size (smallQuery 0) (by rw [bit]; exact Bool.toNat_le _)
  have Nzero (zero : a.eval t r = 0) : N.eval t r = 1 := by
    have cap : arity.eval t r = 0 := by
      dsimp only [arity]
      rw [cappedArity_eval,zero]
      simp
    rw [show N = modulusQuery bound arity from rfl,modulusQuery_eval _ _ _ _ (by rw [cap]; omega),cap]
    rfl
  have inactive (zero : a.eval t r = 0) : (chooseQuery active size (smallQuery 0)).eval t r = 0 := by
    have bad : ¬ (0 < mask ∧ mask < N.eval t r) := by rw [Nzero zero]; omega
    rw [eval,bit,decide_eq_false bad]
    simp [smallQuery_eval]
  change (chooseQuery active size (smallQuery 0)).eval t r = _
  unfold mappedPieceWidthSpec
  by_cases available : ordinal < P.D2.length
  · rw [dite_eq_left available]
    let i : Fin P.D2.length := ⟨ordinal,available⟩
    by_cases nonempty : P.D2.get i ≠ []
    · rw [dite_eq_left nonempty]
      let m : P.T2 := ⟨i,nonempty⟩
      have right : P.k2 m ≤ bound := Width.k2_le bounded J.val m
      have aVal : a.eval t r = P.k2 m := by
        rw [read,List.getElem?_eq_getElem available,Option.getD_some,k2,List.get_eq_getElem]
      have cap : arity.eval t r = P.k2 m := by
        dsimp only [arity]
        rw [cappedArity_eval,aVal,ite_eq_left right]
      have nVal : N.eval t r = 2^P.k2 m := by
        rw [show N = modulusQuery bound arity from rfl,modulusQuery_eval _ _ _ _ (cap.symm ▸ right),cap]
      by_cases good : 0 < mask ∧ mask < 2^P.k2 m
      · rw [dite_eq_left good,eval,bit,nVal,decide_eq_true good]
        let S := subsetFromName (P.k2 m) mask good.1 good.2
        have subsetVal : subset.eval t r = subsetName S := sVal.trans
          (subsetFromName_spec (P.k2 m) mask good.1 good.2).symm
        have cardVal : card.eval t r = S.val.card := maskCardQuery_subset_eval bound subset t r S right subsetVal
        change (selectedSwapCount degree N card).eval t r *
          (mappedInnerFactorAllocation degree bound pair mono subset weight).eval t r = _
        rw [selectedSwapCount_eval _ _ _ P m S t r room nVal cardVal,
          mappedInnerFactorAllocation_eval degree bound pair mono subset weight c name inj cuts table hd hro
            J m S t r raw room right (Width.k1_le bounded J.val) jVal mVal subsetVal W weightEval]
        rw [Fintype.sum_sigma]
        change Fintype.card (P.Tau m S) * (∑ i : Fin (P.hPrime m S).length, W ((P.hPrime m S).get i)) =
          ∑ _ : P.Tau m S, ∑ i : Fin (P.hPrime m S).length, W ((P.hPrime m S).get i)
        rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_univ]
      · rw [dite_eq_right good,eval,bit,nVal,decide_eq_false good]
        simp [smallQuery_eval]
    · rw [dite_eq_right nonempty]
      apply inactive
      rw [read,List.getElem?_eq_getElem available,Option.getD_some]
      have nil := not_ne_iff.mp nonempty
      change (P.D2.get i).length = 0
      rw [nil]
      rfl
  · rw [dite_eq_right available]
    apply inactive
    rw [read,List.getElem?_eq_none (Nat.le_of_not_gt available)]
    rfl

@[no_expose] def innerPieceWidth (degree bound : ℕ) (pair mono subset : Query) (weight : Query → Query) : Query :=
  mappedInnerPieceWidth degree bound pair mono subset
    (fun factor => weight (.arithAt .add (factorArityQuery factor) (smallQuery 2)))

noncomputable def pieceWidthSpec (P : PairData) (W : ℕ → ℕ) (ordinal mask : ℕ) : ℕ :=
  mappedPieceWidthSpec P (fun f => W (f.t+2)) ordinal mask

theorem innerPieceWidth_eval (degree bound : ℕ) (pair mono subset : Query) (weight : Query → Query)
    (W : ℕ → ℕ) (weightEval : ∀ a t i, a.eval t i ≤ 5 → (weight a).eval t i = W (a.eval t i))
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (J : Fin (nPairs c))
    (t : Input) (r ordinal mask : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (jVal : pair.eval t r = J.val)
    (mVal : mono.eval t r = ordinal) (sVal : subset.eval t r = mask) :
    (innerPieceWidth degree bound pair mono subset weight).eval t r =
      pieceWidthSpec (pairData c J) W ordinal mask := by
  apply mappedInnerPieceWidth_eval degree bound pair mono subset _ c name inj cuts table hd hro
    bounded J t r ordinal mask raw room jVal mVal sVal (fun f => W (f.t+2))
  intro f a i h
  have arityVal : (Query.arithAt .add (factorArityQuery a) (smallQuery 2)).eval t i = f.t+2 := by
    change (factorArityQuery a).eval t i + (smallQuery 2).eval t i = _
    rw [factorArityQuery_eval _ _ _ _ _ h,smallQuery_eval]
  have upper : f.t+2 ≤ 5 := by cases f <;> norm_num [Lit.t]
  rw [weightEval _ _ _ (arityVal ▸ upper),arityVal]

private theorem sum_rectangle (f : ℕ → ℕ) (r s : ℕ) :
    (∑ i : Fin (r*s), f i.val) = ∑ j : Fin r, ∑ k : Fin s, f (j.val*s+k.val) := by
  rw [← (finProdFinEquiv (m := r) (n := s)).sum_comp (fun i => f i.val), Fintype.sum_prod_type]
  simp only [finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm]

private theorem sum_masked_piece (P : PairData) (W : Lit P → ℕ) (m : P.T2) (bound : ℕ)
    (fit : P.k2 m ≤ bound) :
    (∑ j : Fin (2^bound), mappedPieceWidthSpec P W m.val.val j.val) =
      ∑ S : CatalystSplitting.Subsets (P.k2 m),
        ∑ x : Σ _ : P.Tau m S, Fin (P.hPrime m S).length, W (P.litOf ⟨m,S,x⟩) := by
  let valid := fun j : Fin (2^bound) => 0 < j.val ∧ j.val < 2^P.k2 m
  let addr := fun S : CatalystSplitting.Subsets (P.k2 m) =>
    (⟨subsetName S,(subsetName_lt S).trans_le (Nat.pow_le_pow_right (by decide) fit)⟩ : Fin (2^bound))
  let f := fun j : Fin (2^bound) => mappedPieceWidthSpec P W m.val.val j.val
  have codeMap : Finset.univ.filter valid = (Finset.univ : Finset (CatalystSplitting.Subsets (P.k2 m))).image addr := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨pos,lt⟩
      exact ⟨subsetFromName _ j.val pos lt,Fin.ext (subsetFromName_spec _ _ _ _)⟩
    · rintro ⟨S,rfl⟩
      exact ⟨subsetName_positive S,subsetName_lt S⟩
  have inj : Function.Injective addr := fun x y e => subsetName_injective (congrArg Fin.val e)
  calc
    _ = ∑ j ∈ Finset.univ.filter valid, f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have no : ¬ valid j := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hj
      change mappedPieceWidthSpec P W m.val.val j.val = 0
      unfold mappedPieceWidthSpec
      rw [dite_eq_left m.val.isLt,dite_eq_left m.property,dite_eq_right no]
    _ = ∑ S : CatalystSplitting.Subsets (P.k2 m), f (addr S) := by
      rw [codeMap,Finset.sum_image inj.injOn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      let good := And.intro (subsetName_positive S) (subsetName_lt S)
      have recovered : subsetFromName (P.k2 m) (subsetName S) good.1 good.2 = S :=
        subsetName_injective (subsetFromName_spec _ _ _ _)
      change mappedPieceWidthSpec P W m.val.val (subsetName S) = _
      unfold mappedPieceWidthSpec
      rw [dite_eq_left m.val.isLt,dite_eq_left m.property,dite_eq_left good]
      change (∑ x : Σ _ : P.Tau m (subsetFromName (P.k2 m) (subsetName S) good.1 good.2),
        Fin (P.hPrime m (subsetFromName (P.k2 m) (subsetName S) good.1 good.2)).length,
          W (P.litOf ⟨m,subsetFromName (P.k2 m) (subsetName S) good.1 good.2,x⟩)) = _
      rw [recovered]

private theorem sum_inner_pieces (P : PairData) (W : Lit P → ℕ) (stride bound : ℕ)
    (room : P.D2.length ≤ stride) (fit : ∀ m : P.T2, P.k2 m ≤ bound) :
    (∑ ordinal : Fin stride, ∑ mask : Fin (2^bound), mappedPieceWidthSpec P W ordinal.val mask.val) =
      ∑ x : P.InnerIdx, W (P.litOf x) := by
  let f (i : ℕ) := ∑ m : Fin (2^bound), mappedPieceWidthSpec P W i m.val
  have padded : (∑ i : Fin stride, f i.val) = ∑ i : Fin P.D2.length, f i.val := by
    rw [Fin.sum_univ_eq_sum_range f stride, Fin.sum_univ_eq_sum_range f P.D2.length]
    symm
    apply Finset.sum_subset (Finset.range_mono room)
    intro i _ off
    have outside : ¬ i < P.D2.length := fun h => off (Finset.mem_range.mpr h)
    simp [f,mappedPieceWidthSpec,outside]
  have live : (∑ i : Fin P.D2.length, f i.val) = ∑ i : P.T2, f i.val.val := by
    rw [← Finset.sum_subtype (p := fun i : Fin P.D2.length => P.D2.get i ≠ []) (F := inferInstance)
      (Finset.univ.filter (fun i : Fin P.D2.length => P.D2.get i ≠ [])) (fun x => by simp)
      (fun i => f i.val)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ off
    have none : ¬(P.D2.get i ≠ []) := fun h => off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    dsimp only [f]
    apply Finset.sum_eq_zero
    intro m _
    unfold mappedPieceWidthSpec
    rw [dite_eq_left i.isLt,dite_eq_right none]
  change (∑ i : Fin stride, f i.val) = _
  rw [padded,live]
  unfold InnerIdx
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.sum_sigma]
  exact sum_masked_piece P W m bound (fit m)

private def innerWidthCount (bound : ℕ) : Query :=
  .arithAt .mul rawPairSlots (slotModulus bound)

/-- Sum every live piece of every right-hand monomial of the raw merge. -/
@[no_expose] def mappedInnerCatalystAllocation (bound : ℕ) (weight : Query → Query) : Query :=
  let count := innerWidthCount bound
  let d := count.outputDegree
  let pos := positionQuery d
  let modulus := slotModulus bound
  let addr := Query.arithAt .div pos modulus
  let subset := Query.arithAt .mod pos modulus
  let pair := Query.reindex pairIndexValue addr
  let mono := Query.reindex pairNameValue addr
  allocationSum count (mappedInnerPieceWidth d bound pair mono subset weight)

theorem mappedInnerCatalystAllocation_eval (bound : ℕ) (weight : Query → Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (W : (P : PairData) → Lit P → ℕ)
    (weightEval : ∀ (J : Fin (nPairs c)) (f : Lit (pairData c J)) a i,
      a.eval (mergeTape cuts (encodedBanks c name)) i = factorName (fun y : ActiveY c J => name y.val.val) f →
        (weight a).eval (mergeTape cuts (encodedBanks c name)) i = W _ f) :
    (mappedInnerCatalystAllocation bound weight).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), ∑ x : (pairData c J).InnerIdx, W _ ((pairData c J).litOf x) := by
  let t := mergeTape cuts (encodedBanks c name)
  let count := innerWidthCount bound
  let d := count.outputDegree
  let pos := positionQuery d
  let K := 2^bound
  let stride := t.length+1
  let modulus := slotModulus bound
  let addr := Query.arithAt .div pos modulus
  let subset := Query.arithAt .mod pos modulus
  let pair := Query.reindex pairIndexValue addr
  let mono := Query.reindex pairNameValue addr
  let q := mappedInnerPieceWidth d bound pair mono subset weight
  have size : count.eval t 0 = (nPairs c*stride)*K := by
    change rawPairSlots.eval t 0 * (slotModulus bound).eval t 0 = _
    rw [rawPairSlots_eval c name cuts,slotModulus_eval]
  change (allocationSum count q).eval t 0 = _
  rw [allocationSum_eval,size,← Fin.sum_univ_eq_sum_range]
  rw [sum_rectangle]
  have nested := sum_rectangle (fun p => ∑ s : Fin K, q.eval t (p*K+s.val)) (nPairs c) stride
  rw [nested]
  apply Finset.sum_congr rfl
  intro J _
  calc
    _ = ∑ ordinal : Fin stride, ∑ mask : Fin K, mappedPieceWidthSpec (pairData c J) (W _) ordinal.val mask.val := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro s _
      let index := J.val*stride+m.val
      let r := index*K+s.val
      have inside : index < nPairs c*stride := (show ((finProdFinEquiv (J,m)).val) = index by
        simp only [finProdFinEquiv_apply_val,index,Nat.add_comm,Nat.mul_comm]) ▸ (finProdFinEquiv (J,m)).isLt
      have inside' : r < (nPairs c*stride)*K := (show ((finProdFinEquiv (⟨index,inside⟩,s)).val) = r by
        simp only [finProdFinEquiv_apply_val,r,Nat.add_comm,Nat.mul_comm]) ▸ (finProdFinEquiv (⟨index,inside⟩,s)).isLt
      have room := inside'.trans (size ▸ count.eval_lt t 0)
      have read := positionQuery_eval d t r room
      have addrVal : addr.eval t r = index := by
        change pos.eval t r / (slotModulus bound).eval t r = _
        rw [read,slotModulus_eval]
        change (index*K+s.val)/K = _
        rw [Nat.mul_comm index,Nat.add_comm,Nat.add_mul_div_left _ _ (by dsimp only [K]; positivity),
          Nat.div_eq_of_lt s.isLt,Nat.zero_add]
      have maskVal : subset.eval t r = s.val := by
        change pos.eval t r % (slotModulus bound).eval t r = _
        rw [read,slotModulus_eval]
        change (index*K+s.val)%K = _
        rw [Nat.mul_comm index,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s.isLt]
      obtain ⟨pairVal,monoVal⟩ := pairKey_eval t J.val m.val
        (encodedPairIndex_fits c name cuts J) m.isLt
      have jVal : pair.eval t r = J.val := by
        change pairIndexValue.eval t (addr.eval t r) = _
        rw [addrVal]
        exact pairVal
      have mVal : mono.eval t r = m.val := by
        change pairNameValue.eval t (addr.eval t r) = _
        rw [addrVal]
        exact monoVal
      exact mappedInnerPieceWidth_eval d bound pair mono subset weight c name inj cuts table hd hro
        bounded J t r m.val s.val rfl room jVal mVal maskVal (W _) (weightEval J)
    _ = _ := sum_inner_pieces _ (W _) _ _
      ((allocationBank_fits true c name cuts hd hro J.val).trans (Nat.le_succ t.length))
      (Width.k2_le bounded J.val)

/-- Sum arity-dependent weights for the live inner catalyst occurrences. -/
@[no_expose] def rawInnerCatalystAllocation (bound : ℕ) (weight : Query → Query) : Query :=
  mappedInnerCatalystAllocation bound
    (fun factor => weight (.arithAt .add (factorArityQuery factor) (smallQuery 2)))

theorem rawInnerCatalystAllocation_eval (bound : ℕ) (weight : Query → Query) (W : ℕ → ℕ)
    (weightEval : ∀ a t i, a.eval t i ≤ 5 → (weight a).eval t i = W (a.eval t i))
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) :
    (rawInnerCatalystAllocation bound weight).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), ∑ x : (pairData c J).InnerIdx, W ((pairData c J).tOf x+2) := by
  apply mappedInnerCatalystAllocation_eval bound _ c name inj cuts table hd hro bounded (fun _ f => W (f.t+2))
  intro J f a i h
  let t := mergeTape cuts (encodedBanks c name)
  have arityVal : (Query.arithAt .add (factorArityQuery a) (smallQuery 2)).eval t i = f.t+2 := by
    change (factorArityQuery a).eval t i + (smallQuery 2).eval t i = _
    rw [factorArityQuery_eval _ _ _ _ _ h,smallQuery_eval]
  have upper : f.t+2 ≤ 5 := by cases f <;> norm_num [Lit.t]
  rw [weightEval _ _ _ (arityVal ▸ upper),arityVal]

/-- The full inner allocation summed on the actual original ordinary
source after the emitted elimination pass. -/
@[no_expose] def ordinaryInnerCatalystAllocation (weight : Query → Query) : Query :=
  queryThrough (rawInnerCatalystAllocation 4 weight) ordinaryEliminatedRaw

theorem ordinaryInnerCatalystAllocation_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (weight : Query → Query) (W : ℕ → ℕ)
    (weightEval : ∀ a t i, a.eval t i ≤ 5 → (weight a).eval t i = W (a.eval t i)) :
    let c := Elim.elimChain (orderedRelayChain p)
    (ordinaryInnerCatalystAllocation weight).eval (Input.ofList (encode p).bits) 0 =
      ∑ J : Fin (nPairs c), ∑ x : (pairData c J).InnerIdx, W ((pairData c J).tOf x+2) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  let cuts := emittedEliminatedCuts p
  have tap : raw = mergeTape cuts (encodedBanks c name) := ordinaryEliminatedRaw_output p ordinary
  have ij : Function.Injective name := eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective
  have hd : IsHD c := orderedEliminated_isHD p ordinary
  have hro : NoReadOnly c := orderedEliminated_noReadOnly p
  change (rawInnerCatalystAllocation 4 weight).eval raw 0 = _
  rw [tap]
  exact rawInnerCatalystAllocation_eval 4 weight W weightEval c name ij cuts
    (emittedEliminatedCuts_valid p ordinary) hd hro (ordinaryEliminated_degree p ordinary)

end DepthReduction.Uniform.TerminalMergeReceiver
