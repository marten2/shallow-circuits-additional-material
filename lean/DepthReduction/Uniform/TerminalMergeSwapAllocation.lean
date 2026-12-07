module

public import DepthReduction.Uniform.TerminalMergePhaseAllocation

/-! # Exact controlled-swap workspace by occurrence

The compiler keeps independent cubic phase ports for each control occurrence,
even when two controls read the same physical wire.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalOrdinaryElimination TerminalSourceOrdinaryFrame
  Circuit CircuitCode SerializedSeedNames ShorProductCoefficientStream Efficient

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

local instance (priority := 1200) swapSubsetsFintype (k : ℕ) : Fintype (CatalystSplitting.Subsets k) :=
  Subtype.fintype Finset.Nonempty

private theorem tally_same {A : Type} (i j : Fintype A) (f : A → ℕ) :
    ∑ a ∈ i.elems, f a = ∑ a ∈ j.elems, f a := by
  rw [Subsingleton.elim i j]

private theorem list_index_sum {A : Type} (ls : List A) (f : A → ℕ) :
    (∑ i : Fin ls.length, f (ls.get i)) = (ls.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (by rw [← Function.comp_def,← List.map_ofFn,List.ofFn_get])

private def phaseTermWidth {A : Type} (t : Factory.PhaseTerm (Option (List A))) : ℕ :=
  t.coefficient % 8 * (1 + (t.inputs.head?.join.getD []).length)

private theorem fastWidth {A : Type} (p : Bank.Poly A) :
    Fintype.card (CubicStage.Fast.Work p) = ((CubicStage.terms p).map phaseTermWidth).sum := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_sigma, ← Finset.sum_add_distrib, ← list_index_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [phaseTermWidth, CubicStage.Fast.lists, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.mul_add, Nat.mul_one]
  rfl

private theorem phaseMonomialWidth {A : Type} (t : List A) (len : t.length = 3) :
    ((CubicStage.monomialTerms t).map phaseTermWidth).sum = 73 := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩
  all_goals first | rfl | simp at len

private theorem fastCubicWidth {A : Type} (p : Bank.Poly A) (len : ∀ t ∈ p, t.length = 3) :
    Fintype.card (CubicStage.Fast.Work p) = 73 * p.length := by
  rw [fastWidth]
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change (((CubicStage.monomialTerms t) ++ CubicStage.terms ts).map phaseTermWidth).sum = _
    rw [List.map_append, List.sum_append, phaseMonomialWidth t (len t (by simp)),
      ih (fun u hu => len u (List.mem_cons_of_mem _ hu))]
    simp [Nat.mul_succ, Nat.add_comm]

private theorem controlRow_list {C D : Type} (controls : D → List C) (d : D) :
    CoherentWrite.row (ControlledSwap.rows controls d) d =
      (controls d).map (fun c => [Sum.inl (.inr d), Sum.inl (.inl c), Sum.inr d]) := by
  simp [ControlledSwap.rows, CoherentWrite.row, Bank.mul, Bank.lit, Function.comp_def]

/-- The allocated scratch contains 73 positions per input control occurrence. -/
theorem controlledSwapWork_card {C D : Type} [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D]
    (controls : D → List C) :
    Fintype.card (ControlledSwap.Work controls) = 73 * ∑ d, (controls d).length := by
  change Fintype.card (CubicStage.Fast.Work
    (CoherentWrite.polynomial (ControlledSwap.rows controls) CoherentWrite.controls)) = _
  have rows : CoherentWrite.polynomial (ControlledSwap.rows controls) CoherentWrite.controls =
      (Finset.univ.toList : List D).flatMap (fun d =>
        (controls d).map (fun c => [Sum.inl (.inr d), Sum.inl (.inl c), Sum.inr d])) := by
    simp [CoherentWrite.polynomial, CoherentWrite.controls, Bank.sum, ← List.flatMap_def, controlRow_list]
  rw [rows, fastCubicWidth]
  · congr 1
    simp [List.length_flatMap, Finset.sum_map_toList]
  · intro t h
    obtain ⟨d, _, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
    rfl

private def swapCount {k : ℕ} (S : CatalystSplitting.Subsets k) : ℕ :=
  ((Finset.univ : Finset (ZMod (2^k))).filter fun j =>
    j.val < (CatalystSplitting.A_S S.val j).val).card

private theorem swapCount_eq {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    Fintype.card (SwapPairs (Popout.catReg hk S)) = swapCount S := by
  calc Fintype.card (SwapPairs (Popout.catReg hk S)) =
      ((Finset.univ : Finset (ZMod (2^k))).filter fun j =>
        j.val < ((Popout.catReg hk S).A j).val).card := Fintype.card_subtype _
    _ = swapCount S := by simp only [swapCount,Popout.catReg_A_apply]

private def outerWeight (k : ℕ) : ℕ :=
  letI : Fintype (CatalystSplitting.Subsets k) := Subtype.fintype Finset.Nonempty
  73 * ∑ S : CatalystSplitting.Subsets k, swapCount S * S.val.card

private def controlBits {k : ℕ} (S : CatalystSplitting.Subsets (k+2)) : ℕ :=
  (decide ((0 : Fin (k+2)) ∈ S.val)).toNat + (decide ((1 : Fin (k+2)) ∈ S.val)).toNat

private def innerWeight : ℕ → ℕ
  | k+2 =>
    letI : Fintype (CatalystSplitting.Subsets (k+2)) := Subtype.fintype Finset.Nonempty
    73 * ∑ S : CatalystSplitting.Subsets (k+2), swapCount S * controlBits S
  | _ => 0

private theorem outerSwapWork_size (P : PairData) :
    Fintype.card P.OuterWork =
      (∑ i : P.T1, outerWeight (P.k1 i)) + (∑ i : P.T2, outerWeight (P.k2 i)) := by
  refine (controlledSwapWork_card P.outerControls).trans ?_
  simp only [PairData.OuterPair,Fintype.sum_sum_type,Fintype.sum_sigma,PairData.outerControls,
    List.length_map,Finset.length_toList,Finset.sum_const_nat,Finset.card_univ,swapCount_eq,
    PairData.catK1,PairData.catK2,outerWeight,Finset.mul_sum,Nat.mul_add]

private theorem innerSwapWork_size (P : PairData) :
    Fintype.card P.InnerWork = ∑ x : P.InnerIdx, innerWeight (P.tOf x+2) := by
  refine (controlledSwapWork_card P.innerControls).trans ?_
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_sigma,Finset.mul_sum]
  simp only [innerWeight,Finset.mul_sum]
  refine Finset.sum_congr (Finset.ext fun a => by simp only [Finset.mem_univ]) ?_
  intro S _
  simp only [PairData.innerControls,List.length_append,Finset.sum_const_nat,Finset.card_univ,
    PairData.catIn,swapCount_eq]
  have bitLen : (if (0 : Fin (P.tOf x+2)) ∈ S.val then [(P.tauOf x,false)] else []).length +
      (if (1 : Fin (P.tOf x+2)) ∈ S.val then [(P.tauOf x,true)] else []).length = controlBits S := by
    unfold controlBits
    split <;> split <;> simp_all
  rw [bitLen,Nat.mul_left_comm]

private def boundedWeight (W : ℕ → ℕ) (arity : Query) : ℕ → Query
  | 0 => smallQuery (W 0)
  | n+1 => chooseQuery (eqQuery arity (smallQuery (n+1))) (smallQuery (W (n+1))) (boundedWeight W arity n)

private theorem boundedWeight_eval (W : ℕ → ℕ) (arity : Query) (bound : ℕ) (t : Input) (i : ℕ)
    (fit : arity.eval t i ≤ bound) : (boundedWeight W arity bound).eval t i = W (arity.eval t i) := by
  induction bound with
  | zero =>
    have h : arity.eval t i = 0 := by omega
    simp only [boundedWeight,smallQuery_eval,h]
  | succ k ih =>
    rw [boundedWeight,chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
      eqQuery_eval,smallQuery_eval]
    by_cases h : arity.eval t i = k+1
    · simp [h,smallQuery_eval]
    · simp [h,ih (by omega)]

/-- Read the outer controlled-swap workspace count from the actual monomial bank. -/
@[no_expose] def outerSwapWidthQuery (bound : ℕ) : Query :=
  outerCatalystAllocation bound (fun arity => boundedWeight outerWeight arity bound)

theorem outerSwapWidthQuery_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (bounded : DegreeLE c bound) :
    (outerSwapWidthQuery bound).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).OuterWork := by
  rw [outerSwapWidthQuery,outerCatalystAllocation_eval bound _ outerWeight (by decide)
    (fun arity => boundedWeight_eval outerWeight arity bound) c name cuts hd hro bounded]
  exact Finset.sum_congr rfl (fun J _ => (outerSwapWork_size (pairData c J)).symm)

/-- Read the inner controlled-swap workspace count from all live factors. -/
@[no_expose] def innerSwapWidthQuery (bound : ℕ) : Query :=
  rawInnerCatalystAllocation bound (fun arity => boundedWeight innerWeight arity 5)

theorem innerSwapWidthQuery_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (bounded : DegreeLE c bound) :
    (innerSwapWidthQuery bound).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).InnerWork := by
  have count := rawInnerCatalystAllocation_eval bound _ innerWeight
    (fun arity => boundedWeight_eval innerWeight arity 5) c name inj cuts table hd hro bounded
  refine count.trans (Finset.sum_congr rfl ?_)
  intro j _
  let P := pairData c j
  refine (tally_same _ (inferInstanceAs (Fintype P.InnerIdx)) _).trans ?_
  exact (innerSwapWork_size P).symm


@[no_expose] def ordinaryOuterSwapWidthQuery : Query :=
  queryThrough (outerSwapWidthQuery 4) ordinaryEliminatedRaw

theorem ordinaryOuterSwapWidthQuery_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    ordinaryOuterSwapWidthQuery.eval (Input.ofList (encode p).bits) 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).OuterWork := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  let cuts := emittedEliminatedCuts p
  have tap : raw = mergeTape cuts (encodedBanks c name) := ordinaryEliminatedRaw_output p ordinary
  have hd : IsHD c := orderedEliminated_isHD p ordinary
  have hro : NoReadOnly c := orderedEliminated_noReadOnly p
  change (outerSwapWidthQuery 4).eval raw 0 = _
  rw [tap]
  exact outerSwapWidthQuery_eval 4 c name cuts hd hro
    (ordinaryEliminated_degree p ordinary)

theorem ordinaryOuterSwapWidthQuery_workspace :
    ∃ C, ∀ n, ordinaryOuterSwapWidthQuery.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryOuterSwapWidthQuery.workspaceBits_le⟩



@[no_expose] def ordinaryInnerSwapWidthQuery : Query :=
  queryThrough (innerSwapWidthQuery 4) ordinaryEliminatedRaw

theorem ordinaryInnerSwapWidthQuery_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    ordinaryInnerSwapWidthQuery.eval (Input.ofList (encode p).bits) 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).InnerWork := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  let cuts := emittedEliminatedCuts p
  have tap : raw = mergeTape cuts (encodedBanks c name) := ordinaryEliminatedRaw_output p ordinary
  have ij : Function.Injective name := eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective
  have hd : IsHD c := orderedEliminated_isHD p ordinary
  have hro : NoReadOnly c := orderedEliminated_noReadOnly p
  change (innerSwapWidthQuery 4).eval raw 0 = _
  rw [tap]
  exact innerSwapWidthQuery_eval 4 c name ij cuts (emittedEliminatedCuts_valid p ordinary) hd hro
    (ordinaryEliminated_degree p ordinary)

theorem ordinaryInnerSwapWidthQuery_workspace :
    ∃ C, ∀ n, ordinaryInnerSwapWidthQuery.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryInnerSwapWidthQuery.workspaceBits_le⟩



end DepthReduction.Uniform.TerminalMergeReceiver
