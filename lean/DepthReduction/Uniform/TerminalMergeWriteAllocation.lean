module

public import DepthReduction.Uniform.TerminalMergePhaseAllocation

/-! # Exact coherent-write workspace from record occurrences -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalOrdinaryElimination TerminalSourceOrdinaryFrame
  Circuit CircuitCode SerializedSeedNames ShorProductCoefficientStream Efficient PairingQueries

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

local instance (priority := 1200) writeSubsetsFintype (k : ℕ) : Fintype (CatalystSplitting.Subsets k) :=
  Subtype.fintype Finset.Nonempty

private theorem tally_same {A : Type} (i j : Fintype A) (f : A → ℕ) :
    ∑ a ∈ i.elems, f a = ∑ a ∈ j.elems, f a := by
  rw [Subsingleton.elim i j]

private theorem nativeCubicWidth {A : Type} (p : Bank.Poly A) (len : ∀ t ∈ p, t.length = 3) :
    Fintype.card (NativeBank.Work p) = 3 * p.length := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    change Fintype.card (NativeBank.Local t ⊕ NativeBank.Work ts) = _
    rw [Fintype.card_sum,ih (fun u hu => len u (List.mem_cons_of_mem _ hu))]
    have ht := len t (by simp)
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩
    all_goals try solve | simp at ht
    have hc := AndTree.Triple.width_ofList a b c []
    change Fintype.card (AndTree.Triple.ofList a b c []).Wires + 3 * ts.length = 3 * (_ + 1)
    simp only [List.length_nil] at hc
    omega

private theorem dqR_cubicInputLength {R A : Type} [Fintype R] [DecidableEq R]
    (K : SwitchedReadout.Register R) (f : R → A) (t : List A) (ht : t ∈ dqR K f) :
    t.length = 2 := by
  unfold dqR edgePoly quadPoly at ht
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht
  rfl

private theorem writeCubicLength (P : PairData) (t : List (P.KinW ⊕ P.RecT))
    (ht : t ∈ CoherentWrite.polynomial P.uFRows CoherentWrite.controls) : t.length = 3 := by
  simp only [CoherentWrite.polynomial, Bank.sum, ← List.flatMap_def, List.mem_flatMap] at ht
  obtain ⟨b,_,h⟩ := ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
  have length2 : u.length = 2 := by
    change u ∈ P.ΦIn (P.recTWire b) at hu
    simp only [PairData.ΦIn, Bank.sum, ← List.flatMap_def, List.mem_flatMap] at hu
    obtain ⟨z,_,hz⟩ := hu
    exact dqR_cubicInputLength _ _ _ hz
  simp [length2]

private theorem recordTarget {P : PairData} (f : Lit P) (q : Fin f.t)
    (w : PairWire P) (h : (f.slots q).recWire = some w) :
    ∃ b : P.RecT, P.recTWire b = w := by
  cases f <;> simp only [Lit.slots, Slot.recWire, Option.some.injEq, reduceCtorEq] at h
  · rename_i a
    exact ⟨.inl a,h⟩
  · rename_i i S u
    fin_cases q
    · exact ⟨.inr ⟨i,S,u⟩,Option.some.inj h⟩
    · exact ⟨.inr ⟨i,S,(P.catK1 i S).B u⟩,Option.some.inj h⟩
  · rename_i i S u v p
    fin_cases q
    · exact ⟨.inr ⟨i,S,u⟩,Option.some.inj h⟩
    · exact ⟨.inr ⟨i,S,v⟩,Option.some.inj h⟩
    · cases (show (none : Option (PairWire P)) = some w from h)

private theorem sum_recordTarget (P : PairData) (f : Lit P) (q : Fin f.t) (d : ℕ) :
    (∑ b : P.RecT, if (f.slots q).recWire = some (P.recTWire b) then d else 0) =
      if (f.slots q).recWire.isSome then d else 0 := by
  cases eq : (f.slots q).recWire with
  | none => simp
  | some w =>
    obtain ⟨b,rfl⟩ := recordTarget f q w eq
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ ne
      rw [ite_eq_right (fun same => ne (P.recTWire_injective (Option.some.inj same).symm))]
    · simp

private def eligibleSlots {k : ℕ} (nr : ℕ) (S : CatalystSplitting.Subsets (k+2)) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter fun q => q.succ.succ ∈ S.val ∧ q.val < nr).card

private def writeWeight (k nr : ℕ) : ℕ :=
  letI : Fintype (CatalystSplitting.Subsets (k+2)) := Subtype.fintype Finset.Nonempty
  3 * ∑ S : CatalystSplitting.Subsets (k+2),
    (Popout.switchEdges (Kernels.inner_hk k) S).card * eligibleSlots nr S

private def recordArity {P : PairData} : Lit P → ℕ
  | .erase _ => 1
  | .pair .. | .edge .. => 2
  | _ => 0

private theorem slot_record_iff {P : PairData} (f : Lit P) (q : Fin f.t) :
    (f.slots q).recWire.isSome = true ↔ q.val < recordArity f := by
  cases f <;> fin_cases q <;> norm_num [Lit.slots,Slot.recWire,recordArity]

private theorem writeWork_size (P : PairData) :
    Fintype.card P.WriteWork =
      ∑ x : P.InnerIdx, writeWeight (P.tOf x) (recordArity (P.litOf x)) := by
  refine (nativeCubicWidth _ (writeCubicLength P)).trans ?_
  classical
  simp only [CoherentWrite.polynomial, CoherentWrite.controls, Bank.sum,
    List.length_flatten, List.map_map, Finset.sum_map_toList, Function.comp_apply,
    CoherentWrite.row, List.length_map, PairData.uFRows, PairData.ΦIn]
  simp only [List.map_map,dqR,edgePoly,quadPoly,List.length_map,Finset.length_toList]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have rows : (∑ z : P.SlotIdx, ∑ b : P.RecT, if z.2.2.succ.succ ∈ z.2.1.val ∧
          ((P.litOf z.1).slots z.2.2).recWire = some (P.recTWire b) then
            (dqEdges (P.catIn z.1 z.2.1)).card else 0) =
      ∑ z : P.SlotIdx, if z.2.2.succ.succ ∈ z.2.1.val ∧ z.2.2.val < recordArity (P.litOf z.1) then
        (dqEdges (P.catIn z.1 z.2.1)).card else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : z.2.2.succ.succ ∈ z.2.1.val
    · simpa only [h,true_and,slot_record_iff] using
        sum_recordTarget P (P.litOf z.1) z.2.2 (dqEdges (P.catIn z.1 z.2.1)).card
    · simp [h]
  rw [rows,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold writeWeight
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr (Finset.ext fun a => by simp only [Finset.mem_univ]) ?_
  intro S _
  rw [eligibleSlots,Finset.card_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [PairData.catIn,dqEdges_catReg]
  split <;> simp

private def writeWeightQuery (factor : Query) : Query :=
  let tag := firstAt factor
  chooseQuery (eqQuery tag (smallQuery 1)) (smallQuery (writeWeight 1 1))
    (chooseQuery (eqQuery tag (smallQuery 3)) (smallQuery (writeWeight 2 2))
      (chooseQuery (eqQuery tag (smallQuery 4)) (smallQuery (writeWeight 3 2)) (smallQuery 0)))

private theorem writeWeight_zero (k : ℕ) : writeWeight k 0 = 0 := by
  simp [writeWeight,eligibleSlots]

private theorem writeWeightQuery_eval {P : PairData} (f : Lit P) (name : P.Y → ℕ)
    (factor : Query) (t : Input) (i : ℕ) (key : factor.eval t i = factorName name f) :
    (writeWeightQuery factor).eval t i = writeWeight f.t (recordArity f) := by
  have counter (k : ℕ) : (eqQuery (firstAt factor) (smallQuery k)).eval t i ≤ 1 := by
    rw [eqQuery_eval]
    exact Bool.toNat_le _
  unfold writeWeightQuery
  rw [chooseQuery_eval _ _ _ _ _ (counter 1),chooseQuery_eval _ _ _ _ _ (counter 3),
    chooseQuery_eval _ _ _ _ _ (counter 4)]
  cases f <;> simp [eqQuery_eval,firstAt_eval,key,factorName,smallQuery_eval,Lit.t,recordArity,writeWeight_zero]

/-- Count the actual native write scratch using the factor records from the merge tape. -/
@[no_expose] def writeWidthQuery (bound : ℕ) : Query :=
  mappedInnerCatalystAllocation bound writeWeightQuery

theorem writeWidthQuery_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (bounded : DegreeLE c bound) :
    (writeWidthQuery bound).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).WriteWork := by
  have count := mappedInnerCatalystAllocation_eval bound _ c name inj cuts table hd hro bounded
    (fun P f => writeWeight f.t (recordArity f))
    (fun J f a i key => writeWeightQuery_eval f _ a _ i key)
  refine count.trans (Finset.sum_congr rfl ?_)
  intro j _
  let P := pairData c j
  refine (tally_same _ (inferInstanceAs (Fintype P.InnerIdx)) _).trans ?_
  exact (writeWork_size P).symm


@[no_expose] def ordinaryWriteWidthQuery : Query :=
  queryThrough (writeWidthQuery 4) ordinaryEliminatedRaw

theorem ordinaryWriteWidthQuery_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    ordinaryWriteWidthQuery.eval (Input.ofList (encode p).bits) 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).WriteWork := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  let cuts := emittedEliminatedCuts p
  have tap : raw = mergeTape cuts (encodedBanks c name) := ordinaryEliminatedRaw_output p ordinary
  have ij : Function.Injective name := eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective
  have hd : IsHD c := orderedEliminated_isHD p ordinary
  have hro : NoReadOnly c := orderedEliminated_noReadOnly p
  change (writeWidthQuery 4).eval raw 0 = _
  rw [tap]
  exact writeWidthQuery_eval 4 c name ij cuts (emittedEliminatedCuts_valid p ordinary) hd hro
    (ordinaryEliminated_degree p ordinary)

theorem ordinaryWriteWidthQuery_workspace :
    ∃ C, ∀ n, ordinaryWriteWidthQuery.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryWriteWidthQuery.workspaceBits_le⟩



end DepthReduction.Uniform.TerminalMergeReceiver
