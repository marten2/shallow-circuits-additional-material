module

public import DepthReduction.Uniform.TerminalMergePrepWriteWholeCorrect
public import DepthReduction.Uniform.TerminalMergeWriteAllocation
public import DepthReduction.Uniform.TerminalOrigins

/-! # Exact scratch slots of the complete emitted coherent write -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData TerminalOrigins TerminalInput TerminalMergeBanks
  TerminalMergeRecords ShorProductCoefficientStream

noncomputable section

private theorem writeInput_length (P : PairData) (b : P.RecT)
    (xs : List P.KinW) (mem : xs ∈ P.uFRows b) : xs.length = 2 := by
  change xs ∈ P.ΦIn (P.recTWire b) at mem
  simp only [PairData.ΦIn,Bank.sum,← List.flatMap_def,List.mem_flatMap] at mem
  obtain ⟨z,_,mem⟩ := mem
  unfold dqR edgePoly quadPoly at mem
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem prepWritePolynomial_cubic (P : PairData) (targets : List P.RecT) (xs : List (P.KinW ⊕ P.RecT))
    (mem : xs ∈ CoherentWrite.polynomial P.uFRows targets) : xs.length = 3 := by
  simp only [CoherentWrite.polynomial,Bank.sum,← List.flatMap_def,List.mem_flatMap] at mem
  obtain ⟨b,_,h⟩ := mem
  obtain ⟨t,tmem,rfl⟩ := List.mem_map.mp h
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,writeInput_length P b t tmem]

theorem actualPrepWriteBank_cubic (c : ActiveChain) (t : List (Pos c))
    (mem : t ∈ actualPrepWriteBank c) : t.length = 3 := by
  obtain ⟨J,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨xs,inBank,rfl⟩ := List.mem_map.mp h
  rw [List.length_map]
  exact prepWritePolynomial_cubic _ _ _ inBank

theorem prepWriteBankSlots_length {A : Type} (bank : Poly A)
    (cubic : ∀ t ∈ bank, t.length = 3) : (bankSlots bank).length = 3*bank.length := by
  induction bank with
  | nil => rfl
  | cons t ts ih =>
    have length3 := cubic t (List.mem_cons_self ..)
    have span : (monomialSlots t).length = 3 := by
      rcases t with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,more⟩⟩⟩⟩
      all_goals try solve | simp at length3
      have size := Fintype.card_congr (monomialNumbering [a,b,c])
      rw [Fintype.card_fin] at size
      rw [← size]
      have exact := AndTree.Triple.width_ofList a b c []
      simp only [List.length_nil,Nat.zero_add,Nat.add_zero] at exact
      change Fintype.card (AndTree.Triple.ofList a b c []).Wires = 3
      omega
    change (monomialSlots t ++ bankSlots ts).length = 3*(ts.length+1)
    rw [List.length_append,span,ih (fun u hu => cubic u (List.mem_cons_of_mem _ hu))]
    omega

/-- Three compiler-native work wires per occurrence, in the order emitted
by the source. It uses the same numbering as the terminal row serializer. -/
def prepWriteWorkNumbering {A : Type} (bank : Poly A)
    (cubic : ∀ t ∈ bank, t.length = 3) : NativeBank.Work bank ≃ Fin (3*bank.length) :=
  (bankNumbering bank).trans (finCongr (prepWriteBankSlots_length bank cubic))

section

local instance (priority := 1200) (k : ℕ) : Fintype (CatalystSplitting.Subsets k) :=
  Subtype.fintype Finset.Nonempty

private def pinnedWriteControls (P : PairData) : List P.RecT :=
  CoherentWrite.controls

private theorem pinnedWriteControls_eq (P : PairData) (f : Fintype P.RecT) :
    pinnedWriteControls P = @CoherentWrite.controls P.RecT f := by
  unfold pinnedWriteControls
  exact congrArg (@CoherentWrite.controls P.RecT) (Subsingleton.elim _ _)

private theorem prepWritePairScratchWidth (P : PairData) :
    Fintype.card P.WriteWork = 3*(CoherentWrite.polynomial P.uFRows (pinnedWriteControls P)).length := by
  let p := CoherentWrite.polynomial P.uFRows (pinnedWriteControls P)
  have work := Fintype.card_congr (prepWriteWorkNumbering p (prepWritePolynomial_cubic P _))
  rw [Fintype.card_fin] at work
  exact work

end

set_option maxHeartbeats 650000 in
theorem prepWriteScratchWidth (c : ActiveChain) (bank : Poly (Pos c))
    (order : bank.Perm (actualPrepWriteBank c)) :
    3*bank.length = ∑ J : Fin (nPairs c), Fintype.card (pairData c J).WriteWork := by
  have total : (actualPrepWriteBank c).length =
      ∑ J : Fin (nPairs c), (rename (prepWriteTargetPosition c J)
        (CoherentWrite.polynomial (pairData c J).uFRows CoherentWrite.controls)).length := by
    rw [actualPrepWriteBank,List.length_flatMap,← List.sum_ofFn,List.ofFn_eq_map]
  rw [order.length_eq,total,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [rename,List.length_map,prepWritePairScratchWidth,
    pinnedWriteControls_eq _ (inferInstanceAs (Fintype (pairData c J).RecT))]

theorem prepWriteRawWidth (bound : ℕ) (c : ActiveChain)
    (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (degree : DegreeLE c bound) (bank : Poly (Pos c)) (order : bank.Perm (actualPrepWriteBank c)) :
    (writeWidthQuery bound).eval (mergeTape cuts (encodedBanks c name)) 0 = 3*bank.length := by
  rw [writeWidthQuery_eval bound c name inj cuts table hd hro degree,prepWriteScratchWidth c bank order]

theorem prepWriteNativeBank_exact (c : ActiveChain) (bank : Poly (Pos c))
    (order : bank.Perm (actualPrepWriteBank c)) (ψ : Ket (Pos c)) :
    run (NativeBank.compile bank) (cleanInput ψ) =
      cleanInput (NativeBank.action (actualPrepWriteBank c) ψ) := by
  rw [NativeBank.compile_exact]
  apply congrArg cleanInput
  funext x
  rw [NativeBank.action,NativeBank.action,eval_eq_of_perm order]

theorem prepWriteNativeBank_depth (c : ActiveChain) (bank : Poly (Pos c))
    (order : bank.Perm (actualPrepWriteBank c)) :
    depth (NativeBank.compile bank) ≤ 11 := by
  have cubic (t : List (Pos c)) (mem : t ∈ bank) : t.length = 3 :=
    actualPrepWriteBank_cubic c t (order.mem_iff.mp mem)
  exact NativeBank.compile_depth_cubic bank (fun t mem => (cubic t mem).le)
    (fun t mem nil => by simpa [nil] using cubic t mem)

end

end DepthReduction.Uniform.TerminalMergeReceiver
