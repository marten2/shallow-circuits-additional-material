module

public import DepthReduction.Uniform.TerminalMergeCombinedEdgeSwap
public import DepthReduction.Uniform.TerminalMergeCombinedEdgeRows
public import DepthReduction.Uniform.TerminalMergeCombinedPairPermutation

/-! # The complete source-emitted nonlinear edge bank of a pair -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver
  TerminalMergeRecords TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

open scoped Classical

def edgePairSlot (degree bound : ℕ) (pair : Query) : Transducer :=
  let d := (nativeOuterCount degree bound pair).outputDegree
  let q := nativePairFields degree bound pair
  let k := degree+d
  indexedVariableChoice k (nativeOuterGuard k bound q.1 q.2.1 q.2.2.1 q.2.2.2)
    (edgeSwapEmitter k bound q.1 q.2.1 q.2.2.1 q.2.2.2)
    (indexedUnaryValue k (smallQuery 0))

def edgePairEmitter (degree bound : ℕ) (pair : Query) : Transducer :=
  phiFlatten degree (nativeOuterCount degree bound pair) (edgePairSlot degree bound pair)

def edgePairRows (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Sym c) :=
  (Finset.univ : Finset (pairData c J).TauIdx).toList.flatMap (edgeSwapRows c J)

set_option maxHeartbeats 900000 in
theorem edgePairEmitter_output (degree bound : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c))
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (left : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T1), (pairData c K).k1 a ≤ bound)
    (right : ∀ (K : Fin (nPairs c)) (m : (pairData c K).T2), (pairData c K).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) :
    ∃ rows : Poly (Sym c), rows.Perm (edgePairRows c J) ∧
      indexedOutput degree (edgePairEmitter degree bound pair) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let P := pairData c J
  let count := nativeOuterCount degree bound pair
  let d := count.outputDegree
  let k := degree+d
  let n := P.D2.length*((2^bound)^2)
  let q := nativePairFields degree bound pair
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  let emit := edgePairSlot degree bound pair
  let sol := fun i => ((outerFromSlot P bound i).map (edgeSwapRows c J)).getD []
  have size : count.eval t r = n := by
    change (nativeRightBankSize degree pair).eval t r * (smallQuery ((2^bound)^2)).eval t r = _
    rw [nativeRightBankSize_eval _ _ c name cuts hd hro J t r raw room jVal,smallQuery_eval]
  have selected (i : Fin n) :
      ∃ rows : Poly (Sym c), rows.Perm (sol i.val) ∧
        indexedOutput k emit t (addressOf t d r i.val) =
          Input.ofList (putBank (rows.map (List.map names))) := by
    let b := addressOf t d r i.val
    have fit : i.val < (t.length+2)^d := i.isLt.trans (size ▸ count.eval_lt t r)
    have idx : b < (t.length+2)^k := by
      simpa only [b,k,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := degree) (request := r) fit
    obtain ⟨hJ,hm,hS,hτ⟩ := nativePairFields_eval degree bound pair t r i.val room fit
    have jCode : q.1.eval t b = J.val := hJ.trans jVal
    have guard := nativeOuterGuard_eval k bound q.1 q.2.1 q.2.2.1 q.2.2.2
      c name cuts hd hro J (right J) t b raw idx jCode
    have tested : (nativeOuterGuard k bound q.1 q.2.1 q.2.2.1 q.2.2.2).eval t b =
        (outerFromSlot P bound i.val).isSome.toNat := by
      rw [guard,hm,hS,hτ]
      rfl
    change ∃ rows : Poly (Sym c), rows.Perm (sol i.val) ∧
      indexedOutput k (indexedVariableChoice k (nativeOuterGuard k bound q.1 q.2.1 q.2.2.1 q.2.2.2)
        (edgeSwapEmitter k bound q.1 q.2.1 q.2.2.1 q.2.2.2)
        (indexedUnaryValue k (smallQuery 0))) t b = _
    rw [indexedVariableChoice_output _ _ _ _ _ _ idx _ tested]
    cases h : outerFromSlot P bound i.val with
    | none =>
      refine ⟨[],by simp [sol,h],?_⟩
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false,List.map_nil]
      rw [indexedUnaryValue_output _ _ _ _ idx,smallQuery_eval]
      rfl
    | some z =>
      simp only [Option.isSome_some,ite_true,sol,h,Option.map_some,Option.getD_some]
      obtain ⟨im,iS,iτ⟩ := nativeOuterAddress_decode P _ _ _ z h
      exact edgeSwapEmitter_output k bound q.1 q.2.1 q.2.2.1 q.2.2.2 c name inj cuts table hd hro
        J z.1 z.2.1 z.2.2 t b raw idx (right J z.1) left right jCode (hm.trans im.symm)
        (hS.trans iS.symm) (hτ.trans iτ.symm)
  let blocks := fun i => Classical.choose (selected i)
  let rows := (List.finRange n).flatMap blocks
  refine ⟨rows,?_,?_⟩
  · have same := (List.Perm.refl (List.finRange n)).flatMap (fun i _ => (Classical.choose_spec (selected i)).1)
    apply same.trans
    have indices : (List.finRange n).map Fin.val = List.range n := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.val_cast]
    have first : ((List.finRange n).flatMap (fun i => sol i.val)) =
        ((List.range n).filterMap (outerFromSlot P bound)).flatMap (edgeSwapRows c J) := by
      rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc,← indices,List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      simp only [sol]
      cases outerFromSlot P bound i.val <;> simp
    rw [first]
    exact (outerSlots_perm P bound (right J)).flatMap (fun z _ => List.Perm.refl (edgeSwapRows c J z))
  · have out := phiFlatten_output degree count emit t r n room size
      (fun i => (blocks i).map (List.map names)) (fun i => (Classical.choose_spec (selected i)).2)
    simpa only [edgePairEmitter,count,emit,rows,List.map_flatMap] using out


theorem edgePairRows_perm (c : ActiveChain) (J : Fin (nPairs c)) :
    (edgePairRows c J).Perm (edgeInnerPart c J) := by
  let P := pairData c J
  let key := fun (z : P.TauIdx) (i : Fin (P.hPrime z.1 z.2.1).length) =>
    (⟨z.1,z.2.1,z.2.2,i⟩ : P.InnerIdx)
  let inner := (Finset.univ : Finset P.InnerIdx).toList
  have grouped := combinedGroupedKeys_perm (Finset.univ : Finset P.TauIdx)
    (fun z => (Finset.univ : Finset (Fin (P.hPrime z.1 z.2.1).length)))
    key (fun h => congrArg P.tauOf h)
    (fun z _ _ h => Fin.ext (congrArg (fun x : P.InnerIdx => x.2.2.2.val) h))
    inner (Finset.nodup_toList _) (by
      rintro ⟨m,S,τ,i⟩
      simp only [inner,Finset.mem_toList,Finset.mem_univ,iff_true]
      exact ⟨⟨m,S,τ⟩,True.intro,i,True.intro,rfl⟩)
  apply (List.Perm.trans ?_ (edgeFactorRows_perm c J))
  change ((Finset.univ : Finset P.TauIdx).toList.flatMap (fun z =>
    (Finset.univ : Finset (Fin (P.hPrime z.1 z.2.1).length)).toList.flatMap
      (fun i => edgeFactorRows c J (key z i)))).Perm (inner.flatMap (edgeFactorRows c J))
  simpa only [List.flatMap_assoc,List.flatMap_map] using grouped.flatMap_right (edgeFactorRows c J)

theorem edgePairBank_output (degree bound : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (left : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T1), (pairData c K).k1 a ≤ bound)
    (right : ∀ (K : Fin (nPairs c)) (m : (pairData c K).T2), (pairData c K).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) :
    ∃ rows : Poly (Sym c), rows.Perm (edgeInnerPart c J) ∧
      indexedOutput degree (edgePairEmitter degree bound pair) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  obtain ⟨rows,perm,out⟩ := edgePairEmitter_output degree bound pair c name inj cuts table hd hro
    J t r raw room left right jVal
  exact ⟨rows,perm.trans (edgePairRows_perm c J),out⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule
