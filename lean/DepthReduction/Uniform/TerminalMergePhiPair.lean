module

public import DepthReduction.Uniform.TerminalMergePhiSwap
public import DepthReduction.Uniform.TerminalMergeCombinedPairPermutation

/-! # The full source-emitted substituted shift on a pair wire -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver
  TerminalMergeRecords TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

open scoped Classical

def phiPairSlot (degree bound : ℕ) (pair target : Query) : Transducer :=
  let d := (nativeOuterCount degree bound pair).outputDegree
  let q := nativePairFields degree bound pair
  let k := degree+d
  indexedVariableChoice k (nativeOuterGuard k bound q.1 q.2.1 q.2.2.1 q.2.2.2)
    (phiSwapEmitter k bound q.1 q.2.1 q.2.2.1 q.2.2.2 (.reindex target (packedRequest degree d)))
    (indexedUnaryValue k (smallQuery 0))

def phiPairEmitter (degree bound : ℕ) (pair target : Query) : Transducer :=
  phiFlatten degree (nativeOuterCount degree bound pair) (phiPairSlot degree bound pair target)

def phiPairRows (c : ActiveChain) (J : Fin (nPairs c)) (w : (pairData c J).Res) : Poly (Sym c) :=
  (Finset.univ : Finset (pairData c J).TauIdx).toList.flatMap (phiSwapRows c J w)

set_option maxHeartbeats 900000 in
theorem phiPairEmitter_output (degree bound : ℕ) (pair target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (w : (pairData c J).Res)
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (right : ∀ a : (pairData c J).T2, (pairData c J).k2 a ≤ bound)
    (jVal : pair.eval t r = J.val)
    (wVal : target.eval t r = factorPairName (fun a : c.Register => name a.val) ⟨J,w⟩) :
    ∃ rows : Poly (Sym c), rows.Perm (phiPairRows c J w) ∧
      indexedOutput degree (phiPairEmitter degree bound pair target) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let P := pairData c J
  let count := nativeOuterCount degree bound pair
  let d := count.outputDegree
  let k := degree+d
  let n := P.D2.length*((2^bound)^2)
  let q := nativePairFields degree bound pair
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  let emit := phiPairSlot degree bound pair target
  let sol := fun i => ((outerFromSlot P bound i).map (phiSwapRows c J w)).getD []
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
    obtain ⟨req,_⟩ := packedSplit_eval degree d t r i.val room fit
    obtain ⟨hJ,hm,hS,hτ⟩ := nativePairFields_eval degree bound pair t r i.val room fit
    have jCode : q.1.eval t b = J.val := hJ.trans jVal
    have guard := nativeOuterGuard_eval k bound q.1 q.2.1 q.2.2.1 q.2.2.2
      c name cuts hd hro J right t b raw idx jCode
    have tested : (nativeOuterGuard k bound q.1 q.2.1 q.2.2.1 q.2.2.2).eval t b =
        (outerFromSlot P bound i.val).isSome.toNat := by
      rw [guard,hm,hS,hτ]
      rfl
    change ∃ rows : Poly (Sym c), rows.Perm (sol i.val) ∧
      indexedOutput k (indexedVariableChoice k (nativeOuterGuard k bound q.1 q.2.1 q.2.2.1 q.2.2.2)
        (phiSwapEmitter k bound q.1 q.2.1 q.2.2.1 q.2.2.2 (.reindex target (packedRequest degree d)))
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
      have targetCode : (Query.reindex target (packedRequest degree d)).eval t b =
          factorPairName (fun a : c.Register => name a.val) ⟨J,w⟩ := by
        change target.eval t ((packedRequest degree d).eval t b) = _
        rw [req,wVal]
      exact phiSwapEmitter_output k bound q.1 q.2.1 q.2.2.1 q.2.2.2 _ c name inj cuts table hd hro
        J z.1 z.2.1 z.2.2 w t b raw idx (right z.1) left jCode (hm.trans im.symm)
        (hS.trans iS.symm) (hτ.trans iτ.symm) targetCode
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
        ((List.range n).filterMap (outerFromSlot P bound)).flatMap (phiSwapRows c J w) := by
      rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc,← indices,List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      simp only [Function.comp_apply,sol]
      cases outerFromSlot P bound i.val <;> simp
    rw [first]
    exact (outerSlots_perm P bound right).flatMap (fun z _ => List.Perm.refl (phiSwapRows c J w z))
  · have out := phiFlatten_output degree count emit t r n room size
      (fun i => (blocks i).map (List.map names)) (fun i => (Classical.choose_spec (selected i)).2)
    simpa only [phiPairEmitter,count,emit,rows,List.map_flatMap] using out

set_option maxHeartbeats 950000 in
theorem phiPairRows_perm (c : ActiveChain) (J : Fin (nPairs c)) (w : (pairData c J).Res) :
    (phiPairRows c J w).Perm (rename (ownSym c J) ((pairData c J).Φ w.val)) := by
  let P := pairData c J
  let key := fun (z : P.TauIdx) (i : Fin (P.hPrime z.1 z.2.1).length) =>
    (⟨z.1,z.2.1,z.2.2,i⟩ : P.InnerIdx)
  let inner := (Finset.univ : Finset P.InnerIdx).toList
  have innerPerm := combinedGroupedKeys_perm (Finset.univ : Finset P.TauIdx)
    (fun z => (Finset.univ : Finset (Fin (P.hPrime z.1 z.2.1).length)))
    key (fun h => congrArg P.tauOf h)
    (fun z _ _ h => Fin.ext (congrArg (fun x : P.InnerIdx => x.2.2.2.val) h))
    inner (Finset.nodup_toList _) (by
      rintro ⟨m,S,τ,i⟩
      simp only [inner,Finset.mem_toList,Finset.mem_univ,iff_true]
      exact ⟨⟨m,S,τ⟩,True.intro,i,True.intro,rfl⟩)
  let slot := fun (x : P.InnerIdx) (z : CatalystSplitting.Subsets (P.tOf x+2) × Fin (P.tOf x)) =>
    (⟨x,z⟩ : P.SlotIdx)
  let alls := (Finset.univ : Finset P.SlotIdx).toList
  have slotPerm := combinedGroupedKeys_perm (Finset.univ : Finset P.InnerIdx)
    (fun x => (Finset.univ : Finset (CatalystSplitting.Subsets (P.tOf x+2) × Fin (P.tOf x))))
    slot (fun h => congrArg Sigma.fst h)
    (fun _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2) alls (Finset.nodup_toList _) (by
      rintro ⟨x,z⟩
      simp only [alls,Finset.mem_toList,Finset.mem_univ,iff_true]
      exact ⟨x,True.intro,z,True.intro,rfl⟩)
  let row := fun z : P.SlotIdx => phiFamilyRow c J z.1 w z.2.1 z.2.2
  have first : (phiPairRows c J w).Perm (inner.flatMap (phiFactorRows c J w)) := by
    have perm := innerPerm.flatMap (f := phiFactorRows c J w) (g := phiFactorRows c J w) (fun _ _ => .refl _)
    change ((Finset.univ : Finset P.TauIdx).toList.flatMap (fun z =>
      (Finset.univ : Finset (Fin (P.hPrime z.1 z.2.1).length)).toList.flatMap
        (fun i => phiFactorRows c J w (key z i)))).Perm _
    simpa only [List.flatMap_assoc,List.flatMap_map,Function.comp_def] using perm
  have second : (inner.flatMap (phiFactorRows c J w)).Perm (alls.flatMap row) := by
    have perm := slotPerm.flatMap (f := row) (g := row) (fun _ _ => .refl _)
    change (inner.flatMap (fun x => (Finset.univ : Finset _).toList.flatMap (fun z => row (slot x z)))).Perm _
    simpa only [inner,List.flatMap_assoc,List.flatMap_map,Function.comp_def] using perm
  apply first.trans
  apply second.trans
  let live := fun z : P.SlotIdx => z.2.2.succ.succ ∈ z.2.1.val ∧ ((P.litOf z.1).slots z.2.2).recWire = some w.val
  let contrib := fun z : P.SlotIdx => rename (ownSym c J) (dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1))
  have del (l : List P.SlotIdx) : l.flatMap row =
      (l.filter fun z => decide (live z)).flatMap contrib := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have rowEq : row a = if live a then contrib a else [] := rfl
      by_cases yes : live a <;> simp [rowEq,yes,ih]
  rw [del]
  have listFilter : (alls.filter (fun z => decide (live z))).Perm
      ((Finset.univ : Finset P.SlotIdx).filter live).toList := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr
    intro j
    simp
  apply (listFilter.flatMap (f := contrib) (g := contrib) (fun _ _ => .refl _)).trans
  unfold Φ
  simp only [rename,Bank.sum,List.flatten_eq_flatMap,List.flatMap_map,List.map_flatMap,id_eq]
  apply List.Perm.flatMap
  · apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (Finset.nodup_toList _)).mpr
    intro z
    simp [live,P]
  · intro z _
    simpa only [contrib,P,rename] using List.Perm.refl (contrib z)

/-- Exact serialization of the full substituted shift, with its
original occurrence multiplicities, from the raw merge tape. -/
theorem phiPairEmitter_phi (degree bound : ℕ) (pair target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (w : (pairData c J).Res)
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (right : ∀ a : (pairData c J).T2, (pairData c J).k2 a ≤ bound)
    (jVal : pair.eval t r = J.val)
    (wVal : target.eval t r = factorPairName (fun a : c.Register => name a.val) ⟨J,w⟩) :
    ∃ rows : Poly (Sym c), rows.Perm (rename (ownSym c J) ((pairData c J).Φ w.val)) ∧
      indexedOutput degree (phiPairEmitter degree bound pair target) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  obtain ⟨rows,perm,emit⟩ :=
    phiPairEmitter_output degree bound pair target c name inj cuts table hd hro J w t r raw room left right jVal wVal
  exact ⟨rows,perm.trans (phiPairRows_perm c J w),emit⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule
