module

public import DepthReduction.Uniform.TerminalMergeCombinedEdgeM2
public import DepthReduction.Uniform.TerminalMergeCombinedOccurrence

/-! # Emit and identify the complete nonlinear label bank -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  ShorProductCoefficientStream ShorWideStream

noncomputable section

open scoped Classical

def labelM2Count (bound k : ℕ) (pair : Query) : Query :=
  .arithAt .mul (.arithAt .mul (.arithAt .mul
    (secondBankSizeQuery k pair) (slotModulus bound))
    (smallQuery (bound+1))) (slotModulus bound)

@[no_expose] def labelM2Tape (bound k : ℕ) (pair target : Query) (source : Option Query) : Transducer :=
  let n := labelM2Count bound k pair
  let d := n.outputDegree
  let req := packedRequest k d
  let atReq := fun q : Query => Query.reindex q req
  indexedComp k flattenCountedBanks (indexedVariableBank k n
    (labelM2SlotTape bound (k+d) (atReq pair) (packedOffset k d) (atReq target) (source.map atReq)))

def labelM2Raw (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) (ctx : LabelCtx) (bound : ℕ) :
    Poly (Sym c) :=
  (List.range ((pairData c J).D2.length*2^bound*(bound+1)*2^bound)).flatMap fun slot =>
    ((decodeSecondDescriptor (pairData c J) bound slot).map (labelM2DescriptorRow c J a ctx)).getD []

private theorem labelFinRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_map,List.getElem_range,List.getElem_finRange,Fin.val_cast]

private theorem labelContext_reindex (source : Option Query) (ctx : LabelCtx) (req : Query)
    (t : Input) (i j : ℕ) (val : req.eval t i = j) (validCtx : labelContextMatch source ctx t j) :
    labelContextMatch (source.map (fun q => .reindex q req)) ctx t i := by
  cases source with
  | none =>
    cases ctx with
    | mono _ => exact False.elim validCtx
    | write => trivial
  | some q =>
    cases ctx with
    | write => exact False.elim validCtx
    | mono m =>
      change q.eval t (req.eval t i) = monoName m
      rw [val]
      exact validCtx

set_option maxHeartbeats 850000 in
theorem labelM2Tape_raw_output (bound k : ℕ) (pair target : Query) (source : Option Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (a : ActiveY c J) (ctx : LabelCtx) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fit : r < (t.length+2)^k)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (aVal : target.eval t r = name a.val.val)
    (ctxVal : labelContextMatch source ctx t r) :
    ∃ rows : Poly (Sym c), rows.Perm (labelM2Raw c J a ctx bound) ∧
      indexedOutput k (labelM2Tape bound k pair target source) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let count := labelM2Count bound k pair
  let d := count.outputDegree
  let n := (pairData c J).D2.length*2^bound*(bound+1)*2^bound
  let req := packedRequest k d
  let atReq := fun q : Query => Query.reindex q req
  let emit := labelM2SlotTape bound (k+d) (atReq pair) (packedOffset k d) (atReq target) (source.map atReq)
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  have size : count.eval t r = n := by
    have bank := secondBankSizeQuery_eval k pair c name cuts hd hro J t r raw fit jVal
    simp only [count,labelM2Count,Query.eval,Arith.eval,bank,slotModulus_eval,smallQuery_eval,n]
  have selected (i : Fin n) : ∃ rows : Poly (Sym c),
      rows.Perm (((decodeSecondDescriptor (pairData c J) bound i.val).map (labelM2DescriptorRow c J a ctx)).getD []) ∧
      indexedOutput (k+d) emit t (addressOf t d r i.val) = Input.ofList (putBank (rows.map (List.map names))) := by
    have room : i.val < (t.length+2)^d := i.isLt.trans (size ▸ count.eval_lt t r)
    let idx := addressOf t d r i.val
    have addr : idx < (t.length+2)^(k+d) := by
      simpa only [idx,addressOf,Query.requestAddress,Nat.mod_eq_of_lt fit] using
        Query.requestAddress_lt (degree := k) (request := r) room
    obtain ⟨reqVal,sVal⟩ := packedSplit_eval k d t r i.val fit room
    have ctxAt := labelContext_reindex source ctx req t idx r reqVal ctxVal
    let x := i.val/2^bound
    let y := x/(bound+1)
    have slotVal : (packedOffset k d).eval t idx = slotIndex bound (y/2^bound) (y%2^bound)
        (x%(bound+1)) (i.val%2^bound) := by
      rw [sVal]
      exact (slotIndex_decode bound i.val).symm
    exact labelM2SlotTape_output bound (k+d) (atReq pair) (packedOffset k d) (atReq target)
      (source.map atReq) c name inj cuts table hd hro J a ctx t idx
      (y/2^bound) (y%2^bound) (x%(bound+1)) (i.val%2^bound) raw addr leftArity
      ((congrArg (pair.eval t) reqVal).trans jVal) slotVal ((congrArg (target.eval t) reqVal).trans aVal)
      ctxAt (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  let record (i : Fin n) := Classical.choose (selected i)
  let rows := (List.finRange n).map record
  have writer : rows.flatten.Perm (labelM2Raw c J a ctx bound) := by
    change ((List.finRange n).flatMap record).Perm ((List.range n).flatMap _)
    rw [← labelFinRange n,List.flatMap_map]
    exact (List.Perm.refl (List.finRange n)).flatMap (fun i _ => (Classical.choose_spec (selected i)).1)
  have tape : indexedOutput k (indexedVariableBank k count emit) t r =
      nestedNameTape (rows.map (List.map (List.map names))) := by
    rw [indexedVariableBank_output _ _ _ _ _ fit,size]
    change Input.ofList (CircuitCode.putNat n ++ (List.range n).flatMap _) =
      Input.ofList (CircuitCode.putList putBank (rows.map (List.map (List.map names))))
    simp only [CircuitCode.putList,List.length_map,List.length_finRange,rows,List.map_map,Function.comp_def]
    apply congrArg (fun bits => Input.ofList (CircuitCode.putNat n ++ bits))
    rw [← labelFinRange n]
    simp only [List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    rw [(Classical.choose_spec (selected i)).2,Input.toList_ofList]
  refine ⟨rows.flatten,writer,?_⟩
  rw [labelM2Tape,indexedComp_output _ _ _ _ _ fit,tape,flattenCountedBanks_output]
  simp only [List.flatten_eq_flatMap,List.flatMap_map,List.map_flatMap,id_eq,names]

theorem labelM2Raw_perm_chart (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) (ctx : LabelCtx)
    (bound : ℕ) :
    (labelM2Raw c J a ctx bound).Perm
      ((secondDescriptorChart (pairData c J) bound).flatMap (labelM2DescriptorRow c J a ctx)) := by
  have h := (secondDescriptors_perm c J bound).flatMap
    (f := labelM2DescriptorRow c J a ctx) (g := labelM2DescriptorRow c J a ctx) (fun _ _ => .refl _)
  apply (List.Perm.of_eq ?_).trans h
  unfold labelM2Raw
  rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  cases decodeSecondDescriptor (pairData c J) bound i <;> simp

private def labelOccurrenceLive (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J)
    (x : Σ m : (pairData c J).T2, CatalystSplitting.Subsets ((pairData c J).k2 m) × Fin ((pairData c J).k2 m)) :
    Prop :=
  x.2.2 ∈ x.2.1.val ∧ (pairData c J).wire2 x.1 x.2.2 = a

set_option maxHeartbeats 520000 in
private theorem labelM2Chart_perm (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) (ctx : LabelCtx)
    (bound : ℕ) (arity : ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound) :
    ((secondDescriptorChart (pairData c J) bound).flatMap (labelM2DescriptorRow c J a ctx)).Perm
      (m2AtR c J (ctxRecv c J a.val ctx) a) := by
  classical
  let P := pairData c J
  let Pick := Σ m : P.T2, CatalystSplitting.Subsets (P.k2 m) × Fin (P.k2 m)
  let heads := (Finset.univ : Finset Pick).filter (fun x => x.2.2 ∈ x.2.1.val ∧ P.wire2 x.1 x.2.2 = a)
  let tails := fun x : Pick => (Finset.univ : Finset (ZMod (2^P.k2 x.1))).filter
    (fun u => Popout.oddBit (P.k2_pos x.1) u = false)
  let key := fun (x : Pick) (u : ZMod (2^P.k2 x.1)) => (⟨x.1,x.2.1,x.2.2,u⟩ : SecondDescriptor P)
  let headOf := fun x : SecondDescriptor P => (⟨x.1,x.2.1,x.2.2.1⟩ : Pick)
  let active := fun x : SecondDescriptor P => labelOccurrenceLive c J a (headOf x)
  let filtered := (secondDescriptorChart P bound).filter (fun x => decide (active x))
  let row := fun x : SecondDescriptor P => secondPieceAt c J (ctxRecv c J a.val ctx x.1) x.1 x.2.1 x.2.2.2
  have covers (y : SecondDescriptor P) : (∃ h ∈ heads, ∃ u ∈ tails h, key h u = y) ↔ y ∈ filtered := by
    rcases y with ⟨m,S,p,u⟩
    simp only [filtered,secondDescriptorChart,List.mem_filter,Finset.mem_toList,Finset.mem_filter,
      Finset.mem_univ,true_and,decide_eq_true_eq]
    constructor
    · rintro ⟨h,hh,v,hv,eq⟩
      have ⟨_,even⟩ := Finset.mem_filter.mp hv
      have prop := (Finset.mem_filter.mp hh).2
      have valid : secondDescriptorAdmitted bound (key h v) := ⟨arity h.1,even⟩
      exact ⟨eq ▸ valid,eq ▸ (show active (key h v) from prop)⟩
    · rintro ⟨valid,live⟩
      exact ⟨⟨m,S,p⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,live⟩,u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid.2⟩,rfl⟩
  have grouped := combinedGroupedKeys_perm heads tails key (fun h => congrArg headOf h)
    (fun x u v h => by
      change (⟨x.1,x.2.1,x.2.2,u⟩ : SecondDescriptor P) = ⟨x.1,x.2.1,x.2.2,v⟩ at h
      exact congrArg (fun z => z.2.2) (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    filtered ((Finset.nodup_toList _).filter _) covers
  have useOnly (ls : List (SecondDescriptor P)) :
      ls.flatMap (labelM2DescriptorRow c J a ctx) =
        (ls.filter (fun x => decide (active x))).flatMap row := by
    induction ls with
    | nil => rfl
    | cons x ls ih =>
      by_cases good : active x
      · have rowEq : labelM2DescriptorRow c J a ctx x = row x := by
          exact ite_eq_left good
        simp only [List.flatMap_cons,ih,List.filter_cons,decide_eq_true good,ite_true,rowEq]
      · have rowEq : labelM2DescriptorRow c J a ctx x = [] := by
          exact ite_eq_right good
        simp only [List.flatMap_cons,ih,List.filter_cons,decide_eq_false good,Bool.false_eq_true,ite_false,rowEq,
          List.nil_append]
  rw [useOnly]
  apply (grouped.symm.flatMap (fun x _ => List.Perm.refl (row x))).trans
  simp only [List.flatMap_assoc,List.flatMap_map]
  unfold m2AtR
  simp only [Bank.sum,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
  have headsPerm (other : Finset Pick)
      (hm : ∀ x : Pick, x ∈ other ↔ labelOccurrenceLive c J a x) :
      heads.toList.Perm other.toList := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (Finset.nodup_toList _)).mpr
    intro x
    simp only [Finset.mem_toList,hm,heads,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  refine (headsPerm _ (by intro x; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; rfl)).flatMap ?_
  intro x _
  unfold m2R
  simp only [Bank.sum,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
  have tailsPerm (other : List (ZMod (2^P.k2 x.1))) (nd : other.Nodup)
      (hm : ∀ u : ZMod (2^P.k2 x.1), u ∈ other ↔ Popout.oddBit (P.k2_pos x.1) u = false) :
      (tails x).toList.Perm other := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) nd).mpr
    intro u
    simp only [Finset.mem_toList,hm,tails,Finset.mem_filter,Finset.mem_univ,true_and]
  refine (tailsPerm _ (Finset.nodup_toList _) (by
    intro u
    simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and])).flatMap ?_
  intro u _
  dsimp only [row,key,secondPieceAt]
  apply labelProduct_perm <;> apply List.Perm.append <;>
    first
    | apply List.Perm.append
      · exact List.Perm.refl _
      · exact outerShiftTerms_perm _ c J x.1 x.2.1 _
    | exact outerShiftTerms_perm _ c J x.1 x.2.1 _

theorem labelM2Tape_output (bound k : ℕ) (pair target : Query) (source : Option Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (a : ActiveY c J) (ctx : LabelCtx) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fit : r < (t.length+2)^k)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (rightArity : ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (aVal : target.eval t r = name a.val.val)
    (ctxVal : labelContextMatch source ctx t r) :
    ∃ rows : Poly (Sym c), rows.Perm (m2AtR c J (ctxRecv c J a.val ctx) a) ∧
      indexedOutput k (labelM2Tape bound k pair target source) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  obtain ⟨rows,perm,out⟩ := labelM2Tape_raw_output bound k pair target source c name inj cuts table hd hro J a ctx
    t r raw fit leftArity jVal aVal ctxVal
  exact ⟨rows,(perm.trans (labelM2Raw_perm_chart c J a ctx bound)).trans (labelM2Chart_perm c J a ctx bound rightArity),out⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule
