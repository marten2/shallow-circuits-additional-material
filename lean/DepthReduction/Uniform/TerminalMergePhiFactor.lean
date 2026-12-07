module

public import DepthReduction.Uniform.TerminalMergePhiGuard
public import DepthReduction.Uniform.TerminalMergeSecondModulus

/-! # Emit all contributions to a record from one inner factor -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver
  TerminalMergeRecords TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain
  CircuitCode ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

open scoped Classical

def phiFlatten (k : ℕ) (count : Query) (m : Transducer) : Transducer :=
  indexedComp k flattenCountedBanks (indexedVariableBank k count m)

theorem phiFlatten_output (k : ℕ) (count : Query) (m : Transducer)
    (t : Input) (r n : ℕ) (room : r < (t.length+2)^k) (size : count.eval t r = n)
    (rows : Fin n → List (List ℕ))
    (emit : ∀ i : Fin n, indexedOutput (k+count.outputDegree) m t (addressOf t count.outputDegree r i.val) =
      Input.ofList (putBank (rows i))) :
    indexedOutput k (phiFlatten k count m) t r =
      Input.ofList (putBank ((List.finRange n).flatMap rows)) := by
  unfold phiFlatten
  rw [indexedComp_output _ _ _ _ _ room]
  have format : indexedOutput k (indexedVariableBank k count m) t r = nestedNameTape ((List.finRange n).map rows) := by
    rw [indexedVariableBank_output _ _ _ _ _ room,size]
    change Input.ofList (putNat n ++ (List.range n).flatMap _) =
      Input.ofList (putList putBank ((List.finRange n).map rows))
    simp only [putList,List.length_map,List.length_finRange,List.flatMap_map,Function.comp_def]
    apply congrArg (fun bytes => Input.ofList (putNat n ++ bytes))
    have indices : (List.finRange n).map Fin.val = List.range n := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.val_cast]
    rw [← indices]
    simp only [List.flatMap_map,Function.comp_def]
    exact List.flatMap_congr (fun i _ => by rw [emit i,Input.toList_ofList])
  rw [format,flattenCountedBanks_output,List.flatten_eq_flatMap,List.flatMap_map]
  rfl

/-- There are exactly as many requested records as nonempty subset
masks times literal slots. Skip mask zero by adding one to the
quotient. -/
def phiFactorCount (factor : Query) : Query :=
  .arithAt .mul (.arithAt .sub (innerModulusQuery factor) (smallQuery 1)) (factorArityQuery factor)

def phiFactorRecord (bound k : ℕ) (f : InnerBaseFields) (target : Query) : Transducer :=
  let d := (phiFactorCount f.factor).outputDegree
  let request := fun q => Query.reindex q (packedRequest k d)
  let slot := packedOffset k d
  let arity := factorArityQuery (request f.factor)
  let mask := Query.arithAt .add (Query.arithAt .div slot arity) (smallQuery 1)
  let g : InnerBaseFields :=
    ⟨request f.pair,request f.monomial,request f.outerSubset,request f.swap,request f.factor,
      mask,innerModulusQuery (request f.factor),smallQuery 0⟩
  phiRecordEmitter bound (k+d) g (.arithAt .mod slot arity) (request target)

def phiFactorEmitter (bound k : ℕ) (f : InnerBaseFields) (target : Query) : Transducer :=
  phiFlatten k (phiFactorCount f.factor) (phiFactorRecord bound k f target)

def phiFamilyRow (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (w : (pairData c J).Res)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2)) (p : Fin ((pairData c J).tOf x)) :
    Poly (Sym c) :=
  let P := pairData c J
  if p.succ.succ ∈ S.val ∧ ((P.litOf x).slots p).recWire = some w.val then
    rename (ownSym c J) (dqR (P.catIn x S) (P.kinCoord x S)) else []

private def phiFamilyKey {k a : ℕ} (pos : 0 < a) (j : Fin ((2^k-1)*a)) :
    CatalystSplitting.Subsets k × Fin a :=
  let mask := j.val/a+1
  have fit : mask < 2^k := by
    have h := (Nat.div_lt_iff_lt_mul pos).mpr j.isLt
    have power := Nat.two_pow_pos k
    dsimp only [mask]
    omega
  (subsetFromName k mask (Nat.succ_pos _) fit,⟨j.val%a,Nat.mod_lt _ pos⟩)

private theorem phiFamilyKey_mask {k a : ℕ} (pos : 0 < a) (j : Fin ((2^k-1)*a)) :
    subsetName (phiFamilyKey pos j).1 = j.val/a+1 := by
  simp only [phiFamilyKey,subsetFromName_spec]

private theorem phiFamilyKeys_perm {k a : ℕ} (pos : 0 < a) :
    ((List.finRange ((2^k-1)*a)).map (phiFamilyKey pos)).Perm
      (Finset.univ : Finset (CatalystSplitting.Subsets k × Fin a)).toList := by
  have nodup : ((List.finRange ((2^k-1)*a)).map (phiFamilyKey pos)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
    intro i _ j _ eq
    have l := congrArg (subsetName ∘ Prod.fst) eq
    have r := congrArg (fun z => z.2.val) eq
    simp only [phiFamilyKey,Function.comp_apply,subsetFromName_spec] at l r
    apply Fin.ext
    rw [← Nat.div_add_mod i.val a,← Nat.div_add_mod j.val a,show i.val/a = j.val/a by omega,r]
  apply (List.perm_ext_iff_of_nodup nodup (Finset.nodup_toList _)).mpr
  rintro ⟨S,p⟩
  simp only [Finset.mem_toList,Finset.mem_univ,List.mem_map,List.mem_finRange,true_and,iff_true]
  have sm := subsetName_positive S
  have sn := subsetName_lt S
  let i := (subsetName S-1)*a+p.val
  have h : i < (2^k-1)*a := by
    calc
      i < (subsetName S-1)*a+a := Nat.add_lt_add_left p.isLt _
      _ = subsetName S*a := by
        rw [← Nat.succ_mul,show (subsetName S-1).succ = subsetName S by omega]
      _ ≤ (2^k-1)*a := Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨i,h⟩,?_⟩
  apply Prod.ext
  · apply subsetName_injective
    rw [phiFamilyKey_mask]
    change i/a+1 = subsetName S
    have q : i/a = subsetName S-1 := by
      dsimp only [i]
      rw [Nat.mul_comm (subsetName S-1) a,Nat.mul_add_div pos,Nat.div_eq_of_lt p.isLt,Nat.add_zero]
    omega
  · apply Fin.ext
    change i%a = p.val
    dsimp only [i]
    rw [Nat.mul_comm (subsetName S-1) a,Nat.mul_add_mod,Nat.mod_eq_of_lt p.isLt]

set_option maxHeartbeats 800000 in
theorem phiFactorEmitter_output (bound k : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) (w : (pairData c J).Res)
    (f : InnerBaseFields) (target : Query) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^k)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : f.pair.eval t r = J.val) (mVal : f.monomial.eval t r = x.1.val.val)
    (sVal : f.outerSubset.eval t r = subsetName x.2.1) (tVal : f.swap.eval t r = x.2.2.1.val.val)
    (rVal : f.factor.eval t r = factorName (fun a : ActiveY c J => name a.val.val) ((pairData c J).litOf x))
    (wVal : target.eval t r = factorPairName (fun a : c.Register => name a.val) ⟨J,w⟩) :
    ∃ rows : Poly (Sym c),
      rows.Perm ((Finset.univ : Finset (CatalystSplitting.Subsets ((pairData c J).tOf x+2) ×
        Fin ((pairData c J).tOf x))).toList.flatMap (fun z => phiFamilyRow c J x w z.1 z.2)) ∧
      indexedOutput k (phiFactorEmitter bound k f target) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let P := pairData c J
  let a := P.tOf x
  let n := (2^(a+2)-1)*a
  let g := phiFactorCount f.factor
  let d := g.outputDegree
  let names := factorSymbolicName (fun v : c.Register => name v.val)
  let word := fun v : ActiveY c J => name v.val.val
  have pos : 0 < a := by
    change 0 < (P.litOf x).t
    cases P.litOf x <;> simp [Lit.t]
  have size : g.eval t r = n := by
    change ((innerModulusQuery f.factor).eval t r - (smallQuery 1).eval t r) *
      (factorArityQuery f.factor).eval t r = n
    rw [innerModulusQuery_eval word f.factor t r (P.litOf x) rVal,
      factorArityQuery_eval word f.factor t r (P.litOf x) rVal,smallQuery_eval]
    rfl
  have selected (i : Fin n) :
      ∃ rows : Poly (Sym c), rows.Perm (phiFamilyRow c J x w (phiFamilyKey pos i).1 (phiFamilyKey pos i).2) ∧
      indexedOutput (k+d) (phiFactorRecord bound k f target) t (addressOf t d r i.val) =
        Input.ofList (putBank (rows.map (List.map names))) := by
    let b := addressOf t d r i.val
    have fit : i.val < (t.length+2)^d := i.isLt.trans (size ▸ g.eval_lt t r)
    obtain ⟨req,off⟩ := packedSplit_eval k d t r i.val room fit
    have idx : b < (t.length+2)^(k+d) := by
      simpa only [b,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := k) (request := r) fit
    let lift := fun q => Query.reindex q (packedRequest k d)
    have pull (q : Query) : (lift q).eval t b = q.eval t r := by simp only [lift,Query.eval,b,req]
    let arity := factorArityQuery (lift f.factor)
    have factorVal : (lift f.factor).eval t b = factorName word (P.litOf x) := (pull _).trans rVal
    have arityVal : arity.eval t b = a := factorArityQuery_eval word _ _ _ _ factorVal
    let offset := packedOffset k d
    let mask := Query.arithAt .add (Query.arithAt .div offset arity) (smallQuery 1)
    let fields : InnerBaseFields := ⟨lift f.pair,lift f.monomial,lift f.outerSubset,lift f.swap,
      lift f.factor,mask,innerModulusQuery (lift f.factor),smallQuery 0⟩
    change ∃ rows : Poly (Sym c), rows.Perm (phiFamilyRow c J x w _ _) ∧
      indexedOutput (k+d) (phiRecordEmitter bound (k+d) fields (Query.arithAt .mod offset arity) (lift target)) t b =
        Input.ofList (putBank (rows.map (List.map names)))
    exact phiRecordEmitter_output bound (k+d) c name inj cuts table hd hro J x (phiFamilyKey pos i).1
      (phiFamilyKey pos i).2 w fields _ _ t b raw idx left ((pull _).trans jVal) ((pull _).trans mVal)
      ((pull _).trans sVal) ((pull _).trans tVal) factorVal
      (by
        change (offset.eval t b / arity.eval t b + (smallQuery 1).eval t b) =
          subsetName (phiFamilyKey pos i).1
        rw [show offset.eval t b = i.val from off,arityVal,smallQuery_eval]
        exact (phiFamilyKey_mask pos i).symm)
      (by change offset.eval t b % arity.eval t b = i.val%a; rw [show offset.eval t b = i.val from off,arityVal])
      (innerModulusQuery_eval word _ _ _ _ factorVal)
      ((pull _).trans wVal)
  let blocks := fun i => Classical.choose (selected i)
  let rows := (List.finRange n).flatMap blocks
  refine ⟨rows,?_,?_⟩
  · have same := (List.Perm.refl (List.finRange n)).flatMap (fun i _ => (Classical.choose_spec (selected i)).1)
    apply same.trans
    have h := (phiFamilyKeys_perm pos).flatMap
      (f := fun z => phiFamilyRow c J x w z.1 z.2) (g := fun z => phiFamilyRow c J x w z.1 z.2)
      (fun _ _ => List.Perm.refl _)
    simpa only [List.flatMap_map,Function.comp_def] using h
  · have out := phiFlatten_output k g (phiFactorRecord bound k f target) t r n room size
      (fun i => (blocks i).map (List.map names)) (fun i => (Classical.choose_spec (selected i)).2)
    simpa only [phiFactorEmitter,g,rows,List.map_flatMap] using out

end

end DepthReduction.Uniform.TerminalMergeSchedule
