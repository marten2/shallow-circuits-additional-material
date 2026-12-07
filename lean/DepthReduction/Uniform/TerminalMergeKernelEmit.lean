module

public import DepthReduction.Uniform.TerminalMergeSubstitutedKernel

/-! # Emit each product in the substituted κ₁ kernel -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver TerminalMergeRecords
  TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

open scoped Classical

def kernelEdgeEmitter (degree bound : ℕ) (pair mono mask modulus : Query) : Transducer :=
  let d := modulus.outputDegree
  let k := degree+d
  let lift := fun q => Query.reindex q (packedRequest degree d)
  let j := packedOffset degree d
  let u := Query.arithAt .mul (smallQuery 2) (.arithAt .div j (smallQuery 2))
  let arm := Query.arithAt .mod j (smallQuery 2)
  let n := lift modulus
  let card := maskCardQuery bound (lift mask)
  let v := chooseQuery arm (abaEndpointQuery n card u) (bEndpointQuery n u)
  let wire := kernelWireEmitter k bound (lift pair) (lift mono) (lift mask)
  indexedVariableChoice k (switchActiveQuery n card u) (indexedBankProduct k (wire u) (wire v))
    (indexedUnaryValue k (smallQuery 0))

def kernelEmitter (degree bound : ℕ) (pair mono mask modulus : Query) : Transducer :=
  phiFlatten degree modulus (kernelEdgeEmitter degree bound pair mono mask modulus)

set_option maxHeartbeats 1100000 in
theorem kernelEmitter_output (degree bound : ℕ) (pair mono mask modulus : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (right : ∀ a : (pairData c J).T2, (pairData c J).k2 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : mask.eval t r = subsetName S) (nVal : modulus.eval t r = 2^((pairData c J).k1 m)) :
    ∃ rows : Poly (Sym c), rows.Perm (rename (ownSym c J) ((pairData c J).G m S)) ∧
      indexedOutput degree (kernelEmitter degree bound pair mono mask modulus) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let P := pairData c J
  let W := P.k1 m
  let h := P.k1_pos m
  let n := 2^W
  let d := modulus.outputDegree
  let k := degree+d
  let emit := kernelEdgeEmitter degree bound pair mono mask modulus
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  let key := phiEdgeKey h S
  let row := kernelEdgeRows c J m S ∘ innerEdgeOf h S
  let spec := fun j => ((key j).map row).getD []
  have selected (i : Fin n) :
      ∃ rows : Poly (Sym c), rows.Perm (spec i.val) ∧
        indexedOutput k emit t (addressOf t d r i.val) =
          Input.ofList (putBank (rows.map (List.map names))) := by
    let b := addressOf t d r i.val
    have cap : n < (t.length+2)^d := by rw [show n = modulus.eval t r from nVal.symm]; exact modulus.eval_lt t r
    have fit := i.isLt.trans cap
    obtain ⟨req,off⟩ := packedSplit_eval degree d t r i.val room fit
    have idx : b < (t.length+2)^k := by
      simpa only [b,k,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := degree) (request := r) fit
    let lift := fun q => Query.reindex q (packedRequest degree d)
    have replay (q : Query) : (lift q).eval t b = q.eval t r := by simp only [lift,Query.eval,b,req]
    let slot := packedOffset degree d
    let u := Query.arithAt .mul (smallQuery 2) (.arithAt .div slot (smallQuery 2))
    let arm := Query.arithAt .mod slot (smallQuery 2)
    let card := maskCardQuery bound (lift mask)
    let v := chooseQuery arm (abaEndpointQuery (lift modulus) card u) (bEndpointQuery (lift modulus) u)
    let wire := kernelWireEmitter k bound (lift pair) (lift mono) (lift mask)
    let K := P.catK1 m S
    let x : ZMod n := (2*(i.val/2) : ℕ)
    let a := decide (i.val%2=1)
    have code : u.eval t b = x.val := by
      rw [phiKey_val i.val i.isLt]
      simp only [u,Query.eval,Arith.eval,smallQuery_eval,slot,b,off]
    have even : Popout.oddBit h x = false := by
      rw [oddBit_eq,phiKey_val i.val i.isLt,decide_eq_false_iff_not]
      omega
    have phase : arm.eval t b = a.toNat := by
      simp only [arm,Query.eval,Arith.eval,smallQuery_eval,slot,b,off,a]
      have rem := Nat.mod_lt i.val (by decide : 0 < 2)
      by_cases one : i.val%2=1
      · simp [one]
      · have zero : i.val%2=0 := by omega
        simp [zero]
    have maskVal := (replay mask).trans sVal
    have modVal := (replay modulus).trans nVal
    have cardVal := maskCardQuery_subset_eval bound (lift mask) t b S (left m) maskVal
    have guard := switchActiveQuery_eval h S x (lift modulus) card u t b modVal cardVal code
    let live := K.B x ≠ (K.A*K.B*K.A) x
    have guardVal : (switchActiveQuery (lift modulus) card u).eval t b = (decide live).toNat := guard
    have domain : i.val < 2^W := i.isLt
    have check : key i.val = if live then some (x,a) else none := by
      change (if i.val < 2^W ∧ innerEdgeLive h S (x,a) then some (x,a) else none) = _
      have same : innerEdgeLive h S (x,a) ↔ live := ⟨And.right,fun q => ⟨even,q⟩⟩
      simp only [domain,same,true_and]
    change ∃ rows : Poly (Sym c), rows.Perm (spec i.val) ∧
      indexedOutput k (indexedVariableChoice k (switchActiveQuery (lift modulus) card u)
        (indexedBankProduct k (wire u) (wire v)) (indexedUnaryValue k (smallQuery 0))) t b = _
    rw [indexedVariableChoice_output _ _ _ _ _ _ idx _ guardVal]
    by_cases active : live
    · simp only [spec,check,active,ite_true,Option.map_some,Option.getD_some,decide_true]
      let y := (innerEdgeOf h S (x,a)).2
      have target : v.eval t b = y.val := by
        rw [show v = chooseQuery arm _ _ from rfl,chooseQuery_eval _ _ _ _ _ (phase ▸ Bool.toNat_le _),phase]
        by_cases sign : a = true
        · simp only [y,innerEdgeOf,sign,Bool.toNat_true,ite_true]
          change (abaEndpointQuery (lift modulus) card u).eval t b = ((K.A*K.B*K.A) x).val
          rw [abaEndpointQuery_eval,modVal,cardVal,code,catalystABA_val]
        · have zero : a = false := Bool.eq_false_iff.mpr sign
          simp only [y,innerEdgeOf,zero,Bool.toNat_false,Nat.zero_ne_one,ite_false,Bool.false_eq_true]
          change (bEndpointQuery (lift modulus) u).eval t b = (K.B x).val
          rw [bEndpointQuery_eval,modVal,code,catalystB_val]
      obtain ⟨A,hA,eA⟩ := kernelWireEmitter_output k bound (lift pair) (lift mono) (lift mask) u
        c name inj cuts table hd hro J m S x t b raw idx left right ((replay _).trans jVal)
        ((replay _).trans mVal) maskVal code
      obtain ⟨B,hB,eB⟩ := kernelWireEmitter_output k bound (lift pair) (lift mono) (lift mask) v
        c name inj cuts table hd hro J m S y t b raw idx left right ((replay _).trans jVal)
        ((replay _).trans mVal) maskVal target
      refine ⟨Bank.mul A B,kernelProduct_perm hA hB,?_⟩
      exact (indexedBankProduct_output k _ _ t b idx _ _ eA eB).trans
        (congrArg (fun bs => Input.ofList (putBank bs)) (rename_kernel_mul names A B).symm)
    · refine ⟨[],by simp [spec,check,active],?_⟩
      rw [decide_eq_false active]
      simp only [Bool.false_eq_true,ite_false,List.map_nil]
      rw [indexedUnaryValue_output _ _ _ _ idx,smallQuery_eval]
      rfl
  let blocks := fun i => Classical.choose (selected i)
  let rows := (List.finRange n).flatMap blocks
  refine ⟨rows,?_,?_⟩
  · have hp := (List.Perm.refl (List.finRange n)).flatMap (fun i _ => (Classical.choose_spec (selected i)).1)
    apply hp.trans
    have indices : (List.finRange n).map Fin.val = List.range n := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.val_cast]
    have first : ((List.finRange n).flatMap (fun i => spec i.val)) =
        ((List.range n).filterMap key).flatMap row := by
      rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc,← indices,List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      simp only [Function.comp_apply,spec]
      cases key i.val <;> simp
    rw [first,← kernelEdgeRows_eq]
    have keys := ((phiEdgeKeys_perm h S).map (innerEdgeOf h S)).trans (innerEdgeKeys_perm h S)
    have result := keys.flatMap (f := kernelEdgeRows c J m S) (g := kernelEdgeRows c J m S)
      (fun _ _ => List.Perm.refl _)
    simpa only [row,List.flatMap_map,Function.comp_def] using result
  · have out := phiFlatten_output degree modulus emit t r n room nVal
      (fun i => (blocks i).map (List.map names)) (fun i => (Classical.choose_spec (selected i)).2)
    simpa only [kernelEmitter,emit,rows,List.map_flatMap] using out

end

end DepthReduction.Uniform.TerminalMergeSchedule
