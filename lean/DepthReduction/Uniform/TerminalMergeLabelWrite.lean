module

public import DepthReduction.Uniform.TerminalMergeKappaOne
public import DepthReduction.Uniform.TerminalMergeCombinedRoutes

/-! # Emit every label write from the left-cut membership test -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver TerminalMergeRecords
  TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

open scoped Classical

def labelWriteSlot (k bound : ℕ) (pair : Query) : Transducer :=
  let d := strideValue.outputDegree
  let pair := Query.reindex pair (packedRequest k d)
  let target := packedOffset k d
  let K := k+d
  let out := pairQuery (smallQuery 2) (pairQuery pair (pairQuery (smallQuery 4) target))
  indexedVariableChoice K (labelReadQuery pair target)
    (indexedBankProduct K (labelV0Tape bound K pair target none) (labelSingletonBank K out))
    (indexedUnaryValue K (smallQuery 0))

def labelWriteEmitter (k bound : ℕ) (pair : Query) : Transducer :=
  phiFlatten k strideValue (labelWriteSlot k bound pair)

private def labelWriteRow (c : ActiveChain) (J : Fin (nPairs c)) (a : LabelWire c J) : Poly (Sym c) :=
  Bank.mul (v0Sym c J a.val .write) (lit (ownSym c J (.lab a)))

set_option maxHeartbeats 900000 in
theorem labelWriteEmitter_output (k bound : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (left : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T1), (pairData c K).k1 a ≤ bound)
    (right : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T2), (pairData c K).k2 a ≤ bound)
    (J : Fin (nPairs c)) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^k)
    (jVal : pair.eval t r = J.val) :
    ∃ rows : Poly (Sym c), rows.Perm (labWriteSym c J) ∧
      indexedOutput k (labelWriteEmitter k bound pair) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let d := strideValue.outputDegree
  let K := k+d
  let n := t.length+1
  let pair' := Query.reindex pair (packedRequest k d)
  let target := packedOffset k d
  let sym := factorSymbolicName (fun a : c.Register => name a.val)
  let address (a : LabelWire c J) : Fin n := ⟨name a.val.val.val,
    show name a.val.val.val < n by
      change name a.val.val.val < t.length+1
      rw [raw]
      exact encodedName_fits c name cuts a.val.val⟩
  have mark (i : Fin n) := labelReadRaw_iff c name inj cuts table hd J i.val
  let get := fun i : Fin n => if h : labelReadRaw cuts (encodedBanks c name) J.val i.val = true
    then some (Classical.choose ((mark i).mp h)) else none
  have getVal (i : Fin n) (a : LabelWire c J) :
      get i = some a ↔ address a = i := by
    unfold get
    split
    · rename_i on
      constructor
      · intro same
        have h := Classical.choose_spec ((mark i).mp on)
        cases same
        exact Fin.ext h
      · intro same
        have h := Classical.choose_spec ((mark i).mp on)
        have coded := congrArg Fin.val same
        have eq := inj (h.trans coded.symm)
        exact congrArg some (Subtype.ext (Subtype.ext (Subtype.ext eq)))
    · rename_i off
      constructor
      · intro impossible
        cases impossible
      · intro same
        exact (off ((mark i).mpr ⟨a,congrArg Fin.val same⟩)).elim
  let spec := fun i => ((get i).map (labelWriteRow c J)).getD []
  have selected (i : Fin n) :
      ∃ rows : Poly (Sym c), rows.Perm (spec i) ∧
        indexedOutput K (labelWriteSlot k bound pair) t (addressOf t d r i.val) =
          Input.ofList (putBank (rows.map (List.map sym))) := by
    let b := addressOf t d r i.val
    have cap : n < (t.length+2)^d := by
      change t.length+1 < _
      rw [← strideValue_eval t r]
      exact strideValue.eval_lt t r
    have fit : i.val < (t.length+2)^d := i.isLt.trans cap
    have idx : b < (t.length+2)^K := by
      simpa only [b,K,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := k) (request := r) fit
    obtain ⟨req,off⟩ := packedSplit_eval k d t r i.val room fit
    have jCode : pair'.eval t b = J.val := (congrArg (pair.eval t) req).trans jVal
    have hJ : J.val ≤ t.length := by rw [raw]; exact encodedPairIndex_fits c name cuts J
    have guard := labelReadQuery_eval cuts (encodedBanks c name) pair' target t b J.val i.val raw jCode off hJ i.isLt
    let out := pairQuery (smallQuery 2) (pairQuery pair' (pairQuery (smallQuery 4) target))
    change ∃ rows : Poly (Sym c), rows.Perm (spec i) ∧
      indexedOutput K (indexedVariableChoice K (labelReadQuery pair' target)
        (indexedBankProduct K (labelV0Tape bound K pair' target none) (labelSingletonBank K out))
        (indexedUnaryValue K (smallQuery 0))) t b = _
    rw [indexedVariableChoice_output _ _ _ _ _ _ idx _ guard]
    by_cases h : labelReadRaw cuts (encodedBanks c name) J.val i.val = true
    · let a := Classical.choose ((mark i).mp h)
      have aVal : target.eval t b = name a.val.val.val := off.trans (Classical.choose_spec ((mark i).mp h)).symm
      simp only [h,ite_true,spec,get]
      obtain ⟨A,hA,eA⟩ := labelV0Tape_output bound K pair' target none c name inj cuts table hd hro
        left right J a.val .write t b raw idx jCode aVal (by trivial)
      let wire := ownSym c J (.lab a)
      have single : out.eval t b = sym wire := by
        simp only [out,pairQuery_eval,smallQuery_eval,jCode,aVal]
        rfl
      have atom := labelSingletonBank_output K out t b idx
      rw [single] at atom
      refine ⟨Bank.mul A [[wire]],kernelProduct_perm hA (.refl _),?_⟩
      exact (indexedBankProduct_output K _ _ t b idx _ _ eA atom).trans
        (congrArg (fun bs => Input.ofList (putBank bs)) (rename_kernel_mul sym A [[wire]]).symm)
    · refine ⟨[],by simp [spec,get,h],?_⟩
      rw [Bool.eq_false_iff.mpr h]
      simp only [Bool.false_eq_true,ite_false,List.map_nil]
      rw [indexedUnaryValue_output _ _ _ _ idx,smallQuery_eval]
      rfl
  let blocks := fun i => Classical.choose (selected i)
  let rows := (List.finRange n).flatMap blocks
  have keys : ((List.finRange n).filterMap get).Perm (Finset.univ : Finset (LabelWire c J)).toList := by
    apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
    · intro a
      simp only [List.mem_filterMap,List.mem_finRange,true_and,Finset.mem_toList,Finset.mem_univ,iff_true]
      exact ⟨address a,(getVal _ _).mpr rfl⟩
    · apply (List.nodup_finRange _).filterMap
      intro i j a hi hj
      exact ((getVal _ _).mp (Option.mem_def.mp hi)).symm.trans ((getVal _ _).mp (Option.mem_def.mp hj))
  refine ⟨rows,?_,?_⟩
  · apply ((List.Perm.refl (List.finRange n)).flatMap (fun i _ => (Classical.choose_spec (selected i)).1)).trans
    have order : ((List.finRange n).flatMap spec) = ((List.finRange n).filterMap get).flatMap (labelWriteRow c J) := by
      rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
      apply List.flatMap_congr
      intro i _
      simp only [spec]
      cases get i <;> simp
    rw [order]
    exact keys.flatMap (fun _ _ => .refl _)
  · have emit := phiFlatten_output k strideValue (labelWriteSlot k bound pair) t r n room
      (strideValue_eval t r) (fun i => (blocks i).map (List.map sym)) (fun i => (Classical.choose_spec (selected i)).2)
    simpa only [labelWriteEmitter,rows,List.map_flatMap] using emit

end

end DepthReduction.Uniform.TerminalMergeSchedule
