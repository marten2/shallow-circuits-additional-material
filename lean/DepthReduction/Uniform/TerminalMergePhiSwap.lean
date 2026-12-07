module

public import DepthReduction.Uniform.TerminalMergePhiFactor
public import DepthReduction.Uniform.TerminalMergeCombinedNativeScan

/-! # Read every inner factor of one outer swap for the Φ substitution -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver
  TerminalMergeRecords TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

open scoped Classical

def phiSwapFactor (degree bound : ℕ) (pair mono subset swap target : Query) : Transducer :=
  let count := rightFactorCount degree bound pair mono subset
  let d := count.outputDegree
  let req := packedRequest degree d
  let slot := packedOffset degree d
  let lift := fun q => Query.reindex q req
  let stride := (rightFactorStream degree bound pair mono subset).lengthQuery.outputDegree
  let factor := Query.reindex (rightFactorRead degree bound stride pair mono subset) (packAddress stride req slot)
  let f : InnerBaseFields :=
    ⟨lift pair,lift mono,lift subset,lift swap,factor,smallQuery 0,smallQuery 0,smallQuery 0⟩
  phiFactorEmitter bound (degree+d) f (lift target)

def phiSwapEmitter (degree bound : ℕ) (pair mono subset swap target : Query) : Transducer :=
  phiFlatten degree (rightFactorCount degree bound pair mono subset)
    (phiSwapFactor degree bound pair mono subset swap target)

def phiFactorRows (c : ActiveChain) (J : Fin (nPairs c))
    (w : (pairData c J).Res) (x : (pairData c J).InnerIdx) : Poly (Sym c) :=
  (Finset.univ : Finset (CatalystSplitting.Subsets ((pairData c J).tOf x+2) ×
    Fin ((pairData c J).tOf x))).toList.flatMap (fun z => phiFamilyRow c J x w z.1 z.2)

def phiSwapRows (c : ActiveChain) (J : Fin (nPairs c)) (w : (pairData c J).Res)
    (z : (pairData c J).TauIdx) : Poly (Sym c) :=
  (Finset.univ : Finset (Fin ((pairData c J).hPrime z.1 z.2.1).length)).toList.flatMap
    (fun i => phiFactorRows c J w ⟨z.1,z.2.1,z.2.2,i⟩)

set_option maxHeartbeats 900000 in
theorem phiSwapEmitter_output (degree bound : ℕ) (pair mono subset swap target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (w : (pairData c J).Res)
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (arity : (pairData c J).k2 m ≤ bound)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : subset.eval t r = subsetName S) (tVal : swap.eval t r = τ.val.val)
    (wVal : target.eval t r = factorPairName (fun a : c.Register => name a.val) ⟨J,w⟩) :
    ∃ rows : Poly (Sym c), rows.Perm (phiSwapRows c J w ⟨m,S,τ⟩) ∧
      indexedOutput degree (phiSwapEmitter degree bound pair mono subset swap target) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let P := pairData c J
  let n := (orderedFactors P m S bound).length
  let count := rightFactorCount degree bound pair mono subset
  let d := count.outputDegree
  let q := phiSwapFactor degree bound pair mono subset swap target
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  let factorRank := shiftFactorRank c J m S τ bound left
  have countVal : count.eval t r = n :=
    rightFactorCount_eval degree bound pair mono subset c name inj cuts table hd hro J m S t r raw room arity jVal mVal sVal
  have selected (i : Fin n) :
      ∃ rows : Poly (Sym c), rows.Perm (phiFactorRows c J w ⟨m,S,τ,factorRank i⟩) ∧
        indexedOutput (degree+d) q t (addressOf t d r i.val) =
          Input.ofList (putBank (rows.map (List.map names))) := by
    let b := addressOf t d r i.val
    let req := packedRequest degree d
    let slot := packedOffset degree d
    let stride := (rightFactorStream degree bound pair mono subset).lengthQuery.outputDegree
    let lift := fun query => Query.reindex query req
    let factor := Query.reindex (rightFactorRead degree bound stride pair mono subset) (packAddress stride req slot)
    let f : InnerBaseFields :=
      ⟨lift pair,lift mono,lift subset,lift swap,factor,smallQuery 0,smallQuery 0,smallQuery 0⟩
    have fit : i.val < (t.length+2)^d := i.isLt.trans (countVal ▸ count.eval_lt t r)
    have idx : b < (t.length+2)^(degree+d) := by
      simpa only [b,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := degree) (request := r) fit
    obtain ⟨atReq,atSlot⟩ := packedSplit_eval degree d t r i.val room fit
    have replay (u : Query) : (lift u).eval t b = u.eval t r := by simp only [lift,Query.eval,b,req,atReq]
    have addr : (packAddress stride req slot).eval t b = addressOf t stride r i.val := by
      rw [packAddress_eval,show req.eval t b = r from atReq,show slot.eval t b = i.val from atSlot]
    have ord : i.val < (t.length+2)^stride := i.isLt.trans
      (rightFactorOrdinal_lt degree bound pair mono subset c name inj cuts table hd hro J m S t r raw room
        arity jVal mVal sVal)
    let x : P.InnerIdx := ⟨m,S,τ,factorRank i⟩
    have code : factor.eval t b = factorName (fun a : ActiveY c J => name a.val.val) (P.litOf x) := by
      change (rightFactorRead degree bound stride pair mono subset).eval t ((packAddress stride req slot).eval t b) = _
      rw [addr,rightFactorRead_eval _ _ _ _ _ _ c name inj cuts table hd hro J m S t r i raw room ord
        arity jVal mVal sVal]
      exact congrArg (factorName _) (Classical.choose_spec (orderedFactor_litOf c J m S τ bound left i)).symm
    exact phiFactorEmitter_output bound (degree+d) c name inj cuts table hd hro J x w f (lift target)
      t b raw idx left ((replay _).trans jVal) ((replay _).trans mVal) ((replay _).trans sVal)
      ((replay _).trans tVal) code ((replay _).trans wVal)
  let blocks := fun i => Classical.choose (selected i)
  let rows := (List.finRange n).flatMap blocks
  refine ⟨rows,?_,?_⟩
  · have same := (List.Perm.refl (List.finRange n)).flatMap (fun i _ => (Classical.choose_spec (selected i)).1)
    apply same.trans
    let row := fun i => phiFactorRows c J w ⟨m,S,τ,i⟩
    have reindex := (shiftFactorRanks_perm c J m S τ bound left).flatMap (f := row) (g := row)
      (fun i _ => List.Perm.refl (row i))
    simpa only [row,phiSwapRows,List.flatMap_map,Function.comp_def] using reindex
  · have out := phiFlatten_output degree count q t r n room countVal
      (fun i => (blocks i).map (List.map names)) (fun i => (Classical.choose_spec (selected i)).2)
    simpa only [phiSwapEmitter,count,q,rows,List.map_flatMap] using out

end

end DepthReduction.Uniform.TerminalMergeSchedule
