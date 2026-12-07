module

public import DepthReduction.Uniform.TerminalMergeGraphEdgeScan

/-! # Exact lower-key tallies for source-indexed graph catalysts -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private def outerGraphModulus (right : Bool) (degree bound : ℕ) (pair mono : Query) : Query :=
  modulusQuery bound (allocationTermArity right degree pair mono)

/-- The selected left or right catalyst is read from the serialized parent. -/
@[no_expose] def outerGraphSourceCountBefore (right : Bool) (degree bound : ℕ) (pair mono target : Query) : Query :=
  let modulus := outerGraphModulus right degree bound pair mono
  let d := (catalystGraphCount modulus).outputDegree
  catalystGraphCountBefore degree modulus target (fun source mask even =>
    outerGraphPortKeyQuery right (degree+d) bound (.reindex pair source) (.reindex mono source) mask even)

theorem outerGraphSourceCountBefore_left (degree bound : ℕ) (pair mono target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T1) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (fit : (pairData c J).k1 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) :
    (outerGraphSourceCountBefore false degree bound pair mono target).eval t r =
      (Finset.univ.filter fun e : Σ S, GraphEdges ((pairData c J).k1_pos m) S =>
        graphPortKey (fun a : c.Register => name a.val) ⟨J,⟨.inl m,e.1,e.2⟩⟩ < target.eval t r).card := by
  have arity : (allocationTermArity false degree pair mono).eval t r = (pairData c J).k1 m := by
    rw [allocationTermArity_eval false degree pair mono c name cuts hd hro J.val t r m.val.val raw room jVal mVal]
    change ((pairData c J).D1[m.val.val]?.getD []).length = _
    rw [List.getElem?_eq_getElem m.val.isLt,Option.getD_some]
    rfl
  have modulus : (outerGraphModulus false degree bound pair mono).eval t r = 2^((pairData c J).k1 m) := by
    rw [outerGraphModulus,modulusQuery_eval _ _ _ _ (arity.symm ▸ fit),arity]
  unfold outerGraphSourceCountBefore
  apply catalystGraphCountBefore_eval _ _ _ _ _ t r room modulus
  intro source mask even i e packed src mv ev
  have pairVal : (Query.reindex pair source).eval t i = J.val := by simp only [Query.eval,src,jVal]
  have monoVal : (Query.reindex mono source).eval t i = m.val.val := by simp only [Query.eval,src,mVal]
  exact (outerGraphPortKeyQuery_left _ bound _ _ _ _ c name cuts hd hro J m e.1 e.2 t i raw packed fit pairVal monoVal mv ev).1

theorem outerGraphSourceCountBefore_right (degree bound : ℕ) (pair mono target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (fit : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) :
    (outerGraphSourceCountBefore true degree bound pair mono target).eval t r =
      (Finset.univ.filter fun e : Σ S, GraphEdges ((pairData c J).k2_pos m) S =>
        graphPortKey (fun a : c.Register => name a.val) ⟨J,⟨.inr (.inl m),e.1,e.2⟩⟩ < target.eval t r).card := by
  have arity : (allocationTermArity true degree pair mono).eval t r = (pairData c J).k2 m := by
    rw [allocationTermArity_eval true degree pair mono c name cuts hd hro J.val t r m.val.val raw room jVal mVal]
    change ((pairData c J).D2[m.val.val]?.getD []).length = _
    rw [List.getElem?_eq_getElem m.val.isLt,Option.getD_some]
    rfl
  have modulus : (outerGraphModulus true degree bound pair mono).eval t r = 2^((pairData c J).k2 m) := by
    rw [outerGraphModulus,modulusQuery_eval _ _ _ _ (arity.symm ▸ fit),arity]
  unfold outerGraphSourceCountBefore
  apply catalystGraphCountBefore_eval _ _ _ _ _ t r room modulus
  intro source mask even i e packed src mv ev
  have pairVal : (Query.reindex pair source).eval t i = J.val := by simp only [Query.eval,src,jVal]
  have monoVal : (Query.reindex mono source).eval t i = m.val.val := by simp only [Query.eval,src,mVal]
  exact (outerGraphPortKeyQuery_right _ bound _ _ _ _ c name cuts hd hro J m e.1 e.2 t i raw packed fit pairVal monoVal mv ev).1

/-- The selected inner catalyst's graph vertices share the actual selected
factor code. The emitter computes the modulus from that literal. -/
@[no_expose] def innerGraphSourceCountBefore (degree : ℕ) (pair mono outer swap factor target : Query) : Query :=
  catalystGraphCountBefore degree (innerModulusQuery factor) target (fun source mask even =>
    innerGraphPortKeyQuery (.reindex pair source) (.reindex mono source) (.reindex outer source)
      (.reindex swap source) (.reindex factor source) mask even)

theorem innerGraphSourceCountBefore_eval (degree : ℕ) (pair mono outer swap factor target : Query)
    (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (t : Input) (r : ℕ) (room : r < (t.length+2)^degree)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = x.1.val.val)
    (outerVal : outer.eval t r = subsetName x.2.1) (swapVal : swap.eval t r = x.2.2.1.val.val)
    (factorVal : factor.eval t r = factorName (fun a : ActiveY c J => old a.val) ((pairData c J).litOf x)) :
    (innerGraphSourceCountBefore degree pair mono outer swap factor target).eval t r =
      (Finset.univ.filter fun e : Σ S, GraphEdges ((pairData c J).catArity_pos (.inr (.inr x))) S =>
        graphPortKey old ⟨J,⟨.inr (.inr x),e.1,e.2⟩⟩ < target.eval t r).card := by
  have modulus : (innerModulusQuery factor).eval t r = 2^((pairData c J).tOf x+2) :=
    innerModulusQuery_eval (fun a : ActiveY c J => old a.val) factor t r ((pairData c J).litOf x) factorVal
  unfold innerGraphSourceCountBefore
  apply catalystGraphCountBefore_eval _ _ _ _ _ t r room modulus
  intro source mask even i e _ src mv ev
  have pull (q : Query) : (Query.reindex q source).eval t i = q.eval t r := by simp only [Query.eval,src]
  exact (innerGraphPortKeyQuery_eval _ _ _ _ _ _ _ c old J x e.1 e.2 t i
    ((pull _).trans jVal) ((pull _).trans mVal) ((pull _).trans outerVal) ((pull _).trans swapVal)
    ((pull _).trans factorVal) mv ev).1

end

end DepthReduction.Uniform.TerminalMergeReceiver
