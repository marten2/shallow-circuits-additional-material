module

public import DepthReduction.Uniform.TerminalOrdinaryCombinedLabel

/-! # Emit all affine label-write banks from the ordinary input -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge TerminalNameFlatten TerminalMergeRecords TerminalMergeReceiver
  TerminalOrdinaryElimination TerminalSeedSerialize SerializedSeedNames ShorProductExtensionPacking

def ordinaryLabelAffineBanks : Transducer :=
  indexedRecordList ordinaryPairCount (ordinaryLabelAffineSerializer ordinaryPairCount.outputDegree)

theorem ordinaryLabelAffineBanks_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    let num : Sym c → ℕ := symbolicName (fun a => eliminatedName wireName a.val)
    ∃ emitted : List (Poly (Sym c)),
      List.Forall₂ List.Perm emitted ((List.finRange (nPairs c)).map (affineWriteBank c)) ∧
      ordinaryLabelAffineBanks.output (Input.ofList (encode p).bits) =
        nestedNameTape (emitted.map (List.map (List.map num))) := by
  classical
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let num : Sym c → ℕ := symbolicName (fun a => name a.val)
  let t := Input.ofList (encode p).bits
  let raw := ordinaryEliminatedRaw.output t
  let k := ordinaryPairCount.outputDegree
  let tape := ordinaryLabelAffineSerializer k
  have count := ordinaryPairCount_eval p
  have frame : raw = mergeTape (emittedEliminatedCuts p) (encodedBanks c name) :=
    ordinaryEliminatedRaw_output p ordinary
  have pos : 1 ≤ k := by
    simp only [k,ordinaryPairCount,Query.outputDegree]
    omega
  have scale : raw.length+2 ≤ (raw.length+2)^k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < raw.length+2) pos
  have exactRow (J : Fin (nPairs c)) : ∃ terms : Poly (Sym c), terms.Perm (affineWriteBank c J) ∧
      indexedOutput k tape t J.val = Input.ofList (putBank (terms.map (List.map num))) := by
    have fit : J.val < (t.length+2)^k := J.isLt.trans (count ▸ ordinaryPairCount.eval_lt t 0)
    have virtual : J.val ≤ raw.length := frame.symm ▸ encodedPairIndex_fits c name (emittedEliminatedCuts p) J
    exact ordinaryLabelAffineSerializer_output p ordinary k J fit (show J.val < (raw.length+2)^k by omega)
  let bank : Fin (nPairs c) → Poly (Sym c) := fun J => (exactRow J).choose
  let emitted := (List.finRange (nPairs c)).map bank
  refine ⟨emitted,?_,?_⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [emitted,c],?_⟩
    intro i left right
    simp only [List.get_eq_getElem,emitted,List.getElem_map,List.getElem_finRange]
    exact ((exactRow _).choose_spec).1
  change (indexedRecordList ordinaryPairCount tape).output t = nestedNameTape _
  rw [indexedRecordList_output,count]
  simp only [nestedNameTape,putList,emitted,List.map_map,List.length_map,List.length_finRange,List.flatMap_map,
    Function.comp_def]
  apply congrArg (fun bits => Input.ofList (putNat (nPairs c) ++ bits))
  suffices (List.range (nPairs c)).map (fun j => (indexedOutput k tape t j).toList) =
      (List.finRange (nPairs c)).map (fun j => putBank ((bank j).map (List.map num))) by
    exact congrArg List.flatten this
  apply List.ext_getElem (by simp)
  intro j h₁ _
  have live : j < nPairs c := by simpa only [List.length_map,List.length_range] using h₁
  simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
  have row := ((exactRow ⟨j,live⟩).choose_spec).2
  rw [row,Input.toList_ofList]

end DepthReduction.Uniform.TerminalMergeSchedule
