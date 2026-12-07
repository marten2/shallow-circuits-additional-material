module

public import DepthReduction.Uniform.TerminalMergeCombinedLabel
public import DepthReduction.Uniform.TerminalOrdinaryRetirementOrder

/-! # Assemble source-backed combined label writes

Every ordinary source uses the same affine serializer after
read-only elimination. The complete clause adds precisely the
nonlinear predecessor terms verified by a separate producer.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge TerminalNameFlatten TerminalMergeRecords TerminalMergeReceiver
  TerminalOrdinaryElimination TerminalNamedCut SerializedSeedNames ShorProductExtensionPacking

def labelWriteSerializer (k : ℕ) (nonlinear : Transducer) : Transducer :=
  indexedTermAppend k (labelAffineSerializer k) nonlinear

theorem labelWriteSerializer_output (k : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c)
    (J : Fin (nPairs c)) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : J.val < (t.length+2)^k)
    (nonlinear : Transducer) (nonlinearTerms : Poly (Sym c))
    (nonlinearPerm : nonlinearTerms.Perm (nonlinearWriteBank c J))
    (nonlinearBytes : indexedOutput k nonlinear t J.val =
      Input.ofList (putBank (nonlinearTerms.map (List.map (symbolicName (fun a => name a.val)))))) :
    ∃ emitted : Poly (Sym c), emitted.Perm (labWriteSym c J) ∧
      indexedOutput k (labelWriteSerializer k nonlinear) t J.val =
        Input.ofList (putBank (emitted.map (List.map (symbolicName (fun a => name a.val))))) := by
  obtain ⟨affine,affinePerm,affineBytes⟩ := labelAffineSerializer_output k c name inj cuts table hd J t raw fit
  refine ⟨affine++nonlinearTerms, (affinePerm.append nonlinearPerm).trans (labelWrite_parts_perm c hd J),?_⟩
  simpa only [labelWriteSerializer,List.map_append] using
    indexedBankAppend_output k _ _ _ _ fit _ _ affineBytes nonlinearBytes

def ordinaryLabelAffineSerializer (k : ℕ) : Transducer :=
  indexedPrecompose k (labelAffineSerializer k) ordinaryEliminatedRaw

theorem ordinaryLabelAffineSerializer_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ)
    (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p))))
    (room : J.val < ((encode p).bits.length+2)^k)
    (virtualRoom : J.val < ((ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)).length+2)^k) :
    let c := Elim.elimChain (orderedRelayChain p)
    let num : Sym c → ℕ := symbolicName (fun a => eliminatedName wireName a.val)
    ∃ emitted : Poly (Sym c), emitted.Perm (affineWriteBank c J) ∧
      indexedOutput k (ordinaryLabelAffineSerializer k) (Input.ofList (encode p).bits) J.val =
        Input.ofList (putBank (emitted.map (List.map num))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let t := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  have frame : t = mergeTape (emittedEliminatedCuts p) (encodedBanks c name) :=
    ordinaryEliminatedRaw_output p ordinary
  rw [ordinaryLabelAffineSerializer,indexedPrecompose_output _ _ _ _ _ _ room virtualRoom]
  exact labelAffineSerializer_output k c name
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective)
    (emittedEliminatedCuts p) (emittedEliminatedCuts_valid p ordinary)
    (orderedEliminated_isHD p ordinary) J t frame virtualRoom

theorem ordinaryLabelWrite_nocross {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ)
    (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p))))
    (room : J.val < ((encode p).bits.length+2)^k)
    (virtualRoom : J.val < ((ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)).length+2)^k)
    (nocross : ∀ w : LabelWire (Elim.elimChain (orderedRelayChain p)) J,
      isTwoSided (Elim.elimChain (orderedRelayChain p)) J w.val.val.val = false) :
    let c := Elim.elimChain (orderedRelayChain p)
    let num : Sym c → ℕ := symbolicName (fun a => eliminatedName wireName a.val)
    ∃ emitted : Poly (Sym c), emitted.Perm (labWriteSym c J) ∧
      indexedOutput k (ordinaryLabelAffineSerializer k) (Input.ofList (encode p).bits) J.val =
        Input.ofList (putBank (emitted.map (List.map num))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let t := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  have frame : t = mergeTape (emittedEliminatedCuts p) (encodedBanks c name) :=
    ordinaryEliminatedRaw_output p ordinary
  rw [ordinaryLabelAffineSerializer,indexedPrecompose_output _ _ _ _ _ _ room virtualRoom]
  exact labelAffineSerializer_nocross k c name
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective)
    (emittedEliminatedCuts p) (emittedEliminatedCuts_valid p ordinary)
    (orderedEliminated_isHD p ordinary) J t frame virtualRoom nocross

end DepthReduction.Uniform.TerminalMergeSchedule
