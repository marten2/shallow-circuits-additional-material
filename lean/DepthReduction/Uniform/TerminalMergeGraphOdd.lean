module

public import DepthReduction.Uniform.TerminalMergeGraphUnusedPosition
public import DepthReduction.Uniform.TerminalMergeGraphScatterRow

/-! # Emit the odd-catalyst Hadamard clock from source graph edges -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The mask of the original odd-catalyst preparation on fresh wires. -/
def graphOddMask {c : ActiveChain} : Res c → Bool
  | .inl w => (pairData c w.1).oddCat w.2.val
  | .inr _ => false

private theorem graphOddCat_control {c : ActiveChain} (second : Bool) (p : GraphPort c) :
    graphOddMask (.inl (graphControlHead second p)) = second := by
  rcases p with ⟨J,ρ,S,e⟩
  let P := pairData c J
  let K := Popout.catReg (P.catArity_pos ρ) S
  obtain ⟨u,mem,eq⟩ := Finset.mem_image.mp e.property
  have good := (Finset.mem_filter.mp mem).2
  have first : K.odd e.val.1 = false := by rw [← congrArg Prod.fst eq]; exact good
  have last : K.odd e.val.2 = true := by rw [← congrArg Prod.snd eq]; exact K.odd_B_even ⟨u,good⟩
  cases second with
  | false =>
    change P.oddCat (P.catWire ρ (S,e.val.1)) = false
    rcases ρ with _ | _ | _ <;> exact first
  | true =>
    change P.oddCat (P.catWire ρ (S,e.val.2)) = true
    rcases ρ with _ | _ | _ <;> exact last

theorem graphOddMask_iff {c : ActiveChain} (w : Res c) :
    graphOddMask w = true ↔ ∃ p : GraphPort c, w = .inl (graphControlHead true p) := by
  constructor
  · intro odd
    rcases w with ⟨J,⟨w,physical⟩⟩ | b | x | z
    · have h (ρ : (pairData c J).CatIdx) (v : CatalystSplitting.Reg ((pairData c J).catArity ρ))
          (asCoord : (pairData c J).catWire ρ v = w) :
          ∃ p : GraphPort c, (Sum.inl ⟨J,⟨w,physical⟩⟩ : Res c) = .inl (graphControlHead true p) := by
        obtain ⟨b,p,head⟩ := graphControlHead_covers_coordinate c J ρ v
        have same : (Sum.inl (graphControlHead b p) : Res c) = .inl ⟨J,⟨w,physical⟩⟩ := by
          rw [head]
          exact congrArg (fun u : (pairData c J).Res => (Sum.inl ⟨J,u⟩ : Res c)) (Subtype.ext asCoord)
        have ob := graphOddCat_control b p
        rw [same,odd] at ob
        exact ⟨p,ob ▸ same.symm⟩
      cases w <;> try contradiction
      case outer1 m v => exact h (.inl m) v rfl
      case outer2 m v => exact h (.inr (.inl m)) v rfl
      case inner m S τ f v => exact h (.inr (.inr ⟨m,S,τ,f⟩)) v rfl
    all_goals contradiction
  · rintro ⟨p,rfl⟩
    exact graphOddCat_control true p

/-- One clock, with one Hadamard per second endpoint in the actual graph.
The matching property ensures the addresses are disjoint. -/
def physicalGraphOdd {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ) (inj : Function.Injective old)
    (place : Res c ↪ Fin n) (cap : ℕ) : Layer (Fin n) :=
  let wire := fun p : GraphPort c => place (.inl (graphControlHead true p))
  have distinct : Function.Injective wire := place.injective.comp (Sum.inl_injective.comp (graphControlHead_injective c true))
  ⟨(graphEdgesInKeyOrder old cap).map (fun p => Gate.H (wire p)), List.Pairwise.map _
    (fun _ _ diff => Finset.disjoint_singleton.mpr (distinct.ne diff)) (graphEdgesInKeyOrder_nodup old inj cap)⟩

/-- The emitted clock acts on arbitrary ambient kets exactly as the
source's odd-catalyst boundary, with the supplied physical placement. -/
theorem physicalGraphOdd_action {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap) (ψ : Ket (Fin n)) :
    run [physicalGraphOdd old inj place cap] ψ =
      run [TerminalChain.boundary (fun w : Fin n => decide (∃ q : Res c, graphOddMask q = true ∧ place q = w))] ψ := by
  classical
  let wire := fun p : GraphPort c => place (.inl (graphControlHead true p))
  let W := (graphEdgesInKeyOrder old cap).map wire
  have distinct : Function.Injective wire := place.injective.comp (Sum.inl_injective.comp (graphControlHead_injective c true))
  have nodup : W.Nodup := (graphEdgesInKeyOrder_nodup old inj cap).map distinct
  have mask : (fun w : Fin n => decide (w ∈ W)) =
      (fun w : Fin n => decide (∃ q : Res c, graphOddMask q = true ∧ place q = w)) := by
    funext w
    apply decide_eq_decide.mpr
    simp only [W,List.mem_map,graphOddMask_iff,graphEdgesInKeyOrder_mem old inj]
    constructor
    · rintro ⟨p,_,rfl⟩
      exact ⟨.inl (graphControlHead true p),⟨p,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,rfl⟩,equal⟩
      exact ⟨p,covers p,equal⟩
  rw [run_singleton,boundary_sweep]
  have gates : (physicalGraphOdd old inj place cap).gates = W.map Gate.H := by
    simp only [physicalGraphOdd,W,wire,List.map_map,Function.comp_def]
  rw [gates]
  rw [sweep_hadamards _ nodup,mask]

private def graphOddGate (k : ℕ) (address : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k address)

/-- The real graph-key scanner emits the original odd-catalyst clock
using the source-only control lookup for each second endpoint. -/
@[no_expose] def rawGraphOddSerializer (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) : Transducer :=
  let limit := graphKeyLimitQuery bound
  let k := limit.outputDegree
  let edge := positionQuery k
  let address := rawGraphControlPositionQuery true k bound banks oldWidth retiredWidth edge
  selectedGateRowSerializer limit (graphEdgeAdmitted k bound edge) (graphOddGate k address)

theorem rawGraphOddSerializer_output (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
    let l := physicalGraphOdd old oldInj place ((graphKeyLimitQuery bound).eval t 0)
    (rawGraphOddSerializer bound banks oldWidth retiredWidth).output t = Input.ofList (putList putGate (l.gates.map GateCode.encode)) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let place : Res s.chain ↪ _ := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let limit := graphKeyLimitQuery bound
  let k := limit.outputDegree
  let edge := positionQuery k
  let flag := graphEdgeAdmitted k bound edge
  let address := rawGraphControlPositionQuery true k bound banks oldWidth retiredWidth edge
  let n := limit.eval t 0
  let gate (p : GraphPort s.chain) := GateCode.H (place (.inl (graphControlHead true p))).val
  let codes (i : Fin n) := ((graphEdgeAtKey old i.val).map gate).toList
  have room (i : Fin n) : i.val < (t.length+2)^k := i.isLt.trans (limit.eval_lt t 0)
  have selected (i : Fin n) : flag.eval t i.val = (decide (codes i ≠ [])).toNat := by
    change (graphEdgeAdmitted k bound edge).eval t i.val = _
    rw [graphEdgeAdmitted_eval k bound edge s.chain name inj cuts table hd hro bounded i.val (room i),
      positionQuery_eval _ _ _ (room i)]
    unfold codes
    cases graphEdgeAtKey old i.val <;> rfl
  have atMostOne (i : Fin n) : (codes i).length ≤ 1 := by
    unfold codes
    cases graphEdgeAtKey old i.val <;> simp
  have exactAt (i : Fin n) (nonempty : codes i ≠ []) :
      indexedOutput k (graphOddGate k address) t i.val = Input.ofList ((codes i).flatMap putGate) := by
    cases found : graphEdgeAtKey old i.val with
    | none => exact False.elim (nonempty (by simp [codes,found]))
    | some p =>
      have key := (graphEdgeAtKey_eq_some old oldInj i.val p).mp found
      have pos : edge.eval t i.val = i.val := positionQuery_eval _ _ _ (room i)
      have val : address.eval t i.val = (place (.inl (graphControlHead true p))).val :=
        rawGraphControlPositionQuery_eval true k bound banks oldWidth retiredWidth edge s name inj cuts table hd hro bounded
          h rows order bankExact oldExact retExact i.val (room i) p (pos.trans key.symm)
      rw [graphOddGate,indexedJoin_output _ _ _ _ _ (room i),indexedUnaryValue_output _ _ _ _ (room i),
        indexedUnaryValue_output _ _ _ _ (room i),smallQuery_eval,val,Input.append_ofList]
      simp only [codes,found,Option.map_some,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
  change (selectedGateRowSerializer limit flag (graphOddGate k address)).output t = _
  rw [selectedGateRowSerializer_output limit flag (graphOddGate k address) t codes selected atMostOne exactAt]
  congr 2
  change (List.finRange n).flatMap codes = ((graphEdgesInKeyOrder old n).map (fun p => Gate.H (place (.inl (graphControlHead true p))))).map GateCode.encode
  rw [List.map_map,graphEdgesInKeyOrder,List.map_filterMap,← List.map_coe_finRange_eq_range]
  simp only [List.filterMap_map,Function.comp_def]
  exact (List.filterMap_eq_flatMap_toList _ _).symm

theorem rawGraphOddSerializer_workspace (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) :
    ∃ C, ∀ n, (rawGraphOddSerializer bound banks oldWidth retiredWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawGraphOddSerializer bound banks oldWidth retiredWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
