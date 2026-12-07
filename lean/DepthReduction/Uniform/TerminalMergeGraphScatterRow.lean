module

public import DepthReduction.Uniform.TerminalMergeGraphScatterChart
public import DepthReduction.Uniform.TerminalMergeIndexedGraphPosition
public import DepthReduction.Uniform.TerminalMergePortPrepLaterRow

/-! # Emit and decode a GraphPhase scatter clock from the raw merge operand -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- An arithmetic key contributes one gate precisely when an actual edge
has this key. The keys are injective, so the rank rises by zero or one. -/
@[no_expose] def graphEdgeAdmitted (k bound : ℕ) (edge : Query) : Query :=
  .arithAt .sub (indexedGraphPortRank k bound (.arithAt .add edge (smallQuery 1)))
    (indexedGraphPortRank k bound edge)

theorem graphEdgeAdmitted_eval (k bound : ℕ) (edge : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun x : c.Register => name x.val
    (graphEdgeAdmitted k bound edge).eval t r = (graphEdgeAtKey old (edge.eval t r)).isSome.toNat := by
  classical
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let key := graphPortKey old
  let i := edge.eval t r
  let lo := Finset.univ.filter fun p : GraphPort c => key p < i
  let eqs := Finset.univ.filter fun p : GraphPort c => key p = i
  have covering : (Finset.univ.filter fun p : GraphPort c => key p < i+1) = lo ∪ eqs := by
    ext p
    simp only [lo,eqs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    omega
  have separate : Disjoint lo eqs := by
    rw [Finset.disjoint_left]
    simp only [lo,eqs,Finset.mem_filter,Finset.mem_univ,true_and]
    intro p prop₁ prop₂
    omega
  have upper : (Query.arithAt .add edge (smallQuery 1)).eval t r = i+1 := by
    change edge.eval t r + (smallQuery 1).eval t r = _
    rw [smallQuery_eval]
  change ((indexedGraphPortRank k bound (.arithAt .add edge (smallQuery 1))).eval t r -
    (indexedGraphPortRank k bound edge).eval t r) = _
  rw [indexedGraphPortRank_eval k bound _ c name inj cuts table hd hro bounded r room,upper,
    indexedGraphPortRank_eval k bound edge c name inj cuts table hd hro bounded r room]
  change (Finset.univ.filter fun p : GraphPort c => key p < i+1).card - lo.card = (graphEdgeAtKey old i).isSome.toNat
  rw [covering,Finset.card_union_of_disjoint separate,Nat.add_sub_cancel_left]
  cases found : graphEdgeAtKey old i with
  | none =>
    have empty : eqs = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p mem
      have some := (graphEdgeAtKey_eq_some old oldInj i p).mpr (Finset.mem_filter.mp mem).2
      rw [found] at some
      contradiction
    rw [empty,Finset.card_empty]
    rfl
  | some p =>
    have same := (graphEdgeAtKey_eq_some old oldInj i p).mp found
    have single : eqs = {p} := by
      ext q
      simp only [eqs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => graphPortKey_injective old oldInj (h.trans same.symm),fun h => h ▸ same⟩
    rw [single,Finset.card_singleton]
    rfl

/-- Native bytes for one singleton fanout, using query-computed addresses. -/
@[no_expose] def graphEdgePayload (k : ℕ) (control port : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 4)) <|
    indexedJoin k (indexedUnaryValue k control) <|
      indexedJoin k (indexedUnaryValue k (smallQuery 1)) (indexedUnaryValue k port)

theorem graphEdgePayload_output (k : ℕ) (control port : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k) :
    indexedOutput k (graphEdgePayload k control port) t r =
      Input.ofList (putGate (.fanout (control.eval t r) [port.eval t r])) := by
  simp only [graphEdgePayload,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,putGate,putList,List.length_cons,List.length_nil,
    Nat.reduceAdd,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

/-- Emit one physical copy clock. The scanner reads actual raw keys in
ascending order. The control resolver receives the candidate key query. -/
@[no_expose] def graphScatterRowSerializer (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth limit : Query) (control : ℕ → Query → Query) : Transducer :=
  let k := limit.outputDegree
  let edge := positionQuery k
  selectedGateRowSerializer limit (graphEdgeAdmitted k bound edge)
    (graphEdgePayload k (control k edge) (indexedGraphPortPosition k bound banks oldWidth retiredWidth edge))

theorem graphScatterRowSerializer_output (second : Bool) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth limit : Query) (control : ℕ → Query → Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (controlExact :
      let t := mergeTape cuts (encodedBanks s.chain name)
      let old := fun x : s.chain.Register => name x.val
      let place := alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)
      ∀ p : GraphPort s.chain, graphPortKey old p < limit.eval t 0 →
        (control limit.outputDegree (positionQuery limit.outputDegree)).eval t (graphPortKey old p) =
          (place (.inr (.inl (graphControlHead second p)))).val) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
    let l := physicalGraphScatter old oldInj place second (limit.eval t 0)
    (graphScatterRowSerializer bound banks oldWidth retiredWidth limit control).output t =
      Input.ofList (putList putGate (l.gates.map GateCode.encode)) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let place : Res s.chain ↪ _ := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let k := limit.outputDegree
  let edge := positionQuery k
  let flag := graphEdgeAdmitted k bound edge
  let ctrl := control k edge
  let port := indexedGraphPortPosition k bound banks oldWidth retiredWidth edge
  let n := limit.eval t 0
  let gate (p : GraphPort s.chain) := GateCode.encode (graphScatterGate place second p)
  let codes (i : Fin n) := ((graphEdgeAtKey old i.val).map gate).toList
  have room (i : Fin n) : i.val < (t.length+2)^k := i.isLt.trans (limit.eval_lt t 0)
  have selected (i : Fin n) : flag.eval t i.val = (decide (codes i ≠ [])).toNat := by
    have pos : edge.eval t i.val = i.val := positionQuery_eval _ _ _ (room i)
    change (graphEdgeAdmitted k bound edge).eval t i.val = _
    rw [graphEdgeAdmitted_eval k bound edge s.chain name inj cuts table hd hro bounded i.val (room i),pos]
    unfold codes
    cases graphEdgeAtKey old i.val <;> rfl
  have atMostOne (i : Fin n) : (codes i).length ≤ 1 := by
    unfold codes
    cases graphEdgeAtKey old i.val <;> simp
  have exactAt (i : Fin n) (nonempty : codes i ≠ []) :
      indexedOutput k (graphEdgePayload k ctrl port) t i.val = Input.ofList ((codes i).flatMap putGate) := by
    cases found : graphEdgeAtKey old i.val with
    | none =>
      exact False.elim (nonempty (by simp [codes,found]))
    | some p =>
      have key := (graphEdgeAtKey_eq_some old oldInj i.val p).mp found
      have pos : edge.eval t i.val = i.val := positionQuery_eval _ _ _ (room i)
      have ctrlVal : ctrl.eval t i.val = (place (.inl (graphControlHead second p))).val := by
        rw [← key]
        exact controlExact p (key ▸ i.isLt)
      have portVal : port.eval t i.val = (place (graphPortRes p)).val :=
        indexedGraphPortPosition_eval k bound banks oldWidth retiredWidth edge s name inj cuts table
          hd hro bounded h rows order bankExact oldExact retExact i.val (room i) p (pos.trans key.symm)
      rw [graphEdgePayload_output _ _ _ _ _ (room i),ctrlVal,portVal]
      simp only [codes,found,Option.map_some,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        gate,graphScatterGate_encode]
  change (selectedGateRowSerializer limit flag (graphEdgePayload k ctrl port)).output t = _
  rw [selectedGateRowSerializer_output limit flag (graphEdgePayload k ctrl port) t codes selected atMostOne exactAt]
  congr 2
  change (List.finRange n).flatMap codes = ((graphEdgesInKeyOrder old n).map (graphScatterGate place second)).map GateCode.encode
  rw [List.map_map,graphEdgesInKeyOrder,List.map_filterMap,← List.map_coe_finRange_eq_range]
  simp only [List.filterMap_map,Function.comp_def]
  exact (List.filterMap_eq_flatMap_toList _ _).symm

theorem graphScatterRowSerializer_workspace (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth limit : Query) (control : ℕ → Query → Query) :
    ∃ C, ∀ n, (graphScatterRowSerializer bound banks oldWidth retiredWidth limit control).workspaceBits n ≤
      C*Nat.clog 2 (n+2) :=
  ⟨_,(graphScatterRowSerializer bound banks oldWidth retiredWidth limit control).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
