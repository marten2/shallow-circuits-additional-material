module

public import DepthReduction.Uniform.TerminalMergeCollectedPhysicalSource
public import DepthReduction.Uniform.TerminalMergeOriginWalk

/-! # Exact globally numbered source bytes for one collected entry -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalOrdinaryElimination TerminalNameRank TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  SerializedCircuitRoute

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

private def retainedOrdinal (s : RoundState) (x : s.old.Wire) : ℕ :=
  (retainedLayout s.chain s.spectators (Fintype.equivFin _) x).val

private theorem retainedOrdinal_cast (s t : RoundState) (e : s = t) (x : s.old.Wire) :
    retainedOrdinal s x = retainedOrdinal t ((Equiv.cast (congrArg (fun w : RoundState => w.old.Wire) e)) x) := by
  cases e
  rfl

private theorem activeDepthLayout_cast_symm {c d : ActiveChain} (e : c = d) (r : c.Register) :
    (activeDepthLayout d).symm (Fin.cast (congrArg (fun c : ActiveChain => (activeNames c).length) e)
      ((activeDepthLayout c) r)) = (Equiv.cast (congrArg ActiveChain.Register e)) r := by
  cases e
  exact (activeDepthLayout c).symm_apply_apply r

private theorem ordinaryOriginChildWire_active {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : ℕ)
    (r : (ordinaryRoundOriginOperand p ord (i+1)).state.chain.Register) :
    let c := ordinaryOriginChildChain p ord i
    let e := (ordinaryRoundOriginStep p ord i).sameChain
    let j := Fin.cast (congrArg (fun c : ActiveChain => (activeNames c).length) e) ((activeDepthLayout _) r)
    ordinaryOriginChildWire p ord i ((activeDepthLayout c).symm j) = .inl r := by
  intro c e j
  unfold ordinaryOriginChildWire
  rw [activeDepthLayout_cast_symm e r]
  exact congrArg Sum.inl ((Equiv.cast (congrArg ActiveChain.Register e)).symm_apply_apply r)

private theorem ordinaryRecord_active {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : ℕ)
    (r : (ordinaryRoundOriginOperand p ord (i+1)).state.chain.Register) :
    OriginWalk.record p ord i ((activeDepthLayout _) r) =
      ordinarySuccessorOriginRecord p ord i (ordinarySuccessorOriginEmbedding p ord i (.inl r)) := by
  let c := ordinaryOriginChildChain p ord i
  let e := (ordinaryRoundOriginStep p ord i).sameChain
  let rank := (activeDepthLayout (ordinaryRoundOriginOperand p ord (i+1)).state.chain) r
  let j := Fin.cast (congrArg (fun c : ActiveChain => (activeNames c).length) e) rank
  have entry : OriginWalk.record p ord i rank = ordinarySuccessorOriginRecord p ord i
      (ordinarySuccessorOriginEmbedding p ord i (ordinaryOriginChildWire p ord i ((activeDepthLayout c).symm j))) := by
    change (ordinaryRoundOriginRecords p ord i)[(OriginWalk.tableIndex p ord i rank).val] = _
    simp only [ordinaryRoundOriginRecords,List.getElem_map,List.getElem_finRange]
    rfl
  rw [entry,ordinaryOriginChildWire_active]

private theorem ordinaryDenseOldPort_witness {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k)
    (w : (ordinaryPreparationSet p ord k i).state.old.Wire) :
    let root := Input.ofList (encode p).bits
    let ops := ordinaryPreparationSet p ord k
    let placed := collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i) (.inl w)
    ∃ v : Fin (ordinaryCollectedDenseWidth p ord k),
      ordinaryDenseCollectedChart p ord k v = placed ∧
      ∀ (q : Query) cursor, q.eval root cursor = retainedOrdinal (ops i).state w →
        (ordinaryDenseOldPort k i.val q).eval root cursor = v.val := by
  rcases i with ⟨i,hi⟩
  cases i with
  | zero =>
    intro root ops placed
    let e := ordinarySeedOldChart p ord hi
    cases h : e w with
    | inr empty => exact empty.elim
    | inl a =>
      let r := activeDepthLayout (ordinaryBodyState p).chain a
      have hw : w = e.symm (.inl a) := (e.symm_apply_apply w).symm.trans (congrArg e.symm h)
      refine ⟨ordinaryDenseSeedPort p ord k r,?_,?_⟩
      · change _ = collectedRoundFrame ops n ⟨0,hi⟩ (ordinaryCollectedRoundOrigins p ord k ⟨0,hi⟩) (.inl w)
        rw [hw]
        exact ordinaryDensePlacement_seed p ord k hi a
      · intro q cursor atRank
        have same : (ops ⟨0,hi⟩).state = ordinaryBodyState p := by
          simp only [ops,ordinaryPreparationSet,compactMergeRun_zero]
          rfl
        have num : retainedOrdinal (ops ⟨0,hi⟩).state w = r.val := by
          rw [retainedOrdinal_cast _ _ same]
          change retainedOrdinal (ordinaryBodyState p) (e w) = _
          rw [h]
          rfl
        rw [ordinaryDenseOldPort_seed_eval p ord,atRank,num,ordinaryDenseSeedPort_val]
  | succ i =>
    intro root ops placed
    let a := ops ⟨i,by omega⟩
    let b := ops ⟨i+1,hi⟩
    rcases w with r | dead
    · let qrank := activeDepthLayout b.state.chain r
      let atWord := OriginWalk.tableIndex p ord i qrank
      have word : (ordinaryRoundOriginRecords p ord i)[atWord.val] =
          ordinarySuccessorOriginRecord p ord i (ordinarySuccessorOriginEmbedding p ord i (.inl r)) :=
        ordinaryRecord_active p ord i r
      have ordinal : retainedOrdinal b.state (.inl r) = atWord.val := rfl
      rcases ordinarySuccessorOrigin_live p ord i (.inl r) with ⟨u,origin,_⟩ | ⟨u,origin⟩
      · let parent : Fin k := ⟨i,by omega⟩
        let fresh := a.extracted.fresh u
        have key : ((ordinaryRoundOriginRecords p ord i)[atWord.val]).unpair = (1,fresh.val) := by
          rw [word,origin,ordinarySuccessorOriginRecord,Nat.unpair_pair]
          exact congrArg (fun e => (1,(e u).val)) (ordinaryOriginResourceRank p ord i).symm
        refine ⟨ordinaryDenseResourcePort p ord k parent fresh,
          ordinaryDensePlacement_previous_resource p ord k i hi (.inl r) u origin,?_⟩
        intro q cursor atRank
        have req : q.eval root cursor = atWord.val := atRank.trans ordinal
        rw [ordinaryDenseOldPort_succ_eval p ord k i q cursor atWord req,key,ite_eq_left rfl,
          ordinaryPermanentOffset_eval p ord parent,ordinaryDenseResourcePort_val]
      · let parent : Fin k := ⟨i,by omega⟩
        have key : ((ordinaryRoundOriginRecords p ord i)[atWord.val]).unpair = (2,u.val) := by
          rw [word,origin,ordinarySuccessorOriginRecord,Nat.unpair_pair]
        refine ⟨ordinaryDenseCopyPort p ord k parent u,
          ordinaryDensePlacement_previous_copy p ord k i hi (.inl r) u origin,?_⟩
        intro q cursor atRank
        have req : q.eval root cursor = atWord.val := atRank.trans ordinal
        rw [ordinaryDenseOldPort_succ_eval p ord k i q cursor atWord req,key,ite_eq_right (by decide : (2 : ℕ) ≠ 1),
          ordinaryCopyOffset_eval p ord,ordinaryDenseCopyPort_val]
    · exact dead.elim

/-- Every gate wire address has a dense physical destination that
commutes with the checked collected placement. Invalid query coordinates
produce zero, which is outside the actual gate-field lookup path. -/
theorem ordinaryDenseEntryEmbedding {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) (emitter : Transducer)
    {src : Program (Fin (CanonicalMergeOldWidth (ordinaryPreparationSet p ord k i).state))}
    (parsed : read (emitter.output (Input.ofList (encode p).bits)).toList =
      some ⟨CanonicalMergeOldWidth (ordinaryPreparationSet p ord k i).state,src⟩) :
    let root := Input.ofList (encode p).bits
    let ops := ordinaryPreparationSet p ord k
    let a := ops i
    let N := CanonicalMergeOldWidth a.state
    let place := collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord k i)
    ∃ e : Fin N ↪ Fin (ordinaryCollectedDenseWidth p ord k),
      (∀ j, ordinaryDenseCollectedChart p ord k (e j) = place j) ∧
      ∀ (q : Query) (cursor : ℕ),
        (ordinaryDenseRoutePort emitter k i.val q).eval root cursor =
          if h : q.eval root cursor < N then (e ⟨q.eval root cursor,h⟩).val else 0 := by
  intro root ops a N place
  let chart := a.extractionBase a.extracted.fresh
  have localWidth (cursor : ℕ) : (declaredCircuitWidth emitter).eval root cursor = N :=
    declaredCircuitWidth_eval _ _ src parsed _
  have oldWidth (cursor : ℕ) : (ordinaryNumberedRoundQuery exteriorOldCount i.val).eval root cursor = a.localOldWidth := by
    rw [ordinaryNumberedRoundQuery_eval]
    exact PreparationWidthField.exteriorOld.eval_operand p ord i
  have each (z : Fin N) : ∃ v : Fin (ordinaryCollectedDenseWidth p ord k),
      ordinaryDenseCollectedChart p ord k v = place z ∧
      ∀ (q : Query) cursor, q.eval root cursor = z.val →
        (ordinaryDenseRoutePort emitter k i.val q).eval root cursor = v.val := by
    have shape := chart.apply_symm_apply z
    cases side : chart.symm z with
    | inl w =>
      rw [side] at shape
      obtain ⟨v,atChart,action⟩ := ordinaryDenseOldPort_witness p ord i w
      refine ⟨v,?_,?_⟩
      · rw [← shape]
        change ordinaryDenseCollectedChart p ord k v =
          collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i) (chart.symm (chart (.inl w)))
        rw [Equiv.symm_apply_apply]
        exact atChart
      · intro q cursor atWire
        have rank : z.val = retainedOrdinal a.state w := (congrArg Fin.val shape).symm
        have old : z.val < a.localOldWidth :=
          rank ▸ (retainedLayout a.state.chain a.state.spectators (Fintype.equivFin _) w).isLt
        rw [ordinaryDenseRoutePort_eval,atWire,localWidth,oldWidth,ite_eq_left z.isLt,ite_eq_left old]
        exact action q cursor (atWire.trans rank)
    | inr r =>
      rw [side] at shape
      let fresh := a.extracted.fresh r
      refine ⟨ordinaryDenseResourcePort p ord k i fresh,?_,?_⟩
      · rw [ordinaryDenseCollectedChart_resource,← shape]
        exact (collectedRoundPlacement_resource ops n i (ordinaryCollectedRoundOrigins p ord k i) r).symm
      · intro q cursor atWire
        have rank : z.val = a.localOldWidth + fresh.val := (congrArg Fin.val shape).symm
        rw [ordinaryDenseRoutePort_eval,atWire,localWidth,oldWidth,ite_eq_left z.isLt,rank,
          ite_eq_right (by omega),ordinaryPermanentOffset_eval p ord i,ordinaryDenseResourcePort_val]
        omega
  let e : Fin N ↪ Fin (ordinaryCollectedDenseWidth p ord k) :=
    ⟨fun z => Classical.choose (each z),fun x y eq => by
      apply place.injective
      rw [← (Classical.choose_spec (each x)).1,← (Classical.choose_spec (each y)).1]
      exact congrArg (ordinaryDenseCollectedChart p ord k) eq⟩
  refine ⟨e,fun z => (Classical.choose_spec (each z)).1,?_⟩
  intro q cursor
  by_cases inside : q.eval root cursor < N
  · rw [dite_eq_left inside]
    exact (Classical.choose_spec (each ⟨q.eval root cursor,inside⟩)).2 q cursor rfl
  · rw [ordinaryDenseRoutePort_eval,localWidth,ite_eq_right inside,dite_eq_right inside]

/-- Any local emitter on the actual round chart can reuse the same
source-derived relocation, including an independently scheduled entry. -/
theorem ordinaryDenseEmitterRoute_read {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) (emitter : Transducer)
    {src : Program (Fin (CanonicalMergeOldWidth (ordinaryPreparationSet p ord k i).state))}
    (parsed : read (emitter.output (Input.ofList (encode p).bits)).toList =
      some ⟨CanonicalMergeOldWidth (ordinaryPreparationSet p ord k i).state,src⟩) :
    let root := Input.ofList (encode p).bits
    let ops := ordinaryPreparationSet p ord k
    let old := ordinaryCollectedRoundOrigins p ord k i
    let N := CanonicalMergeOldWidth (ops i).state
    let W := ordinaryCollectedDenseWidth p ord k
    ∃ e : Fin N ↪ Fin W,
      read ((routeCircuit emitter (ordinaryDenseWidthQuery k) (ordinaryDenseRoutePort emitter k i.val)).output root).toList =
        some ⟨W,src.map (Layer.rename e)⟩ ∧
      e.trans (ordinaryDenseCollectedChart p ord k) = collectedRoundPlacement ops n i old := by
  intro root ops old N W
  obtain ⟨e,chart,queries⟩ := ordinaryDenseEntryEmbedding p ord i emitter parsed
  let addr := fun j : ℕ => if fit : j < N then (e ⟨j,fit⟩).val else 0
  obtain ⟨clocks,bytes,decoded⟩ := decodedWidthSource _ root src parsed
  have fits (j : ℕ) (_ : j < (CircuitCode.mk N clocks).bits.length) : addr j ≤ W := by
    dsimp only [addr]
    split
    · exact (e _).isLt.le
    · omega
  have agree (j : Fin N) : addr j.val = (e j).val := by
    have eta : (⟨j.val,j.isLt⟩ : Fin N) = j := Fin.ext rfl
    simp only [addr,dite_eq_left j.isLt,eta]
  refine ⟨e,?_,Function.Embedding.ext chart⟩
  exact routeCircuit_read _ _ _ root (CircuitCode.mk N clocks) W addr src e bytes
    (ordinaryDenseWidthQuery_eval p ord k) queries fits agree decoded

/-- The complete globally relocated circuit bytes come from the ordinary
source, with no supplied address table. The code is indexed by the
selected family length and round. -/
theorem ordinaryDenseEntryEmitter_read {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) :
    let root := Input.ofList (encode p).bits
    let ops := ordinaryPreparationSet p ord k
    let old := ordinaryCollectedRoundOrigins p ord k i
    let N := CanonicalMergeOldWidth (ops i).state
    let W := ordinaryCollectedDenseWidth p ord k
    ∃ (src : Program (Fin N)) (e : Fin N ↪ Fin W),
      read ((ordinaryLocalEntryEmitter i.val).output root).toList = some ⟨N,src⟩ ∧
      read ((ordinaryDenseEntryEmitter k i.val).output root).toList = some ⟨W,src.map (Layer.rename e)⟩ ∧
      (∀ j, ordinaryDenseCollectedChart p ord k (e j) = collectedRoundPlacement ops n i old j) ∧
      let placed := src.map (Layer.rename (e.trans (ordinaryDenseCollectedChart p ord k)))
      CliffordProgram placed ∧ ∀ ξ, run placed ξ = run (collectedEntryProgram ops n i old) ξ := by
  intro root ops old N W
  obtain ⟨src,parsed,alphabet,act⟩ := ordinaryLocalEntryEmitter_read p ord i
  obtain ⟨e,readRouted,placed⟩ := ordinaryDenseEmitterRoute_read p ord i (ordinaryLocalEntryEmitter i.val) parsed
  refine ⟨src,e,parsed,?_,?_,?_⟩
  · rw [ordinaryDenseEntryEmitter_eq]
    exact readRouted
  · intro j
    exact DFunLike.congr_fun placed j
  · rw [placed]
    exact ⟨alphabet,act⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
