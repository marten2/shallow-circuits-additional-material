module

public import DepthReduction.Uniform.TerminalMergeRetireLayout
public import DepthReduction.Uniform.TerminalMergeRetireMask
public import DepthReduction.Uniform.TerminalNamedCutEndpoint
public import DepthReduction.Uniform.TerminalMergeScratchAllocation

/-! # Phase-exact native retire initialization from the source allocation -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords TerminalNameFlatten
  TerminalNamedCut TerminalNameRank TerminalSeedSerialize ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries TerminalMergeSchedule TerminalSerializedChain CircuitCode
  HadamardFusion

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def atZero (q : Query) : Query := .reindex q (smallQuery 0)

private theorem atZero_eval (q : Query) (t : Input) (i : ℕ) :
    (atZero q).eval t i = q.eval t 0 := by
  change q.eval t ((smallQuery 0).eval t i) = _
  rw [smallQuery_eval]

private def retiredMaskQuery (k : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) : Query :=
  let loc := positionQuery k
  let old := atZero oldWidth
  let relative := Query.arithAt .sub loc old
  let active := atZero (mergeTagCount true 0 banks)
  let inactive := Query.arithAt .sub (atZero retiredWidth) (atZero (mergeTagCount false 3 banks))
  andQuery (notQuery (lessQuery loc old))
    (chooseQuery (lessQuery relative active) (activeRetireAtQuery k banks relative)
      (lessQuery (.arithAt .sub relative active) inactive))

private def retiredMaskSpec (names : List ℕ) (oldW inactive : ℕ) (j : ℕ) : Bool :=
  if j < oldW then false else
  if j-oldW < names.dedup.length then retireRankAt names (j-oldW)
  else decide (j-oldW-names.dedup.length < inactive)

private theorem retiredMaskQuery_eval (k : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query)
    (t : Input) (values : NamedBanks) (bankExact : banks.output t = nestedNameTape values)
    (j : ℕ) (room : j < (t.length+2)^k) :
    (retiredMaskQuery k banks oldWidth retiredWidth).eval t j =
      (retiredMaskSpec ((flatNames values).filter (hasMergeTag true 0)) (oldWidth.eval t 0)
        (retiredWidth.eval t 0 - (mergeTagCount false 3 banks).eval t 0) j).toNat := by
  let names := (flatNames values).filter (hasMergeTag true 0)
  let loc := positionQuery k
  let old := atZero oldWidth
  let relative := Query.arithAt .sub loc old
  let active := atZero (mergeTagCount true 0 banks)
  let inactive := Query.arithAt .sub (atZero retiredWidth) (atZero (mergeTagCount false 3 banks))
  have pos : loc.eval t j = j := positionQuery_eval k t j room
  have rel : relative.eval t j = j-oldWidth.eval t 0 := by
    change loc.eval t j - old.eval t j = _
    rw [pos,atZero_eval]
  have count : active.eval t j = names.dedup.length := by
    rw [atZero_eval,mergeTagCount_eval _ _ banks t values bankExact]
  have off : inactive.eval t j = retiredWidth.eval t 0 - (mergeTagCount false 3 banks).eval t 0 := by
    change (atZero retiredWidth).eval t j - (atZero (mergeTagCount false 3 banks)).eval t j = _
    rw [atZero_eval,atZero_eval]
  have first : (lessQuery loc old).eval t j = (decide (j < oldWidth.eval t 0)).toNat := by
    rw [lessQuery_eval,pos,atZero_eval]
  have guard : (lessQuery relative active).eval t j = (decide (j-oldWidth.eval t 0 < names.dedup.length)).toNat := by
    rw [lessQuery_eval,rel,count]
  have final : (lessQuery (.arithAt .sub relative active) inactive).eval t j =
      (decide (j-oldWidth.eval t 0-names.dedup.length <
        retiredWidth.eval t 0 - (mergeTagCount false 3 banks).eval t 0)).toNat := by
    rw [lessQuery_eval,off]
    change (decide (relative.eval t j - active.eval t j < _)).toNat = _
    rw [rel,count]
  have head := notQuery_eval (input := t) (pos := j) first
  have live := activeRetireAtQuery_eval k banks relative t values bankExact j room
  rw [rel] at live
  have tail : (chooseQuery (lessQuery relative active) (activeRetireAtQuery k banks relative)
      (lessQuery (.arithAt .sub relative active) inactive)).eval t j =
      (if j-oldWidth.eval t 0 < names.dedup.length then retireRankAt names (j-oldWidth.eval t 0)
        else decide (j-oldWidth.eval t 0-names.dedup.length <
          retiredWidth.eval t 0 - (mergeTagCount false 3 banks).eval t 0)).toNat := by
    rw [chooseQuery_eval _ _ _ _ _ (by rw [guard]; exact Bool.toNat_le _),guard]
    by_cases inActive : j-oldWidth.eval t 0 < names.dedup.length
    · simp [inActive,live]
      rfl
    · simp [inActive,final]
  change (andQuery (notQuery (lessQuery loc old)) _).eval t j = _
  rw [andQuery_eval head tail]
  by_cases side : j < oldWidth.eval t 0 <;> simp [retiredMaskSpec,side,names]

/-- Every Hadamard, including those on unused retire targets, uses
the refined physical chart. Old wires and carried spectators have no gate. -/
def physicalRetireCut (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (i : Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) : Bool :=
  match (retireAmbient s h rows).symm i with
  | .inl _ => false
  | .inr w => isRetRes s.chain w

private theorem activeEntry {A : Type} [DecidableEq A] (ws : List A) {w : A} (inList : w ∈ ws) :
    ws.idxOf w < ws.length ∧ ws[ws.idxOf w]? = some w :=
  ⟨List.idxOf_lt_length_of_mem inList,List.getElem?_idxOf inList⟩

set_option maxHeartbeats 450000 in
private theorem retiredMaskSpec_physical (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ)
    (inj : Function.Injective old)
    (i : Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) :
    let names := (flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old))).filter (hasMergeTag true 0)
    retiredMaskSpec names ((activeNames s.chain).length + Fintype.card s.spectators.Wire)
      (Fintype.card (RetT s.chain) - ((retireRoster rows).filter (isRetRes s.chain)).length) i.val =
      physicalRetireCut s h rows i := by
  let names := (flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old))).filter (hasMergeTag true 0)
  let oldW := (activeNames s.chain).length + Fintype.card s.spectators.Wire
  let e := retireAmbient s h rows
  have chart : names.dedup = (retireRoster rows).map (fun w => factorPositionCode old (.inr w)) :=
    retireRoster_codes rows old inj
  have count : names.dedup.length = (retireRoster rows).length := by rw [chart,List.length_map]
  have iEq := congrArg Fin.val (e.apply_symm_apply i)
  change retiredMaskSpec names oldW _ i.val = physicalRetireCut s h rows i
  cases loc : e.symm i with
  | inl v =>
    rw [loc] at iEq
    change (retainedLayout s.chain s.spectators (Fintype.equivFin _) v).val = i.val at iEq
    have low : i.val < oldW := iEq ▸ (retainedLayout s.chain s.spectators (Fintype.equivFin _) v).isLt
    simp [retiredMaskSpec,low,physicalRetireCut,e,loc]
  | inr w =>
    rw [loc] at iEq
    change oldW+(retireFreshNumbering h rows w).val = i.val at iEq
    have upper : ¬ i.val < oldW := by omega
    have localIndex : i.val-oldW = (retireFreshNumbering h rows w).val := by omega
    change _ = (match e.symm i with | .inl _ => false | .inr w => isRetRes s.chain w)
    rw [loc,retiredMaskSpec,ite_eq_right upper,localIndex,count]
    change _ = isRetRes s.chain (show Res s.chain from w)
    by_cases live : resourceRelabel h (show Res s.chain from w) ∈ retireRoster rows
    · have rank := retireFreshNumbering_active h rows (show Res s.chain from w) live
      obtain ⟨inside,entry⟩ := @activeEntry (Res s.chain) (Merge.decRes s.chain)
        (retireRoster rows) (resourceRelabel h (show Res s.chain from w)) live
      have atPrefix : (retireFreshNumbering h rows w).val < (retireRoster rows).length := rank ▸ inside
      rw [ite_eq_left atPrefix,retireRankAt,chart,List.getElem?_map,rank,entry]
      simp only [Option.map_some,Option.getD_some,factorPositionCode_isRet,resourceRelabel_isRet]
    · obtain ⟨off,criterion⟩ := retireFreshNumbering_off h rows (show Res s.chain from w) live
      rw [ite_eq_right (not_lt.mpr off)]
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans criterion)

/-- Generate the clock from fixed width queries and emitted factor banks. -/
@[no_expose] def retireLayerSerializer (banks : Transducer) (oldWidth freshWidth retiredWidth : Query) : Transducer :=
  let width := Query.addLengths oldWidth freshWidth
  hadamardRowSerializer.comp ⟨width,retiredMaskQuery width.outputDegree banks oldWidth retiredWidth⟩

set_option maxHeartbeats 480000 in
theorem retireLayerSerializer_output (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ)
    (inj : Function.Injective old) (banks : Transducer) (oldWidth freshWidth retiredWidth : Query) (t : Input)
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (oldExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (freshExact : freshWidth.eval t 0 = Fintype.card (Res s.chain))
    (retiredExact : retiredWidth.eval t 0 = Fintype.card (RetT s.chain)) :
    (retireLayerSerializer banks oldWidth freshWidth retiredWidth).output t =
      Input.ofList (putList putGate (sortedBoundaryRow (physicalRetireCut s h rows))) := by
  let n := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
  let width := Query.addLengths oldWidth freshWidth
  let mask : Transducer := ⟨width,retiredMaskQuery width.outputDegree banks oldWidth retiredWidth⟩
  let ranks := ((List.finRange n).filter (physicalRetireCut s h rows)).map Fin.val
  have size : (mask.output t).length = n := by
    change oldWidth.eval t 0 + freshWidth.eval t 0 = _
    rw [oldExact,freshExact]
  have cap : n < (t.length+2)^width.outputDegree := size ▸ width.eval_lt t 0
  have output : mask.output t = cutMask n ranks := by
    apply Input.eq_of_read size
    intro j
    by_cases fit : j < n
    · rw [Input.read,dite_eq_left (size.symm ▸ fit)]
      change ((retiredMaskQuery width.outputDegree banks oldWidth retiredWidth).eval t j).testBit 0 =
        (cutMask n ranks).read j
      rw [retiredMaskQuery_eval _ _ _ _ _ _ bankExact j (fit.trans cap),oldExact,retiredExact,
        activeRetireCount_eval rows old inj banks t bankExact,retiredMaskSpec_physical s h rows old inj ⟨j,fit⟩]
      have rank : j ∈ ranks ↔ physicalRetireCut s h rows ⟨j,fit⟩ = true := by
        simp only [ranks,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
        constructor
        · rintro ⟨a,yes,ha⟩
          exact (show a = (⟨j,fit⟩ : Fin n) from Fin.ext ha) ▸ yes
        · exact fun on => ⟨⟨j,fit⟩,on,rfl⟩
      change ((physicalRetireCut s h rows ⟨j,fit⟩).toNat).testBit 0 =
        if _ : j < n then decide (j ∈ ranks) else false
      rw [dite_eq_left fit,decide_eq_decide.mpr rank]
      have bit (b : Bool) : b.toNat.testBit 0 = decide (b = true) := by cases b <;> rfl
      exact bit _
    · have off : ¬ j < (mask.output t).length := size ▸ fit
      rw [Input.read,dite_eq_right off]
      change false = if _ : j < n then decide (j ∈ ranks) else false
      rw [dite_eq_right fit]
  change (hadamardRowSerializer.comp mask).output t = _
  rw [Transducer.comp_output,output,hadamardRowSerializer_output,hadamardRow_sorted]
  congr 2
  apply congrArg sortedBoundaryRow
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,ranks,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  constructor
  · rintro ⟨a,yes,ha⟩
    exact (show a = j from Fin.ext ha) ▸ yes
  · exact fun yes => ⟨j,yes,rfl⟩

attribute [local instance] Merge.decRes

/-- Sorting the emitted Hadamards induces no scalar phase. -/
theorem retireLayer_action (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (ψ : Ket (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :
    run [sortedBoundary (physicalRetireCut s h rows)] ψ =
      run [@Layer.rename (Res s.chain) _ (Merge.decRes s.chain) _
        (Function.Embedding.inr.trans (retireAmbient s h rows).toEmbedding) (retLayer s.chain)] ψ := by
  let e := retireAmbient s h rows
  let place : Res s.chain ↪ _ := Function.Embedding.inr.trans e.toEmbedding
  let fresh := (Finset.univ.filter (fun w : Res s.chain => isRetRes s.chain w)).toList
  have gates : ((retLayer s.chain).rename place).gates = (fresh.map place).map Gate.H := by
    change (fresh.map Gate.H).map (Gate.rename place) = _
    simp only [List.map_map,Function.comp_def]
    rfl
  change run [sortedBoundary (physicalRetireCut s h rows)] ψ = run [(retLayer s.chain).rename place] ψ
  apply hadamard_layer_eq
  · intro g gmem
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp gmem
    exact ⟨w,rfl⟩
  · intro g gmem
    rw [gates] at gmem
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp gmem
    exact ⟨w,rfl⟩
  · have wires_of_H {W : Type} [DecidableEq W] (ws : List W) : wires (ws.map Gate.H) = ws := by
      induction ws with
      | nil => rfl
      | cons w tail ih => simp [wires,ih]
    simp only [sortedBoundary,gates,wires_of_H]
    ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,List.mem_map,
      fresh,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ]
    constructor
    · intro yes
      cases loc : e.symm i with
      | inl v => simp [physicalRetireCut,e,loc] at yes
      | inr w =>
        refine ⟨w,?_,?_⟩
        · simpa [physicalRetireCut,e,loc] using yes
        · change e (.inr w) = i
          rw [← loc,Equiv.apply_symm_apply]
    · rintro ⟨w,on,rfl⟩
      unfold physicalRetireCut
      change (match e.symm (e (.inr w)) with
        | .inl _ => false
        | .inr r => isRetRes s.chain r) = true
      rw [Equiv.symm_apply_apply]
      exact on

theorem retireLayerSerializer_workspace (banks : Transducer) (oldWidth freshWidth retiredWidth : Query) :
    ∃ C, ∀ n, (retireLayerSerializer banks oldWidth freshWidth retiredWidth).workspaceBits n ≤
      C*Nat.clog 2 (n+2) :=
  ⟨_,(retireLayerSerializer banks oldWidth freshWidth retiredWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
