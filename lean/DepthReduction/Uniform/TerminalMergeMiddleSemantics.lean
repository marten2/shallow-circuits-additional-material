module

public import DepthReduction.Uniform.TerminalMergeMiddlePhysical

/-! # Exact ket action of the numbered merge middle -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNamedCut TerminalNamedBankEmit HadamardFusion

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

private theorem clocks_execute {W : Type} [DecidableEq W] (as bs : List (Step W))
    (len : as.length = bs.length)
    (eq : ∀ (i : ℕ) {a b}, as[i]? = some a → bs[i]? = some b →
      ∀ ψ, action a ψ = action b ψ) (ψ : Ket W) : execute as ψ = execute bs ψ := by
  induction as generalizing bs ψ with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
      cases bs with
      | nil => simp at len
      | cons b bs =>
          change execute as (action a ψ) = execute bs (action b ψ)
          rw [eq 0 rfl rfl ψ]
          exact ih bs (by simpa using len) (fun i _ _ ha hb => eq (i+1) ha hb) _

/-- On the full merge allocation the numbered phase banks are unchanged,
and the sorted outgoing Hadamards have the same support, including on idle wires. -/
theorem physicalMiddleSteps_execute (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (ψ : Ket (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :
    execute (physicalMiddleSteps s h rows order old inj) ψ =
      execute (((factorChildChain rows).steps.map (retain (mergeEmitter.advance s).spectators)).map
        (renameStep (factorMiddleLayout s h rows order old inj))) ψ := by
  classical
  let d := factorChildChain rows
  let v := (mergeEmitter.advance s).spectators
  let n := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
  let f := factorMiddleLayout s h rows order old inj
  let name := factorPositionCode old
  let numbered := middlePhysicalName s h rows order old inj
  let values := encodedBanks d name
  let cutRows := numericMergeCuts values
  have cutRowsExact : cutRows = (List.range d.banks.length).map fun i =>
      ((d.banks.flatMap List.flatten).filter (d.cut (i+1))).map name := by
    have same := factorChildCuts h rows order old
    change [] :: cutRows = encodedCuts d name at same
    rw [encodedCuts,List.range_succ_eq_map,List.map_cons,List.map_map] at same
    exact (List.cons.inj same).2
  have size : (rankedBanks numbered values).length = d.banks.length := by
    simp [rankedBanks,values,encodedBanks]
  have cutSize : (cutRows.map (List.map numbered)).length = d.banks.length := by
    rw [cutRowsExact]
    simp
  change execute (((rankedBanks numbered values).zip (cutRows.map (List.map numbered))).map
    (reifyStep n)) ψ = _
  apply clocks_execute
  · simp [size,cutSize,ActiveChain.steps_length,d]
  intro i a b ha hb φ
  have hi : i < d.banks.length := by
    simpa [size,cutSize] using (List.getElem?_eq_some_iff.mp ha).1
  let p := d.banks[i]
  let q := d.restrictBank ⟨p,List.getElem_mem hi⟩
  let c := (d.banks.flatMap List.flatten).filter (d.cut (i+1))
  let xy := (p.map (List.map (numbered ∘ name)),c.map (numbered ∘ name))
  have aEq : a = reifyStep n xy := by
    have check : ((rankedBanks numbered values).zip (cutRows.map (List.map numbered)))[i]? =
        some xy := by
      apply List.getElem?_zip_eq_some.mpr
      constructor
      · simp [rankedBanks,values,encodedBanks,List.getElem?_eq_getElem hi,xy,p,List.map_map,
          Function.comp_def]
      · simp [cutRowsExact,List.getElem?_eq_getElem (by simpa using hi :
          i < (List.range d.banks.length).length),xy,c,List.map_map,Function.comp_def]
    rw [List.getElem?_map,check] at ha
    exact (Option.some.inj ha).symm
  have bEq : b = renameStep f (retain v ⟨q,boundary (fun w => d.cut (i+1) w.val)⟩) := by
    rw [List.getElem?_map,retained_step_at d v i (List.getElem?_eq_getElem hi)] at hb
    exact (Option.some.inj hb).symm
  rw [aEq,bEq]
  have placed (w : d.Register) : numbered (name w.val) = (f (Sum.inl w)).val :=
    middlePhysicalName_active s h rows order old inj w
  have bank : (reifyStep n xy).bank = (renameStep f (retain v
      ⟨q,boundary (fun w => d.cut (i+1) w.val)⟩)).bank := by
    have erased : q.map (List.map Subtype.val) = p := restrictBank_erase d _
    change (p.map (List.map (numbered ∘ name))).map (List.filterMap (GateCode.decodeWire n)) =
      (q.map (List.map Sum.inl)).map (List.map f)
    rw [← erased]
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro term member
    clear member
    have decode (w : d.Register) :
        GateCode.decodeWire n (numbered (name w.val)) = some (f (Sum.inl w)) := by
      rw [placed,GateCode.decodeWire,dite_eq_left (show (f (Sum.inl w)).val < n from (f (Sum.inl w)).isLt)]
    induction term with
    | nil => rfl
    | cons w term ih =>
      simp only [List.map_cons,List.filterMap_cons,decode]
      exact congrArg (List.cons (f (Sum.inl w))) ih
  have cut : run [(reifyStep n xy).boundary] (NativeBank.action (reifyStep n xy).bank φ) =
      run [(renameStep f (retain v ⟨q,boundary (fun w => d.cut (i+1) w.val)⟩)).boundary]
        (NativeBank.action (reifyStep n xy).bank φ) := by
    let l := (renameStep f (retain v ⟨q,boundary (fun w => d.cut (i+1) w.val)⟩)).boundary
    have gates : l.gates = ((Finset.univ.filter (fun w : d.Register => d.cut (i+1) w.val)).toList.map
        (fun w => Gate.H (f (Sum.inl w)))) := by
      simp only [l,renameStep,retain,boundary,parallelLayer,idle,Layer.rename,List.map_nil,List.append_nil,
        List.map_map]
      rfl
    apply hadamard_layer_eq
    · change HadamardFusion.Pure (sortedBoundary fun j => decide (j.val ∈ xy.2))
      intro g hg
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
      exact ⟨w,rfl⟩
    · change HadamardFusion.Pure l
      rw [HadamardFusion.Pure,gates]
      intro g hg
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
      exact ⟨f (Sum.inl w),rfl⟩
    · have wireH (ls : List (Fin n)) : wires (ls.map Gate.H) = ls := by
        induction ls with
        | nil => rfl
        | cons a rest ih => simp [wires]
      change (wires (((List.finRange n).filter fun j => decide (j.val ∈ xy.2)).map Gate.H)).toFinset =
        (wires l.gates).toFinset
      rw [gates,show (fun w : d.Register => Gate.H (f (Sum.inl w))) = Gate.H ∘ (fun w => f (Sum.inl w)) from rfl,
        ← List.map_map,wireH,wireH]
      ext j
      simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
        xy,List.mem_map,Function.comp_apply,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ]
      constructor
      · rintro ⟨w,hw,hj⟩
        obtain ⟨mem,cut⟩ := List.mem_filter.mp hw
        let r : d.Register := ⟨w,by simpa only [ActiveChain.wires,List.mem_toFinset] using mem⟩
        exact ⟨r,cut,Fin.ext ((placed r).symm.trans hj)⟩
      · rintro ⟨r,hcut,rfl⟩
        exact ⟨r.val,List.mem_filter.mpr ⟨by
          simpa only [ActiveChain.wires,List.mem_toFinset] using r.property,hcut⟩,placed r⟩
  rw [action,action,← bank]
  exact cut

end

end DepthReduction.Uniform.TerminalMergeReceiver
