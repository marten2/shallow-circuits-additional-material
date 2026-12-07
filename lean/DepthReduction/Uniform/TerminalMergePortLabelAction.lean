module

public import DepthReduction.Uniform.TerminalMergePortLabelSchedule
public import DepthReduction.Uniform.TerminalMergePrepCopyAction

/-! # Exact action of the source-ordered port and label preparation -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput

open TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev PortLabelIndex (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).TelIdx

abbrev PortLabelSite (c : ActiveChain) := Fin (nPairs c * (activeNames c).length)

def portKey (c : ActiveChain) (i : PortLabelSite c) : Option (PortLabelIndex c) :=
  let v := finProdFinEquiv.symm i
  let a := (activeDepthLayout c).symm v.2
  if live : inPair c v.1.val a.val = true then some ⟨v.1,.inl ⟨a,live⟩⟩ else none

def labelKey (c : ActiveChain) (i : PortLabelSite c) : Option (PortLabelIndex c) :=
  let v := finProdFinEquiv.symm i
  let a := (activeDepthLayout c).symm v.2
  if live : inPair c v.1.val a.val = true then
    if y0 : ySide c v.1 ⟨a,live⟩ = .y0 then some ⟨v.1,.inr (.inl ⟨⟨a,live⟩,y0⟩)⟩ else none
  else none

/-- Ports and then labels, in the order of the numbered source scan. -/
def portLabelIndices (c : ActiveChain) : List (PortLabelIndex c) :=
  ((List.finRange _).filterMap (portKey c)) ++ ((List.finRange _).filterMap (labelKey c))

private def sourceSite {c : ActiveChain} : PortLabelIndex c → Option (PortLabelSite c)
  | ⟨J,.inl a⟩ | ⟨J,.inr (.inl ⟨a,_⟩)⟩ => some (finProdFinEquiv (J,activeDepthLayout c a.val))
  | ⟨_,.inr (.inr _)⟩ => none

private theorem portKey_site {c : ActiveChain} {i : PortLabelSite c} {u : PortLabelIndex c}
    (found : portKey c i = some u) : sourceSite u = some i := by
  unfold portKey at found
  dsimp only at found
  split at found
  · cases found
    simp only [sourceSite,Equiv.apply_symm_apply,Prod.eta]
  · contradiction

private theorem labelKey_site {c : ActiveChain} {i : PortLabelSite c} {u : PortLabelIndex c}
    (found : labelKey c i = some u) : sourceSite u = some i := by
  unfold labelKey at found
  dsimp only at found
  split at found
  · split at found
    · cases found
      simp only [sourceSite,Equiv.apply_symm_apply,Prod.eta]
    · contradiction
  · contradiction

private theorem portKey_port {c : ActiveChain} {i : PortLabelSite c} {u : PortLabelIndex c}
    (found : portKey c i = some u) : ∃ J a, u = ⟨J,.inl a⟩ := by
  unfold portKey at found
  dsimp only at found
  split at found
  · cases found; exact ⟨_,_,rfl⟩
  · contradiction

private theorem labelKey_label {c : ActiveChain} {i : PortLabelSite c} {u : PortLabelIndex c}
    (found : labelKey c i = some u) : ∃ J a, u = ⟨J,.inr (.inl a)⟩ := by
  unfold labelKey at found
  dsimp only at found
  split at found
  · split at found
    · cases found; exact ⟨_,_,rfl⟩
    · contradiction
  · contradiction

theorem portLabelIndices_nodup (c : ActiveChain) : (portLabelIndices c).Nodup := by
  unfold portLabelIndices
  apply List.nodup_append'.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro i j u a b
    exact Option.some.inj ((portKey_site a).symm.trans (portKey_site b))
  · apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro i j u a b
    exact Option.some.inj ((labelKey_site a).symm.trans (labelKey_site b))
  · intro u left right
    obtain ⟨_,_,hp⟩ := List.mem_filterMap.mp left
    obtain ⟨_,_,hl⟩ := List.mem_filterMap.mp right
    obtain ⟨j,a,rfl⟩ := portKey_port hp
    obtain ⟨k,b,eq⟩ := labelKey_label hl
    cases (Sigma.mk.inj_iff.mp eq).1
    have contra := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
    cases contra

abbrev PortLabelW {c : ActiveChain} (i : PortLabelIndex c) := (pairData c i.1).TelW i.2

def portLabelNamedPlace (c : ActiveChain) : (Σ i : PortLabelIndex c, PortLabelW i) ↪ Res c :=
  let reassociate : (Σ i : PortLabelIndex c, PortLabelW i) ↪
      (Σ J : Fin (nPairs c), Σ i : (pairData c J).TelIdx, (pairData c J).TelW i) :=
    ⟨fun ⟨⟨J,i⟩,q⟩ => ⟨J,i,q⟩,by
      rintro ⟨⟨J,i⟩,q⟩ ⟨⟨K,j⟩,r⟩ eq
      obtain ⟨rfl,body⟩ := Sigma.mk.inj_iff.mp eq
      have inner := eq_of_heq body
      cases inner
      rfl⟩
  let within : (Σ J : Fin (nPairs c), Σ i : (pairData c J).TelIdx, (pairData c J).TelW i) ↪
      (Σ J : Fin (nPairs c), (pairData c J).PWire) :=
    ⟨fun ⟨J,slot⟩ => ⟨J,(pairData c J).telPlace slot⟩,by
      rintro ⟨J,x⟩ ⟨K,y⟩ eq
      obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp eq
      exact congrArg (Sigma.mk J) ((pairData c J).telPlace.injective (eq_of_heq h))⟩
  reassociate.trans (within.trans (pairPlace c))

def portLabelMember {c : ActiveChain} (i : PortLabelIndex c) : Program (PortLabelW i) :=
  (pairData c i.1).telProg i.2

def portLabelPlaced (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :=
  (portLabelNamedPlace s.chain).trans
    (Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old inj).toEmbedding)

def numberedPortLabelProgram (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :=
  FamilyPreparation.program PortLabelW (portLabelPlaced s h rows order old inj)
    (portLabelIndices s.chain) (portLabelIndices_nodup s.chain) portLabelMember

private theorem flatMap_filterMap {A B C : Type} (ls : List A) (f : A → Option B) (g : B → List C) :
    (ls.filterMap f).flatMap g = ls.flatMap (fun x => (f x).elim [] g) := by
  induction ls with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

private theorem portProg_clock_zero (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) :
    copyClockGates ((pairData c J).portProg a) 0 = (((pairData c J).portProg a).headD idle).gates := by
  cases (pairData c J).portProg a <;> rfl

private theorem portLabelRows (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (j : Fin 5) :
    copyClockGates (numberedPortLabelProgram s h rows order old inj) j.val =
      if h0 : j.val = 0 then
        ((List.finRange _).flatMap (portPrepFirstSiteGates s h rows old inj)) ++
        ((List.finRange _).flatMap (labelPrepSiteGates s h rows order old inj))
      else ((List.finRange _).flatMap (portPrepLaterSiteGates ⟨j.val-1,by omega⟩ s h rows order old inj)) := by
  let c := s.chain
  let p := portLabelPlaced s h rows order old inj
  let f (z : PortLabelIndex c) := (copyClockGates (portLabelMember z) j.val).map
    (Gate.rename (Pair.member PortLabelW p z))
  change copyClockGates (FamilyPreparation.program PortLabelW p (portLabelIndices c) _ portLabelMember)
    j.val = _
  rw [copyClockGates_placedFamily]
  change (portLabelIndices c).flatMap f = _
  rw [portLabelIndices,List.flatMap_append,flatMap_filterMap,flatMap_filterMap]
  have ports (i : PortLabelSite c) :
      (portKey c i).elim [] f =
      if h0 : j.val = 0 then portPrepFirstSiteGates s h rows old inj i
      else portPrepLaterSiteGates ⟨j.val-1,by omega⟩ s h rows order old inj i := by
    let v := (finProdFinEquiv : Fin (nPairs c) × Fin (activeNames c).length ≃ PortLabelSite c).symm i
    let a := (activeDepthLayout c).symm v.2
    by_cases live : inPair c v.1.val a.val = true
    · let y : ActiveY c v.1 := ⟨a,live⟩
      rw [show portKey c i = some ⟨v.1,.inl y⟩ from dite_eq_left live,Option.elim_some]
      by_cases zero : j.val = 0
      · rw [dite_eq_left zero]
        change (copyClockGates ((pairData c v.1).portProg y) j.val).map
          (Gate.rename (placedAlignedTelPort s h rows order old inj v.1 y)) = _
        rw [zero,portProg_clock_zero,alignedPortProg_first]
        unfold portPrepFirstSiteGates
        dsimp only
        rw [dite_eq_left live]
      · rw [dite_eq_right zero]
        change (copyClockGates ((pairData c v.1).portProg y) j.val).map
          (Gate.rename (placedAlignedTelPort s h rows order old inj v.1 y)) = _
        change _ = (if live' : inPair c v.1.val a.val = true then _ else [])
        rw [dite_eq_left live]
        have ind : j.val - 1 + 1 = j.val := by omega
        simp only [copyClockGates,alignedPortLaterGates,ind]
        rfl
    · rw [show portKey c i = none from dite_eq_right live,Option.elim_none]
      split
      · unfold portPrepFirstSiteGates
        dsimp only
        rw [dite_eq_right live]
      · unfold portPrepLaterSiteGates
        dsimp only
        rw [dite_eq_right live]
  have labels (i : PortLabelSite c) : (labelKey c i).elim [] f =
      if j.val = 0 then labelPrepSiteGates s h rows order old inj i else [] := by
    let v := (finProdFinEquiv : Fin (nPairs c) × Fin (activeNames c).length ≃ PortLabelSite c).symm i
    let a := (activeDepthLayout c).symm v.2
    by_cases live : inPair c v.1.val a.val = true
    · let y : ActiveY c v.1 := ⟨a,live⟩
      have key : labelKey c i =
          if y0 : ySide c v.1 y = .y0 then some ⟨v.1,.inr (.inl ⟨y,y0⟩)⟩ else none := by
        unfold labelKey
        dsimp only
        exact dite_eq_left live
      rw [key]
      by_cases on : ySide c v.1 y = .y0
      · rw [dite_eq_left on,Option.elim_some]
        by_cases zero : j.val = 0
        · rw [ite_eq_left zero]
          change (copyClockGates ([⟨[.H ()],by simp⟩] : Program Unit) j.val).map
            (Gate.rename (Pair.member PortLabelW p ⟨v.1,.inr (.inl ⟨y,on⟩)⟩)) = _
          rw [zero]
          change _ = (if _ : inPair c v.1.val a.val = true then _ else [])
          rw [dite_eq_left live]
          change _ = (if y0 : ySide c v.1 y = .y0 then
            [Gate.H (alignedPrepAmbient s h rows order old inj (.inr (labelHeadRes c v.1 y y0)))] else [])
          rw [dite_eq_left on]
          rfl
        · rw [ite_eq_right zero]
          cases hj : j.val with
          | zero => exact (zero hj).elim
          | succ t =>
            change (copyClockGates ([⟨[.H ()],by simp⟩] : Program Unit) j.val).map
              (Gate.rename (Pair.member PortLabelW p ⟨v.1,.inr (.inl ⟨y,on⟩)⟩)) = []
            rw [hj]
            rfl
      · rw [dite_eq_right on,Option.elim_none]
        split
        · change [] = (if _ : inPair c v.1.val a.val = true then _ else [])
          rw [dite_eq_left live]
          change [] = (if y0 : ySide c v.1 y = .y0 then
            [Gate.H (alignedPrepAmbient s h rows order old inj (.inr (labelHeadRes c v.1 y y0)))] else [])
          rw [dite_eq_right on]
        · rfl
    · rw [show labelKey c i = none from dite_eq_right live,Option.elim_none]
      split
      · unfold labelPrepSiteGates
        dsimp only
        rw [dite_eq_right live]
      · rfl
  have empty {A B : Type} (ls : List A) : (ls.flatMap fun _ => ([] : List B)) = [] := by
    induction ls <;> simp_all
  by_cases z : j.val = 0
  · simp only [ports,labels,dite_eq_left z,ite_eq_left z]
    rfl
  · simp only [ports,labels,dite_eq_right z,ite_eq_right z,empty,List.append_nil]
    rfl

/-- The five decoded rows implement the actual port and label subfamily
with exact phase on arbitrary physical kets. -/
theorem portLabelPrepCode_action (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    let code := portLabelPrepCode s h rows order old inj
    ∃ p : Program (Fin code.width), code.decode = some p ∧ depth p = 5 ∧
      ∀ ψ, run p ψ = run (numberedPortLabelProgram s h rows order old inj) ψ := by
  obtain ⟨first,rFirst,dFirst⟩ := portLabelFirstRow_decodes s h rows order old inj
  obtain ⟨p0,r0,d0⟩ := portPrepLaterRow_decodes 0 s h rows order old inj
  obtain ⟨p1,r1,d1⟩ := portPrepLaterRow_decodes 1 s h rows order old inj
  obtain ⟨p2,r2,d2⟩ := portPrepLaterRow_decodes 2 s h rows order old inj
  obtain ⟨p3,r3,d3⟩ := portPrepLaterRow_decodes 3 s h rows order old inj
  let p := [first,p0,p1,p2,p3]
  refine ⟨p,?_,rfl,fun ψ => ?_⟩
  · simp only [p,portLabelPrepCode,CircuitCode.decode,List.mapM_cons,List.mapM_nil,dFirst,d0,d1,d2,d3]
    rfl
  · have memberDepth (z : PortLabelIndex s.chain) (mem : z ∈ portLabelIndices s.chain) :
        depth (portLabelMember z) ≤ 5 := by
      unfold portLabelIndices at mem
      rcases List.mem_append.mp mem with hp | hl
      · obtain ⟨_,_,key⟩ := List.mem_filterMap.mp hp
        obtain ⟨J,a,rfl⟩ := portKey_port key
        change depth ((pairData s.chain J).portProg a) ≤ 5
        unfold portProg
        split
        · exact Nat.le_refl 5
        · change 2 ≤ 5
          decide
      · obtain ⟨_,_,key⟩ := List.mem_filterMap.mp hl
        obtain ⟨J,a,rfl⟩ := labelKey_label key
        exact (by decide : 1 ≤ 5)
    apply copyClockGates_run p _ (FamilyPreparation.program_depth _ _ _ _ _ 5 memberDepth)
    intro i
    have hi : i.val < 5 := i.isLt
    have rowsAt := portLabelRows s h rows order old inj (⟨i.val,hi⟩ : Fin 5)
    change (p[i.val]).gates.Perm (copyClockGates (numberedPortLabelProgram s h rows order old inj) i.val)
    dsimp only at rowsAt
    rw [rowsAt]
    interval_cases q : i.val
    · simpa only [p,q,List.getElem_cons_zero,dite_true] using List.Perm.of_eq rFirst
    · simp only [p,List.getElem_cons_succ,List.getElem_cons_zero,dite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      exact List.Perm.of_eq r0
    · simp only [p,List.getElem_cons_succ,List.getElem_cons_zero,dite_eq_right (by decide : (2 : ℕ) ≠ 0)]
      exact List.Perm.of_eq r1
    · simp only [p,List.getElem_cons_succ,List.getElem_cons_zero,dite_eq_right (by decide : (3 : ℕ) ≠ 0)]
      exact List.Perm.of_eq r2
    · simp only [p,List.getElem_cons_succ,List.getElem_cons_zero,dite_eq_right (by decide : (4 : ℕ) ≠ 0)]
      exact List.Perm.of_eq r3

/-- The actual raw preparation stream is exact on its port and label subfamily. -/
theorem rawPortLabelPrepSerializer_action (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      let code := portLabelPrepCode s h (factorExpandedBanks h) (factorExpandedBanks_perm h)
        (fun x => name x.val) (inj.comp Subtype.val_injective)
      ∃ p : Program (Fin code.width),
        parse ((rawPortLabelPrepSerializer bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name))).toList =
          some code ∧ code.decode = some p ∧ depth p = 5 ∧
        ∀ ψ, run p ψ = run (numberedPortLabelProgram s h (factorExpandedBanks h)
          (factorExpandedBanks_perm h) (fun x => name x.val) (inj.comp Subtype.val_injective)) ψ := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output bound c name inj cuts table hd hro degree
  let rows := factorExpandedBanks h
  let banks := rawExteriorBanks bound
  let code := portLabelPrepCode s h rows (factorExpandedBanks_perm h) old oldInj
  have exactBanks : banks.output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have retired := retiredWidthQuery_eval c name inj cuts table
  have fresh := rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h exactBanks
  have bytes := portLabelPrepSerializer_output bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
    s name inj cuts table hd hro degree h rows (factorExpandedBanks_perm h) exactBanks oldExact fresh retired
  obtain ⟨p,decode,depth,action⟩ := portLabelPrepCode_action s h rows (factorExpandedBanks_perm h) old oldInj
  refine ⟨bs,h,p,?_,decode,depth,action⟩
  change parse ((rawPortLabelPrepSerializer bound oldWidth).output t).toList = some code
  rw [rawPortLabelPrepSerializer,show (portLabelPrepSerializer bound banks oldWidth
    (rawExteriorFreshWidth bound) retiredWidthQuery).output t = Input.ofList code.bits from bytes,
    Input.toList_ofList,parse_bits]

end

end DepthReduction.Uniform.TerminalMergeReceiver
