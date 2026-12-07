module

public import DepthReduction.Uniform.TerminalMergeAroundChild
public import DepthReduction.Uniform.TerminalMergeChildCopyEmit

/-! # The source-emitted merge exteriors use only native Clifford gates -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalMergeChildElimination

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private def CliffordRows (clocks : List (List GateCode)) : Prop :=
  ∀ row ∈ clocks, ∀ j, GateCode.T j ∉ row

private theorem cliffordRows_append {p q : List (List GateCode)} (hp : CliffordRows p) (hq : CliffordRows q) :
    CliffordRows (p ++ q) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hp r) (hq r)

private theorem cliffordRows_sortedBoundary {n : ℕ} (cut : Fin n → Bool) :
    CliffordRows [sortedBoundaryRow cut] := by
  intro row h j g
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨i,_,absurd⟩ := List.mem_map.mp g
  cases absurd

private theorem cliffordRows_exteriorSites (outgoing : Bool) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (old : s.chain.Register → ℕ) (oldInj : Function.Injective old) :
    CliffordRows ((List.finRange _).flatMap (exteriorSiteClocks outgoing s h rows old oldInj)) := by
  intro row hr
  obtain ⟨site,_,used⟩ := List.mem_flatMap.mp hr
  cases outgoing
  · simp only [exteriorSiteClocks,Bool.false_eq_true,ite_false] at used
    split at used
    · simp [exteriorBellSiteClocks] at used
      rcases used with rfl | rfl <;> simp
    · simp at used
  · simp only [exteriorSiteClocks,ite_true] at used
    let J := (finProdFinEquiv.symm site).1
    let a := (activeDepthLayout s.chain).symm (finProdFinEquiv.symm site).2
    let pick := outAt s.chain J a
    change row ∈ pick.elim [] (exteriorSwapSiteClocks s h rows old oldInj J) at used
    cases hp : pick with
    | none => simp only [hp,Option.elim_none,List.not_mem_nil] at used
    | some a =>
      rw [hp,Option.elim_some] at used
      simp only [exteriorSwapSiteClocks,List.mem_cons,List.mem_nil_iff,or_false] at used
      rcases used with rfl | rfl | rfl <;> simp

private theorem cliffordRows_numberedExtraction {A R : Type} [DecidableEq A] [DecidableEq R]
    {n : ℕ} (e : A ⊕ R ≃ Fin n) (axes : List (ExtractionClifford.Axis A R)) :
    CliffordRows (numberedExtractionClocks e axes) := by
  intro row hr
  obtain ⟨axis,_,used⟩ := List.mem_flatMap.mp hr
  cases hb : axis.x
  · simp [extractionAxisClocks,hb] at used
    rcases used with rfl | rfl | rfl <;> simp
  · simp [extractionAxisClocks,hb] at used
    rw [used]
    simp

private theorem exteriorSites_clockBound (outgoing : Bool) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (old : s.chain.Register → ℕ) (oldInj : Function.Injective old) :
    ((List.finRange _).flatMap (exteriorSiteClocks outgoing s h rows old oldInj)).length ≤
      (nPairs s.chain * (activeNames s.chain).length) * (if outgoing then 3 else 2) := by
  have total := Width.length_flatMap_le (List.finRange (nPairs s.chain * (activeNames s.chain).length))
    (exteriorSiteClocks outgoing s h rows old oldInj) (if outgoing then 3 else 2)
  rw [List.length_finRange] at total
  apply total
  intro site _
  cases outgoing
  · simp only [exteriorSiteClocks,Bool.false_eq_true,ite_false]
    split <;> simp [exteriorBellSiteClocks]
  · simp only [exteriorSiteClocks,ite_true]
    let J := (finProdFinEquiv.symm site).1
    let a := (activeDepthLayout s.chain).symm (finProdFinEquiv.symm site).2
    let pick := outAt s.chain J a
    change (pick.elim [] (exteriorSwapSiteClocks s h rows old oldInj J)).length ≤ 3
    cases pick <;> simp [exteriorSwapSiteClocks]

private theorem numberedExtraction_clockBound {A R : Type} [DecidableEq A] [DecidableEq R]
    {n : ℕ} (e : A ⊕ R ≃ Fin n) (axes : List (ExtractionClifford.Axis A R)) :
    (numberedExtractionClocks e axes).length ≤ axes.length * 3 := by
  apply Width.length_flatMap_le
  intro axis _
  cases axis.x <;> simp [extractionAxisClocks]

private theorem putClockList_injective :
    Function.Injective (putList (putList putGate)) := by
  intro a b eq
  have parseEq := congrArg (fun l => parse (putNat 0 ++ l)) eq
  change parse (CircuitCode.mk 0 a).bits = parse (CircuitCode.mk 0 b).bits at parseEq
  rw [parse_bits,parse_bits,Option.some.injEq] at parseEq
  exact congrArg CircuitCode.clocks parseEq

private theorem clifford_of_encodedRows {n : ℕ} (p : Program (Fin n)) (all : CliffordRows (encode p).clocks) :
    CliffordProgram p := by
  intro l hl g hg
  cases g <;> try rfl
  rename_i a
  exact (all (l.gates.map GateCode.encode) (List.mem_map_of_mem hl) a.val
    (List.mem_map_of_mem hg)).elim

/-- Gate-alphabet contract for the actual source-emitted entry and exit.
Both programs can be put in the collected Clifford segments without moving
any non-Clifford preparation rows into those segments. -/
theorem emittedMergeExterior_cliffords (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {n m : ℕ} (entry : Program (Fin n)) (leave : Program (Fin m))
    (entryBytes : (rawEnterSerializer bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList (putList putGate) (encode entry).clocks))
    (leaveBytes : (rawLeaveSerializer bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList (putList putGate) (encode leave).clocks)) :
    let sites := nPairs s.chain * (activeNames s.chain).length
    let axes := (List.finRange sites).flatMap (extractionSiteAxes s.chain s.spectators.Wire)
    (CliffordProgram entry ∧ depth entry ≤ 1 + sites*2) ∧
      (CliffordProgram leave ∧ depth leave ≤ 1 + sites*3 + axes.length*3) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun a => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  constructor
  · obtain ⟨bs,h,bytes⟩ := rawEnterSerializer_output bound oldWidth s name inj cuts table hd hro degree oldExact
    let rows := factorExpandedBanks h
    let cut := physicalInputRoutingCut s h rows old oldInj
    let clocks := sortedBoundaryRow cut :: (List.finRange _).flatMap (exteriorSiteClocks false s h rows old oldInj)
    have clockEq : (encode entry).clocks = clocks := by
      apply putClockList_injective
      have eq := congrArg Input.toList (entryBytes.symm.trans bytes)
      simpa only [Input.toList_ofList] using eq
    constructor
    · apply clifford_of_encodedRows entry
      rw [clockEq]
      exact cliffordRows_append (cliffordRows_sortedBoundary cut) (cliffordRows_exteriorSites false s h rows old oldInj)
    · have dep := exteriorSites_clockBound false s h rows old oldInj
      simp only [Bool.false_eq_true,ite_false] at dep
      have size : (encode entry).clocks.length = depth entry := by simp [encode,depth]
      rw [← size,clockEq]
      simp only [clocks,List.length_cons] at *
      omega
  · obtain ⟨bs,h,bytes⟩ := rawPreSerializer_output bound oldWidth s name inj cuts table hd hro degree oldExact
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let cut := physicalOutputHadamardCut s h rows order old oldInj
    let pre := sortedBoundaryRow cut :: (List.finRange _).flatMap (exteriorSiteClocks true s h rows old oldInj)
    obtain ⟨cs,g,symbolic⟩ := rawMergedBanks_output bound c name inj cuts table hd hro degree
    let rows' := factorExpandedBanks g
    let order' := factorExpandedBanks_perm g
    let banks := rawExteriorBanks bound
    have bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows') (factorPositionCode old)) := by
      rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
      exact factorPhysicalBanks_output old oldInj g
    let e := selectedExtractionAmbient s g rows' order' old oldInj
    let axes := (List.finRange _).flatMap (extractionSiteAxes c s.spectators.Wire)
    let rest := numberedExtractionClocks e axes
    have tail := rawSelectedExtractionClockList_output bound banks oldWidth retiredWidthQuery
      s name inj cuts table hd hro degree g rows' order' bankExact oldExact (retiredWidthQuery_eval c name inj cuts table)
    have full : (rawLeaveSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (pre ++ rest)) :=
      countedClockAppend_output _ _ t pre rest bytes tail
    have clockEq : (encode leave).clocks = pre ++ rest := by
      apply putClockList_injective
      have eq := congrArg Input.toList (leaveBytes.symm.trans full)
      simpa only [Input.toList_ofList] using eq
    constructor
    · apply clifford_of_encodedRows leave
      rw [clockEq]
      exact cliffordRows_append
        (cliffordRows_append (cliffordRows_sortedBoundary cut) (cliffordRows_exteriorSites true s h rows old oldInj))
        (cliffordRows_numberedExtraction e axes)
    · have preDep := exteriorSites_clockBound true s h rows old oldInj
      simp only [ite_true] at preDep
      have restDep := numberedExtraction_clockBound e axes
      change depth leave ≤ 1 + _ + axes.length*3
      have size : (encode leave).clocks.length = depth leave := by simp [encode,depth]
      rw [← size,clockEq]
      simp only [pre,rest,List.length_append,List.length_cons] at *
      omega

/-- The extra three coherent-copy rows and retirement Hadamards belong to
the input exterior, even though their workspace may hold dirty records. -/
theorem emittedMergeCopyRetire_clifford (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (clocks : List (List GateCode)) (p : Program (Fin (CanonicalMergeOldWidth s)))
    (bytes : (rawCopyRetireClocks bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList (putList putGate) clocks))
    (decoded : (CircuitCode.mk (CanonicalMergeOldWidth s) clocks).decode = some p) :
    CliffordProgram p := by
  obtain ⟨family,ls,_,gates,emitted,parsed⟩ :=
    rawCopyRetireClocks_output bound oldWidth s name inj cuts table hd hro degree h symbolic oldExact
  let code := (CircuitCode.mk (CanonicalMergeOldWidth s)
    ((List.ofFn fun i : Fin 3 => emittedCopyClockRow i s h (factorExpandedBanks h) family) ++
      [sortedBoundaryRow (physicalRetireCut s h (factorExpandedBanks h))]))
  have clockEq : clocks = code.clocks := by
    apply putClockList_injective
    have eq := congrArg Input.toList (bytes.symm.trans emitted)
    simpa only [Input.toList_ofList] using eq
  rw [clockEq] at decoded
  have dec : code.decode = some p := decoded
  have prog := Option.some.inj (dec.symm.trans parsed)
  rw [prog]
  apply CliffordProgram.append
  · intro l hl g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    rw [gates] at hg
    obtain ⟨w,_,one⟩ := List.mem_flatMap.mp hg
    dsimp only [placedFamilyGateRow] at one
    split at one
    · obtain rfl := List.mem_singleton.mp one
      rfl
    · split at one
      · obtain rfl := List.mem_singleton.mp one
        rfl
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp one
        rfl
  · apply clifford_of_encodedRows
    simpa only [CircuitCode.encode,List.map_cons,List.map_nil,sortedBoundaryRow_encode] using
      cliffordRows_sortedBoundary (physicalRetireCut s h (factorExpandedBanks h))


private theorem decodeFanout_no_T {n c : ℕ} {ts : List ℕ} {g : Gate (Fin n)}
    (decoded : (GateCode.fanout c ts).decode n = some g) : FlagEncoding.tWire g = none := by
  unfold GateCode.decode at decoded
  cases hc : GateCode.decodeWire n c with
  | none => simp [hc] at decoded
  | some a =>
    cases ht : ts.mapM (GateCode.decodeWire n) with
    | none => simp [hc,ht] at decoded
    | some ws =>
      simp only [hc,ht] at decoded
      change (if h : a ∉ ws.toFinset then some (.fanout a ws.toFinset h) else none) = some g at decoded
      split at decoded
      · obtain rfl := Option.some.inj decoded
        rfl
      · contradiction

private theorem fanoutGateList_clifford {n : ℕ} (codes : List GateCode)
    (all : ∀ q ∈ codes, ∃ c ts, q = GateCode.fanout c ts)
    (gates : List (Gate (Fin n))) (decode : codes.mapM (GateCode.decode n) = some gates) :
    ∀ g ∈ gates, FlagEncoding.tWire g = none := by
  induction codes generalizing gates with
  | nil =>
    simp at decode
    cases decode
    simp
  | cons q qs ih =>
    cases hq : q.decode n with
    | none => simp [List.mapM_cons,hq] at decode
    | some g =>
      cases hqs : qs.mapM (GateCode.decode n) with
      | none => simp [List.mapM_cons,hq,hqs] at decode
      | some gs =>
        simp only [List.mapM_cons,hq,hqs] at decode
        have out : some (g::gs) = some gates := decode
        obtain rfl := Option.some.inj out
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · obtain ⟨c,ts,rfl⟩ := all q (List.mem_cons_self ..)
          exact decodeFanout_no_T hq
        · exact ih (fun q h => all q (List.mem_cons_of_mem _ h)) _ hqs _ tail

private theorem eliminationFanout_layer_clifford {a : RoundState} {n : ℕ} (e : a.old.Wire ≃ Fin n)
    (name : a.chain.Name → ℕ) (inj : Function.Injective name) :
    CliffordProgram [placedEliminationFanout e name inj] := by
  classical
  let addr (i : ℕ) : ℕ :=
    if h : ∃ w : a.chain.Register, name w.val = i then (e (.inl h.choose)).val else 0
  have pos (w : a.chain.Register) : addr (name w.val) = (e (.inl w)).val := by
    have existsW : ∃ v : a.chain.Register, name v.val = name w.val := ⟨w,rfl⟩
    have same : existsW.choose = w := Subtype.ext (inj existsW.choose_spec)
    simp only [addr,dite_eq_left existsW,same]
  let codes := eliminationFanoutCodes a.chain name (eliminationPostLimit a.chain name) n addr
  have decoded := eliminationFanoutCodes_decodes e name inj addr pos
  change decodeClock _ codes = some (placedEliminationFanout e name inj) at decoded
  have all (q : GateCode) (hq : q ∈ codes) : ∃ c ts, q = GateCode.fanout c ts := by
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hq
    dsimp only at h
    split at h
    · simp at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨_,_,rfl⟩
  let layer := placedEliminationFanout e name inj
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  change g ∈ layer.gates at hg
  cases eq : codes.mapM (GateCode.decode (n+Fintype.card (Elim.roCopies a.chain))) with
  | none => simp [decodeClock,eq] at decoded
  | some gs =>
    simp only [decodeClock,eq] at decoded
    change (if h : gs.Pairwise (fun g h => Disjoint g.support h.support) then some (⟨gs,h⟩ : Layer _)
      else none) = some layer at decoded
    split at decoded
    · have gates : gs = layer.gates := congrArg Layer.gates (Option.some.inj decoded)
      exact fanoutGateList_clifford codes all gs eq g (gates.symm ▸ hg)
    · contradiction

/-- The actual numbered read-only-copy frame contributes only native
Clifford fanouts and Hadamards, in either direction. -/
theorem emittedEliminationFrame_clifford (leave : Bool) {a : RoundState} {n : ℕ}
    (e : a.old.Wire ≃ Fin n) (name : a.chain.Name → ℕ) (inj : Function.Injective name) :
    let k := Fintype.card (Elim.roCopies a.chain)
    let fan := placedEliminationFanout e name inj
    CliffordProgram (if leave then [eliminationHadamardLayer n k,fan] else [fan]) := by
  cases leave
  · exact eliminationFanout_layer_clifford e name inj
  · change CliffordProgram ([eliminationHadamardLayer n (Fintype.card (Elim.roCopies a.chain))] ++
      [placedEliminationFanout e name inj])
    apply CliffordProgram.append _ (eliminationFanout_layer_clifford e name inj)
    intro l hl g hg
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
