module

public import DepthReduction.Uniform.TerminalMergeCopyClockOrdinary

/-! # Decode the placed copy clocks as disjoint native layers -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge CircuitCode Paper.Composition TerminalInput TerminalMergeRecords TerminalNameFlatten
  TerminalOrdinaryElimination TerminalSeedSerialize SerializedSeedNames

noncomputable section

set_option maxHeartbeats 1000000

private theorem slotOwner_eq {c : ActiveChain} {w v : PairRes c} {a : FamilySlot w} {b : FamilySlot v}
    (eq : copySlotResource w a = copySlotResource v b) : w = v := by
  cases a <;> cases b <;> simp [copySlotResource] at eq
  · exact eq
  · exact eq.1

theorem emittedSlots_owner_eq (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    {w v : PairRes s.chain} {i : Fin (nCopies s.chain w+1)} {j : Fin (nCopies s.chain v+1)}
    (eq : emittedCopyPhysicalSlot s h rows w i = emittedCopyPhysicalSlot s h rows v j) : w = v :=
  slotOwner_eq (Sum.inr.inj ((retireAmbient s h rows).injective eq))

def placedFamilyGateRow (clock : Fin 3) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (w : Copied s.chain) :
    List (Gate (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :=
  let p := emittedCopyPhysicalSlot s h rows w.val
  let suffix := (List.finRange (nCopies s.chain w.val)).map (fun i => p i.succ)
  if clock.val = 0 then [.H (p 0)]
  else if clock.val = 1 then
    [.fanout (p 0) suffix.toFinset (by
      intro clash
      obtain ⟨i,_,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp clash)
      have same := emittedCopyPhysicalSlot_injective s h rows w.val eq
      have impossible := congrArg Fin.val same
      simp only [Fin.val_succ,Fin.val_zero] at impossible
      omega)]
  else (List.finRange (nCopies s.chain w.val+1)).map (fun i => .H (p i))

private theorem decodePlacedFamily (clock : Fin 3) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (w : Copied s.chain) :
    (encoderFamilyRow clock s h rows w).mapM
      (GateCode.decode ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) =
      some (placedFamilyGateRow clock s h rows w) := by
  let p := emittedCopyPhysicalSlot s h rows w.val
  let suffix := (List.finRange (nCopies s.chain w.val)).map (fun i => p i.succ)
  have noHead : p 0 ∉ suffix.toFinset := by
    intro clash
    obtain ⟨i,_,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp clash)
    have impossible := congrArg Fin.val (emittedCopyPhysicalSlot_injective s h rows w.val eq)
    simp only [Fin.val_succ,Fin.val_zero] at impossible
    omega
  by_cases first : clock.val = 0
  · simp only [first,encoderFamilyRow,placedFamilyGateRow,ite_true,List.mapM_cons,GateCode.decode,
      GateCode.decodeWire_val,Option.map_some,List.mapM_nil]
    rfl
  · by_cases mid : clock.val = 1
    · have htargets : (suffix.map Fin.val).mapM
          (GateCode.decodeWire ((activeNames s.chain).length + Fintype.card s.spectators.Wire +
            Fintype.card (Res s.chain))) = some suffix := by
        generalize suffix = ls
        induction ls with
        | nil => rfl
        | cons i l ih =>
          simp only [List.map_cons,List.mapM_cons,GateCode.decodeWire_val,ih]
          rfl
      simp only [encoderFamilyRow,placedFamilyGateRow,mid,Nat.one_ne_zero,ite_false,ite_true]
      have tags : suffix.map Fin.val = (List.finRange _).map (fun j => (p j.succ).val) := by
        simp only [suffix,List.map_map,Function.comp_def]
      change [GateCode.fanout (p 0).val _].mapM _ = _
      rw [← tags]
      simp only [List.mapM_cons,GateCode.decode,GateCode.decodeWire_val]
      change (Option.bind (Option.bind ((suffix.map Fin.val).mapM (GateCode.decodeWire _))
        (fun vs => if h : p 0 ∉ vs.toFinset then some (Gate.fanout (p 0) vs.toFinset h) else none))
        (fun g => some [g])) = _
      rw [htargets]
      simp only [Option.bind, dif_pos noHead]
      rfl
    · simp only [encoderFamilyRow,placedFamilyGateRow,first,mid,ite_false]
      generalize List.finRange (nCopies s.chain w.val+1) = ls
      induction ls with
      | nil => rfl
      | cons i l ih =>
        simp only [List.map_cons,List.mapM_cons,GateCode.decode,GateCode.decodeWire_val,Option.map_some,ih]
        rfl

private theorem placedFamily_support (clock : Fin 3) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (w : Copied s.chain)
    (g : Gate (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))))
    (inRow : g ∈ placedFamilyGateRow clock s h rows w) (i : _ ) (hi : i ∈ g.support) :
    ∃ j, emittedCopyPhysicalSlot s h rows w.val j = i := by
  by_cases first : clock.val = 0
  · have eq : g = .H (emittedCopyPhysicalSlot s h rows w.val 0) := List.mem_singleton.mp
      (by simpa only [placedFamilyGateRow,first,ite_true] using inRow)
    subst g
    simp only [Gate.support,Finset.mem_singleton] at hi
    exact ⟨0,hi.symm⟩
  · by_cases mid : clock.val = 1
    · simp only [placedFamilyGateRow,mid,Nat.one_ne_zero,ite_false,ite_true,List.mem_singleton] at inRow
      subst g
      simp only [Gate.support,Finset.mem_insert,List.mem_toFinset,List.mem_map] at hi
      rcases hi with eq | ⟨j,_,eq⟩
      · exact ⟨0,eq.symm⟩
      · exact ⟨j.succ,eq⟩
    · simp only [placedFamilyGateRow,first,mid,ite_false,List.mem_map] at inRow
      obtain ⟨j,_,rfl⟩ := inRow
      simp only [Gate.support,Finset.mem_singleton] at hi
      exact ⟨j,hi.symm⟩

private theorem placedFamily_pairwise (clock : Fin 3) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (w : Copied s.chain) :
    (placedFamilyGateRow clock s h rows w).Pairwise (fun a b => Disjoint a.support b.support) := by
  by_cases first : clock.val = 0
  · simp only [placedFamilyGateRow,first,ite_true,List.pairwise_singleton]
  · by_cases mid : clock.val = 1
    · simp only [placedFamilyGateRow,mid,Nat.one_ne_zero,ite_true,ite_false,List.pairwise_singleton]
    · simp only [placedFamilyGateRow,first,mid,ite_false]
      apply List.Pairwise.map _ _ (List.nodup_finRange _)
      intro a b ne
      apply Finset.disjoint_singleton.mpr
      exact (emittedCopyPhysicalSlot_injective s h rows w.val).ne ne

/-- The gate decoder accepts the entire emitted row. Distinct owners have
disjoint physical registers, including the control of each fanout. -/
theorem emittedCopyClockRow_decodes (clock : Fin 3) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) {n : ℕ} (families : Fin n → Copied s.chain)
    (inject : Function.Injective families) :
    ∃ l : Layer (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))),
      decodeClock _ (emittedCopyClockRow clock s h rows families) = some l ∧
        l.gates = (List.finRange n).flatMap (fun j => placedFamilyGateRow clock s h rows (families j)) := by
  let row := fun j : Fin n => placedFamilyGateRow clock s h rows (families j)
  let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
  have decodes (ls : List (Fin n)) :
      (ls.flatMap (fun j => encoderFamilyRow clock s h rows (families j))).mapM (GateCode.decode N) =
        some (ls.flatMap row) := by
    induction ls with
    | nil => rfl
    | cons j tail ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.mapM_append,decodePlacedFamily,ih]
      rfl
  have separate (ls : List (Fin n)) (nd : ls.Nodup) :
      (ls.flatMap row).Pairwise (fun a b => Disjoint a.support b.support) := by
    induction ls with
    | nil => exact .nil
    | cons j tail ih =>
      obtain ⟨new,rest⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons,List.pairwise_append]
      refine ⟨placedFamily_pairwise clock s h rows (families j),ih rest,?_⟩
      intro g gmem b bmem
      obtain ⟨z,ht,hb⟩ := List.mem_flatMap.mp bmem
      apply Finset.disjoint_left.mpr
      intro i ig ib
      obtain ⟨a,ha⟩ := placedFamily_support clock s h rows (families j) g gmem i ig
      obtain ⟨a',ha'⟩ := placedFamily_support clock s h rows (families z) b hb i ib
      have eq := emittedSlots_owner_eq s h rows (ha.trans ha'.symm)
      exact new ((inject (Subtype.ext eq)).symm ▸ ht)
  let fd := List.finRange n
  let layer : Layer (Fin N) := ⟨fd.flatMap row,separate fd (List.nodup_finRange _)⟩
  refine ⟨layer,?_,rfl⟩
  rw [decodeClock,emittedCopyClockRow,decodes fd]
  simp [layer,separate fd (List.nodup_finRange _),fd]

/-- Raw ordinary-source output and native layer validation for all three clocks,
with one common family assignment and one physical frame. -/
theorem ordinaryCopyClock_decodes {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (v : Register) (oldWidth : Query)
    (oldExact : oldWidth.eval (Input.ofList (encode p).bits) 0 =
      (activeNames (Elim.elimChain (orderedRelayChain p))).length + Fintype.card v.Wire) :
    let c := Elim.elimChain (orderedRelayChain p)
    let s : RoundState := ⟨c,v⟩
    let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
    let N := (activeNames c).length + Fintype.card v.Wire + Fintype.card (Res c)
    ∃ (bs : List (Poly (Merge.Sym c))) (h : List.Forall₂ List.Perm bs (symBanks c))
      (families : Fin (encoderOwnerValues (factorEvents old bs)).length → Copied c),
      Function.Injective families ∧
      ∀ clock : Fin 3, ∃ l : Layer (Fin N),
        (ordinaryCopyClock clock oldWidth).output (Input.ofList (encode p).bits) =
          Input.ofList (putList putGate (emittedCopyClockRow clock s h (factorExpandedBanks h) families)) ∧
        decodeClock N (emittedCopyClockRow clock s h (factorExpandedBanks h) families) = some l ∧
        l.gates = (List.finRange _).flatMap (fun j => placedFamilyGateRow clock s h (factorExpandedBanks h) (families j)) := by
  obtain ⟨bs,h,families,inj,emitted⟩ := ordinaryCopyClock_output p ordinary v oldWidth oldExact
  refine ⟨bs,h,families,inj,?_⟩
  intro clock
  let s : RoundState := ⟨Elim.elimChain (orderedRelayChain p),v⟩
  obtain ⟨l,decodes,placed⟩ := emittedCopyClockRow_decodes clock s h (factorExpandedBanks h) families inj
  exact ⟨l,emitted clock,decodes,placed⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
