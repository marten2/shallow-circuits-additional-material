module

public import DepthReduction.Uniform.TerminalMergeRecursiveFrame

/-! # Transported merge frame after compact ranking

The named terminal transducer and the native retained-chain compiler
must agree on both literal ranks and sorted outgoing Hadamards. This
identifies their byte tapes on the actual transported merge banks.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Bank Manuscript Paper.Composition TerminalNameFlatten TerminalNamedCut
  TerminalMergeRecords TerminalInput TerminalRetainedChain TerminalSerializedChain
  TerminalSourceNamedFrame TerminalNamedBankEmit
  TerminalCompose CircuitCode

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Cut row on the named support, in occurrence order. -/
def outgoingNamedCut (d : ActiveChain) (name : d.Name → ℕ) (i : ℕ) : List ℕ :=
  ((d.banks.flatMap List.flatten).filter (d.cut (i+1))).map name

def outgoingNamedCuts (d : ActiveChain) (name : d.Name → ℕ) : List (List ℕ) :=
  (List.range d.banks.length).map (outgoingNamedCut d name)

theorem outgoingNamedCuts_known (d : ActiveChain) (name : d.Name → ℕ) :
    (outgoingNamedCuts d name).flatten ⊆ flatNames (encodedBanks d name) := by
  intro x hx
  rw [flatNames_encodedBanks]
  obtain ⟨row, hr, hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map_of_mem (List.mem_filter.mp hw).1

theorem compactRanks_encoded (d : ActiveChain) (name : d.Name → ℕ)
    (inj : Function.Injective name) (w : d.Name) :
    compactRanks (encodedBanks d name) (name w) = (activeNames d).idxOf w := by
  rw [compactRanks, flatNames_encodedBanks, List.dedup_map_of_injective inj,
    idxOf_map_injective name inj]
  rfl

theorem rankedBanks_encoded (d : ActiveChain) (name : d.Name → ℕ)
    (inj : Function.Injective name) :
    rankedBanks (compactRanks (encodedBanks d name)) (encodedBanks d name) =
      d.banks.map (indexedBank d) := by
  let rank := compactRanks (encodedBanks d name)
  change ((d.banks.map (List.map (List.map name))).map (List.map (List.map rank))) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  change (p.map (List.map name)).map (List.map rank) =
    p.map (List.map ((activeNames d).idxOf))
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  change (t.map name).map rank = t.map ((activeNames d).idxOf)
  rw [List.map_map]
  apply List.map_congr_left
  intro w _
  exact compactRanks_encoded d name inj w

theorem namedWidth_encoded (d : ActiveChain) (name : d.Name → ℕ)
    (inj : Function.Injective name) (m : ℕ) :
    namedWidth m (encodedBanks d name) = (activeNames d).length + m := by
  rw [namedWidth, flatNames_encodedBanks, List.dedup_map_of_injective inj, List.length_map]
  rfl

theorem outgoingCut_rank (d : ActiveChain) (name : d.Name → ℕ) (inj : Function.Injective name)
    (v : Register) {m : ℕ} (spectators : v.Wire ≃ Fin m) (i : ℕ)
    (j : Fin ((activeNames d).length+m)) :
    decide (j.val ∈ (outgoingNamedCut d name i).map (compactRanks (encodedBanks d name))) =
      retainedCut d v spectators (i+1) j := by
  let e := retainedLayout d v spectators
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro hj
    obtain ⟨label, hlabel, hit⟩ := List.mem_map.mp hj
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hlabel
    obtain ⟨occurs, on⟩ := List.mem_filter.mp hw
    let a : d.Register := ⟨w, List.mem_toFinset.mpr occurs⟩
    have same : e (.inl a) = j := Fin.ext (by rw [retainedLayout_inl, ← hit, compactRanks_encoded d name inj])
    have inv : e.symm j = .inl a := by rw [← same, Equiv.symm_apply_apply]
    simpa only [retainedCut, ← show e = retainedLayout d v spectators from rfl, inv] using on
  · intro hj
    change (match e.symm j with | .inl a => d.cut (i+1) a.val | .inr _ => false) = true at hj
    cases atWire : e.symm j with
    | inr _ => simp [atWire] at hj
    | inl a =>
        have same : e (.inl a) = j := atWire ▸ e.apply_symm_apply j
        have occurs : a.val ∈ d.banks.flatMap List.flatten := List.mem_toFinset.mp a.property
        have on : d.cut (i+1) a.val = true := by simpa only [atWire] using hj
        apply List.mem_map.mpr
        refine ⟨name a.val, List.mem_map_of_mem (List.mem_filter.mpr ⟨occurs, on⟩), ?_⟩
        rw [compactRanks_encoded d name inj, ← same, retainedLayout_inl]

theorem namedPairs_encoded (d : ActiveChain) (name : d.Name → ℕ) (inj : Function.Injective name) :
    namedPairs (outgoingNamedCuts d name) (encodedBanks d name) =
      d.banks.zipIdx.map fun p => (indexedBank d p.1,
        (outgoingNamedCut d name p.2).map (compactRanks (encodedBanks d name))) := by
  unfold namedPairs
  rw [rankedBanks_encoded d name inj]
  apply List.ext_getElem
  · simp [numberedCuts, outgoingNamedCuts]
  · intro i hi hj
    simp only [List.getElem_zip, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      numberedCuts, outgoingNamedCuts, List.getElem_range]

/-- Both parsers assign the same literals and same sorted cut gates to
each clock. Equality holds on the full byte tape before terminal synthesis. -/
theorem indexedNamedFrame_retained (d : ActiveChain) (name : d.Name → ℕ)
    (inj : Function.Injective name) (v : Register) {m : ℕ} (spectators : v.Wire ≃ Fin m) :
    indexedNamedFrame.output (namedChainInput m (outgoingNamedCuts d name) (encodedBanks d name)) =
      retainedChainTape d v spectators := by
  rw [indexedNamedFrame_output _ _ _ (outgoingNamedCuts_known d name)
    (by simp [outgoingNamedCuts, encodedBanks]), namedWidth_encoded d name inj,
    namedPairs_encoded d name inj, retainedChainTape]
  congr 1
  simp only [List.flatMap_map, retainedChainFields]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨p,i⟩ _
  unfold pairFields
  rw [hadamardRow_sorted]
  have cutEq : (fun j : Fin ((activeNames d).length + m) =>
      decide (j.val ∈ (outgoingNamedCut d name i).map (compactRanks (encodedBanks d name)))) =
      retainedCut d v spectators (i+1) := funext (outgoingCut_rank d name inj v spectators i)
  rw [cutEq]
  rfl

/-- Begin with actual named positions, then use the generated width and
verified outgoing cut rows to reach the decoded terminal program. -/
theorem nextMergeFrame_read (s : RoundState) {emitted : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm emitted (Merge.symBanks s.chain))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (input : Input) (oldWidth freshWidth : Query) (banks body : Transducer)
    (exactOld : oldWidth.eval input 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (exactFresh : freshWidth.eval input 0 = Fintype.card (Merge.Res s.chain))
    (exactBanks : banks.output input =
      nestedNameTape ((transportedBanks emitted h).map (encodePosPoly name)))
    (exactBody : body.output input =
      let rows := (transportedBanks emitted h).map (encodePosPoly name)
      nestedNameTape (numericMergeCuts rows :: rows)) :
    let v := (Merge.mergeEmitter.advance s).spectators
    let m := (spectatorSlots Merge.mergeEmitter s (mergeAmbientNumbering s)).length
    let ss := transportedTerminalSteps h v (mergeSpectatorNumbering s)
    CircuitCode.read ((indexedNamedSerializer.comp (nextMergeFrame oldWidth freshWidth banks body)).output
      input).toList =
      some ⟨(activeNames (transportedChain emitted h)).length + m + privateWidth ss,
        terminalChainProgram ss⟩ := by
  dsimp only
  have cutEq : numericMergeCuts (encodedBanks (transportedChain emitted h) (positionCode name)) =
      outgoingNamedCuts (transportedChain emitted h) (positionCode name) :=
    transported_numericMergeCuts h name
  rw [Transducer.comp_output, nextMergeFrame_output s h name inj input oldWidth freshWidth banks body
    _ exactOld exactFresh exactBanks exactBody, ← transportedBanks_encoded h name, cutEq,
    indexedNamedSerializer, Transducer.comp_output,
    indexedNamedFrame_retained _ _ (positionCode_injective name inj) _ (mergeSpectatorNumbering s)]
  exact transportedTerminalParser_read h _ (mergeSpectatorNumbering s)

end

end DepthReduction.Uniform.TerminalMergeReceiver
