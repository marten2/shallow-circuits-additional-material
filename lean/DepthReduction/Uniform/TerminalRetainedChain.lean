module

public import DepthReduction.Uniform.TerminalInput
public import DepthReduction.Uniform.TerminalSerializedChain

/-! # Serialize the manuscript's retained terminal chain

The literal fields use the retained name chart, and the boundary fields
list the retained cut positions in increasing wire order. The two
representations share the same step order and private bank layouts.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalRetainedChain

open Circuit CircuitCode TerminalChain Paper.Composition TerminalCompose TerminalInput
  TerminalOriginTape TerminalSerializedChain

noncomputable def actualPair (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (p : {b // b ∈ c.banks} × ℕ) :
    Step (Fin ((activeNames c).length + m)) :=
  renameStep (retainedLayout c v spectators) (retain v
    ⟨c.restrictBank p.1, boundary (fun a => c.cut (p.2+1) a.val)⟩)

noncomputable def orderedPair (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (p : {b // b ∈ c.banks} × ℕ) :
    Step (Fin ((activeNames c).length + m)) :=
  ⟨(actualPair c v spectators p).bank, sortedBoundary (retainedCut c v spectators (p.2+1))⟩

private theorem retainedSteps_pairs (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) :
    retainedSteps c v spectators = c.banks.attach.zipIdx.map (actualPair c v spectators) := by
  simp only [retainedSteps, ActiveChain.steps, List.map_map, Function.comp_def]
  rfl

/-- Numbered terminal steps with the same banks and sorted native
Hadamard cut fields. -/
noncomputable def orderedRetainedSteps (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) : List (Step (Fin ((activeNames c).length + m))) :=
  c.banks.attach.zipIdx.map (orderedPair c v spectators)

theorem orderedRetainedSteps_length (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) :
    (orderedRetainedSteps c v spectators).length = c.banks.length := by
  simp [orderedRetainedSteps]

theorem orderedRetainedSteps_degree (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (bounded : c.Bounded) :
    ∀ st ∈ orderedRetainedSteps c v spectators, Bank.degreeLE st.bank 12 := by
  intro st hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  have inside : actualPair c v spectators p ∈ retainedSteps c v spectators := by
    rw [retainedSteps_pairs]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  exact retainedSteps_degree c v spectators bounded (actualPair c v spectators p) inside

private theorem pair_bank_numbers (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (p : {b // b ∈ c.banks} × ℕ)
    (inside : p ∈ c.banks.attach.zipIdx) :
    (actualPair c v spectators p).bank.map (List.map Fin.val) = indexedBank c p.1.val := by
  have transport := retainedSteps_bank_ids c v spectators
  rw [retainedSteps_pairs, List.map_map] at transport
  have projection :
      c.banks.attach.zipIdx.map (fun (p : {b // b ∈ c.banks} × ℕ) => indexedBank c p.1.val) =
        c.banks.map (indexedBank c) := by
    calc
      _ = ((c.banks.attach.zipIdx.map Prod.fst).map Subtype.val).map (indexedBank c) := by
        simp only [List.map_map, Function.comp_def]
      _ = _ := by rw [List.zipIdx_map_fst, List.attach_map_subtype_val]
  rw [← projection] at transport
  exact List.map_eq_map_iff.mp transport p inside

/-- Raw fields at the terminal compiler's seam, expressed in terms of
the named banks and the numbered cut predicate. -/
def retainedChainFields (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) : List (List Bool) :=
  c.banks.zipIdx.flatMap fun (bank, k) =>
    [putNat ((activeNames c).length + m) ++ putList putTerm (indexedBank c bank),
      putList putGate (sortedBoundaryRow (retainedCut c v spectators (k+1)))]

def retainedChainTape (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) : Input :=
  frameTape ((activeNames c).length+m) (retainedChainFields c v spectators)

theorem retainedChainFields_exact (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) :
    retainedChainFields c v spectators = chainFields (orderedRetainedSteps c v spectators) := by
  have source : c.banks.zipIdx = c.banks.attach.zipIdx.map (Prod.map Subtype.val id) := by
    simpa only [List.attach_map_subtype_val] using
      (List.zipIdx_map (l := c.banks.attach) (k := 0) (f := Subtype.val))
  unfold retainedChainFields chainFields orderedRetainedSteps
  rw [source]
  simp only [List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p hp
  simp only [bankBytes, boundaryBytes, orderedPair, pair_bank_numbers c v spectators p hp,
    sortedBoundaryRow_encode]
  rfl

theorem retainedChainTape_exact (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) :
    retainedChainTape c v spectators = chainTape (orderedRetainedSteps c v spectators) := by
  exact congrArg (frameTape ((activeNames c).length+m)) (retainedChainFields_exact c v spectators)

private theorem execute_map_eq {A W : Type} [DecidableEq W] (xs : List A) (f g : A → Step W)
    (same : ∀ a ψ, action (f a) ψ = action (g a) ψ) (ψ : Ket W) :
    execute (xs.map f) ψ = execute (xs.map g) ψ := by
  induction xs generalizing ψ with
  | nil => rfl
  | cons a xs ih =>
    change execute (xs.map f) (action (f a) ψ) = execute (xs.map g) (action (g a) ψ)
    rw [same, ih]

theorem orderedRetainedSteps_execute (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (ψ : Ket (Fin ((activeNames c).length+m))) :
    execute (orderedRetainedSteps c v spectators) ψ = execute (retainedSteps c v spectators) ψ := by
  rw [retainedSteps_pairs, orderedRetainedSteps]
  apply execute_map_eq
  intro p state
  exact retainedCut_action c v spectators (p.2+1) (c.restrictBank p.1)
    (NativeBank.action (actualPair c v spectators p).bank state)

theorem orderedRetainedSteps_depth (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (bounded : c.Bounded) :
    (terminalChainCode (orderedRetainedSteps c v spectators)).clocks.length ≤ 4*bankDepthBound := by
  refine le_trans ?_ (retainedSteps_depth c v spectators bounded)
  change (terminalChainClocks (orderedRetainedSteps c v spectators)).length ≤
    (terminalChainClocks (retainedSteps c v spectators)).length
  rw [← clocksSum_steps, ← clocksSum_steps, orderedRetainedSteps, retainedSteps_pairs]
  apply le_of_eq
  congr 1
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p _
  simp [stepMeasure, terminalTickCode, orderedPair]

theorem retainedChainSerializer_output (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (bounded : c.Bounded) :
    terminalChainSerializer.output (retainedChainTape c v spectators) =
      Input.ofList (terminalChainCode (orderedRetainedSteps c v spectators)).bits := by
  rw [retainedChainTape_exact]
  refine terminalChainSerializer_output (orderedRetainedSteps c v spectators) ?_ ?_
  · rw [orderedRetainedSteps_length]
    exact bounded.1
  · exact orderedRetainedSteps_degree c v spectators bounded

theorem retainedChainSerializer_read (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (bounded : c.Bounded) :
    let ss := orderedRetainedSteps c v spectators
    CircuitCode.read (terminalChainSerializer.output (retainedChainTape c v spectators)).toList =
      some ⟨(activeNames c).length+m+privateWidth ss, terminalChainProgram ss⟩ := by
  rw [retainedChainSerializer_output c v spectators bounded, Input.toList_ofList,
    ← terminalChainCode_encode, read_encode_bits]

/-- The decoded gates implement the routed physical terminal circuit on
the entire supplied joint data and private state. -/
theorem retainedChainSerializer_action (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (bounded : c.Bounded)
    (ψ : Ket (Fin ((activeNames c).length+m) ⊕ Aux (orderedRetainedSteps c v spectators))) :
    let ss := orderedRetainedSteps c v spectators
    CircuitCode.read (terminalChainSerializer.output (retainedChainTape c v spectators)).toList =
      some ⟨(activeNames c).length+m+privateWidth ss, terminalChainProgram ss⟩ ∧
    run (terminalChainProgram ss) (relabel (chainLayout ss) ψ) =
      relabel (chainLayout ss) (run (compile ss) ψ) :=
  ⟨retainedChainSerializer_read c v spectators bounded, terminalChainProgram_action _ ψ⟩

/-- The parsed circuit returns all private ancillas and acts as the
retained manuscript terminal computation on any data/spectator ket. -/
theorem retainedChainSerializer_clean (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (bounded : c.Bounded) (ψ : Ket (c.Register ⊕ v.Wire)) :
    let ss := orderedRetainedSteps c v spectators
    CircuitCode.read (terminalChainSerializer.output (retainedChainTape c v spectators)).toList =
      some ⟨(activeNames c).length+m+privateWidth ss, terminalChainProgram ss⟩ ∧
    depth (terminalChainProgram ss) ≤ 4*bankDepthBound ∧
    run (terminalChainProgram ss) (relabel (chainLayout ss)
      (cleanInput (relabel (retainedLayout c v spectators) ψ))) =
      relabel (chainLayout ss) (cleanInput (relabel (retainedLayout c v spectators)
        (execute (c.steps.map (retain v)) ψ))) := by
  let ss := orderedRetainedSteps c v spectators
  refine ⟨retainedChainSerializer_read c v spectators bounded, ?_, ?_⟩
  · have eq := congrArg (fun code : CircuitCode => code.clocks.length) (terminalChainCode_encode ss)
    have same : depth (terminalChainProgram ss) = (terminalChainCode ss).clocks.length := by
      simpa only [CircuitCode.encode, List.length_map, depth] using eq
    rw [same]
    exact orderedRetainedSteps_depth c v spectators bounded
  · rw [terminalChainProgram_clean, orderedRetainedSteps_execute, retainedSteps_execute]

end DepthReduction.Uniform.TerminalRetainedChain
