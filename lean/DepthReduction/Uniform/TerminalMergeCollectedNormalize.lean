module

public import DepthReduction.Uniform.TerminalMergeCollectedRoundOrigins
public import DepthReduction.Efficient.SeedFactorySplit

/-! # The finite Clifford replacement of the decoded collected entry -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Manuscript Paper.Composition TerminalSeedSerialize
  MergeViewDriver VirtualOperand TransferExecutor TerminalNameRank

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The compiler uses a single set of fresh work wires in either direction.
One phase applies to every forward input and its inverse to every reverse
input. The remaining fields record the physical native resources. -/
structure NativeEntryReplacement {A : Type} [DecidableEq A] [Fintype A] (p : Program A) where
  work : Register
  forward : Program (A ⊕ work.Wire)
  reverse : Program (A ⊕ work.Wire)
  phase : ℂ
  unit_phase : ‖phase‖ = 1
  forward_action : ∀ ψ, run forward (cleanInput ψ) = phase • cleanInput (run p ψ)
  reverse_action : ∀ ψ, run reverse (cleanInput ψ) = phase⁻¹ • cleanInput (run (Inverse.program p) ψ)
  forward_clifford : GeneralClifford.IsClifford forward
  forward_depth : depth forward ≤ 72
  reverse_depth : depth reverse ≤ 76
  width : Fintype.card (A ⊕ work.Wire) ≤ 69 * Fintype.card A + 86 * (Fintype.card A)^2

namespace NativeEntryReplacement

variable {A : Type} [DecidableEq A] [Fintype A] {p : Program A}

/-- Exact cancellation on the entire clean-input sector. -/
theorem cancel (c : NativeEntryReplacement p) (ψ : Ket A) :
    run c.reverse (run c.forward (cleanInput ψ)) = cleanInput ψ := by
  have nonzero : c.phase ≠ 0 := by
    intro zero
    have norm := c.unit_phase
    simp [zero] at norm
  rw [c.forward_action,← linearRun_apply c.reverse,map_smul,linearRun_apply,c.reverse_action,
    Inverse.cancel,smul_smul,mul_inv_cancel₀ nonzero,one_smul]

/-- The phase cancels with the matched reverse even when an arbitrary native
middle circuit acts on the entire collection register. The new normalizer
work is clean before and after that middle circuit. -/
theorem conjugate (c : NativeEntryReplacement p) (middle : Program A) (ψ : Ket A) :
    let mid := parallel middle ([] : Program c.work.Wire)
    run (c.forward ++ mid ++ c.reverse) (cleanInput ψ) =
      cleanInput (run (p ++ middle ++ Inverse.program p) ψ) ∧
    depth (c.forward ++ mid ++ c.reverse) ≤ depth middle + 148 := by
  intro mid
  constructor
  · have nonzero : c.phase ≠ 0 := by
      intro zero
      have norm := c.unit_phase
      simp [zero] at norm
    simp only [run_append]
    rw [c.forward_action,← linearRun_apply mid,map_smul,linearRun_apply]
    change run c.reverse (c.phase • run (parallel middle []) (cleanInput (run p ψ))) = _
    rw [logical_action,← linearRun_apply c.reverse,map_smul,linearRun_apply,c.reverse_action,
      smul_smul,mul_inv_cancel₀ nonzero,one_smul]
  · have f := c.forward_depth
    have r := c.reverse_depth
    have m : depth mid = depth middle := by
      change depth (parallel middle ([] : Program c.work.Wire)) = _
      rw [parallel_depth]
      exact Nat.max_zero _
    simp only [depth,List.length_append] at m f r ⊢
    omega

end NativeEntryReplacement

private theorem normalizeExactClifford {A : Type} [DecidableEq A] [Fintype A]
    (p ref : Program A) (cliff : CliffordProgram ref) (action : ∀ ψ, run p ψ = run ref ψ) :
    Nonempty (NativeEntryReplacement p) := by
  let ok := cliff.general
  let P := GeneralClifford.compileW ref ok
  let Q := GeneralClifford.uncompileW ref ok
  let work : Register := ⟨GeneralClifford.WorkW ref ok,inferInstance,inferInstance⟩
  obtain ⟨⟨ζ,norm,step⟩,dep,wide⟩ := GeneralClifford.finite_depth_reduction ref ok
  have nonzero : ζ ≠ 0 := by
    intro zero
    simp [zero] at norm
  have forward (ψ : Ket A) : run P (cleanInput ψ) = ζ • cleanInput (run p ψ) :=
    (step ψ).trans (congrArg (fun κ => ζ • cleanInput κ) (action ψ).symm)
  have reverse (ψ : Ket A) : run Q (cleanInput ψ) = ζ⁻¹ • cleanInput (run (Inverse.program p) ψ) := by
    classical
    have inv : Function.LeftInverse (linearRun (Inverse.program p)) (linearRun p) := by
      intro x
      simp only [linearRun_apply,Inverse.cancel]
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inv.injective ψ
    rw [linearRun_apply] at hx
    have cancel := GeneralClifford.uncompileW_cancel ref ok x
    change run Q (run P (cleanInput x)) = _ at cancel
    rw [forward,hx,← linearRun_apply Q,map_smul,linearRun_apply] at cancel
    rw [← hx,Inverse.cancel,hx]
    have res := congrArg (ζ⁻¹ • ·) cancel
    simpa only [smul_smul,inv_mul_cancel₀ nonzero,one_smul] using res
  exact ⟨⟨work,P,Q,ζ,norm,forward,reverse,Efficient.SeedFactorySplit.compileW_clifford ref ok,
    dep,GeneralClifford.uncompileW_depth ref ok,wide⟩⟩

section Decode

variable {b k : ℕ} {w : Query} (ops : Fin k → PreparationOperand b w)
variable (live : ℕ) {Extra : Type} [Fintype Extra] [DecidableEq Extra]
variable (old : (i : Fin k) → (ops i).state.old.Wire ↪ PreviousSites ops live i (Extra := Extra))

/-- Concatenate the decoded transfer and source entry rows, changing only
physical addresses according to the given origin embeddings. -/
def decodedCollectedEntry (tr : Program (Fin (routedPreparationWidth ops live)))
    (input : (i : Fin k) → Program (Fin (CanonicalMergeOldWidth (ops i).state))) :
    Program (CollectedAmbient ops live (Extra := Extra)) :=
  tr.map (Layer.rename Function.Embedding.inl) ++ (List.finRange k).flatMap fun i =>
    (input i).map (Layer.rename (collectedRoundPlacement ops live i (old i)))

/-- Decode uniqueness ties each source-selected block to the rounded
preparation chart. Its actual product admits the finite replacement even
when the transfer is given by a different native encoding of the same swap. -/
theorem normalizeDecodedCollectedEntry (tr : Program (Fin (routedPreparationWidth ops live)))
    (transfer : ∀ ψ, run tr ψ = run (batchResourceTransfer ops live) ψ)
    (input : (i : Fin k) → Program (Fin (CanonicalMergeOldWidth (ops i).state)))
    (parsed : ∀ i, read ((rawPhysicalExteriorCode false b w).output (ops i).tape).toList =
      some ⟨CanonicalMergeOldWidth (ops i).state,input i⟩) :
    Nonempty (NativeEntryReplacement (decodedCollectedEntry ops live old tr input)) := by
  have same : input = collectedEntryPart ops live old := by
    funext i
    have eq := Option.some.inj ((parsed i).symm.trans (collectedEntryPart_read ops live old i))
    exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  rw [same]
  change Nonempty (NativeEntryReplacement (collectedEntryProduct ops live old tr))
  let ref := collectedEntryProduct ops live old (batchResourceTransfer ops live)
  obtain ⟨cliff,refAction⟩ := collectedEntryProduct_exact ops live old (batchResourceTransfer ops live) (fun _ => rfl)
  have actual := (collectedEntryProduct_exact ops live old tr transfer).2
  exact normalizeExactClifford _ ref cliff (fun ψ => (actual ψ).trans (refAction ψ).symm)

end Decode

/-- Source traces for the transfer, each local entry and each successor
origin table, together with the finite Clifford replacement on one fixed
collected chart. -/
def OrdinaryCollectedEntryResult (C E C' E' : ℕ) {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fit : k ≤ ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 + 1)
    {Extra : Type} [Fintype Extra] [DecidableEq Extra]
    (old : (i : Fin k) → (ordinaryPreparationSet p ord k i).state.old.Wire ↪
      PreviousSites (ordinaryPreparationSet p ord k) n i (Extra := Extra)) : Prop :=
  let root := Input.ofList (encode p).bits
  let j := ordinaryMergeRoundCount.eval root 0
  let ops := ordinaryPreparationSet p ord k
  let tick := ordinaryTransferTick C E k root
  let emitter := rawPhysicalExteriorCode false 12 exteriorOldCount
  ∃ (bytes : List Bool) (last : TransferControl) (tr : Program (Fin (routedPreparationWidth ops n)))
    (entryBytes : Fin k → List Bool)
    (input : (i : Fin k) → Program (Fin (CanonicalMergeOldWidth (ops i).state))),
    Runs tick (.ready .start) bytes (.ready last) ∧ tick (.ready last) = none ∧
    read bytes = some ⟨routedPreparationWidth ops n,tr⟩ ∧ depth tr = 3 ∧
    (∀ i, Padded.Writes (paddedLocalOutputTick emitter C' E' j root (Fin.castLE fit i))
      (some (Padded.initial (compilerGraphTarget j))) (entryBytes i) ∧
      read (entryBytes i) = some ⟨CanonicalMergeOldWidth (ops i).state,input i⟩) ∧
    (∀ i : Fin k, Padded.Writes (paddedLocalOutputTick (successorOriginTape 12 exteriorOldCount)
      C' E' j root (Fin.castLE fit i)) (some (Padded.initial (compilerGraphTarget j)))
      (nameTape (ordinaryRoundOriginRecords p ord i.val)).toList) ∧
    Nonempty (NativeEntryReplacement (decodedCollectedEntry ops n old tr input))

/-- Fix the transfer and local reader machines, then select any prefix of
available rounds at runtime. Both the transfer and each entry block have
checked source traces and native decodes. The last field is the nonuniform
bounded-depth synthesis of their placed product. -/
theorem ordinaryNormalizeCollectedEntry (K : ℕ) :
    ∃ C E C' E' : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ k (fit : k ≤ j+1),
        let ops := ordinaryPreparationSet p ord k
        ∀ {Extra : Type} [Fintype Extra] [DecidableEq Extra]
          (old : (i : Fin k) → (ops i).state.old.Wire ↪ PreviousSites ops n i (Extra := Extra)),
          OrdinaryCollectedEntryResult C E C' E' p ord fit old := by
  obtain ⟨C,E,h⟩ := ordinaryTransfer_emits_clean K
  obtain ⟨C',E',h'⟩ := ordinaryPaddedLocalOutput_stream K
  refine ⟨C,E,C',E',?_⟩
  intro n p ord shallow root j k fit ops Extra finite decidable old
  unfold OrdinaryCollectedEntryResult
  intro root j ops tick emitter
  obtain ⟨bytes,last,tr,writes,done,parsed,dep,transfer,_⟩ := h p ord shallow k fit
  let input := collectedEntryPart ops n old
  let entryBytes := fun i : Fin k => (emitter.output (operandTapeAt root i.val)).toList
  refine ⟨bytes,last,tr,entryBytes,input,writes,done,parsed,dep,?_,?_,?_⟩
  · intro i
    refine ⟨h' p ord shallow (Fin.castLE fit i) emitter,?_⟩
    have tape : operandTapeAt root i.val = (ops i).tape := ordinaryCompactRoundEmitter_output p ord i.val
    change read (emitter.output (operandTapeAt root i.val)).toList = _
    rw [tape]
    exact collectedEntryPart_read ops n old i
  · intro i
    have trace := h' p ord shallow (Fin.castLE fit i) (successorOriginTape 12 exteriorOldCount)
    rw [ordinaryRoundOriginRecords_output p ord (Fin.castLE fit i).val] at trace
    exact trace
  · exact normalizeDecodedCollectedEntry ops n old tr transfer input (collectedEntryPart_read ops n old)

/-- The runtime-selected family uses the actual seed and successor origins.
No external wire-origin map is needed for the finite physical circuit. -/
theorem ordinaryNormalizeComputedCollectedEntry (K : ℕ) :
    ∃ C E C' E' : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ k (fit : k ≤ j+1),
        OrdinaryCollectedEntryResult C E C' E' p ord fit (ordinaryCollectedRoundOrigins p ord k) := by
  obtain ⟨C,E,C',E',h⟩ := ordinaryNormalizeCollectedEntry K
  refine ⟨C,E,C',E',?_⟩
  intro n p ord shallow root j k fit
  exact h p ord shallow k fit (ordinaryCollectedRoundOrigins p ord k)

end
end DepthReduction.Uniform.TerminalMergeReceiver
