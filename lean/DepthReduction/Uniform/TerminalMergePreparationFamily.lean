module

public import DepthReduction.Uniform.TerminalMergePreparedResource
public import DepthReduction.Uniform.TerminalMergeCompactRun

/-! # Batch the actual raw merge resource preparations on disjoint blocks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Manuscript.Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks
  TerminalSerializedChain TerminalNamedCut TerminalSeedSerialize
  Exact.ParallelKetFamilies Manuscript.Pair PairData BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- Each member describes a raw operand, not a supplied preparation circuit. -/
structure PreparationOperand (bound : ℕ) (oldWidth : Query) where
  state : RoundState
  name : state.chain.Name → ℕ
  injectiveName : Function.Injective name
  cuts : List (List ℕ)
  cutTable : CutTable state.chain name cuts
  hadamard : IsHD state.chain
  noReadOnly : NoReadOnly state.chain
  degree : DegreeLE state.chain bound
  widthExact : oldWidth.eval (mergeTape cuts (encodedBanks state.chain name)) 0 =
    (activeNames state.chain).length + Fintype.card state.spectators.Wire

namespace PreparationOperand

variable {b : ℕ} {w : Query}

def tape (a : PreparationOperand b w) : Input :=
  mergeTape a.cuts (encodedBanks a.state.chain a.name)

abbrev resource (a : PreparationOperand b w) := (mergeEmitter.fresh a.state).Wire

def outputResource (a : PreparationOperand b w) : Ket a.resource :=
  run (ι := Res a.state.chain) (mergeGadget a.state).prepare (NativeBank.basis fun _ => false)

/-- The selected program decodes from the actual source stream. Its
resource chart and width are proof witnesses, not input tape fields. -/
structure Decoded (a : PreparationOperand b w) where
  width : ℕ
  fits : CanonicalMergeOldWidth a.state ≤ width
  program : Program (Fin width)
  chart : (a.state.old.Wire ⊕ a.resource) ≃ Fin (CanonicalMergeOldWidth a.state)
  readable : read ((rawMergePrepareOnly b w).output a.tape).toList = some ⟨width,program⟩
  depth_le : depth program ≤ 62 + catDepth (max b 5)
  action : run program (NativeBank.basis fun _ => false) =
    cleanPrefix fits (relabel chart (tensor (NativeBank.basis fun _ => false) a.outputResource))

def decoded (a : PreparationOperand b w) : a.Decoded := by
  classical
  apply Classical.choice
  obtain ⟨bs,h,symbolic⟩ :=
    rawMergedBanks_output b a.state.chain a.name a.injectiveName a.cuts a.cutTable
      a.hadamard a.noReadOnly a.degree
  obtain ⟨N,fits,prep,readable,depth_le,action⟩ :=
    rawMergePrepareOnly_zero b w a.state a.name a.injectiveName a.cuts a.cutTable
      a.hadamard a.noReadOnly a.degree a.widthExact h symbolic
  refine ⟨⟨N,fits,prep,extractionAmbient a.state h (factorExpandedBanks h)
    (factorExpandedBanks_perm h) (fun u => a.name u.val) (a.injectiveName.comp Subtype.val_injective),
    readable,depth_le,action⟩⟩

/-- The actual declared width derives from the source with the existing
header reader. -/
theorem decoded_width (a : PreparationOperand b w) (i : ℕ) :
    (declaredCircuitWidth (rawMergePrepareOnly b w)).eval a.tape i = a.decoded.width :=
  declaredCircuitWidth_eval _ _ a.decoded.program a.decoded.readable i

abbrev pad (a : PreparationOperand b w) :=
  a.state.old.Wire ⊕ Fin (a.decoded.width - CanonicalMergeOldWidth a.state)

def resourceChart (a : PreparationOperand b w) : a.resource ⊕ a.pad ≃ Fin a.decoded.width :=
  (((Equiv.sumAssoc a.resource a.state.old.Wire
    (Fin (a.decoded.width-CanonicalMergeOldWidth a.state))).symm.trans
      (Equiv.sumCongr (Equiv.sumComm a.resource a.state.old.Wire) (Equiv.refl _))).trans
      (Equiv.sumCongr a.decoded.chart (Equiv.refl _))).trans
        (writePrefixLayout (CanonicalMergeOldWidth a.state) a.decoded.width a.decoded.fits)

theorem decoded_resource (a : PreparationOperand b w) :
    run a.decoded.program (NativeBank.basis fun _ => false) =
      relabel a.resourceChart (tensor a.outputResource (NativeBank.basis fun _ => false)) := by
  rw [a.decoded.action]
  unfold cleanPrefix
  rw [clean_tensor, ← tensor_zero_basis (X := a.state.old.Wire)
    (Y := Fin (a.decoded.width-CanonicalMergeOldWidth a.state))]
  funext x
  simp only [tensor,relabel]
  exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

end PreparationOperand

section Family

variable {b k : ℕ} {w : Query} (ops : Fin k → PreparationOperand b w)

abbrev preparationBlockWidth (i : Fin k) := (ops i).decoded.width

/-- Contiguous work blocks follow the live register in source round order. -/
def preparationFamilyLayout (live : ℕ) :
    Fin live ⊕ (Σ i : Fin k, Fin (preparationBlockWidth ops i)) ≃
      Fin (live + ∑ i, preparationBlockWidth ops i) :=
  (Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv).trans finSumFinEquiv

/-- Place every preparation clock in parallel. The old logical input is
outside the disjoint preparation blocks. -/
def preparationFamilyProgram (live : ℕ) : Program (Fin (live + ∑ i, preparationBlockWidth ops i)) :=
  (parallel ([] : Program (Fin live))
    (orderedFamily (List.finRange k) (List.nodup_finRange _) (fun i => (ops i).decoded.program))).map
      (Layer.rename (preparationFamilyLayout ops live).toEmbedding)

/-- This is the numerical offset formula for subsequent gate emission.
Both the local width and the widths in the prefix sum are obtained from
the source declarations. -/
theorem preparationFamilyLayout_block (live : ℕ) (i : Fin k) (v : Fin (preparationBlockWidth ops i)) :
    (preparationFamilyLayout ops live (.inr ⟨i,v⟩)).val =
      live + (∑ j : Fin i.val,
        (declaredCircuitWidth (rawMergePrepareOnly b w)).eval (ops (Fin.castLE i.isLt.le j)).tape 0) + v.val := by
  change live + (finSigmaFinEquiv (n := preparationBlockWidth ops) ⟨i,v⟩).val = _
  rw [finSigmaFinEquiv_apply]
  simp only [PreparationOperand.decoded_width,Nat.add_assoc]

/-- View the common physical chart as the live input followed by the
logical round resources and all remaining zero padding. -/
def preparedResourceFamilyLayout (live : ℕ) :
    Fin live ⊕ ((Σ i : Fin k, (ops i).resource) ⊕ (Σ i : Fin k, (ops i).pad)) ≃
      Fin (live + ∑ i, preparationBlockWidth ops i) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((splitFamily (L := fun i => (ops i).resource) (A := fun i => (ops i).pad)).symm.trans
      (Equiv.sigmaCongrRight fun i => (ops i).resourceChart))).trans
        (preparationFamilyLayout ops live)

/-- The round resource uses its exact original extraction coordinate
inside the independently prepared block. -/
theorem preparedResourceFamilyLayout_resource (live : ℕ) (i : Fin k) (v : (ops i).resource) :
    (preparedResourceFamilyLayout ops live (.inr (.inl ⟨i,v⟩))).val =
      live + (∑ j : Fin i.val,
        (declaredCircuitWidth (rawMergePrepareOnly b w)).eval (ops (Fin.castLE i.isLt.le j)).tape 0) +
          ((ops i).decoded.chart (.inr v)).val := by
  change (preparationFamilyLayout ops live (.inr ⟨i,(ops i).resourceChart (.inl v)⟩)).val = _
  rw [preparationFamilyLayout_block]
  rfl

/-- All the additional widths are charged against actual local output bytes. -/
theorem preparationFamilyWidth_le_output (live : ℕ) :
    live + (∑ i, preparationBlockWidth ops i) ≤
      live + ∑ i, ((rawMergePrepareOnly b w).output (ops i).tape).length := by
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  simpa only [Input.toList,List.length_ofFn] using
    readWidth_le_length _ (ops i).decoded.program (ops i).decoded.readable

/-- Batching the actual preparation programs has a uniform depth
bound and gives the product of true round resources on the common
physical chart. The live input may be any ket. -/
theorem preparationFamily_exact (live : ℕ) (ψ : Ket (Fin live)) :
    depth (preparationFamilyProgram ops live) ≤ 62 + catDepth (max b 5) ∧
    run (preparationFamilyProgram ops live)
        (relabel (preparationFamilyLayout ops live)
          (tensor ψ (NativeBank.basis fun _ => false))) =
      relabel (preparedResourceFamilyLayout ops live)
        (tensor ψ (tensor (productKet fun i => (ops i).outputResource)
          (NativeBank.basis fun _ => false))) := by
  let base := orderedFamily (List.finRange k) (List.nodup_finRange _) (fun i => (ops i).decoded.program)
  have tail : depth base ≤ 62 + catDepth (max b 5) :=
    orderedFamily_depth _ _ _ _ (fun i => (ops i).decoded.depth_le)
  constructor
  · have eq : depth (preparationFamilyProgram ops live) = depth base := by
      change ((parallel ([] : Program (Fin live)) base).map (Layer.rename _)).length = _
      rw [List.length_map]
      change depth (parallel ([] : Program (Fin live)) base) = depth base
      rw [parallel_depth]
      exact Nat.zero_max _
    exact eq ▸ tail
  · classical
    have acts : run base (NativeBank.basis fun _ => false) =
        productKet (fun i => run (ops i).decoded.program (NativeBank.basis fun _ => false)) := by
      rw [← product_zero_basis (L := fun i => Fin (preparationBlockWidth ops i))]
      exact orderedFamily_exact _ _ (fun i => List.mem_finRange i) _ _
    change run ((parallel ([] : Program (Fin live)) base).map (Layer.rename _)) _ = _
    rw [rename_run,parallel_run,run_nil,acts]
    simp only [PreparationOperand.decoded_resource]
    rw [← product_zero_basis (L := fun i => (ops i).pad)]
    funext x
    simp only [relabel,tensor]
    apply congrArg ((ψ ((x ∘ preparationFamilyLayout ops live) ∘ Sum.inl)) * ·)
    exact Finset.prod_mul_distrib

end Family

/-- The compact operand need not carry the earlier spectators through its
standalone preparation. They are unused by the round resource itself. -/
def compactPreparationOperand (a : CompactMergeOperand) : PreparationOperand 12 exteriorOldCount where
  state := ⟨a.state.chain,⟨PEmpty,inferInstance,inferInstance⟩⟩
  name := a.name
  injectiveName := a.injective
  cuts := a.cuts
  cutTable := a.cutTable
  hadamard := a.hadamard
  noReadOnly := a.noReadOnly
  degree := a.degree
  widthExact := by
    change exteriorOldCount.eval a.tape 0 = (activeNames a.state.chain).length + 0
    rw [Nat.add_zero]
    exact exteriorOldCount_eval a.state.chain a.name a.injective _

/-- Every preparation operand comes from the same ordinary circuit source. -/
def ordinaryPreparationSet {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    Fin k → PreparationOperand 12 exteriorOldCount :=
  fun i => compactPreparationOperand (compactMergeRun (ordinaryCompactSeed p ordinary) i.val)

@[no_expose] def ordinaryRoundPreparation (j : ℕ) : Transducer :=
  (rawMergePrepareOnly 12 exteriorOldCount).comp (compactRoundEmitter ordinaryBodyOperand j)

theorem ordinaryRoundPreparation_output {n k : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) :
    (ordinaryRoundPreparation i.val).output (Input.ofList (encode p).bits) =
      (rawMergePrepareOnly 12 exteriorOldCount).output ((ordinaryPreparationSet p ordinary k i).tape) := by
  rw [ordinaryRoundPreparation,Transducer.comp_output,ordinaryCompactRoundEmitter_output p ordinary]
  rfl

/-- This establishes the address formula directly in terms of actual
source-to-preparation width queries at each indexed round. The iterated
operand emitter remains a fixed-index composition. -/
theorem ordinaryPreparationFamily_block {n k : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k)
    (v : Fin (preparationBlockWidth (ordinaryPreparationSet p ordinary k) i)) :
    (preparationFamilyLayout (ordinaryPreparationSet p ordinary k) n (.inr ⟨i,v⟩)).val =
      n + (∑ j : Fin i.val, (declaredCircuitWidth (ordinaryRoundPreparation j.val)).eval
        (Input.ofList (encode p).bits) 0) + v.val := by
  rw [preparationFamilyLayout_block]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  exact declaredCircuitWidth_congr _ _ _ _
    (ordinaryRoundPreparation_output p ordinary (Fin.castLE i.isLt.le j)).symm 0 0

/-- Compute the common-layout wire from a local gate's wire query. At a
fixed ordinal, every earlier width is read from the same original input
by composing its actual local preparation emitter. -/
@[no_expose] def ordinaryPreparationWireQuery (ordinal : ℕ) (wire : Query) : Query :=
  .arithAt .add (.arithAt .add (.reindex logicalWidthQuery (smallQuery 0))
    (sumQueries (fun j => declaredCircuitWidth (ordinaryRoundPreparation j)) ordinal)) wire

theorem ordinaryPreparationWireQuery_eval {n k : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k)
    (v : Fin (preparationBlockWidth (ordinaryPreparationSet p ordinary k) i))
    (wire : Query) (request : ℕ)
    (number : wire.eval (Input.ofList (encode p).bits) request = v.val) :
    (ordinaryPreparationWireQuery i.val wire).eval (Input.ofList (encode p).bits) request =
      (preparationFamilyLayout (ordinaryPreparationSet p ordinary k) n (.inr ⟨i,v⟩)).val := by
  let t := Input.ofList (encode p).bits
  have dataWidth : logicalWidthQuery.eval t 0 = n := readFirstUnary _ _
  have widths (j : ℕ) : (declaredCircuitWidth (ordinaryRoundPreparation j)).eval t request =
      (declaredCircuitWidth (ordinaryRoundPreparation j)).eval t 0 := by
    exact declaredCircuitWidth_congr _ _ _ _ rfl request 0
  rw [ordinaryPreparationFamily_block]
  change logicalWidthQuery.eval t ((smallQuery 0).eval t request) +
    (sumQueries (fun j => declaredCircuitWidth (ordinaryRoundPreparation j)) i.val).eval t request +
    wire.eval t request = _
  rw [smallQuery_eval,dataWidth,sumQueries_eval,number]
  simp only [widths,← Fin.sum_univ_eq_sum_range,t]

end

end DepthReduction.Uniform.TerminalMergeReceiver
