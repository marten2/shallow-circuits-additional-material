module

public import DepthReduction.Uniform.TerminalMergePreparationFamily
public import DepthReduction.Reversible

/-! # Route batched preparation outputs into the collected round register -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Manuscript.Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks
  TerminalNamedCut TerminalSeedSerialize TerminalSerializedChain Manuscript.Pair Exact.ParallelKetFamilies BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

namespace PreparationOperand

variable {b : ℕ} {w : Query}

/-- The size of the dummy old block inside one standalone preparation. -/
abbrev localOldWidth (a : PreparationOperand b w) :=
  (activeNames a.state.chain).length + Fintype.card a.state.spectators.Wire

/-- The actual ordered fresh resource interval of the emitted preparation. -/
abbrev freshWidth (a : PreparationOperand b w) := Fintype.card (Res a.state.chain)

/-- Read the old and fresh sectors through the same coordinates used by the
physical entry and extraction circuits. -/
def extractionBase (a : PreparationOperand b w) (fresh : a.resource ≃ Fin a.freshWidth) :
    (a.state.old.Wire ⊕ a.resource) ≃ Fin (CanonicalMergeOldWidth a.state) :=
  (Equiv.sumCongr (retainedLayout a.state.chain a.state.spectators (Fintype.equivFin _)) fresh).trans
    finSumFinEquiv

structure Extracted (a : PreparationOperand b w) where
  fresh : a.resource ≃ Fin a.freshWidth
  action : run a.decoded.program (NativeBank.basis fun _ => false) =
    cleanPrefix a.decoded.fits
      (relabel (a.extractionBase fresh) (tensor (NativeBank.basis fun _ => false) a.outputResource))
  source_numbering : ∃ (bs : List (Poly (Merge.Sym a.state.chain)))
    (h : List.Forall₂ List.Perm bs (symBanks a.state.chain)),
      let old := fun x : a.state.chain.Register => a.name x.val
      (rawMergedBanks b).output a.tape = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
        fresh = extractionFreshNumbering h (factorExpandedBanks h) (factorExpandedBanks_perm h)
          old (a.injectiveName.comp Subtype.val_injective)

/-- The same decoded native program has the actual numbered extraction
geometry, which places its resource between the old and private slices. -/
def extracted (a : PreparationOperand b w) : a.Extracted := by
  classical
  apply Classical.choice
  obtain ⟨bs,h,symbolic⟩ :=
    rawMergedBanks_output b a.state.chain a.name a.injectiveName a.cuts a.cutTable
      a.hadamard a.noReadOnly a.degree
  obtain ⟨N,fits,prep,readable,_,action⟩ :=
    rawMergePrepareOnly_zero b w a.state a.name a.injectiveName a.cuts a.cutTable
      a.hadamard a.noReadOnly a.degree a.widthExact h symbolic
  have hprog : (⟨a.decoded.width,a.decoded.program⟩ : (n : ℕ) × Program (Fin n)) = ⟨N,prep⟩ :=
    Option.some.inj (a.decoded.readable.symm.trans readable)
  obtain ⟨sameWidth,sameProg⟩ := Sigma.mk.inj_iff.mp hprog
  subst N
  obtain rfl : a.decoded.program = prep := eq_of_heq sameProg
  refine ⟨⟨extractionFreshNumbering h (factorExpandedBanks h) (factorExpandedBanks_perm h)
    (fun u => a.name u.val) (a.injectiveName.comp Subtype.val_injective),?_,?_⟩⟩
  · exact action
  · exact ⟨bs,h,symbolic,rfl⟩

/-- Isolate the resource from its dummy old block and its private work
without changing any of the addresses of the decoded native program. -/
def extractionResourceChart (a : PreparationOperand b w) : a.resource ⊕ a.pad ≃ Fin a.decoded.width :=
  (((Equiv.sumAssoc a.resource a.state.old.Wire
    (Fin (a.decoded.width-CanonicalMergeOldWidth a.state))).symm.trans
      (Equiv.sumCongr (Equiv.sumComm a.resource a.state.old.Wire) (Equiv.refl _))).trans
      (Equiv.sumCongr (a.extractionBase a.extracted.fresh) (Equiv.refl _))).trans
        (writePrefixLayout (CanonicalMergeOldWidth a.state) a.decoded.width a.decoded.fits)

theorem extractionResourceChart_resource (a : PreparationOperand b w) (r : a.resource) :
    (a.extractionResourceChart (.inl r)).val = a.localOldWidth + (a.extracted.fresh r).val := rfl

theorem decoded_extraction_resource (a : PreparationOperand b w) :
    run a.decoded.program (NativeBank.basis fun _ => false) =
      relabel a.extractionResourceChart (tensor a.outputResource (NativeBank.basis fun _ => false)) := by
  rw [a.extracted.action]
  unfold cleanPrefix
  rw [clean_tensor, ← tensor_zero_basis (X := a.state.old.Wire)
    (Y := Fin (a.decoded.width-CanonicalMergeOldWidth a.state))]
  funext x
  simp only [tensor,relabel]
  exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

end PreparationOperand

section Routing

variable {b k : ℕ} {w : Query} (ops : Fin k → PreparationOperand b w)

abbrev StagedResource := (Σ i : Fin k, (ops i).resource)
abbrev StagedPad := (Σ i : Fin k, (ops i).pad)

local instance stagedResourceDec : DecidableEq (StagedResource ops) := Classical.decEq _
local instance stagedPadDec : DecidableEq (StagedPad ops) := Classical.decEq _

def batchFreshNumbering :
    StagedResource ops ≃ Fin (∑ i, (ops i).freshWidth) :=
  (Equiv.sigmaCongrRight fun i => (ops i).extracted.fresh).trans finSigmaFinEquiv

theorem batchFreshNumbering_apply (i : Fin k) (v : (ops i).resource) :
    (batchFreshNumbering ops ⟨i,v⟩).val =
      (∑ j : Fin i.val, (ops (Fin.castLE i.isLt.le j)).freshWidth) + ((ops i).extracted.fresh v).val :=
  finSigmaFinEquiv_apply (n := fun j => (ops j).freshWidth) ⟨i,(ops i).extracted.fresh v⟩

/-- This second view of the existing preparation program uses each
decoded round's physical extraction register. The program and its slots
are the same as those of `preparationFamilyProgram`. -/
def batchExtractionLayout (live : ℕ) : Fin live ⊕ (StagedResource ops ⊕ StagedPad ops) ≃
    Fin (live + ∑ i, preparationBlockWidth ops i) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((splitFamily (L := fun i => (ops i).resource) (A := fun i => (ops i).pad)).symm.trans
      (Equiv.sigmaCongrRight fun i => (ops i).extractionResourceChart))).trans
        (preparationFamilyLayout ops live)

theorem batchExtractionLayout_resource (live : ℕ) (i : Fin k) (v : (ops i).resource) :
    (batchExtractionLayout ops live (.inr (.inl ⟨i,v⟩))).val =
      live + (∑ j : Fin i.val, (ops (Fin.castLE i.isLt.le j)).decoded.width) +
      (ops i).localOldWidth + ((ops i).extracted.fresh v).val := by
  change (preparationFamilyLayout ops live (.inr ⟨i,(ops i).extractionResourceChart (.inl v)⟩)).val = _
  rw [preparationFamilyLayout_block,PreparationOperand.extractionResourceChart_resource]
  simp only [PreparationOperand.decoded_width,Nat.add_assoc]

/-- Every resource is prepared on the extraction-numbered slice before
routing. The input ket outside the preparation blocks is arbitrary. -/
theorem preparationFamily_extraction_exact (live : ℕ) (ψ : Ket (Fin live)) :
    run (preparationFamilyProgram ops live)
        (relabel (preparationFamilyLayout ops live) (tensor ψ (NativeBank.basis fun _ => false))) =
      relabel (batchExtractionLayout ops live)
        (tensor ψ (tensor (productKet fun i => (ops i).outputResource)
          (NativeBank.basis fun _ => false))) := by
  classical
  let base := orderedFamily (List.finRange k) (List.nodup_finRange _) (fun i => (ops i).decoded.program)
  have acts : run base (NativeBank.basis fun _ => false) =
      productKet (fun i => run (ops i).decoded.program (NativeBank.basis fun _ => false)) := by
    rw [← product_zero_basis (L := fun i => Fin (preparationBlockWidth ops i))]
    exact orderedFamily_exact _ _ (fun i => List.mem_finRange i) _ _
  change run ((parallel ([] : Program (Fin live)) base).map (Layer.rename _)) _ = _
  rw [rename_run,parallel_run,run_nil,acts]
  simp only [PreparationOperand.decoded_extraction_resource]
  rw [← product_zero_basis (L := fun i => (ops i).pad)]
  funext x
  simp only [relabel,tensor]
  apply congrArg ((ψ ((x ∘ preparationFamilyLayout ops live) ∘ Sum.inl)) * ·)
  exact Finset.prod_mul_distrib

/-- Two resource registers followed by the live data and pad registers,
viewed in the order used by the already allocated preparation frame. -/
def prepTransferOrder (L R P : Type) :
    ((R ⊕ R) ⊕ (L ⊕ P)) ≃ (L ⊕ (R ⊕ P)) ⊕ R where
  toFun
    | .inl (.inl r) => .inl (.inr (.inl r))
    | .inl (.inr r) => .inr r
    | .inr (.inl l) => .inl (.inl l)
    | .inr (.inr p) => .inl (.inr (.inr p))
  invFun
    | .inl (.inl l) => .inr (.inl l)
    | .inl (.inr (.inl r)) => .inl (.inl r)
    | .inl (.inr (.inr p)) => .inr (.inr p)
    | .inr r => .inl (.inr r)
  left_inv := by rintro ((r|r)|(l|p)) <;> rfl
  right_inv := by rintro ((l|(r|p))|r) <;> rfl

abbrev routedPreparationWidth (live : ℕ) :=
  live + (∑ i, preparationBlockWidth ops i) + ∑ i, (ops i).freshWidth

/-- The destination resource bank occupies a fresh suffix, ordered by
round and then by the original round's extraction numbering. -/
def batchDestinationLayout (live : ℕ) :
    (Fin live ⊕ (StagedResource ops ⊕ StagedPad ops)) ⊕ StagedResource ops ≃
      Fin (routedPreparationWidth ops live) :=
  (Equiv.sumCongr (batchExtractionLayout ops live) (batchFreshNumbering ops)).trans finSumFinEquiv

def batchTransferLayout (live : ℕ) :
    (StagedResource ops ⊕ StagedResource ops) ⊕ (Fin live ⊕ StagedPad ops) ≃
      Fin (routedPreparationWidth ops live) :=
  (prepTransferOrder _ _ _).trans (batchDestinationLayout ops live)

/-- Physical source of an exchange gate on one round resource. -/
theorem batchTransferLayout_source (live : ℕ) (i : Fin k) (v : (ops i).resource) :
    (batchTransferLayout ops live (.inl (.inl ⟨i,v⟩))).val =
      live + (∑ j : Fin i.val, (ops (Fin.castLE i.isLt.le j)).decoded.width) +
      (ops i).localOldWidth + ((ops i).extracted.fresh v).val :=
  batchExtractionLayout_resource ops live i v

/-- Physical destination of the same exchange gate. Its address depends
only on the two prefix sums and the local extraction coordinate. -/
theorem batchTransferLayout_destination (live : ℕ) (i : Fin k) (v : (ops i).resource) :
    (batchTransferLayout ops live (.inl (.inr ⟨i,v⟩))).val =
      live + (∑ j, preparationBlockWidth ops j) +
      (∑ j : Fin i.val, (ops (Fin.castLE i.isLt.le j)).freshWidth) + ((ops i).extracted.fresh v).val := by
  change live + (∑ j, preparationBlockWidth ops j) + (batchFreshNumbering ops ⟨i,v⟩).val = _
  rw [batchFreshNumbering_apply]
  omega

/-- Make the resource exchange explicit as three native parallel clocks.
The old input and unused preparation wires are outside the exchange. -/
def batchResourceTransfer (live : ℕ) : Program (Fin (routedPreparationWidth ops live)) :=
  (parallel (Reversible.swapRegisters (A := StagedResource ops))
    ([] : Program (Fin live ⊕ StagedPad ops))).map
      (Layer.rename (batchTransferLayout ops live).toEmbedding)

theorem batchResourceTransfer_depth (live : ℕ) :
    depth (batchResourceTransfer ops live) = 3 := by
  unfold batchResourceTransfer depth
  rw [List.length_map]
  change depth (parallel (Reversible.swapRegisters (A := StagedResource ops))
    ([] : Program (Fin live ⊕ StagedPad ops))) = _
  rw [parallel_depth]
  rfl

private theorem transferFactors {L R P W : Type} (e : (L ⊕ (R ⊕ P)) ⊕ R ≃ W)
    (ψ : Ket L) (χ σ : Ket R) (rest : Ket P) :
    relabel ((prepTransferOrder L R P).trans e) (tensor (tensor χ σ) (tensor ψ rest)) =
      relabel e (tensor (tensor ψ (tensor χ rest)) σ) := by
  funext x
  let l := fun j => x (e (.inl (.inl j)))
  let s := fun j => x (e (.inl (.inr (.inl j))))
  let p := fun j => x (e (.inl (.inr (.inr j))))
  let t := fun j => x (e (.inr j))
  change (χ s * σ t) * (ψ l * rest p) = (ψ l * (χ s * rest p)) * σ t
  ac_rfl

/-- Exact transfer, including the case of arbitrary staging and target
resource kets. The two resource banks are exchanged with phase one. -/
theorem batchResourceTransfer_exact (live : ℕ) (ψ : Ket (Fin live))
    (χ σ : Ket (StagedResource ops)) (rest : Ket (StagedPad ops)) :
    run (batchResourceTransfer ops live)
        (relabel (batchDestinationLayout ops live) (tensor (tensor ψ (tensor χ rest)) σ)) =
      relabel (batchDestinationLayout ops live) (tensor (tensor ψ (tensor σ rest)) χ) := by
  have swap : run Reversible.swapRegisters (tensor χ σ) = tensor σ χ := by
    funext x
    rw [Reversible.swap_action]
    exact mul_comm _ _
  rw [← transferFactors (batchDestinationLayout ops live) ψ χ σ rest, batchResourceTransfer]
  change run ((parallel (Reversible.swapRegisters (A := StagedResource ops))
    ([] : Program (Fin live ⊕ StagedPad ops))).map
    (Layer.rename (batchTransferLayout ops live).toEmbedding)) (relabel (batchTransferLayout ops live)
      (tensor (tensor χ σ) (tensor ψ rest))) = _
  rw [rename_run,parallel_run,run_nil,swap]
  exact transferFactors (batchDestinationLayout ops live) ψ σ χ rest

/-- The transfer is Clifford and can be part of the collected input
Clifford instead of a separate charged native segment. -/
theorem batchResourceTransfer_clifford (live : ℕ) : CliffordProgram (batchResourceTransfer ops live) := by
  let row := Scatter.layer (some : StagedResource ops → Option (StagedResource ops))
  have fan : CliffordProgram [row] := by
    intro l hl g hg
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    rfl
  have swap : CliffordProgram (Reversible.swapRegisters (A := StagedResource ops)) := by
    change CliffordProgram ([row] ++ ([row].map
      (Layer.rename (Equiv.sumComm (StagedResource ops) (StagedResource ops)).toEmbedding)) ++ [row])
    exact (fan.append (fan.rename _)).append fan
  exact swap.pad.rename _

/-- View the permanent live-and-resource block first, with
the old staging and padding wires grouped separately. -/
def collectedResourceOrder (L R P : Type) :
    ((L ⊕ R) ⊕ (R ⊕ P)) ≃ (L ⊕ (R ⊕ P)) ⊕ R where
  toFun
    | .inl (.inl l) => .inl (.inl l)
    | .inl (.inr r) => .inr r
    | .inr (.inl r) => .inl (.inr (.inl r))
    | .inr (.inr p) => .inl (.inr (.inr p))
  invFun
    | .inl (.inl l) => .inl (.inl l)
    | .inl (.inr (.inl r)) => .inr (.inl r)
    | .inl (.inr (.inr p)) => .inr (.inr p)
    | .inr r => .inl (.inr r)
  left_inv := by rintro ((l|r)|(r|p)) <;> rfl
  right_inv := by rintro ((l|(r|p))|r) <;> rfl

def collectedResourceLayout (live : ℕ) :
    (Fin live ⊕ StagedResource ops) ⊕ (StagedResource ops ⊕ StagedPad ops) ≃
      Fin (routedPreparationWidth ops live) :=
  (collectedResourceOrder _ _ _).trans (batchDestinationLayout ops live)

private theorem collectedResourceFactors {L R P W : Type} (e : (L ⊕ (R ⊕ P)) ⊕ R ≃ W)
    (ψ : Ket L) (χ σ : Ket R) (rest : Ket P) :
    relabel e (tensor (tensor ψ (tensor σ rest)) χ) =
      relabel ((collectedResourceOrder L R P).trans e) (tensor (tensor ψ χ) (tensor σ rest)) := by
  funext x
  let l := fun j => x (e (.inl (.inl j)))
  let s := fun j => x (e (.inl (.inr (.inl j))))
  let p := fun j => x (e (.inl (.inr (.inr j))))
  let t := fun j => x (e (.inr j))
  change (ψ l * (σ s * rest p)) * χ t = (ψ l * χ t) * (σ s * rest p)
  ac_rfl

/-- The full program charges the maximum of the genuine preparation
depths, then the three-clock physical exchange. -/
def batchPrepareAndRoute (live : ℕ) : Program (Fin (routedPreparationWidth ops live)) :=
  ((parallel (preparationFamilyProgram ops live) ([] : Program (Fin (∑ i, (ops i).freshWidth)))).map
    (Layer.rename finSumFinEquiv.toEmbedding)) ++ batchResourceTransfer ops live

theorem batchPrepareAndRoute_depth (live : ℕ) :
    depth (batchPrepareAndRoute ops live) ≤ 65 + catDepth (max b 5) := by
  let prep := preparationFamilyProgram ops live
  have dep : depth prep ≤ 62 + catDepth (max b 5) :=
    (preparationFamily_exact ops live (NativeBank.basis fun _ => false)).1
  have move := batchResourceTransfer_depth ops live
  have eq : depth ((parallel prep ([] : Program (Fin (∑ i, (ops i).freshWidth)))).map
      (Layer.rename finSumFinEquiv.toEmbedding)) = depth prep := by
    simp only [depth,List.length_map]
    change depth (parallel prep ([] : Program (Fin (∑ i, (ops i).freshWidth)))) = depth prep
    rw [parallel_depth]
    exact Nat.max_zero _
  change depth (batchPrepareAndRoute ops live) ≤ _
  rw [show depth (batchPrepareAndRoute ops live) = depth prep + 3 by
    simp only [batchPrepareAndRoute,depth,List.length_append]
    change depth ((parallel prep ([] : Program (Fin (∑ i, (ops i).freshWidth)))).map
      (Layer.rename finSumFinEquiv.toEmbedding)) + depth (batchResourceTransfer ops live) = _
    rw [eq,move]
    rfl]
  omega

/-- Routing returns both the staging resource wires and all other pads to
zero. The permanent resource bank carries the product of the actual
round resources, independently of the live ket. -/
theorem batchPrepareAndRoute_exact (live : ℕ) (ψ : Ket (Fin live)) :
    run (batchPrepareAndRoute ops live)
        (relabel finSumFinEquiv (tensor (relabel (preparationFamilyLayout ops live)
          (tensor ψ (NativeBank.basis fun _ => false)))
          (NativeBank.basis fun _ : Fin (∑ i, (ops i).freshWidth) => false))) =
      relabel (collectedResourceLayout ops live)
        (tensor (tensor ψ (productKet fun i => (ops i).outputResource))
          (NativeBank.basis fun _ => false)) := by
  let χ := productKet fun i => (ops i).outputResource
  let σ := NativeBank.basis (fun _ : StagedResource ops => false)
  let rest := NativeBank.basis (fun _ : StagedPad ops => false)
  rw [batchPrepareAndRoute,run_append,rename_run,parallel_run,run_nil,
    preparationFamily_extraction_exact]
  have first : relabel finSumFinEquiv
      (tensor (relabel (batchExtractionLayout ops live) (tensor ψ (tensor χ rest)))
        (NativeBank.basis fun _ : Fin (∑ i, (ops i).freshWidth) => false)) =
      relabel (batchDestinationLayout ops live) (tensor (tensor ψ (tensor χ rest)) σ) := by
    rw [← relabel_zero_basis (batchFreshNumbering ops)]
    rfl
  change run (batchResourceTransfer ops live)
    (relabel finSumFinEquiv (tensor (relabel (batchExtractionLayout ops live) (tensor ψ (tensor χ rest))) _)) = _
  rw [first,batchResourceTransfer_exact,collectedResourceFactors]
  change relabel (collectedResourceLayout ops live) (tensor (tensor ψ χ) (tensor σ rest)) = _
  rw [show tensor σ rest = NativeBank.basis (fun _ => false) from tensor_zero_basis]

end Routing

section SourceQueries

/-- Read the resource extent of one fixed round from its actual compact tape. -/
@[no_expose] def ordinaryRoundFreshWidth (round : ℕ) : Query :=
  .reindex (queryThrough (rawExteriorFreshWidth 12) (compactRoundEmitter ordinaryBodyOperand round))
    (smallQuery 0)

theorem ordinaryRoundFreshWidth_eval {n k : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) (request : ℕ) :
    (ordinaryRoundFreshWidth i.val).eval (Input.ofList (encode p).bits) request =
      (ordinaryPreparationSet p ordinary k i).freshWidth := by
  let a := ordinaryPreparationSet p ordinary k i
  change (rawExteriorFreshWidth 12).eval
    ((compactRoundEmitter ordinaryBodyOperand i.val).output (Input.ofList (encode p).bits))
    ((smallQuery 0).eval (Input.ofList (encode p).bits) request) = _
  rw [ordinaryCompactRoundEmitter_output p ordinary,smallQuery_eval]
  change (rawExteriorFreshWidth 12).eval a.tape 0 = a.freshWidth
  obtain ⟨bs,h,trace⟩ := a.extracted.source_numbering
  dsimp only at trace
  have symbolic := trace.1
  let old := fun w : a.state.chain.Register => a.name w.val
  have oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  have bank : (rawExteriorBanks 12).output a.tape =
      nestedNameTape (encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)) := by
    rw [rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  exact rawExteriorFreshWidth_eval 12 a.state.chain a.name a.injectiveName a.cuts a.cutTable
    a.hadamard a.noReadOnly a.degree h bank

private def ordinaryRoundOldWidth (round : ℕ) : Query :=
  .reindex (queryThrough exteriorOldCount (compactRoundEmitter ordinaryBodyOperand round)) (smallQuery 0)

/-- Iterate over the local extraction rank to address the source of a
physical transfer gate. No resource descriptor is part of the input. -/
@[no_expose] def ordinaryTransferSourceQuery (round : ℕ) : Query :=
  ordinaryPreparationWireQuery round (.arithAt .add (ordinaryRoundOldWidth round)
    (positionQuery (ordinaryRoundFreshWidth round).outputDegree))

/-- Address the other end of the gate on the contiguous permanent
resource suffix, using the same local extraction rank. -/
@[no_expose] def ordinaryTransferDestinationQuery (roundCount round : ℕ) : Query :=
  .arithAt .add (.arithAt .add (.arithAt .add (.reindex logicalWidthQuery (smallQuery 0))
    (sumQueries (fun j => declaredCircuitWidth (ordinaryRoundPreparation j)) roundCount))
    (sumQueries ordinaryRoundFreshWidth round))
    (positionQuery (ordinaryRoundFreshWidth round).outputDegree)

/-- The two source queries produce the exact endpoints of each physical
exchange. Every local rank below the reported fresh width is used once. -/
theorem ordinaryTransferQueries_eval {n k : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k)
    (r : Fin ((ordinaryPreparationSet p ordinary k i).freshWidth)) :
    let ops := ordinaryPreparationSet p ordinary k
    let v := (ops i).extracted.fresh.symm r
    let t := Input.ofList (encode p).bits
    (ordinaryTransferSourceQuery i.val).eval t r.val =
      (batchTransferLayout ops n (.inl (.inl ⟨i,v⟩))).val ∧
    (ordinaryTransferDestinationQuery k i.val).eval t r.val =
      (batchTransferLayout ops n (.inl (.inr ⟨i,v⟩))).val := by
  let ops := ordinaryPreparationSet p ordinary k
  let v := (ops i).extracted.fresh.symm r
  let t := Input.ofList (encode p).bits
  change (ordinaryTransferSourceQuery i.val).eval t r.val =
      (batchTransferLayout ops n (.inl (.inl ⟨i,v⟩))).val ∧
    (ordinaryTransferDestinationQuery k i.val).eval t r.val =
      (batchTransferLayout ops n (.inl (.inr ⟨i,v⟩))).val
  have rankBound : r.val < (t.length+2)^(ordinaryRoundFreshWidth i.val).outputDegree :=
    r.isLt.trans (ordinaryRoundFreshWidth_eval p ordinary i r.val ▸
      (ordinaryRoundFreshWidth i.val).eval_lt t r.val)
  have rank : ((ops i).extracted.fresh v).val = r.val :=
    congrArg Fin.val ((ops i).extracted.fresh.apply_symm_apply r)
  constructor
  · let slot := (ops i).extractionResourceChart (.inl v)
    change (ordinaryPreparationWireQuery i.val _).eval t r.val =
      (preparationFamilyLayout ops n (.inr ⟨i,slot⟩)).val
    apply ordinaryPreparationWireQuery_eval p ordinary i slot _ r.val
    have old : (ordinaryRoundOldWidth i.val).eval t r.val = (ops i).localOldWidth := by
      change exteriorOldCount.eval ((compactRoundEmitter ordinaryBodyOperand i.val).output t)
        ((smallQuery 0).eval t r.val) = _
      rw [ordinaryCompactRoundEmitter_output p ordinary,smallQuery_eval]
      exact (ops i).widthExact
    change (ordinaryRoundOldWidth i.val).eval t r.val + _ = slot.val
    rw [old,positionQuery_eval _ _ _ rankBound,PreparationOperand.extractionResourceChart_resource,rank]
  · rw [batchTransferLayout_destination,rank]
    change logicalWidthQuery.eval t ((smallQuery 0).eval t r.val) +
      (sumQueries (fun j => declaredCircuitWidth (ordinaryRoundPreparation j)) k).eval t r.val +
      (sumQueries ordinaryRoundFreshWidth i.val).eval t r.val + _ = _
    rw [smallQuery_eval,show logicalWidthQuery.eval t 0 = n from readFirstUnary _ _,
      sumQueries_eval,sumQueries_eval,positionQuery_eval _ _ _ rankBound,
      ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    congr 2
    · apply congrArg (n + ·)
      apply Finset.sum_congr rfl
      intro j _
      exact (declaredCircuitWidth_congr _ _ _ _ (ordinaryRoundPreparation_output p ordinary j) _ _).trans
        ((ops j).decoded_width r.val)
    · apply Finset.sum_congr rfl
      intro j _
      exact ordinaryRoundFreshWidth_eval p ordinary (Fin.castLE i.isLt.le j) r.val

theorem ordinaryTransferQueries_workspace (roundCount round : ℕ) :
    ∃ C : ℕ, ∀ n,
      (ordinaryTransferSourceQuery round).workspaceBits n ≤ C * Nat.clog 2 (n+2) ∧
      (ordinaryTransferDestinationQuery roundCount round).workspaceBits n ≤ C * Nat.clog 2 (n+2) := by
  let l := ordinaryTransferSourceQuery round
  let r := ordinaryTransferDestinationQuery roundCount round
  refine ⟨max (l.workWords * l.workDegree) (r.workWords * r.workDegree),fun n => ⟨?_,?_⟩⟩
  · exact (l.workspaceBits_le n).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · exact (r.workspaceBits_le n).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

end SourceQueries
end

end DepthReduction.Uniform.TerminalMergeReceiver
