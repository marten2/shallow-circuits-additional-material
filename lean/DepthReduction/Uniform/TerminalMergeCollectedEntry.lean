module

public import DepthReduction.Uniform.TerminalMergeTransferEmission
public import DepthReduction.Uniform.TerminalMergeExteriorCliffords
public import DepthReduction.Uniform.TerminalMergePaddedLocalOutput

/-! # The input Clifford on the permanent preparation-resource chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks
  TerminalNamedCut TerminalSeedSerialize TerminalSerializedChain MergeViewDriver VirtualOperand TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Merge.decRes

private theorem nestedNameTape_injective : Function.Injective nestedNameTape := by
  intro x y h
  have pieces := congrArg Input.toList h
  simp only [nestedNameTape,Input.toList_ofList] at pieces
  let get := getList (getList getNat)
  have getTerm : ∀ a rest, getList getNat (putTerm a ++ rest) = some (a,rest) :=
    getList_putList putNat getNat getNat_putNat
  have getBank : ∀ a rest, get (putBank a ++ rest) = some (a,rest) :=
    getList_putList putTerm _ getTerm
  have eq := congrArg (fun z => getList get (z ++ [])) pieces
  rw [getList_putList putBank get getBank,getList_putList putBank get getBank,Option.some.injEq,Prod.mk.injEq] at eq
  exact eq.1

namespace PreparationOperand

variable {b : ℕ} {w : Query}

/-- The input exterior uses the same extraction numbering as the actual
preparation. Equality of raw symbolic bytes fixes the occurrence order. -/
theorem readEntryOnExtraction (a : PreparationOperand b w) :
    ∃ p : Program (Fin (CanonicalMergeOldWidth a.state)),
      read ((rawPhysicalExteriorCode false b w).output a.tape).toList =
        some ⟨CanonicalMergeOldWidth a.state,p⟩ ∧ CliffordProgram p ∧
      ∀ ξ : Ket (a.state.old.Wire ⊕ a.resource),
        run p (relabel (a.extractionBase a.extracted.fresh) ξ) =
          relabel (a.extractionBase a.extracted.fresh) (run (ι := Wl a.state.chain a.state.spectators.Wire) (enterProg a.state.chain a.state.spectators.Wire) ξ) := by
  let c := a.state.chain
  let old := fun v : c.Register => a.name v.val
  have oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  obtain ⟨bs,h,trace⟩ := a.extracted.source_numbering
  dsimp only at trace
  obtain ⟨bs',h',p,q,symbolic,entry,exit,act,_⟩ := rawPhysicalExterior_output b w a.state a.name
    a.injectiveName a.cuts a.cutTable a.hadamard a.noReadOnly a.degree a.widthExact
  have encodedInj : Function.Injective (List.map (List.map (List.map (factorSymbolicName old)))) :=
    List.map_injective_iff.mpr (List.map_injective_iff.mpr (List.map_injective_iff.mpr
      (factorSymbolicName_injective old oldInj)))
  have same := encodedInj (nestedNameTape_injective (trace.1.symm.trans symbolic))
  subst bs'
  have bank : (rawExteriorBanks b).output a.tape =
      nestedNameTape (encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)) := by
    rw [rawExteriorBanks,Transducer.comp_output,trace.1]
    exact factorPhysicalBanks_output old oldInj h
  have fresh := rawExteriorFreshWidth_eval b c a.name a.injectiveName a.cuts a.cutTable
    a.hadamard a.noReadOnly a.degree h bank
  have width : (Query.addLengths w (rawExteriorFreshWidth b)).eval a.tape 0 = CanonicalMergeOldWidth a.state := by
    change w.eval a.tape 0 + (rawExteriorFreshWidth b).eval a.tape 0 = _
    change w.eval (mergeTape a.cuts (encodedBanks c a.name)) 0 +
      (rawExteriorFreshWidth b).eval (mergeTape a.cuts (encodedBanks c a.name)) 0 = _
    rw [a.widthExact,fresh]
  have hp := (emittedMergeExterior_cliffords b w a.state a.name a.injectiveName a.cuts a.cutTable
    a.hadamard a.noReadOnly a.degree a.widthExact p q entry exit).1.1
  refine ⟨p,?_,hp,?_⟩
  · rw [rawPhysicalExteriorCode,Transducer.append_output,unaryStream_output,width]
    change read (Input.append (Input.ofList (putNat _)) ((rawEnterSerializer b w).output a.tape)).toList = _
    rw [show (rawEnterSerializer b w).output a.tape = _ from entry,Input.append_ofList,Input.toList_ofList]
    exact read_encode_bits p
  · intro ξ
    rw [trace.2]
    exact act ξ

end PreparationOperand

section Placement

variable {b k : ℕ} {w : Query} (ops : Fin k → PreparationOperand b w)
variable (live : ℕ) {Extra : Type}

abbrev EarlierResource (i : Fin k) := Σ j : Fin i.val, (ops (Fin.castLE i.isLt.le j)).resource

/-- The old sites may use the live prefix, a strictly earlier permanent
resource slot, or a separately retained seed/elimination register. -/
abbrev PreviousSites (i : Fin k) := Fin live ⊕ (EarlierResource ops i ⊕ Extra)
abbrev CollectedAmbient := Fin (routedPreparationWidth ops live) ⊕ Extra

def earlierResourceEmbedding (i : Fin k) : EarlierResource ops i ↪ StagedResource ops where
  toFun r := ⟨Fin.castLE i.isLt.le r.1,r.2⟩
  inj' := by
    rintro ⟨j,v⟩ ⟨j',v'⟩ h
    have jEq : j = j' := Fin.ext (congrArg (fun z : StagedResource ops => z.1.val) h)
    subst j'
    exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h).2

/-- The prior coordinates identify with a subset of the live and permanent
resource chart, together with independently allocated extra wires. -/
def collectedPreviousChart (i : Fin k) :
    PreviousSites ops live i (Extra := Extra) ↪ CollectedAmbient ops live (Extra := Extra) :=
  (Equiv.sumAssoc (Fin live) (EarlierResource ops i) Extra).symm.toEmbedding.trans
    ((((Function.Embedding.refl (Fin live)).sumMap (earlierResourceEmbedding ops i)).trans
      (Function.Embedding.inl.trans (collectedResourceLayout ops live).toEmbedding)).sumMap
      (Function.Embedding.refl Extra))

private theorem previousChart_apart (i : Fin k) (v : PreviousSites ops live i (Extra := Extra))
    (r : (ops i).resource) : collectedPreviousChart ops live i v ≠
      Sum.inl (collectedResourceLayout ops live (.inl (.inr ⟨i,r⟩))) := by
  intro eq
  rcases v with v | (⟨j,s⟩|v)
  · have conflict : (Sum.inl v : Fin live ⊕ StagedResource ops) = Sum.inr ⟨i,r⟩ :=
      Sum.inl.inj ((collectedResourceLayout ops live).injective (Sum.inl.inj eq))
    cases conflict
  · have idx : (Fin.castLE i.isLt.le j : Fin k) = i := congrArg Sigma.fst
      (Sum.inr.inj (Sum.inl.inj ((collectedResourceLayout ops live).injective (Sum.inl.inj eq))))
    exact j.isLt.ne (congrArg Fin.val idx)
  · cases eq

/-- The round's own resource is distinct from the allowable old coordinates
by construction, including when a previous round has no resource wires. -/
def collectedRoundFrame (i : Fin k) (old : (ops i).state.old.Wire ↪ PreviousSites ops live i (Extra := Extra)) :
    ((ops i).state.old.Wire ⊕ (ops i).resource) ↪ CollectedAmbient ops live (Extra := Extra) :=
  let oldPlace := old.trans (collectedPreviousChart ops live i)
  let resPlace := fun r : (ops i).resource =>
    (Sum.inl (collectedResourceLayout ops live (.inl (.inr ⟨i,r⟩))) : CollectedAmbient ops live)
  ⟨Sum.elim oldPlace resPlace,by
    rintro (a|a) (d|d) eq
    · exact congrArg Sum.inl (oldPlace.injective eq)
    · exact (previousChart_apart ops live i (old a) d eq).elim
    · exact (previousChart_apart ops live i (old d) a eq.symm).elim
    · apply congrArg Sum.inr
      have res : (⟨i,a⟩ : StagedResource ops) = ⟨i,d⟩ :=
        Sum.inr.inj (Sum.inl.inj ((collectedResourceLayout ops live).injective (Sum.inl.inj eq)))
      exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp res).2⟩

/-- Local exterior wire IDs are decoded through the same actual extraction
numbering as the resource transfer. -/
def collectedRoundPlacement (i : Fin k) (old : (ops i).state.old.Wire ↪ PreviousSites ops live i (Extra := Extra)) :
    Fin (CanonicalMergeOldWidth (ops i).state) ↪ CollectedAmbient ops live (Extra := Extra) :=
  ((ops i).extractionBase (ops i).extracted.fresh).symm.toEmbedding.trans (collectedRoundFrame ops live i old)

theorem collectedRoundPlacement_resource (i : Fin k)
    (old : (ops i).state.old.Wire ↪ PreviousSites ops live i (Extra := Extra)) (r : (ops i).resource) :
    collectedRoundPlacement ops live i old ((ops i).extractionBase (ops i).extracted.fresh (.inr r)) =
      .inl (batchTransferLayout ops live (.inl (.inr ⟨i,r⟩))) := by
  change collectedRoundFrame ops live i old
    (((ops i).extractionBase (ops i).extracted.fresh).symm ((ops i).extractionBase (ops i).extracted.fresh (.inr r))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem collectedRoundPlacement_old (i : Fin k)
    (old : (ops i).state.old.Wire ↪ PreviousSites ops live i (Extra := Extra)) (v : (ops i).state.old.Wire) :
    collectedRoundPlacement ops live i old ((ops i).extractionBase (ops i).extracted.fresh (.inl v)) =
      collectedPreviousChart ops live i (old v) := by
  change collectedRoundFrame ops live i old
    (((ops i).extractionBase (ops i).extracted.fresh).symm ((ops i).extractionBase (ops i).extracted.fresh (.inl v))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end Placement

theorem renameRun_congr {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (e : A ↪ B) (p q : Program A) (action : ∀ ψ, run p ψ = run q ψ) (ξ : Ket B) :
    run (p.map (Layer.rename e)) ξ = run (q.map (Layer.rename e)) ξ := by
  classical
  let chart := placeEquiv e
  have placed (f : Program A) : (parallel f ([] : Program (PlaceOut e))).map (Layer.rename chart.toEmbedding) =
      f.map (Layer.rename e) := by
    rw [parallel_nil_eq,map_rename_rename]
    apply rename_congr
    intro x
    exact placeEquiv_inl e x
  rw [← placed p,← placed q,← Kernels.relabel_relabel_symm chart ξ,rename_run,rename_run]
  apply congrArg (relabel chart)
  funext x
  let v := x ∘ Sum.inl
  let u := x ∘ Sum.inr
  have glue : Sum.elim v u = x := by
    funext j
    cases j <;> rfl
  rw [← glue]
  change Spectator.slice (run (parallel p []) (relabel chart.symm ξ)) u v =
    Spectator.slice (run (parallel q []) (relabel chart.symm ξ)) u v
  rw [Spectator.parallel_slice,Spectator.parallel_slice,action]

section Entry

variable {b k : ℕ} {w : Query} (ops : Fin k → PreparationOperand b w)
variable (live : ℕ) {Extra : Type} [Fintype Extra] [DecidableEq Extra]

def collectedEntryProgram (i : Fin k)
    (old : (ops i).state.old.Wire ↪ PreviousSites ops live i (Extra := Extra)) :
    Program (CollectedAmbient ops live (Extra := Extra)) :=
  (enterProg (ops i).state.chain (ops i).state.spectators.Wire).map
    (Layer.rename (A := Wl (ops i).state.chain (ops i).state.spectators.Wire) (collectedRoundFrame ops live i old))

/-- Source bytes, native Clifford alphabet, and arbitrary-ambient-ket
action for the entry on the permanent chart. -/
theorem collectedEntry_read (i : Fin k)
    (old : (ops i).state.old.Wire ↪ PreviousSites ops live i (Extra := Extra)) :
    let a := ops i
    ∃ p : Program (Fin (CanonicalMergeOldWidth a.state)),
      read ((rawPhysicalExteriorCode false b w).output a.tape).toList =
        some ⟨CanonicalMergeOldWidth a.state,p⟩ ∧
      let compiled := p.map (Layer.rename (collectedRoundPlacement ops live i old))
      CliffordProgram compiled ∧
      ∀ ξ, run compiled ξ = run (collectedEntryProgram ops live i old) ξ := by
  let a := ops i
  obtain ⟨p,h,cliff,act⟩ := a.readEntryOnExtraction
  let e : Wl a.state.chain a.state.spectators.Wire ≃ Fin (CanonicalMergeOldWidth a.state) :=
    a.extractionBase a.extracted.fresh
  let right := enterProg a.state.chain a.state.spectators.Wire
  let f := collectedRoundPlacement ops live i old
  have localAct (ψ : Ket (Fin (CanonicalMergeOldWidth a.state))) :
      run p ψ = run (right.map (Layer.rename e.toEmbedding)) ψ := by
    let ξ := relabel e.symm ψ
    have same := (act ξ).trans (rename_run e right ξ).symm
    rwa [Kernels.relabel_relabel_symm] at same
  refine ⟨p,h,cliff.rename f,fun ξ => ?_⟩
  change run (p.map (Layer.rename f)) ξ = run (collectedEntryProgram ops live i old) ξ
  rw [renameRun_congr f p _ localAct ξ,map_rename_rename]
  unfold collectedEntryProgram
  congr 1
  apply rename_congr
  intro v
  change collectedRoundFrame ops live i old (e.symm (e v)) = collectedRoundFrame ops live i old v
  rw [Equiv.symm_apply_apply]

/-- An exact decoded transfer can be followed by the placed input exterior.
The operator equality is valid on arbitrary kets, including entanglement
with the retained extra register. -/
theorem collectedEntry_afterTransfer (i : Fin k)
    (old : (ops i).state.old.Wire ↪ PreviousSites ops live i (Extra := Extra))
    (tr : Program (Fin (routedPreparationWidth ops live)))
    (transfer : ∀ ψ, run tr ψ = run (batchResourceTransfer ops live) ψ) :
    let a := ops i
    ∃ p : Program (Fin (CanonicalMergeOldWidth a.state)),
      read ((rawPhysicalExteriorCode false b w).output a.tape).toList =
        some ⟨CanonicalMergeOldWidth a.state,p⟩ ∧
      let rawEntry := p.map (Layer.rename (collectedRoundPlacement ops live i old))
      let placedTransfer := tr.map (Layer.rename (Function.Embedding.inl : _ ↪ CollectedAmbient ops live))
      let reference := (batchResourceTransfer ops live).map (Layer.rename
        (Function.Embedding.inl : _ ↪ CollectedAmbient ops live))
      CliffordProgram (reference ++ rawEntry) ∧
      ∀ ξ, run (placedTransfer ++ rawEntry) ξ =
        run (reference ++ collectedEntryProgram ops live i old) ξ := by
  obtain ⟨p,h,cliff,action⟩ := collectedEntry_read ops live i old
  refine ⟨p,h,((batchResourceTransfer_clifford ops live).rename Function.Embedding.inl).append cliff,?_⟩
  intro ξ
  rw [run_append,run_append,renameRun_congr _ tr _ transfer ξ,action]

end Entry

/-- At a runtime-selected round the bytes for the local entry come from
the original source. Its placed action is the same input Clifford used by
the manuscript on the permanent round resource. The old-origin map is a
separate input to this placement proof. -/
theorem ordinaryPaddedCollectedEntry (K : ℕ) {Extra : Type} [Fintype Extra] [DecidableEq Extra] :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      let ops := ordinaryPreparationSet p ord (j+1)
      ∀ (i : Fin (j+1)) (old : (ops i).state.old.Wire ↪ PreviousSites ops n i (Extra := Extra)),
        let a := ops i
        let emitter := rawPhysicalExteriorCode false 12 exteriorOldCount
        ∃ (bytes : List Bool) (out : Program (Fin (CanonicalMergeOldWidth a.state))),
          Padded.Writes (paddedLocalOutputTick emitter C E j root i)
            (some (Padded.initial (compilerGraphTarget j))) bytes ∧
          read bytes = some ⟨CanonicalMergeOldWidth a.state,out⟩ ∧
          let placed := out.map (Layer.rename (collectedRoundPlacement ops n i old))
          CliffordProgram placed ∧ ∀ ξ, run placed ξ = run (collectedEntryProgram ops n i old) ξ := by
  obtain ⟨C,E,h⟩ := ordinaryPaddedLocalOutput_stream K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j ops i old a emitter
  obtain ⟨out,parsed,cliff,action⟩ := collectedEntry_read ops n i old
  refine ⟨(emitter.output (operandTapeAt root i.val)).toList,out,h p ord shallow i emitter,?_,cliff,action⟩
  have tape : operandTapeAt root i.val = a.tape := ordinaryCompactRoundEmitter_output p ord i.val
  rw [tape]
  exact parsed

section Product

variable {b k : ℕ} {w : Query} (ops : Fin k → PreparationOperand b w)
variable (live : ℕ) {Extra : Type} [Fintype Extra] [DecidableEq Extra]
variable (old : (i : Fin k) → (ops i).state.old.Wire ↪ PreviousSites ops live i (Extra := Extra))

def collectedEntryPart (i : Fin k) : Program (Fin (CanonicalMergeOldWidth (ops i).state)) :=
  Classical.choose (collectedEntry_read ops live i (old i))

theorem collectedEntryPart_read (i : Fin k) :
    read ((rawPhysicalExteriorCode false b w).output (ops i).tape).toList =
      some ⟨CanonicalMergeOldWidth (ops i).state,collectedEntryPart ops live old i⟩ :=
  (Classical.choose_spec (collectedEntry_read ops live i (old i))).1

/-- Accumulate the decoded entry exteriors in round order on one register.
They act after the physical transfer has filled all permanent resource slots. -/
def collectedEntryProduct (tr : Program (Fin (routedPreparationWidth ops live))) :
    Program (CollectedAmbient ops live (Extra := Extra)) :=
  tr.map (Layer.rename Function.Embedding.inl) ++ (List.finRange k).flatMap fun i =>
    (collectedEntryPart ops live old i).map (Layer.rename (collectedRoundPlacement ops live i (old i)))

/-- A single Clifford product agrees with the decoded transfer and every
placed local entry. The quantified old map describes wire origins only. -/
theorem collectedEntryProduct_exact (tr : Program (Fin (routedPreparationWidth ops live)))
    (transfer : ∀ ψ, run tr ψ = run (batchResourceTransfer ops live) ψ) :
    let ref := collectedEntryProduct ops live old (batchResourceTransfer ops live)
    CliffordProgram ref ∧ ∀ ξ, run (collectedEntryProduct ops live old tr) ξ =
      run ((batchResourceTransfer ops live).map (Layer.rename Function.Embedding.inl) ++
        (List.finRange k).flatMap (fun i => collectedEntryProgram ops live i (old i))) ξ := by
  let localP := fun i => (collectedEntryPart ops live old i).map
    (Layer.rename (collectedRoundPlacement ops live i (old i)))
  let semantic := fun i => collectedEntryProgram ops live i (old i)
  constructor
  · apply (batchResourceTransfer_clifford ops live).rename Function.Embedding.inl |>.append
    intro l hl
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hl
    exact (Classical.choose_spec (collectedEntry_read ops live i (old i))).2.1 l mem
  · have all (is : List (Fin k)) (ξ : Ket (CollectedAmbient ops live (Extra := Extra))) :
        run (is.flatMap localP) ξ = run (is.flatMap semantic) ξ := by
      induction is generalizing ξ with
      | nil => rfl
      | cons i is ih =>
        rw [List.flatMap_cons,List.flatMap_cons,run_append,run_append,ih]
        exact congrArg (run (is.flatMap semantic))
          ((Classical.choose_spec (collectedEntry_read ops live i (old i))).2.2 ξ)
    intro ξ
    rw [collectedEntryProduct,run_append,run_append]
    rw [renameRun_congr _ tr _ transfer ξ]
    exact all _ _

/-- The consolidated input Clifford admits the manuscript's absolute-depth
replacement as a finite circuit. This theorem uses the existing nonuniform
Clifford synthesis and gives no bit generator for that replacement. -/
theorem collectedEntryProduct_bounded :
    let A := CollectedAmbient ops live (Extra := Extra)
    let ref := collectedEntryProduct ops live old (batchResourceTransfer ops live)
    ∃ (work : Register) (p : Program (A ⊕ work.Wire)), Clean p (run ref) ∧
      depth p ≤ GeneralClifford.depthBound ∧
      Fintype.card (A ⊕ work.Wire) ≤ 69 * Fintype.card A + 86 * (Fintype.card A)^2 := by
  intro A ref
  have cl : CliffordProgram ref := (collectedEntryProduct_exact ops live old _ (fun _ => rfl)).1
  let cp := GeneralClifford.compileW ref cl.general
  let work : Register := ⟨GeneralClifford.WorkW ref cl.general,inferInstance,inferInstance⟩
  exact ⟨work,cp,GeneralClifford.finite_depth_reduction ref cl.general⟩

end Product

/-- Instantiate the round product with the transfer bytes emitted directly
from an ordinary shallow source. The entry stages are the decoded local
source exteriors transported along the stipulated origin embeddings. -/
theorem ordinaryCollectedEntryProduct_transfer (K : ℕ) {Extra : Type} [Fintype Extra] [DecidableEq Extra] :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ k, k ≤ j+1 →
        let ops := ordinaryPreparationSet p ord k
        let runTick := ordinaryTransferTick C E k root
        ∀ (old : (i : Fin k) → (ops i).state.old.Wire ↪ PreviousSites ops n i (Extra := Extra)),
          ∃ (bytes : List Bool) (last : TransferControl) (tr : Program (Fin (routedPreparationWidth ops n))),
            TransferExecutor.Runs runTick (.ready .start) bytes (.ready last) ∧ runTick (.ready last) = none ∧
            read bytes = some ⟨routedPreparationWidth ops n,tr⟩ ∧ depth tr = 3 ∧
            ∀ ξ : Ket (CollectedAmbient ops n (Extra := Extra)), run (collectedEntryProduct ops n old tr) ξ =
              run ((batchResourceTransfer ops n).map (Layer.rename
                (Function.Embedding.inl : _ ↪ CollectedAmbient ops n (Extra := Extra))) ++
                (List.finRange k).flatMap (fun i => collectedEntryProgram ops n i (old i))) ξ := by
  obtain ⟨C,E,h⟩ := ordinaryTransfer_emits_clean K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j k hk ops runTick old
  obtain ⟨bytes,last,tr,writes,done,parsed,dep,transfer,_⟩ := h p ord shallow k hk
  exact ⟨bytes,last,tr,writes,done,parsed,dep,(collectedEntryProduct_exact ops n old tr transfer).2⟩

end
end DepthReduction.Uniform.TerminalMergeReceiver
