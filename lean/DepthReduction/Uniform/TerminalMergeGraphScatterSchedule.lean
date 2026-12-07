module

public import DepthReduction.Uniform.TerminalMergeGraphScatterRow

/-! # Emit all five graph preparation clocks on one physical layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def physicalGraphHadamard {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ) (inj : Function.Injective old)
    (place : Res c ↪ Fin n) : Layer (Fin n) :=
  let rank := descriptorRank (graphPortKey old) (graphPortKey_injective old inj)
  let wire := fun i => place (graphPortRes (rank.symm i))
  have distinct : Function.Injective wire := place.injective.comp ((graphPortRes_injective c).comp rank.symm.injective)
  ⟨(List.finRange _).map (fun i => Gate.H (wire i)), List.Pairwise.map _
    (fun _ _ diff => Finset.disjoint_singleton.mpr (distinct.ne diff)) (List.nodup_finRange _)⟩

/-- Load, Hadamards, middle scatter, Hadamards, and erase. All three
scatter clocks use the same graph scratch and catalyst placements. -/
def physicalGraphPhaseProgram {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ) (inj : Function.Injective old)
    (place : Res c ↪ Fin n) (cap : ℕ) : Program (Fin n) :=
  let v := physicalGraphScatter old inj place true cap
  let u := physicalGraphScatter old inj place false cap
  let had := physicalGraphHadamard old inj place
  [v,had,u,had,v]

theorem physicalGraphPhaseProgram_depth {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ) (inj : Function.Injective old)
    (place : Res c ↪ Fin n) (cap : ℕ) :
    depth (physicalGraphPhaseProgram old inj place cap) = 5 := rfl

/-- Header and five counted clocks, including both checked graph
Hadamard rows. The incoming width and control resolvers are parameters. -/
@[no_expose] def graphPhaseScheduleSerializer (bound : ℕ) (banks : Transducer)
    (oldWidth freshWidth retiredWidth limit : Query) (control : Bool → ℕ → Query → Query) : Transducer :=
  let load := graphScatterRowSerializer bound banks oldWidth retiredWidth limit (control true)
  let middle := graphScatterRowSerializer bound banks oldWidth retiredWidth limit (control false)
  let had := rawGraphHadamard bound banks oldWidth retiredWidth
  let header := (unaryStream (Query.addLengths oldWidth freshWidth)).append (unaryStream (smallQuery 5))
  (((((header.append load).append had).append middle).append had).append load)

theorem graphPhaseScheduleSerializer_output (bound : ℕ) (banks : Transducer)
    (oldWidth freshWidth retiredWidth limit : Query) (control : Bool → ℕ → Query → Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (freshExact : freshWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (Res s.chain))
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (controlExact :
      let t := mergeTape cuts (encodedBanks s.chain name)
      let old := fun x : s.chain.Register => name x.val
      let place := alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)
      ∀ (second : Bool) (p : GraphPort s.chain), graphPortKey old p < limit.eval t 0 →
        (control second limit.outputDegree (positionQuery limit.outputDegree)).eval t (graphPortKey old p) =
          (place (.inr (.inl (graphControlHead second p)))).val) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
    let p := physicalGraphPhaseProgram old oldInj place (limit.eval t 0)
    (graphPhaseScheduleSerializer bound banks oldWidth freshWidth retiredWidth limit control).output t =
      Input.ofList (encode p).bits := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let n := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
  let place : Res s.chain ↪ Fin n := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let p := physicalGraphPhaseProgram old oldInj place (limit.eval t 0)
  have size : (Query.addLengths oldWidth freshWidth).eval t 0 = n := by
    change oldWidth.eval t 0 + freshWidth.eval t 0 = _
    rw [oldExact,freshExact]
  have copy (second : Bool) :
      (graphScatterRowSerializer bound banks oldWidth retiredWidth limit (control second)).output t =
        Input.ofList (putList putGate ((physicalGraphScatter old oldInj place second (limit.eval t 0)).gates.map GateCode.encode)) :=
    graphScatterRowSerializer_output second bound banks oldWidth retiredWidth limit (control second)
      s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact (controlExact second)
  have had : (rawGraphHadamard bound banks oldWidth retiredWidth).output t =
      Input.ofList (putList putGate ((physicalGraphHadamard old oldInj place).gates.map GateCode.encode)) := by
    rw [rawGraphHadamard_output bound banks oldWidth retiredWidth s name inj cuts table hd hro bounded h rows order
      bankExact oldExact retExact]
    simp only [physicalGraphHadamard,List.map_map,Function.comp_def,GateCode.encode]
    congr 2
    apply List.map_congr_left
    intro i _
    change GateCode.H ((cutHeadAmbient s h rows order old oldInj) (.inr _)).val =
      GateCode.H ((alignedPrepAmbient s h rows order old oldInj) (.inr _)).val
    rw [alignedPrepAmbient_graphPort]
  change (graphPhaseScheduleSerializer bound banks oldWidth freshWidth retiredWidth limit control).output t =
    Input.ofList (encode p).bits
  simp only [graphPhaseScheduleSerializer,Transducer.append_output,unaryStream_output,size,smallQuery_eval,
    copy,had,Input.append_ofList,p,physicalGraphPhaseProgram,CircuitCode.encode,CircuitCode.bits,putList,
    List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc,Nat.reduceAdd]

theorem graphPhaseScheduleSerializer_workspace (bound : ℕ) (banks : Transducer)
    (oldWidth freshWidth retiredWidth limit : Query) (control : Bool → ℕ → Query → Query) :
    ∃ C, ∀ n, (graphPhaseScheduleSerializer bound banks oldWidth freshWidth retiredWidth limit control).workspaceBits n ≤
      C*Nat.clog 2 (n+2) :=
  ⟨_,(graphPhaseScheduleSerializer bound banks oldWidth freshWidth retiredWidth limit control).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
