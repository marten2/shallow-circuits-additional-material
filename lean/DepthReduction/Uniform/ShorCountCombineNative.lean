module

public import DepthReduction.Uniform.ShorCountCombineEmit
public import DepthReduction.Uniform.TerminalNamedCutEmit
public import DepthReduction.Uniform.TerminalSourceNamedFrame
public import DepthReduction.Uniform.ShorParityComposition

/-! # Numbered Hadamard boundaries for the emitted count-merge bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountCombine

open Circuit CircuitCode NativeBank TerminalOrigins TerminalCompose TerminalSerializedBank
  TerminalSeedSerialize TerminalMergeSchedule TerminalMergeRecords TerminalNamedCut SerializedScan
  TerminalSerializedChain TerminalSourceNamedFrame ShorParityEmit

abbrev phaseWidth (a b : ℕ) := width a b + (bankSlots (numericBank a b)).length

def phaseWidthQuery : Query := .pullback logicalWidthQuery emitPhaseBank.lengthQuery emitPhaseBank.bitQuery

private theorem phaseCode_output (a b : ℕ) :
    emitPhaseBank.output (dimensionTape a b) = Input.ofList (terminalBankCode (numericBank a b)).bits := by
  rw [emitPhaseBank,Transducer.comp_output,emitBank_output,numericBank_eq]
  exact terminalBankSerializer_output _ (Bank.degree_mono (numericBank_degree a b) (by decide))

theorem phaseWidthQuery_eval (a b : ℕ) : phaseWidthQuery.eval (dimensionTape a b) 0 = phaseWidth a b := by
  change logicalWidthQuery.eval (emitPhaseBank.output (dimensionTape a b)) 0 = _
  rw [phaseCode_output,← terminalBankCode_encode]
  exact sourceWidth_accepted (read_encode_bits _)

def hadMask : Transducer :=
  let pos := positionQuery phaseWidthQuery.outputDegree
  let low : Query := .arithAt .add leftFlags rightFlags
  ⟨phaseWidthQuery,andQuery (notQuery (lessQuery pos low)) (lessQuery pos logicalWidth)⟩

def hadWidthHeader : Transducer := unaryStream phaseWidthQuery
def hadCountHeader : Transducer := unaryStream (smallQuery 1)

def emitHad : Transducer :=
  (hadWidthHeader.append hadCountHeader).append (hadamardRowSerializer.comp hadMask)

def hadLayer (a b : ℕ) : Layer (Fin (phaseWidth a b)) :=
  let e := (number a b).toEmbedding.trans (Fin.castAddEmb (bankSlots (numericBank a b)).length)
  (beginLayer a b).rename e

private theorem hadLayer_gates (a b : ℕ) :
    (hadLayer a b).gates = (List.finRange (a+b+1)).map (fun q => .H
      ⟨a+1+(b+1)+q.val,by
        have fit := q.isLt
        change a+1+(b+1)+q.val < width a b + _
        unfold width
        omega⟩) := by
  unfold hadLayer beginLayer CoherentWrite.boundary CoherentWrite.had orderedTargets Layer.rename
  simp only [List.map_map,Function.comp_def]
  rfl

private theorem mask_read (a b i : ℕ) (fit : i < phaseWidth a b) :
    (hadMask.output (dimensionTape a b)).read i =
      decide (a+1+(b+1) ≤ i ∧ i < width a b) := by
  let t := dimensionTape a b
  have len : (hadMask.output t).length = phaseWidth a b := phaseWidthQuery_eval a b
  have pos : i < (t.length+2)^phaseWidthQuery.outputDegree :=
    fit.trans (phaseWidthQuery_eval a b ▸ phaseWidthQuery.eval_lt t 0)
  rw [Input.read,dite_eq_left (by rwa [len])]
  change ((andQuery (notQuery (lessQuery (positionQuery phaseWidthQuery.outputDegree)
    (.arithAt .add leftFlags rightFlags))) (lessQuery (positionQuery phaseWidthQuery.outputDegree)
    logicalWidth)).eval t i).testBit 0 = _
  have below : (lessQuery (positionQuery phaseWidthQuery.outputDegree)
      (.arithAt .add leftFlags rightFlags)).eval t i = (decide (i < a+1+(b+1))).toNat := by
    simp only [lessQuery_eval,positionQuery_eval _ _ _ pos,Query.eval,Arith.eval,leftFlags,rightFlags,t,
      leftSize_eval,rightSize_eval,smallQuery_eval]
  have inside : (lessQuery (positionQuery phaseWidthQuery.outputDegree) logicalWidth).eval t i =
      (decide (i < width a b)).toNat := by
    simp only [lessQuery_eval,positionQuery_eval _ _ _ pos,logicalWidth,Query.eval,Arith.eval,
      leftFlags,rightFlags,outputFlags,t,leftSize_eval,rightSize_eval,smallQuery_eval,width]
    rfl
  rw [andQuery_eval (notQuery_eval below) inside]
  by_cases lo : i < a+1+(b+1)
  · simp [lo,Nat.not_le_of_gt lo]
  · by_cases hi : i < width a b <;> simp [lo,hi,Nat.le_of_not_gt lo]

private theorem hadMask_sites (a b : ℕ) :
    cutSites (hadMask.output (dimensionTape a b)) 0 (phaseWidth a b) =
      (List.range (a+b+1)).map (fun i => a+1+(b+1)+i) := by
  let u := a+1+(b+1)
  let v := a+b+1
  let w := (bankSlots (numericBank a b)).length
  have shape : phaseWidth a b = (u+v)+w := rfl
  have sWidth : width a b = u+v := rfl
  unfold cutSites
  rw [← List.range_eq_range',shape,List.range_add,List.range_add,List.filter_append,List.filter_append]
  have skipFront : (List.range u).filter (hadMask.output (dimensionTape a b)).read = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have h₂ := List.mem_range.mp hi
    rw [mask_read a b i (by rw [shape]; omega)]
    rw [decide_eq_true_eq]
    exact (show ¬(u ≤ i ∧ i < width a b) by omega)
  have takeMid : ((List.range v).map (u+·)).filter (hadMask.output (dimensionTape a b)).read =
      (List.range v).map (u+·) := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have h₂ := List.mem_range.mp hj
    rw [mask_read a b _ (by rw [shape]; omega)]
    exact decide_eq_true (show u ≤ u+j ∧ u+j < width a b by omega)
  have skipEnd : ((List.range w).map (u+v+·)).filter (hadMask.output (dimensionTape a b)).read = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have h₂ := List.mem_range.mp hj
    rw [mask_read a b _ (by rw [shape]; omega)]
    rw [decide_eq_true_eq]
    exact (show ¬(u ≤ u+v+j ∧ u+v+j < width a b) by omega)
  rw [skipFront,takeMid,skipEnd,List.nil_append,List.append_nil]

theorem emitHad_output (a b : ℕ) :
    emitHad.output (dimensionTape a b) = Input.ofList (CircuitCode.encode [hadLayer a b]).bits := by
  rw [emitHad,hadWidthHeader,hadCountHeader,Transducer.append_output,Transducer.append_output,
    unaryStream_output,phaseWidthQuery_eval,unaryStream_output,smallQuery_eval,Transducer.comp_output,
    hadamardRowSerializer_output,Input.append_ofList,Input.append_ofList]
  have len : (hadMask.output (dimensionTape a b)).length = phaseWidth a b := phaseWidthQuery_eval a b
  rw [hadamardRow,len,hadMask_sites]
  simp only [CircuitCode.encode,CircuitCode.bits,hadLayer_gates,List.map_cons,List.map_map,
    List.map_nil,putList,List.length_cons,List.length_nil,Nat.zero_add,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,Function.comp_def]
  rw [← List.map_coe_finRange_eq_range (n:=a+b+1),List.map_map]
  rfl

def emitNode : Transducer := serialGen (serialGen emitHad emitPhaseBank) emitHad

noncomputable def numberedNode (a b : ℕ) : Program (Fin (phaseWidth a b)) :=
  [hadLayer a b] ++ terminalBankProgram (numericBank a b) ++ [hadLayer a b]

theorem emitNode_read (a b : ℕ) :
    CircuitCode.read (emitNode.output (dimensionTape a b)).toList =
      some ⟨phaseWidth a b,numberedNode a b⟩ := by
  let t := dimensionTape a b
  let h := CircuitCode.encode [hadLayer a b]
  let p := CircuitCode.encode (terminalBankProgram (numericBank a b))
  have phase : emitPhaseBank.output t = Input.ofList p.bits := by
    rw [phaseCode_output]
    change Input.ofList (terminalBankCode (numericBank a b)).bits =
      Input.ofList (CircuitCode.encode (terminalBankProgram (numericBank a b))).bits
    rw [terminalBankCode_encode]
  have together := serialGen_output emitHad emitPhaseBank t h p rfl (emitHad_output a b) phase
  have total := serialGen_output (serialGen emitHad emitPhaseBank) emitHad t
    ⟨h.width,h.clocks ++ p.clocks⟩ h rfl together (emitHad_output a b)
  have encoded : emitNode.output t = Input.ofList (⟨h.width,(h.clocks ++ p.clocks) ++ h.clocks⟩ : CircuitCode).bits :=
    total
  have code : (⟨h.width,(h.clocks ++ p.clocks) ++ h.clocks⟩ : CircuitCode) =
      CircuitCode.encode (numberedNode a b) := by
    simp only [h,p,numberedNode,CircuitCode.encode,List.map_append]
  rw [encoded,code,Input.toList_ofList,CircuitCode.read_encode_bits]

theorem emitNode_workspace : ∃ C, ∀ n, emitNode.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitNode.workspaceBits_le⟩


def nodeNumbering (a b : ℕ) : (Wires a b ⊕ Work (numericBank a b)) ≃ Fin (phaseWidth a b) :=
  (Equiv.sumCongr (number a b) (bankNumbering (numericBank a b))).trans finSumFinEquiv

private theorem nodeNumbering_clean (a b : ℕ) (ψ : Ket (Wires a b)) :
    relabel (nodeNumbering a b) (cleanInput ψ) =
      relabel ((Equiv.sumCongr (Equiv.refl (Fin (width a b))) (bankNumbering (numericBank a b))).trans
        finSumFinEquiv) (cleanInput (relabel (number a b) ψ)) := by
  funext x
  simp only [nodeNumbering,relabel,cleanInput,Function.comp_apply,Equiv.trans_apply,
    Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Function.comp_def]

private theorem numbered_hadamard (a b : ℕ) (ψ : Ket (Wires a b)) :
    run [hadLayer a b] (relabel (nodeNumbering a b) (cleanInput ψ)) =
      relabel (nodeNumbering a b) (cleanInput (run [beginLayer a b] ψ)) := by
  let chart := nodeNumbering a b
  let idleWork : Layer (Work (numericBank a b)) := Circuit.idle
  have layer : ((parallelLayer (beginLayer a b) idleWork).rename chart.toEmbedding) =
      hadLayer a b := by
    simp only [hadLayer,parallelLayer,idleWork,idle,Layer.rename,Layer.mk.injEq,List.map_nil,List.append_nil,
      List.map_map,Function.comp_def,beginLayer,CoherentWrite.boundary,CoherentWrite.had]
    apply List.map_congr_left
    intro w _
    rfl
  have action := rename_run chart (parallel [beginLayer a b] ([] : Program (Work (numericBank a b))))
    (cleanInput ψ)
  change run [((parallelLayer (beginLayer a b) idleWork).rename chart.toEmbedding)]
    (relabel chart (cleanInput ψ)) = _ at action
  rw [layer] at action
  exact action.trans (congrArg (relabel chart) (logical_action [beginLayer a b] ψ))

private theorem numbered_phase (a b : ℕ) (ψ : Ket (Wires a b)) :
    run (terminalBankProgram (numericBank a b)) (relabel (nodeNumbering a b) (cleanInput ψ)) =
      relabel (nodeNumbering a b) (cleanInput (NativeBank.action (bank a b) ψ)) := by
  have sem := terminalBankProgram_action (numericBank a b) (cleanInput (relabel (number a b) ψ))
  dsimp only at sem
  rw [NativeBank.compile_exact,← nodeNumbering_clean a b ψ] at sem
  have pulled : NativeBank.action (numericBank a b) (relabel (number a b) ψ) =
      relabel (number a b) (NativeBank.action (bank a b) ψ) := by
    funext x
    change Slots.phase (Bank.eval (Manuscript.rename (number a b) (bank a b)) x) * ψ (x ∘ number a b) =
      Slots.phase (Bank.eval (bank a b) (x ∘ number a b)) * ψ (x ∘ number a b)
    rw [Manuscript.eval_rename]
  rw [pulled,← nodeNumbering_clean] at sem
  exact sem

private theorem sweep_reverse {W : Type} [DecidableEq W] (gs : List (Gate W))
    (disjoint : gs.Pairwise (fun g h => Disjoint g.support h.support)) (ψ : Ket W) :
    sweep gs.reverse ψ = sweep gs ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨h,tail⟩ := List.pairwise_cons.mp disjoint
    rw [List.reverse_cons,sweep_append,sweep_cons,sweep_nil,ih tail]
    exact ExtractionOrdering.sweep_commute [g] gs (by
      intro u hu v hv
      have eq : u = g := by simpa using hu
      subst u
      exact h v hv) ψ

/-- Exact phase-one action of the entire emitted count node on an
arbitrary data and target ket, with its private workspace reset. -/
theorem numberedNode_action (a b : ℕ) (ψ : Ket (Wires a b)) :
    run (numberedNode a b) (relabel (nodeNumbering a b) (cleanInput ψ)) =
      relabel (nodeNumbering a b) (cleanInput (ψ ∘ move)) := by
  rw [numberedNode,run_append,run_append,numbered_hadamard,numbered_phase,numbered_hadamard]
  apply congrArg (relabel (nodeNumbering a b))
  apply congrArg cleanInput
  have endOrder (φ : Ket (Wires a b)) :
      run [beginLayer a b] φ = run [endLayer a b] φ := by
    rw [run_singleton,run_singleton]
    have order : (endLayer a b).gates = (beginLayer a b).gates.reverse := by
      simp [beginLayer,endLayer,CoherentWrite.boundary,CoherentWrite.had,List.map_reverse]
    rw [order,sweep_reverse _ (beginLayer a b).disjoint]
  rw [endOrder (NativeBank.action (bank a b) (run [beginLayer a b] ψ))]
  have finish := program_action a b ψ
  simp only [program,run_append,logical_action,compile_exact] at finish
  funext x
  have exactAt := congrFun finish (Sum.elim x (fun _ : Work (bank a b) => false))
  simpa [cleanInput,Function.comp_def] using exactAt

theorem numberedNode_depth (a b : ℕ) : depth (numberedNode a b) ≤ 13 := by
  let p := numericBank a b
  have pDegree := numericBank_degree a b
  have nn : ∀ t ∈ p, t ≠ [] := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    simpa using bank_nonempty a b r hr
  have dep := compile_depth_cubic p pDegree nn
  have count := terminalBankCode_depth p
  rw [← terminalBankCode_encode] at count
  have ds : depth (terminalBankProgram p) = depth (compile p) := by
    simpa only [CircuitCode.encode,List.length_map,depth] using count
  change depth ([hadLayer a b] ++ terminalBankProgram p ++ [hadLayer a b]) ≤ 13
  have size : depth ([hadLayer a b] ++ terminalBankProgram p ++ [hadLayer a b]) =
      2 + depth (terminalBankProgram p) := by
    simp only [depth,List.length_append,List.length_singleton]
    omega
  rw [size,ds]
  omega

end DepthReduction.Uniform.ShorCountCombine
