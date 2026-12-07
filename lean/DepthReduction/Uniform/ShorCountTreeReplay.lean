module

public import DepthReduction.Uniform.ShorCountTreeAddress
public import DepthReduction.Uniform.ShorCountCombineNative
public import DepthReduction.Uniform.LiteralTape
public import DepthReduction.Exact.VasconcelosWideFamily

/-! # The balanced tree using the actual serialized count-node program -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open Circuit NativeBank CircuitCode TerminalOrigins
open Exact.WeightFlagDecoder (oneHot)
open ShorCountCombine (countWord sumIndex)
open Exact.VasconcelosWideCircuit (relabel_basis)

set_option backward.isDefEq.respectTransparency false

private theorem slotLengths_map {α β : Type} (f : α → β) (bank : Bank.Poly α) :
    (bankSlots (bank.map (List.map f))).length = (bankSlots bank).length := by
  induction bank with
  | nil => rfl
  | cons t ts ih =>
    change (monomialSlots (t.map f) ++ bankSlots (ts.map (List.map f))).length =
      (monomialSlots t ++ bankSlots ts).length
    simp only [List.length_append,monomialSlots_map,List.length_map,ih]

theorem numericBank_slots (a b : ℕ) :
    (bankSlots (ShorCountCombine.numericBank a b)).length =
      (bankSlots (ShorCountCombine.bank a b)).length :=
  slotLengths_map _ _

/-- Identify private coordinates by the rank in the same occurrence
order. Mapping literals to numbered wires changes no slot count. -/
noncomputable def emittedWorkChart (a b : ℕ) :
    Work (ShorCountCombine.bank a b) ≃ Work (ShorCountCombine.numericBank a b) :=
  ((bankNumbering (ShorCountCombine.bank a b)).trans (finCongr (numericBank_slots a b).symm)).trans
    (bankNumbering (ShorCountCombine.numericBank a b)).symm

noncomputable def emittedNodeChart (a b : ℕ) :
    (ShorCountCombine.Wires a b ⊕ Work (ShorCountCombine.bank a b)) ≃
      Fin (ShorCountCombine.phaseWidth a b) :=
  (Equiv.sumCongr (Equiv.refl _) (emittedWorkChart a b)).trans (ShorCountCombine.nodeNumbering a b)

theorem emittedNodeChart_number (a b : ℕ)
    (j : ShorCountCombine.Wires a b ⊕ Work (ShorCountCombine.bank a b)) :
    (emittedNodeChart a b j).val =
      Sum.elim (fun q => (ShorCountCombine.number a b q).val)
        (fun q => ShorCountCombine.width a b+(bankNumbering (ShorCountCombine.bank a b) q).val) j := by
  rcases j with j|j
  · rfl
  · change ShorCountCombine.width a b+
      (bankNumbering (ShorCountCombine.numericBank a b) (emittedWorkChart a b j)).val = _
    simp [emittedWorkChart]

noncomputable def emittedNodeProgram (a b : ℕ) :
    Program (ShorCountCombine.Wires a b ⊕ Work (ShorCountCombine.bank a b)) :=
  (ShorCountCombine.numberedNode a b).map (Layer.rename (emittedNodeChart a b).symm.toEmbedding)

private theorem cleanChart {D A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (ψ : Ket D) :
    relabel (Equiv.sumCongr (Equiv.refl D) e) (cleanInput ψ) = cleanInput ψ := by
  funext v
  have zero : (∀ q : A, v (.inr (e q)) = false) ↔ ∀ q : B, v (.inr q) = false :=
    ⟨fun h q => by have hq := h (e.symm q); simpa only [e.apply_symm_apply] using hq,fun h q => h _⟩
  have logical : (v ∘ Equiv.sumCongr (Equiv.refl D) e) ∘ Sum.inl = v ∘ Sum.inl := rfl
  simp only [relabel,cleanInput,logical,Function.comp_apply,Equiv.sumCongr_apply,Sum.map_inr,zero]

/-- At the original typed node ports, the actual serialized node
implements the original XOR move and clears its private coordinates. -/
theorem emittedNodeProgram_exact (a b : ℕ) (ψ : Ket (ShorCountCombine.Wires a b)) :
    run (emittedNodeProgram a b) (cleanInput ψ) =
      cleanInput (ψ ∘ ShorCountCombine.move) := by
  let e := emittedNodeChart a b
  have clean (φ : Ket (ShorCountCombine.Wires a b)) :
      relabel e (cleanInput φ) =
        relabel (ShorCountCombine.nodeNumbering a b) (cleanInput φ) := by
    change relabel (ShorCountCombine.nodeNumbering a b)
      (relabel (Equiv.sumCongr (Equiv.refl _) (emittedWorkChart a b)) (cleanInput φ)) = _
    rw [cleanChart]
  have rename (φ : Ket (ShorCountCombine.Wires a b ⊕ Work (ShorCountCombine.bank a b))) :
      relabel e.symm (relabel e φ) = φ := by
    funext x
    unfold relabel
    congr 1
    funext q
    exact congrArg x (e.symm_apply_apply q)
  have act := ShorCountCombine.numberedNode_action a b ψ
  rw [← clean,← clean] at act
  change run ((ShorCountCombine.numberedNode a b).map (Layer.rename e.symm.toEmbedding)) (cleanInput ψ) = _
  rw [← rename (cleanInput ψ),rename_run,act,rename]

theorem emittedNodeProgram_basis (a b : ℕ) (x : ShorCountCombine.Wires a b → Bool) :
    run (emittedNodeProgram a b) (basis (Sum.elim x (fun _ => false))) =
      basis (Sum.elim (ShorCountCombine.move x) (fun _ => false)) := by
  have eq := emittedNodeProgram_exact a b (basis x)
  have act := ShorCountCombine.program_basis a b x
  rw [ShorCountCombine.program_action] at act
  rw [act] at eq
  simpa only [Exact.PlacedReversibleRows.clean_basis,Exact.PlacedReversibleRows.zeroExtend] using eq

theorem emittedNodeProgram_depth (a b : ℕ) : depth (emittedNodeProgram a b) ≤ 13 := by
  simpa only [emittedNodeProgram,depth,List.length_map] using ShorCountCombine.numberedNode_depth a b

noncomputable def emittedNodeStage (d : ℕ) : Program (Wires (d+1)) :=
  (parallel (emittedNodeProgram (size d) (size d)) ([] : Program (Rest d ⊕ Rest d))).map
    (Layer.rename (nodeChart d).toEmbedding)

def childrenReady (d : ℕ) (x : Assignment (d+1)) : Wires (d+1) → Bool :=
  Sum.elim (fun _ => false)
    (Sum.elim (Sum.elim (readyWord d x.1) (readyWord d x.2)) (fun _ => false))

private theorem childrenBoth (d : ℕ) (p : Program (Wires d))
    (old new : Assignment d → Wires d → Bool)
    (act : ∀ x : Assignment d, run p (basis (old x)) = basis (new x))
    (x : Assignment (d+1)) :
    run (children d p) (basis (Sum.elim (fun _ => false)
      (Sum.elim (Sum.elim (old x.1) (old x.2)) (fun _ => false)))) =
    basis (Sum.elim (fun _ => false) (Sum.elim (Sum.elim (new x.1) (new x.2)) (fun _ => false))) := by
  have shaped (left right : Wires d → Bool) :
      basis (Sum.elim (fun _ : Fin (size (d+1)+1) => false)
        (Sum.elim (Sum.elim left right) (fun _ : NodeWork d => false))) =
      tensor (basis (fun _ : Fin (size (d+1)+1) => false))
        (tensor (tensor (basis left) (basis right)) (basis (fun _ : NodeWork d => false))) := by
    rw [tensor_basis,tensor_basis,tensor_basis]
  rw [children,shaped,shaped,parallel_run,parallel_run,parallel_run,run_nil,run_nil,act,act]

private theorem emittedNodeStage_switch (d : ℕ) (x : Assignment (d+1)) :
    run (emittedNodeStage d) (basis (childrenReady d x)) = basis (readyWord (d+1) x) ∧
    run (emittedNodeStage d) (basis (readyWord (d+1) x)) = basis (childrenReady d x) := by
  let n := size d
  let l := count d x.1
  let r := count d x.2
  let logical : ShorCountCombine.Wires n n → Bool := Sum.elim (countWord l r) (fun _ => false)
  let rest : Rest d ⊕ Rest d → Bool :=
    Sum.elim (fun q => readyWord d x.1 (.inr q)) (fun q => readyWord d x.2 (.inr q))
  let before : Node d → Bool := Sum.elim logical (fun _ => false)
  let after : Node d → Bool := Sum.elim (ShorCountCombine.move logical) (fun _ => false)
  have inputPlacement : Sum.elim before rest ∘ (nodeChart d).symm = childrenReady d x := by
    funext q
    rcases q with (c|(((a|u)|(b|v))|z))
    · rfl
    · exact (readyWord_root d x.1 a).symm
    · rfl
    · exact (readyWord_root d x.2 b).symm
    · rfl
    · rfl
  have outputPlacement : Sum.elim after rest ∘ (nodeChart d).symm = readyWord (d+1) x := by
    have step : ShorCountCombine.move logical =
        Sum.elim (countWord l r) (oneHot (sumIndex l r)) := by
      simpa [logical] using ShorCountCombine.move_oneHot l r (fun _ => false)
    funext q
    dsimp only [after]
    rw [step]
    rcases q with (c|(((a|u)|(b|v))|z))
    · rfl
    · exact (readyWord_root d x.1 a).symm
    · rfl
    · exact (readyWord_root d x.2 b).symm
    · rfl
    · rfl
  have step : run (emittedNodeProgram n n) (basis before) = basis after :=
    emittedNodeProgram_basis n n logical
  have back : run (emittedNodeProgram n n) (basis after) = basis before := by
    dsimp only [before,after]
    rw [emittedNodeProgram_basis,ShorCountCombine.move_involutive]
  constructor
  · rw [← inputPlacement,← relabel_basis,emittedNodeStage,rename_run,tensor_basis,parallel_run,run_nil]
    rw [step,← tensor_basis,relabel_basis,outputPlacement]
  · rw [← outputPlacement,← relabel_basis,emittedNodeStage,rename_run,tensor_basis,parallel_run,run_nil]
    rw [back,← tensor_basis,relabel_basis,inputPlacement]

/-- Root flags computed using the emitted local circuit on each node. -/
@[no_expose] noncomputable def emittedCountUp : (d : ℕ) → Program (Wires d)
  | 0 => leafProgram
  | d+1 => children d (emittedCountUp d) ++ emittedNodeStage d

/-- Undo the tree bottom-up computation by replaying the same XOR
nodes in reverse level order. Only the fixed leaf uses a gate adjoint. -/
@[no_expose] noncomputable def emittedCountDown : (d : ℕ) → Program (Wires d)
  | 0 => Inverse.compact leafProgram
  | d+1 => emittedNodeStage d ++ children d (emittedCountDown d)

theorem emittedCountUp_zero : emittedCountUp 0 = leafProgram := by rw [emittedCountUp]

theorem emittedCountUp_succ (d : ℕ) :
    emittedCountUp (d+1) = children d (emittedCountUp d) ++ emittedNodeStage d := by rw [emittedCountUp]

theorem emittedCountDown_zero : emittedCountDown 0 = Inverse.compact leafProgram := by rw [emittedCountDown]

theorem emittedCountDown_succ (d : ℕ) :
    emittedCountDown (d+1) = emittedNodeStage d ++ children d (emittedCountDown d) := by rw [emittedCountDown]

theorem emittedCountUp_basis (d : ℕ) (x : Assignment d) :
    run (emittedCountUp d) (basis (startWord d x)) = basis (readyWord d x) := by
  induction d with
  | zero => exact program_basis 0 x
  | succ d ih =>
    rw [emittedCountUp,run_append]
    have c := childrenBoth d (emittedCountUp d) (startWord d) (readyWord d) ih x
    change run (children d (emittedCountUp d)) (basis (startWord (d+1) x)) =
      basis (childrenReady d x) at c
    rw [c,(emittedNodeStage_switch d x).1]

theorem emittedCountDown_basis (d : ℕ) (x : Assignment d) :
    run (emittedCountDown d) (basis (readyWord d x)) = basis (startWord d x) := by
  induction d with
  | zero =>
    change run (Inverse.compact leafProgram) (basis (readyWord 0 x)) = _
    have forward : run leafProgram (basis (startWord 0 x)) = basis (readyWord 0 x) := program_basis 0 x
    rw [← forward,Inverse.compact_cancel]
  | succ d ih =>
    rw [emittedCountDown,run_append,(emittedNodeStage_switch d x).2]
    exact childrenBoth d (emittedCountDown d) (readyWord d) (startWord d) ih x

private theorem children_depth_eq (d : ℕ) (p : Program (Wires d)) : depth (children d p) = depth p := by
  rw [children,parallel_depth,parallel_depth,parallel_depth]
  change max 0 (max (max (depth p) (depth p)) 0) = _
  simp

theorem emittedNodeStage_depth (d : ℕ) : depth (emittedNodeStage d) ≤ 13 := by
  have eq : depth (emittedNodeStage d) =
      depth (parallel (emittedNodeProgram (size d) (size d)) ([] : Program (Rest d ⊕ Rest d))) :=
    List.length_map _
  rw [eq,parallel_depth]
  exact max_le (emittedNodeProgram_depth _ _) (by change 0 ≤ 13; decide)

theorem emittedCountUp_depth (d : ℕ) : depth (emittedCountUp d) ≤ 7+13*d := by
  induction d with
  | zero => exact program_depth 0
  | succ d ih =>
    rw [emittedCountUp]
    have eq : depth (children d (emittedCountUp d) ++ emittedNodeStage d) =
        depth (children d (emittedCountUp d))+depth (emittedNodeStage d) := List.length_append
    rw [eq,children_depth_eq]
    have node := emittedNodeStage_depth d
    omega

theorem emittedCountDown_depth (d : ℕ) : depth (emittedCountDown d) ≤ 28+13*d := by
  induction d with
  | zero =>
    change depth (Inverse.compact leafProgram) ≤ _
    have old : depth leafProgram ≤ 7 := program_depth 0
    have rev := Inverse.compact_depth_le leafProgram
    omega
  | succ d ih =>
    rw [emittedCountDown]
    have eq : depth (emittedNodeStage d ++ children d (emittedCountDown d)) =
        depth (emittedNodeStage d)+depth (children d (emittedCountDown d)) := List.length_append
    rw [eq,children_depth_eq]
    have node := emittedNodeStage_depth d
    omega

/-- The only static tape in the count schedule is the single-bit leaf,
which depends on no source dimension or source flag. -/
@[no_expose] noncomputable def emitCountLeaf (up : Bool) : Transducer :=
  literalTape (encode (((if up then emittedCountUp 0 else emittedCountDown 0)).map
    (Layer.rename (numbering 0).toEmbedding))).bits

theorem emitCountLeaf_output (up : Bool) (t : Input) :
    (emitCountLeaf up).output t = Input.ofList (encode ((if up then emittedCountUp 0 else emittedCountDown 0).map
      (Layer.rename (numbering 0).toEmbedding))).bits :=
  literalTape_output _ _

end DepthReduction.Uniform.ShorCountTree
