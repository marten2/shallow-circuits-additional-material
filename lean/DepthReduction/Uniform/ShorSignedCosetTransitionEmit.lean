module

public import DepthReduction.Uniform.ShorSignedCosetTransition
public import DepthReduction.Uniform.TerminalMergeWidthEmit
public import DepthReduction.Uniform.SerializedCircuitSerial

/-! # Emit the two-sum signed-coset subtraction

The target width and every pivot/output port are computed from the
source dimensions. The two ripple sum passes are the independently
checked many-sum streams. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorSignedCosetTransition

open Circuit CircuitCode TerminalSeedSerialize TerminalSource SerializedCircuitRoute
open TerminalMergeReceiver ShorFrameSerial ShorParityEmit SerializedCircuitSerial
open Manuscript.Pair (map_rename_rename)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def bin := Query.arithAt
private def fixed (q : Query) : Query := .reindex q (smallQuery 0)
private def rowCount (u : Query) : Query := bin .add (fixed u) (smallQuery 1)
private def outputBase (u n : Query) : Query := bin .mul (rowCount u) (fixed n)
private def pairWidth (n : Query) : Query := bin .add (fixed n) (fixed n)
private def fullSize (u n : Query) : Query :=
  let w := fixed n
  bin .add (bin .add (outputBase u n) w)
    (bin .add (bin .mul (bin .add (rowCount u) (smallQuery 1)) w) (bin .add w (smallQuery 1)))

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) :
    (fixed q).eval t i = q.eval t 0 := by simp [fixed,Query.eval,smallQuery_eval]

private theorem rowCount_eval (u : Query) (t : Input) (i : ℕ) :
    (rowCount u).eval t i = u.eval t 0+1 := by
  simp [rowCount,bin,Query.eval,Arith.eval,fixed_eval,smallQuery_eval]

private theorem outputBase_eval (u n : Query) (t : Input) (i : ℕ) :
    (outputBase u n).eval t i = (u.eval t 0+1)*(n.eval t 0) := by
  simp [outputBase,bin,Query.eval,Arith.eval,rowCount_eval,fixed_eval]

private theorem pairWidth_eval (n : Query) (t : Input) (i : ℕ) :
    (pairWidth n).eval t i = n.eval t 0+n.eval t 0 := by
  simp [pairWidth,bin,Query.eval,Arith.eval,fixed_eval]

private theorem fullSize_eval (u n : Query) (t : Input) (i : ℕ) :
    (fullSize u n).eval t i = width (u.eval t 0) (n.eval t 0) := by
  simp [fullSize,bin,Query.eval,Arith.eval,outputBase_eval,rowCount_eval,fixed_eval,smallQuery_eval]

private def pairDirection (rev : Bool) (n : ℕ) : (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n) :=
  if rev then Equiv.sumComm (Fin n) (Fin n) else Equiv.refl _

private def pairPort (rev : Bool) (u n : ℕ) : Fin (n+n) ↪ Fin (width u n) :=
  (finSumFinEquiv.symm.trans (pairDirection rev n)).toEmbedding.trans
    ((twoPorts u n).trans (ShorManySum.chart (u+1) n).toEmbedding)

private def pairAddress (rev : Bool) (u n i : ℕ) : ℕ :=
  if i < n then (if rev then (u+1)*n+i else i)
  else if i < n+n then (if rev then i-n else (u+1)*n+(i-n))
  else 0

private theorem pairAddress_exact (rev : Bool) (u n : ℕ) (i : Fin (n+n)) :
    pairAddress rev u n i.val = (pairPort rev u n i).val := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  have place : pairPort rev u n (finSumFinEquiv j) =
      (ShorManySum.chart (u+1) n) (twoPorts u n (pairDirection rev n j)) := by
    unfold pairPort
    simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.trans_apply,
      Equiv.symm_apply_apply]
  rw [place]
  cases rev <;> rcases j with j|j
  · have jlt := j.isLt
    change (if j.val < n then j.val else if j.val < n+n then (u+1)*n+(j.val-n) else 0) = j.val
    rw [ite_eq_left jlt]
  · have jlt := j.isLt
    change (if n+j.val < n then n+j.val else if n+j.val < n+n then (u+1)*n+((n+j.val)-n) else 0) =
      (u+1)*n+j.val
    rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · have jlt := j.isLt
    change (if j.val < n then (u+1)*n+j.val else if j.val < n+n then j.val-n else 0) =
      (u+1)*n+j.val
    rw [ite_eq_left jlt]
  · have jlt := j.isLt
    change (if n+j.val < n then (u+1)*n+(n+j.val) else if n+j.val < n+n then (n+j.val)-n else 0) =
      j.val
    rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

private def pairRoute (rev : Bool) (u n i : Query) : Query :=
  let w := fixed n
  let base := outputBase u n
  let j := bin .sub i w
  chooseQuery (lessQuery i w) (if rev then bin .add base i else i)
    (chooseQuery (lessQuery i (pairWidth n)) (if rev then j else bin .add base j) (smallQuery 0))

private theorem compare_eval (x y yes no : Query) (t : Input) (i : ℕ) :
    (chooseQuery (lessQuery x y) yes no).eval t i =
      if x.eval t i < y.eval t i then yes.eval t i else no.eval t i := by
  rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval]
  split <;> simp_all

private theorem pairRoute_eval (rev : Bool) (u n a : Query) (t : Input) (i : ℕ) :
    (pairRoute rev u n a).eval t i = pairAddress rev (u.eval t 0) (n.eval t 0) (a.eval t i) := by
  cases rev <;> simp [pairRoute,pairAddress,compare_eval,outputBase_eval,pairWidth_eval,bin,
    Query.eval,Arith.eval,fixed_eval,smallQuery_eval]

private theorem read_routed_pair (rev : Bool) (source : Transducer) (u n : Query) (t : Input)
    (p : Program (Fin (n.eval t 0+n.eval t 0)))
    (payload : source.output t = Input.ofList (encode p).bits) :
    read ((routeCircuit source (fullSize u n) (pairRoute rev u n)).output t).toList =
      some ⟨width (u.eval t 0) (n.eval t 0),
        p.map (Layer.rename (pairPort rev (u.eval t 0) (n.eval t 0)))⟩ := by
  let r := u.eval t 0
  let w := n.eval t 0
  refine routeCircuit_read _ _ _ t (encode p) _ _ p (pairPort rev r w) payload
    (fullSize_eval u n t) (fun q i => pairRoute_eval rev u n q t i) ?_
    (pairAddress_exact rev r w) (decode_encode p)
  intro j _
  by_cases h : j < w+w
  · exact (pairAddress_exact rev r w ⟨j,h⟩).trans_le (pairPort rev r w ⟨j,h⟩).isLt.le
  · have h' : ¬ j < w := by omega
    change pairAddress rev r w j ≤ width r w
    simp [pairAddress,h,h']

private def emitPivotX (u n : Query) : Transducer :=
  prefixCircuitEmitter (emitAllX (fixed n)) (fullSize u n)

private def emitBothX (u n : Query) : Transducer :=
  routeCircuit (emitAllX (pairWidth n)) (fullSize u n) (pairRoute false u n)

private def edgeField (n : Query) : Query :=
  bin .add (positionQuery (fixed n).outputDegree) (smallQuery 1)

private def emitEdge (rev : Bool) (u n : Query) : Transducer :=
  routeCircuit (emitScatter (fixed n) (fixed n) (edgeField n)) (fullSize u n) (pairRoute rev u n)

private def emitSwap (u n : Query) : Transducer :=
  serialGen (serialGen (emitEdge false u n) (emitEdge true u n)) (emitEdge false u n)

/-- An actual source emitter for the growing signed-coset permutation.
Only the number and width of the words are queried. -/
@[no_expose] def emit (u n : Query) : Transducer :=
  let sum := ShorManySum.emit (rowCount u) n
  serialGen (serialGen (serialGen (serialGen (emitPivotX u n) sum) (emitBothX u n)) (emitSwap u n)) sum

private theorem emitEdge_read (rev : Bool) (u n : Query) (t : Input) :
    let r := u.eval t 0
    let w := n.eval t 0
    let c := generatedLayer (some : Fin w → Option (Fin w))
    read ((emitEdge rev u n).output t).toList =
      some ⟨width r w,([c] : Program (Fin w ⊕ Fin w)).map
        (Layer.rename ((pairDirection rev w).toEmbedding.trans
          ((twoPorts r w).trans (ShorManySum.chart (r+1) w).toEmbedding)))⟩ := by
  let r := u.eval t 0
  let w := n.eval t 0
  let c := generatedLayer (some : Fin w → Option (Fin w))
  let p : Program (Fin (w+w)) := [c.rename finSumFinEquiv.toEmbedding]
  have payload : (emitScatter (fixed n) (fixed n) (edgeField n)).output t =
      Input.ofList (encode p).bits := by
    apply emitScatter_output _ _ _ t _ (fixed_eval n t 0) (fixed_eval n t 0)
    intro i
    have cap := (fixed n).eval_lt t 0
    rw [fixed_eval] at cap
    change (positionQuery (fixed n).outputDegree).eval t i.val+(smallQuery 1).eval t i.val = i.val+1
    rw [positionQuery_eval _ _ _ (i.isLt.trans cap),smallQuery_eval]
  have eq :
      p.map (Layer.rename (pairPort rev r w)) =
        ([c] : Program (Fin w ⊕ Fin w)).map (Layer.rename ((pairDirection rev w).toEmbedding.trans
          ((twoPorts r w).trans (ShorManySum.chart (r+1) w).toEmbedding))) := by
    simp only [p,List.map_cons,List.map_nil,Manuscript.Pair.layer_rename_rename]
    congr 2
    ext i
    unfold pairPort
    simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.trans_apply,
      Equiv.symm_apply_apply]
  change CircuitCode.read ((emitEdge rev u n).output t).toList = some
    ⟨width r w,([c] : Program (Fin w ⊕ Fin w)).map (Layer.rename ((pairDirection rev w).toEmbedding.trans
      ((twoPorts r w).trans (ShorManySum.chart (r+1) w).toEmbedding)))⟩
  rw [← eq]
  exact read_routed_pair rev _ u n t p payload

private theorem emitSwap_read (u n : Query) (t : Input) :
    let r := u.eval t 0
    let w := n.eval t 0
    read ((emitSwap u n).output t).toList = some ⟨width r w,
      (swapLayers w).map (Layer.rename ((twoPorts r w).trans (ShorManySum.chart (r+1) w).toEmbedding))⟩ := by
  let r := u.eval t 0
  let w := n.eval t 0
  let c := generatedLayer (some : Fin w → Option (Fin w))
  let e := (twoPorts r w).trans (ShorManySum.chart (r+1) w).toEmbedding
  let e' := (Equiv.sumComm (Fin w) (Fin w)).toEmbedding.trans e
  have p : read ((emitEdge false u n).output t).toList = some ⟨width r w,[c.rename e]⟩ :=
    emitEdge_read false u n t
  have q : read ((emitEdge true u n).output t).toList = some ⟨width r w,[c.rename e']⟩ :=
    emitEdge_read true u n t
  have raw : (swapLayers w).map (Layer.rename e) = [c.rename e,c.rename e',c.rename e] := by
    simp only [swapLayers,List.map_cons,List.map_nil,Manuscript.Pair.layer_rename_rename]
    rfl
  change CircuitCode.read ((emitSwap u n).output t).toList = some
    ⟨width r w,(swapLayers w).map (Layer.rename e)⟩
  rw [raw]
  exact serialGen_read _ _ _ _ _ _ (serialGen_read _ _ _ _ _ _ p q) p


/-- The serialized program decodes to the phase-one physical subtraction
with the same layout as the clean theorem. The size guard is used only
by the existing uniform X-mask serializer. -/
theorem emit_read (u n : Query) (t : Input) (fit : 4*n.eval t 0 ≤ (t.length+2)^4) :
    read ((emit u n).output t).toList = some ⟨width (u.eval t 0) (n.eval t 0),
      numbered (u.eval t 0) (n.eval t 0)⟩ := by
  let r := u.eval t 0
  let w := n.eval t 0
  have pivotFits : w ≤ width r w := by
    have hb : w ≤ (r+1)*w := Nat.le_mul_of_pos_left _ (by omega)
    exact hb.trans ((Nat.le_add_right ((r+1)*w) w).trans
      (Nat.le_add_right ((r+1)*w+w) ((r+2)*w+(w+1))))
  have p := emitAllX_output (fixed n) t w (fixed_eval n t 0) (by change 4*w ≤ _ at fit; omega)
  have readP : read ((emitPivotX u n).output t).toList =
      some ⟨width r w,(xBank w).map (Layer.rename (Fin.castLEEmb pivotFits))⟩ := by
    rw [emitPivotX,prefixCircuitEmitter_output (emitAllX (fixed n)) (fullSize u n) t
      (xBank w) pivotFits p (fullSize_eval u n t 0),Input.toList_ofList,read_encode_bits]
  have middle := emitAllX_output (pairWidth n) t (w+w) (pairWidth_eval n t 0)
    (by change 4*w ≤ _ at fit; omega)
  have readX := read_routed_pair false (emitAllX (pairWidth n)) u n t (xBank (w+w)) middle
  have sum := ShorManySum.emit_read (rowCount u) n t
  rw [rowCount_eval] at sum
  have swaps := emitSwap_read u n t
  have pivotRename : Fin.castLEEmb pivotFits = (pivotPorts r w).trans (ShorManySum.chart (r+1) w).toEmbedding := by
    ext j
    rfl
  have bothRename : pairPort false (u.eval t 0) (n.eval t 0) =
      (bothPorts (u.eval t 0) (n.eval t 0)).trans
        (ShorManySum.chart (u.eval t 0+1) (n.eval t 0)).toEmbedding := by
    ext j
    rfl
  rw [bothRename] at readX
  have all := serialGen_read _ _ _ _ _ _
    (serialGen_read _ _ _ _ _ _
      (serialGen_read _ _ _ _ _ _ (serialGen_read _ _ _ _ _ _ readP sum) readX) swaps) sum
  simpa only [emit,emitBothX,xBank,pivotRename,numbered,rawProgram,List.map_append,
    map_rename_rename,ShorManySum.flatProgram] using all

theorem emit_workspace (u n : Query) :
    ∃ C, ∀ m, (emit u n).workspaceBits m ≤ C*Nat.clog 2 (m+2) :=
  ⟨_,(emit u n).workspaceBits_le⟩

end DepthReduction.Uniform.ShorSignedCosetTransition
