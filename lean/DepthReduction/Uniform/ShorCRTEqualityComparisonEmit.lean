module

public import DepthReduction.Uniform.ShorCRTEqualityLeavesEmit
public import DepthReduction.Uniform.ShorCRTEqualityMaskEmit
public import DepthReduction.Uniform.ShorCRTEqualityRootEmit
public import DepthReduction.Uniform.ShorCRTEqualityTreeEmit
public import DepthReduction.Uniform.SerializedParallel
public import DepthReduction.Uniform.ShorParityComposition

/-! # Emit all clocks of a numbered CRT address-equality preparation -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityComparisonEmit

open Circuit CircuitCode ShorUniform
open ShorCRTEqualityCopyEmit
open ShorCRTEqualityLeavesEmit (localWidth prefixWidth treeWidth leafClock)
open ShorCountingReadout (nodes height)
open ShorRawCRTArm ShorWideCorrectionTape ShorFrameSerial ShorParityEmit TerminalSeedSerialize
open SerializedScan

private def nQuery := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul

private def headQuery : Query := add sourceAddressWidth sourceAddressRows
private def dataQuery : Query := mul sourceAddressRows (add sourceAddressWidth (nQuery 1))
private def treeQuery : Query := mul sourceAddressRows sourceNodeCount

private def emptyFrame (w : Query) : Transducer := (emitUnary w).append (emitUnary (nQuery 0))
private def parallelGen (l r : Transducer) : Transducer := parallelTransducer.comp (l.append r)

private theorem emptyFrame_output (q : Query) (t : Input) (w : ℕ) (h : q.eval t 0 = w) :
    (emptyFrame q).output t = Input.ofList (encode ([] : Program (Fin w))).bits := by
  rw [emptyFrame,Transducer.append_output,emitUnary_output,emitUnary_output,h,Input.append_ofList]
  simp [nQuery,smallQuery_eval,CircuitCode.bits,encode,putList]

private theorem parallelGen_output (l r : Transducer) (t : Input) (a b : CircuitCode)
    (hl : l.output t = Input.ofList a.bits) (hr : r.output t = Input.ofList b.bits) :
    (parallelGen l r).output t = Input.ofList (parallelCode a b).bits := by
  rw [parallelGen,Transducer.comp_output,Transducer.append_output,hl,hr,Input.append_ofList]
  rw [← Input.ofList_toList (parallelTransducer.output (Input.ofList (a.bits++b.bits)))]
  exact congrArg Input.ofList (parallelTransducer_compute a b)

/-- A phase-one X on each copied literal, bracketed by the same numbered
address, flag, and tree work wires used in the other comparator stages. -/
@[no_expose] def emitNegate : Transducer :=
  parallelGen (parallelGen (emptyFrame headQuery) (emitAllX dataQuery)) (emptyFrame treeQuery)

def literals (n : ℕ) : Program (Fin (2^n*(n+1))) :=
  NativePauli.program (fun _ => true) (fun _ => false)

def negateCode (n : ℕ) : CircuitCode :=
  parallelCode (parallelCode (encode ([] : Program (Fin (n+2^n)))) (encode (literals n)))
    (encode ([] : Program (Fin (treeWidth n))))

private theorem literalFieldsFit (src : Source) :
    2^addressWidth src*(addressWidth src+1)*2 ≤ (src.tape.length+2)^4 := by
  let L := src.tape.length+2
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have rows : 2^addressWidth src ≤ 2*L := (addressRows_bound src).trans (by omega)
  have size : addressWidth src+1 ≤ L := (Nat.add_le_add_right (addressWidth_le src) 1).trans (by
    change src.crtBound+1+1 ≤ L
    omega)
  have pair := Nat.mul_le_mul_right 2 (Nat.mul_le_mul rows size)
  calc
    _ ≤ 2*L*(L*2) := pair.trans_eq (by ring)
    _ = 4*L^2 := by ring
    _ ≤ L^2*L^2 := Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left (show 2≤L by omega) 2; exact this)
    _ = _ := by dsimp [L]; ring

theorem emitNegate_output (src : Source) :
    emitNegate.output src.tape = Input.ofList (negateCode (addressWidth src)).bits := by
  have h : headQuery.eval src.tape 0 = addressWidth src+2^addressWidth src := by
    simp [headQuery,add,Query.eval,Arith.eval,sourceAddressWidth_eval,sourceAddressRows_eval]
  have lit : dataQuery.eval src.tape 0 = 2^addressWidth src*(addressWidth src+1) := by
    simp [dataQuery,add,mul,nQuery,Query.eval,Arith.eval,sourceAddressWidth_eval,sourceAddressRows_eval]
  have tr : treeQuery.eval src.tape 0 = treeWidth (addressWidth src) := by
    simp [treeQuery,mul,Query.eval,Arith.eval,sourceAddressRows_eval,sourceNodeCount_eval]
  exact parallelGen_output _ _ _ _ _
    (parallelGen_output _ _ _ _ _ (emptyFrame_output _ _ _ h)
      (emitAllX_output _ _ _ lit (literalFieldsFit src))) (emptyFrame_output _ _ _ tr)

theorem negateCode_width (n : ℕ) : (negateCode n).width = localWidth n := rfl

theorem emitNegate_workspace : ∃ C, ∀ n, emitNegate.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitNegate.workspaceBits_le⟩

/-- Real comparator literal coordinates, with the original address and
equality flags before them. -/
def literalPorts (n : ℕ) : Fin (2^n*(n+1)) ↪ Fin (localWidth n) where
  toFun j := ⟨n+2^n+j.val, by
    have := j.isLt
    change n+2^n+j.val < n+2^n+2^n*(n+1)+treeWidth n
    omega⟩
  inj' := by
    intro a b eq
    apply Fin.ext
    have h := congrArg Fin.val eq
    change n+2^n+a.val=n+2^n+b.val at h
    omega

def negateProgram (n : ℕ) : Program (Fin (localWidth n)) :=
  (literals n).map (Layer.rename (literalPorts n))

private theorem parallelRows_empty (xs : List (List GateCode)) : parallelRows xs [] = xs := by
  cases xs <;> rfl

theorem negateCode_encode (n : ℕ) : negateCode n = encode (negateProgram n) := by
  have gates (k : NativePauli.Kind) (s : Fin (2^n*(n+1)) → Bool) :
      (((NativePauli.gates k s).gates.map GateCode.encode).map (GateCode.mapWires (n+2^n+·))) =
        ((NativePauli.gates k s).rename (literalPorts n)).gates.map GateCode.encode := by
    simp only [NativePauli.gates,Layer.rename,List.map_map,Function.comp_def]
    cases k <;> rfl
  simp only [negateCode,negateProgram,literals,NativePauli.program,parallelCode,encode,List.map_nil,
    List.map_cons,parallelRows,parallelRows_empty,gates]

theorem width_eq (n : ℕ) : wholeWidth n = localWidth n := by
  change n+(2^n+(2^n*(n+1)+treeWidth n)) = n+2^n+2^n*(n+1)+treeWidth n
  omega

def copy (n : ℕ) : Program (Fin (localWidth n)) := width_eq n ▸ flatCopy n
noncomputable def mask (n : ℕ) : Program (Fin (localWidth n)) :=
  width_eq n ▸ ShorCRTEqualityMaskEmit.flatMask n

private theorem outputResize {w v : ℕ} (h : w=v) (p : Program (Fin w))
    (m : Transducer) (t : Input) (out : m.output t = Input.ofList (encode p).bits) :
    m.output t = Input.ofList (encode (h ▸ p : Program (Fin v))).bits := by
  cases h
  exact out

private theorem copy_output (src : Source) :
    ShorCRTEqualityCopyEmit.emit.output src.tape = Input.ofList (encode (copy (addressWidth src))).bits := by
  unfold copy
  exact outputResize (width_eq (addressWidth src)) (flatCopy (addressWidth src))
    ShorCRTEqualityCopyEmit.emit src.tape (ShorCRTEqualityCopyEmit.emit_output src)

private theorem mask_output (src : Source) :
    ShorCRTEqualityMaskEmit.emit.output src.tape = Input.ofList (encode (mask (addressWidth src))).bits := by
  have out := ShorCRTEqualityMaskEmit.emit_output src
  rw [ShorCRTEqualityMaskEmit.code_encode] at out
  unfold mask
  exact outputResize (width_eq (addressWidth src)) (ShorCRTEqualityMaskEmit.flatMask (addressWidth src))
    ShorCRTEqualityMaskEmit.emit src.tape out

private theorem serialPrograms_output {w : ℕ} (l r : Transducer) (t : Input)
    (p q : Program (Fin w)) (hl : l.output t = Input.ofList (encode p).bits)
    (hr : r.output t = Input.ofList (encode q).bits) :
    (serialGen l r).output t = Input.ofList (encode (p++q)).bits := by
  rw [serialGen_output l r t (encode p) (encode q) rfl hl hr]
  simp only [encode,List.map_append]

private def prefixEmit :=
  serialGen ShorCRTEqualityCopyEmit.emit (serialGen ShorCRTEqualityMaskEmit.emit
    (serialGen emitNegate (serialGen ShorCRTEqualityLeavesEmit.emit (ShorCRTEqualityTreeEmit.emitPass true))))

private def suffixEmit :=
  serialGen (ShorCRTEqualityTreeEmit.emitPass false) (serialGen ShorCRTEqualityLeavesEmit.emit
    (serialGen emitNegate (serialGen ShorCRTEqualityMaskEmit.emit ShorCRTEqualityCopyEmit.emit)))

/-- All fixed clocks of the comparison preparation, from address fanout
through tree root copy to the mirrored scratch cleanup. -/
@[no_expose] def emit : Transducer := serialGen prefixEmit
  (serialGen ShorCRTEqualityRootEmit.emit suffixEmit)

@[no_expose] noncomputable def comparisonProgram (n : ℕ) : Program (Fin (localWidth n)) :=
  (copy n ++ (mask n ++ (negateProgram n ++ (leafClock n ++
    ShorCRTEqualityTreeCode.program true n (height n))))) ++
  ([ShorCRTEqualityRootEmit.rootLayer n] ++ (ShorCRTEqualityTreeCode.program false n (height n) ++
    (leafClock n ++ (negateProgram n ++ (mask n ++ copy n)))))

theorem comparisonProgram_eq (n : ℕ) :
    comparisonProgram n =
      copy n ++ mask n ++ negateProgram n ++ leafClock n ++
        ShorCRTEqualityTreeCode.program true n (height n) ++
        [ShorCRTEqualityRootEmit.rootLayer n] ++ ShorCRTEqualityTreeCode.program false n (height n) ++
        leafClock n ++ negateProgram n ++ mask n ++ copy n := by
  simp only [comparisonProgram, List.append_assoc]

set_option maxHeartbeats 600000 in
theorem emit_output (src : Source) :
    emit.output src.tape = Input.ofList (encode (comparisonProgram (addressWidth src))).bits := by
  have neg := emitNegate_output src
  rw [negateCode_encode] at neg
  have up := ShorCRTEqualityTreeEmit.emitPass_output true src
  rw [ShorCRTEqualityTreeCode.code_encode] at up
  have dn := ShorCRTEqualityTreeEmit.emitPass_output false src
  rw [ShorCRTEqualityTreeCode.code_encode] at dn
  have root := ShorCRTEqualityRootEmit.emit_output src
  rw [ShorCRTEqualityRootEmit.code_encode] at root
  have leaf := ShorCRTEqualityLeavesEmit.emit_output src
  have cp := copy_output src
  have m := mask_output src
  exact serialPrograms_output _ _ _ _ _
    (serialPrograms_output _ _ _ _ _ cp
      (serialPrograms_output _ _ _ _ _ m
        (serialPrograms_output _ _ _ _ _ neg (serialPrograms_output _ _ _ _ _ leaf up))))
    (serialPrograms_output _ _ _ _ _ root
      (serialPrograms_output _ _ _ _ _ dn
        (serialPrograms_output _ _ _ _ _ leaf
          (serialPrograms_output _ _ _ _ _ neg (serialPrograms_output _ _ _ _ _ m cp)))))

theorem emit_read (src : Source) :
    read (emit.output src.tape).toList =
      some ⟨localWidth (addressWidth src),comparisonProgram (addressWidth src)⟩ := by
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩


theorem literalPorts_chart (n : ℕ) (j : Fin (2^n*(n+1))) :
    (literalPorts n j).val =
      (scatterChart n (.inr (.inl (finProdFinEquiv.symm j)))).val := by
  rw [chart_numeric]
  change n+2^n+j.val = n+2^n+(finProdFinEquiv (finProdFinEquiv.symm j)).val
  rw [Equiv.apply_symm_apply]

theorem rootAddress_chart (n : ℕ) (r : Fin (2^n)) :
    ShorCRTEqualityRootEmit.rootAddress n r.val =
      (scatterChart n (.inr (.inr (r,ShorCountingReadout.workChart n
        (ShorCountingReadout.tree n).root)))).val := by
  rw [chart_numeric]
  change ShorCRTEqualityRootEmit.rootAddress n r.val =
    n+2^n+(2^n*(n+1)+((ShorCountingReadout.workChart n
      (ShorCountingReadout.tree n).root).val+nodes (height n)*r.val))
  have leaf := ShorCountingReadout.numbered_root (ShorCountingReadout.paddedLabel n) (height n) 0
  change (ShorCountingReadout.workChart n (ShorCountingReadout.tree n).root).val =
    nodes (height n)-1 at leaf
  rw [leaf,ShorCRTEqualityRootEmit.rootAddress]
  change n+2^n+2^n*(n+1)+nodes (height n)*r.val+(nodes (height n)-1) = _
  omega

theorem flagAddress_chart (n : ℕ) (r : Fin (2^n)) :
    ShorCRTEqualityRootEmit.flagAddress n r.val = (scatterChart n (.inl (.inr r))).val := by
  rw [chart_numeric,ShorCRTEqualityFlags.chart_flag]
  rfl


end DepthReduction.Uniform.ShorCRTEqualityComparisonEmit
