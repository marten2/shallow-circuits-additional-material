module

public import DepthReduction.Uniform.ShorRemainderAdd
public import DepthReduction.Uniform.ShorCleanAdderEmit

/-! # Emit the placed clean remainder adder from the supplied-square source -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRemainderAdd

open Circuit CircuitCode ShorUniform ShorIntervalSource ShorFrameSerial
open TerminalSeedSerialize TerminalSource
open ShorParityEmit (serialGen serialGen_output)
open Manuscript.Pair (parallel_nil_eq nil_parallel_eq map_rename_rename rename_congr)

theorem sourceFits (src : Source) : src.residueWidth ≤ src.paddedWidth := by
  unfold Source.paddedWidth
  omega

private def plus (a b : Query) : Query := .arithAt .add a b
private def minus (a b : Query) : Query := .arithAt .sub a b
private def times (a b : Query) : Query := .arithAt .mul a b
private def div (a b : Query) : Query := .arithAt .div a b
private def N := smallQuery

private def wQuery : Query := div railWidthQuery (N 2)
private def nQuery : Query := minus (.reindex modulusLength (N 0)) (N 1)
private def frameAt : Query := .reindex frameWidthQuery (N 0)
@[no_expose] def baseWidthQuery : Query := plus frameAt ShorIntervalFlagBridge.correctionWidthQuery
@[no_expose] def adderWidthQuery : Query := plus (times (N 4) wQuery) (N 1)
@[no_expose] def resultWidthQuery : Query := nQuery

private def cells (w : Query) := times (plus w (N 1)) (plus w (N 1))
private def loadOffset := plus frameAt (plus (cells wQuery) (cells wQuery))

private def loadField : Query :=
  let j := positionQuery 4
  chooseQuery (lessQuery j wQuery) (plus j (N 1))
    (chooseQuery (lessQuery j (plus wQuery wQuery))
      (plus (plus loadOffset (minus j wQuery)) (N 1)) (N 0))

private def copyField : Query :=
  plus (plus (plus (plus baseWidthQuery wQuery) wQuery) (positionQuery 4)) (N 1)

private theorem wQuery_eval (src : Source) (i : ℕ) : wQuery.eval src.tape i = src.paddedWidth := by
  simp only [wQuery,div,Query.eval,Arith.eval,railWidthQuery_eval,N,smallQuery_eval]
  change (src.paddedWidth+src.paddedWidth+1)/2 = _
  omega

theorem resultWidthQuery_eval (src : Source) (i : ℕ) : resultWidthQuery.eval src.tape i = src.residueWidth := by
  simp only [resultWidthQuery,nQuery,minus,Query.eval,Arith.eval,N,smallQuery_eval,modulusLength_eval,
    Nat.add_sub_cancel]

private theorem frameAt_eval (src : Source) (i : ℕ) :
    frameAt.eval src.tape i = frameWidth src.paddedWidth := by
  simp [frameAt,N,Query.eval,frameWidthQuery_eval]

theorem baseWidthQuery_eval (src : Source) (i : ℕ) :
    baseWidthQuery.eval src.tape i = baseWidth src.paddedWidth := by
  simp [baseWidthQuery,plus,Query.eval,Arith.eval,frameAt_eval,
    ShorIntervalFlagBridge.correctionWidthQuery_eval]

theorem adderWidthQuery_eval (src : Source) (i : ℕ) :
    adderWidthQuery.eval src.tape i = ShorCleanAdder.flatWidth src.paddedWidth := by
  simp only [adderWidthQuery,plus,times,N,Query.eval,Arith.eval,smallQuery_eval,wQuery_eval,ShorCleanAdder.flatWidth]
  omega

private theorem addrFit (src : Source) : ShorCleanAdder.flatWidth src.paddedWidth ≤ (src.tape.length+2)^4 := by
  let L := src.tape.length+2
  have len := src.tape_length
  have hL : 9 ≤ L := by dsimp [L]; omega
  have w : src.paddedWidth ≤ 2*L := by unfold Source.paddedWidth L; omega
  have first : ShorCleanAdder.flatWidth src.paddedWidth ≤ 8*L+1 := by
    change src.paddedWidth+src.paddedWidth+src.paddedWidth+(src.paddedWidth+1) ≤ _
    omega
  have pow : L^2 ≤ L^4 := Nat.pow_le_pow_right (by omega) (by decide)
  exact first.trans ((show 8*L+1 ≤ L^2 from by nlinarith [Nat.mul_le_mul_right L hL]).trans pow)

private theorem loadField_eval (src : Source) (j : Adder src.paddedWidth) :
    loadField.eval src.tape j.val = (loadOrigin src.paddedWidth j).elim 0 (fun i => i.val+1) := by
  let w := src.paddedWidth
  let jQ := positionQuery 4
  have pos : (positionQuery 4).eval src.tape j.val = j.val :=
    positionQuery_eval 4 _ _ (j.isLt.trans_le (addrFit src))
  -- Use the width header at request zero for all destination fields.
  have off : loadOffset.eval src.tape j.val =
      frameWidth w + ((w+1)*(w+1)+(w+1)*(w+1)) := by
    change frameAt.eval src.tape j.val + ((cells wQuery).eval src.tape j.val +
      (cells wQuery).eval src.tape j.val) = _
    have eq : (cells wQuery).eval src.tape j.val = (w+1)*(w+1) := by
      simp [cells,times,plus,N,Query.eval,Arith.eval,wQuery_eval,w]
    rw [frameAt_eval,eq]
  have h (k : Query) : (lessQuery jQ k).eval src.tape j.val ≤ 1 := by
    rw [lessQuery_eval]
    exact Bool.toNat_le _
  rw [loadField,chooseQuery_eval _ _ _ _ _ (h wQuery),
    chooseQuery_eval _ _ _ _ _ (h (plus wQuery wQuery))]
  simp only [lessQuery_eval,plus,minus,N,Query.eval,Arith.eval,smallQuery_eval,wQuery_eval,pos,off,jQ]
  change (if (decide (j.val<w)).toNat = 1 then j.val+1
    else if (decide (j.val<w+w)).toNat = 1 then
      frameWidth w+((w+1)*(w+1)+(w+1)*(w+1))+(j.val-w)+1 else 0) = _
  by_cases lo : j.val<w <;> by_cases hi : j.val<w+w <;>
    simp [loadOrigin,w,lo,hi,subtotalPort,correctionPort]

private theorem copyField_eval (src : Source) (j : Fin src.residueWidth) :
    copyField.eval src.tape j.val = (copyOrigin (w := src.paddedWidth) (sourceFits src) j).elim 0 (fun i => i.val+1) := by
  have pos := positionQuery_eval 4 src.tape j.val
    (j.isLt.trans_le ((sourceFits src).trans ((by
      change src.paddedWidth ≤ src.paddedWidth+src.paddedWidth+src.paddedWidth+(src.paddedWidth+1)
      omega : src.paddedWidth ≤ ShorCleanAdder.flatWidth src.paddedWidth).trans (addrFit src))))
  simp only [copyField,plus,Query.eval,Arith.eval,N,smallQuery_eval,wQuery_eval,pos,baseWidthQuery_eval]
  rw [show (copyOrigin (w := src.paddedWidth) (sourceFits src) j).elim 0 (fun i => i.val+1) =
    ((copyOrigin (w := src.paddedWidth) (sourceFits src) j).map Fin.val).getD 0 + 1 from rfl,copyOrigin_val]

def loadFlat (w : ℕ) : Program (Fin (baseWidth w+ShorCleanAdder.flatWidth w)) :=
  [(generatedLayer (loadOrigin w)).rename finSumFinEquiv.toEmbedding]

def copyFlat (w n : ℕ) (fit : n ≤ w) : Program (Fin (width w n)) :=
  [(generatedLayer (copyOrigin fit)).rename finSumFinEquiv.toEmbedding]

def loadCode (w n : ℕ) : CircuitCode :=
  parallelCode (encode (loadFlat w)) ⟨n,[]⟩

def adderCode (w n : ℕ) : CircuitCode :=
  parallelCode (parallelCode ⟨baseWidth w,[]⟩ (encode (ShorCleanAdder.flatProgram w))) ⟨n,[]⟩

def copyCode (w n : ℕ) (fit : n ≤ w) : CircuitCode := encode (copyFlat w n fit)

private def emitLoad : Transducer :=
  parallelFrame (emitScatter baseWidthQuery adderWidthQuery loadField) (idleFrame resultWidthQuery)

private def emitAdder : Transducer :=
  parallelFrame (parallelFrame (idleFrame baseWidthQuery) ShorCleanAdder.emitSource) (idleFrame resultWidthQuery)

private def emitCopy : Transducer :=
  emitScatter (plus baseWidthQuery adderWidthQuery) resultWidthQuery copyField

private theorem emitLoad_output (src : Source) :
    emitLoad.output src.tape = Input.ofList (loadCode src.paddedWidth src.residueWidth).bits := by
  have result : (idleFrame resultWidthQuery).output src.tape = Input.ofList (⟨src.residueWidth,[]⟩ : CircuitCode).bits := by
    rw [idleFrame_output,resultWidthQuery_eval]
  exact parallelFrame_output _ _ _ _ _ (emitScatter_output _ _ _ _ (loadOrigin src.paddedWidth)
    (baseWidthQuery_eval src 0) (adderWidthQuery_eval src 0) (loadField_eval src)) result

private theorem emitAdder_output (src : Source) :
    emitAdder.output src.tape = Input.ofList (adderCode src.paddedWidth src.residueWidth).bits := by
  unfold emitAdder adderCode
  apply parallelFrame_output _ _ _ _ _
  · apply parallelFrame_output _ _ _ _ _ _ (ShorCleanAdder.emitSource_output src)
    rw [idleFrame_output,baseWidthQuery_eval]
  · rw [idleFrame_output,resultWidthQuery_eval]

private theorem emitCopy_output (src : Source) :
    emitCopy.output src.tape = Input.ofList (copyCode src.paddedWidth src.residueWidth (sourceFits src)).bits := by
  apply emitScatter_output _ _ _ _ (copyOrigin (sourceFits src)) _ (resultWidthQuery_eval src 0) (copyField_eval src)
  simp [plus,Query.eval,Arith.eval,baseWidthQuery_eval,adderWidthQuery_eval]

private theorem loadCode_decode (w n : ℕ) :
    (loadCode w n).decode = some ((load w n).map (Layer.rename (chart w n).toEmbedding)) := by
  change (parallelCode (encode (loadFlat w)) (encode ([] : Program (Fin n)))).decode = _
  rw [decode_parallel_encode]
  congr 1
  simp only [loadFlat,load,parallel_nil_eq,← List.map_singleton,map_rename_rename]
  rfl

private theorem adderCode_decode (w n : ℕ) :
    (adderCode w n).decode = some ((adder w n).map (Layer.rename (chart w n).toEmbedding)) := by
  let emb : Adder w ↪ Fin (width w n) :=
    Function.Embedding.inr.trans (Function.Embedding.inl.trans (chart w n).toEmbedding)
  let p := ShorCleanAdder.flatProgram w
  have emb_val (i : Adder w) : (emb i).val = baseWidth w+i.val := rfl
  have decode := clocks_decode_rename emb (baseWidth w+·) emb_val (encode p).clocks p (decode_encode p)
  let rows := (encode p).clocks.map (List.map (GateCode.mapWires (baseWidth w+·)))
  have none : parallelRows rows [] = rows := by cases rows <;> rfl
  change (parallelRows rows []).mapM (decodeClock (width w n)) = _
  rw [none,decode]
  congr 1
  simp only [adder,parallel_nil_eq,nil_parallel_eq,map_rename_rename]
  rfl

private theorem copyCode_decode (w n : ℕ) (fit : n ≤ w) :
    (copyCode w n fit).decode = some ((copy w n fit).map (Layer.rename (chart w n).toEmbedding)) := by
  change (encode (copyFlat w n fit)).decode = _
  rw [decode_encode]
  congr 1
  simp only [copy,map_rename_rename,copyFlat,← List.map_singleton]
  apply rename_congr
  intro i
  rcases i with j|j
  · change _ = finSumFinEquiv (Sum.inl (finSumFinEquiv (finSumFinEquiv.symm j)))
    rw [Equiv.apply_symm_apply]
    rfl
  · rfl

def sourceCode (src : Source) : CircuitCode :=
  let w := src.paddedWidth
  let n := src.residueWidth
  ⟨width w n,(loadCode w n).clocks ++ (adderCode w n).clocks ++
    (copyCode w n (sourceFits src)).clocks ++ (adderCode w n).clocks ++ (loadCode w n).clocks⟩

/-- Serialized load, clean adder, low-bit copy, adder replay and unload. -/
@[no_expose] def emit : Transducer :=
  serialGen (serialGen (serialGen (serialGen emitLoad emitAdder) emitCopy) emitAdder) emitLoad

theorem emit_output (src : Source) :
    emit.output src.tape = Input.ofList (sourceCode src).bits := by
  let l := loadCode src.paddedWidth src.residueWidth
  let a := adderCode src.paddedWidth src.residueWidth
  let c := copyCode src.paddedWidth src.residueWidth (sourceFits src)
  have pl := emitLoad_output src
  have pa := emitAdder_output src
  have pc := emitCopy_output src
  have first := serialGen_output _ _ _ l a rfl pl pa
  have second := serialGen_output _ _ _ ⟨l.width,l.clocks++a.clocks⟩ c rfl first pc
  have third := serialGen_output _ _ _ ⟨l.width,l.clocks++a.clocks++c.clocks⟩ a rfl second pa
  exact serialGen_output _ _ _ ⟨l.width,l.clocks++a.clocks++c.clocks++a.clocks⟩ l rfl third pl

theorem sourceCode_decode (src : Source) :
    (sourceCode src).decode = some (program src.paddedWidth src.residueWidth (sourceFits src)) := by
  let w := src.paddedWidth
  let n := src.residueWidth
  have l := loadCode_decode w n
  have a := adderCode_decode w n
  have c := copyCode_decode w n (sourceFits src)
  change (loadCode w n).clocks.mapM (decodeClock (width w n)) = _ at l
  change (adderCode w n).clocks.mapM (decodeClock (width w n)) = _ at a
  change (copyCode w n (sourceFits src)).clocks.mapM (decodeClock (width w n)) = _ at c
  change ((loadCode w n).clocks ++ (adderCode w n).clocks ++ (copyCode w n (sourceFits src)).clocks ++
    (adderCode w n).clocks ++ (loadCode w n).clocks).mapM (decodeClock (width w n)) = _
  rw [List.mapM_append,List.mapM_append,List.mapM_append,List.mapM_append,l,a,c]
  simp [program,body,List.map_append]
  rfl

theorem emit_read (src : Source) :
    read (emit.output src.tape).toList =
      some ⟨width src.paddedWidth src.residueWidth,program src.paddedWidth src.residueWidth (sourceFits src)⟩ := by
  rw [emit_output,Input.toList_ofList,read_bits,sourceCode_decode]
  rfl

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorRemainderAdd
