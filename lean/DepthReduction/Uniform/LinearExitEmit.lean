module

public import DepthReduction.Uniform.LinearExitCircuit
public import DepthReduction.Uniform.ShorFrameSerial
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Uniform.SerializedCircuitSerial

/-! # Emit the two binary writes and the register swap

The width query is read at position zero. Each incidence query returns
a Boolean flag at input-major rank i*w+j. Both writes use the same
source-derived physical incidence bank.
-/

@[expose] public section

namespace DepthReduction.Uniform.LinearExitEmit

open Circuit CircuitCode LinearExitCircuit
open TerminalSource TerminalSeedSerialize ShorFrameSerial
open ShorParityEmit (serialGen serialGen_output)
open SerializedCircuitRoute (routeCircuit routeCircuit_read routeCircuit_output)
open SerializedCircuitSerial (serialGen_read)
open ShorWideCorrectionTape (emitUnary emitUnary_output)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def N := smallQuery
private def a (op : Arith) := Query.arithAt op
private def fixed (q : Query) : Query := .reindex q (N 0)
private def edgeSize (q : Query) : Query := a .mul (fixed q) (fixed q)
private def pairSize (q : Query) : Query := a .add (fixed q) (fixed q)
private def fullSize (q : Query) : Query := a .add (pairSize q) (edgeSize q)

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) : (fixed q).eval t i = q.eval t 0 := by
  simp [fixed,N,Query.eval,smallQuery_eval]

private theorem edgeSize_eval (q : Query) (t : Input) (i : ℕ) :
    (edgeSize q).eval t i = q.eval t 0*q.eval t 0 := by simp [edgeSize,a,Query.eval,Arith.eval,fixed_eval]

private theorem pairSize_eval (q : Query) (t : Input) (i : ℕ) :
    (pairSize q).eval t i = q.eval t 0+q.eval t 0 := by simp [pairSize,a,Query.eval,Arith.eval,fixed_eval]

private theorem fullSize_eval (q : Query) (t : Input) (i : ℕ) :
    (fullSize q).eval t i = width (q.eval t 0) := by
  simp [fullSize,a,Query.eval,Arith.eval,pairSize_eval,edgeSize_eval]

private def choose (x y yes no : Query) : Query := chooseQuery (lessQuery x y) yes no

private theorem choose_eval (x y yes no : Query) (t : Input) (i : ℕ) :
    (choose x y yes no).eval t i =
      if x.eval t i < y.eval t i then yes.eval t i else no.eval t i := by
  have bit : (lessQuery x y).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [choose,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
  split <;> simp_all

private def gateOrigin (q mat : Query) : Query :=
  let pos := positionQuery (edgeSize q).outputDegree
  choose (N 0) mat (a .add (a .div pos (fixed q)) (N 1)) (N 0)


private def emitLoad (q mat : Query) : Transducer := emitScatter (pairSize q) (edgeSize q) (gateOrigin q mat)

private theorem emitLoad_output (q mat : Query) (t : Input)
    (b : Incidence (q.eval t 0) → Bool) (matchesBit : ∀ j, mat.eval t j.val = (b j).toNat) :
    (emitLoad q mat).output t = Input.ofList (encode (load b)).bits := by
  have f (i : Incidence (q.eval t 0)) :
      (gateOrigin q mat).eval t i.val = (loadOrigin b i).elim 0 (fun j => j.val+1) := by
    have cap := (edgeSize q).eval_lt t 0
    rw [edgeSize_eval] at cap
    rw [gateOrigin,choose_eval,matchesBit,N,smallQuery_eval]
    cases h : b i
    · simp [loadOrigin,h]
    · have hp := positionQuery_eval (edgeSize q).outputDegree t i.val (i.isLt.trans cap)
      simp [loadOrigin,h,a,Query.eval,Arith.eval,fixed_eval,hp,smallQuery_eval]
  have e := emitScatter_output (pairSize q) (edgeSize q) (gateOrigin q mat) t (loadOrigin b)
    (pairSize_eval q t 0) (edgeSize_eval q t 0) f
  exact e

private theorem emitLoad_read (q mat : Query) (t : Input)
    (b : Incidence (q.eval t 0) → Bool) (matchesBit : ∀ j, mat.eval t j.val = (b j).toNat) :
    read ((emitLoad q mat).output t).toList = some ⟨_,load b⟩ := by
  rw [emitLoad_output q mat t b matchesBit,Input.toList_ofList,read_encode_bits]

private def dimensionsTape (q : Query) : Transducer :=
  (emitUnary (fixed q)).append ((emitUnary (fixed q)).append (emitUnary (fixed q)))

private theorem dimensionsTape_output (q : Query) (t : Input) :
    (dimensionsTape q).output t = ShorParityEmit.dimensions (q.eval t 0) (q.eval t 0) (q.eval t 0) := by
  simp [dimensionsTape,ShorParityEmit.dimensions,Transducer.append_output,
    emitUnary_output,fixed_eval,Input.append_ofList,List.append_assoc]

def gatherAddress (w j : ℕ) : ℕ :=
  if j < w then j else if j < w+w*w then w+w+(j-w)
  else if j < w+w*w+w then w+(j-(w+w*w)) else 0

private def gatherRoute (q j : Query) : Query :=
  let w := fixed q
  let stop := a .add w (edgeSize q)
  choose j w j (choose j stop (a .add (pairSize q) (a .sub j w))
    (choose j (a .add stop w) (a .add w (a .sub j stop)) (N 0)))

private theorem gatherRoute_eval (q j : Query) (t : Input) (i : ℕ) :
    (gatherRoute q j).eval t i = gatherAddress (q.eval t 0) (j.eval t i) := by
  simp [gatherRoute,choose_eval,a,Query.eval,Arith.eval,
    fixed_eval,edgeSize_eval,pairSize_eval,gatherAddress,N,smallQuery_eval]

private theorem gatherAddress_bound (w j : ℕ) : gatherAddress w j ≤ width w := by
  unfold gatherAddress
  change _ ≤ w+w+w*w
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem gatherChart_value (w : ℕ) (j : Fin (w+w*w+w)) :
    gatherAddress w j.val = (gatherChart w j).val := by
  obtain ⟨i,rfl⟩ := (ShorParityEmit.layout w w w).surjective j
  simp only [gatherChart,Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases i with i|(j|j)
  · rw [ShorParityEmit.layout_spectator,gatherAddress,ite_eq_left i.isLt]
    rfl
  · rw [ShorParityEmit.layout_target,gatherAddress]
    have h := j.isLt
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    change w+(w+w*w+j.val-(w+w*w)) = w+j.val
    omega
  · rw [ShorParityEmit.layout_occurrence,gatherAddress]
    have h := j.isLt
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    change w+w+(w+j.val-w) = w+w+j.val
    omega

private def emitGather (q : Query) : Transducer :=
  routeCircuit (ShorParityEmit.emit.comp (dimensionsTape q)) (fullSize q) (gatherRoute q)

private theorem emitGather_read (q : Query) (t : Input) :
    read ((emitGather q).output t).toList = some ⟨_,gather (q.eval t 0)⟩ := by
  let w := q.eval t 0
  apply routeCircuit_read _ _ _ t (ShorParityEmit.schedule w w w) (width w)
    (gatherAddress w) (ShorParityEmit.nativeProgram w w w) (gatherChart w).toEmbedding
  · rw [Transducer.comp_output,dimensionsTape_output,ShorParityEmit.emit_output]
  · exact fullSize_eval q t
  · intro j i
    exact gatherRoute_eval q j t i
  · exact fun j _ => gatherAddress_bound _ j
  · exact gatherChart_value w
  · exact ShorParityEmit.schedule_decode _ _ _

@[no_expose] def emitWrite (q mat : Query) : Transducer :=
  serialGen (emitLoad q mat) (serialGen (emitGather q) (emitLoad q mat))

theorem emitWrite_read (q mat : Query) (t : Input)
    (b : Incidence (q.eval t 0) → Bool) (matchesBit : ∀ j, mat.eval t j.val = (b j).toNat) :
    read ((emitWrite q mat).output t).toList = some ⟨_,write b⟩ := by
  exact serialGen_read _ _ _ _ _ _ (emitLoad_read q mat t b matchesBit) <|
    serialGen_read _ _ _ _ _ _ (emitGather_read q t) (emitLoad_read q mat t b matchesBit)

private def pairOrder (w : ℕ) (rev : Bool) : Data w ≃ Data w :=
  if rev then Equiv.sumComm _ _ else Equiv.refl _

private def pairPorts (w : ℕ) (rev : Bool) : Fin (w+w) ↪ Fin (width w) :=
  finSumFinEquiv.symm.toEmbedding.trans ((pairOrder w rev).toEmbedding.trans
    (Function.Embedding.inl.trans (frame w).toEmbedding))

private def swapAddress (rev : Bool) (w j : ℕ) : ℕ :=
  if j < w+w then (if rev then if j < w then w+j else j-w else j) else 0

private def swapRoute (rev : Bool) (q j : Query) : Query :=
  let w := fixed q
  let addr := if rev then choose j w (a .add w j) (a .sub j w) else j
  choose j (pairSize q) addr (N 0)

private theorem swapRoute_eval (rev : Bool) (q j : Query) (t : Input) (i : ℕ) :
    (swapRoute rev q j).eval t i = swapAddress rev (q.eval t 0) (j.eval t i) := by
  cases rev <;> simp [swapRoute,choose_eval,pairSize_eval,swapAddress,a,Query.eval,Arith.eval,
    fixed_eval,N,smallQuery_eval]

private theorem swapAddress_bound (rev : Bool) (w j : ℕ) :
    swapAddress rev w j ≤ width w := by
  change _ ≤ w+w+w*w
  cases rev <;> unfold swapAddress <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  · split <;> omega
  · split
    · split <;> omega
    · omega

private theorem pairPorts_val (rev : Bool) (w : ℕ) (j : Fin (w+w)) :
    swapAddress rev w j.val = (pairPorts w rev j).val := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Data w ≃ Fin (w+w)).surjective j
  have fit := (finSumFinEquiv j).isLt
  rw [swapAddress,ite_eq_left fit]
  change _ = (frame w (.inl ((pairOrder w rev) (finSumFinEquiv.symm (finSumFinEquiv j))))).val
  rw [Equiv.symm_apply_apply]
  cases rev <;> cases j with
  | inl i =>
    have h := i.isLt
    simp [pairOrder,frame,Equiv.sumComm_apply,h,Nat.add_comm]
  | inr i =>
    have h := i.isLt
    simp [pairOrder,frame,Equiv.sumComm_apply]

private def copyPair (w : ℕ) : Program (Fin (w+w)) :=
  [(generatedLayer (some : Fin w → Option (Fin w))).rename finSumFinEquiv.toEmbedding]

private def emitCopyPair (q : Query) : Transducer :=
  emitScatter (fixed q) (fixed q) (a .add (positionQuery q.outputDegree) (N 1))

private theorem emitCopyPair_output (q : Query) (t : Input) :
    (emitCopyPair q).output t = Input.ofList (encode (copyPair (q.eval t 0))).bits := by
  apply emitScatter_output _ _ _ _ _ (fixed_eval q t 0) (fixed_eval q t 0)
  intro j
  simp [a,Query.eval,Arith.eval,positionQuery_eval _ _ _ (j.isLt.trans (q.eval_lt t 0)),N,smallQuery_eval]

private def swapClock (rev : Bool) (w : ℕ) : Program (Fin (width w)) :=
  (copyPair w).map (Layer.rename (pairPorts w rev))

private def emitSwapClock (rev : Bool) (q : Query) : Transducer :=
  routeCircuit (emitCopyPair q) (fullSize q) (swapRoute rev q)

private theorem emitSwapClock_read (rev : Bool) (q : Query) (t : Input) :
    read ((emitSwapClock rev q).output t).toList = some ⟨_,swapClock rev (q.eval t 0)⟩ := by
  let w := q.eval t 0
  apply routeCircuit_read _ _ _ t (encode (copyPair w)) (width w)
    (swapAddress rev w) (copyPair w) (pairPorts w rev)
  · exact emitCopyPair_output q t
  · exact fullSize_eval q t
  · intro j i
    exact swapRoute_eval rev q j t i
  · exact fun j _ => swapAddress_bound _ _ _
  · exact pairPorts_val rev w
  · exact decode_encode _

private theorem swapClock_eq (rev : Bool) (w : ℕ) :
    swapClock rev w =
      [(generatedLayer (some : Fin w → Option (Fin w))).rename
        ((pairOrder w rev).toEmbedding.trans (Function.Embedding.inl.trans (frame w).toEmbedding))] := by
  rw [swapClock,copyPair,List.map_cons,List.map_nil,Manuscript.Pair.layer_rename_rename]
  congr 2
  apply Function.Embedding.ext
  intro i
  simp [pairPorts]

private theorem swap_split (w : ℕ) : swap w = swapClock false w ++ (swapClock true w ++ swapClock false w) := by
  rw [swap,Manuscript.Pair.parallel_nil_eq,swapLocal,swapClock_eq,swapClock_eq]
  simp [pairOrder,Manuscript.Pair.layer_rename_rename,Function.Embedding.trans_assoc]

private def emitSwap (q : Query) : Transducer :=
  serialGen (emitSwapClock false q) (serialGen (emitSwapClock true q) (emitSwapClock false q))

private theorem emitSwap_read (q : Query) (t : Input) :
    read ((emitSwap q).output t).toList = some ⟨_,swap (q.eval t 0)⟩ := by
  rw [swap_split]
  exact serialGen_read _ _ _ _ _ _ (emitSwapClock_read false q t) <|
    serialGen_read _ _ _ _ _ _ (emitSwapClock_read true q t) (emitSwapClock_read false q t)

/-- Emit the exact binary write/swap/write program using only the two
numeric incidence queries and the width query. -/
@[no_expose] def emit (q f g : Query) : Transducer :=
  serialGen (emitWrite q f) (serialGen (emitSwap q) (emitWrite q g))

theorem emit_read (q f g : Query) (t : Input)
    (forward backward : Incidence (q.eval t 0) → Bool)
    (hf : ∀ j, f.eval t j.val = (forward j).toNat)
    (hg : ∀ j, g.eval t j.val = (backward j).toNat) :
    read ((emit q f g).output t).toList = some ⟨_,program forward backward⟩ := by
  exact serialGen_read _ _ _ _ _ _ (emitWrite_read q f t forward hf) <|
    serialGen_read _ _ _ _ _ _ (emitSwap_read q t) (emitWrite_read q g t backward hg)

theorem emit_workspace (q f g : Query) :
    ∃ C, ∀ n, (emit q f g).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit q f g).workspaceBits_le⟩

def gatherCode (w : ℕ) : CircuitCode :=
  ⟨width w,(ShorParityEmit.schedule w w w).clocks.map (List.map (GateCode.mapWires (gatherAddress w)))⟩

private theorem emitGather_output (q : Query) (t : Input) :
    (emitGather q).output t = Input.ofList (gatherCode (q.eval t 0)).bits := by
  let w := q.eval t 0
  apply routeCircuit_output _ _ _ t (ShorParityEmit.schedule w w w) (width w) (gatherAddress w)
  · rw [Transducer.comp_output,dimensionsTape_output,ShorParityEmit.emit_output]
  · exact fullSize_eval q t
  · intro j i
    exact gatherRoute_eval q j t i
  · exact fun j _ => gatherAddress_bound _ j

@[no_expose] def swapCode (rev : Bool) (w : ℕ) : CircuitCode :=
  ⟨width w,(encode (copyPair w)).clocks.map (List.map (GateCode.mapWires (swapAddress rev w)))⟩

private theorem emitSwapClock_output (rev : Bool) (q : Query) (t : Input) :
    (emitSwapClock rev q).output t = Input.ofList (swapCode rev (q.eval t 0)).bits := by
  let w := q.eval t 0
  apply routeCircuit_output _ _ _ t (encode (copyPair w)) (width w) (swapAddress rev w)
  · exact emitCopyPair_output q t
  · exact fullSize_eval q t
  · intro j i
    exact swapRoute_eval rev q j t i
  · exact fun _ _ => swapAddress_bound _ _ _

private def cat (l r : CircuitCode) : CircuitCode := ⟨l.width,l.clocks++r.clocks⟩

private theorem cat_output (l r : Transducer) (t : Input) (p q : CircuitCode)
    (width : p.width = q.width) (left : l.output t = Input.ofList p.bits)
    (right : r.output t = Input.ofList q.bits) :
    (serialGen l r).output t = Input.ofList (cat p q).bits :=
  serialGen_output l r t p q width left right

@[no_expose] def writeCode {w : ℕ} (b : Incidence w → Bool) : CircuitCode :=
  cat (encode (load b)) (cat (gatherCode w) (encode (load b)))

private theorem emitWrite_output (q mat : Query) (t : Input)
    (b : Incidence (q.eval t 0) → Bool) (matchesBit : ∀ j, mat.eval t j.val = (b j).toNat) :
    (emitWrite q mat).output t = Input.ofList (writeCode b).bits :=
  cat_output _ _ _ _ _ rfl (emitLoad_output q mat t b matchesBit) <|
    cat_output _ _ _ _ _ rfl (emitGather_output q t) (emitLoad_output q mat t b matchesBit)

@[no_expose] def registerSwapCode (w : ℕ) : CircuitCode :=
  cat (swapCode false w) (cat (swapCode true w) (swapCode false w))

private theorem emitSwap_output (q : Query) (t : Input) :
    (emitSwap q).output t = Input.ofList (registerSwapCode (q.eval t 0)).bits :=
  cat_output _ _ _ _ _ rfl (emitSwapClock_output false q t) <|
    cat_output _ _ _ _ _ rfl (emitSwapClock_output true q t) (emitSwapClock_output false q t)

/-- Exact raw serialization, including the gate order within both
Hadamard boundaries and all swap clocks. -/
@[no_expose] def code {w : ℕ} (f g : Incidence w → Bool) : CircuitCode :=
  cat (writeCode f) (cat (registerSwapCode w) (writeCode g))

@[simp] theorem code_width {w : ℕ} (f g : Incidence w → Bool) : (code f g).width = width w := by
  unfold code cat writeCode encode
  rfl

@[simp] theorem code_depth {w : ℕ} (f g : Incidence w → Bool) : (code f g).clocks.length = 13 := by
  unfold code cat writeCode registerSwapCode swapCode gatherCode copyPair load encode ShorParityEmit.schedule
  rfl

theorem emit_output (q f g : Query) (t : Input)
    (forward backward : Incidence (q.eval t 0) → Bool)
    (hf : ∀ j, f.eval t j.val = (forward j).toNat)
    (hg : ∀ j, g.eval t j.val = (backward j).toNat) :
    (emit q f g).output t = Input.ofList (code forward backward).bits :=
  cat_output _ _ _ _ _ rfl (emitWrite_output q f t forward hf) <|
    cat_output _ _ _ _ _ rfl (emitSwap_output q t) (emitWrite_output q g t backward hg)

/-- The internal replay tape contains the width, then both incidence
tables in input-major order. It may be supplied by an earlier writer. -/
def tape {w : ℕ} (f g : Incidence w → Bool) : Input :=
  Input.ofList (putNat w ++ List.ofFn f ++ List.ofFn g)

theorem tape_width {w : ℕ} (f g : Incidence w → Bool) (i : ℕ) :
    sourceWidthQuery.eval (tape f g) i = w := by
  let t := tape f g
  let cap := (t.length+2)^2
  have large : t.length+2 < cap := by dsimp [cap]; nlinarith
  let s : Fin 2 → Fin cap := fun _ => ⟨0,by omega⟩
  have shape : t = Input.ofList ([] ++ putNat w ++ (List.ofFn f ++ List.ofFn g)) := by
    simp [t,tape,List.append_assoc]
  have h := SerializedScan.unary_correct t i (show 1 < cap by omega) s 0 1 (by decide)
    [] (List.ofFn f ++ List.ofFn g) w shape (by omega) rfl
  change (((SerializedScan.unary 0 1).run (by omega) t i s) 1).val = _
  exact h.2.1

private def rawBit : Query := .counter ⟨0,0,.set 0 (.bit .position)⟩

private theorem rawBit_eval (t : Input) (i : ℕ) (fits : i<t.length+2) :
    rawBit.eval t i = (t.read i).toNat := by
  change (t.read (i%(t.length+2)^1)).toNat % (t.length+2)^1 = _
  have small := Bool.toNat_le (t.read i)
  rw [pow_one,Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt (by omega)]

private def tapeOffset (back : Bool) : Query :=
  let first := a .add (fixed sourceWidthQuery) (N 1)
  if back then a .add first (edgeSize sourceWidthQuery) else first

@[no_expose] def tapeBit (back : Bool) : Query :=
  .reindex rawBit (a .add (tapeOffset back) (positionQuery 1))

theorem tapeBit_eval {w : ℕ} (f g : Incidence w → Bool) (back : Bool) (j : Incidence w) :
    (tapeBit back).eval (tape f g) j.val = ((if back then g else f) j).toNat := by
  let t := tape f g
  let head := Input.ofList (putNat w)
  let left := Input.ofList (List.ofFn f)
  let right := Input.ofList (List.ofFn g)
  have joined : t = head.append (left.append right) := by
    simp only [t,tape,head,left,right,Input.append_ofList,List.append_assoc]
  have hlen : head.length = w+1 := by simp [head,Input.ofList,putNat]
  have llen : left.length = w*w := by simp [left,Input.ofList]
  have rlen : right.length = w*w := by simp [right,Input.ofList]
  have len : t.length = w+1+w*w+w*w := by
    rw [joined]
    change head.length+(left.length+right.length) = _
    rw [hlen,llen,rlen]
    omega
  have idx : j.val < w*w := j.isLt
  have jp : j.val < (t.length+2)^1 := by rw [pow_one,len]; omega
  have off : (tapeOffset back).eval t j.val = if back then w+1+w*w else w+1 := by
    cases back <;> simp [tapeOffset,a,Query.eval,Arith.eval,fixed_eval,edgeSize_eval,
      N,smallQuery_eval,t,tape_width]
  change rawBit.eval t (_ + (positionQuery 1).eval t j.val) = _
  rw [positionQuery_eval _ _ _ jp,off,rawBit_eval]
  · rw [joined,Input.read_append,ite_eq_right (by rw [hlen]; split <;> omega)]
    cases back
    · simp only [Bool.false_eq_true,ite_false]
      have inside : j.val < left.length := by rwa [llen]
      rw [show w+1+j.val-head.length = j.val by rw [hlen]; omega,
        Input.read_append,ite_eq_left inside,Input.read,dite_eq_left inside]
      simp [left,Input.ofList]
    · simp only [ite_true]
      rw [show w+1+w*w+j.val-head.length = w*w+j.val by rw [hlen]; omega,
        Input.read_append,ite_eq_right (by rw [llen]; omega),
        show w*w+j.val-left.length = j.val by rw [llen]; omega]
      have inside : j.val < right.length := by rwa [rlen]
      rw [Input.read,dite_eq_left inside]
      simp [right,Input.ofList]
  · rw [len]
    cases back <;> simp <;> omega

/-- Fixed circuit emitter for the replay format. -/
@[no_expose] def emitTape : Transducer := emit sourceWidthQuery (tapeBit false) (tapeBit true)

theorem emitTape_read {w : ℕ} (f g : Incidence w → Bool) :
    read (emitTape.output (tape f g)).toList = some ⟨width w,program f g⟩ := by
  have h := emit_read sourceWidthQuery (tapeBit false) (tapeBit true) (tape f g)
  generalize he : sourceWidthQuery.eval (tape f g) 0 = W at h
  have eq : W = w := he.symm.trans (tape_width f g 0)
  rw [eq] at h
  exact h f g (tapeBit_eval f g false) (tapeBit_eval f g true)

theorem emitTape_output {w : ℕ} (f g : Incidence w → Bool) :
    emitTape.output (tape f g) = Input.ofList (code f g).bits := by
  have h := emit_output sourceWidthQuery (tapeBit false) (tapeBit true) (tape f g)
  generalize he : sourceWidthQuery.eval (tape f g) 0 = W at h
  have eq : W = w := he.symm.trans (tape_width f g 0)
  rw [eq] at h
  exact h f g (tapeBit_eval f g false) (tapeBit_eval f g true)

theorem emitTape_parse {w : ℕ} (f g : Incidence w → Bool) :
    parse (emitTape.output (tape f g)).toList = some (code f g) := by
  rw [emitTape_output,Input.toList_ofList,parse_bits]

theorem code_read {w : ℕ} (f g : Incidence w → Bool) :
    read (code f g).bits = some ⟨width w,program f g⟩ := by
  have parsed := emitTape_read f g
  rwa [emitTape_output,Input.toList_ofList] at parsed

theorem code_decode_clocks {w : ℕ} (f g : Incidence w → Bool) :
    (CircuitCode.mk (width w) (code f g).clocks).decode = some (program f g) := by
  have parsed := code_read f g
  rw [read_bits] at parsed
  change (Option.map (fun p : Program (Fin (width w)) =>
    (⟨width w,p⟩ : Σ n, Program (Fin n))) ((CircuitCode.mk (width w) (code f g).clocks).decode)) = _ at parsed
  cases h : (CircuitCode.mk (width w) (code f g).clocks).decode with
  | none => simp [h] at parsed
  | some p =>
    have eq : (⟨width w,p⟩ : Σ n, Program (Fin n)) = ⟨width w,program f g⟩ := by
      simpa only [h,Option.map_some,Option.some.injEq] using parsed
    exact congrArg some (eq_of_heq ((Sigma.mk.inj_iff.mp eq).2))

/-- The tables can be generated by a prior transducer on an unrelated
source tape. This composes with its write-only output as a virtual tape. -/
theorem emitTape_comp_read (producer : Transducer) (t : Input) {w : ℕ} (f g : Incidence w → Bool)
    (matchesTape : producer.output t = tape f g) :
    read ((emitTape.comp producer).output t).toList = some ⟨width w,program f g⟩ := by
  rw [Transducer.comp_output,matchesTape,emitTape_read]

end
end DepthReduction.Uniform.LinearExitEmit
