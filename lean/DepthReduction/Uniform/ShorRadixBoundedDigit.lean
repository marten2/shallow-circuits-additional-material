module

public import DepthReduction.Uniform.ShorRadixBoundedColumn
public import DepthReduction.Uniform.TerminalSerializedChainQueries

/-! # Place a fixed radix-column template at a source-derived digit

Only the local column gates are fixed. The surrounding radix-node width and
carry and result destinations are computed on the source tape. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixBoundedDigit

open Circuit CircuitCode TerminalSeedSerialize TerminalSerializedChain
open Exact.RadixNode Exact.RadixColumn
open ShorRadixNodeProgram (columnWidth columnChart coreChart coreWidth columnPorts)
open ShorRadixBoundedColumn (work)

noncomputable section

/-- The placed column shares the same private bank at each digit. -/
def width (b r : ℕ) : ℕ := coreWidth b r + Fintype.card (work b)

def chart (b r : ℕ) : (Core b r ⊕ work b) ≃ Fin (width b r) :=
  (Equiv.sumCongr (coreChart b r) (Fintype.equivFin (work b))).trans finSumFinEquiv

def placement {b r : ℕ} (i : Fin r) : Fin (ShorRadixBoundedColumn.width b) ↪ Fin (width b r) :=
  (ShorRadixBoundedColumn.chart b).symm.toEmbedding.trans
    (((columnPorts i).sumMap (Function.Embedding.refl (work b))).trans (chart b r).toEmbedding)

def address (b r digit wire : ℕ) : ℕ :=
  if wire < columnWidth b then ShorRadixNodeProgram.portAddress (2^b) b r digit wire
  else coreWidth b r + (wire-columnWidth b)

theorem placement_ordinal {b r : ℕ} (i : Fin r) (w : Fin (ShorRadixBoundedColumn.width b)) :
    address b r i.val w.val = (placement i w).val := by
  obtain ⟨q,rfl⟩ := (ShorRadixBoundedColumn.chart b).surjective w
  rcases q with q | q
  · rw [ShorRadixBoundedColumn.chart_input,address,ite_eq_left (columnChart b q).isLt]
    rw [← ShorRadixNodeProgram.columnPorts_index]
    simp [placement,chart]
    rfl
  · rw [ShorRadixBoundedColumn.chart_work,address,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    simp [placement,chart]
    rfl

def numbered {b r : ℕ} (i : Fin r) : Program (Fin (width b r)) :=
  (ShorRadixBoundedColumn.numbered b).map (Layer.rename (placement i))

theorem numbered_eq_digitProgram {b r : ℕ} (i : Fin r) :
    numbered i = (ShorRadixNodeProgram.digitProgram i (ShorRadixBoundedColumn.program b)).map
      (Layer.rename (chart b r).toEmbedding) := by
  rw [numbered,ShorRadixBoundedColumn.numbered,ShorRadixNodeProgram.digitProgram_gates]
  rw [Manuscript.Pair.map_rename_rename,Manuscript.Pair.map_rename_rename]
  congr 2
  ext w
  simp [placement]

theorem numbered_exact {b r : ℕ} (i : Fin r) (ψ : Ket (Core b r)) :
    run (numbered i) (relabel (chart b r) (cleanInput ψ)) =
      relabel (chart b r) (cleanInput (ψ ∘ (ShorRadixNodeProgram.digitStep i).symm)) := by
  rw [numbered_eq_digitProgram,rename_run,clean_tensor,clean_tensor]
  exact congrArg (relabel (chart b r))
    (ShorRadixNodeProgram.digitProgram_exact i (ShorRadixBoundedColumn.program b)
      (NativeBank.basis (fun _ => false))
      (fun φ => by simpa only [clean_tensor] using ShorRadixBoundedColumn.program_exact b φ) ψ)

private def plus (a b : Query) : Query := .arithAt .add a b
private def times (a b : Query) : Query := .arithAt .mul a b
private def minus (a b : Query) : Query := .arithAt .sub a b

private def coreQuery (b : ℕ) (r : Query) : Query :=
  plus (times r (smallQuery (2^b*b)))
    (plus (times (plus r (smallQuery 1)) (smallQuery b)) (times r (smallQuery b)))

private theorem coreQuery_eval (b : ℕ) (r : Query) (t : Input) (i : ℕ) :
    (coreQuery b r).eval t i = coreWidth b (r.eval t i) := by
  simp only [coreQuery,plus,times,Query.eval,Arith.eval,smallQuery_eval]

private def addressQuery (b : ℕ) (r digit : Query) (w : ℕ) : Query :=
  if w < columnWidth b then
    ShorRadixNodeProgram.portQuery (smallQuery (2^b)) (smallQuery b) r digit (smallQuery w)
  else plus (coreQuery b r) (smallQuery (w-columnWidth b))

private theorem addressQuery_eval (b : ℕ) (r digit : Query) (t : Input) (j w : ℕ) :
    (addressQuery b r digit w).eval t j = address b (r.eval t j) (digit.eval t j) w := by
  simp only [addressQuery,address]
  split
  · rw [ShorRadixNodeProgram.portQuery_eval]
    simp only [smallQuery_eval]
  · change (coreQuery b r).eval t j + (smallQuery _).eval t j = _
    rw [coreQuery_eval,smallQuery_eval]

private def widthQuery (b : ℕ) (r : Query) : Query :=
  plus (coreQuery b r) (smallQuery (Fintype.card (work b)))

private theorem widthQuery_eval (b : ℕ) (r : Query) (t : Input) (j : ℕ) :
    (widthQuery b r).eval t j = width b (r.eval t j) := by
  change (coreQuery b r).eval t j + (smallQuery _).eval t j = _
  rw [coreQuery_eval,smallQuery_eval]
  rfl

private def appendAll {A : Type} (emit : A → Transducer) : List A → Transducer
  | [] => literalTape []
  | x :: xs => (emit x).append (appendAll emit xs)

private theorem appendAll_output {A : Type} (emit : A → Transducer) (t : Input)
    (put : A → List Bool) (x : List A)
    (exact : ∀ a, (emit a).output t = Input.ofList (put a)) :
    (appendAll emit x).output t = Input.ofList (x.flatMap put) := by
  induction x with
  | nil => exact literalTape_output [] _
  | cons a xs ih =>
    rw [appendAll,Transducer.append_output,exact,ih,Input.append_ofList,List.flatMap_cons]

private def emitList {A : Type} (emit : A → Transducer) (xs : List A) : Transducer :=
  (literalTape (putNat xs.length)).append (appendAll emit xs)

private theorem emitList_output {A : Type} (emit : A → Transducer) (t : Input)
    (put : A → List Bool) (xs : List A)
    (exact : ∀ a, (emit a).output t = Input.ofList (put a)) :
    (emitList emit xs).output t = Input.ofList (putList put xs) := by
  rw [emitList,Transducer.append_output,literalTape_output,appendAll_output emit t put xs exact,
    Input.append_ofList,putList]

private def emitGate (f : ℕ → Query) : GateCode → Transducer
  | .H a => (literalTape (putNat 0)).append (unaryStream (f a))
  | .S a => (literalTape (putNat 1)).append (unaryStream (f a))
  | .T a => (literalTape (putNat 2)).append (unaryStream (f a))
  | .cnot a b => (literalTape (putNat 3)).append ((unaryStream (f a)).append (unaryStream (f b)))
  | .fanout a targets => (literalTape (putNat 4)).append
    ((unaryStream (f a)).append (emitList (unaryStream ∘ f) targets))

private theorem emitGate_output (f : ℕ → Query) (t : Input) (g : GateCode) :
    (emitGate f g).output t = Input.ofList (putGate (g.mapWires fun a => (f a).eval t 0)) := by
  have list (xs : List ℕ) : (emitList (unaryStream ∘ f) xs).output t =
      Input.ofList (putList putNat (xs.map fun a => (f a).eval t 0)) := by
    rw [emitList_output (unaryStream ∘ f) t (fun a => putNat ((f a).eval t 0)) xs
      (fun a => unaryStream_output (f a) t)]
    simp [putList,List.flatMap_map]
  cases g <;> simp [emitGate,putGate,GateCode.mapWires,Transducer.append_output,
    literalTape_output,unaryStream_output,Input.append_ofList,list,List.append_assoc]

private def columnClocks (b : ℕ) : List (List GateCode) :=
  (encode (ShorRadixBoundedColumn.numbered b)).clocks

/-- Emit one routed column with a fixed local shape and dynamic real ports. -/
@[no_expose] def emitDigit (b : ℕ) (r digit : Query) : Transducer :=
  (unaryStream (widthQuery b r)).append
    (emitList (emitList (emitGate (addressQuery b r digit))) (columnClocks b))

def code (b r digit : ℕ) : CircuitCode :=
  ⟨width b r,(encode (ShorRadixBoundedColumn.numbered b)).clocks.map
    (List.map (GateCode.mapWires (address b r digit)))⟩

theorem emitDigit_output (b : ℕ) (r digit : Query) (t : Input) :
    (emitDigit b r digit).output t =
      Input.ofList (code b (r.eval t 0) (digit.eval t 0)).bits := by
  let f := address b (r.eval t 0) (digit.eval t 0)
  have gate (g : GateCode) : (emitGate (addressQuery b r digit) g).output t =
      Input.ofList (putGate (g.mapWires f)) := by
    rw [emitGate_output]
    simp only [addressQuery_eval,f]
  have clock (gs : List GateCode) : (emitList (emitGate (addressQuery b r digit)) gs).output t =
      Input.ofList (putList putGate (gs.map (GateCode.mapWires f))) := by
    rw [emitList_output _ _ _ _ gate]
    simp [putList,List.flatMap_map]
  rw [emitDigit,Transducer.append_output,unaryStream_output,widthQuery_eval,
    emitList_output _ _ _ _ clock,Input.append_ofList]
  simp [code,columnClocks,bits,putList,List.flatMap_map,f]

private theorem renamedClock_decode {w v : ℕ} (f : ℕ → ℕ) (e : Fin w ↪ Fin v)
    (places : ∀ i : Fin w, f i.val = (e i).val) (x : Layer (Fin w)) :
    decodeClock v ((x.gates.map GateCode.encode).map (GateCode.mapWires f)) = some (x.rename e) := by
  have gates (gs : List (Gate (Fin w))) :
      ((gs.map GateCode.encode).map (GateCode.mapWires f)).mapM (GateCode.decode v) =
        some (gs.map (Gate.rename e)) := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.map_cons,List.map_cons,List.mapM_cons,GateCode.decode_mapWires_encode f e places,ih]
      rfl
  have legal : (x.gates.map (Gate.rename e)).Pairwise (fun a b => Disjoint a.support b.support) :=
    (x.rename e).disjoint
  unfold decodeClock
  rw [gates]
  change (if h : (x.gates.map (Gate.rename e)).Pairwise _ then some (⟨_,h⟩ : Layer (Fin v)) else none) = _
  rw [dite_eq_left legal]
  rfl

theorem code_decode {b r : ℕ} (i : Fin r) : (code b r i.val).decode = some (numbered (b := b) i) := by
  let e := placement (b := b) i
  let f := address b r i.val
  let p := ShorRadixBoundedColumn.numbered b
  change ((p.map (fun x => x.gates.map GateCode.encode)).map (List.map (GateCode.mapWires f))).mapM
    (decodeClock (width b r)) = some (p.map (Layer.rename e))
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [List.map_cons,List.map_cons,List.mapM_cons,renamedClock_decode f e (placement_ordinal i),ih]
    rfl

theorem emitDigit_read {b r : ℕ} (i : Fin r) (count digit : Query) (t : Input)
    (readCount : count.eval t 0 = r) (readDigit : digit.eval t 0 = i.val) :
    read ((emitDigit b count digit).output t).toList = some ⟨width b r,numbered i⟩ := by
  rw [emitDigit_output,readCount,readDigit,Input.toList_ofList,read_bits,code_decode i]
  rfl

theorem emitDigit_workspace (b : ℕ) (count digit : Query) :
    ∃ C, ∀ n, (emitDigit b count digit).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitDigit b count digit).workspaceBits_le⟩

open ShorCountScale in
@[no_expose] def emitDigitAtLevel (cap F : ℕ) (level count digit : Query) : Transducer :=
  ShorRadixBoundedColumn.selectBounded cap (.reindex (radixDigitsQuery F) level)
    (fun b => emitDigit b count digit)

open ShorCountScale in
theorem emitDigitAtLevel_read (cap F : ℕ) (positive : 0 < F) (level count digit : Query) (t : Input)
    (size : 2 ≤ t.length) (levelFit : level.eval t 0 ≤ t.length.log2) {r : ℕ} (i : Fin r)
    (readCount : count.eval t 0 = r) (readDigit : digit.eval t 0 = i.val)
    (fits : radixDigits F t.length (level.eval t 0) ≤ cap) :
    let b := radixDigits F t.length (level.eval t 0)
    read ((emitDigitAtLevel cap F level count digit).output t).toList =
      some ⟨width b r,numbered (b := b) i⟩ := by
  have chosen := radixDigitsQuery_eval F positive t size (level.eval t 0) levelFit
  rw [emitDigitAtLevel,ShorRadixBoundedColumn.selectBounded_output _ _ _ _ _ chosen fits]
  exact emitDigit_read i count digit t readCount readDigit

theorem emitDigitAtLevel_workspace (cap F : ℕ) (level count digit : Query) :
    ∃ C, ∀ n, (emitDigitAtLevel cap F level count digit).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitDigitAtLevel cap F level count digit).workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorRadixBoundedDigit
