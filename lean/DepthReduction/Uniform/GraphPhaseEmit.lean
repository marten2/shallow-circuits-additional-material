module

public import DepthReduction.GraphPhase
public import DepthReduction.Uniform.ShorFrameSerial
public import DepthReduction.Uniform.ShorParityComposition
public import DepthReduction.Uniform.ShorResidueGateRow

/-! # Emit a clean native graph-phase layer from numeric edge queries

The width and edge count are read at position zero. The two endpoint
queries are indexed by the edge position. The data prefix is followed
by one scratch wire per occurrence, including repeated edges and loops.
-/

@[expose] public section

namespace DepthReduction.Uniform.GraphPhaseEmit

open Circuit CircuitCode CoherentWrite
open TerminalSource TerminalSeedSerialize ShorCountTree
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open ShorFrameSerial (emitScatter emitScatter_output)
open ShorParityEmit (serialGen serialGen_output)

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- All edge ports receive one Hadamard, in increasing port order. -/
def hadLayer (n m : ℕ) : Layer (Fin n ⊕ Fin m) :=
  boundary (List.finRange m) (List.nodup_finRange m)

def localProgram {n m : ℕ} (u v : Fin m → Fin n) : Program (Fin n ⊕ Fin m) :=
  [generatedLayer (some ∘ v), hadLayer n m, generatedLayer (some ∘ u),
    hadLayer n m, generatedLayer (some ∘ v)]

def program {n m : ℕ} (u v : Fin m → Fin n) : Program (Fin (n+m)) :=
  (localProgram u v).map (Layer.rename finSumFinEquiv.toEmbedding)

theorem program_depth {n m : ℕ} (u v : Fin m → Fin n) : depth (program u v) = 5 := rfl

theorem program_gateCount {n m : ℕ} (u v : Fin m → Fin n) :
    ((program u v).flatMap Layer.gates).length = 3*n+2*m := by
  simp [program,localProgram,hadLayer,boundary,had,generatedLayer,Layer.rename]
  omega

private theorem had_sweep_perm {W : Type*} [DecidableEq W] {xs ys : List W}
    (order : xs.Perm ys) (ψ : Ket W) : sweep (xs.map Gate.H) ψ = sweep (ys.map Gate.H) ψ := by
  induction order generalizing ψ with
  | nil => rfl
  | cons x _ ih => simpa only [List.map_cons,sweep_cons] using ih ((Gate.H x).act ψ)
  | swap x y zs =>
    simp only [List.map_cons,sweep_cons]
    by_cases same : x = y
    · subst y; rfl
    · rw [ExtractionOrdering.gate_commute (.H x) (.H y) (by simp [Gate.support,same])]
  | trans _ _ ih ih' => exact (ih ψ).trans (ih' ψ)

private theorem local_run {n m : ℕ} (u v : Fin m → Fin n) (ψ : Ket (Fin n ⊕ Fin m)) :
    run (localProgram u v) ψ = run (GraphPhase.compile u v) ψ := by
  let bs : List (Fin m) := controls
  have nd : bs.Nodup := Finset.nodup_toList _
  have cov (i : Fin m) : i ∈ bs := Finset.mem_toList.mpr (Finset.mem_univ _)
  have fwd : (List.finRange m).Perm bs :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange _) nd).mpr (fun i => by simp [cov i])
  have bwd : (List.finRange m).Perm bs.reverse := fwd.trans (List.reverse_perm _).symm
  have boundary_equal (rs : List (Fin m)) (hn : rs.Nodup) (perm : (List.finRange m).Perm rs)
      (φ : Ket (Fin n ⊕ Fin m)) :
      sweep (hadLayer n m).gates φ = sweep (boundary (A := Fin n) rs hn).gates φ := by
    simpa [hadLayer,boundary,had,List.map_map,Function.comp_def] using
      had_sweep_perm (perm.map (Sum.inr : Fin m → Fin n ⊕ Fin m)) φ
  have scatter (w : Fin m → Fin n) (φ : Ket (Fin n ⊕ Fin m)) :
      sweep (generatedLayer (some ∘ w)).gates φ = sweep (Scatter.layer (some ∘ w)).gates φ :=
    generatedLayer_action (some ∘ w) φ
  simp only [localProgram,GraphPhase.compile,run_cons,run_nil]
  rw [scatter v,boundary_equal bs nd fwd,
    scatter u,boundary_equal bs.reverse (List.nodup_reverse.mpr nd) bwd,scatter v]

/-- Numbering changes only the order of disjoint gates within a clock.
The serialized program has the same action on every joint ket. -/
theorem program_run {n m : ℕ} (u v : Fin m → Fin n) (ψ : Ket (Fin n ⊕ Fin m)) :
    run (program u v) (relabel finSumFinEquiv ψ) =
      relabel finSumFinEquiv (run (GraphPhase.compile u v) ψ) := by
  rw [program,rename_run,local_run]

/-- Clean scratch accompanies the exact phase, with no global scalar. -/
theorem program_clean {n m : ℕ} (u v : Fin m → Fin n) (ψ : Ket (Fin n)) :
    run (program u v) (relabel finSumFinEquiv (cleanInput ψ)) =
      relabel finSumFinEquiv (cleanInput (fun x => GraphPhase.phase u v x * ψ x)) := by
  rw [program_run,GraphPhase.exact_action]

private def N := smallQuery
private def add := Query.arithAt .add
private def fixed (q : Query) : Query := .reindex q (N 0)
@[no_expose] def total (width count : Query) : Query := add width count

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) : (fixed q).eval t i = q.eval t 0 := by
  simp [fixed,N,Query.eval,smallQuery_eval]

private def hadField (width g f : Query) : Query :=
  chooseQuery (eqQuery f (N 0)) (N 0) (add (fixed width) g)

private theorem hadField_eval (width g f : Query) (t : Input) (i : ℕ) :
    (hadField width g f).eval t i = if f.eval t i = 0 then 0 else width.eval t 0+g.eval t i := by
  have bit : (eqQuery f (N 0)).eval t i ≤ 1 := by rw [eqQuery_eval]; exact Bool.toNat_le _
  rw [hadField,chooseQuery_eval _ _ _ _ _ bit,eqQuery_eval]
  by_cases z : f.eval t i = 0 <;> simp [z,N,smallQuery_eval,add,Query.eval,Arith.eval,fixed_eval]

private def hadRow (width count : Query) : Transducer :=
  ShorResidueSource.emitGateRow (fixed count) (N 2) (add (fixed (total width count)) (N 2))
    (fun _ => N 2) (hadField width)

private def hadCode (n m : ℕ) : List GateCode := (List.range m).map fun j => .H (n+j)

private theorem had_row_output (width count : Query) (t : Input) :
    (hadRow width count).output t =
      Input.ofList (putList putGate (hadCode (width.eval t 0) (count.eval t 0))) := by
  let n := width.eval t 0
  let m := count.eval t 0
  let stride := add (fixed (total width count)) (N 2)
  have strideValue : stride.eval t 0 = n+m+2 := by
    simp [stride,total,add,N,Query.eval,Arith.eval,fixed_eval,n,m]
  have fields (j : Fin m) : nativeGateFields ((hadCode n m)[j.val]'(by simp [hadCode])) =
      [0,n+j.val] := by simp [hadCode,nativeGateFields,SerializedScan.opcode,SerializedScan.primary,
        SerializedNativeGateRows.extraFields]
  unfold hadRow
  refine ShorResidueSource.emitGateRow_output_bounded _ _ stride _ _ t (hadCode n m) 2
    (by simp [fixed_eval,hadCode,m]) (fun _ => smallQuery_eval _ _ _) (by rw [strideValue]; omega)
    ?_ ?_ ?_ ?_
  · intro g mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    rfl
  · intro g mem f hf
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp mem
    have jlt : j<m := List.mem_range.mp jm
    change f ∈ [0,n+j] at hf
    rw [strideValue]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl <;> omega
  · intro j g i _
    have jm : j.val<m := by simpa [hadCode] using j.isLt
    rw [fields ⟨j.val,jm⟩,show (N 2).eval t i = 2 from smallQuery_eval _ _ _]
    rfl
  · intro j k g f i _ gj fk
    have jm : j.val<m := by simpa [hadCode] using j.isLt
    have len : nativeGateFields ((hadCode n m)[j.val]) = [0,n+j.val] := fields ⟨j.val,jm⟩
    have size : (nativeGateFields ((hadCode n m)[j.val])).length = 2 := congrArg List.length len
    have k2 := k.isLt.trans_le size.le
    rw [hadField_eval,gj,fk,List.getElem_of_eq len k.isLt]
    rcases (show k.val=0 ∨ k.val=1 by omega) with hz|ho
    · simp [hz]
    · simp [ho,n]

private def emitHad (width count : Query) : Transducer :=
  (emitUnary (total width count)).append ((emitUnary (N 1)).append (hadRow width count))

private theorem hadCode_encode (n m : ℕ) :
    ((hadLayer n m).rename finSumFinEquiv.toEmbedding).gates.map GateCode.encode = hadCode n m := by
  simp only [hadLayer,boundary,had,Layer.rename,List.map_map,Function.comp_def,Gate.rename,GateCode.encode,
    hadCode]
  rw [← List.map_coe_finRange_eq_range,List.map_map]
  rfl

private theorem emitHad_output (width count : Query) (t : Input) :
    (emitHad width count).output t = Input.ofList
      (encode [(hadLayer (width.eval t 0) (count.eval t 0)).rename finSumFinEquiv.toEmbedding]).bits := by
  rw [emitHad,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    show (N 1).eval t 0 = 1 from smallQuery_eval _ _ _,had_row_output,Input.append_ofList,Input.append_ofList]
  simp only [encode,bits,putList,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,hadCode_encode]
  rfl

private def copy (width count endpoint : Query) : Transducer :=
  emitScatter width count (add endpoint (N 1))

private theorem copy_output (width count endpoint : Query) (t : Input) {n m : ℕ}
    (hwidth : width.eval t 0 = n) (hcount : count.eval t 0 = m) (f : Fin m → Fin n)
    (agree : ∀ i, endpoint.eval t i.val = (f i).val) :
    (copy width count endpoint).output t = Input.ofList
      (encode [(generatedLayer (some ∘ f)).rename finSumFinEquiv.toEmbedding]).bits := by
  apply emitScatter_output _ _ _ _ _ hwidth hcount
  intro i
  simp [add,N,Query.eval,Arith.eval,smallQuery_eval,agree]

private theorem append_output (l r : Transducer) (t : Input) {w : ℕ} (p q : Program (Fin w))
    (hp : l.output t = Input.ofList (encode p).bits) (hq : r.output t = Input.ofList (encode q).bits) :
    (serialGen l r).output t = Input.ofList (encode (p++q)).bits := by
  simpa only [encode,List.map_append] using serialGen_output l r t (encode p) (encode q) rfl hp hq

/-- The two endpoint queries return zero-based endpoint numbers at each
valid edge index. Registers and scratch are allocated by the width and
count queries. -/
@[no_expose] def emit (width count u v : Query) : Transducer :=
  serialGen (copy width count v) <|
  serialGen (emitHad width count) <|
  serialGen (copy width count u) <|
  serialGen (emitHad width count) (copy width count v)

theorem emit_output (width count u v : Query) (t : Input)
    (left right : Fin (count.eval t 0) → Fin (width.eval t 0))
    (hl : ∀ i, u.eval t i.val = (left i).val) (hr : ∀ i, v.eval t i.val = (right i).val) :
    (emit width count u v).output t = Input.ofList (encode (program left right)).bits := by
  have a := copy_output width count v t rfl rfl right hr
  have b := copy_output width count u t rfl rfl left hl
  have c := emitHad_output width count t
  exact append_output _ _ _ _ _ a <|
    append_output _ _ _ _ _ c <|
    append_output _ _ _ _ _ b <|
    append_output _ _ _ _ _ c a

theorem emit_read (width count u v : Query) (t : Input)
    (left right : Fin (count.eval t 0) → Fin (width.eval t 0))
    (hl : ∀ i, u.eval t i.val = (left i).val) (hr : ∀ i, v.eval t i.val = (right i).val) :
    read ((emit width count u v).output t).toList = some ⟨_,program left right⟩ := by
  rw [emit_output width count u v t left right hl hr,Input.toList_ofList,read_encode_bits]

/-- Read the typed endpoint directly from a bounded numerical query. -/
def endpoint (width count source : Query) (t : Input)
    (bounded : ∀ i < count.eval t 0, source.eval t i < width.eval t 0) :
    Fin (count.eval t 0) → Fin (width.eval t 0) :=
  fun i => ⟨source.eval t i.val,bounded i.val i.isLt⟩

/-- A bound on each numeric endpoint is sufficient to decode the emitted
program. No separately supplied edge function enters the result. -/
theorem emit_read_of_bounded (width count u v : Query) (t : Input)
    (hu : ∀ i < count.eval t 0, u.eval t i < width.eval t 0)
    (hv : ∀ i < count.eval t 0, v.eval t i < width.eval t 0) :
    read ((emit width count u v).output t).toList =
      some ⟨_,program (endpoint width count u t hu) (endpoint width count v t hv)⟩ :=
  emit_read width count u v t _ _ (fun _ => rfl) (fun _ => rfl)

theorem emit_workspace (width count u v : Query) :
    ∃ C, ∀ n, (emit width count u v).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit width count u v).workspaceBits_le⟩

theorem physical_width_bound (width count : Query) (t : Input) :
    width.eval t 0 + count.eval t 0 < (t.length+2)^(total width count).outputDegree :=
  (total width count).eval_lt t 0

end
end DepthReduction.Uniform.GraphPhaseEmit
