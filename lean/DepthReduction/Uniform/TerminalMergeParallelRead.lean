module

public import DepthReduction.Uniform.TerminalMergeWidthEmit
public import DepthReduction.Uniform.SerializedCompose

/-! # Exact parallel placement of independently decoded schedules -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode SerializedScan Manuscript.Pair

set_option backward.isDefEq.respectTransparency false

private def leftBank (w v : ℕ) : Fin w ↪ Fin (w+v) :=
  (Function.Embedding.inl : Fin w ↪ Fin w ⊕ Fin v).trans finSumFinEquiv.toEmbedding

private def rightBank (w v : ℕ) : Fin v ↪ Fin (w+v) :=
  (Function.Embedding.inr : Fin v ↪ Fin w ⊕ Fin v).trans finSumFinEquiv.toEmbedding

/-- Concatenated schedules are decoded with disjoint banks, including
source occurrences whose fanout ports were emitted in a different order
from the canonical encoder. -/
@[no_expose] def parallelDecodedEmitter (l r : Transducer) : Transducer :=
  parallelTransducer.comp (l.append r)

theorem parallelDecodedEmitter_eq (l r : Transducer) :
    parallelDecodedEmitter l r = ShorIntervalSource.parallelFrame l r := by
  rw [parallelDecodedEmitter,ShorIntervalSource.parallelFrame]

private theorem decoded_gates {n : ℕ} (a : List GateCode) (l : Layer (Fin n))
    (ok : decodeClock n a = some l) : a.mapM (GateCode.decode n) = some l.gates := by
  cases h : a.mapM (GateCode.decode n) with
  | none => simp [decodeClock,h] at ok
  | some g =>
    by_cases apart : g.Pairwise (fun i j => Disjoint i.support j.support)
    · simp [decodeClock,h,apart] at ok
      cases ok
      rfl
    · simp [decodeClock,h,apart] at ok

private theorem leftDecodedRows {w v : ℕ} (rows : List (List GateCode)) (p : Program (Fin w))
    (read : rows.mapM (decodeClock w) = some p) :
    rows.mapM (decodeClock (w+v)) = some (p.map (Layer.rename (leftBank w v))) := by
  have preserve : GateCode.mapWires id = id := funext fun g => by cases g <;> simp [GateCode.mapWires]
  simpa only [preserve,List.map_id_fun,id_eq] using
    ShorIntervalSource.clocks_decode_rename (leftBank w v) id (fun _ => rfl) rows p read

private theorem rightDecodedRows {w v : ℕ} (rows : List (List GateCode)) (q : Program (Fin v))
    (read : rows.mapM (decodeClock v) = some q) :
    (rows.map (List.map (GateCode.mapWires (w+·)))).mapM (decodeClock (w+v)) =
      some (q.map (Layer.rename (rightBank w v))) :=
  ShorIntervalSource.clocks_decode_rename (rightBank w v) (w+·) (fun _ => rfl) rows q read

private theorem joinedClock {w v : ℕ} (a b : List GateCode)
    (l : Layer (Fin w)) (r : Layer (Fin v))
    (left : decodeClock w a = some l) (right : decodeClock v b = some r) :
    decodeClock (w+v) (a ++ b.map (GateCode.mapWires (w+·))) =
      some ((parallelLayer l r).rename finSumFinEquiv.toEmbedding) := by
  let lay := (parallelLayer l r).rename finSumFinEquiv.toEmbedding
  have da := leftDecodedRows (v := v) [a] [l] (by simp [List.mapM_cons,left])
  have db := rightDecodedRows (w := w) [b] [r] (by simp [List.mapM_cons,right])
  have one {n : ℕ} {a : List GateCode} {l : Layer (Fin n)}
      (h : [a].mapM (decodeClock n) = some [l]) : decodeClock n a = some l := by
    cases t : decodeClock n a <;> simp_all [List.mapM_cons]
  have dl := decoded_gates _ _ (one da)
  have dr := decoded_gates _ _ (one db)
  have rows : lay.gates = (l.rename (leftBank w v)).gates ++ (r.rename (rightBank w v)).gates := by
    simp [lay,parallelLayer,Layer.rename,List.map_map,Function.comp_def,gate_rename_rename,leftBank,rightBank]
  unfold decodeClock
  rw [List.mapM_append,dl,dr]
  change (if h : _ then some (⟨_,h⟩ : Layer (Fin (w+v))) else none) = some lay
  rw [← rows,dite_eq_left lay.disjoint]

private theorem decoded_cons {w : ℕ} (a : List GateCode) (as : List (List GateCode))
    (p : Program (Fin w)) (h : (a::as).mapM (decodeClock w) = some p) :
    ∃ (l : Layer (Fin w)) (ls : Program (Fin w)),
      p = l::ls ∧ decodeClock w a = some l ∧ as.mapM (decodeClock w) = some ls := by
  cases ha : decodeClock w a with
  | none => simp [List.mapM_cons,ha] at h
  | some l =>
    cases ht : as.mapM (decodeClock w) with
    | none => simp [List.mapM_cons,ha,ht] at h
    | some ls =>
      rw [List.mapM_cons,ha,ht] at h
      change some (l::ls) = some p at h
      exact ⟨l,ls,(Option.some.inj h).symm,rfl,rfl⟩

private theorem parallelDecodedRows {w v : ℕ} (a b : List (List GateCode))
    (p : Program (Fin w)) (q : Program (Fin v))
    (ap : a.mapM (decodeClock w) = some p) (bq : b.mapM (decodeClock v) = some q) :
    (parallelRows a (b.map (List.map (GateCode.mapWires (w+·))))).mapM (decodeClock (w+v)) =
      some ((parallel p q).map (Layer.rename finSumFinEquiv.toEmbedding)) := by
  induction a generalizing b p q with
  | nil =>
    have ep : p = [] := (Option.some.inj (show some [] = some p from ap)).symm
    subst p
    rw [parallelRows,nil_parallel_eq,map_rename_rename]
    exact rightDecodedRows b q bq
  | cons a as ih =>
    cases b with
    | nil =>
      have eq : q = [] := (Option.some.inj (show some [] = some q from bq)).symm
      subst q
      simpa only [List.map_nil,parallelRows,parallel_nil_eq,map_rename_rename,leftBank] using
        (leftDecodedRows (v := v) (a :: as) p ap)
    | cons b bs =>
      obtain ⟨l,ls,rfl,hl,hls⟩ := decoded_cons a as p ap
      obtain ⟨r,rs,rfl,hr,hrs⟩ := decoded_cons b bs q bq
      simp only [List.map_cons,parallelRows,parallel]
      rw [List.mapM_cons,joinedClock a b l r hl hr,ih bs ls rs hls hrs]
      rfl

/-- The actual two emitted tapes are placed on a sum-width register,
without requiring the source gate lists to use canonical port ordering. -/
theorem parallelDecodedEmitter_read (l r : Transducer) (t : Input) {w v : ℕ}
    (p : Program (Fin w)) (q : Program (Fin v))
    (left : read (l.output t).toList = some ⟨w,p⟩)
    (right : read (r.output t).toList = some ⟨v,q⟩) :
    read ((parallelDecodedEmitter l r).output t).toList =
      some ⟨w+v,(parallel p q).map (Layer.rename finSumFinEquiv.toEmbedding)⟩ := by
  obtain ⟨ls,lb,ld⟩ := decodedWidthSource l t p left
  obtain ⟨rs,rb,rd⟩ := decodedWidthSource r t q right
  let lc : CircuitCode := ⟨w,ls⟩
  let rc : CircuitCode := ⟨v,rs⟩
  rw [parallelDecodedEmitter,Transducer.comp_output,Transducer.append_output,lb,rb,Input.append_ofList]
  change read (parallelTransducer.compute (lc.bits ++ rc.bits)) = _
  rw [parallelTransducer_compute,read_bits]
  change Option.map (Sigma.mk (β := fun n => Program (Fin n)) (w+v))
    ((parallelRows ls (rs.map (List.map (GateCode.mapWires (w+·))))).mapM (decodeClock (w+v))) = _
  rw [parallelDecodedRows ls rs p q ld rd]
  rfl

/-- Two decoded preparations may run side by side, with the maximum
of their depths. The action holds for every pair of supplied local
kets; choosing the vacua produces the tensor of their resource outputs. -/
theorem parallelDecodedEmitter_exact (l r : Transducer) (t : Input) {w v : ℕ}
    (p : Program (Fin w)) (q : Program (Fin v))
    (left : read (l.output t).toList = some ⟨w,p⟩)
    (right : read (r.output t).toList = some ⟨v,q⟩) :
    let joined := (parallel p q).map (Layer.rename finSumFinEquiv.toEmbedding)
    read ((parallelDecodedEmitter l r).output t).toList = some ⟨w+v,joined⟩ ∧
      depth joined = max (depth p) (depth q) ∧
      ∀ ψ φ, run joined (relabel finSumFinEquiv (tensor ψ φ)) =
        relabel finSumFinEquiv (tensor (run p ψ) (run q φ)) := by
  refine ⟨parallelDecodedEmitter_read l r t p q left right,?_,?_⟩
  · simpa only [depth,List.length_map] using parallel_depth p q
  · intro ψ φ
    rw [rename_run,parallel_run]

end DepthReduction.Uniform.TerminalMergeReceiver
