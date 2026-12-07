module

public import DepthReduction.Uniform.TerminalMergeExitPath
public import DepthReduction.Uniform.TerminalMergeTransferExecutor

/-! # A one-port scalar reader for the binary exit path -/

@[expose] public section

namespace DepthReduction.Uniform.ExitTransfer

open TransferExecutor

inductive AxisField where
  | x
  | port
  | data

abbrev AxisRequest := ℕ × AxisField

def axisAnswer {n : ℕ} (us : List (Axis (Fin n))) : AxisRequest → Option ℕ
  | (i,f) => us[i]?.map fun a => match f with
    | .x => a.x.toNat
    | .port => a.port.val
    | .data => a.data.val

inductive PathResume where
  | afterKind (cursor current : ℕ) (hit : Bool)
  | afterPort (cursor current : ℕ) (hit : Bool)
  | afterData (cursor : ℕ) (hit : Bool)

inductive PathReadState (Q : Type) where
  | scan (cursor current : ℕ) (hit : Bool)
  | read (resume : PathResume) (callee : Q)

def pathResume {Q : Type} (service : Handler AxisRequest Q) (target : ℕ) :
    PathResume → ℕ → PathReadState Q
  | .afterKind i current hit, kind =>
    if kind = 1 then .read (.afterPort i current hit) (service.start (i,.port))
    else .scan (i+1) current hit
  | .afterPort i current hit, port =>
    if port = current then .read (.afterData i hit) (service.start (i,.data))
    else .scan (i+1) current hit
  | .afterData i hit, data => .scan (i+1) data (hit || decide (data = target))

/-- The state holds the current wire and clock index, an accumulated
answer bit, and one live read of the source axis fields. It does not
store any visited wire list or rows of a transfer matrix. -/
def pathHandler {Q : Type} (service : Handler AxisRequest Q) (count target : ℕ) :
    Handler ℕ (PathReadState Q) where
  start source := .scan 0 source (decide (source = target))
  step
    | .scan i current hit =>
      if i < count then .continue (.read (.afterKind i current hit) (service.start (i,.x)))
      else .return hit.toNat
    | .read resume reader =>
      match service.step reader with
      | .return v => .continue (pathResume service target resume v)
      | .continue q => .continue (.read resume q)
      | .stuck => .stuck

private theorem resumed {Q : Type} (service : Handler AxisRequest Q) (count target : ℕ) (stage : PathResume)
    {q : Q} {v out : ℕ} (read : CallRuns service.step q v)
    (tail : CallRuns (pathHandler service count target).step (pathResume service target stage v) out) :
    CallRuns (pathHandler service count target).step (.read stage q) out := by
  induction read with
  | ret h => exact .more (by simp only [pathHandler,h]) tail
  | more h _ ih => exact .more (by simp only [pathHandler,h]) (ih tail)

private theorem sameFin {n : ℕ} (a b : Fin n) : decide (a.val = b.val) = decide (a = b) := by
  by_cases same : a = b
  · subst b
    simp
  · have ne : a.val ≠ b.val := fun h => same (Fin.ext h)
    simp [same,ne]

/-- The numeric reader computes the list path scan from exact source
scalar replies. No representation of the axes is added to its state. -/
theorem pathHandler_exact {n : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (exactRead : service.Realizes (axisAnswer us))
    (source target : Fin n) :
    CallRuns (pathHandler service us.length target.val).step
      ((pathHandler service us.length target.val).start source.val)
      (pathInfluence us source target).toNat := by
  let step := (pathHandler service us.length target.val).step
  have scan (suffix seen : List (Axis (Fin n))) (split : us = seen ++ suffix)
      (current : Fin n) (hit : Bool) :
      CallRuns step (.scan seen.length current.val hit)
        (suffix.foldl (pathStep target) (current,hit)).2.toNat := by
    induction suffix generalizing seen current hit with
    | nil =>
      apply CallRuns.ret
      simp only [step,pathHandler,List.foldl_nil,split,List.append_nil,lt_self_iff_false,ite_false]
    | cons a remaining ih =>
      have within : seen.length < us.length := by
        rw [split,List.length_append,List.length_cons]
        omega
      have atAxis : us[seen.length]? = some a := by
        rw [split,List.getElem?_append_right (by omega : seen.length ≤ seen.length),Nat.sub_self]
        rfl
      have now : us = (seen ++ [a]) ++ remaining := by
        simp only [List.append_assoc,List.singleton_append]
        exact split
      have finish (v : Fin n) (b : Bool) :
          CallRuns step (.scan (seen.length+1) v.val b)
            (remaining.foldl (pathStep target) (v,b)).2.toNat := by
        simpa only [List.length_append,List.length_singleton] using ih (seen ++ [a]) now v b
      have kind := exactRead (seen.length,.x) a.x.toNat (by simp only [axisAnswer,atAxis,Option.map_some])
      have port := exactRead (seen.length,.port) a.port.val (by simp only [axisAnswer,atAxis,Option.map_some])
      have data_ := exactRead (seen.length,.data) a.data.val (by simp only [axisAnswer,atAxis,Option.map_some])
      refine .more (by simp only [step,pathHandler,ite_eq_left within]) (resumed service _ _ (.afterKind seen.length current.val hit) kind ?_)
      cases hx : a.x
      · simpa only [pathResume,hx,Bool.toNat_false,zero_ne_one,ite_false,List.foldl_cons,pathStep,
          Bool.false_and,Bool.false_eq_true] using finish current hit
      · have askPort : pathResume service target.val (.afterKind seen.length current.val hit) true.toNat =
            .read (.afterPort seen.length current.val hit) (service.start (seen.length,.port)) := by
          simp [pathResume]
        rw [askPort]
        apply resumed service _ _ _ port
        by_cases same : current = a.port
        · have askData : pathResume service target.val (.afterPort seen.length current.val hit) a.port.val =
              .read (.afterData seen.length hit) (service.start (seen.length,.data)) := by
            simp [pathResume,same]
          rw [askData]
          apply resumed service _ _ _ data_
          have eq : decide (a.data.val = target.val) = decide (a.data = target) :=
            sameFin a.data target
          simpa only [pathResume,eq,List.foldl_cons,pathStep,hx,same,decide_true,Bool.true_and,ite_true]
            using finish a.data (hit || decide (a.data = target))
        · have separate : a.port.val ≠ current.val := fun e => same (Fin.ext e.symm)
          simpa only [pathResume,ite_eq_right separate,List.foldl_cons,pathStep,hx,Bool.true_and,
            decide_eq_false same,Bool.false_eq_true,ite_false] using finish current hit
  have eq : decide (source.val = target.val) = decide (source = target) :=
    sameFin source target
  simpa only [pathHandler,eq,pathInfluence,step,List.length_nil] using
    scan us [] (List.nil_append us).symm source (decide (source = target))

end DepthReduction.Uniform.ExitTransfer
