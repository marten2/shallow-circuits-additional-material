module

public import DepthReduction.Uniform.TerminalMergeExitEdgeRead

/-! # Enumerate phase incidences by source ordinals

The controller scans the rectangle of axis occurrences and ordered pairs of
physical wire numbers. It retains a candidate ordinal and either a running
count or an unfilled endpoint rank. No incidence list is retained.
-/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile

open ExitTransfer TransferExecutor

abbrev Candidate (count n : ℕ) := Fin count × (Fin n × Fin n)

def candidateEquiv (count n : ℕ) : Candidate count n ≃ Fin (count*(n*n)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def candidateAt (n r : ℕ) : ℕ × (ℕ × ℕ) :=
  (r/(n*n), (r%(n*n)/n, r%(n*n)%n))

theorem candidateAt_exact {count n : ℕ} (r : Fin (count*(n*n))) :
    candidateAt n r.val =
      let c := (candidateEquiv count n).symm r
      (c.1.val,c.2.1.val,c.2.2.val) := rfl

def candidates (count n : ℕ) : List (Candidate count n) :=
  List.ofFn (candidateEquiv count n).symm

def edgeList {n : ℕ} (us : List (Axis (Fin n))) : List (Fin n × Fin n) :=
  ((candidates us.length n).filter (fun c => edgeBit us c.1 c.2.1 c.2.2)).map Prod.snd

theorem candidates_perm (count n : ℕ) :
    (candidates count n).Perm ((List.finRange count).product ((List.finRange n).product (List.finRange n))) := by
  have nd : (candidates count n).Nodup := by
    rw [candidates,List.ofFn_eq_map]
    exact (List.nodup_finRange _).map (candidateEquiv count n).symm.injective
  apply (List.perm_ext_iff_of_nodup nd
    ((List.nodup_finRange _).product ((List.nodup_finRange _).product (List.nodup_finRange _)))).mpr
  intro p
  constructor
  · intro _
    exact List.mem_product.mpr ⟨List.mem_finRange _,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩
  · intro _
    apply List.mem_ofFn.mpr
    exact ⟨candidateEquiv count n p,(candidateEquiv count n).symm_apply_apply p⟩

theorem edgeList_perm {n : ℕ} (us : List (Axis (Fin n))) (level : Fin n → ℕ)
    (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port) :
    (edgeList us).Perm (edges us) := by
  let pairs := List.finRange n
  let admit := fun c : Candidate us.length n => edgeBit us c.1 c.2.1 c.2.2
  have scanned := ((candidates_perm us.length n).filter admit).map Prod.snd
  refine scanned.trans ?_
  rw [edges_eq_reverseIndex]
  have prod : (List.finRange us.length).product (pairs.product pairs) =
      (List.finRange us.length).flatMap (fun i => (pairs.product pairs).map (Prod.mk i)) := rfl
  rw [prod, List.filter_flatMap,List.map_flatMap]
  let block := fun a => List.map Prod.snd (List.filter admit (List.map (Prod.mk a) (pairs.product pairs)))
  refine ((List.reverse_perm (List.finRange us.length)).symm.flatMap (f := block) (g := block)
    (fun a _ => List.Perm.refl (block a))).trans ?_
  refine List.Perm.flatMap_left _ (fun i _ => ?_)
  unfold block
  rw [List.filter_map,List.map_map,show Prod.snd ∘ Prod.mk i = id from rfl,List.map_id]
  change ((pairs.product pairs).filter (fun ij => edgeBit us i ij.1 ij.2)).Perm _
  apply axisEdgesScan_perm pairs (List.nodup_finRange _) (fun _ => List.mem_finRange _)
  intro source target
  exact (incidence_backward us level unique ranked _ source target).symm

theorem edgeList_bit {n : ℕ} (us : List (Axis (Fin n))) (level : Fin n → ℕ)
    (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port)
    (y : Fin n → Bool) : PreparationGraph.bit (edgeList us) y = (ExitTransfer.transfer us y).2 :=
  (graphBit_perm (edgeList_perm us level unique ranked) y).trans (edges_bit us y)

theorem edgeList_width {n : ℕ} (us : List (Axis (Fin n))) :
    (edgeList us).length ≤ us.length * n^2 := by
  simpa [edgeList,candidates,pow_two] using (List.length_filter_le
    (p := fun c : Candidate us.length n => edgeBit us c.1 c.2.1 c.2.2) (candidates us.length n))

inductive EdgeRequest where
  | count
  | endpoint (left : Bool) (rank : ℕ)

def edgeAnswer {n : ℕ} (us : List (Axis (Fin n))) : EdgeRequest → Option ℕ
  | .count => some (edgeList us).length
  | .endpoint left rank => (edgeList us)[rank]?.map (fun p => if left then p.1.val else p.2.val)

inductive EdgeTally where
  | count (soFar : ℕ)
  | find (left : Bool) (remaining : ℕ)

inductive EdgeScanState (Q : Type) where
  | scan (ordinal : ℕ) (tally : EdgeTally)
  | checking (ordinal : ℕ) (tally : EdgeTally) (reader : EdgeState Q)

def edgeScanHandler {Q : Type} (service : Handler AxisRequest Q) (count n : ℕ) :
    Handler EdgeRequest (EdgeScanState Q) where
  start
    | .count => .scan 0 (.count 0)
    | .endpoint left r => .scan 0 (.find left r)
  step
    | .scan r tally =>
      if r < count*(n*n) then
        let c := candidateAt n r
        .continue (.checking r tally ((edgeHandler service count c.1 c.2.1 c.2.2).start ()))
      else match tally with
      | .count x => .return x
      | .find .. => .stuck
    | .checking r tally reader =>
      let c := candidateAt n r
      match (edgeHandler service count c.1 c.2.1 c.2.2).step reader with
      | .continue next => .continue (.checking r tally next)
      | .stuck => .stuck
      | .return b =>
        if b = 1 then
          match tally with
          | .count x => .continue (.scan (r+1) (.count (x+1)))
          | .find left 0 => .return (if left then c.2.1 else c.2.2)
          | .find left (k+1) => .continue (.scan (r+1) (.find left k))
        else .continue (.scan (r+1) tally)

private theorem checkedEdge {Q : Type} (service : Handler AxisRequest Q) (count n ordinal : ℕ)
    (tally : EdgeTally) {q : EdgeState Q} {v out : ℕ}
    (calls : let c := candidateAt n ordinal
      CallRuns (edgeHandler service count c.1 c.2.1 c.2.2).step q v)
    (tail : let c := candidateAt n ordinal
      match (if v = 1 then
        match tally with
        | .count x => Call.continue (EdgeScanState.scan (ordinal+1) (.count (x+1)))
        | .find left 0 => Call.return (if left then c.2.1 else c.2.2)
        | .find left (k+1) => Call.continue (.scan (ordinal+1) (.find left k))
        else Call.continue (.scan (ordinal+1) tally)) with
      | .continue next => CallRuns (edgeScanHandler service count n).step next out
      | .return value => value = out
      | .stuck => False) :
    CallRuns (edgeScanHandler service count n).step (.checking ordinal tally q) out := by
  dsimp only at calls tail
  induction calls with
  | @ret q v h =>
    by_cases active : v = 1
    · simp only [active,ite_true] at tail
      cases tally with
      | count x => exact .more (by simp only [edgeScanHandler,h,active,ite_true]) tail
      | find b k =>
        cases k with
        | zero => exact .ret (by simp only [edgeScanHandler,h,active,ite_true,tail])
        | succ k => exact .more (by simp only [edgeScanHandler,h,active,ite_true]) tail
    · exact .more (r := .scan (ordinal+1) tally) (by simp only [edgeScanHandler,h,active,ite_false])
        (by simpa only [active,ite_false] using tail)
  | more h _ ih => exact .more (by simp only [edgeScanHandler,h]) (ih tail)

theorem edgeScanHandler_realizes {n : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (exactRead : service.Realizes (axisAnswer us)) :
    (edgeScanHandler service us.length n).Realizes (edgeAnswer us) := by
  let size := us.length*(n*n)
  let accept := fun c : Candidate us.length n => edgeBit us c.1 c.2.1 c.2.2
  let input := candidates us.length n
  let tail := fun r => ((input.drop r).filter accept).map Prod.snd
  let H := edgeScanHandler service us.length n
  have len : input.length = size := by simp [input,candidates,size]
  have head (r : Fin size) :
      tail r.val = if accept ((candidateEquiv us.length n).symm r) then
        ((candidateEquiv us.length n).symm r).2 :: tail (r.val+1)
      else tail (r.val+1) := by
    have h : r.val < input.length := len.symm ▸ r.isLt
    have cell : input[r.val] = (candidateEquiv us.length n).symm r := by
      simp only [input,candidates,List.getElem_ofFn]
      rfl
    rw [show tail r.val = ((input.drop r.val).filter accept).map Prod.snd from rfl,
      List.drop_eq_getElem_cons h,List.filter_cons,cell]
    split <;> rfl
  let reply : ℕ → EdgeTally → Option ℕ := fun r t =>
    match t with
    | .count v => some (v+(tail r).length)
    | .find left k => (tail r)[k]?.map (fun p => if left then p.1.val else p.2.val)
  have scan (remaining : ℕ) (r : ℕ) (t : EdgeTally) (out : ℕ) (sum : r+remaining = size)
      (ok : reply r t = some out) :
      CallRuns H.step (.scan r t) out := by
    induction remaining generalizing r t with
    | succ remaining ih =>
      have inRange : r < size := by omega
      let idx : Fin size := ⟨r,inRange⟩
      let c := (candidateEquiv us.length n).symm idx
      have cEq : candidateAt n r = (c.1.val,c.2.1.val,c.2.2.val) :=
        candidateAt_exact idx
      have edge := edgeHandler_exact service us exactRead c.1 c.2.1 c.2.2
      have localRun : let u := candidateAt n r
          CallRuns (edgeHandler service us.length u.1 u.2.1 u.2.2).step
            ((edgeHandler service us.length u.1 u.2.1 u.2.2).start ()) (accept c).toNat := by
        dsimp only [accept]
        rw [cEq]
        exact edge
      refine .more (by simp only [H,edgeScanHandler,show r < us.length*(n*n) from inRange,ite_true])
        (checkedEdge service us.length n r t localRun ?_)
      have next := head idx
      change tail r = (if accept c then c.2 :: tail (r+1) else tail (r+1)) at next
      have rest : r+1+remaining = size := by omega
      cases h : accept c
      · simp only [Bool.toNat_false,zero_ne_one,ite_false]
        apply ih (r+1) t rest
        simp only [reply] at ok ⊢
        simp only [h, Bool.false_eq_true,ite_false] at next
        cases t <;> simpa only [next] using ok
      · simp only [Bool.toNat_true,ite_true]
        simp only [h,ite_true] at next
        cases t with
        | count seen =>
          apply ih (r+1) (.count (seen+1)) rest
          simp only [reply,next,List.length_cons,Option.some.injEq] at ok ⊢
          omega
        | find left remaining =>
          cases remaining with
          | zero =>
            simpa only [reply,next,List.getElem?_cons_zero,Option.map_some,Option.some.injEq,cEq] using ok
          | succ k =>
            apply ih (r+1) (.find left k) rest
            simpa only [reply,next,List.getElem?_cons_succ] using ok
    | zero =>
      have inRange : ¬ r < size := by omega
      have htail : tail r = [] := by
        rw [show tail r = ((input.drop r).filter accept).map Prod.snd from rfl,
          List.drop_eq_nil_of_le (by rw [len]; omega)]
        rfl
      cases t with
      | count x =>
        have equal : x = out := by simpa [reply,htail] using ok
        exact .ret (by simp only [H,edgeScanHandler,show ¬r < us.length*(n*n) from inRange,ite_false,equal])
      | find _ _ => simp [reply,htail] at ok
  intro request value eq
  cases request with
  | count =>
    have facts : reply 0 (.count 0) = some value := by simpa [reply,tail,input,edgeList,edgeAnswer] using eq
    exact scan size 0 (.count 0) value (Nat.zero_add _) facts
  | endpoint left k =>
    have facts : reply 0 (.find left k) = some value := by simpa [reply,tail,input,edgeList,edgeAnswer] using eq
    exact scan size 0 (.find left k) value (Nat.zero_add _) facts

end DepthReduction.Uniform.ExitCompile
