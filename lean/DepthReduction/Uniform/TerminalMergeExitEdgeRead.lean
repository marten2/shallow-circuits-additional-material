module

public import DepthReduction.Uniform.TerminalMergeExitIncidenceRead

/-! # Phase incidence with two one-port queries

Each diagonal correction admits a pair of source wires precisely when they
reach its two operands through the later binary corrections. The first path
call is released before starting the second. Diagonal pairs are retained.
-/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile

open Circuit ExitTransfer TransferExecutor

inductive EdgeControl where
  | kind
  | first
  | second

inductive EdgeState (Q : Type) where
  | axis (which : EdgeControl) (reader : Q)
  | path (second : Bool) (target : ℕ) (reader : PathReadState Q)
  | done (bit : Bool)

/-- Check one candidate from a specified axis occurrence. The stored
target belongs to the single currently active path call. -/
def edgeHandler {Q : Type} (service : Handler AxisRequest Q) (count index i j : ℕ) :
    Handler Unit (EdgeState Q) where
  start _ := .axis .kind (service.start (index,.x))
  step
    | .done b => .return b.toNat
    | .axis stage reader =>
      match service.step reader with
      | .stuck => .stuck
      | .continue next => .continue (.axis stage next)
      | .return v =>
        match stage with
        | .kind =>
          if v = 0 then .continue (.axis .first (service.start (index,.port)))
          else .continue (.done false)
        | .first =>
          .continue (.path false v ((incidenceHandler service count (.backward (index+1)) v).start i))
        | .second =>
          .continue (.path true v ((incidenceHandler service count (.backward (index+1)) v).start j))
    | .path second target reader =>
      match (incidenceHandler service count (.backward (index+1)) target).step reader with
      | .stuck => .stuck
      | .continue next => .continue (.path second target next)
      | .return v =>
        if second then .continue (.done (v = 1))
        else if v = 1 then .continue (.axis .second (service.start (index,.data)))
        else .continue (.done false)

private theorem edgeAxisCall {Q : Type} (service : Handler AxisRequest Q) (count index i j : ℕ)
    (mode : EdgeControl) {q : Q} {v out : ℕ} (runs : CallRuns service.step q v)
    (tail : CallRuns (edgeHandler service count index i j).step
      (match mode with
       | .kind => if v = 0 then .axis .first (service.start (index,.port)) else .done false
       | .first => .path false v ((incidenceHandler service count (.backward (index+1)) v).start i)
       | .second => .path true v ((incidenceHandler service count (.backward (index+1)) v).start j)) out) :
    CallRuns (edgeHandler service count index i j).step (.axis mode q) out := by
  induction runs with
  | ret h =>
    apply CallRuns.more _ tail
    cases mode <;> simp only [edgeHandler,h] <;> split <;> rfl
  | more h _ ih => exact .more (by simp only [edgeHandler,h]) (ih tail)

private theorem edgePathCall {Q : Type} (service : Handler AxisRequest Q) (count index i j : ℕ)
    (second : Bool) (target : ℕ) {q : PathReadState Q} {v out : ℕ}
    (runs : CallRuns (incidenceHandler service count (.backward (index+1)) target).step q v)
    (tail : CallRuns (edgeHandler service count index i j).step
      (if second then .done (v = 1)
       else if v = 1 then .axis .second (service.start (index,.data)) else .done false) out) :
    CallRuns (edgeHandler service count index i j).step (.path second target q) out := by
  induction runs with
  | ret h =>
    apply CallRuns.more _ tail
    simp only [edgeHandler,h]
    split <;> try rfl
    split <;> rfl
  | more h _ ih => exact .more (by simp only [edgeHandler,h]) (ih tail)

def edgeBit {n : ℕ} (us : List (Axis (Fin n))) (idx : Fin us.length) (i j : Fin n) : Bool :=
  axisEdgeAdmitted us[idx.val] (pathInfluence ((ScanOrder.backward (idx.val+1)).axes us)) i j

theorem edgeHandler_exact {n : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (realizes : service.Realizes (axisAnswer us))
    (index : Fin us.length) (i j : Fin n) :
    CallRuns (edgeHandler service us.length index.val i.val j.val).step
      ((edgeHandler service us.length index.val i.val j.val).start ()) (edgeBit us index i j).toNat := by
  let a := us[index.val]
  let order := ScanOrder.backward (index.val+1)
  have readKind := realizes (index.val,.x) a.x.toNat
    (by simp [axisAnswer,a])
  have readPort := realizes (index.val,.port) a.port.val
    (by simp [axisAnswer,a])
  have readData := realizes (index.val,.data) a.data.val
    (by simp [axisAnswer,a])
  have left := incidenceHandler_exact service us realizes order i a.port
  have right := incidenceHandler_exact service us realizes order j a.data
  change CallRuns _ (EdgeState.axis .kind (service.start (index.val,.x))) _
  refine edgeAxisCall service _ _ _ _ .kind readKind ?_
  cases hx : a.x
  · have bit : edgeBit us index i j = (pathInfluence (order.axes us) i a.port &&
        pathInfluence (order.axes us) j a.data) := by
      change axisEdgeAdmitted a (pathInfluence (order.axes us)) i j = _
      simp only [axisEdgeAdmitted,hx,Bool.not_false,Bool.true_and]
    rw [bit]
    simp only [hx,Bool.toNat_false,ite_true]
    refine edgeAxisCall service _ _ _ _ .first readPort ?_
    refine edgePathCall service _ _ _ _ false _ left ?_
    cases hi : pathInfluence (order.axes us) i a.port
    · simp only [hi,Bool.toNat_false,zero_ne_one,ite_false,Bool.false_and]
      exact .ret rfl
    · simp only [hi,Bool.toNat_true,ite_true,ite_false,Bool.true_and]
      refine edgeAxisCall service _ _ _ _ .second readData ?_
      refine edgePathCall service _ _ _ _ true _ right ?_
      cases pathInfluence (order.axes us) j a.data <;> exact .ret rfl
  · have bit : edgeBit us index i j = false := by
      change axisEdgeAdmitted a (pathInfluence (order.axes us)) i j = false
      simp only [axisEdgeAdmitted,hx,Bool.not_true,Bool.false_and]
    simp only [hx,Bool.toNat_true,one_ne_zero,ite_false,bit]
    exact .ret rfl

theorem edgeBit_exact {n : ℕ} (us : List (Axis (Fin n))) (level : Fin n → ℕ)
    (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port)
    (index : Fin us.length) (i j : Fin n) :
    edgeBit us index i j = true ↔
      (i,j) ∈ axisEdges us[index.val] (linear (us.drop (index.val+1))) := by
  rw [axisEdges_mem,rowSupport_mem_backward,rowSupport_mem_backward,
    incidence_backward us level unique ranked,incidence_backward us level unique ranked]
  simp [edgeBit,axisEdgeAdmitted,Bool.and_eq_true,and_assoc]

end DepthReduction.Uniform.ExitCompile
