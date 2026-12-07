module

public import DepthReduction.Uniform.TerminalMergeExitPathRead
public import DepthReduction.Uniform.TerminalMergeExitMatrixRows

/-! # Source scalar queries for exit incidence

Direction and suffix selection translate one ordinal at a time into the
original axis order. The route stores one current wire and one live
request to the source tape reader.
-/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile

open Circuit ExitTransfer TransferExecutor

inductive ScanOrder where
  | forward
  | backward (cut : ℕ)

def ScanOrder.axes {W : Type} (order : ScanOrder) (us : List (Axis W)) :=
  match order with
  | .forward => us
  | .backward cut => (us.drop cut).reverse

def ScanOrder.count (order : ScanOrder) (count : ℕ) :=
  match order with
  | .forward => count
  | .backward cut => count-cut

def ScanOrder.ordinal (order : ScanOrder) (count cursor : ℕ) :=
  match order with
  | .forward => cursor
  | .backward _ => count-1-cursor

theorem ScanOrder.length_axes {W : Type} (order : ScanOrder) (us : List (Axis W)) :
    (order.axes us).length = order.count us.length := by
  cases order <;> simp [ScanOrder.axes,ScanOrder.count]

def viewHandler {Q : Type} (service : Handler AxisRequest Q) (count : ℕ) (order : ScanOrder) :
    Handler AxisRequest Q where
  start r := service.start (order.ordinal count r.1,r.2)
  step := service.step

theorem viewHandler_realizes {n : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (realizes : service.Realizes (axisAnswer us)) (order : ScanOrder) :
    (viewHandler service us.length order).Realizes (axisAnswer (order.axes us)) := by
  intro ⟨index,field⟩ value answer
  apply realizes
  suffices (order.axes us)[index]? = us[order.ordinal us.length index]? by
    simpa only [axisAnswer, this] using answer
  have within : index < (order.axes us).length := by
    by_contra outside
    have none_ := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt outside)
    simp [axisAnswer,none_] at answer
  cases order with
  | forward => rfl
  | backward cut =>
    have h : index < us.length-cut := by simpa [ScanOrder.axes] using within
    simp only [ScanOrder.axes,ScanOrder.ordinal]
    rw [List.getElem?_reverse (by simpa using h), List.getElem?_drop, List.length_drop]
    congr 1
    omega

def incidenceHandler {Q : Type} (service : Handler AxisRequest Q) (count : ℕ)
    (order : ScanOrder) (target : ℕ) :
    Handler ℕ (PathReadState Q) :=
  pathHandler (viewHandler service count order) (order.count count) target

theorem incidenceHandler_exact {n : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (realizes : service.Realizes (axisAnswer us))
    (order : ScanOrder) (source target : Fin n) :
    CallRuns (incidenceHandler service us.length order target.val).step
      ((incidenceHandler service us.length order target.val).start source.val)
      (pathInfluence (order.axes us) source target).toNat := by
  have h := pathHandler_exact _ (order.axes us)
    (viewHandler_realizes service us realizes order) source target
  simpa only [incidenceHandler,ScanOrder.length_axes] using h

/-- Both sides of the physical linear update use the same path machine.
The forward computational matrix is the pullback matrix of the inverse. -/
theorem incidence_backward {n : ℕ} (us : List (Axis (Fin n))) (level : Fin n → ℕ)
    (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port)
    (cut : ℕ) (source target : Fin n) :
    LinearNetwork.backward (linear (us.drop cut)) (wireBit source) target =
      pathInfluence ((ScanOrder.backward cut).axes us) source target := by
  let tail := us.drop cut
  have sub : tail.Sublist us := List.drop_sublist cut _
  have unique' : (tail.reverse.map Axis.port).Nodup := by
    rw [List.map_reverse,List.nodup_reverse]
    exact unique.sublist (sub.map _)
  rw [linear_backward]
  change (transfer tail (wireBit source)).1 target = pathInfluence tail.reverse source target
  have h := congrFun (transfer_reverse_bits tail.reverse (wireBit source)) target
  rw [List.reverse_reverse] at h
  rw [h]
  apply pathInfluence_exact level _ (unique'.sublist (xPorts_sublist _))
  intro a ha hx
  exact ranked a (sub.subset (List.mem_reverse.mp ha)) hx

theorem incidence_forward {n : ℕ} (us : List (Axis (Fin n))) (level : Fin n → ℕ)
    (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port)
    (source target : Fin n) :
    LinearNetwork.backward (linear us).symm (wireBit source) target =
      pathInfluence (ScanOrder.forward.axes us) source target := by
  rw [← linear_reverse,linear_backward,transfer_reverse_bits]
  exact pathInfluence_exact level _ (unique.sublist (xPorts_sublist _)) ranked source target

end DepthReduction.Uniform.ExitCompile
