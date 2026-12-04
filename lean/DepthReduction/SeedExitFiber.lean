module

public import DepthReduction.SeedExitReadout

/-! # Independence of the observed seed transcript from the returned data -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial.ExitReadout
open Circuit Bank NativeBank
noncomputable section
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

private structure Same (l : Seed.Layer n) (j : ℕ) (a b : Wire n → Bool) : Prop where
  source (i : Coord n) : a (.source j i) = b (.source j i)
  write (i : Coord n) : a (.write j i) = b (.write j i)
  station (q : Fin n) (ht : l.rotation q ≠ .identity) (u s r : Bool) :
    a (.bell j q u s r) = b (.bell j q u s r)

private theorem Same.frameEq {l : Seed.Layer n} {j : ℕ} {a b} (h : Same l j a b) (i : Coord n) :
    eval (frame l j i) a = eval (frame l j i) b := by
  rcases i with ⟨q,ax⟩
  cases rot : l.rotation q
  · simp [frame,rot,eval_lit,h.write]
  all_goals
    have on : l.rotation q ≠ .identity := by simp [rot]
    cases ax <;> simp [frame,rot,seedFrame,eval_lit,eval_add,eval_select,eval_mul,h.write,h.station q on]

private theorem Same.labelEq {l : Seed.Layer n} {j : ℕ} {a b} (h : Same l j a b)
    {prev : Coord n → Poly (Wire n)} (past : ∀ i, eval (prev i) a = eval (prev i) b) :
    correctedLabel l j a prev = correctedLabel l j b prev := by
  funext i; simp [correctedLabel,h.source,past]

private theorem Same.stageEq {l : Circuit.Layer (Fin n)} {j : ℕ} {a b} (h : Same (ofPhysical l) j a b)
    {prev : Coord n → Poly (Wire n)} (past : ∀ i, eval (prev i) a = eval (prev i) b)
    (μ ν d : Word n) (ψ : Ket (Fin n)) :
    physicalStage l j prev μ ν d a ψ = physicalStage l j prev μ ν d b ψ := by
  have tensorEq (φ : Ket (Fin n)) : routeTensor (ofPhysical l) j a d φ = routeTensor (ofPhysical l) j b d φ := by
    funext o
    have each (q : Fin n) (η : Ket (Fin 2)) :
        routed (ofPhysical l) j q a η = routed (ofPhysical l) j q b η := by
      unfold routed
      cases rot : (ofPhysical l).rotation q
      · rfl
      all_goals
        have enabled : (ofPhysical l).rotation q ≠ .identity := by simp [rot]
        simp only [h.write,record,h.station q enabled]
    simp only [routeTensor,each]
  simp only [physicalStage,show incoming j a = incoming j b from funext h.write,h.labelEq past,tensorEq]

private theorem measured (r : Fresh n p.length → Bool) (x y : Word n) (j : Fin p.length) :
    Same (ofPhysical (p.get j)) j.val (values p (backWord p x r)) (values p (backWord p y r)) := by
  have readAt (t : Word n) (w : Wire n) (hw : clock w = some j.val) (atPort : Stage n)
      (eq : ∀ h : Valid p.length w, locate p.length w h = .inl (j,atPort)) :
      values p (backWord p t r) w = rawSlot p (backWord p t r) j atPort := by
    have hv : Valid p.length w := by simp [Valid,hw]
    simp only [values,dite_eq_left hv,eq,rawSlot]
  constructor
  · intro i
    rw [readAt _ _ rfl (sourceAt i) (fun _ => rfl),readAt _ _ rfl (sourceAt i) (fun _ => rfl)]
    exact fixed_none p r x y _ rfl
  · intro i
    rw [readAt _ _ rfl (writeAt i) (fun _ => rfl),readAt _ _ rfl (writeAt i) (fun _ => rfl)]
    exact fixed_none p r x y _ rfl
  · intro q enabled u s h
    rw [readAt _ _ rfl (bell q u s h) (fun _ => rfl),readAt _ _ rfl (bell q u s h) (fun _ => rfl)]
    exact bySlot p r x y j _ fun v => live_station_separate _ v q u s h enabled

private theorem priorEq {a b : Wire n → Bool}
    (st : ∀ j : Fin p.length, Same (ofPhysical (p.get j)) j.val a b) (j : ℕ) (i : Coord n) :
    eval (prior p j i) a = eval (prior p j i) b := by
  cases j with
  | zero => rfl
  | succ j =>
    by_cases hj : j < p.length
    · rw [prior,List.getElem?_eq_getElem hj]; exact (st ⟨j,hj⟩).frameEq i
    · simp [prior,List.getElem?_eq_none (by omega : p.length ≤ j),eval]

theorem final_prior : finalFrame 0 (fun _ => []) p = prior p p.length := by
  have go (ls : Program (Fin n)) (j : ℕ) (suffix : p.drop j = ls) (len : j+ls.length = p.length) :
      finalFrame j (prior p j) ls = prior p p.length := by
    induction ls generalizing j with
    | nil => simpa only [List.length_nil,Nat.add_zero,finalFrame] using congrArg (prior p) len
    | cons l ls ih =>
      have hj : j < p.length := by simp only [List.length_cons] at len; omega
      have head : p[j] = l := by
        have h := congrArg (fun xs : Program (Fin n) => xs[0]?) suffix
        simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem hj,List.getElem?_cons_zero,Option.some.injEq]
          using h
      have tail : p.drop (j+1) = ls := by simpa [←List.drop_one,List.drop_drop] using congrArg List.tail suffix
      have next : frame (ofPhysical l) j = prior p (j+1) := by simp [prior,List.getElem?_eq_getElem hj,head]
      rw [finalFrame,next,ih _ tail (by simp only [List.length_cons] at len; omega)]
  exact go p 0 rfl (Nat.zero_add _)

private theorem runEq {a b : Wire n → Bool}
    (st : ∀ j : Fin p.length, Same (ofPhysical (p.get j)) j.val a b)
    (μ ν d : ℕ → Word n) (ψ : Ket (Fin n)) :
    physicalRun 0 (fun _ => []) a μ ν d p ψ = physicalRun 0 (fun _ => []) b μ ν d p ψ := by
  have go (ls : Program (Fin n)) (j : ℕ) (suffix : p.drop j = ls) (len : j+ls.length = p.length)
      (φ : Ket (Fin n)) : physicalRun j (prior p j) a μ ν d ls φ = physicalRun j (prior p j) b μ ν d ls φ := by
    induction ls generalizing j φ with
    | nil => rfl
    | cons l ls ih =>
      have hj : j < p.length := by simp only [List.length_cons] at len; omega
      have head : p[j] = l := by
        have h := congrArg (fun xs : Program (Fin n) => xs[0]?) suffix
        simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem hj,List.getElem?_cons_zero,Option.some.injEq]
          using h
      have tail : p.drop (j+1) = ls := by simpa [←List.drop_one,List.drop_drop] using congrArg List.tail suffix
      have next : frame (ofPhysical l) j = prior p (j+1) := by simp [prior,List.getElem?_eq_getElem hj,head]
      have ok : Same (ofPhysical l) j a b := head ▸ st ⟨j,hj⟩
      rw [physicalRun,physicalRun,next,ok.stageEq (priorEq p st j),ih _ tail (by simp only [List.length_cons] at len; omega)]
  exact go p 0 rfl (Nat.zero_add _) ψ

theorem survivors_fixed (r : Fresh n p.length → Bool) (x y : Word n) :
    survivors p (backWord p x r) = survivors p (backWord p y r) := by
  classical
  let st := measured p r x y
  have sameTag (j : Fin p.length) : labelsAgree p (backWord p x r) j ↔ labelsAgree p (backWord p y r) j := by
    unfold labelsAgree
    rw [funext (st j).write]
    have eq : correctedLabel (ofPhysical p[j.val]) j (values p (backWord p x r)) (prior p j) =
        correctedLabel (ofPhysical p[j.val]) j (values p (backWord p y r)) (prior p j) := (st j).labelEq (priorEq p st j)
    rw [eq]
  have keep (i : Link p) : idleScalar p (backWord p x r) i = idleScalar p (backWord p y r) i := by
    unfold idleScalar; split
    · rfl
    · rename_i h
      simp only [fixed_idle_dummy p r x y,fixed_idle_rails p r x y i.1 i.2 (Classical.not_not.mp h)]
  have tags : (∀ j, labelsAgree p (backWord p x r) j) ↔ ∀ j, labelsAgree p (backWord p y r) j := forall_congr' sameTag
  have frame := funext (priorEq p st p.length)
  have condition : ((∀ j, labelsAgree p (backWord p x r) j) ∧ terminalBits p (backWord p x r) =
        fun i => eval (prior p p.length i) (values p (backWord p x r))) ↔
      ((∀ j, labelsAgree p (backWord p y r) j) ∧ terminalBits p (backWord p y r) =
        fun i => eval (prior p p.length i) (values p (backWord p y r))) := by
    rw [tags,frame,fixed_terminal,fixed_terminal]
  unfold survivors
  exact if_congr condition (by simp only [retainedScalar,fixed_label p r x y,keep]) rfl

theorem physical_fixed (r : Fresh n p.length → Bool) (x y : Word n) (ψ : Ket (Fin n)) :
    let f := fun w => physicalRun 0 (fun _ => []) (values p w) (μWord p w) (νWord p w) (dWord p w) p ψ
    f (backWord p x r) = f (backWord p y r) := by
  dsimp only
  simp only [μWord,νWord,dWord,fixed_mu p r x y,fixed_nu p r x y,funext (fixed_aux p r x y)]
  exact runEq p (measured p r x y) _ _ _ _

end
end DepthReduction.Seed.Native.Spatial.ExitReadout
