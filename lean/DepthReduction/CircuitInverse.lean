module

public import DepthReduction.Parallel

/-! # Native reversal of a fanout program

Reversing a clock layer needs at most four clocks in the positive gate alphabet.
Two S clocks correct each reversed S and three S clocks correct each reversed T.
All correction clocks reuse the original wires.
-/

@[expose] public section

namespace DepthReduction.Circuit.Inverse

variable {W : Type*} [DecidableEq W]

def corrector (last : Bool) : Gate W → Option (Gate W)
  | .S q => if last then none else some (.S q)
  | .T q => some (.S q)
  | _ => none

private theorem same_support {g h : Gate W} {b : Bool} (mem : h ∈ corrector b g) :
    h.support = g.support := by
  cases g <;> cases b <;> simp [corrector] at mem <;> subst h <;> rfl

def correctionLayer (l : Layer W) (b : Bool) : Layer W :=
  ⟨l.gates.filterMap (corrector b),l.disjoint.filterMap _ (fun _ _ d _ h₁ _ h₂ => by
    simpa only [same_support h₁,same_support h₂] using d)⟩

def reversed (l : Layer W) : Layer W :=
  ⟨l.gates.reverse,List.pairwise_reverse.mpr (l.disjoint.imp fun h => h.symm)⟩

def layer (l : Layer W) : Program W :=
  let r := reversed l
  [correctionLayer r false,correctionLayer r false,correctionLayer r true,r]

/-- Reverse the source clock order and invert each clock on its original wires. -/
def program : Program W → Program W
  | [] => []
  | l::p => program p ++ layer l

theorem depth_program (p : Program W) : depth (program p) = 4*depth p := by
  induction p with
  | nil => rfl
  | cons l p ih => change (program p ++ layer l).length = 4*(p.length+1)
                   rw [List.length_append]; change depth (program p)+4 = _; rw [ih]; rfl

private noncomputable def factor (b : Bool) (g : Gate W) (x : W → Bool) : ℂ :=
  match g with
  | .S q => if !b && x q then Complex.I else 1
  | .T q => if x q then Complex.I else 1
  | _ => 1

private noncomputable def weight (b : Bool) (gs : List (Gate W)) (x : W → Bool) : ℂ :=
  (gs.map fun g => factor b g x).prod

private theorem correction_sweep (b : Bool) (gs : List (Gate W)) (ψ : Ket W) (x : W → Bool) :
    sweep (gs.filterMap (corrector b)) ψ x = weight b gs x * ψ x := by
  induction gs generalizing ψ with
  | nil => simp [weight]
  | cons g gs ih =>
    cases g <;> cases b <;> simp [List.filterMap_cons,corrector,sweep_cons,ih,weight,factor,Gate.act,
      mul_comm,mul_left_comm,mul_assoc]

private theorem weight_congr (b : Bool) (gs : List (Gate W)) (x y : W → Bool)
    (h : ∀ g ∈ gs, ∀ i ∈ g.support, x i = y i) : weight b gs x = weight b gs y := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro g hg
  cases g with
  | S q | T q => simp [factor,h _ hg q (by simp [Gate.support])]
  | _ => rfl

private theorem pull_factor (g : Gate W) (c : Ket W)
    (stable : ∀ x y, (∀ j ∉ g.support, x j = y j) → c x = c y)
    (ψ : Ket W) (x : W → Bool) :
    g.act (fun z => c z * ψ z) x = c x * g.act ψ x := by
  cases g with
  | H q =>
    have h (b : Bool) : c (Function.update x q b) = c x := by
      apply stable; intro j hj
      exact Function.update_of_ne (by simpa [Gate.support] using hj) ..
    simp [Gate.act, Slots.H,h]; ring
  | S q | T q => simp [Gate.act,mul_left_comm]
  | fanout q ts qs =>
    change c (flipTargets q ts x) * _ = c x * _
    rw [stable (flipTargets q ts x) x (by
      intro j h; simp only [Gate.support,Finset.mem_insert,not_or] at h
      simp [flipTargets,h.2])]
    rfl
  | cnot q t ht =>
    change c (flipTargets q {t} x) * _ = c x * _
    rw [stable (flipTargets q {t} x) x (by
      intro j h; simp only [Gate.support,Finset.mem_insert,Finset.mem_singleton,not_or] at h
      simp [flipTargets,h.2])]
    rfl

private noncomputable def total (gs : List (Gate W)) (x : W → Bool) :=
  weight true gs x * (weight false gs x * weight false gs x)

private theorem undo_one (g : Gate W) (ψ : Ket W) :
    g.act (fun x => total [g] x * g.act ψ x) = ψ := by
  cases g with
  | H q =>
    funext x
    simpa [Gate.act,total,weight,factor,Slots.H,Function.update_idem] using
      congrFun (Slots.H_twice (fun b => ψ (Function.update x q b))) (x q)
  | S q =>
    funext x; cases h : x q <;> simp [total,weight,factor,Gate.act,h,←mul_assoc]
  | T q =>
    funext x; cases h : x q <;> simp [total,weight,factor,Gate.act,h]
    linear_combination (-(Complex.I) * ψ x) * root_sq - ψ x * Complex.I_sq
  | fanout q ts safe =>
    simpa [total,weight,factor,Gate.act] using fanout_self_inverse q ts safe ψ
  | cnot q t h =>
    funext x; simp [total,weight,factor,Gate.act,
      flipTargets_twice q {t} (show q ∉ ({t} : Finset W) by simpa using h) x]

private theorem undo_sweep (gs : List (Gate W)) (pairwise : gs.Pairwise (fun g h => Disjoint g.support h.support))
    (ψ : Ket W) : sweep gs (fun x => total gs x * sweep gs.reverse ψ x) = ψ := by
  induction gs generalizing ψ with
  | nil => simp [total,weight]
  | cons g gs ih =>
    obtain ⟨separate,tail⟩ := List.pairwise_cons.mp pairwise
    have stable (x y : W → Bool) (agree : ∀ j ∉ g.support, x j = y j) : total gs x = total gs y := by
      have h (b : Bool) : weight b gs x = weight b gs y := by
        apply weight_congr; intro a ha j hj
        exact agree j (fun hjg => Finset.disjoint_left.mp (separate a ha) hjg hj)
      simp only [total,h]
    have split (x : W → Bool) : total (g::gs) x = total gs x * total [g] x := by
      simp [total,weight]; ring
    simp only [List.reverse_cons,sweep_append,sweep_cons,sweep_nil,split,mul_assoc]
    have hp := funext (pull_factor g (total gs) stable
      (fun x => total [g] x * g.act (sweep gs.reverse ψ) x))
    rw [hp,undo_one,ih tail]

theorem cancel_layer (l : Layer W) (ψ : Ket W) : run (layer l) (sweep l.gates ψ) = ψ := by
  let gs := (reversed l).gates
  have corr (b : Bool) (φ : Ket W) := funext (correction_sweep b gs φ)
  have h := undo_sweep gs (reversed l).disjoint ψ
  change sweep gs (sweep (gs.filterMap (corrector true)) (sweep (gs.filterMap (corrector false))
    (sweep (gs.filterMap (corrector false)) (sweep l.gates ψ)))) = ψ
  rw [corr,corr,corr]
  simpa [gs,reversed,total,mul_assoc] using h

theorem cancel (p : Program W) (ψ : Ket W) : run (program p) (run p ψ) = ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih => rw [program,run_append,run_cons,ih,cancel_layer]

end DepthReduction.Circuit.Inverse
