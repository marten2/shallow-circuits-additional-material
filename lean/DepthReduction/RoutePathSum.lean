module

public import DepthReduction.RightPairLoad
public import DepthReduction.AdaptiveEdges
public import DepthReduction.SlotSupport

/-! # Simultaneous path integral of the two-rail probe

Each stamp supplies both outgoing halves and the incoming halves of its
successor. Finite summation over all these physical bits agrees with the
ordered composition of the two single-rail transfer matrices.
-/

@[expose] public section
namespace DepthReduction.ProbeProgram.RoutePath
open Circuit NativeBank Seed.Native
open Slots (phase scale)
noncomputable section

abbrev Both (n : ℕ) := Word n × Word n
abbrev Trail (k n : ℕ) := Fin k → Both n × Both n

def first (a : Both n) (h : Trail k n) (i : Fin (k+1)) : Both n := Fin.cons (α := fun _ : Fin (k+1) => Both n) a (fun j => (h j).2) i

def node (l : List S) (M : S → Both n → Both n → Both n → ℂ) (E : Both n → ℂ)
    (a : Both n) (h : Trail l.length n) : ℂ :=
  (∏ i : Fin l.length, M (l.get i) (first a h i.castSucc) (h i).1 (h i).2) * E (first a h (Fin.last l.length))

private theorem peel (s : S) (l : List S) (M : S → Both n → Both n → Both n → ℂ) (E : Both n → ℂ)
    (a u b : Both n) (h : Trail l.length n) :
    node (s::l) M E a (Fin.cons (u,b) h) = M s a u b * node l M E b h := by
  have shift (i : Fin (l.length+1)) : first a (Fin.cons (u,b) h) i.succ = first b h i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  simp only [node,List.length_cons]
  rw [Fin.prod_univ_succ]
  simp only [List.get_cons_zero,Fin.cons_zero,Fin.cons_succ]
  rw [show Fin.last (l.length+1) = (Fin.last l.length).succ by rfl,shift,←mul_assoc]
  congr 2
  apply Finset.prod_congr rfl; intro i _
  rw [show i.succ.castSucc = i.castSucc.succ by rfl,shift]; rfl

def single (s : ProbeAmplitude.Hop (Fin n)) (a u b : Word n) :=
  Kernel.link u b * Kernel.matching s.matchRail a u * Kernel.readout (Native.word s.z) (Native.word s.x) a u

def station (H : Bool → S → ProbeAmplitude.Hop (Fin n)) (s : S) (a u b : Both n) :=
  single (H false s) a.1 u.1 b.1 * single (H true s) a.2 u.2 b.2

private theorem transfer (H : Bool → S → ProbeAmplitude.Hop (Fin n)) (s : S) (ψ φ : Ket (Fin n)) (b : Both n) :
    (∑ a : Both n, ∑ u : Both n, (ψ a.1 * φ a.2) * station H s a u b) =
      Kernel.step (H false s) ψ b.1 * Kernel.step (H true s) φ b.2 := by
  have split (f g : Word n → ℂ) : (∑ p : Both n, f p.1 * g p.2) = (∑ i, f i) * ∑ j, g j := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    exact (Finset.mul_sum Finset.univ g (f i)).symm
  calc
    _ = ∑ a : Both n, (ψ a.1 * ∑ u, single (H false s) a.1 u b.1) * (φ a.2 * ∑ u, single (H true s) a.2 u b.2) := by
      apply Finset.sum_congr rfl; intro a _
      rw [←Finset.mul_sum]
      change _ * (∑ u : Both n, single (H false s) a.1 u.1 b.1 * single (H true s) a.2 u.2 b.2) = _
      rw [split (fun u => single _ a.1 u b.1) (fun u => single _ a.2 u b.2)]; ring
    _ = _ := split (fun x => ψ x * ∑ u, single (H false s) x u b.1) (fun x => φ x * ∑ u, single (H true s) x u b.2)

theorem integral (l : List S) (H : Bool → S → ProbeAmplitude.Hop (Fin n)) (E : Both n → ℂ) (ψ φ : Ket (Fin n)) :
    (∑ a : Both n, (ψ a.1 * φ a.2) * ∑ h : Trail l.length n, node l (station H) E a h) =
      ∑ b : Both n, (Kernel.contract (l.map (H false)) ψ b.1 * Kernel.contract (l.map (H true)) φ b.2) * E b := by
  induction l generalizing ψ φ with
  | nil =>
    simp [node,first,Kernel.contract]
  | cons s l ih =>
    change _ = ∑ b : Both n, (Kernel.contract (l.map (H false)) (Kernel.step (H false s) ψ) b.1 *
      Kernel.contract (l.map (H true)) (Kernel.step (H true s) φ) b.2) * E b
    rw [← ih]
    let next (b : Both n) := ∑ h : Trail l.length n, node l (station H) E b h
    have slice (a : Both n) :
        (∑ h : Trail (s::l).length n, node (s::l) (station H) E a h) =
        ∑ b : Both n, ∑ u : Both n, station H s a u b * next b := by
      let e := Fin.consEquiv (fun _ : Fin (l.length+1) => Both n × Both n)
      refine ((e.sum_comp (fun h => node (s::l) (station H) E a h)).symm).trans ?_
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro u _
      change (∑ h, node (s::l) _ _ _ (Fin.cons (u,b) h)) = _
      rw [show next b = _ from rfl,Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => peel ..
    change _ = ∑ b, (_ * _) * next b
    simp only [slice,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [←transfer,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    change _ = _ * next b
    ring

def exitRow (p : Fin n) (r t : Fin n → ProbeAmplitude.Bit) (b : Both n) : ℂ :=
  phase (b.1 p && b.2 p) * ((scale^n * character b.1 (Native.word r)) *
    (scale^n * character b.2 (Native.word t)))

theorem exit_integral (p : Fin n) (r t : Fin n → ProbeAmplitude.Bit) (ψ φ : Ket (Fin n)) :
    (∑ b : Both n, (ψ b.1 * φ b.2) * exitRow p r t b) = Native.exitAmp p r t ψ φ := by
  have expansion : NativeBank.action (Native.exitBank p) (tensor ψ φ) =
      ∑ b : Both n, ((ψ b.1 * φ b.2) * phase (b.1 p && b.2 p)) • tensor (basis b.1) (basis b.2) := by
    funext y
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor,basis,
      NativeBank.action,Native.exitBank,Bank.eval]
    simp [mul_ite,Bool.and_comm,mul_comm]
  rw [Native.exitAmp,Native.exitProgram,run_append,NativeBank.compile_exact,logical_action]
  simp only [cleanInput,Sum.elim_inr,implies_true,ite_true]
  rw [expansion,←linearRun_apply,map_sum]
  simp only [Finset.sum_apply,map_smul,linearRun_apply,parallel_run,run_singleton,tensor,Pi.smul_apply,
    smul_eq_mul,hadamard_basis]
  apply Finset.sum_congr rfl; intro b _
  change (ψ b.1 * φ b.2) * exitRow _ _ _ _ = ((ψ b.1 * φ b.2) * phase _) *
      ((scale^n * character b.1 (Native.word r)) * (scale^n * character b.2 (Native.word t)))
  unfold exitRow; ring

theorem route_integral (r : Route α) (v : α → Bool) (w : Links.Port r.program.length → Bool) :
    let k := r.program.length
    let H := fun rail => physicalHop k v rail
    let E := exitRow (Fin.last k) (r.exitWord v false) (r.exitWord v true)
    (∑ a : Both (k+1), (basis (fun j => w (false,j)) a.1 * basis (fun j => w (true,j)) a.2) *
      ∑ h : Trail k (k+1), node r.program (station H) E a h) =
      RightReadout.routeColumn r v w := by
  intro k H E
  rw [integral,exit_integral]; rfl

end
end DepthReduction.ProbeProgram.RoutePath
