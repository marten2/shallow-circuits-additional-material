module

public import DepthReduction.NativeChoi

/-! # Normalized native branch of the two-rail seed route

Each station is a two-wire Choi preparation and Bell connection. The
explicit finite register, the intermediate signed S and both pairs of raw
measurement records agree with the route used in the seed transcript.
-/

@[expose] public section

namespace DepthReduction.Seed.Native
open Teleportation Circuit NativeBank

def word2 (top bottom : Bool) : Word 2 := ![top,bottom]

def matching2 (swap : Bool) (q : Fin 2) : Fin 2 := if swap then 1-q else q

/-- Read a native two-rail station at any one of its sixteen possible
ordered Bell records. The two unmeasured output bits remain quantum. -/
noncomputable def stationRead (swap : Bool) (r : Record) (ψ : Ket (Fin 2)) : Ket (Fin 2) := fun out =>
  run (teleportMatched (matching2 swap) []) (tripleInput ψ)
    (Sum.elim (Sum.elim (word2 r.a₀ r.a₁) (word2 r.b₀ r.b₁)) out)

/-- Coefficient of a basis branch, including its accumulated eighth-root phase. -/
noncomputable def railState (s : Rails) : Ket (Fin 2) := rootPhase s.exp • basis (word2 s.top s.bottom)

private theorem station_smul (swap : Bool) (r : Record) (a : ℂ) (ψ : Ket (Fin 2)) :
    stationRead swap r (a • ψ) = a • stationRead swap r ψ := by
  funext out
  simp only [stationRead,teleport_matched_exact,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,run_nil]
  apply Finset.sum_congr rfl; intro x _; ring

theorem station_exact (swap : Bool) (r : Record) (s : Rails) :
    stationRead swap r (railState s) = Slots.scale^4 • railState (station swap r s) := by
  rw [railState,station_smul]
  funext out
  simp only [stationRead,teleport_matched_exact,Pi.smul_apply,smul_eq_mul,run_nil]
  let w := word2 s.top s.bottom
  have delta (x : Word 2) : basis w x = if x = w then 1 else 0 := by
    classical by_cases h : x = w <;> simp [basis,h]
  change rootPhase s.exp * (Slots.scale^4 * ∑ x : Word 2,
    basis w x * character x (word2 r.a₀ r.a₁) *
      basis (fun i => xor (x (matching2 swap i)) (word2 r.b₀ r.b₁ i)) out) = _
  simp only [delta,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have output : (fun i => xor (w (matching2 swap i)) (word2 r.b₀ r.b₁ i)) =
      word2 (station swap r s).top (station swap r s).bottom := by
    funext i; fin_cases i <;> cases swap <;> simp [w,word2,matching2,station,Bool.xor_comm]
  have phase : character w (word2 r.a₀ r.a₁) =
      Slots.phase (r.a₀ && s.top) * Slots.phase (r.a₁ && s.bottom) := by
    simp [character,Fin.prod_univ_two,w,word2,Bool.and_comm]
  rw [output,phase]
  simp only [railState,station,Pi.smul_apply,smul_eq_mul,root_add,root_sign]
  ring

/-- S to the opposite sign of the T, applied only on rail one. -/
def middle : Rotation → List (Gate (Fin 2))
  | .T => [.S 1,.S 1,.S 1]
  | .invT => [.S 1]
  | .identity => []

private theorem phased_basis (x : Word n) (w : Word n → ℂ) :
    (fun y => w y * basis x y) = w x • basis x := by
  funext y; by_cases h : y=x <;> simp [h,basis]

private theorem middle_kernel (r : Rotation) (ψ : Ket (Fin 2)) (out : Word 2) :
    sweep (middle r) ψ out = rootPhase (-(2 * angle r * bit (out 1))) * ψ out := by
  have inv : eighthRoot^6 = -Complex.I := by rw [show 6=4+2 by decide,pow_add,root_sq,root_four]; ring
  cases r <;> cases h : out 1 <;>
    simp [middle,sweep_cons,Gate.act,h,rootPhase,angle,bit,inv,root_sq,←mul_assoc]

private theorem middle_state (r : Rotation) (s : Rails) : sweep (middle r) (railState s) =
    railState {s with exp := s.exp - 2 * angle r * bit s.bottom} := by
  rw [railState,←linearSweep_apply,map_smul,linearSweep_apply]
  have e := phased_basis (word2 s.top s.bottom) (fun y => rootPhase (-(2*angle r*bit (y 1))))
  simp_rw [← fun ψ => funext (middle_kernel r ψ)] at e
  rw [e,smul_smul]
  simp only [railState,BitVec.sub_eq_add_neg,root_add]
  rfl

/-- The two selected native Bell branches with the middle Clifford and the
input rotation. Its two records are fixed as bras. -/
noncomputable def routed (l : Layer n) (j : ℕ) (q : Fin n) (raw : Wire n → Bool) (ψ : Ket (Fin 2)) :=
  let x := raw (.write j (q,.X))
  match l.rotation q with
  | .identity => ψ
  | r => stationRead x (record j q raw true)
      (sweep (middle r) (stationRead x (record j q raw false) (sweep (rotation r 0) ψ)))

theorem routed_basis (l : Layer n) (j : ℕ) (q : Fin n) (raw : Wire n → Bool) (b : Bool) :
    routed l j q raw (basis (word2 b false)) =
      (if l.rotation q = .identity then 1 else Slots.scale^8) • railState (route l j q raw b) := by
  let spin := l.rotation q
  have phase : sweep (rotation spin (0:Fin 2)) (basis (word2 b false)) =
      railState ⟨b,false,angle spin * bit b⟩ := by
    rw [funext (rotation_run spin _ _),phased_basis]
    rfl
  have runSpin (r : Rotation) (s : Rails) (x : Bool) (f t : Record) :
      stationRead x t (sweep (middle r) (stationRead x f (railState s))) =
        Slots.scale^8 • railState (station x t {station x f s with
          exp := (station x f s).exp - 2 * angle r * bit (station x f s).bottom}) := by
    rw [station_exact,←linearSweep_apply,map_smul,linearSweep_apply,middle_state,
      station_smul,station_exact,smul_smul,←pow_add]
  unfold routed
  cases eq : l.rotation q with
  | identity => simp [route,eq,railState,rootPhase]
  | T | invT =>
    simp only [spin,eq] at phase
    simp only [route,eq,phase,runSpin,reduceCtorEq,ite_false]

end DepthReduction.Seed.Native
