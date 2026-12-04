module

public import DepthReduction.ProbeFamily
public import DepthReduction.SwapReadout

/-! # Loading all copies of the XX and ZZ eigenbits of a transposition

A Bell basis change exposes the two bits as native fanout controls. Restoring
the data basis after the fanouts keeps the Bell eigencomponents coherent.
-/

@[expose] public section
namespace DepthReduction.ProbeProgram.Load
open Circuit NativeBank Slots Teleportation

def bits (xx zz : Bool) : Bool → Bool := fun b => if b then zz else xx

noncomputable def bell (xx zz : Bool) : Ket Bool := fun x => bra zz xx (x false) (x true)

def enter : Program Bool := serial [.cnot false true (by decide),.H false]
def leave : Program Bool := serial [.H false,.cnot false true (by decide)]

private theorem word_eq (y : Bool → Bool) (xx zz : Bool) :
    y = bits xx zz ↔ y false = xx ∧ y true = zz := by
  constructor
  · rintro rfl; simp [bits]
  · rintro ⟨h,k⟩; funext i; cases i <;> assumption

theorem enter_exact (xx zz : Bool) : run enter (bell xx zz) = basis (bits xx zz) := by
  funext y
  rw [enter,run_serial,Seed.Native.bell_read]
  simp only [basis,word_eq,Fintype.sum_bool,bell]
  cases xx <;> cases zz <;> cases h : y false <;> cases g : y true <;>
    norm_num [bra,phase,Function.update_of_ne,h,g,←mul_assoc,scale_sq]

theorem leave_exact (xx zz : Bool) : run leave (basis (bits xx zz)) = bell xx zz := by
  funext y
  simp only [leave,run_serial,sweep_cons,sweep_nil,Gate.act,basis,word_eq,bell]
  cases xx <;> cases zz <;> cases h : y false <;> cases g : y true <;>
    simp [H,flipTargets,Function.update_of_ne,h,g,bra,phase]

variable {R : Type} [Fintype R] [DecidableEq R]
variable (src : R → Option Bool)

/-- A route can tap either eigenbit. A dummy port has no control. -/
noncomputable def circuit : Program (Bool ⊕ R) :=
  parallel enter ([] : Program R) ++ [Scatter.layer src] ++ parallel leave ([] : Program R)

def tapped (x : Bool → Bool) (q : R) := ((src q).map x).getD false

private theorem scatter_word (x : Bool → Bool) (φ : Ket R) :
    sweep (Scatter.layer src).gates (tensor (basis x) φ) =
      tensor (basis x) (fun t => φ fun q => xor (t q) (tapped src x q)) := by
  funext y
  rw [Scatter.layer_act]
  change basis x (y ∘ Sum.inl) * _ = basis x (y ∘ Sum.inl) * _
  by_cases h : y ∘ Sum.inl = x
  · subst x; rfl
  · simp [basis,h]

/-- Five native layers copy both eigenbits to arbitrarily many route
entrances. The other path bits can hold arbitrary states. -/
theorem eigen_exact (xx zz : Bool) (φ : Ket R) :
    run (circuit src) (tensor (bell xx zz) φ) =
      tensor (bell xx zz) (fun t => φ fun q => xor (t q) (tapped src (bits xx zz) q)) := by
  rw [circuit,run_append,run_append,parallel_run,run_nil,enter_exact,
    run_singleton,scatter_word,parallel_run,run_nil,leave_exact]

theorem circuit_depth : depth (circuit src) = 5 := rfl

private theorem expansion (ψ : Ket Bool) : ψ = ∑ xx, ∑ zz,
    SwapReadout.encode (fun i j => ψ (bits i j)) xx zz • bell xx zz := by
  funext y
  have h := congrFun (congrFun (SwapReadout.decode_encode (fun i j => ψ (bits i j))) (y false)) (y true)
  have hy : bits (y false) (y true) = y := by funext b; cases b <;> rfl
  rw [hy] at h
  simpa only [SwapReadout.decode,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bell,mul_comm] using h.symm

/-- Coherent loading on arbitrary input data and arbitrary initial port
states, including superpositions of Bell eigenvalues. -/
theorem coherent (ψ : Ket Bool) (φ : Ket R) :
    run (circuit src) (tensor ψ φ) = ∑ xx, ∑ zz,
      SwapReadout.encode (fun i j => ψ (bits i j)) xx zz •
        tensor (bell xx zz) (fun t => φ fun q => xor (t q) (tapped src (bits xx zz) q)) := by
  have e : tensor ψ φ = ∑ xx, ∑ zz,
      SwapReadout.encode (fun i j => ψ (bits i j)) xx zz • tensor (bell xx zz) φ := by
    funext y
    change ψ _ * φ _ = _
    conv_lhs => lhs; rw [expansion ψ]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor,Finset.sum_mul,mul_assoc]
  rw [←linearRun_apply,e,map_sum]
  simp only [map_sum,map_smul,linearRun_apply,eigen_exact]

/-- The two ports at path zero on every predicate read the corresponding
Bell eigenbits. All other paths remain dummy inputs. -/
def entrance {ι : Type} {k : ι → ℕ} (j : ι) (p : Links.Port (k j)) := if p.2.val = 0 then some p.1 else none

theorem entrance_tapped {ι : Type} (k : ι → ℕ) (xx zz : Bool) (j : ι) (p : Links.Port (k j)) :
    tapped (fun q : (i : ι) × Links.Port (k i) => entrance (k := k) q.1 q.2) (bits xx zz) ⟨j,p⟩ =
      Links.live (bits xx zz) p := by
  by_cases e : p.2.val = 0
  · have f : p.2 = 0 := Fin.ext e
    simp [tapped,entrance,Links.live,f]
  · have f : p.2 ≠ 0 := fun h => e (congrArg Fin.val h)
    simp [tapped,entrance,Links.live,e,f]

end DepthReduction.ProbeProgram.Load
