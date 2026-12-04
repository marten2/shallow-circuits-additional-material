module

public import DepthReduction.SeedContractionChain
public import DepthReduction.SeedPlacedKernels

/-! # Spatial path expansion over the interstage live words

There is one independent incoming word per source clock. The next clock's
word fixes the preceding clock's live output, and the final output word
fixes the last clock. Empty sources have one empty history.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots

noncomputable def clockColumn (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Bank.Poly (Wire n))
    (μ ν d : Word n) (raw : Wire n → Bool) (u out : Word n) : ℂ :=
  support (ofPhysical l) j prev raw *
    ∑ y : Word n,
      (∏ q, routeContraction ((ofPhysical l).rotation q) (raw (.write j (q,.X)))
        (record j q raw false) (record j q raw true) (word2 (y q) false) (word2 (out q) (d q))) *
      (scale^n * character u ν *
        choiState [l] (Sum.elim (fun i => xor (u i) (μ i)) y))

private theorem bell_eliminate (μ ν u : Word n) (f : Word n → ℂ) :
    (∑ a : Word n, bellBra id μ ν u a * f a) =
      scale^n * character u ν * f (fun i => xor (u i) (μ i)) := by
  have test (b : Word n) : μ = (fun i => xor (u i) (b i)) ↔ (fun i => xor (u i) (μ i)) = b := by
    constructor <;> intro h <;> funext i <;> have e := congrFun h i <;>
      cases hi : u i <;> simpa [hi] using e
  simp only [bellBra,basis,id_eq,test,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem clock_expand (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Bank.Poly (Wire n))
    (μ ν d : Word n) (raw : Wire n → Bool) (ψ : Ket (Fin n)) (out : Word n) :
    stageContraction l j prev μ ν d raw ψ out =
      ∑ u, ψ u * clockColumn l j prev μ ν d raw u out := by
  unfold stageContraction clockColumn
  simp only [bell_eliminate,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro y _
  ring

def input {N : ℕ} (u : Fin N → Word n) (out : Word n) : Word n :=
  match N,u with
  | 0,_ => out
  | _+1,v => v 0

noncomputable def pathWeight (j : ℕ) (prev : Coord n → Bank.Poly (Wire n)) (raw : Wire n → Bool)
    (μ ν d : ℕ → Word n) :
    (ls : Program (Fin n)) → (Fin ls.length → Word n) → Word n → ℂ
  | [],_,_ => 1
  | l::ls,u,out =>
    let tail := fun i : Fin ls.length => u i.succ
    clockColumn l j prev (μ j) (ν j) (d j) raw (u 0) (input tail out) *
    pathWeight (j+1) (frame (ofPhysical l) j) raw μ ν d ls tail out

private def splitHistory (N : ℕ) :
    ((Fin (N+1)) → Word n) ≃ (Fin N → Word n) × Word n where
  toFun u := (fun i => u i.succ,u 0)
  invFun z := Fin.cons z.2 z.1
  left_inv u := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := rfl

theorem history_sum (ls : Program (Fin n)) (j : ℕ) (prev : Coord n → Bank.Poly (Wire n))
    (raw : Wire n → Bool) (μ ν d : ℕ → Word n) (ψ : Ket (Fin n)) (out : Word n) :
    physicalRun j prev raw μ ν d ls ψ out =
      ∑ u : Fin ls.length → Word n, ψ (input u out) * pathWeight j prev raw μ ν d ls u out := by
  rw [←contractClocks_eq]
  induction ls generalizing j prev ψ with
  | nil => simp [contractClocks,input,pathWeight]
  | cons l ls ih =>
    rw [contractClocks,ih]
    let e := splitHistory (n := n) ls.length
    let F := fun u : Fin (ls.length + 1) → Word n =>
      ψ (input u out) * pathWeight j prev raw μ ν d (l::ls) u out
    calc _ = ∑ t : (Fin ls.length → Word n) × Word n, F (e.symm t) := by
             rw [Fintype.sum_prod_type]
             apply Finset.sum_congr rfl; intro tail _
             rw [clock_expand,Finset.sum_mul]
             apply Finset.sum_congr rfl; intro a _
             change ψ a * _ * _ = ψ a * (_ * _)
             rw [mul_assoc]
             rfl
         _ = _ := Equiv.sum_comp e.symm F

/-- The sum is indexed by the precise ports of the actual native interstage
connections, with no extra intermediate computational word for the output. -/
theorem spatial_links (p : Program (Fin n)) (raw : Wire n → Bool) (μ ν d : ℕ → Word n)
    (ψ : Ket (Fin n)) (out : Word n) :
    physicalRun 0 (fun _ => []) raw μ ν d p ψ out =
      ∑ u : Link p → Bool, ψ (input (Function.curry u) out) *
        pathWeight 0 (fun _ => []) raw μ ν d p (Function.curry u) out := by
  rw [history_sum]
  exact (Equiv.sum_comp (Equiv.curry (Fin p.length) (Fin n) Bool) _).symm

end DepthReduction.Seed.Native.Spatial
