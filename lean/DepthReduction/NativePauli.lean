module

public import DepthReduction.PauliRigidity
public import DepthReduction.NativeNorm

/-! # Parallel native Pauli masks on a finite register -/

@[expose] public section
namespace DepthReduction.Circuit.NativePauli
open NativeBank PauliRigidity

inductive Kind | H | S

def Kind.gate (k : Kind) (q : Fin n) : Gate (Fin n) := match k with
  | .H => .H q
  | .S => .S q

noncomputable def Kind.single (k : Kind) (f : Bool → ℂ) : Bool → ℂ := match k with
  | .H => Slots.H f
  | .S => fun v => (if v then Complex.I else 1) * f v

def gates (k : Kind) (a : Bits n) : Layer (Fin n) :=
  ⟨((List.finRange n).filter a).map k.gate,by
    apply List.Pairwise.map _ _ ((List.nodup_finRange n).filter a)
    intro i j h; cases k <;> simpa [Kind.gate,Gate.support] using h⟩

def program (a b : Bits n) : Program (Fin n) :=
  [gates .H a,gates .S a,gates .S a,gates .H a,gates .S b,gates .S b]

theorem depth_program (a b : Bits n) : depth (program a b) = 6 := rfl

noncomputable def product (f : Fin n → Bool → ℂ) : Ket (Fin n) :=
  fun x => ∏ i, f i (x i)

private theorem gate_product (k : Kind) (q : Fin n) (f : Fin n → Bool → ℂ) :
    (k.gate q).act (product f) = product (Function.update f q (k.single (f q))) := by
  funext x
  let rest := ∏ j ∈ Finset.univ.erase q, f j (x j)
  have rhs : product (Function.update f q (k.single (f q))) x = k.single (f q) (x q) * rest := by
    rw [product,← Finset.mul_prod_erase _ _ (Finset.mem_univ q),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have atBit (v : Bool) : product f (Function.update x q v) = f q v * rest := by
    rw [product,← Finset.mul_prod_erase _ _ (Finset.mem_univ q),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [rhs]
  cases k with
  | H => simp [Kind.gate,Gate.act,Slots.H,atBit,Kind.single]; ring
  | S =>
    change _ * product f x = (_ * f q (x q)) * _
    have e := atBit (x q)
    rw [Function.update_eq_self] at e
    rw [e,mul_assoc]

theorem sweep_product (k : Kind) (qs : List (Fin n)) (h : qs.Nodup) (f : Fin n → Bool → ℂ) :
    sweep (qs.map k.gate) (product f) =
      product (fun i => if i ∈ qs then k.single (f i) else f i) := by
  induction qs generalizing f with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,sweep_cons,gate_product,ih h.of_cons]
    apply congrArg product
    funext i
    by_cases eq : i = q
    · subst i; simp [(List.nodup_cons.mp h).1]
    · simp [eq,Function.update_of_ne]

theorem layer_product (k : Kind) (a : Bits n) (f : Fin n → Bool → ℂ) :
    sweep (gates k a).gates (product f) =
      product (fun i => if a i then k.single (f i) else f i) := by
  simpa [gates] using sweep_product k ((List.finRange n).filter a) ((List.nodup_finRange n).filter a) f

private theorem z_single (f : Bool → ℂ) (v : Bool) :
    Kind.S.single (Kind.S.single f) v = Slots.phase v * f v := by
  cases v <;> simp [Kind.single,Slots.phase,← mul_assoc]

private theorem x_single (f : Bool → ℂ) (v : Bool) :
    Kind.H.single (Kind.S.single (Kind.S.single (Kind.H.single f))) v = f (!v) := by
  have eq := xGate_act () (fun x : Unit → Bool => f (x ())) (fun _ => v)
  simpa [xGate,zGate,sweep_cons,Gate.act,Kind.single,Slots.H,Function.update_idem] using eq

private theorem on_product (a b : Bits n) (f : Fin n → Bool → ℂ) :
    run (program a b) (product f) = pauli a b (product f) := by
  simp only [program,run_cons,run_nil,layer_product]
  funext x
  simp only [product,pauli,weight,← Finset.prod_mul_distrib,shift]
  apply Finset.prod_congr rfl
  intro i _
  cases ha : a i <;> cases hb : b i <;> simp [z_single,x_single,Slots.phase]

def localBasis (b v : Bool) : ℂ := if v = b then 1 else 0

theorem basis_product (x : Bits n) : basis x = product (fun i => localBasis (x i)) := by
  funext y
  by_cases eq : y = x
  · simp [eq,basis,product,localBasis]
  · obtain ⟨j,hj⟩ : ∃ i, y i ≠ x i := by simpa [funext_iff] using eq
    rw [basis,ite_eq_right eq,product]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [localBasis,hj])).symm

theorem exact_action (a b : Bits n) (ψ : Ket (Fin n)) : run (program a b) ψ = pauli a b ψ := by
  have basis_action (x : Bits n) : run (program a b) (basis x) = pauli a b (basis x) := by
    rw [basis_product,on_product]
  have expansion : ψ = ∑ x, ψ x • basis x := by
    classical funext y; simp [basis,Finset.sum_apply,mul_ite]
  change run _ ψ = pauliLinear a b ψ
  rw [← linearRun_apply,expansion,map_sum,map_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [map_smul,map_smul,linearRun_apply,basis_action]; rfl

theorem mass_pauli (a b : Bits n) (ψ : Ket (Fin n)) : mass (pauli a b ψ) = mass ψ := by
  rw [← exact_action,mass_run]

end DepthReduction.Circuit.NativePauli
