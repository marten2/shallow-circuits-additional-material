module

public import DepthReduction.Reversible

/-! # Exact constant-depth synthesis of arbitrary CNOT and fanout networks

Propagate the binary linear equivalence of the source once. Both it and its
inverse have canonical degree-one tables with at most n² sites. Compiling
these two tables gives a clean native circuit independently of source depth.
-/

@[expose] public section

namespace DepthReduction.Circuit.LinearNetwork

open Bank CoherentWrite

variable {A : Type*} [DecidableEq A] [Fintype A]
abbrev K := ZMod 2
abbrev Space (A : Type*) := A → K
abbrev Map (A : Type*) := Space A ≃ₗ[K] Space A

def encode (x : Bits A) : Space A := fun i => if x i then 1 else 0

omit [DecidableEq A] [Fintype A] in
theorem encode_inj : Function.Injective (encode (A := A)) := by
  intro x y e; funext i
  have h := congrFun e i
  cases hx : x i <;> cases hy : y i <;> simp [encode,hx,hy] at *

private theorem bit_add (x y : Bool) :
    (if xor x y then 1 else 0 : K) = (if x then 1 else 0) + (if y then 1 else 0) := by decide +revert

def shear (c : A) (s : Finset A) (x : Space A) : Space A := fun j =>
  if j ∈ s then x j + x c else x j

def shearMap (c : A) (s : Finset A) (hc : c ∉ s) : Map A where
  toFun := shear c s
  invFun := shear c s
  left_inv x := by
    funext j; by_cases hj : j ∈ s <;> simp [shear,hj,hc,add_assoc,show ∀ x : K, x+x=0 by decide]
  right_inv x := by
    funext j; by_cases hj : j ∈ s <;> simp [shear,hj,hc,add_assoc,show ∀ x : K, x+x=0 by decide]
  map_add' x y := by funext j; by_cases h : j ∈ s <;> simp [shear,h]; ring
  map_smul' t x := by funext j; by_cases h : j ∈ s <;> simp [shear,h,mul_add]

def eligible : Gate A → Prop
  | .cnot .. | .fanout .. => True
  | _ => False

def gateMap : Gate A → Map A
  | .cnot c t h => shearMap c {t} (by simpa using h)
  | .fanout c s hc => shearMap c s hc
  | _ => LinearEquiv.refl _ _

def layerMap : List (Gate A) → Map A
  | [] => LinearEquiv.refl _ _
  | g::gs => (layerMap gs).trans (gateMap g)

def transfer : Program A → Map A
  | [] => LinearEquiv.refl _ _
  | l::p => (transfer p).trans (layerMap l.gates)

noncomputable def rows (F : Map A) (j : A) : Poly A :=
  ((Finset.univ.filter (fun i => F (Pi.single i 1) j = 1)).toList.map fun i => [i])

theorem rows_degree (F : Map A) (j : A) : degreeLE (rows F j) 1 := by
  intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl

theorem rows_length (F : Map A) (j : A) : (rows F j).length ≤ Fintype.card A := by
  simp only [rows,List.length_map,Finset.length_toList]
  exact Finset.card_le_univ _

omit [DecidableEq A] [Fintype A] in
private theorem linear_eval (is : List A) (x : Bits A) :
    (if eval (is.map fun i => [i]) x then 1 else 0 : K) = (is.map (encode x)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (if xor ([i].all x) (eval _ x) then 1 else 0 : K) = encode x i + (is.map (encode x)).sum
    rw [bit_add,ih]; simp [encode]

theorem rows_correct (F : Map A) (x : Bits A) : encode (values (rows F) x) = F (encode x) := by
  funext j
  rw [show encode (values (rows F) x) j = _ from linear_eval _ x,Finset.sum_map_toList,Finset.sum_filter]
  have expand : encode x = ∑ i : A, (encode x i) • Pi.single i (1:K) := by
    rw [← Finset.univ_sum_single (encode x)]
    apply Finset.sum_congr rfl
    intro i _
    funext a; by_cases h : a = i <;> simp [Pi.single_apply,h]
  conv_rhs => rw [expand,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change (if F (Pi.single i 1) j = 1 then encode x i else 0) = encode x i * F (Pi.single i 1) j
  have cases01 (a : K) : a = 0 ∨ a = 1 := by decide +revert
  rcases cases01 (F (Pi.single i 1) j) with h|h <;> simp [h]

def backward (F : Map A) : Bits A → Bits A := fun x i => decide (F (encode x) i = 1)

omit [DecidableEq A] [Fintype A] in
theorem encode_backward (F : Map A) (x : Bits A) : encode (backward F x) = F (encode x) := by
  funext i
  have h (a : K) : (if a = 1 then 1 else 0) = a := by decide +revert
  simpa [encode,backward] using h (F (encode x) i)

omit [DecidableEq A] [Fintype A] in
theorem backward_trans (F G : Map A) (x : Bits A) :
    backward (F.trans G) x = backward G (backward F x) := by
  apply encode_inj; simp only [encode_backward,LinearEquiv.trans_apply]

omit [Fintype A] in
private theorem binary_shear (c : A) (s : Finset A) (hc : c ∉ s) (x : Bits A) :
    backward (shearMap c s hc) x = flipTargets c s x := by
  apply encode_inj; rw [encode_backward]; funext j
  change shear c s (encode x) j = _
  by_cases h : j ∈ s
  · simpa only [shear,encode,flipTargets,ite_eq_left h] using (bit_add (x j) (x c)).symm
  · simp [shear,encode,flipTargets,h]

omit [Fintype A] in
theorem gate_act (g : Gate A) (h : eligible g) (ψ : Ket A) (x : Bits A) :
    g.act ψ x = ψ (backward (gateMap g) x) := by
  cases g with
  | H | S | T => exact False.elim h
  | cnot c q ne => exact congrArg ψ (binary_shear c {q} (by simpa using ne) x).symm
  | fanout c qs hc => exact congrArg ψ (binary_shear c qs hc x).symm

omit [Fintype A] in
private theorem sweep_act (gs : List (Gate A)) (hg : ∀ g ∈ gs, eligible g) (ψ : Ket A) (x : Bits A) :
    sweep gs ψ x = ψ (backward (layerMap gs) x) := by
  induction gs generalizing ψ with
  | nil => change ψ x = ψ _; apply congrArg ψ; apply encode_inj; rw [encode_backward]; rfl
  | cons g gs ih =>
    rw [sweep_cons,ih (fun a ha => hg a (List.mem_cons_of_mem _ ha)),gate_act _ (hg g (by simp)),
      layerMap,backward_trans]

omit [Fintype A] in
theorem source_action (p : Program A) (hp : ∀ l ∈ p, ∀ g ∈ l.gates, eligible g) (ψ : Ket A) :
    run p ψ = ψ ∘ backward (transfer p) := by
  induction p generalizing ψ with
  | nil => funext x; change ψ x = ψ _; congr 1; apply encode_inj; rw [encode_backward]; rfl
  | cons l p ih =>
    funext x
    rw [run_cons,ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))]
    simp only [Function.comp_apply,transfer,backward_trans,sweep_act l.gates (hp l (by simp))]

theorem work_width (G : Map A) : Fintype.card (Reversible.Scratch (rows G)) ≤ 5*(Fintype.card A)^2 := by
  have h := (CoherentWrite.resources (rows G) 1 (rows_degree G)).2
  have bound (xs : List A) : (xs.map (fun j => (rows G j).length)).sum ≤ xs.length*Fintype.card A := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      simpa [Nat.add_mul,Nat.add_comm] using Nat.add_le_add (rows_length G j) ih
  have hh := bound (controls (B := A))
  simp only [controls,Finset.length_toList,Finset.card_univ] at hh
  exact h.trans (by rw [pow_two,mul_comm 5]; exact Nat.mul_le_mul_right _ hh)

noncomputable def compile (F : Map A) := Reversible.compile (rows F.symm) (rows F)

theorem exact_action (F : Map A) (ψ : Ket A) :
    run (compile F) (cleanInput ψ) = cleanInput (ψ ∘ backward F) := by
  have fg : Function.LeftInverse (values (rows F)) (values (rows F.symm)) := by
    intro x; apply encode_inj; simp [rows_correct]
  have gf : Function.RightInverse (values (rows F)) (values (rows F.symm)) := by
    intro x; apply encode_inj; simp [rows_correct]
  rw [compile,Reversible.exact_action _ _ fg gf]
  congr 2; funext x; apply encode_inj; rw [encode_backward,rows_correct]

theorem compile_depth (F : Map A) : depth (compile F) ≤ 17 :=
  Reversible.depth_linear _ _ (rows_degree _) (rows_degree _)

/-- The width includes both logical and private wires. -/
theorem depth_reduction (p : Program A) (hp : ∀ l ∈ p, ∀ g ∈ l.gates, eligible g) :
    let F := transfer p
    Clean (compile F) (run p) ∧ depth (compile F) ≤ 17 ∧
      Fintype.card (A ⊕ Reversible.Work (rows F.symm) (rows F)) ≤
        2*Fintype.card A + 10*(Fintype.card A)^2 := by
  let F := transfer p
  refine ⟨⟨1,norm_one,fun ψ => ?_⟩,compile_depth _,?_⟩
  · rw [one_smul,source_action p hp,exact_action]
  · simp only [Reversible.Work,Fintype.card_sum]
    have h₁ := work_width F.symm
    have h₂ := work_width F
    change Fintype.card A + (Fintype.card A + (_ + _)) ≤ _
    dsimp only [F] at h₁ h₂
    omega

end DepthReduction.Circuit.LinearNetwork
