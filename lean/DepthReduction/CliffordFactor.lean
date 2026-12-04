module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Tactic

/-! # Choosing the initial Hadamard layer of a Clifford factorization

A Clifford's X-output rows form a full-rank isotropic block [A B].
Independently exchanging its two columns on a wire is precisely the action
of precomposing the tableau with H on that wire. At a singular left block,
an annihilating row exhibits a swap that strictly enlarges its image.
-/

@[expose] public section

namespace DepthReduction.CliffordFactor
open Matrix

abbrev K := ZMod 2
abbrev Block (ι : Type*) := Matrix ι ι K

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def chooseCols (A B : Block ι) (mask : ι → Bool) : Block ι :=
  fun i j => if mask j then B i j else A i j

def Isotropic (A B : Block ι) := A * Bᵀ + B * Aᵀ = 0

def FullRows (A B : Block ι) := ∀ v : ι → K, v ᵥ* A = 0 → v ᵥ* B = 0 → v = 0

omit [DecidableEq ι] in
private theorem isotropic_swap {A B : Block ι} (h : Isotropic A B) (m : ι → Bool) :
    Isotropic (chooseCols A B m) (chooseCols B A m) := by
  ext i j
  have eq := congrFun (congrFun h i) j
  change (∑ k, _ * _) + (∑ k, _ * _) = (0:K) at eq ⊢
  rw [← Finset.sum_add_distrib] at eq ⊢
  apply Eq.trans _ eq
  apply Finset.sum_congr rfl
  intro k _
  cases hk : m k <;> simp [chooseCols,hk,add_comm]

omit [DecidableEq ι] in
private theorem full_swap {A B : Block ι} (h : FullRows A B) (m : ι → Bool) :
    FullRows (chooseCols A B m) (chooseCols B A m) := by
  intro v h₁ h₂
  apply h <;> funext j <;> have p := congrFun h₁ j <;> have q := congrFun h₂ j <;>
    cases hj : m j <;> simp [vecMul,dotProduct,chooseCols,hj] at * <;> assumption

noncomputable def image (A : Block ι) : Finset (ι → K) := Finset.univ.image A.mulVec

private theorem improve (A B : Block ι) (iso : Isotropic A B) (full : FullRows A B)
    (singular : A.det = 0) : ∃ i, image A ⊂ image (chooseCols A B (fun j => decide (j=i))) := by
  obtain ⟨v,hv,ha⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr singular
  let w := v ᵥ* B
  have hw : w ≠ 0 := fun h => hv (full v ha h)
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hi' : w i = 1 := (show ∀ a : K, a ≠ 0 → a = 1 by decide) _ hi
  have symm : A * Bᵀ = B * Aᵀ := by
    ext a b
    exact (show ∀ c d : K, c+d=0 → c=d by decide) _ _ (congrFun (congrFun iso a) b)
  have ker : A *ᵥ w = 0 := by rw [show w = v ᵥ* B by rfl,mulVec_vecMul,symm,← mulVec_vecMul,ha,mulVec_zero]
  let P := chooseCols A B (fun j => decide (j=i))
  have same (x : ι → K) (hx : x i = 0) : P *ᵥ x = A *ᵥ x := by
    funext j
    apply Finset.sum_congr rfl
    intro k _
    by_cases e : k = i
    · subst k; simp [hx]
    · simp [P,chooseCols,e]
  have incl : image A ⊆ image P := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    let z := x + (x i) • w
    have zi : z i = 0 := by
      simp [z,hi',show ∀ a : K, a+a=0 by decide]
    refine Finset.mem_image.mpr ⟨z,Finset.mem_univ _,?_⟩
    rw [same z zi,show z=x+(x i) • w by rfl,mulVec_add,mulVec_smul,ker,smul_zero,add_zero]
  have new := mulVec_single_one P i
  let t := P *ᵥ Pi.single i 1
  have belongs : t ∈ image P := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have outside : t ∉ image A := by
    intro hm
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hm
    have zero : v ⬝ᵥ t = 0 := by rw [← hx,dotProduct_mulVec,ha,zero_dotProduct]
    have wt : v ⬝ᵥ t = w i := by simp [t,new,P,chooseCols,w,vecMul,dotProduct]
    exact hi (wt.symm.trans zero)
  exact ⟨i,Finset.ssubset_iff_subset_ne.mpr ⟨incl,fun e => outside (e ▸ belongs)⟩⟩

/-- A layer of local Hadamards exposes an invertible X-to-X block. This
includes zero wires. The search maximizes image size over all wire masks. -/
theorem exists_hadamard_mask (A B : Block ι) (iso : Isotropic A B) (full : FullRows A B) :
    ∃ mask : ι → Bool, (chooseCols A B mask).det ≠ 0 := by
  classical
  obtain ⟨m,_,maximal⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → Bool))
    (fun m => (image (chooseCols A B m)).card) Finset.univ_nonempty
  refine ⟨m,fun singular => ?_⟩
  obtain ⟨i,better⟩ := improve _ _ (isotropic_swap iso m) (full_swap full m) singular
  let m' := Function.update m i (!m i)
  have update : chooseCols (chooseCols A B m) (chooseCols B A m) (fun j => decide (j=i)) =
      chooseCols A B m' := by
    ext a b
    by_cases hb : b=i
    · subst b; cases hi : m i <;> simp [m',chooseCols,hi]
    · simp [m',chooseCols,hb,Function.update_of_ne]
  rw [update] at better
  exact (Nat.not_lt_of_ge (maximal m' (Finset.mem_univ _))) (Finset.card_lt_card better)

abbrev Tableau (ι : Type*) := Matrix (ι ⊕ ι) (ι ⊕ ι) K

def selected (m : ι → Bool) (b : Bool) : Block ι :=
  diagonal (fun i => if m i = b then 1 else 0)

def hadamard (m : ι → Bool) : Tableau ι :=
  fromBlocks (selected m false) (selected m true) (selected m true) (selected m false)

theorem apply_hadamard (A B C D : Block ι) (m : ι → Bool) :
    fromBlocks A B C D * hadamard m = fromBlocks
      (chooseCols A B m) (chooseCols B A m) (chooseCols C D m) (chooseCols D C m) := by
  rw [hadamard,fromBlocks_multiply,fromBlocks_inj]
  repeat' apply And.intro
  all_goals ext i j; cases hb : m j <;> simp [selected,mul_diagonal,hb,chooseCols]

theorem hadamard_twice (m : ι → Bool) : hadamard m * hadamard m = 1 := by
  change fromBlocks (selected m false) (selected m true) (selected m true) (selected m false) * hadamard m = 1
  rw [apply_hadamard,← fromBlocks_one,fromBlocks_inj]
  repeat' apply And.intro
  all_goals ext i j; cases hb : m j <;> by_cases hij : i=j <;>
    simp [selected,chooseCols,hb,hij,Matrix.one_apply]

theorem hadamard_symplectic (m : ι → Bool) : hadamard m ∈ symplecticGroup ι K := by
  rw [hadamard,SymplecticGroup.fromBlocks_mem_iff]
  simp only [selected,diagonal_transpose,diagonal_mul_diagonal]
  repeat' apply And.intro
  all_goals ext i j; cases hb : m j <;> by_cases hij : i=j <;>
    simp [hb,hij,Matrix.one_apply,show (-1:K)=1 by decide]

private theorem row_blocks (A B C D : Block ι) (h : fromBlocks A B C D ∈ symplecticGroup ι K) :
    A * Bᵀ = B * Aᵀ ∧ A * Dᵀ - B * Cᵀ = 1 := by
  have ht := SymplecticGroup.transpose_mem h
  rw [fromBlocks_transpose,SymplecticGroup.fromBlocks_mem_iff] at ht
  simpa using And.intro ht.1 ht.2.2

private theorem block_hypotheses (A B C D : Block ι) (h : fromBlocks A B C D ∈ symplecticGroup ι K) :
    Isotropic A B ∧ FullRows A B := by
  obtain ⟨symm,detId⟩ := row_blocks A B C D h
  constructor
  · unfold Isotropic
    rw [symm]
    ext i j
    exact (show ∀ a : K, a+a=0 by decide) _
  · intro v hA hB
    calc
      v = v ᵥ* (1 : Block ι) := by simp
      _ = v ᵥ* (A * Dᵀ - B * Cᵀ) := by rw [detId]
      _ = 0 := by simp [vecMul_sub,← vecMul_vecMul,hA,hB]

def lower (S : Block ι) : Tableau ι := fromBlocks 1 0 S 1
def upper (S : Block ι) : Tableau ι := fromBlocks 1 S 0 1
noncomputable def linear (G : Block ι) : Tableau ι := fromBlocks G 0 0 Gᵀ⁻¹

private theorem regular_factor (A B C D : Block ι) (h : fromBlocks A B C D ∈ symplecticGroup ι K)
    (inv : A.det ≠ 0) : ∃ L U : Block ι, L.IsSymm ∧ U.IsSymm ∧
      fromBlocks A B C D = lower L * linear A * upper U := by
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr inv
  have hat : IsUnit Aᵀ.det := by simpa using ha
  obtain ⟨ac,_,ad⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
  have ab := (row_blocks A B C D h).1
  have moveL : Aᵀ * (C * A⁻¹) = Cᵀ := by rw [← Matrix.mul_assoc,ac,mul_nonsing_inv_cancel_right _ _ ha]
  have moveU : A * Bᵀ * Aᵀ⁻¹ = B := by rw [ab,mul_nonsing_inv_cancel_right _ _ hat]
  have ls : (C * A⁻¹).IsSymm := by
    change (C*A⁻¹)ᵀ = C*A⁻¹
    rw [transpose_mul,transpose_nonsing_inv,← moveL,nonsing_inv_mul_cancel_left _ _ hat]
  have us : (A⁻¹ * B).IsSymm := by
    change (A⁻¹ * B)ᵀ = A⁻¹*B
    rw [transpose_mul,transpose_nonsing_inv]
    conv_rhs => rw [← moveU,Matrix.mul_assoc,nonsing_inv_mul_cancel_left _ _ ha]
  have bottom : D = C*(A⁻¹*B) + Aᵀ⁻¹ := by
    have rewriteD := sub_eq_iff_eq_add.mp ad
    have eq : Aᵀ * (C*(A⁻¹*B) + Aᵀ⁻¹) = Aᵀ * D := by
      rw [mul_add,← Matrix.mul_assoc C,← Matrix.mul_assoc,moveL,
        mul_nonsing_inv _ hat, rewriteD,add_comm]
    have eq' := congrArg (fun X => Aᵀ⁻¹ * X) eq
    simpa only [nonsing_inv_mul_cancel_left _ _ hat] using eq'.symm
  refine ⟨_,_,ls,us,?_⟩
  simp [lower,linear,upper,fromBlocks_multiply,mul_nonsing_inv_cancel_left _ _ ha,
    nonsing_inv_mul_cancel_right _ _ ha,bottom]

/-- Symmetric lower and upper shears, an invertible binary map and a single
layer of selected Hadamards factor every binary symplectic tableau. -/
theorem decompose (T : Tableau ι) (h : T ∈ symplecticGroup ι K) :
    ∃ (mask : ι → Bool) (G L U : Block ι), G.det ≠ 0 ∧ L.IsSymm ∧ U.IsSymm ∧
      T = lower L * linear G * upper U * hadamard mask := by
  let A := T.toBlocks₁₁
  let B := T.toBlocks₁₂
  let C := T.toBlocks₂₁
  let D := T.toBlocks₂₂
  have ht : fromBlocks A B C D = T := fromBlocks_toBlocks _
  obtain ⟨iso,full⟩ := block_hypotheses A B C D (ht ▸ h)
  obtain ⟨m,inv⟩ := exists_hadamard_mask A B iso full
  have hm := (symplecticGroup ι K).mul_mem h (hadamard_symplectic m)
  rw [← ht,apply_hadamard] at hm
  obtain ⟨L,U,ls,us,eq⟩ := regular_factor _ _ _ _ hm inv
  refine ⟨m,_,L,U,inv,ls,us,?_⟩
  rw [← eq,← apply_hadamard,ht,Matrix.mul_assoc,hadamard_twice,mul_one]

end DepthReduction.CliffordFactor
