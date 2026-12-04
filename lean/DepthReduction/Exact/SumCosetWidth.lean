module

public import DepthReduction.Exact.SumCosetRecursion

/-! # Width at the binary-word scale -/

@[expose] public section

namespace DepthReduction.Exact.SumCosetPrep

open Circuit NativeBank Manuscript.Assembly

private theorem shifted_square_pow (n : ℕ) : (n+2)^2 ≤ 8*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      rw [pow_succ 2 (n+1)]
      have step : (n+1+1+2)^2 ≤ 2*(n+1+2)^2 := by ring_nf; omega
      exact step.trans (by omega)

private theorem clog_square (m : ℕ) (hm : 0 < m) :
    (Nat.clog 2 m + 1)^2 ≤ 8*m := by
  let n := m.log2
  have pm : m ≤ 2^(n+1) := by
    simpa only [n,Nat.log2_eq_log_two,Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have cap : Nat.clog 2 m ≤ n + 1 := Nat.clog_le_of_le_pow pm
  have below : 2^n ≤ m := Nat.log2_self_le (Nat.ne_of_gt hm)
  exact (Nat.pow_le_pow_left (by omega : Nat.clog 2 m + 1 ≤ n+2) _).trans
    ((shifted_square_pow n).trans (Nat.mul_le_mul_left 8 below))

private theorem two_pow_succ (k : ℕ) : k+2 ≤ 2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ 2 (k+1)]; omega

private theorem sub_budget (k : ℕ) : Subtraction.widthBudget k + 1 ≤ 256 * (k+2)^3 := by
  unfold Subtraction.widthBudget SubtractionWrite.scratchWidth
  ring_nf
  omega

private theorem sub_depth (k : ℕ) :
    Subtraction.depthBound k + 1 ≤ 2000 * (Nat.clog 2 (k+2) + 1) := by
  have m : k+2 ≤ 2^(Nat.clog 2 (k+2)) := Nat.le_pow_clog (by decide) _
  have bound : 4*k + SubtractionWrite.scratchWidth k ≤ 256*(k+2)^3 := by
    have w := sub_budget k
    unfold Subtraction.widthBudget at w
    omega
  have log : Nat.clog 2 (4*k+SubtractionWrite.scratchWidth k) ≤ 8 + 3*Nat.clog 2 (k+2) := by
    apply Nat.clog_le_of_le_pow
    refine bound.trans ?_
    rw [pow_add, Nat.mul_comm 3, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m _)
  unfold Subtraction.depthBound SubtractionWrite.writeDepth
  omega

/-- The separately compiled subtraction costs polynomial width in the
modulus of the pivot, even though its ordinary depth grows. -/
theorem subtract_width_at_scale :
    ∃ G : ℕ, ∀ k,
      ordinaryPolynomial (Subtraction.widthBudget k) (Subtraction.depthBound k) *
        2 ^ (ordinaryExponent * (Subtraction.depthBound k + 1)^2) ≤ (2^(k+1))^G := by
  refine ⟨Nat.clog 2 widthConstant + 8*(11+12) + ordinaryExponent*(2000^2*16),fun k => ?_⟩
  let d := Subtraction.depthBound k
  let x := Subtraction.widthBudget k
  let r := k+1
  have hr : 1 ≤ r := by omega
  have pm : k+2 ≤ 2^r := two_pow_succ k
  have pow_r (a : ℕ) : 2^a ≤ (2^r)^a := by
    apply Nat.pow_le_pow_left
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have bound_x : x+1 ≤ (2^r)^11 := by
    apply (sub_budget k).trans
    calc
      _ ≤ ((2^r)^8) * (2^r)^3 := Nat.mul_le_mul (pow_r 8) (Nat.pow_le_pow_left pm 3)
      _ = _ := (pow_add _ _ _).symm
  have bound_d : d+1 ≤ (2^r)^12 := by
    apply (sub_depth k).trans
    have clog : Nat.clog 2 (k+2) ≤ r := Nat.clog_le_of_le_pow pm
    have rg : r+1 ≤ 2^r := pm
    calc
      _ ≤ (2^11 : ℕ) * 2^r := Nat.mul_le_mul (by decide) (by omega)
      _ ≤ ((2^r)^11) * (2^r)^1 := Nat.mul_le_mul (pow_r 11) (by simp)
      _ = (2^r)^12 := (pow_add _ _ _).symm
  have bound_exp : (d+1)^2 ≤ (2000^2*16)*r := by
    calc
      _ ≤ (2000*(Nat.clog 2 (k+2)+1))^2 := Nat.pow_le_pow_left (sub_depth k) _
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        apply Nat.mul_le_mul_left
        have h := clog_square (k+2) (by omega)
        omega
  have w : widthConstant ≤ (2^r)^(Nat.clog 2 widthConstant) :=
    (Nat.le_pow_clog (by decide) _).trans (pow_r _)
  have a : ((x+1)*(d+1))^8 ≤ (2^r)^(8*(11+12)) := by
    rw [Nat.mul_comm 8, pow_mul]
    apply Nat.pow_le_pow_left
    simpa only [pow_add] using Nat.mul_le_mul bound_x bound_d
  have b : 2^(ordinaryExponent*(d+1)^2) ≤ (2^r)^(ordinaryExponent*(2000^2*16)) := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ ordinaryExponent*((2000^2*16)*r) := Nat.mul_le_mul_left _ bound_exp
      _ = _ := by ring
  change widthConstant*((x+1)*(d+1))^8 * 2^(ordinaryExponent*(d+1)^2) ≤ _
  change _ ≤ (2^r)^(Nat.clog 2 widthConstant + 8*(11+12) + ordinaryExponent*(2000^2*16))
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul w a) b

/-- Exact, constant-depth subtraction with a phase reference that
returns to zero. -/
theorem bounded_subtractor :
    ∃ G : ℕ, ∀ k,
      ∃ (B : Paper.Composition.Register) (sub : Program (SubtractionPreparation.Words k ⊕ B.Wire)),
        depth sub ≤ 4 * Manuscript.depthBound ∧ Fintype.card B.Wire ≤ (2^(k+1))^G ∧
        ∀ ψ, run sub (cleanInput ψ) = cleanInput (ψ ∘ Subtraction.addition) := by
  obtain ⟨G,width⟩ := subtract_width_at_scale
  refine ⟨G+1,fun k => ?_⟩
  obtain ⟨A,p,act,dp,wp⟩ := Subtraction.inplace_constant_depth k
  have fixed : basis (fun _ : SubtractionPreparation.Words k => false) ∘ Subtraction.addition =
      basis (fun _ => false) := by
    have enc : SubtractionPreparation.encode (0#k) (0#k) = (fun _ => false) := by
      funext i
      cases i <;> simp [SubtractionPreparation.encode]
    have zero : Subtraction.addition (fun _ : SubtractionPreparation.Words k => false) =
        (fun _ => false) := by simp only [← enc, Subtraction.addition_correct, BitVec.add_zero]
    funext x
    classical
    have eq : Subtraction.addition x = (fun _ => false) ↔ x = (fun _ => false) := by
      conv_lhs => rhs; rw [← zero]
      exact (Subtraction.right_inverse k).injective.eq_iff
    simp [basis,eq]
  obtain ⟨q,dq,eq⟩ := SuppliedCompression.exact_at_zero A p _ act fixed
  let B : Paper.Composition.Register := ⟨A.Wire ⊕ (SubtractionPreparation.Words k ⊕ A.Wire),
    inferInstance,inferInstance⟩
  refine ⟨B,q,dq.trans (Nat.mul_le_mul_left _ dp),?_,eq⟩
  have wp' := wp.trans (width k)
  change Fintype.card (A.Wire ⊕ (SubtractionPreparation.Words k ⊕ A.Wire)) ≤ _
  rw [Fintype.card_sum, pow_succ]
  rw [Fintype.card_sum] at wp' ⊢
  have h : 2 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k+1)
  have bound := Nat.mul_le_mul wp' h
  omega

/-- For fixed source depth the native compiler's entire width bound is
dominated by one power of any physical-width budget at least two. -/
theorem compilerWidth_pow (D : ℕ) :
    ∃ F, 0 < F ∧ ∀ M N, 2 ≤ N → M ≤ N →
      mainPolynomial M D * (2*M+2)^(mainExponent*(D+1)^2) ≤ N^F := by
  let X := mainExponent*(D+1)^2
  let A := Nat.clog 2 widthConstant
  let B := Nat.clog 2 (D+1)
  refine ⟨A+8*(2+B)+3*X,by omega,fun M N n2 mn => ?_⟩
  have pow_const (c : ℕ) : c ≤ N^(Nat.clog 2 c) :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_left n2 _)
  have succN : M+1 ≤ N^2 := by
    calc
      _ ≤ 2*N := by omega
      _ ≤ N*N := Nat.mul_le_mul_right _ n2
      _ = _ := by ring
  have twice : 2*M+2 ≤ N^3 := by
    calc
      _ = 2*(M+1) := by ring
      _ ≤ N*N^2 := Nat.mul_le_mul n2 succN
      _ = _ := by ring
  have hw : widthConstant ≤ N^A := pow_const _
  have pd : ((M+1)*(D+1))^8 ≤ N^(8*(2+B)) := by
    rw [Nat.mul_comm 8, pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_add]
    exact Nat.mul_le_mul succN (pow_const _)
  have px : (2*M+2)^X ≤ N^(3*X) :=
    (Nat.pow_le_pow_left twice X).trans_eq (pow_mul N 3 X).symm
  change widthConstant*((M+1)*(D+1))^8 * (2*M+2)^X ≤ _
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul hw pd) px

theorem node_count_le (B h : ℕ) (hb : 2 ≤ B) :
    SumTree.nodes B h + 1 ≤ B^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [SumTree.nodes,pow_succ']
    calc
      _ ≤ B * (SumTree.nodes B h + 1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ ih


end DepthReduction.Exact.SumCosetPrep
