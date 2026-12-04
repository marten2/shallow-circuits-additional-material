module

public import DepthReduction.CliffordFactorSource
public import DepthReduction.ExteriorClifford
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Native gates realizing the symplectic factors -/

@[expose] public section

namespace DepthReduction.CliffordFactor
open Matrix Circuit

noncomputable def gateProduct : List (Gate (Fin n)) → Tableau (Fin n)
  | [] => 1
  | g::gs => gateProduct gs * gateTableau g

theorem product_append (a b : List (Gate (Fin n))) :
    gateProduct (a++b) = gateProduct b * gateProduct a := by
  induction a with
  | nil => simp [gateProduct]
  | cons g gs ih => simp [gateProduct,ih,Matrix.mul_assoc]

theorem product_rows (gs : List (Gate (Fin n))) (rs : Seed.Coord n → List (Seed.Coord n)) :
    matrix (gs.foldl (fun r g => Seed.transferGate g r) rs) = gateProduct gs * matrix rs := by
  induction gs generalizing rs with
  | nil => simp [gateProduct]
  | cons g gs ih => rw [List.foldl_cons,ih,transfer_matrix,gateProduct,Matrix.mul_assoc]

def Realizes (T : Tableau (Fin n)) : Prop :=
  ∃ gs : List (Gate (Fin n)), (∀ g ∈ gs, ExteriorClifford.allowed g) ∧ gateProduct gs = T

private theorem realizes_one : Realizes (1 : Tableau (Fin n)) := ⟨[],by simp,rfl⟩

private theorem Realizes.mul {T U : Tableau (Fin n)} (ht : Realizes T) (hu : Realizes U) : Realizes (T * U) := by
  obtain ⟨a,ha,ea⟩ := ht
  obtain ⟨b,hb,eb⟩ := hu
  exact ⟨b++a,fun g h => (List.mem_append.mp h).elim (hb g) (ha g),by rw [product_append,ea,eb]⟩

private theorem realizes_gate (g : Gate (Fin n)) (ok : ExteriorClifford.allowed g) : Realizes (gateTableau g) :=
  ⟨[g],by simpa using ok,by simp [gateProduct]⟩

private theorem bit_cases (t : K) : t = 0 ∨ t = 1 := by decide +revert

private theorem fan_single (c i : Fin n) : fan c {i} = transvection i c 1 := by
  ext a b
  simp [fan,transvection,single_apply,eq_comm]

private theorem cnot_tableau (c i : Fin n) (ne : c ≠ i) :
    gateTableau (.cnot c i ne) = linear (transvection i c 1) := by
  let F : Block (Fin n) := transvection i c 1
  have self : F * F = 1 := by
    simpa [F,←fan_single] using fan_twice c {i} (by simpa using ne)
  have it : Fᵀ⁻¹ = Fᵀ := Matrix.inv_eq_right_inv (by simpa [transpose_mul] using congrArg transpose self)
  change fromBlocks (fan c {i}) 0 0 (fan c {i})ᵀ = fromBlocks F 0 0 Fᵀ⁻¹
  rw [fan_single,it]

/-- Gaussian elimination gives a CNOT word. Compilation of this word uses
the constant-depth binary linear network backend. -/
theorem realizes_linear (G : Block (Fin n)) (h : G.det ≠ 0) : Realizes (linear G) := by
  apply diagonal_transvection_induction_of_det_ne_zero (fun X => Realizes (linear X)) G h
  · intro d hd
    have nz (i) : d i ≠ 0 := fun hi => hd (by simp [det_diagonal,Finset.prod_eq_zero (Finset.mem_univ i) hi])
    have eq : d = (fun _ => 1) := funext (fun i => (bit_cases _).resolve_left (nz i))
    simpa [eq,linear,←fromBlocks_one] using (realizes_one (n := n))
  · rintro ⟨i,j,ne,t⟩
    rcases bit_cases t with rfl|rfl
    · simpa [linear,←fromBlocks_one] using (realizes_one (n := n))
    · simpa [← cnot_tableau j i ne.symm] using realizes_gate (.cnot j i ne.symm) trivial
  · intro A B _ _ ha hb
    have := ha.mul hb
    simpa [linear,fromBlocks_multiply,transpose_mul,Matrix.mul_inv_rev] using this

private theorem lower_add (L U : Block (Fin n)) : lower (L+U) = lower L * lower U := by
  simp [lower,fromBlocks_multiply]

private theorem lower_diag (i : Fin n) : Realizes (lower (single i i (1:K))) := by
  have eq : selected (fun j => decide (j=i)) true = single i i (1:K) := by
    ext a b
    by_cases hi : a=i <;> by_cases hj : b=i <;> by_cases hab : a=b <;>
      simp_all [selected,single_apply] <;> grind
  rw [← eq]
  exact realizes_gate (.S i) trivial

private theorem lower_pair (i j : Fin n) (h : i ≠ j) :
    Realizes (lower (single i j 1 + single j i 1)) := by
  let F : Block (Fin n) := transvection i j 1
  let D : Block (Fin n) := single i i 1
  have native := realizes_gate (.cnot j i h.symm) trivial
  change Realizes (fromBlocks (fan j {i}) 0 0 (fan j {i})ᵀ) at native
  rw [fan_single] at native
  have word := ((native.mul (lower_diag i)).mul native).mul ((lower_diag i).mul (lower_diag j))
  have self : F*F=1 := by
    simpa [F,←fan_single] using fan_twice j {i} (by simpa using h.symm)
  have ts : Fᵀ*Fᵀ=1 := by simpa [transpose_mul] using congrArg transpose self
  have diff : Fᵀ * D * F + (single i i 1 + single j j 1) = single i j 1 + single j i 1 := by
    dsimp [F,D]
    simp only [transvection,transpose_add,transpose_one,transpose_single,Matrix.add_mul,Matrix.mul_add,
      single_mul_single_same,one_mul,mul_one]
    abel_nf
    simp [show (2:K)=0 by decide]
  change Realizes ((fromBlocks F 0 0 Fᵀ * lower D * fromBlocks F 0 0 Fᵀ) *
    (lower (single i i 1) * lower (single j j 1))) at word
  rw [Matrix.mul_assoc] at diff
  simpa [lower,fromBlocks_multiply,self,ts,Matrix.mul_assoc,diff] using word

private theorem lower_zero : Realizes (lower (0 : Block (Fin n))) := by
  simpa [lower,←fromBlocks_one] using (realizes_one (n := n))

private theorem lower_sum {α : Type*} (s : Finset α) (f : α → Block (Fin n))
    (h : ∀ a ∈ s, Realizes (lower (f a))) : Realizes (lower (∑ a ∈ s, f a)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (lower_zero (n := n))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,lower_add]
    exact (h a (by simp)).mul (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

/-- Every symmetric shear is the tableau of a Hadamard-free word. An
off-diagonal pair uses a phase on the XOR and two single-wire phases. -/
theorem realizes_lower (S : Block (Fin n)) (hs : S.IsSymm) : Realizes (lower S) := by
  let D : Block (Fin n) := diagonal (fun i => S i i)
  let B : Block (Fin n) := of (fun i j => if i<j then S i j else 0)
  have sum : S = D + (B+Bᵀ) := by
    ext i j
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [D,B,hij,ne_of_lt hij,not_lt_of_ge hij.le]
    · simp [D,B]
    · simpa [D,B,hji,ne_of_gt hji,not_lt_of_ge hji.le,Function.swap] using (hs.apply j i)
  have diag : Realizes (lower D) := by
    rw [show D=∑ i, single i i (S i i) from (sum_single_eq_diagonal _).symm]
    apply lower_sum
    intro i _
    rcases bit_cases (S i i) with e|e
    · simpa [e] using (lower_zero (n := n))
    · simpa [e] using lower_diag i
  have pairs : B + Bᵀ = ∑ i, ∑ j, (single i j (B i j) + single j i (B i j)) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · exact matrix_eq_sum_single B
    · simpa only [transpose_sum,transpose_single] using congrArg transpose (matrix_eq_sum_single B)
  rw [sum,lower_add,pairs]
  apply diag.mul
  apply lower_sum
  intro i _
  apply lower_sum
  intro j _
  by_cases e : i<j
  · rcases bit_cases (B i j) with v|v
    · simpa [v] using (lower_zero (n := n))
    · simpa [v] using lower_pair i j (ne_of_lt e)
  · simpa [B,e] using (lower_zero (n := n))

private theorem hadamard_mul (a b : Fin n → Bool) :
    hadamard a * hadamard b = hadamard (fun i => xor (a i) (b i)) := by
  change fromBlocks _ _ _ _ * hadamard b = fromBlocks _ _ _ _
  rw [apply_hadamard,fromBlocks_inj]
  repeat' apply And.intro
  all_goals ext i j; by_cases h : i=j <;> cases ha : a i <;> cases hb : b i <;>
    simp_all [chooseCols,selected]

private theorem hadamard_empty : hadamard (fun _ : Fin n => false) = 1 := by
  simp [hadamard,selected,← fromBlocks_one]

noncomputable def hadamardLayer (m : Fin n → Bool) : Layer (Fin n) :=
  let qs := Finset.univ.filter (fun q => m q)
  ⟨qs.toList.map Gate.H,by
    apply List.Pairwise.map _ _ qs.nodup_toList
    intro a b h
    simpa [Gate.support] using h⟩

theorem hadamard_product (m : Fin n → Bool) :
    gateProduct (hadamardLayer m).gates = hadamard m := by
  have go (xs : List (Fin n)) (nd : xs.Nodup) :
      gateProduct (xs.map Gate.H) = hadamard (fun i => xs.contains i) := by
    induction xs with
    | nil => exact hadamard_empty.symm
    | cons q xs ih =>
      rw [List.map_cons,gateProduct,ih nd.of_cons,gateTableau,hadamard_mul]
      congr 1; funext i
      by_cases hi : i=q
      · subst i; simp [List.nodup_cons.mp nd |>.1]
      · simp [hi]
  let qs := Finset.univ.filter (fun i => m i)
  change gateProduct (qs.toList.map Gate.H) = _
  rw [go _ qs.nodup_toList]
  congr 1; funext i
  cases hm : m i <;> simp [qs,hm]

private theorem upperH (U : Block (Fin n)) :
    upper U = hadamard (fun _ => true) * lower U * hadamard (fun _ => true) := by
  simp [upper,hadamard,selected,lower,fromBlocks_multiply]

/-- The physical factorization uses two parallel H layers and two
Hadamard-free words. The words can be compiled with the quadratic-width
exterior backend independently of their respective lengths. -/
structure Factors (n : ℕ) where
  first : Fin n → Bool
  a : List (Gate (Fin n))
  b : List (Gate (Fin n))
  aOK : ∀ g ∈ a, ExteriorClifford.allowed g
  bOK : ∀ g ∈ b, ExteriorClifford.allowed g

noncomputable def Factors.gates (F : Factors n) :=
  (hadamardLayer F.first).gates ++ F.a ++ (hadamardLayer (fun _ : Fin n => true)).gates ++ F.b

theorem native_factorization (T : Tableau (Fin n)) (ok : T ∈ symplecticGroup (Fin n) K) :
    ∃ F : Factors n, gateProduct F.gates = T := by
  obtain ⟨m,G,L,U,inv,ls,us,eq⟩ := decompose T ok
  obtain ⟨a,ha,ea⟩ := realizes_lower U us
  obtain ⟨b,hb,eb⟩ := (realizes_lower L ls).mul (realizes_linear G inv)
  refine ⟨⟨fun i => xor true (m i),a,b,ha,hb⟩,?_⟩
  rw [Factors.gates,product_append,product_append,product_append,hadamard_product,hadamard_product]
  dsimp only
  rw [ea,eb,eq,upperH,← hadamard_mul (fun _ => true) m]
  simp [Matrix.mul_assoc]

abbrev Factors.Work (F : Factors n) :=
  ExteriorClifford.Work (serial F.a) ⊕ ExteriorClifford.Work (serial F.b)

noncomputable def Factors.compile (F : Factors n) : Program (Fin n ⊕ F.Work) :=
  parallel [hadamardLayer F.first] [] ++
    ExteriorClifford.sandwich (serial F.a) (hadamardLayer (fun _ => true)) (serial F.b)

private theorem serial_ok {gs : List (Gate (Fin n))} (h : ∀ g ∈ gs, ExteriorClifford.allowed g) :
    ∀ l ∈ serial gs, ∀ g ∈ l.gates, ExteriorClifford.allowed g := by
  intro l hl g hg
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
  exact List.mem_singleton.mp hg ▸ h q hq

theorem Factors.exact_action (F : Factors n) (ψ : Ket (Fin n)) :
    run F.compile (cleanInput ψ) = cleanInput (sweep F.gates ψ) := by
  let mid := hadamardLayer (fun _ : Fin n => true)
  have left (φ : Ket (Fin n)) :
      run (ExteriorClifford.compile (serial F.a) ++
        parallel [mid] ([] : Program (ExteriorClifford.Work (serial F.a)))) (cleanInput φ) =
          cleanInput (run [mid] (run (serial F.a) φ)) := by
    rw [run_append,ExteriorClifford.exact_action _ (serial_ok F.aOK),logical_action]
  rw [Factors.compile,run_append,logical_action,ExteriorClifford.sandwich,onSharedData_exact _ _ _ _ left
    (ExteriorClifford.exact_action _ (serial_ok F.bOK))]
  simp only [gates,sweep_append,run_singleton,run_serial,mid]

theorem Factors.resources (F : Factors n) : depth F.compile ≤ 66 ∧
    Fintype.card (Fin n ⊕ F.Work) ≤ 69*n+86*n^2 := by
  obtain ⟨_,dep,wid⟩ := ExteriorClifford.sandwich_exact (serial F.a) (serial F.b)
    (hadamardLayer (fun _ => true)) (serial_ok F.aOK) (serial_ok F.bOK)
  refine ⟨?_,by simpa using wid⟩
  simp only [compile,depth,List.length_append,parallel,List.map_nil,List.length_nil,List.length_cons] at *
  omega

end DepthReduction.CliffordFactor
