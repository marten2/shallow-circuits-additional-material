module

public import DepthReduction.Exact.SmallRegister

/-! # Exact denominators for finite-basis small-register residuals -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister

open Circuit

noncomputable section

def i8 : K8 := ζ^2

theorem i8_sq : i8^2 = -1 := by
  have p : (ζ^4)^2 = 1 := by rw [← pow_mul]; exact primitive_ζ.pow_eq_one
  have h : (ζ^4-1)*(ζ^4+1) = 0 := by linear_combination p
  have q : ζ^4 ≠ 1 := fun e => (by decide : ¬ 8 ∣ 4)
    ((primitive_ζ.pow_eq_one_iff_dvd 4).mp e)
  rw [i8,← pow_mul]
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr q))

def gaussian (a b : ℤ) : K8 := (a : K8)+(b : K8)*i8

theorem gaussian_add (a b c d : ℤ) :
    gaussian a b + gaussian c d = gaussian (a+c) (b+d) := by
  simp only [gaussian,Int.cast_add]
  ring

theorem gaussian_neg (a b : ℤ) : -gaussian a b = gaussian (-a) (-b) := by
  simp only [gaussian,Int.cast_neg]
  ring

theorem gaussian_mul (a b c d : ℤ) :
    gaussian a b * gaussian c d = gaussian (a*c-b*d) (a*d+b*c) := by
  simp only [gaussian,Int.cast_add,Int.cast_sub,Int.cast_mul]
  linear_combination ((b : K8)*(d : K8))*i8_sq

/-- Gaussian integers embedded by sending their imaginary unit to `ζ²`. -/
def gaussianIntegers : Subring K8 where
  carrier := {x | ∃ a b : ℤ, x = gaussian a b}
  zero_mem' := ⟨0,0,by simp [gaussian]⟩
  one_mem' := ⟨1,0,by simp [gaussian]⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,gaussian_add _ _ _ _⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,gaussian_neg _ _⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a*c-b*d,a*d+b*c,gaussian_mul _ _ _ _⟩

theorem i8_integral : i8 ∈ gaussianIntegers := ⟨0,1,by simp [gaussian]⟩

/-- The order `ℤ[ζ]` in even and odd Gaussian coordinates. -/
def eighthIntegers : Subring K8 where
  carrier := {x | ∃ a ∈ gaussianIntegers, ∃ b ∈ gaussianIntegers, x = a+ζ*b}
  zero_mem' := ⟨0,gaussianIntegers.zero_mem,0,gaussianIntegers.zero_mem,by simp⟩
  one_mem' := ⟨1,gaussianIntegers.one_mem,0,gaussianIntegers.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨a+c,gaussianIntegers.add_mem ha hc,b+d,gaussianIntegers.add_mem hb hd,by ring⟩
  neg_mem' := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨-a,gaussianIntegers.neg_mem ha,-b,gaussianIntegers.neg_mem hb,by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    refine ⟨a*c+i8*(b*d),gaussianIntegers.add_mem (gaussianIntegers.mul_mem ha hc)
      (gaussianIntegers.mul_mem i8_integral (gaussianIntegers.mul_mem hb hd)),
      a*d+b*c,gaussianIntegers.add_mem (gaussianIntegers.mul_mem ha hd)
        (gaussianIntegers.mul_mem hb hc),?_⟩
    unfold i8
    ring

theorem zeta_integral : ζ ∈ eighthIntegers :=
  ⟨0,gaussianIntegers.zero_mem,1,gaussianIntegers.one_mem,by simp⟩

theorem inv_zeta_integral : ζ⁻¹ ∈ eighthIntegers := by
  have pow : ζ^4 = -1 := by simpa only [i8,← pow_mul] using i8_sq
  have h : ζ⁻¹ = -(ζ^3) := by
    apply inv_eq_of_mul_eq_one_left
    rw [neg_mul,← pow_succ,pow,neg_neg]
  rw [h]
  exact eighthIntegers.neg_mem (eighthIntegers.pow_mem zeta_integral _)

/-- A common power-of-two denominator, tracked before applying the
physical embedding. -/
def HasDenominator (b : ℕ) (x : K8) : Prop := (2 : K8)^b*x ∈ eighthIntegers

namespace HasDenominator

theorem integral {x : K8} (h : x ∈ eighthIntegers) : HasDenominator 0 x := by
  simpa [HasDenominator] using h

theorem mono {b c : ℕ} {x : K8} (h : HasDenominator b x) (le : b ≤ c) :
    HasDenominator c x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have mul := eighthIntegers.mul_mem (eighthIntegers.pow_mem (show (2 : K8) ∈ eighthIntegers from
    by simpa only [one_add_one_eq_two] using eighthIntegers.add_mem eighthIntegers.one_mem eighthIntegers.one_mem) d) h
  change _ ∈ eighthIntegers
  convert mul using 1
  rw [pow_add]
  ring

theorem add {b : ℕ} {x y : K8} (hx : HasDenominator b x) (hy : HasDenominator b y) :
    HasDenominator b (x+y) := by
  unfold HasDenominator
  rw [mul_add]
  exact eighthIntegers.add_mem hx hy

theorem sub {b : ℕ} {x y : K8} (hx : HasDenominator b x) (hy : HasDenominator b y) :
    HasDenominator b (x-y) := by
  unfold HasDenominator
  rw [mul_sub]
  exact eighthIntegers.sub_mem hx hy

theorem mul {a b : ℕ} {x y : K8} (hx : HasDenominator a x) (hy : HasDenominator b y) :
    HasDenominator (a+b) (x*y) := by
  unfold HasDenominator
  have h := eighthIntegers.mul_mem hx hy
  convert h using 1
  rw [pow_add]
  ring

theorem sum {ι : Type} (s : Finset ι) {x : ι → K8} {b : ℕ}
    (h : ∀ i ∈ s, HasDenominator b (x i)) :
    HasDenominator b (∑ i ∈ s, x i) := by
  unfold HasDenominator
  rw [Finset.mul_sum]
  exact eighthIntegers.sum_mem h

end HasDenominator

private theorem sigma_gaussian (x : K8) (h : x ∈ gaussianIntegers) : sigma x = x := by
  obtain ⟨a,b,rfl⟩ := h
  simp [gaussian,i8,sigma_zeta_sq]

/-- A single denominator gives integer numerators for all four real
coordinates of the residual coefficient. No extra bit is needed for
the even/odd split itself. -/
theorem split_common_denominator {b : ℕ} {x : K8} (h : HasDenominator b x) :
    ∃ a c d e : ℤ,
      (2 : K8)^b*((x+sigma x)/2) = gaussian a c ∧
      (2 : K8)^b*(ζ⁻¹*((x-sigma x)/2)) = gaussian d e := by
  obtain ⟨u,hu,v,hv,num⟩ := h
  obtain ⟨a,c,rfl⟩ := hu
  obtain ⟨d,e,rfl⟩ := hv
  have sigmaNum : (2 : K8)^b*sigma x = gaussian a c-ζ*gaussian d e := by
    have h := congrArg sigma num
    simpa [map_mul,map_pow,map_add,map_ofNat,sigma_zeta,sigma_gaussian _
      (show gaussian a c ∈ gaussianIntegers from ⟨a,c,rfl⟩),
      sigma_gaussian _ (show gaussian d e ∈ gaussianIntegers from ⟨d,e,rfl⟩),sub_eq_add_neg] using h
  refine ⟨a,c,d,e,?_,?_⟩
  · rw [← mul_div_assoc,mul_add,num,sigmaNum]
    ring
  · rw [← mul_assoc,mul_comm ((2 : K8)^b),mul_assoc,← mul_div_assoc,mul_sub,num,sigmaNum]
    have nz : ζ ≠ 0 := primitive_ζ.ne_zero (by decide)
    field_simp
    ring

theorem complexEmbedding_gaussian (a b : ℤ) :
    complexEmbedding (gaussian a b) = (a : ℂ)+(b : ℂ)*Complex.I := by
  simp [gaussian,i8,complexEmbedding_zeta,root_sq]

/-- Physical real and imaginary parts have the same dyadic denominator. -/
theorem physical_split_denominator {b : ℕ} {x : K8} (h : HasDenominator b x) :
    let a := complexEmbedding ((x+sigma x)/2)
    let c := complexEmbedding (ζ⁻¹*((x-sigma x)/2))
    ∃ i j k l : ℤ, (2 : ℝ)^b*a.re = i ∧ (2 : ℝ)^b*a.im = j ∧
      (2 : ℝ)^b*c.re = k ∧ (2 : ℝ)^b*c.im = l := by
  obtain ⟨i,j,k,l,a,c⟩ := split_common_denominator h
  have read (z : K8) (u v : ℤ)
      (hz : (2 : K8)^b*z = gaussian u v) :
      (2 : ℝ)^b*(complexEmbedding z).re = u ∧
        (2 : ℝ)^b*(complexEmbedding z).im = v := by
    have e := congrArg complexEmbedding hz
    simp only [map_mul,map_pow,map_ofNat,complexEmbedding_gaussian] at e
    have scaled : Complex.ofReal ((2 : ℝ)^b)*complexEmbedding z = (u : ℂ)+(v : ℂ)*Complex.I := by
      simpa only [Complex.ofReal_pow,Complex.ofReal_ofNat] using e
    have coords (r : ℝ) (x : ℂ) (h : (r : ℂ)*x = (u : ℂ)+(v : ℂ)*Complex.I) :
        r*x.re = u ∧ r*x.im = v := by
      constructor
      · simpa only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
          sub_zero,Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im,mul_zero,
          mul_one,zero_sub,neg_zero,add_zero] using congrArg Complex.re h
      · simpa only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
          Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im,mul_zero,
          mul_one,zero_add,add_zero] using congrArg Complex.im h
    exact coords _ _ scaled
  exact ⟨i,j,k,l,(read _ _ _ a).1,(read _ _ _ a).2,(read _ _ _ c).1,(read _ _ _ c).2⟩

private theorem hEntry_denom (i j : Bool) : HasDenominator 1 (hEntry i j) := by
  have base : HasDenominator 1 hScale := by
    have e : (2 : K8)^1*hScale = ζ+ζ⁻¹ := by unfold hScale; ring
    unfold HasDenominator
    rw [e]
    exact eighthIntegers.add_mem zeta_integral inv_zeta_integral
  have neg : HasDenominator 1 (-hScale) := by
    unfold HasDenominator at *
    rw [mul_neg]
    exact eighthIntegers.neg_mem base
  cases i <;> cases j <;> simp only [hEntry,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]
  all_goals first | exact base | exact neg

private theorem tEntry_integral (b : Bool) : tEntry b ∈ eighthIntegers := by
  cases b
  · exact eighthIntegers.one_mem
  · exact zeta_integral

private theorem sEntry_integral (b : Bool) : sEntry b ∈ eighthIntegers := by
  cases b
  · exact eighthIntegers.one_mem
  · exact eighthIntegers.pow_mem zeta_integral _

/-- Gate action over the cyclotomic field, in the same amplitude
convention as the native circuit semantics. -/
def fieldAct {W : Type} [DecidableEq W] (g : Gate W) (v : (W → Bool) → K8) :
    (W → Bool) → K8 :=
  match g with
  | .H q => fun x => hEntry false (x q)*v (Function.update x q false) +
      hEntry true (x q)*v (Function.update x q true)
  | .S q => fun x => sEntry (x q)*v x
  | .T q => fun x => tEntry (x q)*v x
  | .cnot c t _ => fun x => v (flipTargets c {t} x)
  | .fanout c ts _ => fun x => v (flipTargets c ts x)

theorem fieldAct_embedding {W : Type} [DecidableEq W] (g : Gate W)
    (v : (W → Bool) → K8) (x : W → Bool) :
    complexEmbedding (fieldAct g v x) = g.act (complexEmbedding ∘ v) x := by
  cases g with
  | H q =>
    simp only [fieldAct,map_add,map_mul,complexEmbedding_hEntry,Gate.act,Slots.H,Function.comp_apply]
    cases x q <;> simp [Slots.phase] <;> ring
  | S q =>
    simp only [fieldAct,map_mul,Gate.act,Function.comp_apply]
    cases x q <;> simp [sEntry,complexEmbedding_zeta,map_pow,root_sq]
  | T q =>
    simp only [fieldAct,map_mul,Gate.act,Function.comp_apply]
    cases x q <;> simp [tEntry,complexEmbedding_zeta]
  | cnot | fanout => rfl

theorem fieldAct_denom {W : Type} [DecidableEq W] (g : Gate W)
    (v : (W → Bool) → K8) (b : ℕ) (h : ∀ x, HasDenominator b (v x)) (x : W → Bool) :
    HasDenominator (b+1) (fieldAct g v x) := by
  cases g with
  | H q =>
    rw [Nat.add_comm b 1]
    exact (hEntry_denom false (x q)).mul (h _) |>.add
      ((hEntry_denom true (x q)).mul (h _))
  | S q => exact ((HasDenominator.integral (sEntry_integral (x q))).mul (h _)).mono (by omega)
  | T q => exact ((HasDenominator.integral (tEntry_integral (x q))).mul (h _)).mono (by omega)
  | cnot | fanout => exact (h _).mono (by omega)

def fieldRun {W : Type} [DecidableEq W] (p : Program W) (v : (W → Bool) → K8) :
    (W → Bool) → K8 :=
  (p.flatMap Layer.gates).foldl (fun u g => fieldAct g u) v

theorem fieldRun_embedding {W : Type} [DecidableEq W] (p : Program W) (v : (W → Bool) → K8) :
    complexEmbedding ∘ fieldRun p v = run p (complexEmbedding ∘ v) := by
  have sweep (gs : List (Gate W)) (v : (W → Bool) → K8) :
      complexEmbedding ∘ gs.foldl (fun u g => fieldAct g u) v =
        Circuit.sweep gs (complexEmbedding ∘ v) := by
    induction gs generalizing v with
    | nil => rfl
    | cons g gs ih =>
      change complexEmbedding ∘ gs.foldl (fun u g => fieldAct g u) (fieldAct g v) =
        Circuit.sweep gs (g.act (complexEmbedding ∘ v))
      rw [ih,show complexEmbedding ∘ fieldAct g v = _ from funext (fieldAct_embedding g v)]
  induction p generalizing v with
  | nil => rfl
  | cons l p ih =>
    change complexEmbedding ∘ (l.gates ++ p.flatMap Layer.gates).foldl (fun u g => fieldAct g u) v =
      run p (Circuit.sweep l.gates (complexEmbedding ∘ v))
    rw [List.foldl_append]
    change complexEmbedding ∘ fieldRun p _ = _
    rw [ih,sweep]

/-- Every circuit coefficient costs at most one denominator bit per
gate. Clean ancilla projection only selects entries, so the same bound
applies to any zero block obtained from this circuit. -/
theorem fieldRun_denom {W : Type} [DecidableEq W] (p : Program W)
    (v : (W → Bool) → K8) (b : ℕ) (h : ∀ x, HasDenominator b (v x)) (x : W → Bool) :
    HasDenominator (b+(p.flatMap Layer.gates).length) (fieldRun p v x) := by
  unfold fieldRun
  generalize p.flatMap Layer.gates = gs
  induction gs generalizing v b with
  | nil => simpa using h x
  | cons g gs ih =>
    have step := ih (fieldAct g v) (b+1) (fieldAct_denom g v b h)
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using step

theorem fieldRun_basis_denom {W : Type} [DecidableEq W] [Fintype W]
    (p : Program W) (x y : W → Bool) :
    HasDenominator (p.flatMap Layer.gates).length
      (fieldRun p (fun u => if u = x then 1 else 0) y) := by
  simpa only [zero_add] using fieldRun_denom p (fun u => if u = x then 1 else 0) 0
    (fun u => HasDenominator.integral (by split_ifs <;> simp)) y

/-- Each normalized Pauli trace coefficient of a residual has a
common dyadic denominator. The Pauli entries are integral and the
normalized trace costs exactly the extra `m` bits. -/
theorem residual_trace_denominator {I : Type} [Fintype I] (m b g : ℕ)
    (P U A : Matrix I I K8)
    (pauli : ∀ i j, P i j ∈ eighthIntegers)
    (target : ∀ i j, HasDenominator b (U i j))
    (candidate : ∀ i j, HasDenominator g (A i j)) :
    HasDenominator (max b g+m) (Matrix.trace (P*(U-A))/(2 : K8)^m) := by
  have mul : ∀ i j, HasDenominator (max b g) ((P*(U-A)) i j) := by
    intro i j
    rw [Matrix.mul_apply]
    apply HasDenominator.sum
    intro t _
    simpa only [zero_add,Matrix.sub_apply] using (HasDenominator.integral (pauli i t)).mul
      (((target t j).mono (le_max_left _ _)).sub ((candidate t j).mono (le_max_right _ _)))
  have ht : HasDenominator (max b g) (Matrix.trace (P*(U-A))) :=
    HasDenominator.sum _ (fun i _ => mul i i)
  unfold HasDenominator at *
  rw [pow_add]
  have nz : (2 : K8)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  convert ht using 1
  field_simp


/-- The raw zero-ancilla matrix of a native candidate, taken directly
from its physical gate sequence. No global phase is divided out. -/
def nativeZeroMatrix {W R : Type} [Fintype W] [Fintype R] [DecidableEq W] [DecidableEq R]
    (p : Program (W ⊕ R)) : Matrix (W → Bool) (W → Bool) K8 :=
  fun i j => fieldRun p (fun x => if x = Sum.elim j (fun _ => false) then 1 else 0)
    (Sum.elim i (fun _ => false))

theorem nativeZeroMatrix_embedding {W R : Type} [Fintype W] [Fintype R]
    [DecidableEq W] [DecidableEq R] (p : Program (W ⊕ R)) (i j : W → Bool) :
    complexEmbedding (nativeZeroMatrix p i j) =
      run p (NativeBank.basis (Sum.elim j (fun _ => false))) (Sum.elim i (fun _ => false)) := by
  unfold nativeZeroMatrix
  have act := congrFun (fieldRun_embedding p
    (fun x => if x = Sum.elim j (fun _ => false) then 1 else 0)) (Sum.elim i (fun _ => false))
  apply act.trans
  apply congrArg (fun v => run p v (Sum.elim i (fun _ => false)))
  funext x
  by_cases eq : x = Sum.elim j (fun _ => false) <;> simp [Function.comp_def,NativeBank.basis,eq]

/-- Every residual coefficient obtained from a native zero block and
an integral Pauli trace has one shared denominator. The bound is
`max(target bits, native gate count) + m`. -/
theorem native_residual_common_denominator {R : Type} [Fintype R] [DecidableEq R]
    (m b : ℕ) (p : Program (Fin m ⊕ R))
    (P U : Matrix (Fin m → Bool) (Fin m → Bool) K8)
    (pauli : ∀ i j, P i j ∈ eighthIntegers)
    (target : ∀ i j, HasDenominator b (U i j)) :
    let L := max b (p.flatMap Layer.gates).length + m
    let x := Matrix.trace (P*(U-nativeZeroMatrix p))/(2 : K8)^m
    let a := complexEmbedding ((x+sigma x)/2)
    let c := complexEmbedding (ζ⁻¹*((x-sigma x)/2))
    ∃ i j k l : ℤ, (2 : ℝ)^L*a.re = i ∧ (2 : ℝ)^L*a.im = j ∧
      (2 : ℝ)^L*c.re = k ∧ (2 : ℝ)^L*c.im = l := by
  exact physical_split_denominator (residual_trace_denominator m b _ P U _ pauli target
    (fun i j => fieldRun_basis_denom p (Sum.elim j (fun _ => false)) (Sum.elim i (fun _ => false))))


end
end DepthReduction.Exact.SmallRegister
