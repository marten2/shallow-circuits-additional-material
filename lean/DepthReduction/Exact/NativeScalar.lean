module

public import DepthReduction.Exact.CliffordPhase
public import Mathlib.NumberTheory.Real.Irrational

/-! # Unit-magnitude amplitudes of native Clifford+T circuits -/

@[expose] public section

namespace DepthReduction.Exact.NativeScalar

open Circuit NativeBank

noncomputable section

private def s2 : ℂ := (Real.sqrt 2 : ℝ)

private theorem s2_sq : s2 ^ 2 = 2 := by
  unfold s2
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem scale_s2 : Slots.scale * s2 = 1 := by
  rw [show Slots.scale = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by simp [Slots.scale]]
  unfold s2
  rw [← Complex.ofReal_mul]
  norm_cast
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private def num (a b c d : ℤ) : ℂ :=
  (a : ℂ) + (b : ℂ)*s2 + ((c : ℂ) + (d : ℂ)*s2)*Complex.I

private def integral : Subring ℂ where
  carrier := {z | ∃ a b c d : ℤ, z = num a b c d}
  zero_mem' := ⟨0,0,0,0,by simp [num]⟩
  one_mem' := ⟨1,0,0,0,by simp [num]⟩
  add_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
    exact ⟨a+e,b+f,c+g,d+h,by unfold num; push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,c,d,rfl⟩
    exact ⟨-a,-b,-c,-d,by unfold num; push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
    refine ⟨a*e+2*b*f-c*g-2*d*h,a*f+b*e-c*h-d*g,
      a*g+2*b*h+c*e+2*d*f,a*h+b*g+c*f+d*e,?_⟩
    unfold num
    push_cast
    linear_combination
      ((b:ℂ)*f-d*h+((b:ℂ)*h+d*f)*Complex.I)*s2_sq +
      ((c:ℂ)+(d:ℂ)*s2)*((g:ℂ)+(h:ℂ)*s2)*Complex.I_sq

private theorem amplitude {W : Type} [DecidableEq W] (gs : List (Gate W))
    (ψ : Ket W) (hψ : ∀ x, ψ x ∈ integral) (x : W → Bool) :
    ∃ (n : ℕ) (z : ℂ), z ∈ integral ∧ sweep gs ψ x = Slots.scale^n*z := by
  have iOK : Complex.I ∈ integral := ⟨0,0,1,0,by simp [num]⟩
  have sOK : s2 ∈ integral := ⟨0,1,0,0,by simp [num]⟩
  induction gs generalizing ψ x with
  | nil => exact ⟨0,ψ x,hψ x,by simp⟩
  | cons g gs ih =>
    have scaled (v : Ket W) (ok : ∀ w, v w ∈ integral) :
        ∃ (n : ℕ) (z : ℂ), z ∈ integral ∧ sweep gs (Slots.scale • v) x = Slots.scale^n*z := by
      obtain ⟨n,z,zi,eq⟩ := ih v ok x
      refine ⟨n+1,z,zi,?_⟩
      rw [← run_serial,← linearRun_apply,map_smul,linearRun_apply,run_serial]
      simp only [Pi.smul_apply,smul_eq_mul,eq,pow_succ]
      ring
    cases g with
    | H i =>
      let v (w : W → Bool) := ψ (Function.update w i false) +
        Slots.phase (w i)*ψ (Function.update w i true)
      have vi (w : W → Bool) : v w ∈ integral := by
        refine integral.add_mem (hψ _) (integral.mul_mem ?_ (hψ _))
        cases h : w i <;> simp [Slots.phase,h]
      exact scaled v vi
    | T i =>
      let v (w : W → Bool) := (if w i then 1+Complex.I else s2)*ψ w
      have vi (w : W → Bool) : v w ∈ integral := by
        refine integral.mul_mem ?_ (hψ w)
        split
        · exact integral.add_mem integral.one_mem iOK
        · exact sOK
      have ev : (Gate.T i).act ψ = Slots.scale • v := by
        funext w
        cases h : w i <;> simp [Gate.act,h,v,Pi.smul_apply,smul_eq_mul,eighthRoot,← mul_assoc,scale_s2]
      rw [sweep_cons,ev]
      exact scaled v vi
    | S i =>
      exact ih ((Gate.S i).act ψ) (fun w => by
        cases h : w i
        · simpa [Gate.act,h] using hψ w
        · simpa [Gate.act,h] using integral.mul_mem iOK (hψ w)) x
    | cnot i j h => exact ih ((Gate.cnot i j h).act ψ) (fun w => hψ _) x
    | fanout i js h => exact ih ((Gate.fanout i js h).act ψ) (fun w => hψ _) x

private theorem separated_coefficients (n : ℕ) (a b c d : ℤ)
    (h : ‖Slots.scale^n*num a b c d‖ = 1) :
    a^2+c^2+2*(b^2+d^2) = 2^n ∧ a*b+c*d = 0 := by
  have ss : Complex.normSq Slots.scale = 1/2 := by
    rw [show Slots.scale = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by simp [Slots.scale],Complex.normSq_ofReal]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have eq := Complex.sq_norm (Slots.scale^n * num a b c d)
  rw [h,one_pow,Complex.normSq_mul,map_pow,ss,one_div,inv_pow] at eq
  have hmass : Complex.normSq (num a b c d) = (2:ℝ)^n := by
    field_simp at eq
    exact eq.symm
  have hlin : ((a^2+c^2+2*(b^2+d^2) : ℤ) : ℝ) +
      2*((a*b+c*d : ℤ) : ℝ)*Real.sqrt 2 = (2:ℝ)^n := by
    rw [← hmass]
    simp [num,s2,Complex.normSq_apply]
    linear_combination ((b:ℝ)^2+(d:ℝ)^2)* (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm
  have zero : a*b+c*d = 0 := by
    by_contra hn
    let q : ℚ := (((2^n - (a^2+c^2+2*(b^2+d^2)) : ℤ) : ℚ)) / (2*((a*b+c*d : ℤ) : ℚ))
    apply irrational_sqrt_two ⟨q,?_⟩
    have nz : (2:ℝ)*((a*b+c*d : ℤ) : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hn)
    change (q : ℝ) = _
    simp only [q,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_intCast]
    rw [div_eq_iff nz]
    push_cast at *
    linarith
  refine ⟨?_,zero⟩
  rw [zero,Int.cast_zero,mul_zero,zero_mul,add_zero] at hlin
  exact_mod_cast hlin

private theorem square_mod (a : ℤ) : a^2 % 4 = (a%2) := by
  rw [pow_two,Int.mul_emod]
  have hlo := Int.emod_nonneg a (by decide : (4:ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 4)
  have hpar : (a%4)%2 = a%2 := by omega
  rw [← hpar]
  generalize a%4 = u at *
  interval_cases u <;> decide

private theorem root_six : eighthRoot^6 = -Complex.I := by
  rw [show (6:ℕ) = 4+2 by decide,pow_add,root_four,root_sq]
  ring

private theorem integral_unit (n : ℕ) (a b c d : ℤ)
    (mass : a^2+c^2+2*(b^2+d^2) = 2^n) (cross : a*b+c*d = 0) :
    ∃ k : Fin 8, Slots.scale^n*num a b c d = eighthRoot^k.val := by
  induction n using Nat.twoStepInduction generalizing a b c d with
  | zero =>
    have hb : b = 0 := by nlinarith
    have hd : d = 0 := by nlinarith
    subst b d
    have al : -1 ≤ a := by nlinarith
    have ah : a ≤ 1 := by nlinarith
    have cl : -1 ≤ c := by nlinarith
    have ch : c ≤ 1 := by nlinarith
    interval_cases a <;> interval_cases c <;> norm_num at mass
    · exact ⟨4,by simp [num,root_four]⟩
    · exact ⟨6,by norm_num [num,root_six]⟩
    · exact ⟨2,by simp [num,root_sq]⟩
    · exact ⟨0,by simp [num]⟩
  | one =>
    have al : -1 ≤ a := by nlinarith
    have ah : a ≤ 1 := by nlinarith
    have bl : -1 ≤ b := by nlinarith
    have bh : b ≤ 1 := by nlinarith
    have cl : -1 ≤ c := by nlinarith
    have ch : c ≤ 1 := by nlinarith
    have dl : -1 ≤ d := by nlinarith
    have dh : d ≤ 1 := by nlinarith
    have r3 : eighthRoot^3 = Slots.scale*(-1+Complex.I) := by
      rw [pow_succ,root_sq,eighthRoot]
      linear_combination Slots.scale*Complex.I_sq
    have r5 : eighthRoot^5 = -eighthRoot := by rw [pow_succ,root_four]; ring
    have r7 : eighthRoot^7 = -eighthRoot^3 := by rw [show (7:ℕ) = 4+3 by decide,pow_add,root_four]; ring
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> norm_num at mass
    · refine ⟨5,?_⟩
      change Slots.scale^1*num (-1) 0 (-1) 0 = eighthRoot^5
      rw [r5,eighthRoot]
      simp [num]
      ring
    · exact ⟨3,by norm_num [num,r3]⟩
    · exact ⟨4,by norm_num [num,root_four,scale_s2]⟩
    · exact ⟨6,by norm_num [num,root_six,← mul_assoc,scale_s2]⟩
    · exact ⟨2,by norm_num [num,root_sq,← mul_assoc,scale_s2]⟩
    · exact ⟨0,by norm_num [num,scale_s2]⟩
    · exact ⟨7,by norm_num [num,r7,r3]; ring⟩
    · exact ⟨1,by norm_num [num,eighthRoot]⟩
  | more n _ ih =>
    have pow : (2:ℤ)^(n+2) = 4*2^n := by rw [pow_add]; ring
    have sq (x : ℤ) : Int.ModEq 4 (x^2) (x%2) := by
      change x^2%4 = (x%2)%4
      rw [square_mod]
      omega
    have m4 : (a%2+c%2+2*(b%2+d%2))%4 = 0 := by
      have h := ((sq a).add (sq c)).add (((sq b).add (sq d)).mul_left 2)
      change (a^2+c^2+2*(b^2+d^2))%4 = _ at h
      rw [← h,mass,pow]
      omega
    have mod (x : ℤ) : Int.ModEq 2 x (x%2) := by
      change x%2 = (x%2)%2
      omega
    have m2 : (a%2*(b%2)+c%2*(d%2))%2 = 0 := by
      have h := ((mod a).mul (mod b)).add ((mod c).mul (mod d))
      change (a*b+c*d)%2 = _ at h
      rw [← h,cross]
      decide
    have even : a%2 = 0 ∧ c%2 = 0 := by
      have ha : a%2 = 0 ∨ a%2 = 1 := by omega
      have hb : b%2 = 0 ∨ b%2 = 1 := by omega
      have hc : c%2 = 0 ∨ c%2 = 1 := by omega
      have hd : d%2 = 0 ∨ d%2 = 1 := by omega
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
        rcases hd with hd|hd <;> (try norm_num [ha,hb,hc,hd] at m4) <;>
        (try norm_num [ha,hb,hc,hd] at m2) <;> norm_num [ha,hc]
    let e := a/2
    let f := c/2
    have ae : a = 2*e := by dsimp [e]; omega
    have cf : c = 2*f := by dsimp [f]; omega
    rw [ae,cf] at mass cross
    have hmass : b^2+d^2+2*(e^2+f^2) = 2^(n+1) := by
      rw [show (2:ℤ)^(n+2) = 2^ (n+1)*2 from pow_succ 2 (n+1)] at mass
      nlinarith only [mass]
    have hcross : b*e+d*f = 0 := by nlinarith only [cross]
    obtain ⟨k,eq⟩ := ih b e d f hmass hcross
    refine ⟨k,?_⟩
    rw [ae,cf,← eq,pow_succ]
    have rep : num (2*e) b (2*f) d = s2*num b e d f := by
      unfold num
      push_cast
      linear_combination (-(e:ℂ)-(f:ℂ)*Complex.I)*s2_sq
    rw [rep,mul_assoc,← mul_assoc Slots.scale,scale_s2,one_mul]

/-- A unit-magnitude entry of a native circuit on a basis input is an
eighth root of unity. -/
theorem unit_basis_entry {W : Type} [DecidableEq W] (p : Program W) (x y : W → Bool)
    (h : ‖run p (basis x) y‖ = 1) :
    ∃ k : Fin 8, run p (basis x) y = eighthRoot^k.val := by
  have bin (w : W → Bool) : basis x w ∈ integral := by
    by_cases e : w = x <;> simp [basis,e,integral.zero_mem,integral.one_mem]
  obtain ⟨n,z,⟨a,b,c,d,rfl⟩,eq⟩ := amplitude (p.flatMap Layer.gates) (basis x) bin y
  rw [← HadamardFree.flatten_run] at eq
  rw [eq] at h ⊢
  obtain ⟨hm,hc⟩ := separated_coefficients n a b c d h
  exact integral_unit n a b c d hm hc

/-- A clean native compiler's phase can be recovered by applying the
inverse of the source to its output. The resulting unit entry stays
inside the same native gate alphabet. -/
theorem clean_phase {W A : Type} [Fintype A] [DecidableEq W] [DecidableEq A]
    (p : Program W) (q : Program (W ⊕ A)) (z : ℂ) (hz : ‖z‖ = 1)
    (h : ∀ ψ, run q (cleanInput ψ) = z • cleanInput (run p ψ)) :
    ∃ k : Fin 8, z = eighthRoot^k.val := by
  let r := q ++ parallel (Inverse.program p) ([] : Program A)
  let zero : W ⊕ A → Bool := fun _ => false
  have bin : basis zero = cleanInput (basis (fun _ : W => false)) := by
    rw [clean_tensor,show zero = Sum.elim (fun _ : W => false) (fun _ : A => false) from by
      funext i
      cases i <;> rfl,tensor_basis]
  have act : run r (basis zero) = z • basis zero := by
    rw [show r = _ from rfl,bin,run_append,h,Manuscript.run_smul,logical_action,Inverse.cancel]
  have val : run r (basis zero) zero = z := by
    rw [act]
    simp [basis,Pi.smul_apply,smul_eq_mul]
  have norm : ‖run r (basis zero) zero‖ = 1 := val ▸ hz
  obtain ⟨k,hk⟩ := unit_basis_entry r zero zero norm
  rw [val] at hk
  exact ⟨k,hk⟩

open Paper.Composition (Register) in
/-- Return one additional zeroed phase wire. The correction runs in
parallel, so the original depth cap is retained whenever it is at
least 16. -/
theorem clean_phase_exact {W A : Type} [Fintype A] [DecidableEq W] [DecidableEq A]
    (p : Program W) (q : Program (W ⊕ A)) (h : Clean q (run p)) :
    ∃ r : Program (W ⊕ (A ⊕ Unit)), depth r ≤ max (depth q) 16 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (run p ψ) := by
  obtain ⟨z,hz,hq⟩ := h
  obtain ⟨k,hk⟩ := clean_phase p q z hz hq
  let e := Equiv.sumAssoc W A Unit
  let b := CliffordPhase.phaseProgram (8-k.val)
  let t := parallel q b
  refine ⟨t.map (Layer.rename e.toEmbedding),?_,fun ψ => ?_⟩
  · rw [show depth (t.map _) = depth t from List.length_map _,show t = _ from rfl,parallel_depth]
    have bound : depth b ≤ 16 := by
      simp [b,CliffordPhase.phaseProgram,serial,depth,xGate,zGate]
      omega
    exact max_le_max le_rfl bound
  · rw [← nested_input (A := A) (B := Unit) ψ,rename_run,clean_tensor (A := Unit),
      show t = _ from rfl,parallel_run,CliffordPhase.phaseProgram_act,hq,hk]
    have phase : eighthRoot^k.val * eighthRoot^(8-k.val) = 1 := by
      rw [← pow_add,show k.val+(8-k.val)=8 by omega,root_eight]
    have scalar : tensor (eighthRoot^k.val • cleanInput (A := A) (run p ψ))
        (eighthRoot^(8-k.val) • basis (fun _ : Unit => false)) =
        tensor (cleanInput (A := A) (run p ψ)) (basis (fun _ : Unit => false)) := by
      funext x
      simp only [tensor,Pi.smul_apply,smul_eq_mul]
      rw [show ∀ a b c d : ℂ, a*b*(c*d) = (a*c)*(b*d) by intros; ring,phase,one_mul]
    rw [scalar,← clean_tensor,nested_input]

end
end DepthReduction.Exact.NativeScalar
