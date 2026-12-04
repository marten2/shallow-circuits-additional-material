module

public import DepthReduction.CliffordInverse
public import DepthReduction.Manuscript.Basic
public import DepthReduction.PassComposition

/-! # Exact phase tracking for depth reduction of native Cliffords -/

@[expose] public section

namespace DepthReduction.Exact.CliffordPhase

open Circuit NativeBank

noncomputable section

private def gaussian (a b : ℤ) : ℂ := (a : ℂ) + (b : ℂ)*Complex.I

private def integral : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = gaussian a b}
  zero_mem' := ⟨0,0,by simp [gaussian]⟩
  one_mem' := ⟨1,0,by simp [gaussian]⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by simp only [gaussian,Int.cast_add]; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by simp only [gaussian,Int.cast_neg]; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-b*d,a*d+b*c,?_⟩
    simp only [gaussian,Int.cast_add,Int.cast_mul,Int.cast_sub]
    linear_combination ((a : ℂ)*0+(b : ℂ)*(d : ℂ))*Complex.I_sq

private theorem i_integral : Complex.I ∈ integral := ⟨0,1,by simp [gaussian]⟩

private def hCount {W : Type} [DecidableEq W] (gs : List (Gate W)) :=
  gs.countP (fun g => match g with | .H _ => true | _ => false)

/-- Every amplitude has a Gaussian-integer numerator with the same
denominator, determined by the total count of physical Hadamards. -/
private theorem clifford_amplitude {W : Type} [DecidableEq W] (gs : List (Gate W))
    (cl : ∀ g ∈ gs, ∀ i, g ≠ .T i) (ψ : Ket W) (integer : ∀ x, ψ x ∈ integral)
    (x : W → Bool) : ∃ z ∈ integral, sweep gs ψ x = Slots.scale^(hCount gs)*z := by
  induction gs generalizing ψ x with
  | nil => exact ⟨ψ x,integer x,by simp [hCount]⟩
  | cons g gs ih =>
    have rest : ∀ g ∈ gs, ∀ i, g ≠ .T i := fun g h => cl g (List.mem_cons_of_mem _ h)
    have head (i : W) : g ≠ .T i := cl _ (List.mem_cons_self ..) i
    cases g with
    | T i => exact (head i rfl).elim
    | H i =>
      let f (w : W → Bool) := ψ (Function.update w i false) +
        Slots.phase (w i) * ψ (Function.update w i true)
      have fn : ∀ w, f w ∈ integral := by
        intro w
        apply integral.add_mem (integer _) (integral.mul_mem _ (integer _))
        cases h : w i
        · simp [Slots.phase]
        · simp [Slots.phase]
      obtain ⟨z,hz,act⟩ := ih rest f fn x
      refine ⟨z,hz,?_⟩
      have e : (Gate.H i).act ψ = Slots.scale • f := rfl
      rw [sweep_cons,e,← run_serial,← linearRun_apply,map_smul,linearRun_apply,run_serial]
      simp only [Pi.smul_apply,smul_eq_mul,act,hCount,List.countP_cons,ite_true,pow_succ]
      ring
    | S i =>
      have hn : ∀ w, (Gate.S i).act ψ w ∈ integral := by
        intro w
        cases h : w i
        · simpa [Gate.act,h] using integer w
        · simpa [Gate.act,h] using integral.mul_mem i_integral (integer w)
      simpa only [sweep_cons,hCount,List.countP_cons,Bool.false_eq_true,ite_false,add_zero] using
        ih rest ((Gate.S i).act ψ) hn x
    | cnot i j h =>
      simpa only [sweep_cons,hCount,List.countP_cons,Bool.false_eq_true,ite_false,add_zero] using
        ih rest ((Gate.cnot i j h).act ψ) (fun w => integer _) x
    | fanout i js h =>
      simpa only [sweep_cons,hCount,List.countP_cons,Bool.false_eq_true,ite_false,add_zero] using
        ih rest ((Gate.fanout i js h).act ψ) (fun w => integer _) x

private theorem square_emod_two (a : ℤ) : a^2 % 2 = a%2 := by
  rw [pow_two,Int.mul_emod]
  have lo := Int.emod_nonneg a (by decide : (2 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 2)
  generalize a % 2 = b at *
  interval_cases b <;> decide

/-- Dividing a Gaussian integer of even norm by 1+i divides its squared
norm by two. Repetition leaves a Gaussian unit. -/
private theorem gaussian_unit (h : ℕ) (a b : ℤ) (norm : a^2+b^2 = 2^h) :
    ∃ k : Fin 8, Slots.scale^h * gaussian a b = eighthRoot^k.val := by
  induction h generalizing a b with
  | zero =>
    simp only [pow_zero,one_mul] at norm ⊢
    have al : -1 ≤ a := by nlinarith
    have ah : a ≤ 1 := by nlinarith
    have bl : -1 ≤ b := by nlinarith
    have bh : b ≤ 1 := by nlinarith
    interval_cases a <;> interval_cases b <;> norm_num at norm
    · exact ⟨4,by simp [gaussian,root_four]⟩
    · exact ⟨6,by simp [gaussian, show eighthRoot^6 = -Complex.I from by
          rw [show (6 : ℕ) = 4+2 by decide,pow_add,root_four,root_sq]; ring]⟩
    · exact ⟨2,by simp [gaussian,root_sq]⟩
    · exact ⟨0,by simp [gaussian]⟩
  | succ h ih =>
    have total : a^2+b^2 = 2^h*2 := norm.trans (pow_succ 2 h)
    have mod : (a%2+b%2)%2 = 0 := by
      rw [← square_emod_two a,← square_emod_two b,← Int.add_emod,total]
      omega
    let c := (a+b)/2
    let d := (b-a)/2
    have sa : a = c-d := by
      dsimp [c,d]
      omega
    have sb : b = c+d := by
      dsimp [c,d]
      omega
    have small : c^2+d^2 = 2^h := by
      rw [sa,sb] at total
      nlinarith only [total]
    obtain ⟨k,hk⟩ := ih c d small
    refine ⟨⟨(k.val+1)%8,Nat.mod_lt _ (by decide)⟩,?_⟩
    have factor : gaussian a b = gaussian c d * (1+Complex.I) := by
      rw [sa,sb]
      simp only [gaussian,Int.cast_add,Int.cast_sub]
      linear_combination -(d : ℂ)*Complex.I_sq
    calc
      _ = (Slots.scale^h*gaussian c d)*eighthRoot := by rw [factor,pow_succ,eighthRoot]; ring
      _ = eighthRoot^(k.val+1) := by rw [hk,pow_succ]
      _ = _ := root_pow_eq (by simp)

private theorem unit_amplitude (h : ℕ) (z : ℂ) (hz : z ∈ integral)
    (norm : ‖Slots.scale^h*z‖ = 1) : ∃ k : Fin 8, Slots.scale^h*z = eighthRoot^k.val := by
  obtain ⟨a,b,rfl⟩ := hz
  have ss : Complex.normSq Slots.scale = 1/2 := by
    rw [show Slots.scale = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by simp [Slots.scale],Complex.normSq_ofReal]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have gnorm : Complex.normSq (gaussian a b) = ((a^2+b^2 : ℤ) : ℝ) := by
    simp [gaussian,Complex.normSq_apply,pow_two]
  have eq := Complex.sq_norm (Slots.scale^h * gaussian a b)
  rw [norm,one_pow,Complex.normSq_mul,map_pow,ss,gnorm,one_div,inv_pow] at eq
  have rr : ((a^2+b^2 : ℤ) : ℝ) = (2:ℝ)^h := by
    field_simp at eq
    exact eq.symm
  exact gaussian_unit h a b (by exact_mod_cast rr)


private theorem noT_append {W : Type} [DecidableEq W] {p q : Program W}
    (hp : GeneralClifford.IsClifford p) (hq : GeneralClifford.IsClifford q) :
    GeneralClifford.IsClifford (p++q) := by
  intro l hl
  exact (List.mem_append.mp hl).elim (hp l) (hq l)

private theorem noT_inverse {W : Type} [DecidableEq W] (p : Program W)
    (hp : GeneralClifford.IsClifford p) : GeneralClifford.IsClifford (Inverse.program p) := by
  induction p with
  | nil => exact hp
  | cons l p ih =>
    rw [Inverse.program]
    apply noT_append (ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)))
    have correction (last : Bool) (g : Gate W)
        (hg : g ∈ (Inverse.correctionLayer (Inverse.reversed l) last).gates) (i : W) :
        g ≠ .T i := by
      obtain ⟨src,_,hs⟩ := List.mem_filterMap.mp hg
      cases src <;> cases last <;> simp [Inverse.corrector] at hs <;> simp [← hs]
    intro k hk g hg i
    simp only [Inverse.layer,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl
    · exact correction false g hg i
    · exact correction false g hg i
    · exact correction true g hg i
    · exact hp l (by simp) g (List.mem_reverse.mp hg) i

/-- The scalar between two native Clifford circuits lies among the
eighth roots of unity. This uses their physical gate alphabet only. -/
theorem phase_power {W : Type} [DecidableEq W] (p q : Program W)
    (hp : GeneralClifford.IsClifford p) (hq : GeneralClifford.IsClifford q)
    (z : ℂ) (hz : ‖z‖ = 1) (he : ∀ ψ, run q ψ = z • run p ψ) :
    ∃ k : Fin 8, z = eighthRoot^k.val := by
  let r := q ++ Inverse.program p
  let zero : W → Bool := fun _ => false
  have rr : run r (basis zero) = z • basis zero := by
    rw [show r = _ from rfl,run_append,he,← linearRun_apply,map_smul,linearRun_apply,Inverse.cancel]
  have cl := noT_append hq (noT_inverse p hp)
  have oracle (g : Gate W) (hg : g ∈ r.flatMap Layer.gates) : ∀ i, g ≠ .T i := by
    obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp hg
    exact cl l hl g h
  have integral_basis (w : W → Bool) : basis zero w ∈ integral := by
    by_cases h : w = zero
    · simp [basis,h,integral.one_mem]
    · simp [basis,h,integral.zero_mem]
  obtain ⟨c,hc,val⟩ := clifford_amplitude _ oracle _ integral_basis zero
  rw [← HadamardFree.flatten_run,rr] at val
  have cval : z = Slots.scale^(hCount (r.flatMap Layer.gates))*c := by
    simpa [Pi.smul_apply,smul_eq_mul,basis] using val
  rw [cval] at hz ⊢
  exact unit_amplitude _ c hc hz

private theorem serial_noT {W : Type} [DecidableEq W] (ls : List (Gate W))
    (h : ∀ g ∈ ls, ∀ i, g ≠ .T i) : GeneralClifford.IsClifford (serial ls) := by
  intro l hl g hg i
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  exact h _ (List.mem_singleton.mp hg ▸ hv) i

private theorem factors_noT {n : ℕ} (f : CliffordFactor.Factors n) :
    ∀ g ∈ f.gates, ∀ i, g ≠ .T i := by
  simp only [CliffordFactor.Factors.gates,List.mem_append]
  have h (a : Fin n → Bool) (g : Gate (Fin n))
      (hg : g ∈ (CliffordFactor.hadamardLayer a).gates) : ∀ i, g ≠ .T i := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg
    simp
  intro g hg i
  rcases hg with ((hg|hg)|hg)|hg
  · exact h _ _ hg i
  · have h := f.aOK g hg
    cases g <;> simp_all [ExteriorClifford.allowed]
  · exact h _ _ hg i
  · have h := f.bOK g hg
    cases g <;> simp_all [ExteriorClifford.allowed]

private theorem pauli_noT {n : ℕ} (x z : Fin n → Bool) :
    GeneralClifford.IsClifford (NativePauli.program x z) := by
  have ok (k : NativePauli.Kind) (x : Fin n → Bool) :
      ∀ g ∈ (NativePauli.gates k x).gates, ∀ i, g ≠ .T i := by
    intro g hg i
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg
    cases k <;> simp [NativePauli.Kind.gate]
  intro l hl g hg i
  simp only [NativePauli.program,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ok _ _ g hg i

/-- Record the specific eighth-root phase used by the physical
Clifford compiler. It can then be corrected before coherent control. -/
theorem numbered_phase {n : ℕ} (p : Program (Fin n)) (hp : GeneralClifford.IsClifford p) :
    ∃ k : Fin 8, ∀ ψ, run (GeneralClifford.compile p hp) (cleanInput ψ) =
      eighthRoot^k.val • cleanInput (run p ψ) := by
  let s := GeneralClifford.synthesize p hp
  let v := NativePauli.program s.x s.z ++ serial s.factors.gates
  have vcl : GeneralClifford.IsClifford v :=
    noT_append (pauli_noT s.x s.z) (serial_noT _ (factors_noT _))
  have action (ψ : Ket (Fin n)) : run v ψ = s.phase • run p ψ := by
    rw [show v = _ from rfl,run_append,NativePauli.exact_action,run_serial,s.corrected]
  obtain ⟨k,eq⟩ := phase_power p v hp vcl s.phase s.unit_phase action
  refine ⟨k,fun ψ => ?_⟩
  change run (parallel (NativePauli.program s.x s.z) ([] : Program s.factors.Work) ++ s.factors.compile)
    (cleanInput ψ) = _
  rw [run_append,logical_action,NativePauli.exact_action,CliffordFactor.Factors.exact_action, s.corrected,eq,
    Manuscript.cleanInput_smul]

theorem finite_phase {W : Type} [Fintype W] [DecidableEq W]
    (p : Program W) (hp : GeneralClifford.IsClifford p) :
    ∃ k : Fin 8, ∀ ψ, run (GeneralClifford.compileW p hp) (cleanInput ψ) =
      eighthRoot^k.val • cleanInput (run p ψ) := by
  obtain ⟨k,h⟩ := numbered_phase (GeneralClifford.numbered p) (GeneralClifford.numbered_clifford hp)
  refine ⟨k,fun ψ => ?_⟩
  let e := Equiv.sumCongr (Fintype.equivFin W).symm (Equiv.refl (GeneralClifford.WorkW p hp))
  have transport (φ : Ket W) : relabel e (cleanInput (relabel (Fintype.equivFin W) φ)) =
      cleanInput φ := by
    funext x
    simp [e,relabel,cleanInput,Function.comp_def]
  have ren : run (GeneralClifford.numbered p) (relabel (Fintype.equivFin W) ψ) =
      relabel (Fintype.equivFin W) (run p ψ) := rename_run ..
  rw [GeneralClifford.compileW,← transport ψ,rename_run,h,ren]
  exact congrArg (eighthRoot^k.val • ·) (transport (run p ψ))

def phaseProgram (k : ℕ) : Program Unit :=
  serial (xGate () ++ List.replicate k (.T ()) ++ xGate ())

private theorem repeatT (k : ℕ) (φ : Ket Unit) (x : Unit → Bool) :
    sweep (List.replicate k (.T ())) φ x = (if x () then eighthRoot else 1)^k * φ x := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,sweep_cons,ih,pow_succ]
    simp only [Gate.act,mul_assoc]

theorem phaseProgram_act (k : ℕ) :
    run (phaseProgram k) (basis (fun _ : Unit => false)) =
      eighthRoot^k • basis (fun _ : Unit => false) := by
  rw [phaseProgram,run_serial,sweep_append,sweep_append]
  funext x
  rw [xGate_act,repeatT,xGate_act]
  have u : ∀ (i : Unit), i = () := fun i => Subsingleton.elim _ _
  have z : x = (fun _ : Unit => false) ↔ x () = false := ⟨fun h => congrFun h (), fun h => by
    funext i
    rwa [u i]⟩
  simp only [Function.update_self,Bool.not_not,Function.update_idem,Function.update_eq_self]
  cases h : x () <;> simp [h,z,basis]

/-- Phase-one depth reduction for a native Clifford. The eighth-root
correction uses one extra zeroed qubit and can run beside the existing
72-clock compiler. -/
theorem phase_exact_clifford {W : Type} [Fintype W] [DecidableEq W] (p : Program W)
    (hp : GeneralClifford.IsClifford p) :
    ∃ (R : Paper.Composition.Register) (q : Program (W ⊕ R.Wire)),
      depth q ≤ GeneralClifford.depthBound ∧
      Fintype.card (W ⊕ R.Wire) ≤ 69*Fintype.card W+86*(Fintype.card W)^2+1 ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (run p ψ) := by
  obtain ⟨k,act⟩ := finite_phase p hp
  obtain ⟨_,dep,wid⟩ := GeneralClifford.finite_depth_reduction p hp
  let A := GeneralClifford.WorkW p hp
  let R : Paper.Composition.Register := ⟨A ⊕ Unit,inferInstance,inferInstance⟩
  let e := Equiv.sumAssoc W A Unit
  let r := parallel (GeneralClifford.compileW p hp) (phaseProgram (8-k.val))
  refine ⟨R,r.map (Layer.rename e.toEmbedding),?_,?_,?_⟩
  · rw [show depth (r.map (Layer.rename e.toEmbedding)) = depth r from List.length_map _,
      show r = _ from rfl,parallel_depth]
    refine max_le dep ?_
    simp [phaseProgram,serial,depth,xGate,zGate,GeneralClifford.depthBound]
    omega
  · rw [show Fintype.card (W ⊕ R.Wire) = Fintype.card (W ⊕ A)+1 by
      simp [R,Fintype.card_sum,Nat.add_assoc]]
    exact Nat.add_le_add_right wid _
  · intro ψ
    rw [← nested_input (A := A) (B := Unit) ψ, rename_run,clean_tensor (A := Unit),
      show r = _ from rfl,parallel_run,phaseProgram_act,act]
    have c : eighthRoot^k.val * eighthRoot^(8-k.val) = 1 := by
      rw [← pow_add,show k.val+(8-k.val) = 8 by omega,root_eight]
    have changeTensor : tensor (eighthRoot^k.val • cleanInput (A := A) (run p ψ))
        (eighthRoot^(8-k.val) • basis (fun _ : Unit => false)) =
        tensor (cleanInput (A := A) (run p ψ)) (basis (fun _ : Unit => false)) := by
      funext x
      simp only [tensor,Pi.smul_apply,smul_eq_mul]
      conv_lhs => rw [show ∀ a b c d : ℂ, (a*b)*(c*d) = (a*c)*(b*d) by intros; ring,c,one_mul]
    rw [changeTensor,← clean_tensor,nested_input]

end
end DepthReduction.Exact.CliffordPhase
