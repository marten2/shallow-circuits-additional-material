module

public import DepthReduction.Exact.LCUContinuous

/-! # Projection phases on the entire QSVT signal register -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank GeneralizedParallel
open Paper.Composition (Register)
open SmallRegister.GuardedNative (Bit)

noncomputable section

variable {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]

/-- The test is on the old signal wires, which may be dirty. -/
def projectPhase (θ : ℝ) (ψ : Ket (L ⊕ A)) : Ket (L ⊕ A) := fun x =>
  (if ∀ a : A, x (.inr a) = false then Complex.exp (Complex.I*(θ : ℂ)) else 1) * ψ x

private def cclock {W : Type} [DecidableEq W] (g : CGate W) : CLayer W := ⟨[g],by simp⟩

private theorem cclock_action {W : Type} [DecidableEq W] (g : CGate W) (ψ : Ket W) :
    crun [cclock g] ψ = g.act ψ := rfl

/-- The zero test uses one flag. Complement the signal's projector
wires, write the test with an MCX, apply its phase, erase the test,
then restore the complemented wires. -/
theorem projectPhase_generalized (θ : ℝ) :
    ∃ p : CProgram ((L ⊕ A) ⊕ Bit), Generalized p ∧ cdepth p ≤ 15 ∧
      ∀ ψ, crun p (cleanInput ψ) = cleanInput (projectPhase θ ψ) := by
  let W := L ⊕ A
  let f := ofNative (parallel (flipWork (L := L) (A := A)) ([] : Program Bit))
  let hit : Finset (W ⊕ Bit) := Finset.univ.map ⟨fun a : A => .inl (.inr a),by
    intro a b eq
    exact Sum.inr.inj (Sum.inl.inj eq)⟩
  let b : W ⊕ Bit := .inr 0
  have fresh : b ∉ hit := by simp [hit,b]
  let g : CGate (W ⊕ Bit) := .mcx hit b fresh
  let middle := [cclock g] ++ [cclock (.phase b θ)] ++ [cclock g]
  let p := f ++ middle ++ f
  have fo : Generalized f := by
    intro l hl t ht
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    trivial
  have mo : Generalized middle := by
    intro l hl t ht
    simp only [middle,List.mem_append,List.mem_singleton] at hl
    rcases hl with (rfl|rfl)|rfl <;>
      obtain rfl := List.mem_singleton.mp ht <;> trivial
  have po : Generalized p := by
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact (List.mem_append.mp h).elim (fo l) (mo l)
    · exact fo l h
  let flip (x : W → Bool) : W → Bool := Sum.elim (x ∘ Sum.inl) (fun a => !x (.inr a))
  have fAct (ψ : Ket W) : crun f (cleanInput ψ) = cleanInput (ψ ∘ flip) := by
    rw [crun_ofNative,logical_action,flipWork_action]
  have midAct (ψ : Ket W) : crun middle (cleanInput ψ) =
      cleanInput (fun x => (if ∀ a : A, x (.inr a) = true then Complex.exp (Complex.I*(θ : ℂ)) else 1) * ψ x) := by
    have test (x : W ⊕ Bit → Bool) :
        (∀ i ∈ hit, x i = true) ↔ ∀ a : A, x (.inl (.inr a)) = true := by
      simp [hit,Finset.mem_map]
      rfl
    let move (x : W ⊕ Bit → Bool) :=
      Function.update x b (xor (x b) (decide (∀ a : A, x (.inl (.inr a)) = true)))
    have keeps (x : W ⊕ Bit → Bool) (w : W) : move x (.inl w) = x (.inl w) :=
      Function.update_of_ne (by simp [b]) ..
    have keepsTest (x : W ⊕ Bit → Bool) :
        (∀ a : A, move x (.inl (.inr a)) = true) ↔ ∀ a : A, x (.inl (.inr a)) = true := by
      simp only [keeps]
    have twice (x : W ⊕ Bit → Bool) : move (move x) = x := by
      unfold move
      simp only [show (∀ a : A,
        Function.update x b (xor (x b) (decide (∀ a : A, x (.inl (.inr a)) = true))) (.inl (.inr a)) = true) ↔
          ∀ a : A, x (.inl (.inr a)) = true from keepsTest x]
      rw [Function.update_self,Function.update_idem,Bool.xor_right_comm]
      simp
    funext x
    simp only [middle,crun_append,cclock_action,g,CGate.act,test]
    change (if move x b then Complex.exp (Complex.I*(θ : ℂ)) else 1) *
      cleanInput ψ (move (move x)) = _
    rw [twice]
    by_cases clean : ∀ i : Bit, x (.inr i) = false
    · have zero : x b = false := clean 0
      simp [move,zero,cleanInput,clean,Function.comp_def]
    · simp [cleanInput,clean]
  refine ⟨p,po,by rfl,fun ψ => ?_⟩
  change crun (f ++ middle ++ f) (cleanInput ψ) = _
  rw [crun_append,crun_append,fAct,midAct,fAct]
  congr 1
  funext x
  have twice : flip (flip x) = x := by
    funext i
    cases i <;> simp [flip,Function.comp_def]
  change (if ∀ a : A, flip x (.inr a) = true then Complex.exp (Complex.I*(θ : ℂ)) else 1) *
    ψ (flip (flip x)) = _
  rw [twice]
  simp [projectPhase,flip]

open AbsoluteCollapse in
/-- A physical native/phase implementation of the signal rotation.
Only its newly allocated work starts and ends at zero. -/
theorem projectPhase_native :
    ∃ C E : ℕ, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
      (θ : ℝ), ∃ (R : Register) (q : CProgram ((L ⊕ A) ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 736 ∧
        Fintype.card ((L ⊕ A) ⊕ R.Wire) ≤ C*(Fintype.card (L ⊕ A)+4)^E ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (projectPhase θ ψ) := by
  obtain ⟨P,Q,build⟩ := FastCollapse.generalized_736 15
  have poly : PolynomialWidth (fun n => P*(n+5)^Q+1) := by crt_poly
  obtain ⟨C,E,cap⟩ := poly
  refine ⟨C,E,fun {L A} _ _ _ _ θ => ?_⟩
  obtain ⟨p,po,pd,pa⟩ := projectPhase_generalized (L := L) (A := A) θ
  obtain ⟨S,s,so,sc,sd,_,sw⟩ := build p po pd
  let W := L ⊕ A
  let e := Equiv.sumAssoc W Bit S.Wire
  let t := cplace e.toEmbedding s
  have to' := nativePhase_place e.toEmbedding so
  have td : cdepth t ≤ 736 := (cplace_depth _ _).le.trans sd
  have pc : CClean p (projectPhase θ) := ⟨1,by simp,fun ψ => by simpa using pa ψ⟩
  have tc := nested_clean p s so pc sc
  obtain ⟨q,qo,qd,qa⟩ := remove_common_phase t to' _ tc
  let B : Register := ⟨Bit,inferInstance,inferInstance⟩
  let U : Register := ⟨Unit,inferInstance,inferInstance⟩
  refine ⟨(B.sum S).sum U,q,qo,qd.trans (max_le td (by omega)),?_,qa⟩
  have size : Fintype.card (W ⊕ (Bit ⊕ S.Wire)) +
      1 ≤ P*(Fintype.card W+5)^Q+1 := by
    rw [← Fintype.card_congr e]
    apply Nat.add_le_add_right
    have wbit : Fintype.card (W ⊕ Bit) = Fintype.card W+1 := by simp [Bit]
    rw [wbit] at sw
    exact sw.trans_eq (by congr 2)
  simpa [W,B,U,Register.sum,Fintype.card_sum,Nat.add_assoc] using size.trans (cap (Fintype.card W))

/-- Build the full ambient inverse of a native/phase signal at at
most eight times its depth. This works on the old dirty signal work. -/
theorem signal_inverse {W : Type} [Fintype W] [DecidableEq W]
    (u : CProgram W) (uo : NativePhase u) :
    ∃ v : CProgram W, NativePhase v ∧ cdepth v ≤ 8*cdepth u ∧
      (∀ ψ, crun v (crun u ψ) = ψ) ∧ (∀ ψ, crun u (crun v ψ) = ψ) := by
  obtain ⟨s,so,sd,sa⟩ := PhaseHoist.separate u uo
  obtain ⟨v,vo,vd,va⟩ := inverse_separated s so
  have cancel (ψ : Ket W) : crun v (crun u ψ) = ψ := by
    rw [← sa ψ,va]
  refine ⟨v,separated_nativePhase vo,by omega,cancel,fun ψ => ?_⟩
  let U := continuousUnitary u uo
  obtain ⟨ξ,hξ⟩ := U.surjective (WithLp.toLp 2 ψ)
  have run : crun u ξ.ofLp = ψ := by
    simpa only [U,continuousUnitary_apply,WithLp.ofLp_toLp] using congrArg WithLp.ofLp hξ
  rw [← run,cancel]

/-- Signal queries act on the full retained register. Projector phases
can test any specified subset, with the other wires held as spectators. -/
inductive SignalStep (W : Type) [DecidableEq W] where
  | forward
  | adjoint
  | projection (data test : Register) (layout : data.Wire ⊕ test.Wire ≃ W) (angle : ℝ)
  | native (p : CProgram W) (legal : NativePhase p)

def SignalStep.depthBudget {W : Type} [DecidableEq W] (D : ℕ) : SignalStep W → Prop
  | .native p _ => cdepth p ≤ D
  | _ => True

def SignalStep.action {W : Type} [DecidableEq W] (u v : CProgram W) :
    SignalStep W → Ket W → Ket W
  | .forward => crun u
  | .adjoint => crun v
  | .projection _ _ e θ => fun ψ => relabel e (projectPhase θ (relabel e.symm ψ))
  | .native p _ => crun p

def signalAction {W : Type} [DecidableEq W] (u v : CProgram W)
    (steps : List (SignalStep W)) (ψ : Ket W) : Ket W :=
  steps.foldl (fun ψ step => step.action u v ψ) ψ

/-- This certificate states the projected algebraic identity for the
particular signal, adjoint, and target transform. It keeps sequence
existence separate from physical circuit construction. -/
structure AdmissibleSignalSequence {V R : Type} [DecidableEq V] [DecidableEq R] [Fintype R]
    (u v : CProgram (V ⊕ R)) (k D : ℕ) (target : Ket V → Ket V) where
  steps : List (SignalStep (V ⊕ R))
  length_le : steps.length ≤ 6*k+2
  localDepth : ∀ g ∈ steps, g.depthBudget D
  block : ∀ ψ, FreshBlocks.block (signalAction u v steps) ψ = target ψ

private theorem clean_relabel {W V R : Type} [Fintype R] (e : W ≃ V) (ψ : Ket W) :
    relabel (Equiv.sumCongr e (Equiv.refl R)) (cleanInput ψ) =
      cleanInput (A := R) (relabel e ψ) := rfl

private theorem compile_step {W : Type} [DecidableEq W] [Fintype W]
    (u v : CProgram W) (uo : NativePhase u) (vo : NativePhase v)
    (D : ℕ) (du : cdepth u ≤ D) (dv : cdepth v ≤ D)
    (C E : ℕ) (P : ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
      (θ : ℝ), ∃ (R : Register) (q : CProgram ((L ⊕ A) ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 736 ∧
        Fintype.card ((L ⊕ A) ⊕ R.Wire) ≤ C*(Fintype.card (L ⊕ A)+4)^E ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (projectPhase θ ψ))
    (g : SignalStep W) (gd : g.depthBudget D) :
    ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
      NativePhase q ∧ cdepth q ≤ max D 736 ∧ Fintype.card R.Wire ≤ C*(Fintype.card W+4)^E ∧
      ∀ ψ, crun q (cleanInput ψ) = cleanInput (g.action u v ψ) := by
  have direct (p : CProgram W) (po : NativePhase p) (pd : cdepth p ≤ D) :
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ max D 736 ∧ Fintype.card R.Wire ≤ C*(Fintype.card W+4)^E ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ) := by
    let R : Register := ⟨Empty,inferInstance,inferInstance⟩
    refine ⟨R,cplace Function.Embedding.inl p,nativePhase_place _ po,?_,by simp [R],
      crun_idle_clean p po⟩
    rw [cplace_depth]
    exact pd.trans (le_max_left ..)
  cases g with
  | forward => exact direct u uo du
  | adjoint => exact direct v vo dv
  | native p po => exact direct p po gd
  | projection L A layout θ =>
    obtain ⟨R,p,po,pd,pw,pa⟩ := P (L := L.Wire) (A := A.Wire) θ
    let e := Equiv.sumCongr layout (Equiv.refl R.Wire)
    refine ⟨R,cplace e.toEmbedding p,nativePhase_place _ po,?_,?_,fun ψ => ?_⟩
    · rw [cplace_depth]
      exact pd.trans (le_max_right ..)
    · simp only [Fintype.card_sum (α := L.Wire ⊕ A.Wire),Fintype.card_congr layout] at pw
      omega
    · let ξ := relabel layout.symm ψ
      have hξ : relabel layout ξ = ψ := by
        funext x
        simp [ξ,relabel,Function.comp_def]
      rw [← hξ,← clean_relabel layout ξ,crun_place_equiv _ _ po,pa,clean_relabel]
      rw [hξ]
      rfl

/-- Physically realize a schedule with linear depth and a fresh
polynomial-size workspace for each step. -/
theorem compile_signal_sequence :
    ∃ C E : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (D : ℕ)
      (u v : CProgram W), NativePhase u → NativePhase v → cdepth u ≤ D → cdepth v ≤ D →
      ∀ steps : List (SignalStep W), (∀ g ∈ steps, g.depthBudget D) →
      ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ max D 736 * steps.length ∧
        Fintype.card R.Wire ≤ steps.length*(C*(Fintype.card W+4)^E) ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (signalAction u v steps ψ) := by
  obtain ⟨C,E,P⟩ := projectPhase_native
  refine ⟨C,E,fun {W} _ _ D u v uo vo du dv steps => ?_⟩
  induction steps with
  | nil => exact fun _ => ⟨⟨Empty,inferInstance,inferInstance⟩,[],nativePhase_ofNative [],
      Nat.zero_le _,by simp,fun _ => rfl⟩
  | cons g gs ih =>
    intro depths
    obtain ⟨R,r,ro,rd,rw,ra⟩ := compile_step u v uo vo D du dv C E P g
      (depths g List.mem_cons_self)
    obtain ⟨T,t,to',td,tw,ta⟩ := ih (fun g h => depths g (List.mem_cons_of_mem _ h))
    refine ⟨R.sum T,cserial r t,cserial_supported _ _ ro to',?_,?_,fun ψ => ?_⟩
    · rw [cserial_depth,List.length_cons,Nat.mul_succ]
      exact (Nat.add_le_add rd td).trans_eq (Nat.add_comm ..)
    · change Fintype.card (R.Wire ⊕ T.Wire) ≤ _
      rw [Fintype.card_sum,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add rw tw).trans_eq (Nat.add_comm ..)
    · exact cserial_exact_at _ _ ro to' _ _ _ (ra ψ) (ta _)

private theorem project_retained {V R S : Type} [Fintype R] [Fintype S]
    [DecidableEq V] [DecidableEq R] [DecidableEq S]
    (q : CProgram ((V ⊕ R) ⊕ S)) (qo : NativePhase q) (f : Ket (V ⊕ R) → Ket (V ⊕ R))
    (qa : ∀ ψ, crun q (cleanInput ψ) = cleanInput (f ψ)) (ψ : Ket V) :
    FreshBlocks.block (crun (cplace (Equiv.sumAssoc V R S).toEmbedding q)) ψ =
      FreshBlocks.block f ψ := by
  funext x
  change crun (cplace (Equiv.sumAssoc V R S).toEmbedding q) (cleanInput ψ)
    (Sum.elim x (fun _ => false)) = _
  rw [← nested_input (A := R) (B := S) ψ,crun_place_equiv _ _ qo,qa]
  change cleanInput (A := S) (f (cleanInput ψ))
     (Sum.elim x (fun _ : R ⊕ S => false) ∘ Equiv.sumAssoc V R S) = _
  have chart : Sum.elim x (fun _ : R ⊕ S => false) ∘ Equiv.sumAssoc V R S =
      Sum.elim (Sum.elim x (fun _ : R => false)) (fun _ : S => false) := by
    funext i
    rcases i with (i|i)|i <;> rfl
  rw [chart]
  simp [cleanInput,FreshBlocks.block,FreshBlocks.projectZero]

/-- Extract the certified transformed block after the full signal
schedule. Old signal workspace is only projected at the end. -/
theorem certified_qsvt :
    ∃ C E : ℕ, ∀ {V R : Type} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
      (k D : ℕ) (u v : CProgram (V ⊕ R)) (target : Ket V → Ket V),
      NativePhase u → NativePhase v → cdepth u ≤ D → cdepth v ≤ D →
      (∀ ψ, crun v (crun u ψ) = ψ) → ∀ cert : AdmissibleSignalSequence u v k D target,
      ∃ (S : Register) (q : CProgram ((V ⊕ R) ⊕ S.Wire)),
        NativePhase q ∧ cdepth q ≤ max D 736*(6*k+2) ∧
        Fintype.card S.Wire ≤ (6*k+2)*(C*(Fintype.card (V ⊕ R)+4)^E) ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (signalAction u v
          cert.steps ψ)) ∧
        ∀ ψ, FreshBlocks.block (crun (cplace (Equiv.sumAssoc V R S.Wire).toEmbedding q)) ψ =
          target ψ := by
  obtain ⟨C,E,build⟩ := compile_signal_sequence
  refine ⟨C,E,fun {V R} _ _ _ _ k D u v target uo vo du dv _ cert => ?_⟩
  obtain ⟨S,q,qo,qd,qw,qa⟩ := build D u v uo vo du dv cert.steps cert.localDepth
  refine ⟨S,q,qo,qd.trans (Nat.mul_le_mul_left _ cert.length_le),
    qw.trans (Nat.mul_le_mul_right _ cert.length_le),qa,fun ψ => ?_⟩
  exact (project_retained q qo _ qa ψ).trans (cert.block ψ)

open AbsoluteCollapse in
/-- For each fixed degree and signal depth, compress the whole
certified schedule at once. The compression phase is corrected
before taking the block, so the matrix entries remain exact. -/
theorem certified_qsvt_736 (k D : ℕ) :
    ∃ B F : ℕ, ∀ {V R : Type} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
      (u v : CProgram (V ⊕ R)) (target : Ket V → Ket V),
      NativePhase u → NativePhase v → cdepth u ≤ D → cdepth v ≤ D →
      (∀ ψ, crun v (crun u ψ) = ψ) → ∀ cert : AdmissibleSignalSequence u v k D target,
      ∃ (S : Register) (q : CProgram ((V ⊕ R) ⊕ S.Wire)),
        NativePhase q ∧ cdepth q ≤ 736 ∧
        Fintype.card ((V ⊕ R) ⊕ S.Wire) ≤ B*(Fintype.card (V ⊕ R)+4)^F ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (signalAction u v cert.steps ψ)) ∧
        ∀ ψ, FreshBlocks.block (crun (cplace (Equiv.sumAssoc V R S.Wire).toEmbedding q)) ψ =
          target ψ := by
  obtain ⟨C,E,build⟩ := compile_signal_sequence
  obtain ⟨P,Q,fast⟩ := FastCollapse.native_phase_736 (max D 736*(6*k+2))
  let width (n : ℕ) := P*(n+(6*k+2)*(C*(n+4)^E)+4)^Q+1
  have poly : PolynomialWidth width := by unfold width; crt_poly
  obtain ⟨B,F,cap⟩ := poly
  refine ⟨B,F,fun {V R} _ _ _ _ u v target uo vo du dv _ cert => ?_⟩
  let W := V ⊕ R
  obtain ⟨A,p,po,pd,pw,pa⟩ := build D u v uo vo du dv cert.steps cert.localDepth
  obtain ⟨T,r,ro,rc,rd,_,rw⟩ := fast p po (pd.trans (Nat.mul_le_mul_left _ cert.length_le))
  let e := Equiv.sumAssoc W A.Wire T.Wire
  let s := cplace e.toEmbedding r
  have so := nativePhase_place e.toEmbedding ro
  have sd : cdepth s ≤ 736 := (cplace_depth _ _).le.trans rd
  have pc : CClean p (signalAction u v cert.steps) := ⟨1,by simp,fun ψ => by simpa using pa ψ⟩
  have sc := nested_clean p r ro pc rc
  obtain ⟨q,qo,qd,qa⟩ := remove_common_phase s so _ sc
  let U : Register := ⟨Unit,inferInstance,inferInstance⟩
  let S := (A.sum T).sum U
  refine ⟨S,q,qo,qd.trans (max_le sd (by omega)),?_,qa,fun ψ => ?_⟩
  · have size : Fintype.card (W ⊕ S.Wire) = Fintype.card ((W ⊕ A.Wire) ⊕ T.Wire)+1 := by
      simp [S,U,Register.sum,Fintype.card_sum,Nat.add_assoc]
    rw [size]
    refine (Nat.add_le_add_right rw 1).trans (?_ : _ ≤ width (Fintype.card W)) |>.trans (cap _)
    unfold width
    have w := pw.trans (Nat.mul_le_mul_right _ cert.length_le)
    have sizeA : Fintype.card (W ⊕ A.Wire) ≤ Fintype.card W+(6*k+2)*(C*(Fintype.card W+4)^E) := by
      rw [Fintype.card_sum]
      exact Nat.add_le_add_left w _
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right sizeA 4) _)) 1
  · exact (project_retained q qo _ qa ψ).trans (cert.block ψ)

end
end DepthReduction.Exact.Select
