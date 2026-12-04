module

public import DepthReduction.Exact.NSYReplacement

/-! # Phase-exact native control and physical LCU composition -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank
open SmallRegister
open SmallRegister.GuardedNative (Bit)
open SmallRegister.ControlledPauliBlock (controlledMap)
open SmallRegister.IntervalSelect (dispatch)
open Paper.Composition (Register)

noncomputable section

/-- Native H, S, T, CNOT and fanout have one uniform controlled-gate
compiler. Its identity arm and active arm have the same unit phase. -/
theorem exact_ctrl_gates :
    ∃ B K : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (g : Gate V),
      ∃ (R : Register) (p : Program ((V ⊕ Bit) ⊕ R.Wire)),
        depth p ≤ K ∧ Fintype.card R.Wire ≤ Fintype.card V*B+1 ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput (controlledMap g.linear ψ) := by
  obtain ⟨B,h⟩ := NSYReplacement.native_controlled_gate_family
  exact ⟨B,_,h⟩

private def flip {V : Type} [DecidableEq V] (x : V ⊕ Bit → Bool) : V ⊕ Bit → Bool :=
  Function.update x (.inr 0) (!x (.inr 0))

private theorem flip_left {V : Type} [DecidableEq V] (x : V ⊕ Bit → Bool) :
    flip x ∘ Sum.inl = x ∘ Sum.inl := by
  funext i
  simp [flip,Function.update_of_ne]

private theorem flip_right {V : Type} [DecidableEq V] (a : Bit → Bool) (x : V → Bool) :
    flip (Sum.elim x a) = Sum.elim x (fun j => !a j) := by
  funext i
  rcases i with i|i
  · simp [flip,Function.update_of_ne]
  · have eq : i = 0 := Subsingleton.elim _ _
    subst i
    simp [flip]

private theorem flip_twice {V : Type} [DecidableEq V] (x : V ⊕ Bit → Bool) : flip (flip x) = x := by
  simp [flip,Function.update_idem]

private theorem controlled_apply {V : Type} (F : Ket V →ₗ[ℂ] Ket V)
    (ψ : Ket (V ⊕ Bit)) (x : V ⊕ Bit → Bool) :
    controlledMap F ψ x =
      if x (.inr 0) then F (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) else ψ x := rfl

private theorem flip_flag {V : Type} [DecidableEq V] (x : V ⊕ Bit → Bool) :
    flip x ∘ Sum.inr = fun i => !x (.inr i) := by
  funext i
  have eq : i = 0 := Subsingleton.elim _ _
  subst i
  simp [flip]

private theorem binary_dispatch {V : Type} [DecidableEq V]
    (F G : Ket V →ₗ[ℂ] Ket V) (ψ : Ket (V ⊕ Bit)) :
    controlledMap G (controlledMap F (ψ ∘ flip) ∘ flip) =
      dispatch (fun a => if a 0 then G else F) ψ := by
  funext x
  by_cases h : x (.inr 0) = true
  · have slice : Spectator.slice (controlledMap F (ψ ∘ flip) ∘ flip) (x ∘ Sum.inr) =
        Spectator.slice ψ (x ∘ Sum.inr) := by
      funext y
      let v := Sum.elim y (x ∘ Sum.inr)
      have vflag : flip v (.inr 0) = false := by simp [v,flip,h]
      change controlledMap F (ψ ∘ flip) (flip v) = ψ v
      simp only [controlled_apply,vflag,Bool.false_eq_true,ite_false,Function.comp_apply,flip_twice]
    simp only [controlled_apply,dispatch,Function.comp_apply,h,ite_true,slice]
  · have off : x (.inr 0) = false := Bool.eq_false_iff.mpr h
    have on : flip x (.inr 0) = true := by simp [flip,off]
    have slice : Spectator.slice (ψ ∘ flip) (flip x ∘ Sum.inr) =
        Spectator.slice ψ (x ∘ Sum.inr) := by
      funext y
      simp only [Spectator.slice, Function.comp_apply,flip_right,flip_flag,Bool.not_not]
      rfl
    simp only [controlled_apply,dispatch,Function.comp_apply,off,Bool.false_eq_true,ite_false]
    simp only [on,ite_true,flip_left,slice]

/-- Binary SELECT of two native circuits, with phase one on both arms
and disjoint clean guard work. The exact action is on arbitrary joint
kets of the address and data. -/
theorem exact_binary_select_ct :
    ∃ B K : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (p q : Program V),
      ∃ (R : Register) (t : Program ((V ⊕ Bit) ⊕ R.Wire)),
        depth t ≤ (depth p+depth q)*K+8 ∧
        Fintype.card R.Wire ≤ ((p++q).map (fun l => l.gates.length)).sum*(Fintype.card V*B+2) ∧
        ∀ ψ, run t (cleanInput ψ) = cleanInput
          (dispatch (fun a => if a 0 then linearRun q else linearRun p) ψ) := by
  obtain ⟨B,T⟩ := NSYReplacement.compile_exact_native_program
  let K := max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) + 2
  refine ⟨B,K,fun {V} _ _ p q => ?_⟩
  obtain ⟨A,u,du,wu,hu⟩ := T p
  obtain ⟨R,v,dv,wv,hv⟩ := T q
  let x : Program (V ⊕ Bit) := serial (xGate (.inr 0))
  let x' := parallel x ([] : Program A.Wire)
  have f (ψ : Ket (V ⊕ Bit)) : run x ψ = ψ ∘ flip := by
    funext a
    rw [run_serial,xGate_act]
    rfl
  have g (ψ : Ket (V ⊕ Bit)) : run x' (cleanInput ψ) = cleanInput (ψ ∘ flip) := by
    rw [logical_action,f]
  have act (ψ : Ket (V ⊕ Bit)) : run (x'++u++x') (cleanInput ψ) =
      cleanInput (controlledMap (linearRun p) (ψ ∘ flip) ∘ flip) := by
    rw [run_append,run_append,g,hu,g]
  have dx : depth x' = 4 := by
    rw [show x' = _ from rfl,parallel_depth]
    rfl
  refine ⟨A.sum R,onSharedData (x'++u++x') v,?_,?_,?_⟩
  · rw [onSharedData_depth]
    simp only [depth,List.length_append] at *
    rw [Nat.add_mul]
    dsimp only [K]
    omega
  · change Fintype.card (A.Wire ⊕ R.Wire) ≤ _
    rw [Fintype.card_sum,List.map_append,List.sum_append,Nat.add_mul]
    exact Nat.add_le_add wu wv
  · intro ψ
    rw [onSharedData_exact _ _ _ _ act hv,binary_dispatch]

/-- Replace a supplied SELECT between preparation and unpreparation.
The selector's own clean work is kept separate from the address. -/
def lcuProgram {V A R : Type} [DecidableEq V] [DecidableEq A] [DecidableEq R]
    (prepare : Program A) (select : Program ((V ⊕ A) ⊕ R)) :
    Program (V ⊕ (A ⊕ R)) :=
  let pre := parallel (parallel ([] : Program V) prepare) ([] : Program R)
  let post := parallel (parallel ([] : Program V) (Inverse.program prepare)) ([] : Program R)
  (pre++select++post).map (Layer.rename (Equiv.sumAssoc V A R).toEmbedding)

/-- Exact PREPARE-SELECT-unprepare block identity on arbitrary data
kets. The encoder is the actual prepared address ket, so unequal
weights and complex address amplitudes are included. -/
theorem exact_lcu_block {V R : Type} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
    {n : ℕ} (prepare : Program (Fin n)) (select : Program ((V ⊕ Fin n) ⊕ R))
    (branches : (Fin n → Bool) → Ket V →ₗ[ℂ] Ket V)
    (sel : ∀ ψ, run select (cleanInput ψ) = cleanInput (dispatch branches ψ)) :
    let χ := run prepare (basis fun _ => false)
    depth (lcuProgram prepare select) = depth select+5*depth prepare ∧
    ∀ ψ : Ket V, FreshBlocks.block (run (lcuProgram prepare select)) ψ =
      ∑ a : Fin n → Bool, (star (χ a)*χ a) • branches a ψ := by
  let χ := run prepare (basis fun _ => false)
  let pre := parallel ([] : Program V) prepare
  let post := parallel ([] : Program V) (Inverse.program prepare)
  let e := Equiv.sumAssoc V (Fin n) R
  constructor
  · unfold lcuProgram
    simp only [depth,List.length_map,List.length_append]
    change depth (parallel pre ([] : Program R)) + depth select + depth (parallel post ([] : Program R)) = _
    simp only [parallel_depth,pre,post,show depth ([] : Program V) = 0 from rfl,
      show depth ([] : Program R) = 0 from rfl,Nat.zero_le,max_eq_left,max_eq_right,Inverse.depth_program]
    simp only [depth]
    omega
  · intro ψ
    have start : run pre (cleanInput ψ) = tensor ψ χ := by
      rw [clean_tensor,parallel_run,run_nil]
    have slice (a : Fin n → Bool) : Spectator.slice (tensor ψ χ) a = χ a • ψ := by
      funext x
      simp [Spectator.slice,tensor,Pi.smul_apply,smul_eq_mul,mul_comm]
    have addr (x : V → Bool) (a : Fin n → Bool) :
        Spectator.rightSlice (dispatch branches (tensor ψ χ)) x a = χ a * branches a ψ x := by
      change branches a (Spectator.slice (tensor ψ χ) a) x = _
      rw [slice,map_smul]
      rfl
    funext x
    change run (lcuProgram prepare select) (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
    rw [← nested_input (A := Fin n) (B := R) ψ]
    unfold lcuProgram
    rw [rename_run,run_append,run_append,logical_action,start,sel,logical_action]
    have char : Sum.elim x (fun _ : Fin n ⊕ R => false) ∘ e =
        Sum.elim (Sum.elim x (fun _ : Fin n => false)) (fun _ : R => false) := by
      funext i
      rcases i with (i|i)|i <;> rfl
    change cleanInput (A := R) (run post (dispatch branches (tensor ψ χ)))
      (Sum.elim x (fun _ => false) ∘ e) = _
    rw [char]
    change (if ∀ _ : R, false = false then
      (run post (dispatch branches (tensor ψ χ))) (Sum.elim x (fun _ => false)) else 0) = _
    rw [ite_eq_left (fun _ => rfl)]
    change Spectator.rightSlice (run post (dispatch branches (tensor ψ χ))) x (fun _ => false) = _
    rw [show post = _ from rfl,Spectator.parallel_right_slice,HTHProjection.inverse_zero_row]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,addr,χ]
    apply Finset.sum_congr rfl
    intro a _
    ring

end
end DepthReduction.Exact.Select
