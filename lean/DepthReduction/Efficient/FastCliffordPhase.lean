module

public import DepthReduction.ExteriorClifford
public import DepthReduction.GraphPhase
public import DepthReduction.Spectator

/-! # Five clocks for compressed Clifford phases

Each active pair contributes one CZ and one S at each endpoint. All S
phases use separate literal copies and run in parallel with the three
middle CZ clocks.
-/

@[expose] public section

namespace DepthReduction.Efficient.FastCliffordPhase
open Circuit ExteriorClifford

variable {A : Type} [DecidableEq A] [Fintype A]

abbrev Edge (A : Type) := (A × A) × Fin 3
abbrev Single (A : Type) := (A × Fin 3) ⊕ (Edge A × Bool)
abbrev Work (A : Type) := Edge A ⊕ Single A

instance workEq (A : Type) [DecidableEq A] : DecidableEq (Work A) := by
  unfold Work
  infer_instance

instance workFinite (A : Type) [Fintype A] : Fintype (Work A) := by
  unfold Work
  infer_instance

def active (ws : List (Word A)) (w : Word A) (j : Fin 3) : Prop := j.val < ws.count w % 4

instance (ws : List (Word A)) (w : Word A) (j : Fin 3) : Decidable (active ws w j) :=
  inferInstanceAs (Decidable (j.val < ws.count w % 4))

def initialPort (ws : List (Word A)) : Work A → Option A
  | .inl (ab,j) => if active ws (.inr ab) j then some ab.2 else none
  | .inr (.inl (a,j)) => if active ws (.inl a) j then some a else none
  | .inr (.inr ((ab,j),b)) => if active ws (.inr ab) j then some (if b then ab.1 else ab.2) else none

noncomputable def sLayer : Layer (Single A) :=
  ⟨Finset.univ.toList.map Gate.S, List.Pairwise.map _ (fun a b (h : a ≠ b) => by
    simpa [Gate.support] using h) (Finset.nodup_toList _)⟩

noncomputable def factored (A : Type) [DecidableEq A] [Fintype A] :
    Program ((A ⊕ Edge A) ⊕ Single A) :=
  parallel (GraphPhase.ports (fun e : Edge A => e.1.1)) [sLayer]

noncomputable def middle (A : Type) [DecidableEq A] [Fintype A] : Program (A ⊕ Work A) :=
  (factored A).map (Layer.rename (Equiv.sumAssoc A (Edge A) (Single A)).toEmbedding)

noncomputable def compile (ws : List (Word A)) : Program (A ⊕ Work A) :=
  let load := Scatter.layer (initialPort ws)
  [load] ++ middle A ++ [load]

theorem compile_depth (ws : List (Word A)) : depth (compile ws) = 5 := rfl

private theorem s_action (ψ : Ket (Single A)) (x : Single A → Bool) :
    run [sLayer] ψ x = (∏ j, s (x j)) * ψ x := by
  have eval (qs : List (Single A)) (φ : Ket (Single A)) :
      sweep (qs.map Gate.S) φ x = (qs.map (s ∘ x)).prod * φ x := by
    induction qs generalizing φ with
    | nil => simp
    | cons j qs ih =>
      simp only [List.map_cons,sweep_cons,ih,List.prod_cons,Gate.act,s,Function.comp_apply]
      ring
  change sweep (Finset.univ.toList.map Gate.S) ψ x = _
  rw [eval,Finset.prod_map_toList]
  rfl

private theorem factored_action (ψ : Ket ((A ⊕ Edge A) ⊕ Single A))
    (x : (A ⊕ Edge A) → Bool) (y : Single A → Bool) :
    run (factored A) ψ (Sum.elim x y) =
      ((∏ e : Edge A, Slots.phase (x (.inr e) && x (.inl e.1.1))) *
        (∏ j : Single A, s (y j))) * ψ (Sum.elim x y) := by
  classical
  have span : ψ = ∑ z : Single A → Bool, tensor (Spectator.slice ψ z) (NativeBank.basis z) := by
    funext v
    have recover : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext j
      cases j <;> rfl
    simp [Finset.sum_apply,tensor,NativeBank.basis,Spectator.slice,mul_ite,recover]
  conv_lhs => rw [← linearRun_apply,span,map_sum]
  simp only [factored,Finset.sum_apply,linearRun_apply,parallel_run,tensor,
    GraphPhase.ports_action,s_action,NativeBank.basis,Spectator.slice]
  rw [Finset.sum_eq_single y]
  · simp
    ring
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

noncomputable def portPhase (x : A ⊕ Work A → Bool) : ℂ :=
  (∏ e : Edge A, Slots.phase (x (.inr (.inl e)) && x (.inl e.1.1))) *
    (∏ j : Single A, s (x (.inr (.inr j))))

theorem middle_action (ψ : Ket (A ⊕ Work A)) (x : A ⊕ Work A → Bool) :
    run (middle A) ψ x = portPhase x * ψ x := by
  let e := Equiv.sumAssoc A (Edge A) (Single A)
  let φ := relabel e.symm ψ
  have recover : relabel e φ = ψ := by
    funext z
    simp [φ,relabel,Function.comp_def]
  unfold middle
  conv_lhs => rw [← recover,rename_run]
  let v := x ∘ e
  have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
    funext j
    cases j <;> rfl
  have fact := factored_action φ (v ∘ Sum.inl) (v ∘ Sum.inr)
  rw [hv] at fact
  change run (factored A) φ v = _
  rw [fact]
  change portPhase x * relabel e φ x = _
  rw [recover]

private theorem pair_factor (a b : Bool) :
    Slots.phase (b && a) * (s a * s b) = s (xor a b) := by
  cases a <;> cases b <;> norm_num [s,Slots.phase,Complex.I_mul_I]

theorem loaded_phase (ws : List (Word A)) (x : A ⊕ Work A → Bool)
    (h : ∀ j : Work A, x (.inr j) = false) :
    portPhase (Scatter.copyWord (initialPort ws) x) = value ws (x ∘ Sum.inl) := by
  let y := x ∘ Sum.inl
  let edge (e : Edge A) := Slots.phase
    (((initialPort ws (.inl e)).map y).getD false && y e.1.1)
  let single (j : Single A) := s (((initialPort ws (.inr j)).map y).getD false)
  have start : portPhase (Scatter.copyWord (initialPort ws) x) =
      (∏ e : Edge A, edge e) * (∏ j : Single A, single j) := by
    simp [portPhase,edge,single,y,Scatter.copyWord,h,Function.comp_apply]
  rw [start,← table_factor]
  have sf (a : A) (j : Fin 3) :
      single (.inl (a,j)) = PhaseLayer.Kind.factor .S (CoherentWrite.values (table ws) y (.inl a,j)) := by
    unfold single
    by_cases ha : j.val < ws.count (.inl a) % 4 <;>
      simp [initialPort,active,ha,table,CoherentWrite.values,Bank.eval,PhaseLayer.Kind.factor,
        PhaseLayer.Kind.root,s]
  have ef (ab : A × A) (j : Fin 3) :
      edge (ab,j) * (∏ b : Bool, single (.inr ((ab,j),b))) =
        PhaseLayer.Kind.factor .S (CoherentWrite.values (table ws) y (.inr ab,j)) := by
    have hb : (∏ b : Bool, single (.inr ((ab,j),b))) =
        single (.inr ((ab,j),true)) * single (.inr ((ab,j),false)) := by
      simp [mul_comm]
    rw [hb]
    by_cases ha : j.val < ws.count (.inr ab) % 4
    · simpa [edge,single,initialPort,ha,table,active,CoherentWrite.values,Bank.eval,
        PhaseLayer.Kind.factor,PhaseLayer.Kind.root,s] using pair_factor (y ab.1) (y ab.2)
    · simp [edge,single,initialPort,ha,table,active,CoherentWrite.values,Bank.eval,
        PhaseLayer.Kind.factor,s,Slots.phase]
  rw [Fintype.prod_sum_type]
  change (∏ e : Edge A, edge e) *
      ((∏ i : A × Fin 3, single (.inl i)) * (∏ i : Edge A × Bool, single (.inr i))) = _
  rw [mul_left_comm,Fintype.prod_prod_type (f := fun i : Edge A × Bool => single (.inr i)),
    ← Finset.prod_mul_distrib]
  let factor (i : Word A × Fin 3) := PhaseLayer.Kind.factor .S (CoherentWrite.values (table ws) y i)
  change _ = ∏ i : Word A × Fin 3, factor i
  rw [Fintype.prod_prod_type (f := factor),Fintype.prod_sum_type]
  congr 1
  · rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun j _ => sf a j
  · rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun ab _ => Finset.prod_congr rfl fun j _ => ef ab j

theorem exact_action (ws : List (Word A)) (ψ : Ket A) :
    run (compile ws) (cleanInput ψ) = cleanInput (fun x => value ws x * ψ x) := by
  unfold compile
  simp only [run_append,run_singleton]
  funext x
  rw [Scatter.layer_act,middle_action,Scatter.layer_act,Scatter.copy_twice]
  by_cases h : ∀ j : Work A, x (.inr j) = false
  · rw [loaded_phase ws x h]
    simp [cleanInput,h]
  · simp only [cleanInput,ite_eq_right h,mul_zero]

end DepthReduction.Efficient.FastCliffordPhase
