module

public import DepthReduction.Exact.GuardedNative

/-! # Parallel placement for mixed guarded clocks -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.MixedSelectorClock

open Circuit GuardedNative
open scoped BigOperators

noncomputable section

/-- Apply the right map to the right slice after applying the left
map to each of its input slices. -/
def pairMap {A B : Type} (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B) :
    Ket (A ⊕ B) →ₗ[ℂ] Ket (A ⊕ B) where
  toFun ψ := fun x => Q
    (fun b => P (Spectator.slice ψ b) (x ∘ Sum.inl)) (x ∘ Sum.inr)
  map_add' ψ φ := by
    funext x
    have h : (fun b => P (Spectator.slice (ψ+φ) b) (x ∘ Sum.inl)) =
        (fun b => P (Spectator.slice ψ b) (x ∘ Sum.inl)) +
          (fun b => P (Spectator.slice φ b) (x ∘ Sum.inl)) := by
      funext b
      exact congrFun (P.map_add (Spectator.slice ψ b) (Spectator.slice φ b)) (x ∘ Sum.inl)
    change Q _ _ = _
    rw [h]
    exact congrFun (Q.map_add _ _) _
  map_smul' z ψ := by
    funext x
    have h : (fun b => P (Spectator.slice (z • ψ) b) (x ∘ Sum.inl)) =
        z • (fun b => P (Spectator.slice ψ b) (x ∘ Sum.inl)) := by
      funext b
      exact congrFun (P.map_smul z (Spectator.slice ψ b)) (x ∘ Sum.inl)
    change Q _ _ = _
    rw [h]
    exact congrFun (Q.map_smul z _) _

theorem pairMap_tensor {A B : Type} (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B)
    (a : Ket A) (b : Ket B) : pairMap P Q (tensor a b) = tensor (P a) (Q b) := by
  funext x
  have sm (y : B → Bool) : Spectator.slice (tensor a b) y = b y • a := by
    funext t
    change a t * b y = b y * a t
    exact mul_comm _ _
  have mid : (fun y => P (Spectator.slice (tensor a b) y) (x ∘ Sum.inl)) =
      (P a (x ∘ Sum.inl)) • b := by
    funext y
    rw [sm,map_smul]
    exact mul_comm _ _
  change Q _ _ = _
  rw [mid,map_smul]
  rfl

/-- Physical parallel execution realizes the slice map on arbitrary,
possibly entangled inputs. -/
theorem parallel_pairMap {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (p : Program A) (q : Program B) (ψ : Ket (A ⊕ B)) :
    run (parallel p q) ψ = pairMap (linearRun p) (linearRun q) ψ := by
  classical
  have expand : ψ = ∑ t : B → Bool, tensor (Spectator.slice ψ t) (NativeBank.basis t) := by
    funext x
    have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext j
      cases j <;> rfl
    simp [Finset.sum_apply,tensor,NativeBank.basis,Spectator.slice,mul_ite,cfg]
  rw [← linearRun_apply,expand,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [linearRun_apply,parallel_run,pairMap_tensor,linearRun_apply,linearRun_apply]

/-- Route two distinct local select bits and a shared exterior
selector to independent physical ports. A and B may include private
site work that leaks on the active slice. -/
def layout (A B : Type) :
    ((A ⊕ Bit) ⊕ (B ⊕ Bit)) ⊕ Bit ≃ ((A ⊕ B) ⊕ Bit) ⊕ (Bit ⊕ Bit) where
  toFun := Sum.elim (Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a))) (fun c => .inr (.inl c)))
    (Sum.elim (fun b => .inl (.inl (.inr b))) (fun c => .inr (.inr c)))) (fun c => .inl (.inr c))
  invFun := Sum.elim (Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a)))
    (fun b => .inl (.inr (.inl b)))) Sum.inr)
    (Sum.elim (fun c => .inl (.inl (.inr c))) (fun c => .inl (.inr (.inr c))))
  left_inv := by rintro (((a|a)|(b|b))|c) <;> rfl
  right_inv := by rintro (((a|b)|c)|(a|b)) <;> rfl

def copiedPair {A B : Type} (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B)
    (w : Bit ⊕ Bit → Bool) : Ket (A ⊕ B) →ₗ[ℂ] Ket (A ⊕ B) :=
  pairMap (if w (.inl 0) then P else LinearMap.id) (if w (.inr 0) then Q else LinearMap.id)

theorem copiedPair_zero {A B : Type} (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B) :
    copiedPair P Q (fun _ => false) = LinearMap.id := by
  apply LinearMap.ext
  intro ψ
  funext x
  change ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) = ψ x
  apply congrArg ψ
  funext j
  cases j <;> rfl

/-- The wiring permutation converts a tensor of controlled maps to
the corresponding copy-slice map. -/
theorem routed_pairMap {A B : Type} (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B)
    (ψ : Ket (((A ⊕ B) ⊕ Bit) ⊕ (Bit ⊕ Bit))) (x : ((A ⊕ B) ⊕ Bit) ⊕ (Bit ⊕ Bit) → Bool) :
    pairMap (ControlledPauliBlock.controlledMap P) (ControlledPauliBlock.controlledMap Q)
        (Spectator.slice (relabel (layout A B).symm ψ) (x ∘ Sum.inl ∘ Sum.inr))
        (Sum.elim (Sum.elim (fun j => x (.inl (.inl (.inl j)))) (fun j => x (.inr (.inl j))))
          (Sum.elim (fun j => x (.inl (.inl (.inr j)))) (fun j => x (.inr (.inr j))))) =
      copiedClock (copiedPair P Q) ψ x := by
  let e := layout A B
  let a := fun j : A => x (.inl (.inl (.inl j)))
  let b := fun j : B => x (.inl (.inl (.inr j)))
  let c := x ∘ Sum.inl ∘ Sum.inr
  let α := fun j : Bit => x (.inr (.inl j))
  let β := fun j : Bit => x (.inr (.inr j))
  let input := Spectator.slice (relabel e.symm ψ) c
  let f := fun y => ControlledPauliBlock.controlledMap P (Spectator.slice input y) (Sum.elim a α)
  let orig (y : B → Bool) : Ket A := fun u =>
    ψ (Sum.elim (Sum.elim (Sum.elim u y) c) (x ∘ Sum.inr))
  have inner (y : B → Bool) :
      Spectator.slice (Spectator.slice input (Sum.elim y β)) α = orig y := by
    funext u
    apply congrArg ψ
    funext j
    rcases j with (((i|i)|i)|(i|i)) <;> rfl
  have slice : Spectator.slice f β =
      fun y => (if α 0 then P else LinearMap.id) (orig y) a := by
    funext y
    change ControlledPauliBlock.controlledMap P (Spectator.slice input (Sum.elim y β)) (Sum.elim a α) = _
    change (if α 0 then P (Spectator.slice (Spectator.slice input (Sum.elim y β)) α) a
      else Spectator.slice input (Sum.elim y β) (Sum.elim a α)) = _
    rw [inner]
    cases ha : α 0
    · exact congrFun (inner y) a
    · rfl
  simp only [pairMap,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_comp_inl,Sum.elim_comp_inr ]
  change ControlledPauliBlock.controlledMap Q f (Sum.elim b β) = _
  simp only [ControlledPauliBlock.controlledMap,copiedClock,copiedPair,pairMap,LinearMap.coe_mk,
    AddHom.coe_mk,Sum.elim_inr,Sum.elim_comp_inl,Sum.elim_comp_inr]
  change (if β 0 then Q (Spectator.slice f β) b else f (Sum.elim b β)) =
    (if β 0 then Q else LinearMap.id) (fun y => (if α 0 then P else LinearMap.id) (orig y) a) b
  rw [slice]
  cases hβ : β 0
  · have eq : f (Sum.elim b β) = Spectator.slice f β b := rfl
    rw [eq,slice]
    rfl
  · rfl

/-- Zip two different controlled native replacements at maximum depth.
Each selector-copy slice is preserved on the full site registers. -/
theorem native_mixed_middle {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (p : Program (A ⊕ Bit)) (q : Program (B ⊕ Bit))
    (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B)
    (hp : ∀ ψ, run p ψ = ControlledPauliBlock.controlledMap P ψ)
    (hq : ∀ ψ, run q ψ = ControlledPauliBlock.controlledMap Q ψ) :
    ∃ r : Program (((A ⊕ B) ⊕ Bit) ⊕ (Bit ⊕ Bit)),
      depth r = max (depth p) (depth q) ∧
      ∀ ψ, run r ψ = copiedClock (copiedPair P Q) ψ := by
  let e := layout A B
  let raw := parallel (parallel p q) ([] : Program Bit)
  refine ⟨raw.map (Layer.rename e.toEmbedding),?_,?_⟩
  · have d := parallel_depth (parallel p q) ([] : Program Bit)
    have h := parallel_depth p q
    rw [show depth (raw.map (Layer.rename e.toEmbedding)) = depth raw from List.length_map _]
    exact (by simpa only [raw,depth,List.length_nil,Nat.max_zero] using d :
      depth raw = depth (parallel p q)).trans h
  intro ψ
  have undo : relabel e (relabel e.symm ψ) = ψ := by
    funext x
    apply congrArg ψ
    funext j
    exact congrArg x (e.apply_symm_apply j)
  nth_rw 1 [← undo]
  rw [rename_run]
  funext x
  let v := x ∘ e
  let a := fun j : A => x (.inl (.inl (.inl j)))
  let b := fun j : B => x (.inl (.inl (.inr j)))
  let c := x ∘ Sum.inl ∘ Sum.inr
  let α := fun j : Bit => x (.inr (.inl j))
  let β := fun j : Bit => x (.inr (.inr j))
  have pack : Sum.elim (Sum.elim (Sum.elim a α) (Sum.elim b β)) c = v := by
    funext j
    rcases j with (((i|i)|(i|i))|i) <;> rfl
  have s := congrFun (Spectator.parallel_slice (parallel p q) (relabel e.symm ψ) c)
    (Sum.elim (Sum.elim a α) (Sum.elim b β))
  rw [Spectator.slice,pack] at s
  change run raw (relabel e.symm ψ) v = _
  rw [show run raw _ v = _ from s,parallel_pairMap]
  have ep : linearRun p = ControlledPauliBlock.controlledMap P := by
    apply LinearMap.ext
    intro φ
    rw [linearRun_apply,hp]
  have eq : linearRun q = ControlledPauliBlock.controlledMap Q := by
    apply LinearMap.ext
    intro φ
    rw [linearRun_apply,hq]
  rw [ep,eq]
  exact routed_pairMap P Q ψ x

/-- Two arbitrary controlled site replacements run in parallel on a
common selector. Only the two selector-copy bits are fresh here. Each
site's own work is part of its retained register. -/
theorem native_mixed_clock {A B : Type} [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B]
    (p : Program (A ⊕ Bit)) (q : Program (B ⊕ Bit))
    (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B)
    (hp : ∀ ψ, run p ψ = ControlledPauliBlock.controlledMap P ψ)
    (hq : ∀ ψ, run q ψ = ControlledPauliBlock.controlledMap Q ψ) :
    ∃ r : Program (((A ⊕ B) ⊕ Bit) ⊕ (Bit ⊕ Bit)),
      depth r = max (depth p) (depth q)+2 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap (pairMap P Q) ψ) := by
  obtain ⟨mid,d,h⟩ := native_mixed_middle p q P Q hp hq
  obtain ⟨r,dr,hr⟩ := native_selector_copy_clock mid (copiedPair P Q) h
  refine ⟨r,dr.trans (congrArg (·+2) d),?_⟩
  intro ψ
  rw [hr]
  apply congrArg cleanInput
  funext x
  have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
  by_cases hx : x (.inr 0)
  · simp [copiedPair,ControlledPauliBlock.controlledMap,hx]
  · have f : (fun _ : Bit ⊕ Bit => x (.inr 0)) = fun _ => false := by
      funext i
      exact Bool.eq_false_iff.mpr hx
    simp [f,copiedPair_zero,ControlledPauliBlock.controlledMap,hx,Spectator.slice,cfg]

/-- Place an entire native Hadamard clock beside a disjoint guarded
replacement, sharing the external selector. -/
theorem native_h_with_clock {B : Type} [Fintype B] [DecidableEq B] (n : ℕ)
    (q : Program (B ⊕ Bit)) (Q : Ket B →ₗ[ℂ] Ket B)
    (hq : ∀ ψ, run q ψ = ControlledPauliBlock.controlledMap Q ψ) :
    ∃ r : Program (((Fin n ⊕ B) ⊕ Bit) ⊕ (Bit ⊕ Bit)),
      depth r ≤ max 36 (depth q)+2 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap
        (pairMap (linearRun [NativePauli.gates .H (fun _ => true)]) Q) ψ) := by
  obtain ⟨p,d,hp⟩ := native_controlled_h_clock n
  obtain ⟨r,dr,hr⟩ := native_mixed_clock p q _ Q hp hq
  refine ⟨r,dr.le.trans ?_,hr⟩
  exact Nat.add_le_add_right (max_le_max_right _ d) _

end
end DepthReduction.Exact.SmallRegister.MixedSelectorClock
