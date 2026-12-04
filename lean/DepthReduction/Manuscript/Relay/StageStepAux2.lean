module

public import DepthReduction.Manuscript.Relay.StageStepAux1

/-! # Generic tools for one stage of the relayed seed pass

Generic amplitude identities for the proof of `stage_step` (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`):

* `rename_lift`, `hLayer_lift`, `action_lift`: a program (a Hadamard layer, a
  Boolean phase) on the image of an embedding, applied to a product state
  `R(x) · F(x ∘ e)` whose first factor does not read the image, acts on the
  second factor only;
* `fold_lift`: the same for a family of such operators on disjoint images;
* `tChoi_amp`: the prepared `T`-Choi state `(I ⊗ σ)|Φ⁺⟩` on `(tIn, A₀)`
  with the other gadget vertices clean;
* `inFold_apply`, `outFold_apply`: the input and output layers of several
  gadgets (`Relay/GadgetMulti.lean`) in closed form.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget

set_option linter.unusedSectionVars false

/-! ## Operators on the image of an embedding -/

section Lift

variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

/-- `R` does not read the image of `e`. -/
def Off (e : A ↪ B) (R : (B → Bool) → ℂ) : Prop :=
  ∀ x x' : B → Bool, (∀ w, w ∉ Set.range e → x w = x' w) → R x = R x'

theorem placed_eq_rename (e : A ↪ B) (p : Program A) (ψ : Ket B) :
    run (Seed.Native.Spatial.placed e p) ψ = run (p.map (Layer.rename e)) ψ := by
  classical
  unfold Seed.Native.Spatial.placed
  rw [parallel_seq]
  simp only [List.map_nil, run_nil]
  congr 1

theorem rename_lift (e : A ↪ B) (p : Program A) (R : (B → Bool) → ℂ) (hR : Off e R)
    (F : Ket A) :
    run (p.map (Layer.rename e)) (fun x => R x * F (x ∘ e)) = fun x => R x * run p F (x ∘ e) := by
  classical
  funext y
  rw [← placed_eq_rename, placed_apply]
  have h1 : (fun a => (fun x => R x * F (x ∘ e)) (glue e y a)) = R y • F := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    · exact hR _ _ fun w hw => glue_off e y a hw
    · congr 1; funext u; exact glue_apply e y a u
  change run p (fun a => (fun x => R x * F (x ∘ e)) (glue e y a)) (y ∘ e) = _
  rw [h1, run_smul]
  rfl

theorem hLayer_rename (e : A ↪ B) (l : List A) (nd : l.Nodup) (ψ : Ket B) :
    run (hLayer (l.map e)) ψ = run ((hLayer l).map (Layer.rename e)) ψ := by
  classical
  rw [run_hLayer _ (nd.map e.injective)]
  simp only [hLayer, List.map_cons, List.map_nil, run_singleton, Layer.rename,
    TerminalChain.boundary, List.map_map]
  have e1 : (Gate.rename e ∘ Gate.H) = (Gate.H ∘ e) := by
    funext a; rfl
  rw [e1]
  have m1 : ∀ L : List A, List.map (Gate.H ∘ e) L = (L.map e).map Gate.H := fun L =>
    (List.map_map ..).symm
  rw [m1, m1, sweep_hadamards _ (nd.map e.injective),
    sweep_hadamards _ (((Finset.nodup_toList _)).map e.injective)]
  funext x
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 2
  funext w
  simp

theorem hLayer_lift (e : A ↪ B) (l : List A) (nd : l.Nodup) (R : (B → Bool) → ℂ) (hR : Off e R)
    (F : Ket A) :
    run (hLayer (l.map e)) (fun x => R x * F (x ∘ e)) = fun x => R x * run (hLayer l) F (x ∘ e) := by
  rw [hLayer_rename e l nd, rename_lift e _ R hR]

theorem eval_map_emb (e : A ↪ B) (p : Poly A) (x : B → Bool) :
    eval (p.map (List.map e)) x = eval p (x ∘ e) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change xor _ (eval (p.map (List.map e)) x) = xor _ (eval p _)
    rw [ih]; simp [List.all_map]

theorem action_lift (e : A ↪ B) (p : Poly A) (p' : Poly B)
    (hp : ∀ x, eval p' x = eval p (x ∘ e)) (R : (B → Bool) → ℂ) (F : Ket A) :
    NativeBank.action p' (fun x => R x * F (x ∘ e)) =
      fun x => R x * NativeBank.action p F (x ∘ e) := by
  funext x
  simp only [NativeBank.action, hp]
  ring

/-- A family of operators, each acting on the image of its own embedding, on
a product state. -/
theorem fold_lift {ι : Type} [DecidableEq ι] (e : ι → (A ↪ B)) (op : ι → Ket A → Ket A)
    (opB : ι → Ket B → Ket B)
    (hop : ∀ i R F, Off (e i) R → opB i (fun x => R x * F (x ∘ e i)) =
      fun x => R x * op i F (x ∘ e i))
    (T : Finset ι) (hdisj : ∀ i ∈ T, ∀ k ∈ T, i ≠ k → ∀ a b, e i a ≠ e k b)
    (L : List ι) (nd : L.Nodup) (hL : ∀ i ∈ L, i ∈ T)
    (R : (B → Bool) → ℂ) (hR : ∀ i ∈ T, Off (e i) R) (F : ι → Ket A) :
    L.foldl (fun Ψ i => opB i Ψ) (fun x => R x * ∏ k ∈ T, F k (x ∘ e k)) =
      fun x => R x * ∏ k ∈ T, (if k ∈ L then op k (F k) else F k) (x ∘ e k) := by
  classical
  induction L generalizing F with
  | nil => simp
  | cons i L ih =>
    have hiT := hL i (List.mem_cons_self ..)
    have hiL : i ∉ L := (List.nodup_cons.mp nd).1
    rw [List.foldl_cons]
    have split : (fun x => R x * ∏ k ∈ T, F k (x ∘ e k)) =
        fun x => (R x * ∏ k ∈ T.erase i, F k (x ∘ e k)) * F i (x ∘ e i) := by
      funext x
      rw [← Finset.mul_prod_erase _ _ hiT]
      ring
    have hoff : Off (e i) (fun x => R x * ∏ k ∈ T.erase i, F k (x ∘ e k)) := by
      intro x x' hx
      simp only
      rw [hR i hiT x x' hx]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      have hkT : k ∈ T := Finset.mem_of_mem_erase hk
      congr 1
      funext a
      exact hx _ (by rintro ⟨b, hb⟩; exact hdisj i hiT k hkT hki.symm b a hb)
    rw [split, hop i _ (F i) hoff]
    have merge : (fun x => (R x * ∏ k ∈ T.erase i, F k (x ∘ e k)) * op i (F i) (x ∘ e i)) =
        fun x => R x * ∏ k ∈ T, (Function.update F i (op i (F i))) k (x ∘ e k) := by
      funext x
      rw [← Finset.mul_prod_erase _ _ hiT]
      simp only [Function.update_self]
      have : ∏ k ∈ T.erase i, (Function.update F i (op i (F i))) k (x ∘ e k) =
          ∏ k ∈ T.erase i, F k (x ∘ e k) :=
        Finset.prod_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [this]; ring
    rw [merge, ih (List.nodup_cons.mp nd).2 (fun k hk => hL k (List.mem_cons_of_mem _ hk))]
    funext x
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk
      simp [hiL]
    · simp [hk]

end Lift

/-! ## The `T`-Choi state -/

section TChoi

/-- The prepared `T`-Choi state `(I ⊗ σ)|Φ⁺⟩` on `(tIn, A₀)`, all other
gadget vertices clean. -/
theorem tChoi_base (a : GW → Bool) :
    sweep [Gate.H none, Gate.cnot none (some (0, .A)) (by simp), Gate.T (some (0, .A))]
      (NativeBank.basis fun _ => false) a =
      (if a (some (0, .A)) then eighthRoot else 1) *
        (if a none = a (some (0, .A)) ∧ ∀ p, p ≠ (0, .A) → a (some p) = false then
          Slots.scale else 0) := by
  classical
  simp only [sweep_cons, sweep_nil, Gate.act, Slots.H]
  set y := flipTargets none {some ((0 : Fin 5), Rail.A)} a with hy
  have h1 : (Function.update y none true = fun _ => false) ↔ False := by
    constructor
    · intro h; have := congrFun h none; simp at this
    · intro h; exact h.elim
  have h0 : (Function.update y none false = fun _ => false) ↔
      (a none = a (some (0, .A)) ∧ ∀ p, p ≠ (0, .A) → a (some p) = false) := by
    constructor
    · intro h
      have hA := congrFun h (some (0, .A))
      simp only [hy, Function.update_of_ne (show (some ((0 : Fin 5), Rail.A) : GW) ≠ none by simp),
        flipTargets, Finset.mem_singleton, ite_true] at hA
      refine ⟨by revert hA; cases a none <;> cases a (some (0, .A)) <;> simp, fun p hp => ?_⟩
      have hp' := congrFun h (some p)
      have hne : (some p : GW) ≠ some (0, .A) := fun e => hp (Option.some.inj e)
      simpa [hy, flipTargets, hne] using hp'
    · rintro ⟨ha, hp⟩
      funext w
      rcases w with _ | p
      · simp
      · rw [Function.update_of_ne (by simp)]
        by_cases hp0 : p = (0, .A)
        · subst hp0; simp [hy, flipTargets, ha]
        · have hne : (some p : GW) ≠ some (0, .A) := fun e => hp0 (Option.some.inj e)
          simp [hy, flipTargets, hne, hp p hp0]
  simp only [NativeBank.basis]
  rw [if_neg (fun h => h1.mp h)]
  by_cases hc : a none = a (some (0, .A)) ∧ ∀ p, p ≠ (0, .A) → a (some p) = false
  · rw [if_pos (h0.mpr hc), if_pos hc]; ring
  · rw [if_neg (fun h => hc (h0.mp h)), if_neg hc]; ring

/-- The prepared `T`-Choi state `(I ⊗ σ)|Φ⁺⟩` on `(tIn, A₀)`, all other
gadget vertices clean. -/
theorem tChoi_amp (σ : Seed.Rotation) (hσ : σ ≠ .identity) (a : GW → Bool) :
    run (tChoiProg σ) (NativeBank.basis fun _ => false) a =
      if a none = a (some (0, .A)) ∧ ∀ p, p ≠ (0, .A) → a (some p) = false then
        Slots.scale * Seed.rotWeight σ (a (some (0, .A))) else 0 := by
  classical
  cases σ with
  | identity => exact absurd rfl hσ
  | T =>
    simp only [tChoiProg, reduceCtorEq, ite_false, List.append_nil, run_serial]
    rw [tChoi_base]
    by_cases hc : a none = a (some (0, .A)) ∧ ∀ p, p ≠ (0, .A) → a (some p) = false
    · simp only [hc, and_self, ite_true]
      cases a (some (0, .A)) <;> simp [Source.rotWeight_false, Source.rotWeight_T] <;> ring
    · rw [if_neg hc, if_neg hc, mul_zero]
  | invT =>
    simp only [tChoiProg, ite_true, run_append, run_serial, run_sDagger]
    simp only [sDagAt, negI, Bool.true_and]
    rw [tChoi_base]
    have h7 : -Complex.I * eighthRoot = eighthRoot ^ 7 := by
      rw [show eighthRoot ^ 7 = (eighthRoot ^ 2) ^ 3 * eighthRoot by ring, root_sq]
      have : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      rw [this]
    by_cases hc : a none = a (some (0, .A)) ∧ ∀ p, p ≠ (0, .A) → a (some p) = false
    · simp only [hc, and_self, ite_true]
      cases a (some (0, .A)) <;> simp [Source.rotWeight_false, Source.rotWeight_invT, ← h7] <;> ring
    · rw [if_neg hc, if_neg hc, mul_zero, mul_zero]

end TChoi

/-! ## Several local basis maps in closed form -/

section MonoFold

variable {W : Type} [DecidableEq W] [Fintype W]

/-- A list of local basis maps (`Mono`, `Relay/GadgetMulti.lean`), none of
which changes a wire another one reads, in closed form: the product of the
coefficients at `y` times the input at the configuration where every map has
changed its own wires. -/
theorem monoFold {ι : Type} (L : List ι) (T R : ι → W → Prop) (c : ι → (W → Bool) → ℂ)
    (π : ι → (W → Bool) → W → Bool) (hloc : ∀ i ∈ L, LocalOp (T i) (R i) (c i) (π i))
    (nd : L.Nodup) (hdisj : ∀ i ∈ L, ∀ k ∈ L, i ≠ k → ∀ w, T i w → ¬ R k w) (φ : Ket W)
    (y : W → Bool) :
    ∃ z : W → Bool, (∀ i ∈ L, ∀ w, T i w → z w = π i y w) ∧
      (∀ w, (∀ i ∈ L, ¬ T i w) → z w = y w) ∧
      L.foldr (fun i φ => Mono (c i) (π i) φ) φ y = (L.map fun i => c i y).prod * φ z := by
  induction L generalizing y with
  | nil => exact ⟨y, by simp, fun _ _ => rfl, by simp⟩
  | cons i L ih =>
    have mi : i ∈ i :: L := List.mem_cons_self ..
    have mL : ∀ k ∈ L, k ∈ i :: L := fun k hk => List.mem_cons_of_mem _ hk
    have hiL : i ∉ L := (List.nodup_cons.mp nd).1
    have hne : ∀ k ∈ L, i ≠ k := fun k hk e => hiL (e ▸ hk)
    obtain ⟨z, hz1, hz2, hz3⟩ := ih (fun k hk => hloc k (mL k hk)) (List.nodup_cons.mp nd).2
      (fun a ha b hb => hdisj a (mL a ha) b (mL b hb)) (π i y)
    have hfix : ∀ k ∈ L, ∀ w, R k w → π i y w = y w := fun k hk w hw =>
      (hloc i mi).fix y w (fun ht => hdisj i mi k (mL k hk) (hne k hk) w ht hw)
    refine ⟨z, ?_, ?_, ?_⟩
    · intro k hk w hw
      rcases List.mem_cons.mp hk with rfl | hk
      · apply hz2
        intro k' hk' ht'
        exact hdisj k' (mL k' hk') k mi (hne k' hk').symm w ht' ((hloc k mi).sub w hw)
      · rw [hz1 k hk w hw]
        exact (hloc k (mL k hk)).val _ _ (hfix k hk) w hw
    · intro w hw
      rw [hz2 w (fun k hk => hw k (mL k hk))]
      exact (hloc i mi).fix y w (hw i mi)
    · simp only [List.foldr_cons, Mono, List.map_cons, List.prod_cons]
      rw [hz3]
      have hc : (L.map fun k => c k (π i y)) = L.map fun k => c k y :=
        List.map_congr_left fun k hk => (hloc k (mL k hk)).coef _ _ (hfix k hk)
      rw [hc]
      ring

end MonoFold

end DepthReduction.Manuscript.Relay

end
