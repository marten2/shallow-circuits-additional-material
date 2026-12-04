module

public import DepthReduction.Manuscript.Relay.Gadget

/-! # Several coherent `T` corrections at once

`lem:coherent-gadget` (b),(d) (`construction.tex`, `sec:hdh`; Lean:
`frame_update_rot` in `Relay/Gadget.lean`) for a whole layer of `T` sites of
one block `D_{j+1}` of the relayed chain (`lem:relayed`, `sec:relay`): the
gadgets sit on disjoint vertex sets, and their switch polynomials read no
gadget vertex, so they can be applied one after another to the
`T`-teleported live register, each with the other live qubits as reference
: "apply `Gadget.branch`
qubit by qubit, with the other live qubits as the reference").

* `Mono c π`: a basis map with phases, `(Mono c π φ)(y) = c(y) φ(π y)`;
  `LocalOp T R c π`: it changes only the wires `T` and reads only `R`;
  `mono_comm`: two such maps commute when each changes no wire the other
  reads.
* `inOp`, `outOp`: the input layer `σ X^{f_X} Z^{f_Z}` on `A₀` and the output
  layer `X^{f_X'} Z^{f_Z'} σ` on `A₄` with the dummy on `B₄`, as local maps.
* `gadgets_apply`: the gadgets of a list of sites applied to the input layers
  of all of them give a record-dependent amplitude times the output layers.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget

set_option linter.unusedSectionVars false

variable {W : Type} [DecidableEq W] [Fintype W]

/-! ## Local basis maps with phases -/

/-- A basis map with phases: `(Mono c π φ)(y) = c(y) · φ(π y)`. -/
def Mono (c : (W → Bool) → ℂ) (π : (W → Bool) → W → Bool) (φ : Ket W) : Ket W :=
  fun y => c y * φ (π y)

/-- `Mono c π` changes only the wires `T` and reads only the wires `R ⊇ T`. -/
structure LocalOp (T R : W → Prop) (c : (W → Bool) → ℂ) (π : (W → Bool) → W → Bool) : Prop where
  sub : ∀ w, T w → R w
  fix : ∀ y w, ¬ T w → π y w = y w
  val : ∀ y y', (∀ w, R w → y w = y' w) → ∀ w, T w → π y w = π y' w
  coef : ∀ y y', (∀ w, R w → y w = y' w) → c y = c y'

theorem mono_comm {T₁ R₁ T₂ R₂ : W → Prop} {c₁ c₂ : (W → Bool) → ℂ}
    {π₁ π₂ : (W → Bool) → W → Bool} (h₁ : LocalOp T₁ R₁ c₁ π₁) (h₂ : LocalOp T₂ R₂ c₂ π₂)
    (d₁₂ : ∀ w, T₁ w → ¬ R₂ w) (d₂₁ : ∀ w, T₂ w → ¬ R₁ w) (φ : Ket W) :
    Mono c₁ π₁ (Mono c₂ π₂ φ) = Mono c₂ π₂ (Mono c₁ π₁ φ) := by
  funext y
  have a₁ : ∀ w, R₂ w → π₁ y w = y w := fun w hw => h₁.fix y w (fun ht => d₁₂ w ht hw)
  have a₂ : ∀ w, R₁ w → π₂ y w = y w := fun w hw => h₂.fix y w (fun ht => d₂₁ w ht hw)
  have e₁ : c₂ (π₁ y) = c₂ y := h₂.coef _ _ a₁
  have e₂ : c₁ (π₂ y) = c₁ y := h₁.coef _ _ a₂
  have e₃ : π₂ (π₁ y) = π₁ (π₂ y) := by
    funext w
    by_cases t₁ : T₁ w
    · have nt₂ : ¬ T₂ w := fun t₂ => d₁₂ w t₁ (h₂.sub w t₂)
      rw [h₂.fix _ w nt₂, h₁.val (π₂ y) y a₂ w t₁]
    · by_cases t₂ : T₂ w
      · rw [h₁.fix _ w t₁, h₂.val (π₁ y) y a₁ w t₂]
      · rw [h₂.fix _ w t₂, h₁.fix _ w t₁, h₁.fix _ w t₁, h₂.fix _ w t₂]
  simp only [Mono, e₁, e₂, e₃]
  ring

theorem mono_vanish {T R : W → Prop} {c : (W → Bool) → ℂ} {π : (W → Bool) → W → Bool}
    (h : LocalOp T R c π) (V : W → Prop) (hV : ∀ w, V w → ¬ T w) {φ : Ket W}
    (hφ : ∀ y, (∃ w, V w ∧ y w = true) → φ y = 0) :
    ∀ y, (∃ w, V w ∧ y w = true) → Mono c π φ y = 0 := by
  rintro y ⟨w, hw, hy⟩
  simp only [Mono]
  rw [hφ (π y) ⟨w, hw, by rw [h.fix y w (hV w hw), hy]⟩, mul_zero]

/-! ## The input and output layers of one gadget -/

/-- The wires a polynomial reads. -/
def polyW (p : Poly W) (w : W) : Prop := ∃ t ∈ p, w ∈ t

theorem eval_congr' (p : Poly W) {y y' : W → Bool} (h : ∀ w, polyW p w → y w = y' w) :
    eval p y = eval p y' :=
  eval_congr p y y' fun t ht w hw => h w ⟨t, ht, hw⟩

section Layers

variable (v : Fin 5 × Rail ↪ W) (σ : Seed.Rotation) (fX fZ : Poly W)

/-- The input layer `σ X^{f_X} Z^{f_Z}` on `A₀`. -/
def inOp (φ : Ket W) : Ket W := rotAt σ (v (0, .A)) (pauliXZ (v (0, .A)) (eval fX) (eval fZ) φ)

/-- The output layer: `X^{f_X'} Z^{f_Z'} σ` on `A₄`, the live qubit moved from
`A₀` to `A₄` and the dummy `|d⟩` on `B₄` (`frame_update_rot`). -/
def outOp (φ : Ket W) : Ket W :=
  pauliXZ (v (4, .A)) (eval (fXnew v fX)) (eval (fZnew v fX fZ))
    (rotAt σ (v (4, .A)) (relocate v (eval (dPoly v fX)) φ))

def inC (y : W → Bool) : ℂ :=
  Seed.rotWeight σ (y (v (0, .A))) * Slots.phase (eval fZ y && xor (y (v (0, .A))) (eval fX y))

def inπ (y : W → Bool) : W → Bool :=
  Function.update y (v (0, .A)) (xor (y (v (0, .A))) (eval fX y))

theorem inOp_eq : inOp v σ fX fZ = Mono (inC v σ fX fZ) (inπ v fX) := by
  funext φ y
  simp only [inOp, rotAt, pauliXZ, Mono, inC, inπ]
  ring

/-- The wires of the input layer: `A₀` and the wires of `f_X, f_Z`. -/
def inR (w : W) : Prop := w = v (0, .A) ∨ polyW fX w ∨ polyW fZ w

theorem inOp_local :
    LocalOp (fun w => w = v (0, .A)) (inR v fX fZ) (inC v σ fX fZ) (inπ v fX) where
  sub w h := Or.inl h
  fix y w h := by simp only [inπ]; rw [Function.update_of_ne h]
  val y y' hy w h := by
    subst h
    have h0 := hy _ (Or.inl rfl)
    have hx := eval_congr' fX fun w hw => hy w (Or.inr (Or.inl hw))
    simp only [inπ, Function.update_self, h0, hx]
  coef y y' hy := by
    have h0 := hy _ (Or.inl rfl)
    have hx := eval_congr' fX fun w hw => hy w (Or.inr (Or.inl hw))
    have hz := eval_congr' fZ fun w hw => hy w (Or.inr (Or.inr hw))
    simp only [inC, h0, hx, hz]

theorem eval_fXnew (y : W → Bool) :
    eval (fXnew v fX) y = xor (eval fX y) (xor (xor (y (v (1, .A))) (y (v (3, .A))))
      (eval fX y && xor (y (v (1, .A))) (y (v (1, .B))))) := by
  simp [fXnew, aPoly, eval_add, eval_mul, eval_lit]

theorem eval_fZnew (y : W → Bool) :
    eval (fZnew v fX fZ) y = xor (eval fZ y) (xor (xor (y (v (0, .A))) (y (v (2, .A))))
      (eval fX y && xor (xor (y (v (1, .B))) (y (v (2, .A)))) (y (v (2, .B))))) := by
  simp [fZnew, cPoly, eval_add, eval_mul, eval_lit]

theorem eval_dPoly (y : W → Bool) :
    eval (dPoly v fX) y = xor (xor (y (v (1, .B))) (y (v (3, .B))))
      (eval fX y && xor (y (v (1, .A))) (y (v (1, .B)))) := by
  simp [dPoly, eval_add, eval_mul, eval_lit]

def outA (y : W → Bool) : Bool := xor (y (v (4, .A))) (eval (fXnew v fX) y)

def outC (y : W → Bool) : ℂ :=
  Slots.phase (eval (fZnew v fX fZ) y && outA v fX y) * Seed.rotWeight σ (outA v fX y) *
    (if y (v (4, .B)) = eval (dPoly v fX) y then 1 else 0)

def outπ (y : W → Bool) : W → Bool :=
  load v (Function.update y (v (4, .A)) (outA v fX y)) (outA v fX y) false

theorem outOp_eq (hfX : ∀ w, polyW fX w → ∀ i, v i ≠ w) :
    outOp v σ fX fZ = Mono (outC v σ fX fZ) (outπ v fX) := by
  funext φ y
  have hB : v (4, .B) ≠ v (4, .A) := fun h => by simpa using v.injective h
  have hd : ∀ b, eval (dPoly v fX) (Function.update y (v (4, .A)) b) =
      eval (dPoly v fX) y := by
    intro b
    rw [eval_dPoly, eval_dPoly]
    have hx : eval fX (Function.update y (v (4, .A)) b) = eval fX y :=
      eval_congr' fX fun w hw => Function.update_of_ne (fun e => hfX w hw (4, .A) e.symm) _ _
    have h1 : ∀ k J, (k, J) ≠ ((4 : Fin 5), Rail.A) →
        Function.update y (v (4, .A)) b (v (k, J)) = y (v (k, J)) := fun k J h =>
      Function.update_of_ne (fun e => h (v.injective e)) _ _
    rw [hx, h1 1 .A (by decide), h1 1 .B (by decide), h1 3 .B (by decide)]
  simp only [outOp, pauliXZ, rotAt, relocate, Mono, outC, outπ]
  rw [Function.update_self, Function.update_of_ne hB, hd]
  simp only [outA]
  split_ifs <;> ring

/-- The wires of the output layer: the gadget vertices and the wires of
`f_X, f_Z`. -/
def outR (w : W) : Prop := (∃ i, v i = w) ∨ polyW fX w ∨ polyW fZ w

theorem outA_congr {y y' : W → Bool} (hy : ∀ w, outR v fX fZ w → y w = y' w) :
    outA v fX y = outA v fX y' := by
  have hx := eval_congr' fX fun w hw => hy w (Or.inr (Or.inl hw))
  have hv : ∀ i, y (v i) = y' (v i) := fun i => hy _ (Or.inl ⟨i, rfl⟩)
  simp only [outA, eval_fXnew, hx, hv]

theorem outOp_local :
    LocalOp (fun w => ∃ i, v i = w) (outR v fX fZ) (outC v σ fX fZ) (outπ v fX) where
  sub w h := Or.inl h
  fix y w h := by
    simp only [outπ, load]
    have h0 : w ≠ v (0, .A) := fun e => h ⟨_, e.symm⟩
    have h0' : w ≠ v (0, .B) := fun e => h ⟨_, e.symm⟩
    have h4 : w ≠ v (4, .A) := fun e => h ⟨_, e.symm⟩
    rw [if_neg h0, if_neg h0', if_neg h, Function.update_of_ne h4]
  val y y' hy w h := by
    have hA := outA_congr v fX fZ hy
    simp only [outπ, load, hA]
    split_ifs <;> rfl
  coef y y' hy := by
    have hA := outA_congr v fX fZ hy
    have hx := eval_congr' fX fun w hw => hy w (Or.inr (Or.inl hw))
    have hz := eval_congr' fZ fun w hw => hy w (Or.inr (Or.inr hw))
    have hv : ∀ i, y (v i) = y' (v i) := fun i => hy _ (Or.inl ⟨i, rfl⟩)
    simp only [outC, hA, eval_fZnew, eval_dPoly, hx, hz, hv]

end Layers

/-! ## A gadget commutes with phases on other wires -/

theorem touches_hLayer (l : List W) {w : W} (h : Touches (hLayer l) w) : w ∈ l := by
  obtain ⟨L, hL, g, hg, hw⟩ := h
  simp only [hLayer, List.mem_singleton] at hL
  subst hL
  simp only [TerminalChain.boundary, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, decide_eq_true_eq] at hg
  obtain ⟨u, hu, rfl⟩ := hg
  simp only [Gate.support, Finset.mem_singleton] at hw
  exact hw ▸ hu

theorem touches_b2 (σ : Seed.Rotation) (w₀ : W) {w : W} (h : Touches (b2Prog σ w₀) w) : w = w₀ := by
  obtain ⟨L, hL, g, hg, hw⟩ := h
  unfold b2Prog sDagger at hL
  split at hL
  · simp only [List.mem_singleton] at hL
    subst hL
    simp only [List.mem_singleton] at hg
    subst hg
    simpa [Gate.support] using hw
  · simp only [serial, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hL
    obtain ⟨g', hg', rfl⟩ := hL
    simp only [List.mem_singleton] at hg
    subst hg
    rcases hg' with rfl | rfl | rfl <;> simpa [Gate.support] using hw

theorem mem_colWires {v : Fin 5 × Rail ↪ W} {ks : List (Fin 5)} {w : W} (h : w ∈ colWires v ks) :
    ∃ i, v i = w := by
  simp only [colWires, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨k, _, h | h⟩ := h
  · exact ⟨_, h.symm⟩
  · exact ⟨_, h.symm⟩

theorem action_diagOp (p : Poly W) (c : (W → Bool) → ℂ) (ψ : Ket W) :
    NativeBank.action p (diagOp c ψ) = diagOp c (NativeBank.action p ψ) := by
  funext y; simp only [NativeBank.action, diagOp]; ring

/-- A gadget commutes with a phase that reads no gadget vertex. -/
theorem gadgetRot_diag (σ : Seed.Rotation) (v : Fin 5 × Rail ↪ W) (f : Poly W)
    (c : (W → Bool) → ℂ)
    (hc : ∀ x x' : W → Bool, (∀ w, (¬ ∃ i, v i = w) → x w = x' w) → c x = c x') (ψ : Ket W) :
    gadgetRot σ v f (diagOp c ψ) = diagOp c (gadgetRot σ v f ψ) := by
  have hH : ∀ ks (φ : Ket W), run (hLayer (colWires v ks)) (diagOp c φ) =
      diagOp c (run (hLayer (colWires v ks)) φ) := fun ks φ =>
    run_diag_comm _ c (fun x x' hx => hc x x' fun w hw =>
      hx w fun ht => hw (mem_colWires (touches_hLayer _ ht))) φ
  have hS : ∀ φ : Ket W, run (b2Prog σ (v (2, .B))) (diagOp c φ) =
      diagOp c (run (b2Prog σ (v (2, .B))) φ) := fun φ =>
    run_diag_comm _ c (fun x x' hx => hc x x' fun w hw =>
      hx w fun ht => hw ⟨_, (touches_b2 σ _ ht).symm⟩) φ
  simp only [gadgetRot, hH, hS, action_diagOp]

/-! ## Several gadgets -/

section Multi

variable {ι : Type} (v : ι → (Fin 5 × Rail ↪ W)) (σ : ι → Seed.Rotation) (fX fZ : ι → Poly W)

theorem inFold_vanish (L : List ι) (V : W → Prop) (hV : ∀ k ∈ L, ∀ w, V w → w ≠ v k (0, .A))
    {φ : Ket W} (hφ : ∀ y, (∃ w, V w ∧ y w = true) → φ y = 0) :
    ∀ y, (∃ w, V w ∧ y w = true) →
      L.foldr (fun i φ => inOp (v i) (σ i) (fX i) (fZ i) φ) φ y = 0 := by
  induction L with
  | nil => exact hφ
  | cons k L ih =>
    simp only [List.foldr_cons]
    rw [inOp_eq]
    exact mono_vanish (inOp_local (v k) (σ k) (fX k) (fZ k)) V
      (fun w hw => hV k (List.mem_cons_self ..) w hw)
      (ih fun k' hk' => hV k' (List.mem_cons_of_mem _ hk'))

theorem out_in_comm (i k : ι) (hik : ∀ p p', v i p ≠ v k p')
    (hXik : ∀ w, polyW (fX i) w → ∀ p, v k p ≠ w) (hZik : ∀ w, polyW (fZ i) w → ∀ p, v k p ≠ w)
    (hXki : ∀ w, polyW (fX k) w → ∀ p, v i p ≠ w) (hZki : ∀ w, polyW (fZ k) w → ∀ p, v i p ≠ w)
    (hXii : ∀ w, polyW (fX i) w → ∀ p, v i p ≠ w) (φ : Ket W) :
    outOp (v i) (σ i) (fX i) (fZ i) (inOp (v k) (σ k) (fX k) (fZ k) φ) =
      inOp (v k) (σ k) (fX k) (fZ k) (outOp (v i) (σ i) (fX i) (fZ i) φ) := by
  rw [outOp_eq _ _ _ _ hXii, inOp_eq]
  refine mono_comm (outOp_local (v i) (σ i) (fX i) (fZ i)) (inOp_local (v k) (σ k) (fX k) (fZ k))
    ?_ ?_ φ
  · rintro w ⟨p, rfl⟩ (h | h | h)
    · exact hik p _ h
    · exact hXki _ h p rfl
    · exact hZki _ h p rfl
  · rintro w rfl (⟨p, h⟩ | h | h)
    · exact hik p _ h
    · exact hXik _ h _ rfl
    · exact hZik _ h _ rfl

theorem out_out_comm (i k : ι) (hik : ∀ p p', v i p ≠ v k p')
    (hXik : ∀ w, polyW (fX i) w → ∀ p, v k p ≠ w) (hZik : ∀ w, polyW (fZ i) w → ∀ p, v k p ≠ w)
    (hXki : ∀ w, polyW (fX k) w → ∀ p, v i p ≠ w) (hZki : ∀ w, polyW (fZ k) w → ∀ p, v i p ≠ w)
    (hXii : ∀ w, polyW (fX i) w → ∀ p, v i p ≠ w) (hXkk : ∀ w, polyW (fX k) w → ∀ p, v k p ≠ w)
    (φ : Ket W) :
    outOp (v i) (σ i) (fX i) (fZ i) (outOp (v k) (σ k) (fX k) (fZ k) φ) =
      outOp (v k) (σ k) (fX k) (fZ k) (outOp (v i) (σ i) (fX i) (fZ i) φ) := by
  rw [outOp_eq _ _ _ _ hXii, outOp_eq _ _ _ _ hXkk]
  refine mono_comm (outOp_local (v i) (σ i) (fX i) (fZ i)) (outOp_local (v k) (σ k) (fX k) (fZ k))
    ?_ ?_ φ
  · rintro w ⟨p, rfl⟩ (⟨p', h⟩ | h | h)
    · exact hik p p' h.symm
    · exact hXki _ h p rfl
    · exact hZki _ h p rfl
  · rintro w ⟨p, rfl⟩ (⟨p', h⟩ | h | h)
    · exact hik p' p h
    · exact hXik _ h p rfl
    · exact hZik _ h p rfl

/-- `lem:coherent-gadget` (b),(d) for all `T` sites of a block at once: the
gadgets of the sites in `L` (disjoint vertex sets, switch and frame
polynomials reading no gadget vertex), applied to the `T`-teleported input
layers of all of them, give a record-dependent amplitude times the output
layers (live qubits on the `A₄`, dummies on the `B₄`). -/
theorem gadgets_apply (L : List ι) (nd : L.Nodup) (hσ : ∀ i ∈ L, σ i ≠ .identity)
    (hdisj : ∀ i ∈ L, ∀ k ∈ L, i ≠ k → ∀ p p', v i p ≠ v k p')
    (hX : ∀ i ∈ L, ∀ k ∈ L, ∀ w, polyW (fX i) w → ∀ p, v k p ≠ w)
    (hZ : ∀ i ∈ L, ∀ k ∈ L, ∀ w, polyW (fZ i) w → ∀ p, v k p ≠ w)
    (φ : Ket W) (hφ : ∀ y, (∃ k ∈ L, ∃ p, p ≠ (0, .A) ∧ y (v k p) = true) → φ y = 0) :
    ∃ B : (W → Bool) → ℂ,
      (∀ y y' : W → Bool,
        (∀ k ∈ L, ∀ c : Fin 4, ∀ J, y (v k (c.castSucc, J)) = y' (v k (c.castSucc, J))) →
        (∀ k ∈ L, ∀ w, polyW (fX k) w → y w = y' w) → B y = B y') ∧
      L.foldl (fun Ψ i => gadgetRot (σ i) (v i) (fX i) Ψ)
          (L.foldr (fun i φ => inOp (v i) (σ i) (fX i) (fZ i) φ) φ) =
        fun z => B z * L.foldr (fun i φ => outOp (v i) (σ i) (fX i) (fZ i) φ) φ z := by
  induction L generalizing φ with
  | nil =>
    refine ⟨fun _ => 1, fun _ _ _ _ => rfl, ?_⟩
    funext z; simp
  | cons i L ih =>
    have hiL : i ∉ L := (List.nodup_cons.mp nd).1
    have ndL : L.Nodup := (List.nodup_cons.mp nd).2
    have mi : i ∈ i :: L := List.mem_cons_self ..
    have mL : ∀ k ∈ L, k ∈ i :: L := fun k hk => List.mem_cons_of_mem _ hk
    have hne : ∀ k ∈ L, i ≠ k := fun k hk e => hiL (e ▸ hk)
    -- the first gadget
    set φ' := L.foldr (fun i φ => inOp (v i) (σ i) (fX i) (fZ i) φ) φ with hφ'
    have hv' : ∀ y, (∃ p, p ≠ (0, .A) ∧ y (v i p) = true) → φ' y = 0 := by
      intro y ⟨p, hp, hy⟩
      refine inFold_vanish v σ fX fZ L (fun w => ∃ p, p ≠ (0, .A) ∧ v i p = w) ?_ ?_ y
        ⟨_, ⟨p, hp, rfl⟩, hy⟩
      · rintro k hk w ⟨p, -, rfl⟩
        exact hdisj i mi k (mL k hk) (hne k hk) p _
      · rintro y ⟨w, ⟨p, hp, rfl⟩, hy⟩
        exact hφ y ⟨i, mi, p, hp, hy⟩
    obtain ⟨β, hβ, hfu⟩ := frame_update_rot (v i) (σ i) (hσ i mi) (fX i) (fZ i)
      (fun t ht w hw p => hX i mi i mi w ⟨t, ht, hw⟩ p)
      (fun t ht w hw p => hZ i mi i mi w ⟨t, ht, hw⟩ p)
    have h1 : gadgetRot (σ i) (v i) (fX i) (inOp (v i) (σ i) (fX i) (fZ i) φ') =
        diagOp β (outOp (v i) (σ i) (fX i) (fZ i) φ') := by
      funext z; exact hfu φ' hv' z
    -- the phase `β` commutes with the other gadgets
    have h2 : ∀ (M : List ι), (∀ k ∈ M, k ∈ L) → ∀ Ψ : Ket W,
        M.foldl (fun Ψ i => gadgetRot (σ i) (v i) (fX i) Ψ) (diagOp β Ψ) =
          diagOp β (M.foldl (fun Ψ i => gadgetRot (σ i) (v i) (fX i) Ψ) Ψ) := by
      intro M hM
      induction M with
      | nil => intro Ψ; rfl
      | cons k M ihM =>
        intro Ψ
        have hk := hM k (List.mem_cons_self ..)
        simp only [List.foldl_cons]
        rw [gadgetRot_diag (σ k) (v k) (fX k) β ?_ Ψ,
          ihM (fun k' hk' => hM k' (List.mem_cons_of_mem _ hk'))]
        intro x x' hx
        apply hβ
        · intro c J
          exact hx _ fun ⟨p, hp⟩ => hdisj i mi k (mL k hk) (hne k hk) _ p hp.symm
        · intro t ht w hw
          exact hx _ fun ⟨p, hp⟩ => hX i mi k (mL k hk) w ⟨t, ht, hw⟩ p hp
    -- the output layer of `i` commutes with the input layers of the others
    have h3 : ∀ (M : List ι), (∀ k ∈ M, k ∈ L) → ∀ Ψ : Ket W,
        outOp (v i) (σ i) (fX i) (fZ i) (M.foldr (fun i φ => inOp (v i) (σ i) (fX i) (fZ i) φ) Ψ) =
          M.foldr (fun i φ => inOp (v i) (σ i) (fX i) (fZ i) φ) (outOp (v i) (σ i) (fX i) (fZ i) Ψ) := by
      intro M hM Ψ
      induction M with
      | nil => rfl
      | cons k M ihM =>
        have hk := hM k (List.mem_cons_self ..)
        simp only [List.foldr_cons]
        rw [out_in_comm v σ fX fZ i k (hdisj i mi k (mL k hk) (hne k hk))
          (hX i mi k (mL k hk)) (hZ i mi k (mL k hk)) (hX k (mL k hk) i mi) (hZ k (mL k hk) i mi)
          (hX i mi i mi), ihM (fun k' hk' => hM k' (List.mem_cons_of_mem _ hk'))]
    have h4 : ∀ (M : List ι), (∀ k ∈ M, k ∈ L) → ∀ Ψ : Ket W,
        M.foldr (fun i φ => outOp (v i) (σ i) (fX i) (fZ i) φ) (outOp (v i) (σ i) (fX i) (fZ i) Ψ) =
          outOp (v i) (σ i) (fX i) (fZ i) (M.foldr (fun i φ => outOp (v i) (σ i) (fX i) (fZ i) φ) Ψ) := by
      intro M hM Ψ
      induction M with
      | nil => rfl
      | cons k M ihM =>
        have hk := hM k (List.mem_cons_self ..)
        simp only [List.foldr_cons]
        rw [ihM (fun k' hk' => hM k' (List.mem_cons_of_mem _ hk')),
          out_out_comm v σ fX fZ i k (hdisj i mi k (mL k hk) (hne k hk))
            (hX i mi k (mL k hk)) (hZ i mi k (mL k hk)) (hX k (mL k hk) i mi)
            (hZ k (mL k hk) i mi) (hX i mi i mi) (hX k (mL k hk) k (mL k hk))]
    -- the remaining gadgets, by induction
    have hφo : ∀ y, (∃ k ∈ L, ∃ p, p ≠ (0, .A) ∧ y (v k p) = true) →
        outOp (v i) (σ i) (fX i) (fZ i) φ y = 0 := by
      rw [outOp_eq _ _ _ _ (hX i mi i mi)]
      intro y ⟨k, hk, p, hp, hy⟩
      refine mono_vanish (outOp_local (v i) (σ i) (fX i) (fZ i))
        (fun w => ∃ k ∈ L, ∃ p, p ≠ (0, .A) ∧ v k p = w) ?_ ?_ y ⟨_, ⟨k, hk, p, hp, rfl⟩, hy⟩
      · rintro w ⟨k, hk, p, -, rfl⟩ ⟨p', hp'⟩
        exact hdisj i mi k (mL k hk) (hne k hk) p' p hp'
      · rintro y ⟨w, ⟨k, hk, p, hp, rfl⟩, hy⟩
        exact hφ y ⟨k, mL k hk, p, hp, hy⟩
    obtain ⟨B', hB', hrest⟩ := ih ndL (fun k hk => hσ k (mL k hk))
      (fun a ha b hb => hdisj a (mL a ha) b (mL b hb)) (fun a ha b hb => hX a (mL a ha) b (mL b hb))
      (fun a ha b hb => hZ a (mL a ha) b (mL b hb)) _ hφo
    refine ⟨fun z => β z * B' z, ?_, ?_⟩
    · intro y y' hr hf
      dsimp only
      rw [hβ y y' (fun c J => hr i mi c J) (fun t ht w hw => hf i mi w ⟨t, ht, hw⟩),
        hB' y y' (fun k hk => hr k (mL k hk)) (fun k hk => hf k (mL k hk))]
    · simp only [List.foldl_cons, List.foldr_cons]
      rw [← hφ', h1, h2 L (fun _ h => h), hφ', h3 L (fun _ h => h), hrest,
        h4 L (fun _ h => h)]
      funext z
      simp only [diagOp]
      ring

end Multi

end DepthReduction.Manuscript.Relay

end
