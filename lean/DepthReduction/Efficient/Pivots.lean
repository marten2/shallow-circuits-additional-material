module

public import DepthReduction.Scatter

/-! # The optimized rotation circuit between exterior Cliffords

A port is allocated to each earlier/later anticommuting pair. The stage
constructor emits only native disjoint-support layers, including edges that
skip stages. Input port encoding and output Clifford are exterior operations.
-/

@[expose] public section

namespace DepthReduction.Efficient.Pivots
open Circuit Slots

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- One term of the coherent control word, with its pivot value fixed. -/
def controlled (b : Bool) (P : V →ₗ[ℂ] V) := if b then P else LinearMap.id

def word : List (Bool × (V →ₗ[ℂ] V)) → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | (b,Q)::rest => (word rest).comp (controlled b Q)

private theorem phase_twice (b : Bool) (v : V) : phase b • (phase b • v) = v := by
  cases b <;> simp [phase]

private theorem move (P : V →ₗ[ℂ] V) (es : List (Bool × Bool × (V →ₗ[ℂ] V)))
    (comm : ∀ e ∈ es, ∀ v, P (e.2.2 v) = phase e.2.1 • e.2.2 (P v)) (v : V) :
    let E := word (es.map fun (b,_,Q) => (b,Q))
    let sign := es.foldr (fun (b,a,_) t => xor (b && a) t) false
    P (E v) = phase sign • E (P v) := by
  induction es generalizing v with
  | nil => simp [word,phase]
  | cons e es ih =>
    obtain ⟨b,a,Q⟩ := e
    have he := comm (b,a,Q) (by simp)
    have ht := ih (fun t h => comm t (by simp [h]))
    simp only [List.map_cons,List.foldr_cons,word,LinearMap.comp_apply]
    rw [ht]
    cases b <;> cases a <;> simp [controlled,phase,he]
    split <;> simp_all

/-- Pointwise intertwining QᵢJ=JPᵢ. The earlier word may contain any
commutation pattern and the later Clifford control word is arbitrary. -/
theorem intertwine (P : V →ₗ[ℂ] V) (invol : ∀ v, P (P v) = v)
    (es : List (Bool × Bool × (V →ₗ[ℂ] V))) (later : V →ₗ[ℂ] V)
    (comm : ∀ e ∈ es, ∀ v, P (e.2.2 v) = phase e.2.1 • e.2.2 (P v))
    (b : Bool) (v : V) :
    let E := word (es.map fun (x,_,Q) => (x,Q))
    let sign := es.foldr (fun (x,a,_) t => xor (x && a) t) false
    phase sign • later (controlled (!b) P (E v)) = later (controlled b P (E (P v))) := by
  dsimp only
  have hm := move P es comm v
  have hn := move P es comm (P v)
  dsimp only at hm hn
  rw [invol] at hn
  cases b
  · simp only [Bool.not_false,controlled,ite_true,Bool.false_eq_true,ite_false,LinearMap.id_coe,id_eq]
    rw [hm,map_smul,phase_twice]
  · simp only [Bool.not_true,controlled,ite_true,Bool.false_eq_true,ite_false,LinearMap.id_coe,id_eq]
    rw [hn,map_smul]

end Algebra

variable {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]

structure Graph (V : Type) (q : ℕ) where
  stage : V → Fin q
  anticommutes : V → V → Bool

abbrev Port (g : Graph V q) := {e : V × V // g.anticommutes e.1 e.2 ∧ g.stage e.1 < g.stage e.2}
abbrev Wires (g : Graph V q) := V ⊕ Port g

omit [DecidableEq V] in
theorem port_width (g : Graph V q) : Fintype.card (Port g) ≤ Fintype.card V ^ 2 := by
  simpa [pow_two] using Fintype.card_le_of_injective (fun e : Port g => e.val) Subtype.val_injective

noncomputable def singleLayer {W : Type} [DecidableEq W] (ws : Finset W) (had : Bool) : Layer W :=
  ⟨ws.toList.map (fun w => if had then .H w else .T w), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList ws)
    intro a b h; cases had <;> simpa [Gate.support] using h⟩

noncomputable def pivotLayer (g : Graph V q) (s : ℕ) (had : Bool) : Layer (Wires g) :=
  (singleLayer (Finset.univ.filter (fun i => (g.stage i).val = s)) had).rename
    Function.Embedding.inl

noncomputable def stars (g : Graph V q) (s : ℕ) (outgoing : Bool) : Layer (Wires g) :=
  Scatter.layer (fun e : Port g =>
    let pivot := if outgoing then e.val.1 else e.val.2
    if (g.stage pivot).val = s then some pivot else none)

noncomputable def portH (g : Graph V q) (s : ℕ) : Layer (Wires g) :=
  (singleLayer (Finset.univ.filter (fun e : Port g => (g.stage e.val.2).val = s)) true).rename
    Function.Embedding.inr

/-- Retired ports are zero. Every still-encoded port stores the future
pivot bit in the Hadamard basis. -/
noncomputable def encoded (g : Graph V q) (s : ℕ) (ψ : Ket V) (x : Wires g → Bool) :=
  ψ (x ∘ Sum.inl) * ∏ e : Port g,
    if s < (g.stage e.val.2).val then
      scale * phase (x (.inl e.val.2) && x (.inr e))
    else if x (.inr e) then 0 else 1

/-- The actual outgoing fanout layer applies all CZ phases from this
stage, also for edges whose receiving pivot rotates several stages later. -/
theorem stars_exact (g : Graph V q) (s : ℕ) (ψ : Ket V) (x : Wires g → Bool) :
    sweep (stars g s true).gates (encoded g s ψ) x =
      (∏ e : Port g, if (g.stage e.val.1).val = s then
        phase (x (.inl e.val.1) && x (.inl e.val.2)) else 1) * encoded g s ψ x := by
  let src (e : Port g) := if (g.stage e.val.1).val = s then some e.val.1 else none
  change sweep (Scatter.layer src).gates _ _ = _
  rw [Scatter.layer_act]
  have one (e : Port g) :
      (if s < (g.stage e.val.2).val then scale * phase (x (.inl e.val.2) && Scatter.copyWord src x (.inr e))
       else if Scatter.copyWord src x (.inr e) then 0 else 1) =
      (if (g.stage e.val.1).val = s then phase (x (.inl e.val.1) && x (.inl e.val.2)) else 1) *
      (if s < (g.stage e.val.2).val then scale * phase (x (.inl e.val.2) && x (.inr e))
       else if x (.inr e) then 0 else 1) := by
    by_cases emit : (g.stage e.val.1).val = s
    · have live : s < (g.stage e.val.2).val := emit ▸ e.property.2
      cases h₁ : x (.inl e.val.1) <;> cases h₂ : x (.inl e.val.2) <;> cases h₃ : x (.inr e) <;>
        simp [src,Scatter.copyWord,emit,live,phase,h₁,h₃]
    · simp [src,Scatter.copyWord,emit]
  unfold encoded
  change ψ (x ∘ Sum.inl) * (∏ e : Port g, _) = _
  simp only [show ∀ v : V, Scatter.copyWord src x (.inl v) = x (.inl v) from fun _ => rfl]
  rw [Finset.prod_congr rfl (fun e _ => one e),Finset.prod_mul_distrib]
  ring

noncomputable def transition (g : Graph V q) (s : ℕ) : Program (Wires g) :=
  [pivotLayer g s true,stars g s true,portH g (s+1),stars g (s+1) false,
   pivotLayer g (s+1) true,pivotLayer g (s+1) false]

noncomputable def middle (g : Graph V (q+1)) : Program (Wires g) :=
  pivotLayer g 0 false :: (List.range q).flatMap (transition g)

theorem native_depth (g : Graph V (q+1)) : depth (middle g) = (q+1)+5*q := by
  have h (ss : List ℕ) : (ss.flatMap (transition g)).length = 6*ss.length := by
    induction ss with
    | nil => rfl
    | cons n ns ih => simp [transition,List.flatMap_cons,ih,Nat.mul_add,Nat.add_comm]; omega
  simp [depth,middle,h]; omega

theorem twelve_stages (g : Graph V 12) : depth (middle g) = 67 := native_depth g

end DepthReduction.Efficient.Pivots
