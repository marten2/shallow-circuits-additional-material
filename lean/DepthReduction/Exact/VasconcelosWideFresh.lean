module

public import DepthReduction.Manuscript.ApproxParallel
public import DepthReduction.Exact.VasconcelosWideCircuit
public import DepthReduction.Exact.VasconcelosWideReflection

/-! # Wide synthesis with disjoint fresh workspace

Each module is placed on shared logical wires and its own zero
workspace. The estimate covers the entire ambient output. -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideFresh

open Circuit Manuscript ObliviousAA LocalParallel
open VasconcelosWideCircuit (Allowed allowed_append allowed_place idle_clean place_equiv count_place)
open VasconcelosWideReflection (wideUnitary wideUnitary_apply)
open Paper.Composition (Register)

noncomputable section

variable {L A B R : Type} [Fintype L] [Fintype A] [Fintype B] [Fintype R]
  [DecidableEq L] [DecidableEq A] [DecidableEq B] [DecidableEq R]

/-- The full-output norm error up to a common phase, as used in the
wide synthesis certificate. -/
def WideApprox (p : CProgram (L ⊕ A)) (U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L)
    (ε : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : RegisterKet L,
    ‖WithLp.toLp 2 (crun p (cleanEmbedding L A ψ).ofLp) -
      z • cleanEmbedding L A (U ψ)‖ ≤ ε * ‖ψ‖

private theorem embedding_ket {V S : Type} [Fintype V] [Fintype S]
    [DecidableEq V] [DecidableEq S] (ψ : RegisterKet V) :
    (cleanEmbedding V S ψ).ofLp = cleanInput ψ.ofLp :=
  funext (cleanEmbedding_apply ψ)

private theorem lift_assoc (ψ : RegisterKet L) :
    wireIsometry (Equiv.sumAssoc L A B)
      (cleanEmbedding (L ⊕ A) B (cleanEmbedding L A ψ)) =
    cleanEmbedding L (A ⊕ B) ψ := by
  apply WithLp.ofLp_injective 2
  change relabel (Equiv.sumAssoc L A B)
    ((cleanEmbedding (L ⊕ A) B (cleanEmbedding L A ψ)).ofLp) = _
  rw [embedding_ket, embedding_ket, nested_input, embedding_ket]

private theorem lift_swap (ψ : RegisterKet L) :
    wireIsometry (Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm A B))
      (cleanEmbedding L (A ⊕ B) ψ) = cleanEmbedding L (B ⊕ A) ψ := by
  apply WithLp.ofLp_injective 2
  funext v
  change (cleanEmbedding L (A ⊕ B) ψ).ofLp
    (v ∘ Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm A B)) = _
  simp only [cleanEmbedding_apply, cleanInput]
  have zeros : (∀ a : A ⊕ B, v (.inr (Equiv.sumComm A B a)) = false) ↔
      (∀ b : B ⊕ A, v (.inr b) = false) :=
    ⟨fun h b => by simpa only [Equiv.apply_symm_apply] using h ((Equiv.sumComm A B).symm b),
      fun h a => h _⟩
  change (if ∀ a : A ⊕ B, v (.inr (Equiv.sumComm A B a)) = false then _ else 0) = _
  simp only [zeros]
  rfl

private theorem wire_comp {V W Z : Type} [Fintype V] [Fintype W] [Fintype Z]
    [DecidableEq V] [DecidableEq W] [DecidableEq Z]
    (e : V ≃ W) (f : W ≃ Z) (v : RegisterKet V) :
    wireIsometry (e.trans f) v = wireIsometry f (wireIsometry e v) := rfl

/-- Appending idle zero wires and relabeling preserves error when the
layout transports the two zero embeddings to the combined one. -/
theorem WideApprox.fresh_place
    (e : ((L ⊕ A) ⊕ B) ≃ L ⊕ R)
    (embeds : ∀ ψ : RegisterKet L, wireIsometry e
      (cleanEmbedding (L ⊕ A) B (cleanEmbedding L A ψ)) = cleanEmbedding L R ψ)
    {p : CProgram (L ⊕ A)} {U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L} {ε : ℝ}
    (h : WideApprox p U ε) :
    WideApprox (cplace e.toEmbedding
      (cplace (Function.Embedding.inl : (L ⊕ A) ↪ (L ⊕ A) ⊕ B) p)) U ε := by
  obtain ⟨z, hz, h⟩ := h
  let lift := (wireIsometry e).comp (cleanEmbedding (L ⊕ A) B)
  let q := cplace (Function.Embedding.inl : (L ⊕ A) ↪ (L ⊕ A) ⊕ B) p
  have lift_action (v : RegisterKet (L ⊕ A)) : (lift v).ofLp = relabel e (cleanInput v.ofLp) := by
    change relabel e ((cleanEmbedding (L ⊕ A) B v).ofLp) = _
    rw [embedding_ket]
  have composed (v : RegisterKet (L ⊕ A)) :
      WithLp.toLp 2 (crun (cplace e.toEmbedding q) (lift v).ofLp) =
        lift (WithLp.toLp 2 (crun p v.ofLp)) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, lift_action, place_equiv, lift_action, WithLp.ofLp_toLp]
    rw [show q = _ from rfl, idle_clean]
  refine ⟨z, hz, fun ψ => ?_⟩
  change ‖WithLp.toLp 2 (crun (cplace e.toEmbedding q) (cleanEmbedding L R ψ).ofLp) -
    z • cleanEmbedding L R (U ψ)‖ ≤ ε*‖ψ‖
  rw [← embeds ψ, ← embeds (U ψ)]
  change ‖WithLp.toLp 2 (crun (cplace e.toEmbedding q) (lift (cleanEmbedding L A ψ)).ofLp) -
    z • lift (cleanEmbedding L A (U ψ))‖ ≤ _
  rw [composed, ← map_smul, ← map_sub, lift.norm_map]
  exact h ψ

/-- Add the two full-space errors on the common layout. The physical
second call is isometric on the entire space, including leakage. -/
theorem WideApprox.append {p q : CProgram (L ⊕ A)}
    {U V : RegisterKet L →ₗᵢ[ℂ] RegisterKet L} {ε δ fan cap : ℝ}
    (hp : WideApprox p U ε) (hq : WideApprox q V δ) (oq : Allowed fan cap q) :
    WideApprox (p++q) (V.comp U) (ε+δ) := by
  obtain ⟨z, hz, hp⟩ := hp
  obtain ⟨t, ht, hq⟩ := hq
  refine ⟨z*t, by rw [norm_mul, hz, ht, one_mul], fun ψ => ?_⟩
  let J := cleanEmbedding L A
  let Q := wideUnitary q oq
  let a := WithLp.toLp 2 (crun p (J ψ).ofLp)
  let b := J (U ψ)
  let c := J (V (U ψ))
  have compiled : WithLp.toLp 2 (crun (p++q) (J ψ).ofLp) = Q a := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, crun_append, show (Q a).ofLp = crun q a.ofLp from wideUnitary_apply q oq a]
  have first : ‖a-z • b‖ ≤ ε*‖ψ‖ := hp ψ
  have second : ‖Q b-t • c‖ ≤ δ*‖ψ‖ := by
    have eq : Q b = WithLp.toLp 2 (crun q b.ofLp) := by
      apply WithLp.ofLp_injective 2
      rw [show (Q b).ofLp = _ from wideUnitary_apply q oq b, WithLp.ofLp_toLp]
    rw [eq]
    simpa only [U.norm_map] using hq (U ψ)
  rw [compiled]
  change ‖Q a-(z*t) • c‖ ≤ (ε+δ)*‖ψ‖
  have split : Q a-(z*t) • c = Q (a-z • b)+z • (Q b-t • c) := by
    simp only [map_sub, map_smul, smul_sub, smul_smul]
    abel
  rw [split]
  apply (norm_add_le _ _).trans
  rw [Q.norm_map, norm_smul, hz, one_mul, add_mul]
  exact add_le_add first second

/-- One wide approximate module with private work and an ideal
isometry on the shared logical register. -/
structure FreshBlock (L : Type) [Fintype L] [DecidableEq L] (fan cap : ℝ) where
  work : Register
  program : CProgram (L ⊕ work.Wire)
  allowed : Allowed fan cap program
  ideal : RegisterKet L →ₗᵢ[ℂ] RegisterKet L
  error : ℝ
  approximate : WideApprox program ideal error

variable {fan cap : ℝ}

def FreshBlock.idealRun : List (FreshBlock L fan cap) → RegisterKet L →ₗᵢ[ℂ] RegisterKet L
  | [] => LinearIsometry.id
  | b :: bs => (idealRun bs).comp b.ideal

/-- Schedule wide modules serially, with separate zero work for each
module. Error, workspace, depth, and gate count all add. -/
theorem FreshBlock.schedule (bs : List (FreshBlock L fan cap)) :
    ∃ (R : Register) (p : CProgram (L ⊕ R.Wire)),
      Allowed fan cap p ∧ WideApprox p (idealRun bs) (bs.map FreshBlock.error).sum ∧
      cdepth p = (bs.map (fun b => cdepth b.program)).sum ∧
      Fintype.card R.Wire = (bs.map (fun b => Fintype.card b.work.Wire)).sum ∧
      cgateCount p = (bs.map (fun b => cgateCount b.program)).sum := by
  induction bs with
  | nil =>
    let R : Register := ⟨Empty, inferInstance, inferInstance⟩
    refine ⟨R, [], fun _ h => (List.not_mem_nil h).elim, ⟨1, by simp, ?_⟩, rfl, ?_, rfl⟩
    · intro ψ
      simp [idealRun, crun]
    · change Fintype.card Empty = 0
      simp
  | cons b bs ih =>
    obtain ⟨R, p, ok, hp, depth, width, count⟩ := ih
    let eL := Equiv.sumAssoc L b.work.Wire R.Wire
    let eR₁ := Equiv.sumAssoc L R.Wire b.work.Wire
    let eR₂ := Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm R.Wire b.work.Wire)
    let eR := eR₁.trans eR₂
    let left := cplace eL.toEmbedding
      (cplace (Function.Embedding.inl : (L ⊕ b.work.Wire) ↪ (L ⊕ b.work.Wire) ⊕ R.Wire) b.program)
    let right := cplace eR.toEmbedding
      (cplace (Function.Embedding.inl : (L ⊕ R.Wire) ↪ (L ⊕ R.Wire) ⊕ b.work.Wire) p)
    have ol : Allowed fan cap left := allowed_place _ (allowed_place _ b.allowed)
    have or : Allowed fan cap right := allowed_place _ (allowed_place _ ok)
    have hl : WideApprox left b.ideal b.error :=
      b.approximate.fresh_place eL lift_assoc
    have hr : WideApprox right (idealRun bs) (bs.map FreshBlock.error).sum :=
      hp.fresh_place eR fun ψ => by
        rw [show eR = _ from rfl, wire_comp, show eR₁ = _ from rfl, lift_assoc, show eR₂ = _ from rfl,
          lift_swap]
    refine ⟨b.work.sum R, left++right, allowed_append ol or, ?_, ?_, ?_, ?_⟩
    · simpa only [idealRun, List.map_cons, List.sum_cons] using hl.append hr or
    · have app : cdepth (left++right) = cdepth left+cdepth right := List.length_append
      simp only [app, left, right, cplace_depth, depth, List.map_cons, List.sum_cons]
    · change Fintype.card (b.work.Wire ⊕ R.Wire) = _
      simp [width]
    · simp only [cgateCount_append, left, right, count_place, count, List.map_cons, List.sum_cons]

end

end DepthReduction.Exact.VasconcelosWideFresh
