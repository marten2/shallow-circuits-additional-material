module

public import DepthReduction.Exact.FanoutExpansion
public import DepthReduction.CleanCompose
public import DepthReduction.Manuscript.Consequences

/-! # Constant-depth compilation with existing clean workspace -/

@[expose] public section

namespace DepthReduction.Exact.CleanCompression

open Circuit FanoutExpansion Manuscript.Assembly

/-- Restore the logical coordinates and combine both clean work banks. -/
theorem compress_via {L : Type} [Fintype L] [DecidableEq L] {hStar : ℕ}
    (a : Paper.Composition.Register) (p : Program (L ⊕ a.Wire))
    (f : Ket L → Ket L) (bound : ℕ)
    (action : ∀ ψ, run p (cleanInput ψ) = cleanInput (f ψ))
    (compile : ∀ (e : L ⊕ a.Wire ≃ Fin (Fintype.card (L ⊕ a.Wire))),
      Paper.implementsWithin (p.map (Layer.rename e.toEmbedding)) hStar bound) :
    ∃ (b : Paper.Composition.Register) (q : Program (L ⊕ b.Wire)),
      Clean q f ∧ depth q ≤ hStar ∧ Fintype.card (L ⊕ b.Wire) ≤ bound := by
  let W := L ⊕ a.Wire
  let m := Fintype.card W
  let e : W ≃ Fin m := Fintype.equivFin W
  let numbered := p.map (Layer.rename e.toEmbedding)
  obtain ⟨b, q, clean, qdepth, qwidth⟩ := compile e
  let placement := Equiv.sumCongr e (Equiv.refl b.Wire)
  let assoc := Equiv.sumAssoc (L) a.Wire b.Wire
  let layout := placement.symm.trans assoc
  let out := q.map (Layer.rename layout.toEmbedding)
  refine ⟨a.sum b, out, ?_, ?_, ?_⟩
  · obtain ⟨z, hz, eq⟩ := clean
    refine ⟨z, hz, fun ψ => ?_⟩
    have numbered_action (φ : Ket W) : run numbered (relabel e φ) = relabel e (run p φ) :=
      rename_run ..
    have back (φ : Ket (W ⊕ b.Wire)) : relabel placement.symm (relabel placement φ) = φ := by
      funext y
      apply congrArg φ
      funext j
      simp [Function.comp_def]
    have carry (φ : Ket W) :
        relabel layout (cleanInput (A := b.Wire) (relabel e φ)) =
          relabel assoc (cleanInput (A := b.Wire) φ) := by
      have pack : relabel placement (cleanInput (A := b.Wire) φ) =
          cleanInput (A := b.Wire) (relabel e φ) := rfl
      change relabel assoc (relabel placement.symm (cleanInput (relabel e φ))) = _
      rw [← pack, back]
    have input (δ : Ket (L)) :
        relabel layout (cleanInput (A := b.Wire) (relabel e (cleanInput (A := a.Wire) δ))) =
          cleanInput (A := a.Wire ⊕ b.Wire) δ := by
      rw [carry, nested_input]
    change run out (cleanInput (A := a.Wire ⊕ b.Wire) ψ) =
      z • cleanInput (A := a.Wire ⊕ b.Wire) (f ψ)
    dsimp only [out]
    rw [← input ψ, rename_run, eq, numbered_action, action]
    change z • relabel layout (cleanInput (A := b.Wire) (relabel e (cleanInput (A := a.Wire)
      (f ψ)))) = _
    rw [input]
  · simpa only [out, depth, List.length_map] using qdepth
  · change Fintype.card (L ⊕ (a.Wire ⊕ b.Wire)) ≤ _
    rw [← Fintype.card_congr layout]
    exact qwidth

/-- Compress an ordinary clean circuit and combine its workspace with the
compiler workspace. The compiler's common global phase is retained. -/
theorem compress {L : Type} [Fintype L] [DecidableEq L]
    (a : Paper.Composition.Register) (p : Program (L ⊕ a.Wire))
    (f : Ket L → Ket L) (M D : ℕ)
    (width : Fintype.card (L ⊕ a.Wire) ≤ M) (dep : depth p ≤ D)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, IsOrdinary g)
    (action : ∀ ψ, run p (cleanInput ψ) = cleanInput (f ψ)) :
    ∃ (b : Paper.Composition.Register) (q : Program (L ⊕ b.Wire)),
      Clean q f ∧ depth q ≤ Manuscript.depthBound ∧
      Fintype.card (L ⊕ b.Wire) ≤ ordinaryPolynomial M D *
        2 ^ (ordinaryExponent * (D + 1) ^ 2) := by
  apply compress_via a p f _ action
  intro e
  let numbered := p.map (Layer.rename e.toEmbedding)
  have ord : ∀ l ∈ numbered, ∀ g ∈ l.gates, Seed.ordinary g := by
    intro l hl g hg
    change l ∈ p.map (Layer.rename e.toEmbedding) at hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    change g ∈ r.gates.map (Gate.rename e.toEmbedding) at hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    have og := ordinary r hr u hu
    cases u <;> exact og
  obtain ⟨b, q, clean, qdepth, qwidth⟩ := Manuscript.main.1 _ numbered ord
  refine ⟨b,q,clean,qdepth,qwidth.trans ?_⟩
  have dp : numbered.length ≤ D := by
    simpa only [numbered, List.length_map, depth] using dep
  unfold ordinaryPolynomial mainPolynomial
  gcongr

/-- A native layer can include fanout. Splitting each layer at its T gates
keeps T-depth bounded by the original native depth. -/
theorem compress_native {L : Type} [Fintype L] [DecidableEq L]
    (a : Paper.Composition.Register) (p : Program (L ⊕ a.Wire))
    (f : Ket L → Ket L) (M D : ℕ)
    (width : Fintype.card (L ⊕ a.Wire) ≤ M) (dep : depth p ≤ D)
    (action : ∀ ψ, run p (cleanInput ψ) = cleanInput (f ψ)) :
    ∃ (b : Paper.Composition.Register) (q : Program (L ⊕ b.Wire)),
      Clean q f ∧ depth q ≤ Manuscript.depthBound ∧
      Fintype.card (L ⊕ b.Wire) ≤
        mainPolynomial M D * (2 * M + 2) ^ (mainExponent * (D + 1)^2) := by
  apply compress_via a p f _ action
  intro e
  let numbered := p.map (Layer.rename e.toEmbedding)
  let source := Manuscript.ofOrdinary numbered
  have ds : source.tDepth ≤ D := by
    simpa [source, Manuscript.ofOrdinary_tDepth, numbered, depth] using dep
  obtain ⟨b,q,c,d,w⟩ := Manuscript.const_t_fanout source ds
  have run_eq (ψ : Ket _) : run source.program ψ = run numbered ψ := by
    rw [Manuscript.Source.program_run, Manuscript.ofOrdinary_run]
  refine ⟨b,q,?_,d,w.trans ?_⟩
  · obtain ⟨z,hz,h⟩ := c
    exact ⟨z,hz,fun ψ => by rw [h, run_eq]⟩
  · unfold mainPolynomial
    gcongr

/-- Same native compilation bound when an input circuit already carries a
common unit phase. -/
theorem compress_native_clean {L : Type} [Fintype L] [DecidableEq L]
    (a : Paper.Composition.Register) (p : Program (L ⊕ a.Wire))
    (f : Ket L → Ket L) (M D : ℕ)
    (width : Fintype.card (L ⊕ a.Wire) ≤ M) (dep : depth p ≤ D)
    (action : Clean p f) :
    ∃ (b : Paper.Composition.Register) (q : Program (L ⊕ b.Wire)),
      Clean q f ∧ depth q ≤ Manuscript.depthBound ∧
      Fintype.card (L ⊕ b.Wire) ≤
        mainPolynomial M D * (2 * M + 2) ^ (mainExponent * (D + 1)^2) := by
  obtain ⟨z,hz,h⟩ := action
  have scalar {U V : Type} [Fintype V] (φ : Ket U) :
      cleanInput (A := V) (z • φ) = z • cleanInput φ := by
    funext x
    simp [cleanInput, Pi.smul_apply, smul_eq_mul, mul_ite]
  obtain ⟨b,q,⟨t,ht,eq⟩,dq,wq⟩ :=
    compress_native a p (fun ψ => z • f ψ) M D width dep (fun ψ => by rw [scalar, h])
  refine ⟨b,q,⟨t*z,by simp [ht,hz],fun ψ => ?_⟩,dq,wq⟩
  rw [eq, scalar, smul_smul]

end DepthReduction.Exact.CleanCompression
