module

public import DepthReduction.Manuscript.BoundedSynthesis

/-! # Exact compression of partitioned arbitrary-single-qubit sources -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Assembly Exact FanoutExpansion
open ObliviousAA (RegisterKet cleanEmbedding)
open Paper.Composition (Register)
open scoped Nat

noncomputable section

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Number of single-qubit replacements in the source. -/
def PartitionedLayer.gateCount (bs : List (PartitionedLayer L)) : ℕ :=
  (bs.map PartitionedLayer.singles).sum

/-- Resource envelopes for bounded synthesis. -/
def VasconcelosBounded.sourceWidth (vas : VasconcelosBounded)
    (bs : List (PartitionedLayer L)) (δ : ℝ) : ℕ :=
  Fintype.card L + PartitionedLayer.gateCount bs *
    (vas.ancillaryConstant*(synthesisPrecision δ+1))

def VasconcelosBounded.sourceDepth (vas : VasconcelosBounded)
    (bs : List (PartitionedLayer L)) (δ : ℝ) : ℕ :=
  bs.length * max (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) 1

private theorem indexed_source (vas : VasconcelosBounded)
    (bs : List (PartitionedLayer L)) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1)
    (ord : ∀ b ∈ bs, OrdinaryProgram b.native) :
    ∃ (R : Register) (p : Program (Fin (Fintype.card (L ⊕ R.Wire)))),
      ApproxOn ((wireIsometry (Fintype.equivFin (L ⊕ R.Wire))).comp (cleanEmbedding L R.Wire))
        p (PartitionedLayer.idealRun bs).toContinuousLinearMap (PartitionedLayer.gateCount bs*δ) ∧
      OrdinaryProgram p ∧
      depth p ≤ vas.sourceDepth bs δ ∧ Fintype.card (L ⊕ R.Wire) ≤ vas.sourceWidth bs δ := by
  obtain ⟨R,p,h,d,w,o⟩ := vas.synthesize_partitioned bs δ hp hs
  let e := Fintype.equivFin (L ⊕ R.Wire)
  refine ⟨R,p.map (Layer.rename e.toEmbedding),(cleanApprox_iff_approxOn _ _ _).mp h |>.rename e,
    ordinary_rename e.toEmbedding (o ord),?_,?_⟩
  · have eq : depth (p.map (Layer.rename e.toEmbedding)) = depth p := List.length_map _
    exact eq.le.trans d
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left w _

private theorem seed_ordinary {n : ℕ} {p : Program (Fin n)} (h : OrdinaryProgram p) :
    ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g := by
  intro l hl g hg
  cases g <;> exact h l hl _ hg

/-- Shallow partitioned sources can be synthesized and compressed to
the manuscript depth. The hypothesis bounds the synthesized depth
using the original logical width. -/
theorem VasconcelosBounded.shallow_partitioned (vas : VasconcelosBounded)
    (bs : List (PartitionedLayer L)) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1)
    (ord : ∀ b ∈ bs, OrdinaryProgram b.native)
    {K : ℕ} (shallow : (vas.sourceDepth bs δ+1)^2 ≤ K*(Fintype.card L+2).log2) :
    ∃ (R a : Register) (q : Program (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ a.Wire)),
      ApproxOn ((cleanEmbedding _ a.Wire).comp
        ((wireIsometry (Fintype.equivFin (L ⊕ R.Wire))).comp (cleanEmbedding L R.Wire)))
        q (PartitionedLayer.idealRun bs).toContinuousLinearMap (PartitionedLayer.gateCount bs*δ) ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ a.Wire) ≤
        widthConstant*K^8*(vas.sourceWidth bs δ+2)^(16+ordinaryExponent*K) := by
  obtain ⟨R,p,h,o,d,w⟩ := indexed_source vas bs δ hp hs ord
  have hw : Fintype.card L ≤ Fintype.card (L ⊕ R.Wire) := by
    rw [Fintype.card_sum]
    omega
  have bound : (p.length+1)^2 ≤ K*(Fintype.card (L ⊕ R.Wire)+2).log2 := by
    calc
      _ ≤ (vas.sourceDepth bs δ+1)^2 := Nat.pow_le_pow_left (Nat.add_le_add_right d 1) _
      _ ≤ K*(Fintype.card L+2).log2 := shallow
      _ ≤ _ := Nat.mul_le_mul_left K (by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) (Nat.add_le_add_right hw 2))
  obtain ⟨a,q,hq,dq,wq⟩ := approx_shallow_after_synthesis _ p _ _ h (seed_ordinary o) bound
  exact ⟨R,a,q,hq,dq,wq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right w 2) _))⟩

/-- The two NC bounds for partitioned arbitrary-single-qubit sources.
The polynomial-width construction records the actual synthesized
width, bounded above by `sourceWidth` and below by the logical width. -/
theorem VasconcelosBounded.nc_partitioned (vas : VasconcelosBounded)
    (bs : List (PartitionedLayer L)) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1)
    (ord : ∀ b ∈ bs, OrdinaryProgram b.native) :
    ∃ (R : Register), Fintype.card (L ⊕ R.Wire) ≤ vas.sourceWidth bs δ ∧
      let n := Fintype.card (L ⊕ R.Wire)
      let J := (wireIsometry (Fintype.equivFin (L ⊕ R.Wire))).comp (cleanEmbedding L R.Wire)
      let V := (PartitionedLayer.idealRun bs).toContinuousLinearMap
      let ε : ℝ := PartitionedLayer.gateCount bs*δ
      (∃ (a : Register) (q : Program (Fin n ⊕ a.Wire)),
        ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q V ε ∧
        depth q ≤ (vas.sourceDepth bs δ ⌈/⌉ (n+2).log2.sqrt)*depthBound ∧
        Fintype.card (Fin n ⊕ a.Wire) ≤ widthConstant*4^8*(n+2)^(16+ordinaryExponent*4)) ∧
      (∃ (a : Register) (q : Program (Fin n ⊕ a.Wire)),
        ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q V ε ∧
        depth q ≤ depthBound ∧
        Fintype.card (Fin n ⊕ a.Wire) ≤ ordinaryPolynomial n (vas.sourceDepth bs δ) *
          2^(ordinaryExponent*(vas.sourceDepth bs δ+1)^2)) := by
  obtain ⟨R,p,h,o,d,w⟩ := indexed_source vas bs δ hp hs ord
  obtain ⟨⟨a,q,hq,dq,wq⟩,⟨b,r,hr,dr,wr⟩⟩ := approx_nc_after_synthesis _ p _ _ h (seed_ordinary o)
  refine ⟨R,w,⟨a,q,hq,?_,wq⟩,⟨b,r,hr,dr,?_⟩⟩
  · apply dq.trans
    apply Nat.mul_le_mul_right
    let k := (Fintype.card (L ⊕ R.Wire)+2).log2.sqrt
    change p.length ⌈/⌉ k ≤ vas.sourceDepth bs δ ⌈/⌉ k
    by_cases hk : k = 0
    · simp [hk]
    · exact (gc_smul_ceilDiv (Nat.pos_of_ne_zero hk)).monotone_l d
  · apply wr.trans
    exact Nat.mul_le_mul
      (by unfold ordinaryPolynomial mainPolynomial; gcongr; exact d)
      (Nat.pow_le_pow_right (by decide) <| Nat.mul_le_mul_left _ <|
        Nat.pow_le_pow_left (Nat.add_le_add_right d 1) _)

end
end DepthReduction.Manuscript
