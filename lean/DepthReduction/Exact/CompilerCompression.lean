module

public import DepthReduction.Exact.CleanCompression
public import DepthReduction.Manuscript.DepthCompiler

/-! # Clean ordinary and native compression at a chosen depth cap -/

@[expose] public section

namespace DepthReduction.Exact.CompilerCompression

open Circuit Manuscript
open Paper.Composition (Register)

theorem ordinary (C : DepthCompiler) {L : Type} [Fintype L] [DecidableEq L]
    (a : Register) (p : Program (L ⊕ a.Wire)) (f : Ket L → Ket L) (M D : ℕ)
    (width : Fintype.card (L ⊕ a.Wire) ≤ M) (dep : depth p ≤ D)
    (ord : FanoutExpansion.OrdinaryProgram p)
    (action : ∀ ψ, run p (cleanInput ψ) = cleanInput (f ψ)) :
    ∃ (R : Register) (q : Program (L ⊕ R.Wire)),
      Clean q f ∧ depth q ≤ C.hStar ∧ Fintype.card (L ⊕ R.Wire) ≤ C.ordinaryWidth M D := by
  apply CleanCompression.compress_via a p f _ action
  intro e
  let numbered := p.map (Layer.rename e.toEmbedding)
  have no := FanoutExpansion.ordinary_rename e.toEmbedding ord
  have hn : ∀ l ∈ numbered, ∀ g ∈ l.gates, Seed.ordinary g := by
    intro l hl g hg
    have h := no l hl g hg
    cases g <;> exact h
  obtain ⟨R,q,hq,dq,wq⟩ := C.ordinary _ numbered hn
  have len : numbered.length ≤ D := by simpa only [numbered,List.length_map,depth] using dep
  exact ⟨R,q,hq,dq,wq.trans (C.ordinaryWidth_mono width len)⟩

/-- Compress a clean implementation supplied in bounded-spread form on
the numbered wires, retaining the logical coordinates. -/
theorem spread (C : DepthCompiler) {L : Type} [Fintype L] [DecidableEq L]
    (a : Register) (p : Program (L ⊕ a.Wire)) (f : Ket L → Ket L) (M D B : ℕ)
    (width : Fintype.card (L ⊕ a.Wire) ≤ M)
    (action : ∀ ψ, run p (cleanInput ψ) = cleanInput (f ψ))
    (source : ∀ (e : L ⊕ a.Wire ≃ Fin (Fintype.card (L ⊕ a.Wire))),
      ∃ s : Source (Fintype.card (L ⊕ a.Wire)), s.tDepth ≤ D ∧ s.Sparse B ∧
        ∀ ψ, s.run ψ = run (p.map (Layer.rename e.toEmbedding)) ψ) :
    ∃ (R : Register) (q : Program (L ⊕ R.Wire)),
      Clean q f ∧ depth q ≤ C.hStar ∧ Fintype.card (L ⊕ R.Wire) ≤ C.spreadWidth M D B := by
  apply CleanCompression.compress_via a p f _ action
  intro e
  obtain ⟨s,sd,ss,act⟩ := source e
  obtain ⟨R,q,⟨z,hz,hq⟩,dq,wq⟩ := C.spread _ B s ss
  exact ⟨R,q,⟨z,hz,fun ψ => by rw [hq,Source.program_run,act]⟩,dq,
    wq.trans (C.spreadWidth_mono width sd le_rfl)⟩

/-- Handle native fanout by splitting each clock at its T gates and
using the full Clifford spread bound on the physical register. -/
theorem native (C : DepthCompiler) {L : Type} [Fintype L] [DecidableEq L]
    (a : Register) (p : Program (L ⊕ a.Wire)) (f : Ket L → Ket L) (M D : ℕ)
    (width : Fintype.card (L ⊕ a.Wire) ≤ M) (dep : depth p ≤ D)
    (action : ∀ ψ, run p (cleanInput ψ) = cleanInput (f ψ)) :
    ∃ (R : Register) (q : Program (L ⊕ R.Wire)),
      Clean q f ∧ depth q ≤ C.hStar ∧ Fintype.card (L ⊕ R.Wire) ≤ C.spreadWidth M D (2*M) := by
  apply spread C a p f M D (2*M) width action
  intro e
  let numbered := p.map (Layer.rename e.toEmbedding)
  let s := ofOrdinary numbered
  have len : s.tDepth ≤ D := by
    simpa only [s,ofOrdinary_tDepth,numbered,List.length_map,depth] using dep
  have h := s.sparse_full
  have b := Nat.mul_le_mul_left 2 width
  refine ⟨s,len,⟨fun st ht => Sparse.mono b (h.1 st ht),Sparse.mono b h.2⟩,ofOrdinary_run numbered⟩

/-- Preserve the common phase when the source has already been
compiled through an exact clean interface. -/
theorem native_clean (C : DepthCompiler) {L : Type} [Fintype L] [DecidableEq L]
    (a : Register) (p : Program (L ⊕ a.Wire)) (f : Ket L → Ket L) (M D : ℕ)
    (width : Fintype.card (L ⊕ a.Wire) ≤ M) (dep : depth p ≤ D) (action : Clean p f) :
    ∃ (R : Register) (q : Program (L ⊕ R.Wire)),
      Clean q f ∧ depth q ≤ C.hStar ∧ Fintype.card (L ⊕ R.Wire) ≤ C.spreadWidth M D (2*M) := by
  obtain ⟨z,hz,act⟩ := action
  obtain ⟨R,q,⟨t,ht,eq⟩,dq,wq⟩ := native C a p (fun ψ => z • f ψ) M D width dep
    (fun ψ => by rw [cleanInput_smul,act])
  exact ⟨R,q,⟨t*z,by rw [norm_mul,ht,hz,mul_one],fun ψ => by rw [eq,cleanInput_smul,smul_smul]⟩,dq,wq⟩

end DepthReduction.Exact.CompilerCompression
