module

public import DepthReduction.Manuscript.PairPrograms

/-! # The explicit bounded-arity catalyst preparation template

The manuscript theorem packages this circuit existentially. The uniform
compiler needs its actual program and ancilla type to enumerate a template.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Manuscript Manuscript.Pair CatalystSplitting

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The actual seed and work of the truth-table catalyst preparation. -/
abbrev CanonicalKappaAnc (k : ℕ) := PrepInput k ⊕ PrepWork k

/-- The explicit preparation used as the witness of the catalyst lemma. -/
def canonicalKappaProgram (k : ℕ) : Program (Reg (k+1) ⊕ CanonicalKappaAnc k) :=
  (DepthReduction.Catalyst.Encoding.prepare (pivot k) k).map (Layer.rename (prepEquiv k).toEmbedding)

theorem canonicalKappaProgram_exact (k : ℕ) :
    run (canonicalKappaProgram k) (cleanInput (NativeBank.basis fun _ : Reg (k+1) => false)) =
      cleanInput (kappa (k+1)) := by
  have start : (cleanInput (NativeBank.basis fun _ : Reg (k+1) => false) :
      Ket (Reg (k+1) ⊕ CanonicalKappaAnc k)) =
      relabel (prepEquiv k) (cleanInput (cleanInput (A := Reg (k+1))
        (NativeBank.basis fun _ : PrepInput k => false))) := by
    funext x
    have seed : ((x ∘ prepEquiv k) ∘ Sum.inl) ∘ Sum.inl = fun i => x (.inr (.inl i)) := rfl
    have work (a : PrepWork k) : (x ∘ prepEquiv k) (Sum.inr a) = x (.inr (.inr a)) := rfl
    have data (a : Reg (k+1)) : ((x ∘ prepEquiv k) ∘ Sum.inl) (Sum.inr a) = x (.inl a) := rfl
    simp only [relabel,cleanInput,NativeBank.basis,seed,work,data,funext_iff,Function.comp_apply,Sum.forall]
    split_ifs <;> simp_all
  rw [canonicalKappaProgram,start,rename_run,DepthReduction.Catalyst.Encoding.prepare_exact,← kappa_eq_imageState]
  funext x
  simp only [relabel,cleanInput,DepthReduction.Circuit.tensor,NativeBank.basis]
  have seed : ((x ∘ prepEquiv k) ∘ Sum.inl) ∘ Sum.inl = fun i => x (.inr (.inl i)) := rfl
  have data : ((x ∘ prepEquiv k) ∘ Sum.inl) ∘ Sum.inr = x ∘ Sum.inl := rfl
  have work (a : PrepWork k) : (x ∘ prepEquiv k) (Sum.inr a) = x (.inr (.inr a)) := rfl
  simp only [seed,data,work,funext_iff,Sum.forall]
  split_ifs <;> simp_all

theorem canonicalKappaProgram_resources (k : ℕ) :
    depth (canonicalKappaProgram k) ≤ catDepth (k+1) ∧
      Fintype.card (Reg (k+1) ⊕ CanonicalKappaAnc k) ≤ catWidth (k+1) := by
  obtain ⟨depthBound,widthBound⟩ := DepthReduction.Catalyst.Encoding.prepare_resources (pivot k) k
  have size : Fintype.card (PrepInput k) + Fintype.card (DepthReduction.Catalyst.Encoding.Output
      (Subsets (k+1)) k) = prepWires (k+1) := by
    rw [card_input]
    unfold prepWires
    rw [← card_reg]
  refine ⟨?_,?_⟩
  · simp only [canonicalKappaProgram,depth,List.length_map,catDepth]
    simpa only [size,depth] using depthBound
  · rw [Fintype.card_congr (prepEquiv k).symm,catWidth]
    simpa only [size] using widthBound

/-- The named finite template can replace the existential witness after
checking the physical ancilla placement and all stage resource bounds. -/
def canonicalKappaPrep (k : ℕ) : KappaPrep (k+1) where
  Anc := CanonicalKappaAnc k
  prog := canonicalKappaProgram k
  exact := canonicalKappaProgram_exact k
  depth_le := (canonicalKappaProgram_resources k).1
  width_le := (canonicalKappaProgram_resources k).2

/-- The first clock loads every binary seed qubit by a single Hadamard.
Neither the catalyst register nor the lookup workspace participates. -/
theorem canonicalKappaProgram_first (k : ℕ) :
    ((canonicalKappaProgram k).headD idle).gates =
      (Finset.univ : Finset (PrepInput k)).toList.map (fun q => Gate.H (.inr (.inl q))) := by
  simp only [canonicalKappaProgram,DepthReduction.Catalyst.Encoding.prepare,ResourceEncoding.prepare,
    SignedCube.program,SignedCube.uniformLayer,parallel,parallelLayer,idle,
    Layer.rename,List.map_cons,List.map_nil,List.nil_append,List.append_nil,List.cons_append,List.headD_cons,
    List.map_map,Function.comp_def,Gate.rename,prepEquiv,Equiv.toEmbedding_apply,Equiv.trans_apply,
    Equiv.sumCongr_apply,Equiv.sumComm_apply]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
