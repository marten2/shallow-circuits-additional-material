module

public import DepthReduction.Uniform.ShorSeedCompletionFamily
public import DepthReduction.Uniform.ShorSignedCosetTransitionEmit

/-! # A concrete variable-width continuation of the emitted Shor seed clocks -/

@[expose] public section

namespace DepthReduction.Uniform.ShorSeedCompletion

open Circuit NativeBank BigOperators ShorSeedCompletionFamily ShorCountingSeed
open ShorRecursiveSeedBank ShorCountScale ShorProductExtensionPacking Exact.ParallelKetFamilies

noncomputable section

/-- All probes use the same scratch budget, measured at the largest word. -/
abbrev work (u K : ℕ) := ShorSignedCosetTransition.workWidth u K

theorem work_fits (u K : ℕ) (k : Fin K) :
    ShorSignedCosetTransition.workWidth u (k.val+1) ≤ work u K := by
  have lo : k.val+1 ≤ K := Nat.succ_le_of_lt k.isLt
  have mul := Nat.mul_le_mul_left (u+2) lo
  dsimp [work, ShorSignedCosetTransition.workWidth]
  omega

def completion (u K : ℕ) (k : Fin K) : Program (Padded u K (work u K)) :=
  finishOne (Nat.succ_le_of_lt k.isLt) (work_fits u K k)
    (ShorSignedCosetTransition.program u (k.val+1))

theorem completion_exact (u K : ℕ) (k : Fin K) :
    run (completion u K k) (cleanInput (paddedSeed u K k)) =
      cleanInput (paddedCoset u K k) := by
  rw [completion,paddedSeed_eq,paddedCoset]
  apply finishOne_exact
  rw [ShorSignedCosetTransition.program_clean, Exact.SumCosetPrep.prepare_signed]

theorem completion_depth (u K : ℕ) (k : Fin K) :
    depth (completion u K k) ≤ 252*(u+1)*K+17 := by
  rw [completion, finishOne_depth, ShorSignedCosetTransition.program_depth]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt k.isLt)) _

/-- Translate a decoded transition's numeric chart to the padded
probe chart used by the source seed. -/
def completionPorts (u K : ℕ) (k : Fin K) :
    Fin (ShorSignedCosetTransition.width u (k.val+1)) ↪ Padded u K (work u K) :=
  have lo : k.val+1 ≤ K := Nat.succ_le_of_lt k.isLt
  (ShorSignedCosetTransition.chart u (k.val+1)).symm.toEmbedding.trans
    (Function.Embedding.inl.trans (siteLayout u K (work u K) (k.val+1)
      (ShorSignedCosetTransition.workWidth u (k.val+1)) lo (work_fits u K k)).toEmbedding)

theorem completionPorts_data (u K : ℕ) (k : Fin K) (i : Words u (k.val+1)) :
    completionPorts u K k (ShorSignedCosetTransition.chart u (k.val+1) (.inl i)) =
      .inl (i.1, Fin.castLE (Nat.succ_le_of_lt k.isLt) i.2) := by
  simp only [completionPorts, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  rfl

theorem completionPorts_work (u K : ℕ) (k : Fin K)
    (i : Fin (ShorSignedCosetTransition.workWidth u (k.val+1))) :
    ∃ h : i.val < work u K,
      completionPorts u K k (ShorSignedCosetTransition.chart u (k.val+1) (.inr i)) =
        .inr ⟨i.val,h⟩ := by
  simp only [completionPorts, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  exact ⟨i.isLt.trans_le (work_fits u K k),rfl⟩

theorem completion_numbered (u K : ℕ) (k : Fin K) :
    completion u K k =
      (ShorSignedCosetTransition.numbered u (k.val+1)).map (Layer.rename (completionPorts u K k)) := by
  rw [completion, finishOne, Manuscript.Pair.parallel_nil_eq]
  simp only [ShorSignedCosetTransition.program, ShorSignedCosetTransition.numbered,
    Manuscript.Pair.map_rename_rename]
  congr 2
  ext i
  simp [completionPorts,ShorSignedCosetTransition.chart]

/-- The gate bytes emitted for the runtime word dimensions implement
exactly the probe completion used in the padded family. -/
theorem parsed_completion (u K : ℕ) (k : Fin K) (arity bits : Query) (t : Input)
    (rows : arity.eval t 0 = u) (word : bits.eval t 0 = k.val+1)
    (fit : 4*bits.eval t 0 ≤ (t.length+2)^4) :
    ∃ p : Program (Fin (ShorSignedCosetTransition.width u (k.val+1))),
      CircuitCode.read ((ShorSignedCosetTransition.emit arity bits).output t).toList =
        some ⟨ShorSignedCosetTransition.width u (k.val+1),p⟩ ∧
      p.map (Layer.rename (completionPorts u K k)) = completion u K k := by
  refine ⟨ShorSignedCosetTransition.numbered u (k.val+1),?_,(completion_numbered u K k).symm⟩
  have read := ShorSignedCosetTransition.emit_read arity bits t fit
  rwa [rows,word] at read

/-- The arithmetic stages on disjoint probes are overlaid clock by clock. -/
def program (copies u K : ℕ) : Program (Σ _ : Site copies u K, Padded u K (work u K)) :=
  seedOnFamily copies u K (work u K) ++ family (fun i : Site copies u K => completion u K i.2.2)

theorem program_prepares (copies u K : ℕ) :
    depth (program copies u K) ≤ 252*(u+1)*K+20 ∧
    run (program copies u K) (basis (fun _ => false)) =
      productKet (fun i : Site copies u K => cleanInput (paddedCoset u K i.2.2)) := by
  have h := seedOnFamily_finish copies u K (work u K) _ (completion u K)
    (completion_depth u K) (completion_exact u K)
  obtain ⟨dep,act⟩ := h
  exact ⟨dep.trans (by omega),act⟩

private theorem member_depth {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
    [∀ i, DecidableEq (V i)] [DecidableEq (Sigma V)] (p : (i : I) → Program (V i)) (i : I) :
    depth (p i) ≤ depth (family p) := by
  classical
  have lower (is : List I) (mem : i ∈ is) :
      depth (p i) ≤ depth (FamilyPreparation.runTogether V p is) := by
    induction is with
    | nil => simp at mem
    | cons j rest ih =>
      change depth (p i) ≤ depth (parallel (p j) (FamilyPreparation.runTogether V p rest))
      rw [parallel_depth]
      rcases List.mem_cons.mp mem with eq | tail
      · subst j
        exact le_max_left _ _
      · exact le_max_of_le_right (ih tail)
  unfold family FamilyPreparation.program
  dsimp only [depth]
  rw [List.length_map]
  change depth (p i) ≤ depth (parallel (FamilyPreparation.runTogether V p Finset.univ.toList) [])
  rw [parallel_depth]
  exact le_max_of_le_left (lower _ (by simp))

/-- With at least one node, the largest probe is present and determines
the exact growing depth of this physical parallel schedule. -/
theorem program_depth (copies u K : ℕ) (nodes : 0 < copies) (probes : 0 < K) :
    depth (program copies u K) = 252*(u+1)*K+20 := by
  apply Nat.le_antisymm (program_prepares copies u K).1
  let k : Fin K := ⟨K-1,by omega⟩
  let i : Site copies u K := (⟨0,nodes⟩,0,k)
  have lower := member_depth (fun j : Site copies u K => completion u K j.2.2) i
  change depth (completion u K k) ≤ _ at lower
  have kWidth : k.val+1 = K := by change K-1+1 = K; omega
  rw [completion, finishOne_depth, ShorSignedCosetTransition.program_depth, kWidth] at lower
  have sum : depth (program copies u K) =
      depth (seedOnFamily copies u K (work u K)) +
        depth (family (fun j : Site copies u K => completion u K j.2.2)) := by
    simp [program,depth]
  rw [sum,seedOnFamily_depth]
  omega

theorem program_width (copies u K : ℕ) (positive : 0 < K) :
    Fintype.card (Σ _ : Site copies u K, Padded u K (work u K)) ≤ 6*(copies*width u K) := by
  have h₁ : (u+2)*K ≤ 2*((u+1)*K) := by
    calc
      _ ≤ (2*(u+1))*K := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have h₂ : K+1 ≤ 2*((u+1)*K) := by
    have := Nat.mul_le_mul_right K (show 1 ≤ u+1 by omega)
    simp only [one_mul] at this
    omega
  have h₃ : K ≤ (u+1)*K := by
    simpa only [one_mul] using Nat.mul_le_mul_right K (show 1 ≤ u+1 by omega)
  have sizes : (u+1)*K + work u K ≤ 6*((u+1)*K) := by
    dsimp [work,ShorSignedCosetTransition.workWidth]
    omega
  simp only [Fintype.card_sigma,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,width,side]
  calc
    _ ≤ (copies*((u+1)*K))*(6*((u+1)*K)) := by
      convert Nat.mul_le_mul_left (copies*((u+1)*K)) sizes using 1
    _ = _ := by ring

/-- The first three clocks come from the original supplied-square tape.
Their exact padded seed is followed by the clean, phase-one subtraction
on every child site. The clock bound is for this explicit circuit. -/
theorem source_prepares (F : ℕ) (positive : 0 < F) (subtotal : Bool)
    (src : ShorUniform.Source) (level : ℕ) (inside : level < src.tape.length+2)
    (fit : level ≤ (2*(ShorManySumRadixCountDecode.arity (ShorManySumRadixScatter.rows subtotal src)+1)).log2)
    (grow : 1 ≤ radixDigits F (2*(ShorManySumRadixCountDecode.arity
      (ShorManySumRadixScatter.rows subtotal src)+1)) level) :
    let N := 2*(ShorManySumRadixCountDecode.arity (ShorManySumRadixScatter.rows subtotal src)+1)
    let b := radixDigits F N level
    let a := Exact.SumTree.nodes (2^b) (parentHeight F)
    let u := Exact.RadixColumn.Size b
    let W := a*width u (2*b)
    let seed := repeatedProgram a u (2*b)
    CircuitCode.read ((indexedOutput 1 (emitShorParentSeeds F subtotal) src.tape level).toList) = some ⟨W,seed⟩ ∧
    depth (program a u (2*b)) ≤ 252*(u+1)*(2*b)+20 ∧
    Fintype.card (Σ _ : Site a u (2*b), Padded u (2*b) (work u (2*b))) ≤ 6*N^(parentHeight F+8) ∧
    run (program a u (2*b)) (basis (fun _ => false)) =
      productKet (fun i : Site a u (2*b) => cleanInput (paddedCoset u (2*b) i.2.2)) := by
  intro N b a u W seed
  obtain ⟨read,_,widthBound,_⟩ := emitShorParentSeeds_prepares F positive subtotal src level inside fit grow
  have bpos : 0 < 2*b := Nat.mul_pos (by decide) grow
  have ⟨dep,act⟩ := program_prepares a u (2*b)
  exact ⟨read,dep,(program_width a u (2*b) bpos).trans (Nat.mul_le_mul_left _ widthBound),act⟩

end

end DepthReduction.Uniform.ShorSeedCompletion
