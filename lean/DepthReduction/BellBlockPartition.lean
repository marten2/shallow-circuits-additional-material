module

public import DepthReduction.BellExterior
public import DepthReduction.ProbePlus

/-! # The Bell entrance and ordered data word outside the block registers -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit NativeBank Paper.Composition RoundLayout RoundEntrance.Placed ExtractionClifford
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable (s : RoundState)

private theorem data_ext {D R : Type} [DecidableEq D] (us : List (ExtractionClifford.Axis D R)) (q r : R → Bool)
    (eq : ∀ u ∈ us, q u.port = r u.port) (ψ : Ket D) : word us q ψ = word us r ψ := by
  induction us generalizing ψ with
  | nil => rfl
  | cons u us ih =>
    have head : u.action q ψ = u.action r ψ := by unfold ExtractionClifford.Axis.action; rw [eq _ (by simp)]
    change word us q (u.action q ψ) = word us r (u.action r ψ)
    rw [head,ih (fun v h => eq v (List.mem_cons_of_mem _ h))]

theorem inputWord_ext (e : Exterior s → Bool) (xs : Fields s) (ψ : Ket s.old.Wire) :
    word s.inputAxes (assemble s e xs) ψ = word s.inputAxes (external s e) ψ := by
  apply data_ext
  intro u hu
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact probe_ext s _ _ ⟨v,i⟩

private theorem native_coeff (e f : Exterior s → Bool) (xs ys : Fields s) :
    ((bellPairs s.chain.banks s.chain.cut).map fun u => u.coeff (assemble s e xs) (assemble s f ys)) =
    ((bellPairs s.chain.banks s.chain.cut).map fun u => u.coeff (external s e) (external s f)) := by
  apply List.map_congr_left
  intro u hu
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
  simp only [EntranceBell.Pair.coeff,pair,probe_ext,source_ext]

private theorem untouched {w : s.fresh.Wire} (h : w ∈ Set.range (place s)) :
    ∀ u ∈ bellPairs s.chain.banks s.chain.cut, w ∉ u.ports := by
  intro u hu edge
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
  exact outsideBell s w edge h

theorem freshColumn_partition (e f : Exterior s → Bool) (xs ys : Fields s) :
    s.freshColumn (assemble s e xs) (assemble s f ys) =
      if xs = ys then s.freshColumn (external s e) (external s f) else 0 := by
  classical
  have left := bell_columns s.chain.banks s.chain.cut (assemble s e xs) (assemble s f ys)
  apply left.trans
  rw [native_coeff]
  by_cases eq : xs = ys
  · subst ys; rw [ite_eq_left rfl]
    apply Eq.trans _ (bell_columns s.chain.banks s.chain.cut (external s e) (external s f)).symm
    apply congrArg (_ * ·)
    unfold EntranceBell.idleFactor
    congr 1
    apply propext
    constructor <;> intro equal w off
    · rcases em (w ∈ Set.range (place s)) with ⟨p,rfl⟩|away
      · rcases p with ⟨b,w⟩; simp only [external,assemble_at]
      · rw [←assemble_found s f xs away,←assemble_found s e xs away]; exact equal w off
    · rcases em (w ∈ Set.range (place s)) with ⟨p,rfl⟩|away
      · rcases p with ⟨b,w⟩; simp only [assemble_at]
      · rw [assemble_found s f xs away,assemble_found s e xs away]; exact equal w off
  · rw [ite_eq_right eq]
    apply mul_eq_zero_of_right
    unfold EntranceBell.idleFactor
    apply ite_eq_right
    intro same; apply eq
    funext b w
    have used : place s ⟨b,w⟩ ∈ Set.range (place s) := ⟨_,rfl⟩
    simpa only [assemble_at] using (same _ (untouched s used)).symm

/-- Sum over the exterior bits of the input-half Bell measurement. Its
Kronecker factors select exactly the same internal block word on both
sides; the old-data Pauli word depends only on the exterior. -/
theorem bare_flat (e : Exterior s → Bool) (xs : Fields s) (x y : s.old.Wire → Bool) :
    s.bareEntrance x (Sum.elim y (assemble s e xs)) =
      ∑ f : Exterior s → Bool, beforeWriteFront s.chain.banks s.chain.cut (assemble s f xs) *
        (word s.inputAxes (external s f) (basis x) y * s.freshColumn (external s f) (external s e)) := by
  classical
  rw [s.bareExpansion]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let F (t : s.fresh.Wire → Bool) := beforeWriteFront s.chain.banks s.chain.cut t *
    (word s.inputAxes t (basis x) y * s.freshColumn t (assemble s e xs))
  change (∑ t : s.fresh.Wire → Bool, F t) = _
  apply ((partition s).sum_comp F).symm.trans
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro f _
  change (∑ ys : Fields s, beforeWriteFront _ _ (assemble s f ys) *
    (word s.inputAxes (assemble s f ys) (basis x) y * s.freshColumn (assemble s f ys) (assemble s e xs))) = _
  rw [Finset.sum_eq_single xs]
  · rw [freshColumn_partition,ite_eq_left rfl,inputWord_ext]
  · intro ys _ ne; rw [freshColumn_partition,ite_eq_right ne,mul_zero,mul_zero]
  · simp

end
end DepthReduction.Pairing.BlockResidual
