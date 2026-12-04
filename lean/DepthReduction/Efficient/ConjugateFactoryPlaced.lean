module

public import DepthReduction.Efficient.ConjugateFactory
public import DepthReduction.Efficient.FactoryPlacement
public import DepthReduction.Efficient.FactoryInverseCompact
public import DepthReduction.Efficient.CubicStage

/-! # Same-depth clean preparation and unpreparation of a coded site -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases

open Circuit NativeBank GeneralClifford
open Efficient.CubicStage (map_clifford clifford_append clifford_parallel)
open Pairing.PreparationUndo

noncomputable section

local instance placedConjugateSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance placedConjugateSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

variable {X : Type} [DecidableEq X]

def preparePlaced (k : ℕ) (e : (Seed k ⊕ CodedPlacement.Work k) ↪ X) : Program (Site k ⊕ X) :=
  Placement.program e (fusedPrepare k)

def clearPlaced (k : ℕ) (e : (Seed k ⊕ NegativeWork k) ↪ X) : Program (Site k ⊕ X) :=
  reverse (Placement.program e (negative k))

theorem placed_exact (k : ℕ) (lo : 3 ≤ k+1)
    (ep : (Seed (k+1) ⊕ CodedPlacement.Work (k+1)) ↪ X) (en : (Seed (k+1) ⊕ NegativeWork (k+1)) ↪ X) :
    run (clearPlaced (k+1) en) (run (preparePlaced (k+1) ep) (basis fun _ => false)) =
      basis (fun _ => false) := by
  let φ := siteState (codedAmplitude k (Encoded.normalization k))
  have hp : run (preparePlaced (k+1) ep) (basis fun _ => false) =
      tensor φ (basis (fun _ : X => false)) :=
    Placement.prepare_exact ep _ _ (fused_prepare_resource k lo)
  have hn : run (Placement.program en (negative (k+1))) (basis fun _ => false) =
      conjKet (tensor φ (basis (fun _ : X => false))) := by
    rw [conjKet_tensor, conjKet_basis]
    exact Placement.prepare_exact en _ _ (negative_exact k lo)
  rw [hp, clearPlaced, reverse_of_conj _ _ _ hn, conjKet_basis]

theorem placed_forward_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) (e : (Seed k ⊕ CodedPlacement.Work k) ↪ X) :
    depth (preparePlaced k e) ≤ 51 := by
  rw [preparePlaced, Placement.program_depth]
  exact fused_prepare_depth k lo hi

theorem placed_reverse_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) (e : (Seed k ⊕ NegativeWork k) ↪ X) :
    depth (clearPlaced k e) ≤ 51 := by
  rw [clearPlaced, reverse_depth, Placement.program_depth]
  simpa only [reverse_depth] using reverse_negative_depth k lo hi

private theorem placement_append {S Q W : Type} [DecidableEq S] [DecidableEq Q] [DecidableEq W]
    (e : (S ⊕ W) ↪ X) (p q : Program ((S ⊕ Q) ⊕ W)) :
    Placement.program e (p ++ q) = Placement.program e p ++ Placement.program e q := by
  classical
  have h (u : Program ((S ⊕ Q) ⊕ W)) :
      parallel u ([] : Program (Placement.Unused e)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [Placement.program, h, List.map_append]

def reverseExterior (k : ℕ) (e : (Seed k ⊕ NegativeWork k) ↪ X) : Program (Site k ⊕ X) :=
  reverse (Placement.program e (exterior k (negativePhases k)))

def reverseSuffix (k : ℕ) (e : (Seed k ⊕ NegativeWork k) ↪ X) : Program (Site k ⊕ X) :=
  reverse (Placement.program e (phasePrefix k (negativePhases k)))

theorem placed_reverse_split (k : ℕ) (e : (Seed k ⊕ NegativeWork k) ↪ X) :
    clearPlaced k e = reverseExterior k e ++ reverseSuffix k e := by
  rw [clearPlaced, negative, prepare_split, placement_append]
  simp only [reverseExterior, reverseSuffix, reverse, List.reverse_append, List.map_append]

theorem reverse_exterior_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) (e : (Seed k ⊕ NegativeWork k) ↪ X) :
    depth (reverseExterior k e) ≤ 15 := by
  rw [reverseExterior, reverse_depth, Placement.program_depth]
  exact negative_exterior_depth k lo hi

theorem reverse_suffix_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) (e : (Seed k ⊕ NegativeWork k) ↪ X) :
    depth (reverseSuffix k e) ≤ 36 := by
  rw [reverseSuffix, reverse_depth, Placement.program_depth]
  exact negative_prefix_depth k lo hi

private theorem reflection_clifford {W : Type} [DecidableEq W] {p : Program W}
    (h : reflectionProgram p) : IsClifford p := by
  intro l hl g hg i e
  subst g
  exact h l hl _ hg

private theorem nil_clifford {W : Type} [DecidableEq W] : IsClifford ([] : Program W) := by
  simp [IsClifford]

private theorem toggle_clifford (k : ℕ) : IsClifford (toggleSite k) := by
  have pauli (n : ℕ) (a b : Fin n → Bool) : IsClifford (NativePauli.program a b) := by
    have kind (s : NativePauli.Kind) (x : Fin n → Bool) :
        ∀ g ∈ (NativePauli.gates s x).gates, ∀ i, g ≠ .T i := by
      intro g hg i
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
      cases s <;> simp [NativePauli.Kind.gate]
    intro l hl
    simp only [NativePauli.program, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> exact kind _ _
  unfold toggleSite
  apply map_clifford
  intro l hl
  exact pauli _ _ _ l (List.mem_of_mem_take hl)

theorem exterior_clifford (k : ℕ) (ps : Polys (Seed k))
    (h : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 5) : IsClifford (exterior k ps) := by
  have a : IsClifford (placeRows k ps (finish ps (codedWrites k))) :=
    map_clifford _ (clifford_parallel _ _ (reflection_clifford (Rows.finish_reflection ps _ h)) nil_clifford)
  have b : IsClifford (correct k ps) :=
    clifford_parallel _ _ (clifford_parallel _ _ nil_clifford (toggle_clifford k)) nil_clifford
  have c : IsClifford (erase k ps) := by
    apply reflection_clifford
    unfold erase
    exact reflection_rename _ (reflection_parallel (FastDecoder.compile_reflection k) reflection_nil)
  exact clifford_append (clifford_append a b) c

private theorem reverse_clifford {W : Type} [DecidableEq W] {p : Program W}
    (h : IsClifford p) : IsClifford (reverse p) := by
  intro l hl g hg i
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  exact h r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

set_option linter.style.haveILetI false in
theorem reverse_exterior_clifford (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10)
    (e : (Seed k ⊕ NegativeWork k) ↪ X) : IsClifford (reverseExterior k e) := by
  unfold reverseExterior
  apply reverse_clifford
  letI : DecidableEq (Placement.Unused e) :=
    inferInstanceAs (DecidableEq {i : X // i ∉ Set.range e})
  letI : DecidableEq (((Seed k ⊕ Site k) ⊕ NegativeWork k) ⊕ Placement.Unused e) :=
    @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (NegativeRegister k))) inferInstance
  unfold Placement.program
  apply map_clifford
  apply clifford_parallel _ _ (exterior_clifford k _ (negative_height k lo hi))
  exact nil_clifford

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases
