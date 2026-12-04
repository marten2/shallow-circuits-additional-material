module

public import DepthReduction.ExtractionOrdering
public import DepthReduction.RoundUndo

/-! # Scheduling two disjoint programs on the same physical register -/

@[expose] public section

namespace DepthReduction.Circuit.OverlappingPrograms

open ExtractionOrdering
open Pairing.PreparationUndo (reflectionProgram)

variable {W : Type} [DecidableEq W]

/-- A program uses only wires satisfying the indicated predicate. -/
def Uses (p : Program W) (P : W → Prop) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, ∀ w ∈ g.support, P w

namespace Uses

theorem mono {p : Program W} {P Q : W → Prop} (h : Uses p P) (imp : ∀ w, P w → Q w) :
    Uses p Q :=
  fun l hl g hg w hw => imp w (h l hl g hg w hw)

theorem rename {Z : Type} [DecidableEq Z] {p : Program W} {P : W → Prop} {Q : Z → Prop}
    (h : Uses p P) (e : W ↪ Z) (hmap : ∀ w, P w → Q (e w)) :
    Uses (p.map (Layer.rename e)) Q := by
  intro l hl g hg z hz
  obtain ⟨l, hm, rfl⟩ := List.mem_map.mp hl
  obtain ⟨g, hgm, rfl⟩ := List.mem_map.mp hg
  rw [Gate.support_rename] at hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
  exact hmap w (h l hm g hgm w hw)

theorem parallel {Z : Type} [DecidableEq Z] {p : Program W} {q : Program Z}
    {P : W → Prop} {Q : Z → Prop} (hp : Uses p P) (hq : Uses q Q) :
    Uses (parallel p q) (Sum.elim P Q) := by
  have layer {l : Layer W} {r : Layer Z}
      (hl : ∀ g ∈ l.gates, ∀ w ∈ g.support, P w)
      (hr : ∀ g ∈ r.gates, ∀ w ∈ g.support, Q w) :
      ∀ g ∈ (parallelLayer l r).gates, ∀ w ∈ g.support, Sum.elim P Q w := by
    intro g hg w hw
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨g, hgm, rfl⟩ := List.mem_map.mp h
      rw [Gate.support_rename] at hw
      obtain ⟨w, hwm, rfl⟩ := Finset.mem_map.mp hw
      exact hl g hgm w hwm
    · obtain ⟨g, hgm, rfl⟩ := List.mem_map.mp h
      rw [Gate.support_rename] at hw
      obtain ⟨w, hwm, rfl⟩ := Finset.mem_map.mp hw
      exact hr g hgm w hwm
  induction p generalizing q with
  | nil =>
    intro l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    exact layer (fun _ h => (List.not_mem_nil h).elim) (hq r hr)
  | cons a p ih =>
    cases q with
    | nil =>
      intro l hl
      change l ∈ (a :: p).map (parallelLayer · idle) at hl
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
      exact layer (hp a ha) (fun _ h => (List.not_mem_nil h).elim)
    | cons b q =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact layer (hp _ (by simp)) (hq _ (by simp))
      · exact ih (fun l hl => hp l (List.mem_cons_of_mem _ hl))
          (fun l hl => hq l (List.mem_cons_of_mem _ hl)) l hl

open FamilyPreparation in
omit [DecidableEq W] in
private theorem bundled {I : Type} (T : I → Type) [∀ i, DecidableEq (T i)]
    (place : ((i : I) × T i) ↪ W) (p : (i : I) → Program (T i)) (is : List I) (P : W → Prop)
    (h : ∀ i ∈ is, Uses (p i) (fun w => P (place ⟨i,w⟩))) :
    Uses (runTogether T p is) (fun w => P (place (index T is w))) := by
  induction is with
  | nil => intro l hl; exact (List.not_mem_nil hl).elim
  | cons i is ih =>
    have head := h i (by simp)
    have tail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    exact (head.parallel tail).mono (fun w e => by cases w <;> exact e)

open FamilyPreparation in
theorem family {I : Type} (T : I → Type) [∀ i, DecidableEq (T i)]
    (place : ((i : I) × T i) ↪ W) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (T i)) (P : W → Prop)
    (h : ∀ i ∈ is, Uses (p i) (fun w => P (place ⟨i,w⟩))) :
    Uses (FamilyPreparation.program T place is nd p) P := by
  have groupUses := bundled T place p is P h
  classical
  have empty : Uses ([] : Program (Unused T place is nd)) (fun _ => False) :=
    fun _ hl => (List.not_mem_nil hl).elim
  exact (groupUses.parallel empty).rename (layout T place is nd).toEmbedding (fun w e => by
    cases w with
    | inl b => exact e
    | inr b => exact e.elim)

theorem reverse {p : Program W} {P : W → Prop} (h : Uses p P) :
    Uses (Pairing.PreparationUndo.reverse p) P := by
  intro l hl g hg w hw
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  exact h a (List.mem_reverse.mp ha) g (List.mem_reverse.mp hg) w hw


end Uses

/-- Every gate in one program has support disjoint from every gate in the other. -/
def Separate (p q : Program W) : Prop :=
  ∀ l ∈ p, ∀ r ∈ q, ∀ g ∈ l.gates, ∀ h ∈ r.gates, Disjoint g.support h.support

theorem separate_of_uses {p q : Program W} {P Q : W → Prop} (hp : Uses p P) (hq : Uses q Q)
    (hne : ∀ w, P w → Q w → False) : Separate p q := by
  intro l hl r hr g hg h hh
  exact Finset.disjoint_left.mpr fun w hg' hh' => hne w (hp l hl g hg w hg') (hq r hr h hh w hh')

theorem separate_tail {l r : Layer W} {p q : Program W} (h : Separate (l :: p) (r :: q)) :
    Separate p q :=
  fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

/-- Zip disjoint circuits while preserving each circuit's own clock order. -/
def zip : (p q : Program W) → Separate p q → Program W
  | [], q, _ => q
  | l :: p, [], _ => l :: p
  | l :: p, r :: q, h =>
    ⟨l.gates ++ r.gates, List.pairwise_append.mpr
      ⟨l.disjoint, r.disjoint, h l (by simp) r (by simp)⟩⟩ :: zip p q (separate_tail h)

theorem zip_depth (p q : Program W) (h : Separate p q) :
    depth (zip p q h) = max (depth p) (depth q) := by
  induction p generalizing q with
  | nil => simp [zip, depth]
  | cons l p ih =>
    cases q with
    | nil => simp [zip, depth]
    | cons r q =>
      change depth (zip p q (separate_tail h)) + 1 = max (depth p + 1) (depth q + 1)
      rw [ih]
      omega

private theorem commute_run (p : Program W) (r : Layer W)
    (h : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ f ∈ r.gates, Disjoint g.support f.support) (ψ : Ket W) :
    run p (sweep r.gates ψ) = sweep r.gates (run p ψ) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    rw [run_cons, sweep_commute _ _ (h l (by simp)), ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), ← run_cons]

theorem zip_run (p q : Program W) (h : Separate p q) (ψ : Ket W) :
    run (zip p q h) ψ = run q (run p ψ) := by
  induction p generalizing q ψ with
  | nil => rfl
  | cons l p ih =>
    cases q with
    | nil => rfl
    | cons r q =>
      rw [zip, run_cons, sweep_append, ih, commute_run p r
        (fun a ha => h a (List.mem_cons_of_mem _ ha) r (by simp))]
      rfl

theorem zip_reflection {p q : Program W} (h : Separate p q)
    (hp : reflectionProgram p) (hq : reflectionProgram q) : reflectionProgram (zip p q h) := by
  induction p generalizing q with
  | nil => exact hq
  | cons l p ih =>
    cases q with
    | nil => exact hp
    | cons r q =>
      intro a ha g hg
      rcases List.mem_cons.mp ha with rfl | ht
      · exact (List.mem_append.mp hg).elim (hp l (by simp) g) (hq r (by simp) g)
      · exact ih (separate_tail h) (fun a ha => hp a (List.mem_cons_of_mem _ ha))
          (fun a ha => hq a (List.mem_cons_of_mem _ ha)) a ht g hg

end DepthReduction.Circuit.OverlappingPrograms
