module

public import DepthReduction.SpreadCorrection

/-! # Native gate supports of the online Clifford teleportation clocks -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread
open Circuit CoherentWrite
noncomputable section

def LayerBound {W : Type} [DecidableEq W] (k : ℕ) (l : Circuit.Layer W) :=
  ∀ g ∈ l.gates, g.support.card ≤ k

def Bound {W : Type} [DecidableEq W] (k : ℕ) (p : Program W) := ∀ l ∈ p, LayerBound k l

private theorem layerRename {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) {l : Circuit.Layer A} (h : LayerBound k l) :
    LayerBound k (l.rename e) := by
  intro g hg
  obtain ⟨g,hm,rfl⟩ := List.mem_map.mp hg
  simpa [Gate.support_rename] using h g hm

theorem Bound.rename {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) {p : Program A}
    (h : Bound k p) : Bound k (p.map (Circuit.Layer.rename e)) := by
  intro l hl; obtain ⟨l,hm,rfl⟩ := List.mem_map.mp hl; exact layerRename e (h l hm)

theorem Bound.append {A : Type} [DecidableEq A] {p q : Program A} (h : Bound k p) (j : Bound k q) :
    Bound k (p++q) := by
  intro l hl; exact (List.mem_append.mp hl).elim (h l) (j l)

private theorem layerParallel {A B : Type} [DecidableEq A] [DecidableEq B] {l : Circuit.Layer A} {m : Circuit.Layer B}
    (h : LayerBound k l) (j : LayerBound k m) : LayerBound k (parallelLayer l m) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (layerRename Function.Embedding.inl h g) (layerRename Function.Embedding.inr j g)

theorem Bound.pad {A B : Type} [DecidableEq A] [DecidableEq B] {p : Program A}
    (h : Bound k p) : Bound k (parallel p ([] : Program B)) := by
  intro l hl
  have eq : parallel p ([] : Program B) = p.map (parallelLayer · idle) := by cases p <;> rfl
  rw [eq] at hl
  obtain ⟨l,hs,rfl⟩ := List.mem_map.mp hl
  exact layerParallel (h _ hs) (fun _ z => by cases z)

private theorem shared {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {p : Program (A ⊕ B)} {q : Program (A ⊕ C)} (hp : Bound k p) (hq : Bound k q) :
    Bound k (onSharedData p q) :=
  (hp.pad.rename _).append ((hq.pad.rename _).rename _)

private theorem scatter {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (f : B → A) (h : ∀ a, (Finset.univ.filter (fun b => f b = a)).card ≤ k) :
    LayerBound (k+1) (Scatter.layer (some ∘ f)) := by
  intro g hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  change (insert (Sum.inl a) (Scatter.targets (some ∘ f) a)).card ≤ _
  have small := Finset.card_insert_le (Sum.inl a) (Scatter.targets (some ∘ f) a)
  apply small.trans
  simpa [Scatter.targets,Function.comp_def] using Nat.add_le_add_right (h a) 1

private theorem Hs {A B : Type} [DecidableEq A] [DecidableEq B] (qs : List B) (nd) :
    LayerBound (k+1) (boundary (A := A) qs nd) := by
  intro g hg; obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg
  simp [Gate.support]

variable (p : Program (Fin n)) (ax : Axis)

private theorem rows_fiber (b : ℕ) (h : Sparse p b) (w : Triple n) :
    (Finset.univ.filter (fun e : Edges p ax => u p ax e = w)).card ≤ b := by
  rcases w with m|i
  · simp [u]
  · let F := Finset.univ.filter (fun e : Edges p ax => u p ax e = .inr i)
    have same (e : ↥F) : e.val.1 = i := by simpa [F,u] using (Finset.mem_filter.mp e.property).2
    let f (e : ↥F) : ↥(support p (i,ax)) := ⟨e.val.2.val,same e ▸ e.val.2.property⟩
    have inj : Function.Injective f := by
      rintro ⟨⟨a,j⟩,ha⟩ ⟨⟨c,t⟩,hc⟩ eq
      have ea := same ⟨⟨a,j⟩,ha⟩; have ec := same ⟨⟨c,t⟩,hc⟩
      change a = i at ea; change c = i at ec
      subst a; subst c
      exact Subtype.ext (congrArg (Sigma.mk i) (Subtype.ext (congrArg Subtype.val eq)))
    exact (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj : F.card ≤ _).trans (h.1 _)

private theorem cols_fiber (b : ℕ) (h : Sparse p b) (w : Triple n) :
    (Finset.univ.filter (fun e : Edges p ax => v p ax e = w)).card ≤ b := by
  rcases w with a|i
  · let j := raw.symm a
    let F := Finset.univ.filter (fun e : Edges p ax => v p ax e = .inl a)
    let C := Finset.univ.filter (fun i => j ∈ support p i)
    have same (e : ↥F) : e.val.2.val = j := by
      apply raw.injective
      simpa [j,v] using (Finset.mem_filter.mp e.property).2
    let f (e : ↥F) : ↥C := ⟨(e.val.1,ax),Finset.mem_filter.mpr ⟨Finset.mem_univ _,same e ▸ e.val.2.property⟩⟩
    have inj : Function.Injective f := by
      rintro ⟨⟨a,s⟩,ha⟩ ⟨⟨c,t⟩,hc⟩ eq
      obtain rfl : a = c := congrArg (fun z : ↥C => z.val.1) eq
      exact Subtype.ext (congrArg (Sigma.mk a) (Subtype.ext ((same ⟨⟨a,s⟩,ha⟩).trans (same ⟨⟨a,t⟩,hc⟩).symm)))
    exact (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj : F.card ≤ C.card).trans (h.2 _)
  · simp [v]

private theorem kick_bound (b : ℕ) (h : Sparse p b) : Bound (b+1) (kick p ax) := by
  intro l hl
  simp only [kick,GraphPhase.compile,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl
  · exact scatter _ (cols_fiber p ax b h)
  · apply Hs
  · exact scatter _ (rows_fiber p ax b h)
  · apply Hs
  · exact scatter _ (cols_fiber p ax b h)

theorem correction_bound (b : ℕ) (h : Sparse p b) : Bound (b+1) (correct p) := by
  apply shared _ (kick_bound p .Z b h)
  apply Bound.append (Bound.append _ (kick_bound p .X b h))
  all_goals apply Bound.pad; intro l hl; obtain rfl := List.mem_singleton.mp hl; apply Hs

theorem online_bound (b : ℕ) (h : Sparse p b) : Bound (max 1 b + 1) (online p) := by
  apply Bound.append _ (fun l hl g hg => (correction_bound p b h l hl g hg).trans (by omega))
  apply Bound.pad
  apply Bound.pad
  apply Bound.append
  · intro l hl; obtain rfl := List.mem_singleton.mp hl
    apply scatter (id : Fin n → Fin n)
    intro a
    have one : Finset.univ.filter (fun q : Fin n => id q = a) = {a} := by ext i; simp
    rw [one,Finset.card_singleton]; omega
  · apply Bound.pad; intro l hl; obtain rfl := List.mem_singleton.mp hl
    intro g hg; obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg
    simp [NativePauli.Kind.gate,Gate.support]

end
end DepthReduction.Seed.Native.Spread
