module

public import DepthReduction.Exact.ContinuousInverse
public import DepthReduction.Exact.FreshBlocks

/-! # Physical scheduling of blocks on fresh work registers -/

@[expose] public section

namespace DepthReduction.Exact.PhysicalBlocks

open Circuit

noncomputable section

/-- A zero-block module whose ambient action is realized by a continuous
native/phase program on its named wires. -/
structure Module (L : Type) [DecidableEq L] where
  spec : FreshBlocks.Module L
  program : CProgram (L ⊕ spec.work.Wire)
  supported : NativePhase program
  realizes : ∀ ψ, crun program ψ = spec.apply ψ

variable {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]

def secondLayout (L A B : Type) : (L ⊕ B) ⊕ A ≃ (L ⊕ A) ⊕ B :=
  (Equiv.sumAssoc L B A).trans
    ((Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm B A)).trans (Equiv.sumAssoc L A B).symm)

theorem realize_first [Fintype B] (p : CProgram (L ⊕ A)) (ok : NativePhase p)
    (ψ : Ket ((L ⊕ A) ⊕ B)) :
    crun (cplace (Function.Embedding.inl : L ⊕ A ↪ (L ⊕ A) ⊕ B) p) ψ =
      FreshBlocks.first (crun p) ψ := by
  funext v
  have h := crun_place_split p ok (Equiv.refl ((L ⊕ A) ⊕ B)) ψ v
  have hh : Function.Embedding.inl.trans (Equiv.refl ((L ⊕ A) ⊕ B)).toEmbedding =
      (Function.Embedding.inl : L ⊕ A ↪ (L ⊕ A) ⊕ B) :=
    Function.Embedding.ext (fun _ => rfl)
  rw [hh] at h
  exact h

theorem realize_second [Fintype A] (p : CProgram (L ⊕ B)) (ok : NativePhase p)
    (ψ : Ket ((L ⊕ A) ⊕ B)) :
    crun (cplace (Function.Embedding.inl.trans (secondLayout L A B).toEmbedding) p) ψ =
      FreshBlocks.second (crun p) ψ := by
  funext v
  rw [crun_place_split p ok (secondLayout L A B)]
  have coords (y : L ⊕ B → Bool) :
      Sum.elim y (v ∘ secondLayout L A B ∘ Sum.inr) ∘ (secondLayout L A B).symm =
      Sum.elim (Sum.elim (y ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)) (y ∘ Sum.inr) := by
    funext j
    rcases j with (l|a)|b <;> rfl
  have input : v ∘ secondLayout L A B ∘ Sum.inl =
      Sum.elim (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr) := by
    funext j
    cases j <;> rfl
  simp only [FreshBlocks.second,coords,input]

/-- Place both circuits on a single layout with independent private
work. The concatenation counts only the clocks actually used. -/
def Module.then (a b : Module L) : Module L := by
  let A := a.spec.work.Wire
  let B := b.spec.work.Wire
  let f := (Equiv.sumAssoc L A B)
  let p : CProgram ((L ⊕ A) ⊕ B) := cplace Function.Embedding.inl a.program
  let q := cplace (Function.Embedding.inl.trans (secondLayout L A B).toEmbedding) b.program
  have ok : NativePhase (p ++ q) :=
    nativePhase_append (nativePhase_place _ a.supported) (nativePhase_place _ b.supported)
  refine ⟨a.spec.then b.spec,cplace f.toEmbedding (p ++ q),nativePhase_place _ ok,fun ψ => ?_⟩
  have cancel : relabel f (relabel f.symm ψ) = ψ := by
    funext v
    simp [relabel,Function.comp_def]
  change crun (cplace f.toEmbedding (p++q)) ψ =
    relabel f (FreshBlocks.second b.spec.apply (FreshBlocks.first a.spec.apply (relabel f.symm ψ)))
  conv_lhs => rw [← cancel,crun_place_equiv f _ ok]
  rw [crun_append,realize_first a.program a.supported,realize_second b.program b.supported]
  rw [show crun a.program = a.spec.apply from funext a.realizes,
    show crun b.program = b.spec.apply from funext b.realizes]

theorem Module.then_separated (a b : Module L)
    (ha : SeparatedClocks a.program) (hb : SeparatedClocks b.program) :
    SeparatedClocks (a.then b).program :=
  separated_place _ (separated_append (separated_place _ ha) (separated_place _ hb))

theorem Module.then_depth (a b : Module L) :
    cdepth (a.then b).program = cdepth a.program + cdepth b.program := by
  let f := Equiv.sumAssoc L a.spec.work.Wire b.spec.work.Wire
  let p : CProgram ((L ⊕ a.spec.work.Wire) ⊕ b.spec.work.Wire) :=
    cplace Function.Embedding.inl a.program
  let q := cplace
    (Function.Embedding.inl.trans (secondLayout L a.spec.work.Wire b.spec.work.Wire).toEmbedding) b.program
  change cdepth (cplace f.toEmbedding (p++q)) = _
  rw [cplace_depth]
  rw [show cdepth (p++q) = cdepth p + cdepth q from List.length_append]
  rw [cplace_depth,cplace_depth]

def Module.identity (L : Type) [DecidableEq L] : Module L :=
  ⟨FreshBlocks.Module.identity L,[],by simp [NativePhase],fun _ => rfl⟩

def schedule : List (Module L) → Module L
  | [] => Module.identity L
  | m::ms => m.then (schedule ms)

theorem schedule_separated (ms : List (Module L))
    (ok : ∀ m ∈ ms, SeparatedClocks m.program) : SeparatedClocks (schedule ms).program := by
  induction ms with
  | nil => intro l hl; exact False.elim (List.not_mem_nil (show l ∈ [] from hl))
  | cons m ms ih =>
    exact m.then_separated _ (ok m List.mem_cons_self)
      (ih fun n hn => ok n (List.mem_cons_of_mem _ hn))

theorem schedule_spec (ms : List (Module L)) :
    (schedule ms).spec = FreshBlocks.schedule (ms.map Module.spec) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change m.spec.then (schedule ms).spec = _
    rw [ih]
    rfl

theorem schedule_depth (ms : List (Module L)) :
    cdepth (schedule ms).program = (ms.map (fun m => cdepth m.program)).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [schedule,Module.then_depth,ih]
    rfl

theorem schedule_width (ms : List (Module L)) :
    Fintype.card (schedule ms).spec.work.Wire =
      (ms.map (fun m => Fintype.card m.spec.work.Wire)).sum := by
  induction ms with
  | nil => change Fintype.card Empty = 0; exact Fintype.card_eq_zero
  | cons m ms ih =>
    change Fintype.card (m.spec.work.Wire ⊕ (schedule ms).spec.work.Wire) = _
    rw [Fintype.card_sum,ih]
    rfl

/-- The placed schedule realizes the verified product block. -/
theorem schedule_zero_block (ms : List (Module L)) (ψ : Ket L) :
    FreshBlocks.block (crun (schedule ms).program) ψ =
      (ms.map (fun m => m.spec.amplitude)).prod • (schedule ms).spec.ideal ψ := by
  rw [show crun (schedule ms).program = (schedule ms).spec.apply from funext (schedule ms).realizes,
    schedule_spec]
  rw [FreshBlocks.schedule_zero_block,List.map_map]
  rfl

end
end DepthReduction.Exact.PhysicalBlocks
