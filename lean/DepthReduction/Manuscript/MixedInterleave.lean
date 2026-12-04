module

public import DepthReduction.Manuscript.MixedClocks

/-! # Interleaving local and native gates in a mixed clock -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Exact
open ObliviousAA (RegisterKet)

noncomputable section

variable {A B W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq W]

/-- Every native gate can be recovered on the complement of the local
wires once its support is known to lie there. -/
theorem native_rename_exists (e : A ↪ B) (g : Gate B)
    (h : ∀ w ∈ g.support, w ∈ Set.range e) :
    ∃ q : Gate A, q.rename e = g := by
  cases g with
  | H a =>
    obtain ⟨x,rfl⟩ := h a (by simp [Gate.support])
    exact ⟨.H x,rfl⟩
  | S a =>
    obtain ⟨x,rfl⟩ := h a (by simp [Gate.support])
    exact ⟨.S x,rfl⟩
  | T a =>
    obtain ⟨x,rfl⟩ := h a (by simp [Gate.support])
    exact ⟨.T x,rfl⟩
  | cnot a b hab =>
    obtain ⟨x,rfl⟩ := h a (by simp [Gate.support])
    obtain ⟨y,rfl⟩ := h b (by simp [Gate.support])
    exact ⟨.cnot x y (fun he => hab (congrArg e he)),rfl⟩
  | fanout c ts hc =>
    obtain ⟨x,rfl⟩ := h c (by simp [Gate.support])
    have ht (t : B) (hm : t ∈ ts) : t ∈ Set.range e := h t (by simp [Gate.support,hm])
    let q := ts.preimage e e.injective.injOn
    have hm : q.map e = ts := by
      ext t
      constructor
      · intro hh
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hh
        exact Finset.mem_preimage.mp ha
      · intro hh
        obtain ⟨a,rfl⟩ := ht t hh
        exact Finset.mem_map.mpr ⟨a,Finset.mem_preimage.mpr hh,rfl⟩
    refine ⟨.fanout x q (fun hx => hc (?_)),?_⟩
    · rw [← hm]
      exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
    · simp only [Gate.rename]
      congr

/-- A tagged interleaving whose local and native gates retain their
respective relative orders. -/
abbrev ClockInterleave (A B : Type) [DecidableEq B] := List (OneSite A ⊕ Gate B)

def ClockInterleave.localList (gs : ClockInterleave A B) : List (OneSite A) :=
  gs.filterMap (Sum.elim some (fun _ => none))

def ClockInterleave.nativeList (gs : ClockInterleave A B) : List (Gate B) :=
  gs.filterMap (Sum.elim (fun _ => none) some)

def ClockInterleave.place (gs : ClockInterleave A B) (e : A ⊕ B ≃ W) : List (CGate W) :=
  gs.map (Sum.elim (fun s => (s.move (Function.Embedding.inl.trans e.toEmbedding)).gate)
    (fun g => .native (g.rename (Function.Embedding.inr.trans e.toEmbedding))))

private theorem native_right_tensor (g : Gate B) (ψ : Ket A) (χ : Ket B) :
    (g.rename Function.Embedding.inr).act (tensor ψ χ) = tensor ψ (g.act χ) := by
  have h := parallel_run ([] : Program A) [⟨[g],by simp⟩] ψ χ
  exact h

private theorem ClockInterleave.canonical_tensor (gs : ClockInterleave A B) (ψ : Ket A) (χ : Ket B) :
    csweep (ClockInterleave.place gs (Equiv.refl (A ⊕ B))) (tensor ψ χ) =
      tensor (csweep ((ClockInterleave.localList gs).map OneSite.gate) ψ) (sweep (ClockInterleave.nativeList gs) χ) := by
  induction gs generalizing ψ χ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | inl s =>
      change csweep (ClockInterleave.place gs _) ((s.move (Function.Embedding.inl.trans (Equiv.refl _).toEmbedding)).gate.act
        (tensor ψ χ)) = tensor (csweep ((ClockInterleave.localList gs).map OneSite.gate) (s.gate.act ψ)) (sweep (ClockInterleave.nativeList gs) χ)
      have he : Function.Embedding.inl.trans (Equiv.refl (A ⊕ B)).toEmbedding =
          (Function.Embedding.inl : A ↪ A ⊕ B) := Function.Embedding.ext (fun _ => rfl)
      rw [he]
      have h := local_left_tensor s.1 s.2 ψ χ
      change (s.move Function.Embedding.inl).gate.act (tensor ψ χ) = tensor (s.gate.act ψ) χ at h
      rw [h,ih]
    | inr g =>
      change csweep (ClockInterleave.place gs _) ((g.rename (Function.Embedding.inr.trans (Equiv.refl _).toEmbedding)).act
        (tensor ψ χ)) = tensor (csweep ((ClockInterleave.localList gs).map OneSite.gate) ψ) (sweep (ClockInterleave.nativeList gs) (g.act χ))
      have he : Function.Embedding.inr.trans (Equiv.refl (A ⊕ B)).toEmbedding =
          (Function.Embedding.inr : B ↪ A ⊕ B) := Function.Embedding.ext (fun _ => rfl)
      rw [he,native_right_tensor,ih]

private theorem ClockInterleave.equiv_action (gs : ClockInterleave A B) (e : A ⊕ B ≃ W)
    (ψ : Ket (A ⊕ B)) :
    csweep (ClockInterleave.place gs e) (relabel e ψ) =
      relabel e (csweep (ClockInterleave.place gs (Equiv.refl _)) ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | inl s =>
      let p : Fin 1 ↪ A ⊕ B := s.1.trans Function.Embedding.inl
      have h : (s.move (Function.Embedding.inl.trans e.toEmbedding)).gate.act (relabel e ψ) =
          relabel e ((s.move (Function.Embedding.inl.trans (Equiv.refl _).toEmbedding)).gate.act ψ) :=
        local_equiv p e s.2 ψ
      change csweep (ClockInterleave.place gs e)
        ((s.move (Function.Embedding.inl.trans e.toEmbedding)).gate.act (relabel e ψ)) =
        relabel e (csweep (ClockInterleave.place gs (Equiv.refl _))
          ((s.move (Function.Embedding.inl.trans (Equiv.refl _).toEmbedding)).gate.act ψ))
      rw [h,ih]
    | inr g =>
      have he : g.rename (Function.Embedding.inr.trans e.toEmbedding) =
          (g.rename (Function.Embedding.inr.trans (Equiv.refl _).toEmbedding)).rename e.toEmbedding := by
        cases g <;> simp [Gate.rename,Finset.map_map]
      have h := rename_gate_act e (g.rename (Function.Embedding.inr.trans (Equiv.refl _).toEmbedding)) ψ
      change csweep (ClockInterleave.place gs e) ((g.rename _).act (relabel e ψ)) =
        relabel e (csweep (ClockInterleave.place gs (Equiv.refl _)) ((g.rename _).act ψ))
      rw [he,h,ih]

variable [Fintype W]

/-- The gate order within a mixed clock is immaterial to its
partitioned action as long as each of the two sublists retains its order.
The proof also covers entangled inputs. -/
theorem PartitionedLayer.interleave_action (b : PartitionedLayer W)
    (gs : ClockInterleave (localWires b.singles).Wire b.nativeWires.Wire)
    (loc : ClockInterleave.localList gs = localSites b.singles b.unitary)
    (nat : ClockInterleave.nativeList gs = b.nativeClock.gates) (ψ : RegisterKet W) :
    csweep (ClockInterleave.place gs b.layout) ψ.ofLp = (b.ideal ψ).ofLp := by
  let e := b.layout
  let x := wireIsometry e.symm ψ
  have back : relabel e x.ofLp = ψ.ofLp := by
    funext v
    change ψ.ofLp (v ∘ e ∘ e.symm) = _
    rw [show v ∘ e ∘ e.symm = v from funext (fun z => congrArg v (e.apply_symm_apply z))]
  rw [← back,ClockInterleave.equiv_action]
  change relabel e (csweep _ x.ofLp) =
    relabel e ((tensorIso (localLayer b.singles b.unitary) (nativeIsometry b.native) x).ofLp)
  apply congrArg (relabel e)
  have eq : sweepOp (ClockInterleave.place gs (Equiv.refl _)) =
      (tensorIso (localLayer b.singles b.unitary) (nativeIsometry b.native)).toContinuousLinearMap := by
    apply ext_tensor
    intro a z
    rw [tensorIso_clm,tensorOp_tensor]
    ext v
    rw [sweepOp_apply]
    change csweep _ (tensor a.ofLp z.ofLp) v = _
    rw [ClockInterleave.canonical_tensor,loc,nat,localSites_action]
    have hn : sweep b.nativeClock.gates z.ofLp = (nativeIsometry b.native z).ofLp := by
      have hb : sweep b.nativeClock.gates z.ofLp = run b.native z.ofLp := by
        exact single_native_run b.native b.nativeDepth _
      rw [hb]
      exact (funext (nativeIsometry_apply _ _)).symm
    rw [hn]
    rfl
  rw [← sweepOp_apply,eq]
  rfl

end
end DepthReduction.Manuscript
