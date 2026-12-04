module

public import DepthReduction.Exact.ContinuousAlgebra
public import DepthReduction.Spectator

/-! # Placing native and phase circuits on named physical wires -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit

noncomputable section

variable {W V S : Type} [DecidableEq W] [DecidableEq V] [DecidableEq S]

def CGate.rename (e : W ↪ V) : CGate W → CGate V
  | .native g => .native (g.rename e)
  | .phase w t => .phase (e w) t
  | .local k p u => .local k (p.trans e) u
  | .mcx cs w h => .mcx (cs.map e) (e w) (by simpa using h)
  | .cnz cs w h => .cnz (cs.map e) (e w) (by simpa using h)

theorem CGate.support_rename (e : W ↪ V) (g : CGate W) :
    (g.rename e).support = g.support.map e := by
  cases g <;> simp [CGate.rename,CGate.support,Gate.support_rename,Finset.map_map]

def CLayer.rename (e : W ↪ V) (l : CLayer W) : CLayer V :=
  ⟨l.gates.map (CGate.rename e),l.disjoint.map _ (by
    intro g h hg
    simpa only [CGate.support_rename,Finset.disjoint_map] using hg)⟩

def cplace (e : W ↪ V) (p : CProgram W) : CProgram V := p.map (CLayer.rename e)

theorem cplace_depth (e : W ↪ V) (p : CProgram W) : cdepth (cplace e p) = cdepth p :=
  List.length_map _

theorem crun_append (a b : CProgram W) (ψ : Ket W) : crun (a++b) ψ = crun b (crun a ψ) :=
  List.foldl_append

def crunLinear : CProgram W → Ket W →ₗ[ℂ] Ket W
  | [] => LinearMap.id
  | l :: p => (crunLinear p).comp (csweepLinear l.gates)

theorem crunLinear_apply (p : CProgram W) (ψ : Ket W) : crunLinear p ψ = crun p ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change crunLinear p (csweepLinear l.gates ψ) = _
    rw [csweepLinear_apply,ih]
    rfl

/-- Gate alphabet of the endpoint construction and its native middle. -/
def CGate.NativePhase : CGate W → Prop
  | .native _ | .phase .. => True
  | _ => False

def NativePhase (p : CProgram W) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, g.NativePhase

theorem nativePhase_ofNative (p : Program W) : NativePhase (ofNative p) := by
  intro l hl g hg
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
  trivial

theorem nativePhase_append {p q : CProgram W} (hp : NativePhase p) (hq : NativePhase q) :
    NativePhase (p++q) := fun l hl => (List.mem_append.mp hl).elim (hp l) (hq l)

theorem nativePhase_place (e : W ↪ V) {p : CProgram W} (hp : NativePhase p) :
    NativePhase (cplace e p) := by
  intro l hl g hg
  change l ∈ p.map (CLayer.rename e) at hl
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  change g ∈ l.gates.map (CGate.rename e) at hg
  obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
  have h := hp l hl' g hg'
  cases g <;> exact h

theorem cplace_comp (e : W ↪ V) (f : V ↪ S) (p : CProgram W) :
    cplace f (cplace e p) = cplace (e.trans f) p := by
  simp only [cplace,List.map_map]
  apply List.map_congr_left
  intro l _
  change CLayer.rename f (CLayer.rename e l) = CLayer.rename (e.trans f) l
  simp only [CLayer.rename,CLayer.mk.injEq,List.map_map]
  apply List.map_congr_left
  intro g _
  cases g with
  | native g => cases g <;> simp [Function.comp_def,CGate.rename,Gate.rename,Finset.map_map]
  | phase => rfl
  | «local» => rfl
  | mcx => simp [Function.comp_def,CGate.rename,Finset.map_map]
  | cnz => simp [Function.comp_def,CGate.rename,Finset.map_map]

private theorem rename_act_equiv (e : W ≃ V) (g : CGate W) (hg : g.NativePhase) (ψ : Ket W) :
    (g.rename e.toEmbedding).act (relabel e ψ) = relabel e (g.act ψ) := by
  cases g with
  | native g => exact rename_gate_act e g ψ
  | phase w t => rfl
  | «local» | mcx | cnz => exact False.elim hg

private theorem rename_sweep_equiv (e : W ≃ V) (gs : List (CGate W))
    (ok : ∀ g ∈ gs, g.NativePhase) (ψ : Ket W) :
    csweep (gs.map (CGate.rename e.toEmbedding)) (relabel e ψ) = relabel e (csweep gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change csweep (gs.map _) ((g.rename _).act (relabel e ψ)) = relabel e (csweep gs (g.act ψ))
    rw [rename_act_equiv e g (ok _ List.mem_cons_self),ih (fun g hg => ok g (List.mem_cons_of_mem _ hg))]

theorem crun_place_equiv (e : W ≃ V) (p : CProgram W) (ok : NativePhase p) (ψ : Ket W) :
    crun (cplace e.toEmbedding p) (relabel e ψ) = relabel e (crun p ψ) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change crun (cplace e.toEmbedding p) (csweep (l.gates.map _) (relabel e ψ)) =
      relabel e (crun p (csweep l.gates ψ))
    rw [rename_sweep_equiv e _ (ok _ List.mem_cons_self),ih (fun l hl => ok l (List.mem_cons_of_mem _ hl))]

private theorem rename_act_slice [Fintype S] (g : CGate W) (hg : g.NativePhase) (ψ : Ket (W ⊕ S))
    (s : S → Bool) : Spectator.slice ((g.rename Function.Embedding.inl).act ψ) s =
      g.act (Spectator.slice ψ s) := by
  cases g with
  | native g => exact Spectator.parallel_slice [⟨[g],by simp⟩] ψ s
  | phase => rfl
  | «local» | mcx | cnz => exact False.elim hg

private theorem rename_sweep_slice [Fintype S] (gs : List (CGate W))
    (ok : ∀ g ∈ gs, g.NativePhase) (ψ : Ket (W ⊕ S)) (s : S → Bool) :
    Spectator.slice (csweep (gs.map (CGate.rename Function.Embedding.inl)) ψ) s =
      csweep gs (Spectator.slice ψ s) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change Spectator.slice (csweep (gs.map _) ((g.rename _).act ψ)) s =
      csweep gs (g.act (Spectator.slice ψ s))
    rw [ih (fun g hg => ok g (List.mem_cons_of_mem _ hg)),rename_act_slice g (ok _ List.mem_cons_self)]

/-- A placed native/phase circuit preserves every spectator slice,
including for entangled input amplitudes. -/
theorem crun_place_slice [Fintype S] (p : CProgram W) (ok : NativePhase p)
    (ψ : Ket (W ⊕ S)) (s : S → Bool) :
    Spectator.slice (crun (cplace Function.Embedding.inl p) ψ) s =
      crun p (Spectator.slice ψ s) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change Spectator.slice (crun (cplace Function.Embedding.inl p) (csweep (l.gates.map _) ψ)) s =
      crun p (csweep l.gates (Spectator.slice ψ s))
    rw [ih (fun l hl => ok l (List.mem_cons_of_mem _ hl)),rename_sweep_slice _ (ok _ List.mem_cons_self)]

/-- Place a local program into a register split given by an equivalence. -/
theorem crun_place_slice_equiv [Fintype S] (p : CProgram W) (ok : NativePhase p)
    (e : W ⊕ S ≃ V) (ψ : Ket V) (x : W → Bool) (s : S → Bool) :
    crun (cplace (Function.Embedding.inl.trans e.toEmbedding) p) ψ (Sum.elim x s ∘ e.symm) =
      crun p (fun y => ψ (Sum.elim y s ∘ e.symm)) x := by
  have undo : relabel e (relabel e.symm ψ) = ψ := by
    funext y
    simp [relabel,Function.comp_def]
  rw [← cplace_comp]
  conv_lhs => rw [← undo,crun_place_equiv _ _ (nativePhase_place _ ok)]
  have coords : (Sum.elim x s ∘ e.symm) ∘ e = Sum.elim x s := by
    funext j
    simp [Function.comp_def]
  have h := congrFun (crun_place_slice p ok (relabel e.symm ψ) s) x
  change crun (cplace Function.Embedding.inl p) (relabel e.symm ψ)
    ((Sum.elim x s ∘ e.symm) ∘ e) = _
  rw [coords]
  exact h

/-- Same slice action written in the ambient coordinates. -/
theorem crun_place_split [Fintype S] (p : CProgram W) (ok : NativePhase p)
    (e : W ⊕ S ≃ V) (ψ : Ket V) (v : V → Bool) :
    crun (cplace (Function.Embedding.inl.trans e.toEmbedding) p) ψ v =
      crun p (fun y => ψ (Sum.elim y (v ∘ e ∘ Sum.inr) ∘ e.symm)) (v ∘ e ∘ Sum.inl) := by
  have he : Sum.elim (v ∘ e ∘ Sum.inl) (v ∘ e ∘ Sum.inr) ∘ e.symm = v := by
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    cases j <;> rfl
  simpa only [he] using crun_place_slice_equiv p ok e ψ (v ∘ e ∘ Sum.inl) (v ∘ e ∘ Sum.inr)

end
end DepthReduction.Exact
