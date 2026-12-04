module

public import DepthReduction.Exact.MagicExactCollapse
public import DepthReduction.Exact.Threshold

/-! # Clean parallel compilation of disjoint generalized controls -/

@[expose] public section

namespace DepthReduction.Exact.GeneralizedParallel

open Circuit LocalParallel
open Paper.Composition (Register)

noncomputable section

variable {W X A B : Type} [DecidableEq W] [DecidableEq X] [DecidableEq A] [DecidableEq B]

/-- Active wires and all private work, with other logical wires excluded. -/
def workspace (s : Finset W) (A : Type) [DecidableEq A] [Fintype A] :
    Finset (W ⊕ A) := s.map (Function.Embedding.inl : W ↪ W ⊕ A) ∪
      Finset.univ.map (Function.Embedding.inr : A ↪ W ⊕ A)

@[simp] theorem workspace_inl [Fintype A] (S : Finset W) (x : W) :
    (Sum.inl x : W ⊕ A) ∈ workspace S A ↔ x ∈ S := by
  simp [workspace,Finset.mem_map]

@[simp] theorem workspace_inr [Fintype A] (S : Finset W) (x : A) :
    (Sum.inr x : W ⊕ A) ∈ workspace S A := by
  simp [workspace,Finset.mem_map]

def includeWork (f : X ↪ W) : X ⊕ A ↪ W ⊕ A :=
  f.sumMap (Function.Embedding.refl A)

def updatePorts (f : X ↪ W) (x : W → Bool) (y : X → Bool) (i : W) : Bool := by
  classical
  exact if h : i ∈ Set.range f then y ((Equiv.ofInjective f f.injective).symm ⟨i,h⟩) else x i

theorem updatePorts_on (f : X ↪ W) (x : W → Bool) (y : X → Bool) (i : X) :
    updatePorts f x y (f i) = y i := by
  have h : f i ∈ Set.range f := ⟨i,rfl⟩
  rw [updatePorts,dite_eq_left h]
  exact congrArg y ((Equiv.ofInjective f f.injective).symm_apply_apply i)

theorem updatePorts_off (f : X ↪ W) (x : W → Bool) (y : X → Bool) (i : W)
    (h : i ∉ Set.range f) : updatePorts f x y i = x i := by
  rw [updatePorts,dite_eq_right h]

def localAction (f : X ↪ W) (u : Ket X → Ket X) (ψ : Ket W) (x : W → Bool) : ℂ :=
  u (fun y => ψ (updatePorts f x y)) (x ∘ f)

/-- The placed circuit on a clean private register acts independently
on each logical spectator slice, even for an entangled input. -/
theorem crun_place_cleanInput [Fintype W] [Fintype A] (f : X ↪ W) (p : CProgram (X ⊕ A))
    (ok : NativePhase p) (ψ : Ket W) (v : W ⊕ A → Bool) :
    crun (cplace (includeWork f) p) (cleanInput ψ) v =
      crun p (cleanInput (fun y => ψ (updatePorts f (v ∘ Sum.inl) y)))
        (Sum.elim (v ∘ Sum.inl ∘ f) (v ∘ Sum.inr)) := by
  classical
  let C := {i : W // i ∉ Set.range f}
  let _ : Fintype C := Fintype.ofFinite C
  let e : X ⊕ C ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl C)).trans
      (Equiv.sumCompl (· ∈ Set.range f))
  let s : (X ⊕ A) ⊕ C ≃ W ⊕ A :=
    (PhysicalBlocks.secondLayout X C A).trans (Equiv.sumCongr e (Equiv.refl A))
  have port : Function.Embedding.inl.trans s.toEmbedding = includeWork f := by
    apply Function.Embedding.ext
    intro i
    cases i <;> rfl
  let x := v ∘ Sum.inl
  let a := v ∘ Sum.inr
  let rest := x ∘ e ∘ Sum.inr
  have act (y : X → Bool) :
      Sum.elim y rest ∘ e.symm = updatePorts f x y := by
    funext j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      change Sum.elim y rest (e.symm (e (.inl i))) = _
      rw [e.symm_apply_apply]
      exact (updatePorts_on f x y i).symm
    · let j' : C := ⟨j,hj⟩
      change Sum.elim y rest (e.symm (e (.inr j'))) = _
      rw [e.symm_apply_apply,updatePorts_off f x y j hj]
      rfl
  have coords (y : X ⊕ A → Bool) :
      Sum.elim y (v ∘ s ∘ Sum.inr) ∘ s.symm =
        Sum.elim (updatePorts f x (y ∘ Sum.inl)) (y ∘ Sum.inr) := by
    rw [← act (y ∘ Sum.inl)]
    funext j
    rcases j with j | j
    · obtain ⟨i,rfl⟩ := e.surjective j
      cases i with
      | inl i =>
        change Sum.elim y _ (s.symm (s (.inl (.inl i)))) =
          Sum.elim (y ∘ Sum.inl) rest (e.symm (e (.inl i)))
        rw [s.symm_apply_apply,e.symm_apply_apply]
        rfl
      | inr i =>
        change Sum.elim y _ (s.symm (s (.inr i))) =
          Sum.elim (y ∘ Sum.inl) rest (e.symm (e (.inr i)))
        rw [s.symm_apply_apply,e.symm_apply_apply]
        rfl
    · change Sum.elim y _ (s.symm (s (.inl (.inr j)))) = y (.inr j)
      rw [s.symm_apply_apply]
      rfl
  have slice : (fun y => cleanInput ψ (Sum.elim y (v ∘ s ∘ Sum.inr) ∘ s.symm)) =
      cleanInput (A := A) (fun y => ψ (updatePorts f x y)) := by
    funext y
    rw [coords]
    rfl
  rw [← port,crun_place_split p ok s,slice]
  congr 1
  funext j
  cases j <;> rfl

theorem clean_place [Fintype W] [Fintype A] (f : X ↪ W) (p : CProgram (X ⊕ A))
    (ok : NativePhase p) (u : Ket X → Ket X) (h : CClean p u) :
    CClean (cplace (includeWork f) p) (localAction f u) := by
  obtain ⟨z,hz,h⟩ := h
  refine ⟨z,hz,fun ψ => ?_⟩
  funext v
  rw [crun_place_cleanInput f p ok,h]
  rfl

/-- Place a zero block on selected logical wires with private work.
Leakage before projection is allowed. -/
theorem block_place [Fintype W] [Fintype A] (f : X ↪ W) (p : CProgram (X ⊕ A))
    (ok : NativePhase p) (ψ : Ket W) :
    FreshBlocks.block (crun (cplace (includeWork f) p)) ψ =
      localAction f (FreshBlocks.block (crun p)) ψ := by
  funext x
  change crun (cplace (includeWork f) p) (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
  rw [crun_place_cleanInput f p ok]
  rfl


theorem onWires_include [Fintype X] [Fintype A] (f : X ↪ W) (p : CProgram (X ⊕ A))
    (S : Finset W) (h : Finset.univ.map f ⊆ S) :
    OnWires (cplace (includeWork f) p) (workspace S A) := by
  intro l hl g hg
  apply (onWires_place (includeWork f) p l hl g hg).trans
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  cases j with
  | inl j =>
    exact (workspace_inl S (f j)).mpr (h (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  | inr j => exact workspace_inr S j

/-- The two work registers are placed on separate summands. -/
def leftWork : W ⊕ A ↪ W ⊕ (A ⊕ B) :=
  (Function.Embedding.refl W).sumMap Function.Embedding.inl

def rightWork : W ⊕ B ↪ W ⊕ (A ⊕ B) :=
  (Function.Embedding.refl W).sumMap Function.Embedding.inr

theorem place_append {V : Type} [DecidableEq V] (f : W ↪ V) (p q : CProgram W) :
    cplace f (p++q) = cplace f p ++ cplace f q := List.map_append

theorem cserial_eq [Fintype W] [Fintype A] [Fintype B]
    (p : CProgram (W ⊕ A)) (q : CProgram (W ⊕ B)) :
    cserial p q = cplace (leftWork (B := B)) p ++ cplace (rightWork (A := A)) q := by
  unfold cserial
  rw [place_append,cplace_comp,cplace_comp]
  have el : Function.Embedding.inl.trans (Equiv.sumAssoc W A B).toEmbedding = leftWork :=
    Function.Embedding.ext (by rintro (x|a) <;> rfl)
  have er : (Function.Embedding.inl.trans (PhysicalBlocks.secondLayout W A B).toEmbedding).trans
      (Equiv.sumAssoc W A B).toEmbedding = rightWork :=
    Function.Embedding.ext (by rintro (x|b) <;> rfl)
  rw [el,er]

theorem placed_on {V Y : Type} [DecidableEq V] [DecidableEq Y]
    (f : V ↪ Y) (p : CProgram V) (S : Finset V) (h : OnWires p S) :
    OnWires (cplace f p) (S.map f) := by
  intro l hl g hg
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
  rw [CGate.support_rename]
  exact Finset.map_subset_map.mpr (h _ hl' _ hg')

theorem workspace_left_mem [Fintype A] [Fintype B] (S : Finset W) (i : W ⊕ (A ⊕ B)) :
    i ∈ (workspace S A).map (leftWork (B := B)) ↔
      match i with
      | .inl x => x ∈ S
      | .inr (.inl _) => True
      | .inr (.inr _) => False := by
  classical
  cases i with
  | inl x =>
    simp [workspace,leftWork,Finset.mem_map,Function.Embedding.sumMap,Sum.exists]
  | inr i =>
    cases i <;> simp [workspace,leftWork,Finset.mem_map,Function.Embedding.sumMap,Sum.exists]

theorem workspace_right_mem [Fintype A] [Fintype B] (S : Finset W) (i : W ⊕ (A ⊕ B)) :
    i ∈ (workspace S B).map (rightWork (A := A)) ↔
      match i with
      | .inl x => x ∈ S
      | .inr (.inl _) => False
      | .inr (.inr _) => True := by
  classical
  cases i with
  | inl x =>
    simp [workspace,rightWork,Finset.mem_map,Function.Embedding.sumMap,Sum.exists]
  | inr i =>
    cases i <;> simp [workspace,rightWork,Finset.mem_map,Function.Embedding.sumMap,Sum.exists]

/-- A phase constraint on the output alphabet. Input controls satisfy the
constraint because their replacements are native. Arbitrary local unitaries
can use the unconstrained predicate. -/
def AllowedAngle (P : ℝ → Prop) (g : CGate W) : Prop :=
  match g with
  | .phase _ θ => P θ
  | .local .. => ∀ θ, P θ
  | _ => True

theorem allowedAngle_place (P : ℝ → Prop) {V : Type} [DecidableEq V]
    (e : W ↪ V) {p : CProgram W} (h : Gatewise (AllowedAngle P) p) :
    Gatewise (AllowedAngle P) (cplace e p) := by
  intro l hl g hg
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
  cases g <;> exact h l hl' _ hg'

theorem allowedAngle_ofNative (P : ℝ → Prop) (p : Program W) :
    Gatewise (AllowedAngle P) (ofNative p) := by
  intro l hl g hg
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
  trivial

/-- Clean composition in parallel, even when the logical input is
entangled across the two supports and the spectator register. -/
theorem parallel_clean_angles (P : ℝ → Prop) [Fintype W] [Fintype A] [Fintype B]
    (p : CProgram (W ⊕ A)) (q : CProgram (W ⊕ B)) (S T : Finset W) (dis : Disjoint S T)
    (ps : OnWires p (workspace S A)) (qs : OnWires q (workspace T B))
    (po : NativePhase p) (qo : NativePhase q) {u v : Ket W → Ket W}
    (pc : CClean p u) (qc : CClean q v)
    (pa : Gatewise (AllowedAngle P) p) (qa : Gatewise (AllowedAngle P) q) :
    ∃ r : CProgram (W ⊕ (A ⊕ B)), OnWires r (workspace (S ∪ T) (A ⊕ B)) ∧ NativePhase r ∧
      Gatewise (AllowedAngle P) r ∧ cdepth r = max (cdepth p) (cdepth q) ∧ CClean r (v ∘ u) := by
  let f : W ⊕ A ↪ W ⊕ (A ⊕ B) := leftWork
  let g : W ⊕ B ↪ W ⊕ (A ⊕ B) := rightWork
  have hd : Disjoint ((workspace S A).map f) ((workspace T B).map g) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have hl := (workspace_left_mem S i).mp hi
    have hr := (workspace_right_mem T i).mp hj
    rcases i with x | (a|b)
    · exact Finset.disjoint_left.mp dis hl hr
    · exact hr
    · exact hl
  obtain ⟨r,rw,ro,ra,rd,eq⟩ := zip_gatewise (AllowedAngle P) (cplace f p) (cplace g q) _ _
    (placed_on f p _ ps) (placed_on g q _ qs) hd (nativePhase_place f po) (nativePhase_place g qo)
      (allowedAngle_place P f pa) (allowedAngle_place P g qa)
  refine ⟨r,?_,ro,ra,by simpa only [cplace_depth] using rd,?_⟩
  · intro l hl a ha
    apply (rw l hl a ha).trans
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · have h := (workspace_left_mem S i).mp hi
      rcases i with x | (a|b)
      · exact (workspace_inl (S ∪ T) x).mpr (Finset.mem_union_left _ h)
      · exact workspace_inr (S ∪ T) (Sum.inl a)
      · exact h.elim
    · have h := (workspace_right_mem T i).mp hi
      rcases i with x | (a|b)
      · exact (workspace_inl (S ∪ T) x).mpr (Finset.mem_union_right _ h)
      · exact h.elim
      · exact workspace_inr (S ∪ T) (Sum.inr b)
  · obtain ⟨z,hz,e⟩ := cserial_clean p q po qo pc qc
    refine ⟨z,hz,fun ψ => ?_⟩
    rw [eq,← crun_append,← cserial_eq]
    exact e ψ

theorem parallel_clean [Fintype W] [Fintype A] [Fintype B]
    (p : CProgram (W ⊕ A)) (q : CProgram (W ⊕ B)) (S T : Finset W) (dis : Disjoint S T)
    (ps : OnWires p (workspace S A)) (qs : OnWires q (workspace T B))
    (po : NativePhase p) (qo : NativePhase q) {u v : Ket W → Ket W}
    (pc : CClean p u) (qc : CClean q v) :
    ∃ r : CProgram (W ⊕ (A ⊕ B)), OnWires r (workspace (S ∪ T) (A ⊕ B)) ∧ NativePhase r ∧
      cdepth r = max (cdepth p) (cdepth q) ∧ CClean r (v ∘ u) := by
  obtain ⟨r,rw,ro,_,rd,rc⟩ := parallel_clean_angles (fun _ => True) p q S T dis ps qs po qo pc qc
    (by intro l hl g hg; cases g <;> simp [AllowedAngle])
    (by intro l hl g hg; cases g <;> simp [AllowedAngle])
  exact ⟨r,rw,ro,rd,rc⟩

def controlPorts (cs : Finset W) (t : W) (fresh : t ∉ cs) : Fin cs.card ⊕ Unit ↪ W where
  toFun := Sum.elim (fun i => (cs.equivFin.symm i).val) (fun _ => t)
  inj' := by
    rintro (a|⟨⟩) (b|⟨⟩) eq
    · exact congrArg Sum.inl (cs.equivFin.symm.injective (Subtype.ext eq))
    · change (cs.equivFin.symm a).val = t at eq
      exact False.elim (fresh (eq ▸ (cs.equivFin.symm a).property))
    · change t = (cs.equivFin.symm b).val at eq
      exact False.elim (fresh (eq.symm ▸ (cs.equivFin.symm b).property))
    · rfl

theorem controlPorts_mem (cs : Finset W) (t : W) (fresh : t ∉ cs) (x : W) :
    x ∈ Set.range (controlPorts cs t fresh) ↔ x ∈ insert t cs := by
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Finset.mem_insert.mpr (Or.inr (cs.equivFin.symm i).property)
    | inr i => exact Finset.mem_insert_self _ _
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨.inr (),rfl⟩
    · exact ⟨.inl (cs.equivFin ⟨x,h⟩),by
        change (cs.equivFin.symm (cs.equivFin ⟨x,h⟩)).val = x
        rw [Equiv.symm_apply_apply]⟩

theorem controlPorts_support (cs : Finset W) (t : W) (fresh : t ∉ cs) :
    Finset.univ.map (controlPorts cs t fresh) = insert t cs := by
  ext x
  rw [← controlPorts_mem cs t fresh]
  simp [Finset.mem_map,Set.mem_range]

private theorem controls_all (cs : Finset W) (x : W → Bool) :
    (∀ i : Fin cs.card, x (cs.equivFin.symm i).val = true) ↔ ∀ j ∈ cs, x j = true := by
  constructor
  · intro h j hj
    simpa only [Equiv.symm_apply_apply] using h (cs.equivFin ⟨j,hj⟩)
  · intro h i
    exact h _ (cs.equivFin.symm i).property

theorem local_cnz (cs : Finset W) (t : W) (fresh : t ∉ cs) :
    localAction (controlPorts cs t fresh) DepthReduction.Exact.cnz = (CGate.cnz cs t fresh).act := by
  funext ψ x
  let f := controlPorts cs t fresh
  have eq : updatePorts f x (x ∘ f) = x := by
    funext j
    by_cases h : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      rw [updatePorts_on]
      rfl
    · exact updatePorts_off f x _ j h
  change Slots.phase (x t && decide (∀ i : Fin cs.card, x (cs.equivFin.symm i).val = true)) *
      ψ (updatePorts f x (x ∘ f)) = _
  rw [eq,decide_eq_decide.mpr (controls_all cs x)]
  rfl

theorem local_mcx (cs : Finset W) (t : W) (fresh : t ∉ cs) :
    localAction (controlPorts cs t fresh) DepthReduction.Exact.mcx = (CGate.mcx cs t fresh).act := by
  funext ψ x
  let f := controlPorts cs t fresh
  let b := xor (x t) (decide (∀ j ∈ cs, x j = true))
  let y : Fin cs.card ⊕ Unit → Bool := Sum.elim (fun i => x (cs.equivFin.symm i).val) (fun _ => b)
  change ψ (updatePorts f x (Sum.elim (fun i => x (cs.equivFin.symm i).val)
    (fun _ => xor (x t) (decide (∀ i : Fin cs.card, x (cs.equivFin.symm i).val = true))))) =
      ψ (Function.update x t b)
  rw [decide_eq_decide.mpr (controls_all cs x)]
  apply congrArg ψ
  change updatePorts f x y = Function.update x t b
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [updatePorts_on]
    cases i with
    | inl i =>
      have ne : f (.inl i) ≠ t := fun e => by
        change (cs.equivFin.symm i).val = t at e
        exact fresh (e ▸ (cs.equivFin.symm i).property)
      rw [Function.update_of_ne ne]
      rfl
    | inr i =>
      cases i
      exact (Function.update_self t b x).symm
  · have ne : j ≠ t := fun e => hj ⟨.inr (),e.symm⟩
    rw [updatePorts_off _ _ _ _ hj,Function.update_of_ne ne]

def generalizedDepth : ℕ := max replacementDepth Manuscript.depthBound

/-- All gate constructors are admitted, with the local unitary arity
bounded by two. The control finsets of MCX and CNZ are unrestricted. -/
def GeneralizedGate (g : CGate W) : Prop :=
  match g with
  | .local k _ _ => k ≤ 2
  | _ => True

def Generalized (p : CProgram W) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, GeneralizedGate g

theorem generalized_gate_angles (P : ℝ → Prop) :
    ∃ C E : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], ∀ (g : CGate W), GeneralizedGate g → AllowedAngle P g →
      ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
        OnWires p (workspace g.support R.Wire) ∧ NativePhase p ∧ Gatewise (AllowedAngle P) p ∧ CClean p g.act ∧
        cdepth p ≤ generalizedDepth ∧
        Fintype.card R.Wire ≤ g.support.card*(C*(Fintype.card W+4)^E) := by
  obtain ⟨C1,E1,M⟩ := DepthReduction.Exact.exact_mcx
  obtain ⟨C2,E2,Z⟩ := DepthReduction.Exact.exact_cnz
  let C := C1+C2
  let E := max E1 E2
  refine ⟨C,E,fun {W} _ _ g hg ha => ?_⟩
  have local_norm (g : CGate W) (q : CProgram W) (z : ℂ)
      (ws : OnWires q g.support) (ok : NativePhase q) (ang : Gatewise (AllowedAngle P) q)
      (hz : ‖z‖ = 1) (d : cdepth q ≤ replacementDepth)
      (e : ∀ ψ, crun q ψ = z • g.act ψ) :
      ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
        OnWires p (workspace g.support R.Wire) ∧ NativePhase p ∧ Gatewise (AllowedAngle P) p ∧ CClean p g.act ∧
        cdepth p ≤ generalizedDepth ∧
        Fintype.card R.Wire ≤ g.support.card*(C*(Fintype.card W+4)^E) := by
    let R : Register := ⟨Empty,inferInstance,inferInstance⟩
    refine ⟨R,?_⟩
    dsimp only [R]
    let f : W ↪ W ⊕ Empty := Function.Embedding.inl
    refine ⟨cplace f q,?_,nativePhase_place f ok,allowedAngle_place P f ang,⟨z,hz,fun ψ => ?_⟩,?_,by simp⟩
    · exact fun l hl g hg => (placed_on f q _ ws l hl g hg).trans Finset.subset_union_left
    · rw [crun_idle_clean q ok,e,Manuscript.cleanInput_smul]
    · rw [cplace_depth]
      exact d.trans (le_max_left _ _)
  have gen (cs : Finset W) (t : W) (ht : t ∉ cs) (u : Ket (Fin cs.card ⊕ Unit) → _)
      (g : CGate W) (hs : g.support = insert t cs) (act : localAction (controlPorts cs t ht) u = g.act)
      (D F : ℕ) (dc : D ≤ C) (fe : F ≤ E)
      (a : Register) (q : Program ((Fin cs.card ⊕ Unit) ⊕ a.Wire))
      (qc : Clean q u) (qd : depth q ≤ Manuscript.depthBound)
      (qw : Fintype.card ((Fin cs.card ⊕ Unit) ⊕ a.Wire) ≤ D*(cs.card+4)^F) :
      ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
        OnWires p (workspace g.support R.Wire) ∧ NativePhase p ∧ Gatewise (AllowedAngle P) p ∧ CClean p g.act ∧
        cdepth p ≤ generalizedDepth ∧
        Fintype.card R.Wire ≤ g.support.card*(C*(Fintype.card W+4)^E) := by
    let f := controlPorts cs t ht
    let p : CProgram ((Fin cs.card ⊕ Unit) ⊕ a.Wire) := ofNative q
    refine ⟨a,cplace (includeWork f) p,?_,nativePhase_place _ (nativePhase_ofNative _),
      allowedAngle_place P _ (allowedAngle_ofNative P _),?_,?_,?_⟩
    · exact onWires_include f p _ (by rw [controlPorts_support,hs])
    · rw [← act]
      exact clean_place f p (nativePhase_ofNative _) u ((cclean_ofNative _ _).mpr qc)
    · rw [cplace_depth,cdepth_ofNative]
      exact qd.trans (le_max_right _ _)
    · have hsize := Finset.card_le_univ cs
      have hwidth : D*(cs.card+4)^F ≤ C*(Fintype.card W+4)^E := by
        apply Nat.mul_le_mul dc
        exact (Nat.pow_le_pow_left (Nat.add_le_add_right hsize _) _).trans (Nat.pow_le_pow_right (by omega) fe)
      have hcard : 1 ≤ g.support.card := by rw [hs,Finset.card_insert_of_notMem ht]; omega
      exact ((Nat.le_add_left _ _).trans (by simpa only [Fintype.card_sum] using qw)).trans
        (hwidth.trans (by simpa using Nat.mul_le_mul_right (C*(Fintype.card W+4)^E) hcard))
  have singleton (g : CGate W) (hn : g.NativePhase)
      (ha : AllowedAngle P g) := by
    let l : CLayer W := ⟨[g],by simp⟩
    have ws : OnWires [l] g.support := by simp [OnWires,l]
    have ok : NativePhase [l] := by simp [NativePhase,l,hn]
    have ang : Gatewise (AllowedAngle P) [l] := by simp [Gatewise,l,ha]
    exact local_norm g [l] 1 ws ok ang (by simp) (by change 1 ≤ 233; decide)
      (fun ψ => by simp [crun,csweep,l])
  cases g with
  | native | phase => exact singleton _ trivial ha
  | «local» k f u =>
    obtain ⟨q,z,ws,ok,hz,d,e⟩ := normalize_gate (.local k f u) hg
    apply local_norm (.local k f u) q z ws ok _ hz d e
    intro l hl g hg'
    have h := ok l hl g hg'
    cases g with
    | native => trivial
    | phase _ θ => exact ha θ
    | «local» | mcx | cnz => exact False.elim h
  | mcx cs t h =>
    obtain ⟨a,q,qc,qd,qw⟩ := M cs.card
    exact gen cs t h DepthReduction.Exact.mcx _ rfl (local_mcx cs t h) C1 E1 (Nat.le_add_right ..)
      (le_max_left ..) a q qc qd qw
  | cnz cs t h =>
    obtain ⟨a,q,qc,qd,qw⟩ := Z cs.card
    exact gen cs t h DepthReduction.Exact.cnz _ rfl (local_cnz cs t h) C2 E2 (Nat.le_add_left ..)
      (le_max_right ..) a q qc qd qw

theorem generalized_gate_uniform :
    ∃ C E : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], ∀ (g : CGate W), GeneralizedGate g →
      ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
        OnWires p (workspace g.support R.Wire) ∧ NativePhase p ∧ CClean p g.act ∧
        cdepth p ≤ generalizedDepth ∧
        Fintype.card R.Wire ≤ g.support.card*(C*(Fintype.card W+4)^E) := by
  obtain ⟨C,E,H⟩ := generalized_gate_angles (fun _ => True)
  refine ⟨C,E,fun g hg => ?_⟩
  obtain ⟨R,p,pw,po,_,pc,pd,px⟩ := H g hg (by cases g <;> simp [AllowedAngle])
  exact ⟨R,p,pw,po,pc,pd,px⟩

theorem generalized_gate [Fintype W] :
    ∃ C E : ℕ, ∀ (g : CGate W), GeneralizedGate g →
      ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
        OnWires p (workspace g.support R.Wire) ∧ NativePhase p ∧ CClean p g.act ∧
        cdepth p ≤ generalizedDepth ∧
        Fintype.card R.Wire ≤ g.support.card*(C*(Fintype.card W+4)^E) := by
  obtain ⟨C,E,H⟩ := generalized_gate_uniform
  exact ⟨C,E,H (W := W)⟩

def gateWires (gs : List (CGate W)) : Finset W := gs.foldr (fun g s => g.support ∪ s) ∅

theorem generalized_layer_angles (P : ℝ → Prop) :
    ∃ C E : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], ∀ (l : CLayer W), (∀ g ∈ l.gates, GeneralizedGate g ∧ AllowedAngle P g) →
      ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
        NativePhase p ∧ Gatewise (AllowedAngle P) p ∧ CClean p (csweep l.gates) ∧ cdepth p ≤ generalizedDepth ∧
        Fintype.card R.Wire ≤ Fintype.card W*(C*(Fintype.card W+4)^E) := by
  obtain ⟨C,E,H⟩ := generalized_gate_angles P
  refine ⟨C,E,fun {W} _ _ l ok => ?_⟩
  let B := C*(Fintype.card W+4)^E
  have layer (gs : List (CGate W))
      (dis : gs.Pairwise (fun a b => Disjoint a.support b.support))
      (ok : ∀ g ∈ gs, GeneralizedGate g ∧ AllowedAngle P g) :
      ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
        OnWires p (workspace (gateWires gs) R.Wire) ∧ NativePhase p ∧ Gatewise (AllowedAngle P) p ∧ CClean p (csweep gs) ∧
        cdepth p ≤ generalizedDepth ∧ Fintype.card R.Wire ≤ (gateWires gs).card*B := by
    induction gs with
    | nil =>
      let R : Register := ⟨Empty,inferInstance,inferInstance⟩
      refine ⟨R,?_⟩
      dsimp only [R]
      refine ⟨[],(by intro l hl; cases hl),nativePhase_ofNative [],allowedAngle_ofNative P [],
        ⟨1,by simp,fun ψ => by simp [crun,csweep]⟩,?_,by simp⟩
      exact Nat.zero_le _
    | cons g gs ih =>
      obtain ⟨hd,hs⟩ := List.pairwise_cons.mp dis
      obtain ⟨R,p,pw,po,pa,pc,pd,px⟩ := H g (ok _ List.mem_cons_self).1 (ok _ List.mem_cons_self).2
      obtain ⟨S,q,qw,qo,qa,qc,qd,qx⟩ := ih hs (fun t ht => ok t (List.mem_cons_of_mem _ ht))
      have cross : Disjoint g.support (gateWires gs) := disjoint_foldr g gs hd
      obtain ⟨r,rw,ro,ra,rd,rc⟩ := parallel_clean_angles P p q _ _ cross pw qw po qo pc qc pa qa
      refine ⟨R.sum S,r,rw,ro,ra,rc,rd.le.trans (max_le pd qd),?_⟩
      change Fintype.card (R.Wire ⊕ S.Wire) ≤ (g.support ∪ gateWires gs).card * B
      rw [Fintype.card_sum,Finset.card_union_of_disjoint cross,Nat.add_mul]
      exact Nat.add_le_add px qx
  obtain ⟨R,p,_,po,pa,pc,pd,pw⟩ := layer l.gates l.disjoint ok
  exact ⟨R,p,po,pa,pc,pd,pw.trans (Nat.mul_le_mul_right _ (Finset.card_le_univ _))⟩

theorem generalized_layer_uniform :
    ∃ C E : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], ∀ (l : CLayer W), (∀ g ∈ l.gates, GeneralizedGate g) →
      ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
        NativePhase p ∧ CClean p (csweep l.gates) ∧ cdepth p ≤ generalizedDepth ∧
        Fintype.card R.Wire ≤ Fintype.card W*(C*(Fintype.card W+4)^E) := by
  obtain ⟨C,E,H⟩ := generalized_layer_angles (fun _ => True)
  refine ⟨C,E,fun l hl => ?_⟩
  obtain ⟨R,p,po,_,pc,pd,px⟩ := H l (fun g hg => ⟨hl g hg,by cases g <;> simp [AllowedAngle]⟩)
  exact ⟨R,p,po,pc,pd,px⟩

theorem generalized_layer [Fintype W] :
    ∃ C E : ℕ, ∀ (l : CLayer W), (∀ g ∈ l.gates, GeneralizedGate g) →
      ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
        NativePhase p ∧ CClean p (csweep l.gates) ∧ cdepth p ≤ generalizedDepth ∧
        Fintype.card R.Wire ≤ Fintype.card W*(C*(Fintype.card W+4)^E) := by
  obtain ⟨C,E,H⟩ := generalized_layer_uniform
  exact ⟨C,E,H (W := W)⟩

end
end DepthReduction.Exact.GeneralizedParallel
