module

public import DepthReduction.Manuscript.Vasconcelos
public import DepthReduction.Exact.ContinuousParallel
public import DepthReduction.Exact.LocalParallel

/-! # Placement and resource accounting for wide circuits -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideCircuit

open Circuit Manuscript LocalParallel

noncomputable section

variable {W V S : Type} [DecidableEq W] [DecidableEq V] [DecidableEq S]

abbrev Allowed (fan cap : ℝ) (p : CProgram W) := Gatewise (WideAllowed fan cap) p

theorem allowed_append {fan cap : ℝ} {p q : CProgram W}
    (hp : Allowed fan cap p) (hq : Allowed fan cap q) : Allowed fan cap (p++q) :=
  fun l hl g hg => (List.mem_append.mp hl).elim (fun h => hp l h g hg) (fun h => hq l h g hg)

theorem allowed_weaken {fan cap fan' cap' : ℝ} {p : CProgram W}
    (h : Allowed fan cap p) (hf : fan ≤ fan') (hc : cap ≤ cap') : Allowed fan' cap' p := by
  intro l hl g hg
  have h := h l hl g hg
  cases g with
  | native g =>
    cases g with
    | fanout => exact h.trans hf
    | _ => exact h
  | mcx => exact h.trans hc
  | _ => exact h

theorem allowed_rename {fan cap : ℝ} (e : W ↪ V) (g : CGate W)
    (h : WideAllowed fan cap g) : WideAllowed fan cap (g.rename e) := by
  cases g with
  | native g =>
    cases g <;> simp_all [CGate.rename, Gate.rename, WideAllowed]
  | _ => simp_all [CGate.rename, WideAllowed]

theorem allowed_place {fan cap : ℝ} (e : W ↪ V) {p : CProgram W}
    (ok : Allowed fan cap p) : Allowed fan cap (cplace e p) := by
  intro l hl g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  change g ∈ a.gates.map (CGate.rename e) at hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  exact allowed_rename e j (ok _ ha _ hj)

@[simp] theorem count_place (e : W ↪ V) (p : CProgram W) :
    cgateCount (cplace e p) = cgateCount p := by
  simp [cgateCount, cplace, List.map_map, Function.comp_def, CLayer.rename]

private theorem zipped_count (p : CLayer W) (q : CLayer V) :
    (cparallelLayer p q).gates.length = p.gates.length+q.gates.length := by
  simp [cparallelLayer, CLayer.rename]

private theorem pad_count (q : CProgram V) :
    cgateCount (q.map (cparallelLayer (cidle : CLayer W))) = cgateCount q := by
  induction q with
  | nil => rfl
  | cons l q ih =>
    simp only [List.map_cons, cgateCount, List.sum_cons, zipped_count, show (cidle : CLayer W).gates.length = 0 from rfl, zero_add]
    exact congrArg (l.gates.length + ·) ih

private theorem pad_right_count (p : CProgram W) :
    cgateCount (p.map (cparallelLayer · (cidle : CLayer V))) = cgateCount p := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    simp only [List.map_cons, cgateCount, List.sum_cons, zipped_count, show (cidle : CLayer V).gates.length = 0 from rfl, add_zero]
    exact congrArg (l.gates.length + ·) ih

@[simp] theorem count_parallel (p : CProgram W) (q : CProgram V) :
    cgateCount (cparallel p q) = cgateCount p+cgateCount q := by
  induction p generalizing q with
  | nil => simpa only [cparallel, show cgateCount ([] : CProgram W) = 0 from rfl, zero_add] using
      (pad_count (W := W) q)
  | cons l p ih =>
    cases q with
    | nil =>
      change cgateCount ((l :: p).map (cparallelLayer · (cidle : CLayer V))) = _
      exact (pad_right_count (V := V) (l::p)).trans (Nat.add_zero _).symm
    | cons k q =>
      have step := ih q
      simp only [cgateCount, cparallel, List.map_cons, List.sum_cons, zipped_count] at step ⊢
      omega

private theorem layer_parallel_allowed {fan cap : ℝ} (p : CLayer W) (q : CLayer V)
    (hp : Allowed fan cap [p]) (hq : Allowed fan cap [q]) :
    Allowed fan cap [cparallelLayer p q] := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  change g ∈ (p.rename Function.Embedding.inl).gates ++ (q.rename Function.Embedding.inr).gates at hg
  rcases List.mem_append.mp hg with h | h
  · exact allowed_place Function.Embedding.inl hp _ List.mem_cons_self _ h
  · exact allowed_place Function.Embedding.inr hq _ List.mem_cons_self _ h

private theorem head_allowed {fan cap : ℝ} {l : CLayer W} {p : CProgram W}
    (h : Allowed fan cap (l::p)) : Allowed fan cap [l] := by
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  exact h _ List.mem_cons_self

private theorem tail_allowed {fan cap : ℝ} {l : CLayer W} {p : CProgram W}
    (h : Allowed fan cap (l::p)) : Allowed fan cap p :=
  fun k hk => h k (List.mem_cons_of_mem _ hk)

private theorem idle_allowed {fan cap : ℝ} : Allowed fan cap ([cidle] : CProgram W) := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  exact (List.not_mem_nil hg).elim

private theorem cp_pad (p : CProgram W) :
    cparallel p ([] : CProgram V) = p.map (cparallelLayer · cidle) := by
  cases p <;> rfl

theorem allowed_parallel {fan cap : ℝ} (p : CProgram W) (q : CProgram V)
    (hp : Allowed fan cap p) (hq : Allowed fan cap q) : Allowed fan cap (cparallel p q) := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [Allowed, Gatewise, cparallel]
    | cons l q ih =>
      exact allowed_append (layer_parallel_allowed cidle l idle_allowed (head_allowed hq))
        (ih (tail_allowed hq))
  | cons l p ih =>
    cases q with
    | nil =>
      change Allowed fan cap (cparallelLayer l cidle :: p.map (cparallelLayer · cidle))
      rw [← cp_pad]
      exact allowed_append (layer_parallel_allowed l cidle (head_allowed hp) idle_allowed)
        (ih [] (tail_allowed hp) hq)
    | cons k q =>
      exact allowed_append (layer_parallel_allowed l k (head_allowed hp) (head_allowed hq))
        (ih q (tail_allowed hp) (tail_allowed hq))

omit [DecidableEq W] [DecidableEq V] in
private theorem map_controls (e : W ↪ V) (x : V → Bool) (s : Finset W) :
    (∀ j ∈ s.map e, x j = true) ↔ ∀ i ∈ s, x (e i) = true := by
  simp only [Finset.mem_map]
  constructor
  · exact fun h i hi => h _ ⟨i, hi, rfl⟩
  · rintro h j ⟨i, hi, rfl⟩
    exact h i hi

private theorem rename_overwrite {k : ℕ} (p : Fin k ↪ W) (e : W ↪ V)
    (x : V → Bool) (v : Fin k → Bool) :
    overwrite (p.trans e) x v ∘ e = overwrite p (x ∘ e) v := by
  funext i
  by_cases h : i ∈ Set.range p
  · obtain ⟨j, rfl⟩ := h
    exact (congrFun (overwrite_on (p.trans e) x v) j).trans
      (congrFun (overwrite_on p (x ∘ e) v) j).symm
  · have hin : e i ∉ Set.range (p.trans e) := by
      rintro ⟨j, hj⟩
      exact h ⟨j, e.injective hj⟩
    exact (overwrite_off (p.trans e) x v (e i) hin).trans
      (overwrite_off p (x ∘ e) v i h).symm

private theorem rename_update (e : W ↪ V) (x : V → Bool) (t : W) (b : Bool) :
    Function.update x (e t) b ∘ e = Function.update (x ∘ e) t b := by
  funext j
  by_cases h : j = t
  · subst j; simp
  · simp [Function.update_of_ne h, Function.update_of_ne (e.injective.ne h)]

private theorem rename_gate (e : W ≃ V) (g : CGate W) (ψ : Ket W) :
    (g.rename e.toEmbedding).act (relabel e ψ) = relabel e (g.act ψ) := by
  cases g with
  | native g => exact rename_gate_act e g ψ
  | phase => rfl
  | «local» k p u =>
    funext x
    change u (WithLp.toLp 2 (fun v => ψ (overwrite (p.trans e.toEmbedding) x v ∘ e)))
      (x ∘ (p.trans e.toEmbedding)) =
      u (WithLp.toLp 2 (fun v => ψ (overwrite p (x ∘ e) v))) ((x ∘ e) ∘ p)
    have input : (fun v => ψ (overwrite (p.trans e.toEmbedding) x v ∘ e)) =
        fun v => ψ (overwrite p (x ∘ e) v) :=
      funext fun v => congrArg ψ (rename_overwrite p e.toEmbedding x v)
    rw [input]
    rfl
  | mcx s t ht =>
    funext x
    change ψ (Function.update x (e.toEmbedding t)
      (xor (x (e.toEmbedding t)) (decide (∀ j ∈ s.map e.toEmbedding, x j = true))) ∘ e.toEmbedding) = _
    rw [decide_eq_decide.mpr (map_controls e.toEmbedding x s), rename_update e.toEmbedding]
    rfl
  | cnz s t ht =>
    funext x
    change Slots.phase (x (e t) && decide (∀ j ∈ s.map e.toEmbedding, x j = true)) * ψ (x ∘ e) = _
    rw [decide_eq_decide.mpr (map_controls e.toEmbedding x s)]
    rfl

private theorem rename_sweep (e : W ≃ V) (gs : List (CGate W)) (ψ : Ket W) :
    csweep (gs.map (CGate.rename e.toEmbedding)) (relabel e ψ) = relabel e (csweep gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change csweep (gs.map _) ((g.rename _).act (relabel e ψ)) = relabel e (csweep gs (g.act ψ))
    rw [rename_gate, ih]

/-- Renaming is exact on the full ambient space, including controlled
and arbitrary local gates. -/
theorem place_equiv (e : W ≃ V) (p : CProgram W) (ψ : Ket W) :
    crun (cplace e.toEmbedding p) (relabel e ψ) = relabel e (crun p ψ) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change crun (cplace e.toEmbedding p) (csweep (l.gates.map _) (relabel e ψ)) =
      relabel e (crun p (csweep l.gates ψ))
    rw [rename_sweep, ih]

private theorem gate_slice [Fintype S] (g : CGate W) (ψ : Ket (W ⊕ S)) (s : S → Bool) :
    Spectator.slice ((g.rename Function.Embedding.inl).act ψ) s =
      g.act (Spectator.slice ψ s) := by
  classical
  cases g with
  | native g => exact Spectator.parallel_slice [⟨[g], by simp⟩] ψ s
  | phase => rfl
  | «local» k p u =>
    funext x
    have coords (v : Fin k → Bool) :
        overwrite (p.trans (Function.Embedding.inl : W ↪ W ⊕ S)) (Sum.elim x s) v =
          Sum.elim (overwrite p x v) s := by
      funext j
      cases j with
      | inl i => exact congrFun (rename_overwrite p Function.Embedding.inl (Sum.elim x s) v) i
      | inr i =>
        apply overwrite_off
        rintro ⟨q, h⟩
        cases h
    change u (WithLp.toLp 2 (fun v => ψ (overwrite (p.trans Function.Embedding.inl) (Sum.elim x s) v)))
      (x ∘ p) = _
    simp only [coords]
    rfl
  | mcx cs t ht =>
    funext x
    let b := xor (x t) (decide (∀ j ∈ cs, x j = true))
    change ψ (Function.update (Sum.elim x s) (Sum.inl t)
      (xor (x t) (decide (∀ j ∈ cs.map Function.Embedding.inl, Sum.elim x s j = true)))) =
      ψ (Sum.elim (Function.update x t b) s)
    rw [decide_eq_decide.mpr (map_controls Function.Embedding.inl (Sum.elim x s) cs)]
    apply congrArg ψ
    funext j
    cases j with
    | inl i => exact congrFun (rename_update Function.Embedding.inl (Sum.elim x s) t b) i
    | inr i => exact Function.update_of_ne (by simp) _ _
  | cnz cs t ht =>
    funext x
    change Slots.phase (x t && decide (∀ j ∈ cs.map Function.Embedding.inl, Sum.elim x s j = true)) *
      ψ (Sum.elim x s) = _
    rw [decide_eq_decide.mpr (map_controls Function.Embedding.inl (Sum.elim x s) cs)]
    rfl

private theorem sweep_slice [Fintype S] (gs : List (CGate W)) (ψ : Ket (W ⊕ S)) (s : S → Bool) :
    Spectator.slice (csweep (gs.map (CGate.rename Function.Embedding.inl)) ψ) s =
      csweep gs (Spectator.slice ψ s) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change Spectator.slice (csweep (gs.map _) ((g.rename _).act ψ)) s =
      csweep gs (g.act (Spectator.slice ψ s))
    rw [ih, gate_slice]

theorem place_slice [Fintype S] (p : CProgram W) (ψ : Ket (W ⊕ S)) (s : S → Bool) :
    Spectator.slice (crun (cplace Function.Embedding.inl p) ψ) s =
      crun p (Spectator.slice ψ s) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change Spectator.slice (crun (cplace Function.Embedding.inl p) (csweep (l.gates.map _) ψ)) s =
      crun p (csweep l.gates (Spectator.slice ψ s))
    rw [ih, sweep_slice]

/-- The left placement preserves a product with any spectator ket. -/
theorem left_tensor [Fintype S] (p : CProgram W) (ψ : Ket W) (φ : Ket S) :
    crun (cplace (Function.Embedding.inl : W ↪ W ⊕ S) p) (tensor ψ φ) =
      tensor (crun p ψ) φ := by
  funext x
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have act := congrFun (place_slice p (tensor ψ φ) b) a
  change crun _ _ (Sum.elim a b) = crun p _ a at act
  have he : Sum.elim a b = x := by funext i; cases i <;> rfl
  rw [he] at act
  rw [act]
  have sl : Spectator.slice (tensor ψ φ) b = φ b • ψ := by
    funext y
    exact mul_comm _ _
  rw [sl, ← crunLinear_apply, map_smul, crunLinear_apply]
  change φ b * crun p ψ a = crun p ψ a * φ b
  exact mul_comm _ _

theorem idle_clean [Fintype S] (p : CProgram W) (ψ : Ket W) :
    crun (cplace (Function.Embedding.inl : W ↪ W ⊕ S) p) (cleanInput ψ) =
      cleanInput (crun p ψ) := by
  simp only [clean_tensor, left_tensor]

private theorem right_tensor [Fintype W] (p : CProgram V) (ψ : Ket W) (φ : Ket V) :
    crun (cplace (Function.Embedding.inr : V ↪ W ⊕ V) p) (tensor ψ φ) =
      tensor ψ (crun p φ) := by
  let e := Equiv.sumComm V W
  have hp : (Function.Embedding.inl : V ↪ V ⊕ W).trans e.toEmbedding =
      (Function.Embedding.inr : V ↪ W ⊕ V) := Function.Embedding.ext fun _ => rfl
  have t (u : Ket V) : relabel e (tensor u ψ) = tensor ψ u := by
    funext x
    change u (x ∘ Sum.inr) * ψ (x ∘ Sum.inl) = ψ (x ∘ Sum.inl) * u (x ∘ Sum.inr)
    exact mul_comm _ _
  rw [← hp, ← cplace_comp, ← t φ, place_equiv, left_tensor, t]

private theorem tensor_layer [Fintype W] [Fintype V] (p : CLayer W) (q : CLayer V)
    (ψ : Ket W) (φ : Ket V) :
    csweep (cparallelLayer p q).gates (tensor ψ φ) =
      tensor (csweep p.gates ψ) (csweep q.gates φ) := by
  change csweep (_ ++ _) _ = _
  rw [show ∀ (ps qs : List (CGate (W ⊕ V))) χ,
    csweep (ps++qs) χ = csweep qs (csweep ps χ) from fun _ _ _ => List.foldl_append]
  exact ((congrArg (crun (cplace Function.Embedding.inr [q])) (left_tensor (S := V) [p] ψ φ)).trans
    (right_tensor [q] (csweep p.gates ψ) φ))

/-- A wide parallel clock zipper implements the tensor product exactly. -/
theorem parallel_tensor [Fintype W] [Fintype V] (p : CProgram W) (q : CProgram V)
    (ψ : Ket W) (φ : Ket V) :
    crun (cparallel p q) (tensor ψ φ) = tensor (crun p ψ) (crun q φ) := by
  induction p generalizing q ψ φ with
  | nil =>
    induction q generalizing φ with
    | nil => rfl
    | cons q qs ih =>
      change crun (cparallel [] qs) (csweep (cparallelLayer cidle q).gates (tensor ψ φ)) = _
      rw [tensor_layer]
      exact ih (csweep q.gates φ)
  | cons p ps ih =>
    cases q with
    | nil =>
      change crun (ps.map (cparallelLayer · cidle)) (csweep (cparallelLayer p cidle).gates (tensor ψ φ)) = _
      rw [← cp_pad, tensor_layer]
      exact ih [] (csweep p.gates ψ) φ
    | cons q qs =>
      change crun (cparallel ps qs) (csweep (cparallelLayer p q).gates (tensor ψ φ)) = _
      rw [tensor_layer]
      exact ih qs (csweep p.gates ψ) (csweep q.gates φ)

end
end DepthReduction.Exact.VasconcelosWideCircuit
