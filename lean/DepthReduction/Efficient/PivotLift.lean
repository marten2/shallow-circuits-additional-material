module

public import DepthReduction.Efficient.PivotAxes

/-! # Coherent control of the original Pauli rotations -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots
open Circuit Slots

variable {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- The vertices rotated at each clock, in the layer's gate order. -/
noncomputable def stageOrder (g : Graph V q) (s : ℕ) : List V :=
  (Finset.univ.filter (fun i => (g.stage i).val = s)).toList

/-- A chronological order for the encoded Pauli word. -/
noncomputable def pivotOrder (g : Graph V q) : List V :=
  (List.range q).flatMap (stageOrder g)

omit [DecidableEq V] in
private theorem stageOrder_mem (g : Graph V q) (s : ℕ) (v : V) :
    v ∈ stageOrder g s ↔ (g.stage v).val = s := by simp [stageOrder]

omit [DecidableEq V] in
theorem pivotOrder_mem (g : Graph V q) (v : V) : v ∈ pivotOrder g := by
  simp only [pivotOrder,List.mem_flatMap,List.mem_range,stageOrder_mem]
  exact ⟨_,(g.stage v).isLt,rfl⟩

omit [DecidableEq V] in
theorem pivotOrder_nodup (g : Graph V q) : (pivotOrder g).Nodup := by
  rw [pivotOrder,List.nodup_flatMap]
  refine ⟨fun _ _ => Finset.nodup_toList _,(List.nodup_range).imp ?_⟩
  intro s t distinct v hs ht
  exact distinct ((stageOrder_mem g s v).mp hs |>.symm.trans ((stageOrder_mem g t v).mp ht))

omit [DecidableEq V] in
theorem pivotOrder_sorted (g : Graph V q) :
    (pivotOrder g).Pairwise (fun v w => g.stage v ≤ g.stage w) := by
  rw [pivotOrder,List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro s _
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    have eq₁ := (stageOrder_mem g s _).mp (List.getElem_mem hi)
    have eq₂ := (stageOrder_mem g s _).mp (List.getElem_mem hj)
    exact Nat.le_of_eq (eq₁.trans eq₂.symm)
  · apply (List.pairwise_lt_range : (List.range q).Pairwise (· < ·)).imp
    intro s t lt v hv w hw
    exact Nat.le_of_lt ((stageOrder_mem g s v).mp hv ▸ (stageOrder_mem g t w).mp hw ▸ lt)

private theorem sign_xor (a b : Bool) : phase (xor a b) = phase a * phase b := by
  cases a <;> cases b <;> simp [phase]

omit [Fintype V] [DecidableEq V] in
private theorem parity_product (f : V → Bool) (vs : List V) :
    phase (vs.foldr (fun v r => xor (f v) r) false) = (vs.map (phase ∘ f)).prod := by
  induction vs with
  | nil => simp [phase]
  | cons v vs ih => rw [List.foldr_cons,sign_xor,List.map_cons,List.prod_cons,ih]; rfl

private theorem prefix_sign (g : Graph V q) (v : V) (xs : V → Bool) (earlier : List V)
    (nodup : earlier.Nodup) (before : ∀ u ∈ earlier, g.stage u ≤ g.stage v)
    (allEarlier : ∀ u, g.stage u < g.stage v → u ∈ earlier)
    (commStage : ∀ u ∈ earlier, g.stage u = g.stage v → g.anticommutes u v = false) :
    axisSign g v xs = phase (earlier.foldr (fun u r => xor (xs u && g.anticommutes u v) r) false) := by
  rw [parity_product,← List.prod_toFinset _ nodup,axisSign,← Finset.prod_filter]
  have removeFalse :
      (∏ u ∈ earlier.toFinset, phase (xs u && g.anticommutes u v)) =
        ∏ u ∈ earlier.toFinset.filter (fun u => g.anticommutes u v), phase (xs u) := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro u _
    cases g.anticommutes u v <;> simp [phase]
  change (∏ e ∈ Finset.univ.filter (fun e : Port g => e.val.2 = v), phase (xs e.val.1)) =
    ∏ u ∈ earlier.toFinset, phase (xs u && g.anticommutes u v)
  rw [removeFalse]
  refine Finset.prod_bij (fun e _ => e.val.1) ?_ ?_ ?_ (by simp)
  · intro e he
    have dst : e.val.2 = v := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (allEarlier _ (dst ▸ e.property.2)),dst ▸ e.property.1⟩
  · intro e he f hf h
    apply Subtype.ext
    exact Prod.ext h ((Finset.mem_filter.mp he).2.trans ((Finset.mem_filter.mp hf).2.symm))
  · intro u hu
    obtain ⟨hm,anti⟩ := Finset.mem_filter.mp hu
    have mem := List.mem_toFinset.mp hm
    have lt : g.stage u < g.stage v :=
      lt_of_le_of_ne (before u mem) (fun eq => Bool.false_ne_true ((commStage u mem eq).symm.trans anti))
    exact ⟨⟨(u,v),anti,lt⟩,by simp,rfl⟩

section Module

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

private theorem word_append (a b : List (Bool × (D →ₗ[ℂ] D))) (ψ : D) :
    word (a ++ b) ψ = word b (word a ψ) := by
  induction a generalizing ψ with
  | nil => rfl
  | cons e a ih => obtain ⟨bit,P⟩ := e; exact ih (controlled bit P ψ)

/-- Fix the untouched register's output coordinate via `ev`. Each pivot word
selects the chronological product of its controlled Paulis. -/
noncomputable def coherentSample (g : Graph V q) (P : V → D →ₗ[ℂ] D) (ev : D →ₗ[ℂ] ℂ) :
    D →ₗ[ℂ] Ket V where
  toFun ψ := fun x => scale ^ Fintype.card V * ev (word ((pivotOrder g).map fun v => (x v,P v)) ψ)
  map_add' ψ φ := by ext x; simp [mul_add]
  map_smul' z ψ := by ext x; simp [mul_left_comm]

/-- `X` on a pivot with `Z` on its earlier neighbors acts as the original
Pauli on the input of the coherent control word. -/
theorem pivotAxis_coherent (g : Graph V q) (P : V → D →ₗ[ℂ] D) (ev : D →ₗ[ℂ] ℂ)
    (invol : ∀ v ψ, P v (P v ψ) = ψ)
    (comm : ∀ u v, u ≠ v → ∀ ψ, P v (P u ψ) = phase (g.anticommutes u v) • P u (P v ψ))
    (same : ∀ u v, u ≠ v → g.stage u = g.stage v → g.anticommutes u v = false)
    (v : V) (ψ : D) :
    pivotAxis g v (coherentSample g P ev ψ) = coherentSample g P ev (P v ψ) := by
  obtain ⟨before,after,split⟩ := List.append_of_mem (pivotOrder_mem g v)
  have nd := pivotOrder_nodup g
  rw [split,List.nodup_append] at nd
  have freshBefore : v ∉ before := fun h => nd.2.2 v h v (by simp) rfl
  have freshAfter : v ∉ after := (List.nodup_cons.mp nd.2.1).1
  have ordered := pivotOrder_sorted g
  rw [split,List.pairwise_append,List.pairwise_cons] at ordered
  have prior (u : V) (hu : u ∈ before) : g.stage u ≤ g.stage v := ordered.2.2 u hu v (by simp)
  have allPrior (u : V) (hu : g.stage u < g.stage v) : u ∈ before := by
    have mem := pivotOrder_mem g u
    rw [split,List.mem_append,List.mem_cons] at mem
    rcases mem with h | rfl | h
    · exact h
    · exact False.elim (lt_irrefl _ hu)
    · exact False.elim (not_lt_of_ge (ordered.2.1.1 u h) hu)
  have notV (u : V) (hu : u ∈ before) : u ≠ v := fun eq => freshBefore (eq ▸ hu)
  funext x
  let E := before.map fun u => (x u,g.anticommutes u v,P u)
  let L := word (after.map fun u => (x u,P u))
  have law (e : Bool × Bool × (D →ₗ[ℂ] D)) (he : e ∈ E) (φ : D) :
      P v (e.2.2 φ) = phase e.2.1 • e.2.2 (P v φ) := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    exact comm u v (notV u hu) φ
  have h := intertwine (P v) (invol v) E L law (x v) ψ
  simp only [E,List.map_map,Function.comp_def,List.foldr_map] at h
  have unchanged (ys : List V) (fresh : v ∉ ys) :
      (ys.map fun u => (flipPivot v x u,P u)) = ys.map fun u => (x u,P u) := by
    apply List.map_congr_left
    intro u hu
    have diff : u ≠ v := fun eq => fresh (eq ▸ hu)
    simp [flipPivot,Function.update_of_ne diff]
  change axisSign g v x * (scale ^ Fintype.card V * ev
      (word ((pivotOrder g).map fun u => (flipPivot v x u,P u)) ψ)) =
    scale ^ Fintype.card V * ev (word ((pivotOrder g).map fun u => (x u,P u)) (P v ψ))
  rw [prefix_sign g v x before nd.1 prior allPrior (fun u hu => same u v (notV u hu)),split]
  simp only [List.map_append,word_append,List.map_cons,word,LinearMap.comp_apply,
    unchanged before freshBefore,unchanged after freshAfter,show flipPivot v x v = !x v by simp [flipPivot]]
  rw [mul_left_comm]
  simpa only [L,map_smul,smul_eq_mul] using
    congrArg (fun result => scale ^ Fintype.card V * ev result) h

/-- The T rotation on the data register for a Hermitian Pauli. -/
noncomputable def phaseRotation (P : D →ₗ[ℂ] D) : D →ₗ[ℂ] D :=
  axisCoefficient false • LinearMap.id + axisCoefficient true • P

theorem axisRotation_coherent (g : Graph V q) (P : V → D →ₗ[ℂ] D) (ev : D →ₗ[ℂ] ℂ)
    (invol : ∀ v ψ, P v (P v ψ) = ψ)
    (comm : ∀ u v, u ≠ v → ∀ ψ, P v (P u ψ) = phase (g.anticommutes u v) • P u (P v ψ))
    (same : ∀ u v, u ≠ v → g.stage u = g.stage v → g.anticommutes u v = false)
    (v : V) (ψ : D) :
    axisRotation g v (coherentSample g P ev ψ) = coherentSample g P ev (phaseRotation (P v) ψ) := by
  funext x
  simp only [axisRotation,pivotAxis_coherent g P ev invol comm same,phaseRotation,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]

/-- Once the input is in the coherent control encoding, the exact native
pivot schedule effects the chronological word of T-Pauli rotations. -/
theorem pivotSchedule_coherent (g : Graph V (q+1)) (P : V → D →ₗ[ℂ] D) (ev : D →ₗ[ℂ] ℂ)
    (invol : ∀ v ψ, P v (P v ψ) = ψ)
    (comm : ∀ u v, u ≠ v → ∀ ψ, P v (P u ψ) = phase (g.anticommutes u v) • P u (P v ψ))
    (same : ∀ u v, u ≠ v → g.stage u = g.stage v → g.anticommutes u v = false)
    (ψ : D) :
    run (entry g ++ middle g ++ exit g ++ clearFrame g) (cleanInput (coherentSample g P ev ψ)) =
      cleanInput (coherentSample g P ev ((pivotOrder g).foldl (fun φ v => phaseRotation (P v) φ) ψ)) := by
  have commute (vs : List V) (φ : D) :
      vs.foldl (fun χ v => axisRotation g v χ) (coherentSample g P ev φ) =
        coherentSample g P ev (vs.foldl (fun χ v => phaseRotation (P v) χ) φ) := by
    induction vs generalizing φ with
    | nil => rfl
    | cons v vs ih => simp only [List.foldl_cons,axisRotation_coherent g P ev invol comm same,ih]
  rw [pivotSchedule_exact]
  simpa only [pivotOrder,List.foldl_flatMap,stageOrder] using
    congrArg (cleanInput (A := Port g)) (commute (pivotOrder g) ψ)

end Module

end DepthReduction.Efficient.Pivots
