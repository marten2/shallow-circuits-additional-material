module

public import DepthReduction.Efficient.PivotLift
public import DepthReduction.GeneralClifford
public import DepthReduction.CircuitInverse
public import DepthReduction.Spectator

/-! # Putting the pivot schedule beside the data register -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots
open Circuit Slots

variable {q : ℕ} {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Data and pivot wires precede the clean port workspace. -/
abbrev JointWires (g : Graph V q) (A : Type) := (A ⊕ V) ⊕ Port g

/-- Permute the data spectator to the beginning of the physical register. -/
def jointLayout (g : Graph V q) : Wires g ⊕ A ≃ JointWires g A :=
  (Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _).symm

/-- Run a pivot circuit on the pivot and port wires while preserving data. -/
def place (g : Graph V q) (p : Program (Wires g)) : Program (JointWires g A) :=
  (parallel p ([] : Program A)).map (Layer.rename (jointLayout g).toEmbedding)

omit [Fintype V] [Fintype A] in
theorem place_depth (g : Graph V q) (p : Program (Wires g)) :
    depth (place (A := A) g p) = depth p := by
  change ((parallel p ([] : Program A)).map _).length = _
  rw [List.length_map,← depth,parallel_depth]
  simp [depth]

omit [Fintype V] [Fintype A] in
theorem place_append (g : Graph V q) (p r : Program (Wires g)) :
    place (A := A) g (p ++ r) = place g p ++ place g r := by
  have pad (p : Program (Wires g)) : parallel p ([] : Program A) = p.map (parallelLayer · idle) := by
    cases p <;> rfl
  simp only [place,pad,List.map_append]

/-- One coordinate of a data ket is a linear functional. -/
def evalData (y : A → Bool) : Ket A →ₗ[ℂ] ℂ := LinearMap.proj y

/-- The coherent control word on the joint data and pivot register. -/
noncomputable def coherentEncoding (g : Graph V q) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ψ : Ket A) : Ket (A ⊕ V) :=
  fun x => coherentSample g P (evalData (x ∘ Sum.inl)) ψ (x ∘ Sum.inr)

omit [DecidableEq V] [Fintype A] [DecidableEq A] in
private theorem clean_slice (g : Graph V q) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ψ : Ket A) (b : A → Bool) :
    Spectator.slice (relabel (jointLayout g).symm (cleanInput (coherentEncoding g P ψ))) b =
      cleanInput (coherentSample g P (evalData b) ψ) := by
  funext x
  rfl

/-- The placed native circuit effects the original ordered Pauli rotations
on the coherent control encoding while returning the port workspace to zero. -/
theorem place_coherent (g : Graph V (q+1)) (P : V → Ket A →ₗ[ℂ] Ket A)
    (invol : ∀ v ψ, P v (P v ψ) = ψ)
    (comm : ∀ u v, u ≠ v → ∀ ψ, P v (P u ψ) = phase (g.anticommutes u v) • P u (P v ψ))
    (same : ∀ u v, u ≠ v → g.stage u = g.stage v → g.anticommutes u v = false)
    (ψ : Ket A) :
    run (place g (entry g ++ middle g ++ exit g ++ clearFrame g))
        (cleanInput (coherentEncoding g P ψ)) =
      cleanInput (coherentEncoding g P ((pivotOrder g).foldl (fun φ v => phaseRotation (P v) φ) ψ)) := by
  let e := jointLayout (A := A) g
  let χ : Ket (JointWires g A) := cleanInput (coherentEncoding g P ψ)
  let φ : Ket (JointWires g A) :=
    cleanInput (coherentEncoding g P ((pivotOrder g).foldl (fun φ v => phaseRotation (P v) φ) ψ))
  have bare : ∀ η : Ket (JointWires g A), relabel e (relabel e.symm η) = η := by
    intro η; funext x; simp [relabel,Function.comp_assoc,e]
  change run (place g _) χ = φ
  conv_lhs => rw [← bare χ]
  rw [place,rename_run]
  conv_rhs => rw [← bare φ]
  congr 1
  funext x
  let b := x ∘ Sum.inr
  let y := x ∘ Sum.inl
  have split : Sum.elim y b = x := by funext i; cases i <;> rfl
  have eq := congrFun (Spectator.parallel_slice (entry g ++ middle g ++ exit g ++ clearFrame g)
    (relabel e.symm χ) b) y
  change run _ _ (Sum.elim y b) = _ at eq
  rw [split,clean_slice,pivotSchedule_coherent g P (evalData b) invol comm same] at eq
  rw [eq]
  exact congrFun (clean_slice g P _ b).symm y |>.trans (by simp [Spectator.slice,split,φ,e])

/-- Native Clifford implementation of a single controlled Pauli axis. -/
structure ControlledImplementation (P : Ket A →ₗ[ℂ] Ket A) (v : V) where
  program : Program (A ⊕ V)
  clifford : GeneralClifford.IsClifford program
  exact_slice : ∀ (χ : Ket (A ⊕ V)) (x : V → Bool),
    Spectator.slice (run program χ) x = controlled (x v) P (Spectator.slice χ x)

/-- Prepare a plus state on each initially clean pivot. -/
noncomputable def plusLayer : Layer (A ⊕ V) :=
  (singleLayer (Finset.univ : Finset V) true).rename Function.Embedding.inr

omit [Fintype A] in
private theorem plus_sweep (vs : List V) (nd : vs.Nodup) (ψ : Ket A) (r : V → Bool) (y : A → Bool) :
    sweep (vs.map fun v => Gate.H (.inr v)) (cleanInput ψ) (Sum.elim y r) =
      scale ^ vs.length * cleanInput ψ (Sum.elim y (fun v => if v ∈ vs then false else r v)) := by
  have h (vs : List V) (nd : vs.Nodup) (χ : Ket (A ⊕ V))
      (zero : ∀ v ∈ vs, ∀ x, x (.inr v) = true → χ x = 0) (r : V → Bool) :
      sweep (vs.map fun v => Gate.H (.inr v)) χ (Sum.elim y r) =
        scale ^ vs.length * χ (Sum.elim y (fun v => if v ∈ vs then false else r v)) := by
    induction vs generalizing χ r with
    | nil => simp
    | cons v vs ih =>
      have now (x : A ⊕ V → Bool) : (Gate.H (.inr v)).act χ x =
          scale * χ (Function.update x (.inr v) false) := by
        simp only [Gate.act,Slots.H,zero v (by simp) _ (Function.update_self ..),mul_zero,add_zero]
      have retain (w : V) (hw : w ∈ vs) (x : A ⊕ V → Bool) (hx : x (.inr w) = true) :
          (Gate.H (.inr v)).act χ x = 0 := by
        have ne : w ≠ v := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hw)
        rw [now,zero w (List.mem_cons_of_mem _ hw) _ (by simpa [Function.update_of_ne,ne] using hx),mul_zero]
      rw [List.map_cons,sweep_cons,ih nd.of_cons _ retain,now]
      have mask : Function.update (Sum.elim y (fun w => if w ∈ vs then false else r w)) (.inr v) false =
          Sum.elim y (fun w => if w ∈ v::vs then false else r w) := by
        funext w
        cases w with
        | inl a => simp
        | inr w => by_cases eq : w = v <;> simp [eq,Function.update_of_ne]
      rw [mask,List.length_cons,pow_succ,mul_assoc]
  apply h vs nd _ _ r
  intro v _ x trueBit
  have absent : ¬∀ j : V, x (.inr j) = false := by
    intro allFalse
    have bad := allFalse v
    simp [trueBit] at bad
  simp [cleanInput,absent]

omit [Fintype A] in
private theorem plusLayer_slice (ψ : Ket A) (r : V → Bool) :
    Spectator.slice (run ([plusLayer] : Program (A ⊕ V)) (cleanInput ψ)) r =
      scale ^ Fintype.card V • ψ := by
  funext y
  let vs := (Finset.univ : Finset V).toList
  have proof := plus_sweep vs (Finset.nodup_toList _) ψ r y
  simpa [plusLayer,singleLayer,Layer.rename,Gate.rename,vs,Function.comp_def,cleanInput,
    Spectator.slice,run_singleton] using proof

omit [Fintype V] [Fintype A] in
private theorem runControls (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v) (vs : List V) (χ : Ket (A ⊕ V)) (r : V → Bool) :
    Spectator.slice (run (vs.flatMap fun v => (ctrl v).program) χ) r =
      word (vs.map fun v => (r v,P v)) (Spectator.slice χ r) := by
  induction vs generalizing χ with
  | nil => rfl
  | cons v vs ih => rw [List.flatMap_cons,run_append,ih,(ctrl v).exact_slice]; rfl

/-- Prepare the uniform pivots and apply the ordered controlled Pauli word. -/
noncomputable def prepare (g : Graph V q) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v) : Program (A ⊕ V) :=
  [plusLayer] ++ (pivotOrder g).flatMap fun v => (ctrl v).program

omit [Fintype A] in
theorem prepare_exact (g : Graph V q) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v) (ψ : Ket A) :
    run (prepare g P ctrl) (cleanInput ψ) = coherentEncoding g P ψ := by
  funext x
  let r := x ∘ Sum.inr
  let y := x ∘ Sum.inl
  have split : Sum.elim y r = x := by funext i; cases i <;> rfl
  have action := congrFun (runControls P ctrl (pivotOrder g) (run [plusLayer] (cleanInput ψ)) r) y
  rw [plusLayer_slice,map_smul] at action
  change run _ _ (Sum.elim y r) = _ at action
  rw [split] at action
  simpa only [prepare,run_append,coherentEncoding,coherentSample,LinearMap.coe_mk,
    AddHom.coe_mk,evalData,LinearMap.proj_apply,Pi.smul_apply,smul_eq_mul] using action

/-- Uncompute the controlled Pauli word and the pivot Hadamards. -/
noncomputable def unprepare (g : Graph V q) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v) : Program (A ⊕ V) :=
  Inverse.program (prepare g P ctrl)

omit [Fintype A] in
theorem unprepare_exact (g : Graph V q) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v) (ψ : Ket A) :
    run (unprepare g P ctrl) (coherentEncoding g P ψ) = cleanInput ψ := by
  rw [← prepare_exact g P ctrl,unprepare,Inverse.cancel]

/-- The first Clifford exterior includes coherent preparation and port loading. -/
noncomputable def jointEntry (g : Graph V (q+1)) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v) : Program (JointWires g A) :=
  parallel (prepare g P ctrl) [] ++ place g (entry g)

/-- The final Clifford exterior erases the graph phase and coherent encoding. -/
noncomputable def jointExit (g : Graph V (q+1)) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v) : Program (JointWires g A) :=
  place g (exit g ++ clearFrame g) ++ parallel (unprepare g P ctrl) []

/-- The physical middle has depth 67 on twelve stages, and the exterior
controlled words restore all pivot and port ancillas exactly. -/
theorem joint_exact (g : Graph V (q+1)) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v)
    (invol : ∀ v ψ, P v (P v ψ) = ψ)
    (comm : ∀ u v, u ≠ v → ∀ ψ, P v (P u ψ) = phase (g.anticommutes u v) • P u (P v ψ))
    (same : ∀ u v, u ≠ v → g.stage u = g.stage v → g.anticommutes u v = false)
    (ψ : Ket A) :
    run (jointEntry g P ctrl ++ place g (middle g) ++ jointExit g P ctrl)
        (cleanInput (cleanInput ψ)) =
      cleanInput (cleanInput ((pivotOrder g).foldl (fun φ v => phaseRotation (P v) φ) ψ)) := by
  have concatenate : jointEntry g P ctrl ++ place g (middle g) ++ jointExit g P ctrl =
      parallel (prepare g P ctrl) [] ++ place g (entry g ++ middle g ++ exit g ++ clearFrame g) ++
        parallel (unprepare g P ctrl) [] := by
    simp only [jointEntry,jointExit,place_append,List.append_assoc]
  rw [concatenate,run_append,run_append,logical_action,prepare_exact g P ctrl,
    place_coherent g P invol comm same,logical_action,unprepare_exact g P ctrl]

end DepthReduction.Efficient.Pivots
