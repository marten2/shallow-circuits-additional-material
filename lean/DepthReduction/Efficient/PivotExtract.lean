module

public import DepthReduction.Efficient.PivotExterior

/-! # Pauli rotations extracted from a Clifford and T circuit -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots
open Circuit Slots
open Seed (Coord PauliBits shiftedBits signWeight pauliAct rowBits transferGate list_transport pauli_product)

variable {n : ℕ}

private theorem forward_cancel (p : Program (Fin n)) (ψ : Ket (Fin n)) :
    run p (run (Inverse.program p) ψ) = ψ := by
  have inv : Function.LeftInverse (run (Inverse.program p)) (linearRun p) := fun φ => by
    rw [linearRun_apply,Inverse.cancel]
  have surj : Function.Surjective (linearRun p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inv.injective
  obtain ⟨v,h⟩ := surj ψ
  rw [← h,linearRun_apply,Inverse.cancel]

private theorem zAxis_twice (a : Fin n) (ψ : Ket (Fin n)) : zAxis a (zAxis a ψ) = ψ := by
  funext y
  change phase (y a) * (phase (y a) * ψ y) = _
  cases y a <;> simp [phase]

/-- Extracted rotations are about involutions. -/
theorem conjugateZ_twice (p : Program (Fin n)) (a : Fin n) (ψ : Ket (Fin n)) :
    conjugateZ p a (conjugateZ p a ψ) = ψ := by
  rw [conjugateZ_apply,conjugateZ_apply,forward_cancel,zAxis_twice,Inverse.cancel]

private theorem Z_commute (a b : Fin n) (ψ : Ket (Fin n)) : zAxis a (zAxis b ψ) = zAxis b (zAxis a ψ) := by
  funext y
  change phase (y a) * (phase (y b) * ψ y) = phase (y b) * (phase (y a) * ψ y)
  exact mul_left_comm ..

/-- All axes in the same T clock commute because they share a Clifford prefix. -/
theorem conjugateZ_commute_same (p : Program (Fin n)) (a b : Fin n) (ψ : Ket (Fin n)) :
    conjugateZ p a (conjugateZ p b ψ) = conjugateZ p b (conjugateZ p a ψ) := by
  simp only [conjugateZ_apply,forward_cancel,Z_commute a b]

/-- Moving the data Clifford through a Pauli rotation recovers the original T gate. -/
theorem phaseRotation_conjugateZ (p : Program (Fin n)) (a : Fin n) (ψ : Ket (Fin n)) :
    run p (phaseRotation (conjugateZ p a) ψ) = (Gate.T a).act (run p ψ) := by
  rw [← linearRun_apply]
  simp only [phaseRotation,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_add,map_smul,linearRun_apply,conjugateZ_apply,forward_cancel]
  funext y
  cases h : y a <;> simp [axisCoefficient,Gate.act,zAxis,phase,h] <;> ring

private def seedZ (a : Fin n) : PauliBits n := fun p => decide (p = (a,.Z))

private theorem seedZ_exact (a : Fin n) (ψ : Ket (Fin n)) : pauliAct (seedZ a) ψ = zAxis a ψ := by
  funext y
  have retain : shiftedBits (seedZ a) y = y := by
    funext i; simp [seedZ,shiftedBits]
  have sign : signWeight (seedZ a) y = phase (y a) := by
    rw [signWeight,← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    have remain : ∏ i ∈ Finset.univ.erase a, phase (seedZ a (i,.Z) && y i) = 1 :=
      Finset.prod_eq_one (fun i hi => by simp [seedZ,phase,Finset.ne_of_mem_erase hi])
    rw [remain,mul_one]
    simp [seedZ]
  simp [pauliAct,retain,sign,zAxis]

/-- Clifford transport gives an exact complex multiple of an unsigned
binary Pauli, retaining the sign of the extracted Hermitian axis. -/
theorem conjugateZ_pauli (p : Program (Fin n)) (hp : GeneralClifford.IsClifford p) (a : Fin n) :
    ∃ f : PauliBits n, ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ ψ, conjugateZ p a ψ = η • pauliAct f ψ := by
  let r := Inverse.program p
  let gs := r.flatMap Layer.gates
  let init : Coord n → List (Coord n) := fun j => [j]
  have fix := CliffordFactor.clifford_flatten r (inverse_clifford p hp)
  have flat (ψ : Ket (Fin n)) : sweep gs ψ = run r ψ :=
    (HadamardFree.flatten_run r ψ).symm
  have base : rowBits init (seedZ a) = seedZ a := by
    funext i; simp [init,rowBits,Junction.parity]
  obtain ⟨η,unit,eq⟩ := list_transport gs init (seedZ a)
  refine ⟨rowBits (gs.foldl (fun rows g => transferGate g rows) init) (seedZ a),η,unit,fun ψ => ?_⟩
  have exactEq := eq (run p ψ)
  rw [fix,base,seedZ_exact,flat,flat,Inverse.cancel] at exactEq
  simpa only [conjugateZ_apply] using exactEq

private theorem phase_unit (b : Bool) : phase b * phase b = 1 := by cases b <;> simp [phase]

private theorem phase_sweep_unit (f : Fin n → Bool) :
    (∏ i, phase (f i)) * (∏ i, phase (f i)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  simp [phase_unit]

private theorem phase_sweep_sign (f : Fin n → Bool) : ∃ b, (∏ i, phase (f i)) = phase b := by
  let c := ∏ i, phase (f i)
  have e : (c - 1) * (c + 1) = 0 := by linear_combination phase_sweep_unit f
  rcases mul_eq_zero.mp e with pos | neg
  · exact ⟨false, by simpa [c,phase] using sub_eq_zero.mp pos⟩
  · have h : c = -1 := by linear_combination neg
    exact ⟨true, by simpa [c,phase] using h⟩

private theorem pauliLinear_smul (f : PauliBits n) (ζ : ℂ) (ψ : Ket (Fin n)) :
    pauliAct f (ζ • ψ) = ζ • pauliAct f ψ := by
  funext y; simp [pauliAct,mul_left_comm]

private theorem pauli_sign (f g : PauliBits n) :
    ∃ b, ∀ ψ, pauliAct f (pauliAct g ψ) = phase b • pauliAct g (pauliAct f ψ) := by
  let b₁ i := g (i,.Z) && f (i,.X)
  let b₂ i := f (i,.Z) && g (i,.X)
  obtain ⟨p,hp⟩ := phase_sweep_sign b₁
  obtain ⟨q,hq⟩ := phase_sweep_sign b₂
  refine ⟨xor p q,fun ψ => ?_⟩
  rw [pauli_product f g,pauli_product g f]
  change (∏ i, phase (b₁ i)) • _ = phase (xor p q) • ((∏ i, phase (b₂ i)) • _)
  rw [hp,hq,smul_smul]
  have same : (fun i => xor (f i) (g i)) = fun i => xor (g i) (f i) := by
    funext i; exact Bool.xor_comm ..
  rw [same]
  cases p <;> cases q <;> simp [phase]

/-- Arbitrary extracted axes commute or anticommute with a single Boolean sign. -/
theorem conjugateZ_commutation (p r : Program (Fin n)) (hp : GeneralClifford.IsClifford p)
    (hr : GeneralClifford.IsClifford r) (a b : Fin n) :
    ∃ sign, ∀ ψ, conjugateZ p a (conjugateZ r b ψ) =
      phase sign • conjugateZ r b (conjugateZ p a ψ) := by
  obtain ⟨f,η,_,left⟩ := conjugateZ_pauli p hp a
  obtain ⟨g,ζ,_,right⟩ := conjugateZ_pauli r hr b
  obtain ⟨sign,law⟩ := pauli_sign f g
  refine ⟨sign,fun ψ => ?_⟩
  rw [left,right,right,left,pauliLinear_smul,pauliLinear_smul,law]
  simp only [smul_smul]
  congr 1
  ring

/-- A source Clifford+T program supplied as parallel T masks separated by
Clifford words. The terminal Clifford may be arbitrary. -/
structure ClockedSource (n q : ℕ) where
  before : ℕ → Program (Fin n)
  before_clifford : ∀ s, GeneralClifford.IsClifford (before s)
  mask : ℕ → Finset (Fin n)
  after : Program (Fin n)
  after_clifford : GeneralClifford.IsClifford after

namespace ClockedSource
open CubicStage GeneralClifford

variable {q : ℕ} (c : ClockedSource n q)

abbrev Site := {p : Fin q × Fin n // p.2 ∈ c.mask p.1.val}

def cumulative (s : ℕ) : Program (Fin n) := (List.range s).flatMap c.before

theorem cumulative_succ (s : ℕ) : c.cumulative (s+1) = c.cumulative s ++ c.before s := by
  rw [cumulative,List.range_succ,List.flatMap_append]
  simp [cumulative]

theorem cumulative_clifford (s : ℕ) : IsClifford (c.cumulative s) := by
  intro l hl
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hl
  exact c.before_clifford j l h

noncomputable def program : Program (Fin n) :=
  (List.range q).flatMap (fun s => c.before s ++ [singleLayer (c.mask s) false]) ++ c.after

noncomputable def axis (v : c.Site) : Ket (Fin n) →ₗ[ℂ] Ket (Fin n) :=
  conjugateZ (c.cumulative (v.val.1.val+1)) v.val.2

noncomputable def anti (u v : c.Site) : Bool :=
  if u.val.1 = v.val.1 then false else
    Classical.choose (conjugateZ_commutation (c.cumulative (v.val.1.val+1)) (c.cumulative (u.val.1.val+1))
      (c.cumulative_clifford _) (c.cumulative_clifford _) v.val.2 u.val.2)

noncomputable def graph : Graph c.Site q := ⟨fun v => v.val.1,c.anti⟩

theorem axis_commutation (u v : c.Site) (ψ : Ket (Fin n)) :
    c.axis v (c.axis u ψ) = phase (c.graph.anticommutes u v) • c.axis u (c.axis v ψ) := by
  by_cases s : u.val.1 = v.val.1
  · simp only [graph,anti,s,ite_true,phase,Bool.false_eq_true,ite_false,one_smul,axis]
    exact conjugateZ_commute_same _ _ _ _
  · simp only [graph,anti,s,ite_false,axis]
    exact Classical.choose_spec
      (conjugateZ_commutation (c.cumulative (v.val.1.val+1)) (c.cumulative (u.val.1.val+1))
        (c.cumulative_clifford _) (c.cumulative_clifford _) v.val.2 u.val.2) ψ

theorem axis_involution (v : c.Site) (ψ : Ket (Fin n)) : c.axis v (c.axis v ψ) = ψ :=
  conjugateZ_twice ..

theorem same_stage (u v : c.Site) (h : c.graph.stage u = c.graph.stage v) :
    c.graph.anticommutes u v = false := by
  change u.val.1 = v.val.1 at h
  simp [graph,anti,h]

noncomputable def control (v : c.Site) : ControlledImplementation (c.axis v) v :=
  conjugateZ_control _ (c.cumulative_clifford _) _ _

private theorem stage_vertices (s : ℕ) (h : s < q) :
    ((stageOrder c.graph s).map fun v => v.val.2).Perm (c.mask s).toList := by
  have hit (v : c.Site) : v ∈ stageOrder c.graph s ↔ v.val.1.val = s := by
    exact ⟨fun hv => (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2,
      fun eq => Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)⟩
  apply List.perm_of_nodup_nodup_toFinset_eq
  · apply List.Nodup.map_on _ (Finset.nodup_toList _)
    intro u hu v hv eq
    apply Subtype.ext
    exact Prod.ext (Fin.ext ((hit u |>.mp hu).trans (hit v |>.mp hv).symm)) eq
  · exact Finset.nodup_toList _
  · ext a
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_toList,hit]
    constructor
    · rintro ⟨v,sv,rfl⟩
      exact sv ▸ v.property
    · intro ha
      exact ⟨⟨(⟨s,h⟩,a),ha⟩,rfl,rfl⟩

private theorem T_order {xs zs : List (Fin n)} (perm : xs.Perm zs) (ψ : Ket (Fin n)) :
    sweep (xs.map Gate.T) ψ = sweep (zs.map Gate.T) ψ := by
  induction perm generalizing ψ with
  | nil => rfl
  | cons a hs ih => simp only [List.map_cons,sweep_cons,ih]
  | swap a b ss =>
    simp only [List.map_cons,sweep_cons]
    congr 1
    funext y
    cases h₁ : y a <;> cases h₂ : y b <;> simp [Gate.act,h₁,h₂]
  | trans _ _ ih jh => rw [ih,jh]

private theorem stageFold_commutes (s : ℕ) (h : s < q) (ψ : Ket (Fin n)) :
    run (c.cumulative (s+1))
      ((stageOrder c.graph s).foldl (fun χ v => phaseRotation (c.axis v) χ) ψ) =
      run [singleLayer (c.mask s) false] (run (c.cumulative (s+1)) ψ) := by
  have one (vs : List c.Site) (ok : ∀ v ∈ vs, v.val.1.val = s) (χ : Ket (Fin n)) :
      run (c.cumulative (s+1)) (vs.foldl (fun φ v => phaseRotation (c.axis v) φ) χ) =
        sweep (vs.map fun v => Gate.T v.val.2) (run (c.cumulative (s+1)) χ) := by
    induction vs generalizing χ with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons,List.foldl_cons,sweep_cons]
      rw [ih (fun u hu => ok u (by simp [hu])),axis,ok v (by simp),phaseRotation_conjugateZ]
  have valid (v : c.Site) (hv : v ∈ stageOrder c.graph s) : v.val.1.val = s :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
  rw [one _ valid,run_singleton,singleLayer]
  simp only [Bool.false_eq_true,ite_false]
  simpa only [List.map_map,Function.comp_def] using T_order (c.stage_vertices s h) (run (c.cumulative (s+1)) ψ)

/-- Running the original source amounts to applying the extracted rotations
first and then the accumulated Clifford. -/
theorem extracted_action (ψ : Ket (Fin n)) :
    run c.program ψ = run (c.cumulative q ++ c.after)
      ((pivotOrder c.graph).foldl (fun χ v => phaseRotation (c.axis v) χ) ψ) := by
  have through (k : ℕ) (h : k ≤ q) :
      run ((List.range k).flatMap (fun s => c.before s ++ [singleLayer (c.mask s) false])) ψ =
        run (c.cumulative k) ((List.range k).foldl (fun χ s => (stageOrder c.graph s).foldl
          (fun φ v => phaseRotation (c.axis v) φ) χ) ψ) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have lt : k < q := h
      rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        run_append,run_append,ih (Nat.le_of_lt lt),List.foldl_append,List.foldl_cons,List.foldl_nil,
        c.stageFold_commutes k lt,c.cumulative_succ,run_append]
  rw [program,run_append,through q (le_refl _),run_append,pivotOrder,List.foldl_flatMap]

theorem sites_width : Fintype.card c.Site ≤ q*n := by
  simpa using Fintype.card_le_of_injective (fun s : c.Site => s.val) Subtype.val_injective

end ClockedSource

namespace ClockedSource
open CubicStage GeneralClifford

variable {q : ℕ} (c : ClockedSource n (q+1))

abbrev Register := JointWires c.graph (Fin n)

/-- The two exterior Cliffords include all pivot workspace operations. -/
noncomputable def first : Program c.Register := jointEntry c.graph c.axis c.control

noncomputable def body : Program c.Register := place c.graph (middle c.graph)

noncomputable def last : Program c.Register :=
  jointExit c.graph c.axis c.control ++ parallel (parallel (c.cumulative (q+1) ++ c.after) []) []

theorem first_clifford : IsClifford c.first := jointEntry_clifford c.graph c.axis c.control

theorem last_clifford : IsClifford c.last := by
  exact clifford_append (jointExit_clifford c.graph c.axis c.control)
    (clifford_parallel _ _ (clifford_parallel _ _ (clifford_append (c.cumulative_clifford _) c.after_clifford)
      (by simp [IsClifford])) (by simp [IsClifford]))

theorem body_depth : depth c.body = q+1+5*q := by rw [body,place_depth,native_depth]

theorem register_width : Fintype.card c.Register ≤ n + ((q+1)*n) + ((q+1)*n)^2 := by
  have sites := c.sites_width
  have ports := (port_width c.graph).trans (Nat.pow_le_pow_left sites 2)
  simp only [Register,JointWires,Fintype.card_sum,Fintype.card_fin]
  omega

/-- A circuit with `q+1` parallel T clocks has an exact pivot execution on
`q+1+5q` native middle clocks, with Clifford exteriors and clean workspace. -/
theorem compiled_action (ψ : Ket (Fin n)) :
    run (c.first ++ c.body ++ c.last) (cleanInput (cleanInput ψ)) =
      cleanInput (cleanInput (run c.program ψ)) := by
  have split : c.first ++ c.body ++ c.last =
      (jointEntry c.graph c.axis c.control ++ place c.graph (middle c.graph) ++
        jointExit c.graph c.axis c.control) ++ parallel (parallel (c.cumulative (q+1) ++ c.after) []) [] := by
    simp [first,body,last,List.append_assoc]
  rw [split,run_append,joint_exact c.graph c.axis c.control c.axis_involution
    (fun u v _ => c.axis_commutation u v) (fun u v _ => c.same_stage u v),logical_action,
    logical_action,← c.extracted_action]

/-- The workspace presented as a single register beside the original data. -/
abbrev Workspace := c.Site ⊕ Port c.graph

instance : DecidableEq c.Workspace := inferInstanceAs (DecidableEq (c.Site ⊕ Port c.graph))

def layout : c.Register ≃ (Fin n ⊕ c.Workspace) := Equiv.sumAssoc (Fin n) c.Site (Port c.graph)

noncomputable def firstFlat : Program (Fin n ⊕ c.Workspace) :=
  c.first.map (Layer.rename c.layout.toEmbedding)

noncomputable def bodyFlat : Program (Fin n ⊕ c.Workspace) :=
  c.body.map (Layer.rename c.layout.toEmbedding)

noncomputable def lastFlat : Program (Fin n ⊕ c.Workspace) :=
  c.last.map (Layer.rename c.layout.toEmbedding)

theorem firstFlat_clifford : IsClifford c.firstFlat := map_clifford _ c.first_clifford

theorem lastFlat_clifford : IsClifford c.lastFlat := map_clifford _ c.last_clifford

theorem bodyFlat_depth : depth c.bodyFlat = q+1+5*q := by simpa [bodyFlat,depth] using c.body_depth

theorem flat_action (ψ : Ket (Fin n)) :
    run (c.firstFlat ++ c.bodyFlat ++ c.lastFlat) (cleanInput ψ) = cleanInput (run c.program ψ) := by
  have input (φ : Ket (Fin n)) : relabel c.layout (cleanInput (cleanInput φ)) = cleanInput φ :=
    nested_input φ
  rw [← input ψ,firstFlat,bodyFlat,lastFlat,← List.map_append,← List.map_append,rename_run,
    c.compiled_action,input]

end ClockedSource

/-- Input representation for a middle already partitioned into disjoint T
layers and Clifford words. -/
structure NativeClocks (n q : ℕ) where
  before : ℕ → Program (Fin n)
  before_clifford : ∀ s, GeneralClifford.IsClifford (before s)
  clock : ℕ → Layer (Fin n)
  clock_only_T : ∀ s g, g ∈ (clock s).gates → ∃ a, g = Gate.T a
  after : Program (Fin n)
  after_clifford : GeneralClifford.IsClifford after

namespace NativeClocks

variable {q : ℕ} (c : NativeClocks n q)

def program : Program (Fin n) :=
  (List.range q).flatMap (fun s => c.before s ++ [c.clock s]) ++ c.after

def tWire : Gate (Fin n) → Option (Fin n)
  | .T a => some a
  | _ => none

private theorem tWire_extract (gs : List (Gate (Fin n)))
    (only : ∀ g ∈ gs, ∃ a, g = Gate.T a) : (gs.filterMap tWire).map Gate.T = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨a,rfl⟩ := only g (by simp)
    simp [tWire,ih (fun u hu => only u (by simp [hu]))]

/-- Forget the order of gates within each T clock. -/
def normalize : ClockedSource n q where
  before := c.before
  before_clifford := c.before_clifford
  mask s := ((c.clock s).gates.filterMap tWire).toFinset
  after := c.after
  after_clifford := c.after_clifford

private theorem normalize_clock (s : ℕ) (ψ : Ket (Fin n)) :
    run [singleLayer (c.normalize.mask s) false] ψ = run [c.clock s] ψ := by
  let a := (c.clock s).gates.filterMap tWire
  have split : a.map Gate.T = (c.clock s).gates := tWire_extract _ (c.clock_only_T s)
  have dis := (c.clock s).disjoint
  rw [← split,List.pairwise_map] at dis
  have nd : a.Nodup := dis.imp (by intro u v h; simpa [Gate.support,Finset.disjoint_singleton] using h)
  rw [run_singleton,run_singleton,← split,singleLayer]
  simp only [Bool.false_eq_true,ite_false]
  exact ClockedSource.T_order (List.toFinset_toList nd) _

theorem normalization_exact (ψ : Ket (Fin n)) : run c.normalize.program ψ = run c.program ψ := by
  have exactList (ss : List ℕ) (χ : Ket (Fin n)) :
      run (ss.flatMap (fun s => c.before s ++ [singleLayer (c.normalize.mask s) false])) χ =
        run (ss.flatMap (fun s => c.before s ++ [c.clock s])) χ := by
    induction ss generalizing χ with
    | nil => rfl
    | cons s ss ih => simp only [List.flatMap_cons,run_append,normalize_clock,ih]
  rw [program,ClockedSource.program,run_append,run_append]
  exact congrArg (run c.after) (exactList _ ψ)

end NativeClocks

end DepthReduction.Efficient.Pivots
