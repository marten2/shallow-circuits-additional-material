module

public import DepthReduction.PhaseLayer
public import DepthReduction.LinearNetwork

/-! # Exact native depth reduction of Hadamard-free source programs

For a phase gate, propagate its wire back from the output through the binary
linear action of the remaining network. This yields one parity for each S or
T occurrence. Compute their phases together with fresh workspace.
-/

@[expose] public section

namespace DepthReduction.Circuit.HadamardFree
open Bank CoherentWrite LinearNetwork

variable {A : Type*} [DecidableEq A] [Fintype A]

def allowed : Gate A → Prop
  | .H _ => False
  | _ => True

structure Event (A : Type*) where
  kind : PhaseLayer.Kind
  linear : Map A
  wire : A

def events : List (Gate A) → List (Event A)
  | [] => []
  | g::gs =>
    match g with
    | .S q => ⟨.S,layerMap gs,q⟩ :: events gs
    | .T q => ⟨.T,layerMap gs,q⟩ :: events gs
    | _ => events gs

noncomputable def table (es : List (Event A)) (i : Fin es.length) := rows (es.get i).linear (es.get i).wire
def kinds (es : List (Event A)) (i : Fin es.length) := (es.get i).kind

noncomputable def weight (es : List (Event A)) (x : Bits A) :=
  (es.map fun e => e.kind.factor (backward e.linear x e.wire)).prod

private theorem values_back (F : Map A) (x : Bits A) : values (rows F) x = backward F x := by
  apply encode_inj; rw [rows_correct,encode_backward]

theorem table_weight (es : List (Event A)) (x : Bits A) :
    PhaseLayer.factor (kinds es) (values (table es) x) = weight es x := by
  unfold PhaseLayer.factor weight
  rw [← List.prod_ofFn,List.ofFn_eq_map]
  have e (i : Fin es.length) : values (table es) x i = backward (es.get i).linear x (es.get i).wire :=
    congrFun (values_back (es.get i).linear x) (es.get i).wire
  simp only [e,kinds]
  have names := congrArg (List.map (fun a : Event A => a.kind.factor (backward a.linear x a.wire)))
    (List.map_get_finRange es)
  exact congrArg List.prod (by simpa only [List.map_map,Function.comp_def] using names)

omit [Fintype A] in
theorem normal_form (gs : List (Gate A)) (h : ∀ g ∈ gs, allowed g) (ψ : Ket A) (x : Bits A) :
    sweep gs ψ x = weight (events gs) x * ψ (backward (layerMap gs) x) := by
  induction gs generalizing ψ with
  | nil =>
    change ψ x = 1 * ψ (backward _ x)
    rw [one_mul]; apply congrArg ψ; apply encode_inj; rw [encode_backward]; rfl
  | cons g gs ih =>
    rw [sweep_cons,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    cases g with
    | H q => exact False.elim (h (.H q) (by simp))
    | cnot c t ne =>
      rw [gate_act (.cnot c t ne) trivial,layerMap,backward_trans]; rfl
    | fanout c s hc =>
      rw [gate_act (.fanout c s hc) trivial,layerMap,backward_trans]; rfl
    | S q | T q =>
      simp only [events,weight,List.map_cons,List.prod_cons,Gate.act,PhaseLayer.Kind.factor,PhaseLayer.Kind.root]
      change _ * (_ * _) = (_ * _) * ψ (backward (layerMap gs) x)
      ring

omit [Fintype A] in
theorem flatten_run (p : Program A) (ψ : Ket A) : run p ψ = sweep (p.flatMap Layer.gates) ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih => rw [run_cons,List.flatMap_cons,sweep_append,ih]

omit [Fintype A] in
private theorem event_count (gs : List (Gate A)) : (events gs).length ≤ gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp only [events,List.length_cons] <;> omega

private theorem layer_count (l : Layer A) : l.gates.length ≤ Fintype.card A := by
  let rep (g : Gate A) := match g with
    | .H q | .S q | .T q | .cnot q .. | .fanout q .. => q
  have inside (g : Gate A) : rep g ∈ g.support := by cases g <;> simp [rep,Gate.support]
  have nd : (l.gates.map rep).Nodup :=
    l.disjoint.map rep (fun g h dis e => (Finset.disjoint_left.mp dis) (inside g) (e ▸ inside h))
  calc
    _ = (l.gates.map rep).toFinset.card := by rw [List.toFinset_card_of_nodup nd,List.length_map]
    _ ≤ _ := Finset.card_le_univ _

theorem gate_count (p : Program A) : (p.flatMap Layer.gates).length ≤ p.length*Fintype.card A :=
  flatten_bound p Layer.gates _ (fun l _ => layer_count l)

noncomputable def compile (p : Program A) :=
  let gs := p.flatMap Layer.gates
  let es := events gs
  onSharedData (LinearNetwork.compile (layerMap gs)) (PhaseLayer.compile (table es) (kinds es))

abbrev Work (p : Program A) :=
  let gs := p.flatMap Layer.gates
  let F := layerMap gs
  Reversible.Work (rows F.symm) (rows F) ⊕ PhaseLayer.Work (table (events gs))

theorem program_exact (p : Program A) (h : ∀ l ∈ p, ∀ g ∈ l.gates, allowed g) (ψ : Ket A) :
    run (compile p) (cleanInput ψ) = cleanInput (run p ψ) := by
  let gs := p.flatMap Layer.gates
  let es := events gs
  let F := layerMap gs
  rw [compile,onSharedData_exact _ _ _ _ (LinearNetwork.exact_action F)
    (PhaseLayer.exact_action (table es) (kinds es)),flatten_run]
  apply congrArg cleanInput
  funext x; rw [normal_form gs _ ψ x,table_weight]; rfl
  intro g hg; obtain ⟨l,hl,hg⟩ := List.mem_flatMap.mp hg; exact h l hl g hg

/-- Source-level clean simulation for arbitrary-depth circuits generated by
S, T, CNOT and fanout. D counts disjoint clock layers in the source. -/
theorem depth_reduction (p : Program A) (h : ∀ l ∈ p, ∀ g ∈ l.gates, allowed g) :
    let n := Fintype.card A
    Clean (compile p) (run p) ∧ depth (compile p) ≤ 32 ∧
      Fintype.card (A ⊕ Work p) ≤ 2*n+10*n^2+p.length*n*(1+5*n) := by
  let gs := p.flatMap Layer.gates
  let es := events gs
  let F := layerMap gs
  let n := Fintype.card A
  have deg (i : Fin es.length) := rows_degree (es.get i).linear (es.get i).wire
  have num : es.length ≤ p.length*n := (event_count gs).trans (gate_count p)
  refine ⟨⟨1,norm_one,fun ψ => by rw [one_smul,program_exact p h]⟩,?_,?_⟩
  · change depth (onSharedData (LinearNetwork.compile F) (PhaseLayer.compile (table es) (kinds es))) ≤ _
    rw [onSharedData_depth]
    exact Nat.add_le_add (LinearNetwork.compile_depth F) (PhaseLayer.depth_bound _ _ deg)
  · have size := (CoherentWrite.resources (table es) 1 deg).2
    have count (xs : List (Fin es.length)) :
        (xs.map (fun j => (table es j).length)).sum ≤ xs.length*n := by
      induction xs with
      | nil => simp
      | cons j xs ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        rw [Nat.add_comm (xs.length*n)]
        exact Nat.add_le_add (rows_length (es.get j).linear (es.get j).wire) ih
    have ct := count (controls (B := Fin es.length))
    have len : (controls (B := Fin es.length)).length = es.length := by simp [controls]
    rw [len] at ct
    have sw := size.trans (Nat.mul_le_mul_right _ ct)
    have l := work_width F
    have r := work_width F.symm
    change Fintype.card (A ⊕ (Reversible.Work (rows F.symm) (rows F) ⊕ PhaseLayer.Work (table es))) ≤ _
    simp only [Reversible.Work,PhaseLayer.Work,Fintype.card_sum,Fintype.card_fin]
    have cost := Nat.mul_le_mul_right (1+5*n) num
    simp only [Nat.mul_add,Nat.mul_one] at cost
    dsimp only [n] at *
    change Fintype.card (NativeBank.Work (polynomial (table es) controls)) ≤ es.length * Fintype.card A * 5 at sw
    ring_nf at l r sw cost ⊢
    omega

noncomputable instance workEq (p : Program A) : DecidableEq (Work p) := by unfold Work; infer_instance
noncomputable instance workFinite (p : Program A) : Fintype (Work p) := by unfold Work; infer_instance

/-- Compile the two Hadamard-free factors and intervening clock layer of a
factored exterior Clifford. Each factor may also contain T gates. -/
noncomputable def sandwich (p : Program A) (middle : Layer A) (q : Program A) :
    Program (A ⊕ (Work p ⊕ Work q)) :=
  onSharedData (compile p ++ parallel [middle] []) (compile q)

theorem sandwich_exact (p q : Program A) (middle : Layer A)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, allowed g) (hq : ∀ l ∈ q, ∀ g ∈ l.gates, allowed g) :
    let n := Fintype.card A
    Clean (sandwich p middle q) (run (p ++ [middle] ++ q)) ∧
      depth (sandwich p middle q) ≤ 65 ∧
      Fintype.card (A ⊕ (Work p ⊕ Work q)) ≤ 3*n+20*n^2+(p.length+q.length)*n*(1+5*n) := by
  have left (ψ : Ket A) :
      run (compile p ++ parallel [middle] ([] : Program (Work p))) (cleanInput ψ) =
        cleanInput (run [middle] (run p ψ)) := by
    rw [run_append,program_exact p hp,logical_action]
  have bp := (depth_reduction p hp).2
  have bq := (depth_reduction q hq).2
  refine ⟨⟨1,norm_one,fun ψ => ?_⟩,?_,?_⟩
  · rw [one_smul,sandwich,onSharedData_exact _ _ _ _ left (program_exact q hq),run_append,run_append]
  · rw [sandwich,onSharedData_depth]
    have h₁ := bp.1
    have h₂ := bq.1
    simp only [depth,parallel,List.length_append,List.map_nil,List.length_nil,List.length_cons] at *
    omega
  · have h₁ := bp.2
    have h₂ := bq.2
    simp only [Fintype.card_sum] at h₁ h₂ ⊢
    ring_nf at h₁ h₂ ⊢
    omega

end DepthReduction.Circuit.HadamardFree
