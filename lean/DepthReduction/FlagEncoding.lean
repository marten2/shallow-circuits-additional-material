module

public import DepthReduction.PhaseLayer

/-! # Flagging the T gates of a native source

The data gates other than T stay in their source clock layer. Compute each
requested flag AND data bit, phase the results in parallel and uncompute.
The sector theorem allows an arbitrary bit pattern on the flags.
-/

@[expose] public section

namespace DepthReduction.Circuit.FlagEncoding
open Bank CoherentWrite

variable {A F : Type} [DecidableEq A] [DecidableEq F]

def tWire : Gate A → Option A
  | .T q => some q
  | _ => none

def keep (b : A → Bool) (g : Gate A) : Bool := (tWire g).elim true b

def selected (b : A → Bool) (l : Layer A) : Layer A :=
  ⟨l.gates.filter (keep b), l.disjoint.filter _⟩

def ts (l : Layer A) := l.gates.filterMap tWire

def rows (label : A → F) (l : Layer A) (i : Fin (ts l).length) : Poly (A ⊕ F) :=
  let q := (ts l).get i
  [[.inl q,.inr (label q)]]

private noncomputable def rot (b : Bool) := if b then eighthRoot else 1

private theorem outside (q : A) (g : Gate A) (hg : q ∉ g.support) (m : Bool → ℂ)
    (ψ : Ket A) : g.act (fun x => m (x q) * ψ x) = fun x => m (x q) * g.act ψ x := by
  funext x
  cases g with
  | H j =>
    have h : q ≠ j := by simpa [Gate.support] using hg
    simp only [Gate.act,Slots.H,Function.update_of_ne h]
    ring
  | S j | T j => simp only [Gate.act]; ring
  | cnot c t h =>
    have ht : q ≠ t := by simpa [Gate.support] using (show q ∉ ({t} : Finset A) from fun hh => hg (Finset.mem_insert_of_mem hh))
    simp [Gate.act,flipTargets,ht]
  | fanout c qs h =>
    have hn : q ∉ qs := fun hh => hg (Finset.mem_insert_of_mem hh)
    simp [Gate.act,flipTargets,hn]

private theorem sweep_outside (q : A) (gs : List (Gate A)) (hg : ∀ g ∈ gs, q ∉ g.support)
    (m : Bool → ℂ) (ψ : Ket A) :
    sweep gs (fun x => m (x q) * ψ x) = fun x => m (x q) * sweep gs ψ x := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [sweep_cons,outside q g (hg g (by simp)),ih (fun a h => hg a (by simp [h]))]
    rfl

/-- Move the T phases of a disjoint layer past its Clifford gates. -/
private theorem split_sweep (b : A → Bool) (gs : List (Gate A))
    (dis : gs.Pairwise fun g h => Disjoint g.support h.support) (ψ : Ket A) (x : Bits A) :
    sweep (gs.filter (keep b)) ψ x =
      ((gs.filterMap tWire).map (fun q => rot (b q && x q))).prod *
        sweep (gs.filter (keep (fun _ => false))) ψ x := by
  induction gs generalizing ψ with
  | nil => simp
  | cons g gs ih =>
    have tail := ih dis.of_cons
    cases g with
    | H q | S q | cnot c t h | fanout c qs h =>
      simpa [List.filter_cons,List.filterMap_cons,keep,tWire,sweep_cons] using tail (_)
    | T q =>
      have notin : ∀ g ∈ gs.filter (keep b), q ∉ g.support := fun g hg =>
        Finset.disjoint_left.mp ((List.pairwise_cons.mp dis).1 _ (List.mem_filter.mp hg).1)
          (by simp [Gate.support])
      cases hb : b q with
      | false => simpa [List.filter_cons,keep,tWire,hb,rot] using tail ψ
      | true =>
        simp only [List.filter_cons,keep,tWire,Option.elim_some,hb,ite_true,Bool.false_eq_true,
          ite_false,List.filterMap_cons,List.map_cons,List.prod_cons,sweep_cons,Bool.true_and]
        change sweep (gs.filter (keep b)) (fun y => rot (y q) * ψ y) x = _
        rw [sweep_outside q _ notin rot ψ]
        dsimp only
        rw [tail]
        ring

variable [Fintype A] [Fintype F]

abbrev Aux (label : A → F) (l : Layer A) := PhaseLayer.Work (rows label l)

noncomputable def clock (label : A → F) (l : Layer A) : Program ((A ⊕ F) ⊕ Aux label l) :=
  let cliff := parallel [selected (fun _ => false) l] ([] : Program F)
  parallel cliff [] ++ PhaseLayer.compile (rows label l) (fun _ => .T)

omit [DecidableEq F] [Fintype A] [Fintype F] in
private theorem phase_factor (label : A → F) (l : Layer A) (v : Bits (A ⊕ F)) :
    PhaseLayer.factor (fun _ => .T) (values (rows label l) v) =
      ((ts l).map fun q => rot (v (.inr (label q)) && v (.inl q))).prod := by
  unfold PhaseLayer.factor
  rw [← List.prod_ofFn, List.ofFn_eq_map]
  have h := congrArg (List.map (fun q => rot (v (.inr (label q)) && v (.inl q)))) (List.map_get_finRange (ts l))
  simp only [List.map_map,Function.comp_def] at h
  rw [← h]
  congr 2
  funext i
  simp [rows,values,eval,rot,PhaseLayer.Kind.factor,PhaseLayer.Kind.root,Bool.and_comm]

theorem clock_sector (label : A → F) (l : Layer A) (b : F → Bool) (ψ : Ket A) :
    run (clock label l) (cleanInput (tensor ψ (NativeBank.basis b))) =
      cleanInput (tensor (sweep (selected (b ∘ label) l).gates ψ) (NativeBank.basis b)) := by
  rw [clock,run_append,logical_action,parallel_run,run_nil,run_singleton,PhaseLayer.exact_action]
  apply congrArg cleanInput
  funext v
  rw [phase_factor]
  by_cases hb : v ∘ Sum.inr = b
  · rw [← hb]
    change _ = sweep (l.gates.filter _) ψ (v ∘ Sum.inl) * _
    rw [split_sweep _ _ l.disjoint]
    simp [tensor,NativeBank.basis,selected,ts]
  · simp [tensor,NativeBank.basis,hb]

theorem clock_cost (label : A → F) (l : Layer A) :
    depth (clock label l) ≤ 474 ∧ Fintype.card (Aux label l) ≤ 8*(ts l).length := by
  have h : ∀ i, degreeLE (rows label l i) 2 := by simp [rows,degreeLE]
  obtain ⟨dep,wid⟩ := resources (rows label l) 2 h
  constructor
  · simp only [clock,depth,List.length_append,PhaseLayer.compile,PhaseLayer.core,List.length_map,
      parallel,List.map_nil,List.length_nil,List.length_cons] at *
    omega
  · simp [rows,controls] at wid ⊢
    omega

/-- Reuse the logical flag register at every clock. Each clock's scratch is private. -/
abbrev Work (label : A → F) : Program A → Type
  | [] => Empty
  | l::p => Aux label l ⊕ Work label p

noncomputable instance workFin (label : A → F) : (p : Program A) → Fintype (Work label p)
  | [] => inferInstanceAs (Fintype Empty)
  | l::p => letI := workFin label p; inferInstanceAs (Fintype (Aux label l ⊕ Work label p))

noncomputable instance workDec (label : A → F) : (p : Program A) → DecidableEq (Work label p)
  | [] => inferInstanceAs (DecidableEq Empty)
  | l::p => letI := workDec label p; inferInstanceAs (DecidableEq (Aux label l ⊕ Work label p))

noncomputable def compile (label : A → F) : (p : Program A) → Program ((A ⊕ F) ⊕ Work label p)
  | [] => []
  | l::p => onSharedData (clock label l) (compile label p)

noncomputable def clockAction (label : A → F) (l : Layer A) (φ : Ket (A ⊕ F)) : Ket (A ⊕ F) :=
  fun v => PhaseLayer.factor (fun _ => .T) (values (rows label l) v) *
    run (parallel [selected (fun _ => false) l] ([] : Program F)) φ v

theorem clock_exact (label : A → F) (l : Layer A) (φ : Ket (A ⊕ F)) :
    run (clock label l) (cleanInput φ) = cleanInput (clockAction label l φ) := by
  rw [clock,run_append,logical_action,PhaseLayer.exact_action]; rfl

noncomputable def action (label : A → F) : Program A → Ket (A ⊕ F) → Ket (A ⊕ F)
  | [], φ => φ
  | l::p, φ => action label p (clockAction label l φ)

theorem compile_exact (label : A → F) (p : Program A) (φ : Ket (A ⊕ F)) :
    run (compile label p) (cleanInput φ) = cleanInput (action label p φ) := by
  induction p generalizing φ with
  | nil => rfl
  | cons l p ih => exact onSharedData_exact _ _ _ _ (clock_exact label l) ih φ

theorem action_sector (label : A → F) (p : Program A) (b : F → Bool) (ψ : Ket A) :
    action label p (tensor ψ (NativeBank.basis b)) =
      tensor (run (p.map (selected (b ∘ label))) ψ) (NativeBank.basis b) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    have h := clock_sector label l b ψ
    rw [clock_exact] at h
    have eq : clockAction label l (tensor ψ (NativeBank.basis b)) =
        tensor (sweep (selected (b ∘ label) l).gates ψ) (NativeBank.basis b) := by
      funext v
      simpa [cleanInput,Function.comp_def] using congrFun h (Sum.elim v (fun _ => false))
    rw [action,eq,ih]; rfl

/-- Native depth overhead per source tick and scratch overhead per T occurrence. -/
theorem compile_cost (label : A → F) (p : Program A) :
    depth (compile label p) ≤ 474*p.length ∧
      Fintype.card (Work label p) ≤ 8*(p.map fun l => (ts l).length).sum := by
  induction p with
  | nil => simp [compile,depth]
  | cons l p ih =>
    obtain ⟨dep,wid⟩ := clock_cost label l
    constructor
    · rw [compile,onSharedData_depth,List.length_cons,Nat.mul_succ]
      omega
    · change Fintype.card (Aux label l ⊕ Work label p) ≤ _
      rw [Fintype.card_sum,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add wid ih.2

omit [Fintype A] in
theorem all_one (l : Layer A) : selected (fun _ => true) l = l := by
  cases l with
  | mk gs dis =>
    have h : gs.filter (keep fun _ => true) = gs := List.filter_eq_self.mpr (fun g _ => by cases g <;> rfl)
    simp [selected,h]

end DepthReduction.Circuit.FlagEncoding
