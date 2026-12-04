module

public import DepthReduction.Efficient.FastCubicStage

/-! # Disjoint parity-controlled transpositions in one T clock

Each pair uses two CNOTs around a simultaneous quadratic write. The
write adds the product of the pair's difference bit and the parity of
its controls.
-/

@[expose] public section

namespace DepthReduction.Efficient.ControlledSwap

open Bank Circuit CoherentWrite CubicStage

variable {C D : Type}

abbrev Raw (C D : Type) := (C ⊕ D) ⊕ D

def rows (controls : D → List C) (j : D) : Poly (C ⊕ D) :=
  Bank.mul (lit (.inr j)) ((controls j).map (fun c => [.inl c]))

theorem rows_degree (controls : D → List C) (j : D) : degreeLE (rows controls j) 2 := by
  have h : degreeLE ((controls j).map (fun c => [(Sum.inl c : C ⊕ D)])) 1 := by
    simp [degreeLE]
  exact degree_mul (degree_lit _) h

private theorem parity_eval (cs : List C) (x : C ⊕ D → Bool) :
    eval (cs.map (fun c => [Sum.inl c])) x = Junction.parity ((cs.map (x ∘ Sum.inl))) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simpa [eval, Junction.parity] using congrArg (xor (x (.inl c))) ih

theorem rows_exact (controls : D → List C) (j : D) (x : C ⊕ D → Bool) :
    eval (rows controls j) x = (x (.inr j) && Junction.parity ((controls j).map (x ∘ Sum.inl))) := by
  rw [rows, eval_mul, eval_lit, parity_eval]

def toggle (x : Raw C D → Bool) : Raw C D → Bool :=
  Sum.elim
    (Sum.elim (fun c => x (.inl (.inl c))) (fun j => xor (x (.inl (.inr j))) (x (.inr j))))
    (x ∘ Sum.inr)

def fire (controls : D → List C) (x : Raw C D → Bool) (j : D) : Bool :=
  Junction.parity ((controls j).map (fun c => x (.inl (.inl c))))

/-- On each pair apply the transposition exactly when the local parity fires. -/
def moved (controls : D → List C) (x : Raw C D → Bool) : Raw C D → Bool :=
  Sum.elim
    (Sum.elim (fun c => x (.inl (.inl c)))
      (fun j => if fire controls x j then x (.inr j) else x (.inl (.inr j))))
    (fun j => if fire controls x j then x (.inl (.inr j)) else x (.inr j))

theorem moved_involutive (controls : D → List C) : Function.Involutive (moved controls) := by
  intro x
  have same (j : D) : fire controls (moved controls x) j = fire controls x j := rfl
  funext q
  rcases q with (c | j) | j
  · rfl
  · change (if fire controls (moved controls x) j then moved controls x (.inr j)
        else moved controls x (.inl (.inr j))) = _
    rw [same]
    cases h : fire controls x j <;> simp [moved, h]
  · change (if fire controls (moved controls x) j then moved controls x (.inl (.inr j))
        else moved controls x (.inr j)) = _
    rw [same]
    cases h : fire controls x j <;> simp [moved, h]

def rightTarget : C ⊕ D → Option D := Sum.elim (fun _ => none) some

variable [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D]

/-- A CNOT from the left endpoint to the right endpoint of every pair. -/
noncomputable def links : Layer (Raw C D) :=
  (Scatter.layer (rightTarget (C := C) (D := D))).rename (Equiv.sumComm D (C ⊕ D)).toEmbedding

theorem links_action (ψ : Ket (Raw C D)) : run [links] ψ = fun x => ψ (toggle x) := by
  let e := Equiv.sumComm D (C ⊕ D)
  let φ := relabel e.symm ψ
  have recover : relabel e φ = ψ := by
    funext x
    simp [φ, relabel, Function.comp_def]
  change run ([Scatter.layer rightTarget].map (Layer.rename e.toEmbedding)) ψ = _
  conv_lhs => rw [← recover, rename_run]
  funext x
  change sweep (Scatter.layer rightTarget).gates φ (x ∘ e) = _
  rw [Scatter.layer_act]
  apply congrArg ψ
  funext i
  rcases i with (c | r) | l <;> simp [rightTarget, toggle, Scatter.copyWord, e, Function.comp_def]

theorem links_clifford : GeneralClifford.IsClifford ([links] : Program (Raw C D)) :=
  map_clifford _ (scatter_clifford _)

omit [DecidableEq C] [Fintype C] in
private theorem moved_compose (controls : D → List C) (x : Raw C D → Bool) :
    toggle (move (values (rows controls)) CoherentWrite.controls (toggle x)) = moved controls x := by
  let y := move (values (rows controls)) CoherentWrite.controls (toggle x)
  have right (j : D) : y (.inl (.inr j)) = xor (x (.inl (.inr j))) (x (.inr j)) := rfl
  have left (j : D) : y (.inr j) =
      xor (x (.inr j)) (xor (x (.inl (.inr j))) (x (.inr j)) && fire controls x j) := by
    simp [y, move, CoherentWrite.controls, values, rows_exact, toggle, fire, Function.comp_def]
  funext q
  rcases q with (c | j) | j
  · rfl
  · change xor (y (.inl (.inr j))) (y (.inr j)) = _
    rw [right, left]
    change xor _ _ = if fire controls x j then _ else _
    cases fire controls x j <;> cases x (.inl (.inr j)) <;> cases x (.inr j) <;> rfl
  · change y (.inr j) = _
    rw [left]
    change xor _ _ = if fire controls x j then _ else _
    cases fire controls x j <;> cases x (.inl (.inr j)) <;> cases x (.inr j) <;> rfl

abbrev Work (controls : D → List C) := Fast.WriteWork (rows controls)

noncomputable def paddedLinks (controls : D → List C) : Program (Raw C D ⊕ Work controls) :=
  parallel [links] []

noncomputable def compile (controls : D → List C) : Program (Raw C D ⊕ Work controls) :=
  paddedLinks controls ++ Fast.write (rows controls) ++ paddedLinks controls

theorem exact_action (controls : D → List C) (ψ : Ket (Raw C D)) :
    run (compile controls) (cleanInput ψ) = cleanInput (fun x => ψ (moved controls x)) := by
  simp only [compile, paddedLinks, run_append, logical_action, links_action,
    Fast.write_exact _ (rows_degree controls), moved_compose]

theorem compile_depth (controls : D → List C) : depth (compile controls) = 13 := by
  have h := Fast.write_depth (rows controls)
  simpa only [compile, paddedLinks, parallel, depth, List.length_append, List.length_cons,
    List.map_nil, List.length_nil] using congrArg (fun d => 1 + d + 1) h

omit [DecidableEq C] [DecidableEq D] [Fintype C] in
theorem work_width (controls : D → List C) :
    Fintype.card (Work controls) ≤ 196 *
      (CoherentWrite.controls.map fun j => (controls j).length).sum := by
  simpa [rows, Bank.mul, Bank.lit] using Fast.write_width (rows controls)

theorem uncompute (controls : D → List C) (ψ : Ket (Raw C D)) :
    run (compile controls ++ compile controls) (cleanInput ψ) = cleanInput ψ := by
  rw [run_append, exact_action, exact_action]
  apply congrArg cleanInput
  funext w
  exact congrArg ψ (moved_involutive controls w)

noncomputable def before (controls : D → List C) : Program (Raw C D ⊕ Work controls) :=
  paddedLinks controls ++ (Fast.front (rows controls) ++ Fast.before (writePoly (rows controls)))

noncomputable def clock (controls : D → List C) : Layer (Raw C D ⊕ Work controls) :=
  Fast.clock (writePoly (rows controls))

noncomputable def after (controls : D → List C) : Program (Raw C D ⊕ Work controls) :=
  (Fast.after (writePoly (rows controls)) ++ Fast.back (rows controls)) ++ paddedLinks controls

theorem compile_split (controls : D → List C) :
    compile controls = before controls ++ [clock controls] ++ after controls := by
  simp [compile, before, clock, after, Fast.write_split, List.append_assoc]

private theorem padded_clifford (controls : D → List C) :
    GeneralClifford.IsClifford (paddedLinks controls) :=
  clifford_parallel _ _ links_clifford (by simp [GeneralClifford.IsClifford])

theorem before_clifford (controls : D → List C) : GeneralClifford.IsClifford (before controls) :=
  clifford_append (padded_clifford _) (Fast.write_before_clifford _)

theorem after_clifford (controls : D → List C) : GeneralClifford.IsClifford (after controls) :=
  clifford_append (Fast.write_after_clifford _) (padded_clifford _)

omit [Fintype C] in
theorem clock_only_T (controls : D → List C) (g : Gate (Raw C D ⊕ Work controls))
    (hg : g ∈ (clock controls).gates) : ∃ i, g = .T i :=
  Fast.clock_only_T _ g hg

end DepthReduction.Efficient.ControlledSwap
