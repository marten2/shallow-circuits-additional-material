module

public import DepthReduction.Efficient.FactoryPhaseRows
public import DepthReduction.GeneralClifford

/-! # Cubic Boolean signs in one T clock

Each monomial is expanded into phases on affine parities. The even and
negative coefficients use separate clean copies of those parities, so all
T gates occupy the same clock. The surrounding writes are Clifford.
-/

@[expose] public section

namespace DepthReduction.Efficient.CubicStage

open Bank Circuit

variable {A : Type*}

/-- An affine parity: `none` means the constant one. -/
def parityRow : Option (List A) → Poly A
  | none => [[]]
  | some as => as.map fun a => [a]

private theorem parity_degree (o : Option (List A)) : degreeLE (parityRow o) 1 := by
  cases o <;> simp [parityRow, degreeLE]

def singletonTerm (c : ℕ) (o : Option (List A)) : Factory.PhaseTerm (Option (List A)) :=
  ⟨c, [o], Factory.coefficientCost c⟩

/-- Inclusion-exclusion for a sign on up to three literals, modulo eight. -/
def monomialTerms : List A → List (Factory.PhaseTerm (Option (List A)))
  | [] => [singletonTerm 4 none]
  | [a] => [singletonTerm 4 (some [a])]
  | [a,b] => [singletonTerm 2 (some [a]), singletonTerm 2 (some [b]), singletonTerm 6 (some [a,b])]
  | [a,b,c] => [singletonTerm 1 (some [a]), singletonTerm 1 (some [b]), singletonTerm 1 (some [c]),
      singletonTerm 7 (some [a,b]), singletonTerm 7 (some [a,c]), singletonTerm 7 (some [b,c]),
      singletonTerm 1 (some [a,b,c])]
  | _ => []

theorem monomial_exact (t : List A) (x : A → Bool) (ht : t.length ≤ 3) :
    Factory.evaluatePhase (monomialTerms t) (fun o => eval (parityRow o) x) =
      if t.all x then 4 else 0 := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩
  · rfl
  · cases ha : x a <;> simp [Factory.evaluatePhase, monomialTerms, singletonTerm, parityRow, eval, ha]
  · cases ha : x a <;> cases hb : x b <;>
      simp [Factory.evaluatePhase, monomialTerms, singletonTerm, parityRow, eval, ha, hb] <;> decide
  · cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
      simp [Factory.evaluatePhase, monomialTerms, singletonTerm, parityRow, eval, ha, hb, hc] <;> decide
  · simp only [List.length_cons] at ht
    omega

def terms (p : Poly A) := p.flatMap monomialTerms

theorem terms_exact (p : Poly A) (hd : degreeLE p 3) (x : A → Bool) :
    Factory.evaluatePhase (terms p) (fun o => eval (parityRow o) x) =
      if eval p x then 4 else 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have append (s u : List (Factory.PhaseTerm (Option (List A)))) :
        Factory.evaluatePhase (s ++ u) (fun o => eval (parityRow o) x) =
          Factory.evaluatePhase s (fun o => eval (parityRow o) x) +
            Factory.evaluatePhase u (fun o => eval (parityRow o) x) := by
      simp [Factory.evaluatePhase]
    change Factory.evaluatePhase (monomialTerms t ++ terms p) _ = _
    rw [append, monomial_exact t x (hd t (by simp)),
      ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))]
    change _ = if xor (t.all x) (eval p x) then 4 else 0
    cases t.all x <;> cases eval p x <;> decide

abbrev Index (p : Poly A) := Factory.PhaseRowsIndex (terms p)

def rows (p : Poly A) : Index p → Poly A := Factory.phaseRows (terms p) parityRow

theorem inputs_of_term (t : Factory.PhaseTerm (Option (List A))) (ht : t ∈ terms p) :
    ∃ o, t.inputs = [o] ∧ (parityRow o).length ≤ 3 := by
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp ht
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩ <;>
    simp [monomialTerms, singletonTerm] at hu
  all_goals aesop (add simp parityRow)

theorem rows_degree (p : Poly A) (i : Index p) : degreeLE (rows p i) 1 := by
  apply Factory.phaseRows_degree (terms p) parityRow 1 parity_degree
  intro t ht
  obtain ⟨o, ho, _⟩ := inputs_of_term t ht
  simp [ho]

theorem rows_length (p : Poly A) (i : Index p) : (rows p i).length ≤ 3 := by
  obtain ⟨o, ho, hl⟩ := inputs_of_term _ (List.get_mem (terms p) i.1)
  change (Factory.substitute parityRow ((terms p).get i.1).inputs).length ≤ 3
  rw [ho]
  simpa [Factory.substitute, Bank.mul] using hl

private theorem terms_length (p : Poly A) : (terms p).length ≤ p.length * 7 := by
  apply Bank.flatten_bound
  rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩) _
  all_goals simp [monomialTerms]

theorem index_width (p : Poly A) : Fintype.card (Index p) ≤ 49 * p.length := by
  unfold Index Factory.PhaseRowsIndex
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h : ∑ i : Fin (terms p).length, ((terms p).get i).coefficient % 8 ≤
      ∑ _ : Fin (terms p).length, 7 := by
    exact Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hb : ∑ i : Fin (terms p).length, ((terms p).get i).coefficient % 8 ≤ (terms p).length * 7 := by
    simpa using h
  have ht := terms_length p
  omega

variable [DecidableEq A] [Fintype A]

abbrev Work (p : Poly A) := PhaseLayer.Work (rows p)

noncomputable def compile (p : Poly A) : Program (A ⊕ Work p) :=
  PhaseLayer.compile (rows p) (fun _ => .T)

theorem exact_action (p : Poly A) (hd : degreeLE p 3) (ψ : Ket A) :
    run (compile p) (cleanInput ψ) = cleanInput (NativeBank.action p ψ) := by
  rw [compile, PhaseLayer.exact_action]
  apply congrArg cleanInput
  funext x
  change PhaseLayer.factor (fun _ => .T) (CoherentWrite.values (rows p) x) * ψ x =
    Slots.phase (eval p x) * ψ x
  rw [rows, Factory.phaseRows_exact, terms_exact p hd]
  cases h : eval p x
  · simp [Slots.phase]
  · change eighthRoot ^ 4 * ψ x = -1 * ψ x
    rw [root_four]

theorem depth_bound (p : Poly A) : depth (compile p) ≤ 15 :=
  PhaseLayer.depth_bound _ _ (rows_degree p)

omit [Fintype A] [DecidableEq A] in
theorem width_bound (p : Poly A) : Fintype.card (Work p) ≤ 784 * p.length := by
  have w := NativeBank.work_width _ 2 (CoherentWrite.write_degree (rows p) 1 (rows_degree p) CoherentWrite.controls)
  rw [CoherentWrite.write_sites] at w
  have h (bs : List (Index p)) : (bs.map (fun j => (rows p j).length)).sum ≤ bs.length * 3 := by
    induction bs with
    | nil => simp
    | cons j js ih =>
      simpa [Nat.add_mul, Nat.add_comm] using Nat.add_le_add (rows_length p j) ih
  have hc : (CoherentWrite.controls (B := Index p)).length = Fintype.card (Index p) := by
    simp [CoherentWrite.controls]
  have hs := h (CoherentWrite.controls (B := Index p))
  rw [hc] at hs
  have hi := index_width p
  simp only [Fintype.card_sum]
  omega

section Clifford

open GeneralClifford
variable {B : Type*} {D : Type*} [DecidableEq B] [DecidableEq D]

private theorem renamed_gate_clifford (e : B ↪ D) {g : Gate B}
    (h : ∀ i, g ≠ .T i) : ∀ i, g.rename e ≠ .T i := by
  cases g with
  | T q => exact (h q rfl).elim
  | _ => simp [Gate.rename]

theorem map_clifford (e : B ↪ D) {p : Program B} (hp : IsClifford p) :
    IsClifford (p.map (Layer.rename e)) := by
  intro l hl g hg
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  exact renamed_gate_clifford e (hp r hr f hf)

theorem clifford_append {p q : Program B} (hp : IsClifford p) (hq : IsClifford q) :
    IsClifford (p ++ q) := by
  intro l hl
  exact (List.mem_append.mp hl).elim (hp l) (hq l)

private theorem clifford_layer {p : Layer B} {q : Layer D}
    (hp : ∀ g ∈ p.gates, ∀ i, g ≠ .T i) (hq : ∀ g ∈ q.gates, ∀ i, g ≠ .T i) :
    ∀ g ∈ (parallelLayer p q).gates, ∀ i, g ≠ .T i := by
  intro g hg
  rcases List.mem_append.mp hg with hl | hr
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
    exact renamed_gate_clifford Function.Embedding.inl (hp f hf)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    exact renamed_gate_clifford Function.Embedding.inr (hq f hf)

theorem clifford_parallel (p : Program B) (q : Program D)
    (hp : IsClifford p) (hq : IsClifford q) : IsClifford (parallel p q) := by
  induction p generalizing q with
  | nil =>
    intro l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    exact clifford_layer (by simp [idle]) (hq r hr)
  | cons p ps ih =>
    have head := hp p (List.mem_cons_self ..)
    have tail : IsClifford ps := fun l hl => hp l (List.mem_cons_of_mem _ hl)
    cases q with
    | nil =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact clifford_layer head (by simp [idle])
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
        exact clifford_layer (tail r hr) (by simp [idle])
    | cons q qs =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact clifford_layer head (hq q (List.mem_cons_self ..))
      · exact ih qs tail (fun r hr => hq r (List.mem_cons_of_mem _ hr)) l hl

private theorem serial_clifford (gs : List (Gate B)) (h : ∀ g ∈ gs, ∀ i, g ≠ .T i) :
    IsClifford (serial gs) := by
  intro l hl g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
  have e : g = f := List.mem_singleton.mp hg
  subst g
  exact h f hf

omit [DecidableEq B] in
private theorem local_clifford (t : List B) (ht : t.length ≤ 2) :
    IsClifford (NativeBank.localProgram t) := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · change IsClifford (serial (xGate () ++ zGate () ++ xGate ()))
    apply serial_clifford
    simp [xGate, zGate]
  · change IsClifford (serial (zGate ()))
    apply serial_clifford
    simp [zGate]
  · change IsClifford (czLayers
      (.inl (.inl ()) : (Unit ⊕ Unit) ⊕ Unit) (.inl (.inr ())) (by simp))
    apply serial_clifford
    simp
  · simp only [List.length_cons] at ht
    omega

omit [DecidableEq B] in
private theorem private_clifford (p : Poly B) (h : degreeLE p 2) :
    IsClifford (NativeBank.privateProgram p) := by
  induction p with
  | nil => simp [NativeBank.privateProgram, IsClifford]
  | cons t p ih =>
    exact clifford_parallel _ _ (local_clifford t (h t (by simp)))
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem scatter_clifford [Fintype B] [Fintype D] (src : D → Option B) :
    IsClifford [Scatter.layer src] := by
  intro l hl g hg i
  rw [List.mem_singleton.mp hl] at hg
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  simp [Scatter.gate]

private theorem bank_clifford [Fintype B] (p : Poly B) (h : degreeLE p 2) :
    IsClifford (NativeBank.compile p) := by
  have nil : IsClifford ([] : Program B) := by simp [IsClifford]
  unfold NativeBank.compile
  apply clifford_append (clifford_append _ (clifford_parallel _ _ nil (private_clifford p h)))
  all_goals exact scatter_clifford _

theorem boundary_clifford (bs : List D) (nd : bs.Nodup) :
    IsClifford [CoherentWrite.boundary (A := B) bs nd] := by
  intro l hl g hg i
  rw [List.mem_singleton.mp hl] at hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  simp

theorem write_clifford [Fintype B] [Fintype D] (ps : D → Poly B)
    (h : ∀ i, degreeLE (ps i) 1) : IsClifford (CoherentWrite.compile ps) := by
  unfold CoherentWrite.compile
  apply clifford_append (clifford_append _ (bank_clifford _ (CoherentWrite.write_degree ps 1 h _)))
  all_goals apply clifford_parallel _ _ (boundary_clifford _ _); simp [IsClifford]

end Clifford

/-- The Clifford exterior computes each phase parity into a private wire. -/
noncomputable def exterior (p : Poly A) : Program (A ⊕ Work p) :=
  (CoherentWrite.compile (rows p)).map (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

/-- The only T clock of the compiled circuit. -/
noncomputable def clock (p : Poly A) : Layer (A ⊕ Work p) :=
  (parallelLayer (PhaseLayer.layer (A := A) (fun _ : Index p => .T)) idle).rename
    (Equiv.sumAssoc _ _ _).toEmbedding

theorem compile_split (p : Poly A) : compile p = exterior p ++ [clock p] ++ exterior p := by
  simp [compile, exterior, clock, PhaseLayer.compile, PhaseLayer.core, parallel]

theorem exterior_clifford (p : Poly A) : GeneralClifford.IsClifford (exterior p) :=
  map_clifford _ (write_clifford (rows p) (rows_degree p))

omit [Fintype A] in
theorem clock_only_T (p : Poly A) (g : Gate (A ⊕ Work p)) (hg : g ∈ (clock p).gates) :
    ∃ i, g = .T i := by
  simp only [clock, Layer.rename, parallelLayer, idle, List.map_nil, List.append_nil] at hg
  obtain ⟨g₁, h₁, rfl⟩ := List.mem_map.mp hg
  obtain ⟨g₂, h₂, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h₂
  exact ⟨_, rfl⟩

section QuadraticWrite

variable {B : Type*} [DecidableEq B] [Fintype B]

noncomputable abbrev writePoly (ps : B → Poly A) := CoherentWrite.polynomial ps CoherentWrite.controls

abbrev WriteWork (ps : B → Poly A) := Work (writePoly ps)

noncomputable def writeFront (ps : B → Poly A) : Program ((A ⊕ B) ⊕ WriteWork ps) :=
  parallel [CoherentWrite.boundary CoherentWrite.controls (Finset.nodup_toList Finset.univ)] []

noncomputable def writeBack (ps : B → Poly A) : Program ((A ⊕ B) ⊕ WriteWork ps) :=
  parallel [CoherentWrite.boundary CoherentWrite.controls.reverse
    (List.nodup_reverse.mpr (Finset.nodup_toList Finset.univ))] []

noncomputable def write (ps : B → Poly A) : Program ((A ⊕ B) ⊕ WriteWork ps) :=
  writeFront ps ++ compile (writePoly ps) ++ writeBack ps

theorem write_exact (ps : B → Poly A) (hd : ∀ b, degreeLE (ps b) 2) (ψ : Ket (A ⊕ B)) :
    run (write ps) (cleanInput ψ) =
      cleanInput (fun x => ψ (CoherentWrite.move (CoherentWrite.values ps) CoherentWrite.controls x)) := by
  have h := CoherentWrite.write_exact ps ψ
  simp only [CoherentWrite.compile, run_append, logical_action, NativeBank.compile_exact] at h
  simp only [write, writeFront, writeBack, run_append, logical_action,
    exact_action _ (CoherentWrite.write_degree ps 2 hd _)]
  apply congrArg cleanInput
  funext x
  have e := congrFun h (Sum.elim x (fun _ => false))
  simpa [cleanInput, Function.comp_def] using e

theorem write_depth (ps : B → Poly A) : depth (write ps) ≤ 17 := by
  have d := depth_bound (writePoly ps)
  simp only [write, writeFront, writeBack, depth, parallel, List.length_append, List.length_cons,
    List.map_nil, List.length_nil] at *
  omega

omit [DecidableEq A] [Fintype A] [DecidableEq B] in
theorem write_width (ps : B → Poly A) :
    Fintype.card (WriteWork ps) ≤ 784 *
      (CoherentWrite.controls.map (fun j => (ps j).length)).sum := by
  simpa only [WriteWork, writePoly, CoherentWrite.write_sites] using width_bound (writePoly ps)

theorem write_split (ps : B → Poly A) :
    write ps = (writeFront ps ++ exterior (writePoly ps)) ++
      [clock (writePoly ps)] ++ (exterior (writePoly ps) ++ writeBack ps) := by
  simp [write, compile_split, List.append_assoc]

theorem write_before_clifford (ps : B → Poly A) :
    GeneralClifford.IsClifford (writeFront ps ++ exterior (writePoly ps)) := by
  refine clifford_append ?_ (exterior_clifford _)
  apply clifford_parallel _ _ (boundary_clifford _ _)
  simp [GeneralClifford.IsClifford]

theorem write_after_clifford (ps : B → Poly A) :
    GeneralClifford.IsClifford (exterior (writePoly ps) ++ writeBack ps) := by
  refine clifford_append (exterior_clifford _) ?_
  apply clifford_parallel _ _ (boundary_clifford _ _)
  simp [GeneralClifford.IsClifford]

end QuadraticWrite

end DepthReduction.Efficient.CubicStage
