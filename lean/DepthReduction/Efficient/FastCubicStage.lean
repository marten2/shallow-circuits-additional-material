module

public import DepthReduction.Efficient.CubicStage
public import DepthReduction.LinearWriteFast

/-! # A fused cubic phase clock

Keep the private literal copies live while the T clock runs. A three-clock
fanin reads their parities on both sides of that clock, so only one load
and unload are needed for the whole bank.
-/

@[expose] public section

namespace DepthReduction.Efficient.CubicStage.Fast

open Bank Circuit CoherentWrite LinearWriteFast

variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

abbrev Register (rs : B → List A) := (A ⊕ B) ⊕ Ports rs

def source (rs : B → List A) (i : Ports rs) : Option (A ⊕ B) :=
  some (.inl ((rs i.1).get i.2))

noncomputable def load (rs : B → List A) : Layer (Register rs) :=
  Scatter.layer (source rs)

noncomputable def mix (rs : B → List A) : Program (Register rs) :=
  place A (Sigma.fst : Ports rs → B)

noncomputable def phaseClock (rs : B → List A) : Layer (Register rs) :=
  parallelLayer (PhaseLayer.layer (A := A) (fun _ : B => .T)) idle

noncomputable def tape (rs : B → List A) : Program (Register rs) :=
  ([load rs] ++ mix rs) ++ [phaseClock rs] ++ (mix rs ++ [load rs])

theorem tape_depth (rs : B → List A) : depth (tape rs) = 9 := by
  have h := place_depth (A := A) (Sigma.fst : Ports rs → B)
  simp only [tape, mix, depth, List.length_append, List.length_cons, List.length_nil] at *
  omega

omit [Fintype A] in
private theorem phaseClock_action (rs : B → List A) (ψ : Ket (Register rs))
    (x : Register rs → Bool) :
    sweep (phaseClock rs).gates ψ x =
      PhaseLayer.factor (fun _ : B => .T) (fun b => x (.inl (.inr b))) * ψ x := by
  let p := [PhaseLayer.layer (A := A) (fun _ : B => .T)]
  have h := congrFun (Spectator.parallel_slice p ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
  have e : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  simp only [p, parallel, List.map_nil, run_singleton, PhaseLayer.layer_action, Spectator.slice] at h
  rw [e] at h
  simpa only [phaseClock, Function.comp_def] using h

omit [DecidableEq A] [Fintype A] in
private theorem mix_involutive (rs : B → List A) :
    Function.Involutive (placeWord (A := A) (Sigma.fst : Ports rs → B)) := by
  intro x
  funext q
  rcases q with (a | b) | i <;> simp [placeWord, Function.comp_apply]

theorem tape_exact (rs : B → List A) (ψ : Ket A) :
    run (tape rs) (cleanInput (cleanInput ψ)) =
      cleanInput (cleanInput (fun x => PhaseLayer.factor (fun _ : B => .T) (rowValues rs x) * ψ x)) := by
  simp only [tape, load, mix, run_append, run_singleton, place_action]
  funext x
  rw [Scatter.layer_act, phaseClock_action, Scatter.layer_act]
  have back := mix_involutive rs (Scatter.copyWord (source rs) x)
  change placeWord (Sigma.fst : Ports rs → B)
    (placeWord (Sigma.fst : Ports rs → B) (Scatter.copyWord (source rs) x)) = _ at back
  rw [back, Scatter.copy_twice]
  by_cases hs : ∀ i, x (.inr i) = false
  · by_cases ht : ∀ b : B, x (.inl (.inr b)) = false
    · have parities : (fun b => placeWord (Sigma.fst : Ports rs → B)
          (Scatter.copyWord (source rs) x) (.inl (.inr b))) =
            rowValues rs (fun a => x (.inl (.inl a))) := by
        funext b
        let v : A → Bool := fun a => x (.inl (.inl a))
        have e : Scatter.copyWord (source rs) x ∘ Sum.inr =
            fun i : Ports rs => v ((rs i.1).get i.2) := by
          funext i
          simp [Scatter.copyWord, source, hs, v]
        change xor (Scatter.copyWord (source rs) x (.inl (.inr b)))
          (parityAt Sigma.fst (Scatter.copyWord (source rs) x ∘ Sum.inr) b) = rowValues rs v b
        rw [e, parityAt_rows rs v b]
        simp [Scatter.copyWord, ht, Function.comp_apply]
      rw [parities]
      simp [cleanInput, hs, ht, Function.comp_def]
    · simp [cleanInput, hs, ht, Function.comp_apply]
  · simp [cleanInput, hs]

omit [Fintype A] in
theorem phaseClock_only_T (rs : B → List A) (g : Gate (Register rs))
    (hg : g ∈ (phaseClock rs).gates) : ∃ i, g = .T i := by
  simp only [phaseClock, parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil] at hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  exact ⟨_, rfl⟩

variable {D : Type} [DecidableEq D] [Fintype D]

private theorem uniform_only_H (g : Gate D) (hg : g ∈ (SignedCube.uniformLayer (A := D)).gates) :
    ∃ d, g = .H d := by
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hg
  exact ⟨d, rfl⟩

private theorem uniform_clifford :
    GeneralClifford.IsClifford [SignedCube.uniformLayer (A := D)] := by
  intro l hl g hg i
  rw [List.mem_singleton.mp hl] at hg
  obtain ⟨d, rfl⟩ := uniform_only_H g hg
  simp

omit [Fintype D] in
private theorem reversed_clifford {l : Layer D} (hl : GeneralClifford.IsClifford [l]) :
    GeneralClifford.IsClifford [Inverse.reversed l] := by
  intro k hk g hg i
  rw [List.mem_singleton.mp hk] at hg
  exact hl l (by simp) g (List.mem_reverse.mp hg) i

private theorem fanin_clifford (target : D → B) :
    GeneralClifford.IsClifford (fanin target) := by
  have h : GeneralClifford.IsClifford [faninBoundary B D] :=
    clifford_parallel [_] [_] uniform_clifford (reversed_clifford uniform_clifford)
  exact clifford_append h (clifford_append (scatter_clifford _) (reversed_clifford h))

omit [Fintype A] in
private theorem mix_clifford (rs : B → List A) : GeneralClifford.IsClifford (mix rs) :=
  map_clifford _ (clifford_parallel [] _ (by simp [GeneralClifford.IsClifford]) (fanin_clifford _))

theorem tape_before_clifford (rs : B → List A) :
    GeneralClifford.IsClifford ([load rs] ++ mix rs) :=
  clifford_append (scatter_clifford _) (mix_clifford rs)

theorem tape_after_clifford (rs : B → List A) :
    GeneralClifford.IsClifford (mix rs ++ [load rs]) :=
  clifford_append (mix_clifford rs) (scatter_clifford _)

section Cubic

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
def lists (p : Poly A) (i : Index p) : List A :=
  ((terms p).get i.1).inputs.head?.join.getD []

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
private theorem term_homogeneous (p : Poly A) (hn : ∀ t ∈ p, t ≠ [])
    (t : Factory.PhaseTerm (Option (List A))) (ht : t ∈ terms p) :
    ∃ as, t.inputs = [some as] := by
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  have ne := hn u hu
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩
  · exact (ne rfl).elim
  all_goals simp [monomialTerms, singletonTerm] at hm
  all_goals aesop

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
private theorem values_lists (p : Poly A) (hn : ∀ t ∈ p, t ≠ []) (x : A → Bool) :
    rowValues (lists p) x = CoherentWrite.values (rows p) x := by
  funext i
  obtain ⟨as, ha⟩ := term_homogeneous p hn _ (List.get_mem (terms p) i.1)
  have h₁ : lists p i = as := by
    unfold lists
    rw [ha]
    rfl
  have h₂ : rows p i = as.map (fun a => [a]) := by
    change Factory.substitute parityRow ((terms p).get i.1).inputs = _
    rw [ha]
    simp [Factory.substitute, parityRow, Bank.mul]
  rw [rowValues,h₁,CoherentWrite.values,h₂]
  clear ha h₁ h₂
  induction as with
  | nil => rfl
  | cons a as ih => simpa [Junction.parity, Bank.eval] using congrArg (xor (x a)) ih

abbrev Work (p : Poly A) := Index p ⊕ Ports (lists p)

noncomputable def compile (p : Poly A) : Program (A ⊕ Work p) :=
  (tape (lists p)).map (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

theorem exact_action (p : Poly A) (hd : degreeLE p 3) (hn : ∀ t ∈ p, t ≠ []) (ψ : Ket A) :
    run (compile p) (cleanInput ψ) = cleanInput (NativeBank.action p ψ) := by
  rw [compile, ← nested_input (A := Index p) (B := Ports (lists p)) ψ, rename_run, tape_exact, nested_input]
  apply congrArg cleanInput
  funext x
  rw [values_lists p hn]
  change PhaseLayer.factor (fun _ => .T) (CoherentWrite.values (rows p) x) * ψ x =
    Slots.phase (eval p x) * ψ x
  rw [rows, Factory.phaseRows_exact, terms_exact p hd]
  cases h : eval p x
  · simp [Slots.phase]
  · change eighthRoot ^ 4 * ψ x = -1 * ψ x
    rw [root_four]

theorem compile_depth (p : Poly A) : depth (compile p) = 9 := by
  simpa [compile, depth] using tape_depth (lists p)

noncomputable def before (p : Poly A) : Program (A ⊕ Work p) :=
  ([load (lists p)] ++ mix (lists p)).map (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

noncomputable def after (p : Poly A) : Program (A ⊕ Work p) :=
  (mix (lists p) ++ [load (lists p)]).map (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

noncomputable def clock (p : Poly A) : Layer (A ⊕ Work p) :=
  (phaseClock (lists p)).rename (Equiv.sumAssoc _ _ _).toEmbedding

theorem compile_split (p : Poly A) : compile p = before p ++ [clock p] ++ after p := by
  simp [compile, tape, before, after, clock]

theorem before_clifford (p : Poly A) : GeneralClifford.IsClifford (before p) :=
  map_clifford _ (tape_before_clifford (lists p))

theorem after_clifford (p : Poly A) : GeneralClifford.IsClifford (after p) :=
  map_clifford _ (tape_after_clifford (lists p))

omit [Fintype A] in
theorem clock_only_T (p : Poly A) (g : Gate (A ⊕ Work p)) (hg : g ∈ (clock p).gates) :
    ∃ i, g = .T i := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, rfl⟩ := phaseClock_only_T (lists p) f hf
  exact ⟨_, rfl⟩

omit [DecidableEq A] [Fintype A] in
private theorem lists_length (p : Poly A) (i : Index p) : (lists p i).length ≤ 3 := by
  obtain ⟨o,ho,hw⟩ := inputs_of_term _ (List.get_mem (terms p) i.1)
  unfold lists
  rw [ho]
  cases o with
  | none => simp
  | some as => simpa [parityRow] using hw

omit [DecidableEq A] [Fintype A] in
theorem width_bound (p : Poly A) : Fintype.card (Work p) ≤ 196 * p.length := by
  have h : Fintype.card (Ports (lists p)) ≤ Fintype.card (Index p) * 3 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hs := Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Index p => 3)
      (fun i _ => lists_length p i)
    simpa using hs
  have hi := index_width p
  simp only [Fintype.card_sum]
  omega

end Cubic

section Quadratic

variable {C : Type} [DecidableEq C] [Fintype C]

abbrev WriteWork (ps : C → Poly A) := Work (writePoly ps)

noncomputable def front (ps : C → Poly A) : Program ((A ⊕ C) ⊕ WriteWork ps) :=
  parallel [boundary controls (Finset.nodup_toList Finset.univ)] []

noncomputable def back (ps : C → Poly A) : Program ((A ⊕ C) ⊕ WriteWork ps) :=
  parallel [boundary controls.reverse (List.nodup_reverse.mpr (Finset.nodup_toList Finset.univ))] []

noncomputable def write (ps : C → Poly A) : Program ((A ⊕ C) ⊕ WriteWork ps) :=
  front ps ++ compile (writePoly ps) ++ back ps

omit [DecidableEq A] [Fintype A] [DecidableEq C] in
private theorem writePoly_nonempty (ps : C → Poly A) : ∀ t ∈ writePoly ps, t ≠ [] := by
  intro t ht
  obtain ⟨p,hp,hm⟩ := List.mem_flatten.mp ht
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
  simp

theorem write_exact (ps : C → Poly A) (hd : ∀ b, degreeLE (ps b) 2) (ψ : Ket (A ⊕ C)) :
    run (write ps) (cleanInput ψ) =
      cleanInput (fun x => ψ (move (values ps) controls x)) := by
  have h := CoherentWrite.write_exact ps ψ
  simp only [CoherentWrite.compile, run_append, logical_action, NativeBank.compile_exact] at h
  simp only [write, front, back, run_append, logical_action,
    exact_action _ (CoherentWrite.write_degree ps 2 hd _) (writePoly_nonempty ps)]
  apply congrArg cleanInput
  funext x
  have e := congrFun h (Sum.elim x (fun _ => false))
  simpa [cleanInput, Function.comp_def] using e

theorem write_depth (ps : C → Poly A) : depth (write ps) = 11 := by
  have h := compile_depth (writePoly ps)
  simp only [write, front, back, depth, parallel, List.length_append, List.length_cons,
    List.map_nil, List.length_nil] at *
  omega

theorem write_split (ps : C → Poly A) :
    write ps = (front ps ++ before (writePoly ps)) ++ [clock (writePoly ps)] ++
      (after (writePoly ps) ++ back ps) := by
  simp [write, compile_split, List.append_assoc]

theorem write_before_clifford (ps : C → Poly A) :
    GeneralClifford.IsClifford (front ps ++ before (writePoly ps)) := by
  refine clifford_append ?_ (before_clifford _)
  apply clifford_parallel _ _ (boundary_clifford _ _)
  simp [GeneralClifford.IsClifford]

theorem write_after_clifford (ps : C → Poly A) :
    GeneralClifford.IsClifford (after (writePoly ps) ++ back ps) := by
  refine clifford_append (after_clifford _) ?_
  apply clifford_parallel _ _ (boundary_clifford _ _)
  simp [GeneralClifford.IsClifford]

omit [DecidableEq A] [Fintype A] [DecidableEq C] in
theorem write_width (ps : C → Poly A) :
    Fintype.card (WriteWork ps) ≤ 196 * (controls.map (fun j => (ps j).length)).sum := by
  simpa only [WriteWork, writePoly, CoherentWrite.write_sites] using width_bound (writePoly ps)

end Quadratic

end DepthReduction.Efficient.CubicStage.Fast
