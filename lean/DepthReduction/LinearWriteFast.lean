module

public import DepthReduction.GraphPhase
public import DepthReduction.CircuitInverse
public import DepthReduction.SignedCube
public import DepthReduction.Spectator
public import DepthReduction.RoundUndo

/-! # Native fanin and linear writes

Conjugating a layer of disjoint fanout stars by Hadamards reverses every
edge. Copies of the input bits let arbitrary incidence matrices use this
three-clock construction with one loading and one unloading clock.
-/

@[expose] public section

namespace DepthReduction.Circuit.LinearWriteFast
open CoherentWrite Pairing.PreparationUndo

variable {A B E : Type}
variable [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- The parity of the source bits incident to one destination. -/
noncomputable def parityAt (target : E → B) (x : Bits E) (b : B) : Bool :=
  Junction.parity ((Finset.univ.filter (fun e => target e = b)).toList.map x)

/-- Toggle a possibly dirty target by the parity of its incident sources. -/
noncomputable def faninWord (target : E → B) (x : Bits (B ⊕ E)) : Bits (B ⊕ E) :=
  Sum.elim (fun b => xor (x (.inl b)) (parityAt target (x ∘ Sum.inr) b)) (x ∘ Sum.inr)

noncomputable def faninBoundary (B E : Type) [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] : Layer (B ⊕ E) :=
  parallelLayer SignedCube.uniformLayer (Inverse.reversed SignedCube.uniformLayer)

/-- Reverse all edges of a disjoint fanout layer in three native clocks. -/
noncomputable def fanin (target : E → B) : Program (B ⊕ E) :=
  [faninBoundary B E, Scatter.layer (some ∘ target), Inverse.reversed (faninBoundary B E)]

omit [Fintype E] [DecidableEq E] in
private theorem phase_parity (es : List E) (b : Bool) (v : E → Bool) :
    Slots.phase (b && Junction.parity (es.map v)) =
      (es.map fun e => Slots.phase (b && v e)).prod := by
  induction es with
  | nil => simp [Junction.parity,Slots.phase]
  | cons e es ih =>
    change Slots.phase (b && xor (v e) (Junction.parity (es.map v))) =
      Slots.phase (b && v e) * (es.map fun e => Slots.phase (b && v e)).prod
    rw [← ih]
    cases b <;> cases v e <;> cases Junction.parity (es.map v) <;> norm_num [Slots.phase]

omit [Fintype E] [DecidableEq E] in
private theorem sign_parity (s : Finset E) (b : Bool) (v : E → Bool) :
    Slots.phase (b && Junction.parity (s.toList.map v)) = ∏ e ∈ s, Slots.phase (b && v e) := by
  rw [phase_parity,Finset.prod_map_toList]

omit [DecidableEq E] in
private theorem regroup (target : E → B) (x : Bits (B ⊕ E)) :
    (∏ e : E, Slots.phase (x (.inr e) && x (.inl (target e)))) =
      signs (parityAt target) (controls (B := B)) (x ∘ (Equiv.sumComm E B)) := by
  simp only [signs,controls,Finset.prod_map_toList,sign,Function.comp_apply]
  rw [← Finset.prod_fiberwise (Finset.univ : Finset E) target
    (fun e => Slots.phase (x (.inr e) && x (.inl (target e))))]
  apply Finset.prod_congr rfl
  intro b _
  change _ = Slots.phase (x (.inl b) && Junction.parity
    ((Finset.univ.filter (fun e => target e = b)).toList.map (x ∘ Sum.inr)))
  rw [sign_parity]
  apply Finset.prod_congr rfl
  intro e he
  rw [(Finset.mem_filter.mp he).2]
  congr 1
  exact Bool.and_comm _ _

private def leftHad (bs : List B) : List (Gate (B ⊕ E)) :=
  bs.map fun b => .H (.inl b)

private theorem left_conjugate (target : E → B) (ψ : Ket (B ⊕ E)) :
    sweep (leftHad (controls (B := B)).reverse)
      (fun x => signs (parityAt target) (controls (B := B)) (x ∘ Equiv.sumComm E B) *
        sweep (leftHad (controls (B := B))) ψ x) =
      fun x => ψ (faninWord target x) := by
  let e := Equiv.sumComm E B
  let φ := relabel e.symm ψ
  have rel (gs : List B) (v : Ket (E ⊕ B)) :
      relabel e (sweep (had gs) v) = sweep (leftHad gs) (relabel e v) := by
    rw [← rename_sweep]
    congr 1
    simp [had,leftHad,List.map_map,Function.comp_def,e,Gate.rename]
  have cancel : relabel e φ = ψ := by
    funext x
    change ψ ((x ∘ e) ∘ e.symm) = ψ x
    congr 1
    funext q
    simp [Function.comp_apply]
  have diag (v : Ket (E ⊕ B)) :
      relabel e (fun y => signs (parityAt target) (controls (B := B)) y * v y) =
        fun x => signs (parityAt target) (controls (B := B)) (x ∘ e) * relabel e v x := rfl
  have h := congrArg (relabel e) (funext (conjugate (parityAt target) (controls (B := B))
    (Finset.nodup_toList _) φ))
  rw [rel,diag,rel,cancel] at h
  refine h.trans ?_
  funext x
  change ψ (move (parityAt target) controls (x ∘ e) ∘ e.symm) = _
  congr 1
  funext q
  cases q with
  | inl b => simp [e,move,controls,faninWord,Function.comp_def]
  | inr i => rfl

private theorem faninBoundary_gates :
    (faninBoundary B E).gates =
      leftHad (controls (B := B)) ++ had (controls (B := E)).reverse := by
  simp [faninBoundary,parallelLayer,SignedCube.uniformLayer,Inverse.reversed,Layer.rename,
    Gate.rename,leftHad,had,controls,List.map_map,Function.comp_def,List.map_reverse]

private theorem faninBoundary_reflection :
    ∀ g ∈ (faninBoundary B E).gates, Reflection g := by
  intro g hg
  rw [faninBoundary_gates] at hg
  rcases List.mem_append.mp hg with hl | hr
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
    trivial
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
    trivial

theorem fanin_reflection (target : E → B) : reflectionProgram (fanin target) := by
  intro l hl g hg
  simp only [fanin,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact faninBoundary_reflection g hg
  · exact reflection_scatter (some ∘ target) _ (by simp) g hg
  · exact faninBoundary_reflection g (by simpa [Inverse.reversed] using hg)

/-- Exact action on all amplitudes, including arbitrary dirty sources and targets. -/
theorem fanin_action (target : E → B) (ψ : Ket (B ⊕ E)) :
    run (fanin target) ψ = fun x => ψ (faninWord target x) := by
  have undo : (Inverse.reversed (faninBoundary B E)).gates =
      had (controls (B := E)) ++ leftHad (controls (B := B)).reverse := by
    change (faninBoundary B E).gates.reverse = _
    rw [faninBoundary_gates,List.reverse_append]
    simp [had,leftHad,List.map_reverse]
  have ports (φ : Ket (B ⊕ E)) :
      sweep (had (controls (B := E))) (sweep (Scatter.layer (some ∘ target)).gates
        (sweep (had (controls (B := E)).reverse) φ)) =
        fun x => (∏ e : E, Slots.phase (x (.inr e) && x (.inl (target e)))) * φ x :=
    funext (GraphPhase.ports_action target φ)
  simp only [fanin,run_cons,run_nil,faninBoundary_gates,undo,sweep_append,ports,regroup]
  exact left_conjugate target ψ

theorem fanin_depth (target : E → B) : depth (fanin target) = 3 := rfl

omit [DecidableEq E] [Fintype B] in
theorem faninWord_involutive (target : E → B) : Function.Involutive (faninWord target) := by
  intro x
  funext q
  cases q <;> simp [faninWord,Function.comp_def]

theorem fanin_involutive (target : E → B) : Function.Involutive (run (fanin target)) := by
  intro ψ
  rw [fanin_action,fanin_action]
  funext x
  change ψ (faninWord target (faninWord target x)) = ψ x
  rw [faninWord_involutive]

/-- The same fanin with an untouched source register on the left. -/
noncomputable def place (A : Type) [DecidableEq A] (target : E → B) :
    Program ((A ⊕ B) ⊕ E) :=
  (parallel ([] : Program A) (fanin target)).map
    (Layer.rename (Equiv.sumAssoc A B E).symm.toEmbedding)

/-- The computational basis action of a fanin acting on the last two registers. -/
noncomputable def placeWord (target : E → B) (x : Bits ((A ⊕ B) ⊕ E)) :
    Bits ((A ⊕ B) ⊕ E) :=
  Sum.elim (Sum.elim (fun a => x (.inl (.inl a)))
    (fun b => xor (x (.inl (.inr b))) (parityAt target (x ∘ Sum.inr) b))) (x ∘ Sum.inr)

theorem place_action (target : E → B) (ψ : Ket ((A ⊕ B) ⊕ E)) :
    run (place A target) ψ = fun x => ψ (placeWord target x) := by
  let e := (Equiv.sumAssoc A B E).symm
  let φ := relabel e.symm ψ
  have recover : relabel e φ = ψ := by
    funext x
    simp [φ,relabel,Function.comp_def]
  unfold place
  conv_lhs => rw [← recover,rename_run]
  funext x
  let y := x ∘ e
  have split := congrFun (Spectator.parallel_right_slice (fanin target) φ (y ∘ Sum.inl)) (y ∘ Sum.inr)
  have merge : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
    funext q
    cases q <;> rfl
  change run _ φ (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) = _ at split
  rw [merge,fanin_action] at split
  change run _ φ y = _
  rw [split]
  change ψ (Sum.elim (y ∘ Sum.inl) (faninWord target (y ∘ Sum.inr)) ∘ e.symm) = _
  congr 1
  funext q
  rcases q with (a | b) | e <;> rfl

omit [Fintype A] in
theorem place_depth (target : E → B) : depth (place A target) = 3 := by
  simp only [place,depth,List.length_map]
  change depth (parallel ([] : Program A) (fanin target)) = 3
  rw [parallel_depth,fanin_depth]
  rfl

omit [Fintype A] in
theorem place_reflection (target : E → B) : reflectionProgram (place A target) :=
  reflection_rename _ (reflection_parallel reflection_nil (fanin_reflection target))

/-- One temporary port per incidence, with copies loaded and restored in one clock each. -/
noncomputable def compile (source : E → A) (target : E → B) :
    Program ((A ⊕ B) ⊕ E) :=
  let load := Scatter.layer (some ∘ Sum.inl ∘ source)
  [load] ++ place A target ++ [load]

theorem compile_reflection (source : E → A) (target : E → B) :
    reflectionProgram (compile source target) :=
  reflection_append (reflection_append (reflection_scatter _) (place_reflection target))
    (reflection_scatter _)

/-- The resulting triangular XOR on a potentially dirty target register. -/
noncomputable def writeWord (source : E → A) (target : E → B) (x : Bits (A ⊕ B)) :
    Bits (A ⊕ B) :=
  Sum.elim (x ∘ Sum.inl) (fun b => xor (x (.inr b))
    (parityAt target (fun e => x (.inl (source e))) b))

/-- All temporary ports are returned to zero for any logical input state. -/
theorem exact_action (source : E → A) (target : E → B) (ψ : Ket (A ⊕ B)) :
    run (compile source target) (cleanInput ψ) =
      cleanInput (fun x => ψ (writeWord source target x)) := by
  let src : E → Option (A ⊕ B) := some ∘ Sum.inl ∘ source
  change run ([Scatter.layer src] ++ place A target ++ [Scatter.layer src]) _ = _
  simp only [run_append,run_singleton,place_action]
  funext x
  rw [Scatter.layer_act,Scatter.layer_act]
  let z := Scatter.copyWord src (placeWord target (Scatter.copyWord src x))
  change cleanInput ψ z = _
  have port (e : E) : z (.inr e) = x (.inr e) := by
    simp [z,Scatter.copyWord,placeWord,src,Function.comp_apply]
  by_cases hz : ∀ e : E, x (.inr e) = false
  · simp only [cleanInput,port,ite_eq_left hz]
    apply congrArg ψ
    funext q
    cases q with
    | inl a => rfl
    | inr b =>
      simp [z,Scatter.copyWord,placeWord,writeWord,src,Function.comp_def,hz]
  · simp [cleanInput,port,hz]

theorem compile_depth (source : E → A) (target : E → B) :
    depth (compile source target) = 5 := by
  have h := place_depth (A := A) target
  simp only [compile,depth,List.length_append,List.length_cons,List.length_nil] at *
  omega

theorem resources (source : E → A) (target : E → B) :
    Clean (compile source target) (fun ψ x => ψ (writeWord source target x)) ∧
      depth (compile source target) = 5 ∧
      Fintype.card ((A ⊕ B) ⊕ E) = Fintype.card A + Fintype.card B + Fintype.card E :=
  ⟨⟨1,norm_one,fun ψ => by rw [one_smul,exact_action]⟩,compile_depth source target,
    by simp [Fintype.card_sum]⟩

/-- List positions index the incidences, preserving repeated sources. -/
abbrev Ports (rs : B → List A) := Σ b : B, Fin (rs b).length

noncomputable def compileRows (rs : B → List A) : Program ((A ⊕ B) ⊕ Ports rs) :=
  compile (fun e : Ports rs => (rs e.1).get e.2) Sigma.fst

def rowValues (rs : B → List A) (x : Bits A) (b : B) : Bool :=
  Junction.parity ((rs b).map x)

omit [Fintype A] [DecidableEq A] in
theorem parityAt_rows (rs : B → List A) (x : Bits A) (b : B) :
    parityAt (Sigma.fst : Ports rs → B) (fun e => x ((rs e.1).get e.2)) b =
      rowValues rs x b := by
  have inj : Function.Injective Slots.phase := by
    intro t u h
    cases t <;> cases u <;> norm_num [Slots.phase] at h <;> rfl
  apply inj
  let port : Fin (rs b).length ↪ Ports rs := ⟨fun j => ⟨b,j⟩,fun _ _ h => by cases h; rfl⟩
  have fiber : (Finset.univ.filter (fun e : Ports rs => e.1 = b)) = Finset.univ.map port := by
    ext e
    rcases e with ⟨a,i⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h
      cases h
      exact ⟨i,rfl⟩
    · rintro ⟨j,hj⟩
      exact (congrArg Sigma.fst hj).symm
  let v (e : Ports rs) := x ((rs e.1).get e.2)
  change Slots.phase (true && Junction.parity
    ((Finset.univ.filter (fun e : Ports rs => e.1 = b)).toList.map v)) =
      Slots.phase (true && Junction.parity ((rs b).map x))
  rw [sign_parity,fiber,Finset.prod_map,phase_parity]
  conv_rhs => rw [← List.ofFn_get (rs b),List.map_ofFn,List.prod_ofFn]
  rfl

theorem rows_action (rs : B → List A) (ψ : Ket (A ⊕ B)) :
    run (compileRows rs) (cleanInput ψ) =
      cleanInput (fun x => ψ (move (rowValues rs) controls x)) := by
  rw [compileRows,exact_action]
  congr 1
  funext x
  apply congrArg ψ
  funext q
  cases q with
  | inl a => rfl
  | inr b =>
    simp [writeWord,move,controls]
    exact parityAt_rows rs (x ∘ Sum.inl) b

theorem rows_reflection (rs : B → List A) : reflectionProgram (compileRows rs) :=
  compile_reflection _ _

theorem rows_depth (rs : B → List A) : depth (compileRows rs) = 5 := compile_depth _ _

/-- Strip the singleton brackets in a homogeneous linear Boolean polynomial. -/
def linearTerms (p : Bank.Poly A) : List A := p.filterMap List.head?

omit [Fintype A] [DecidableEq A] in
theorem eval_linearTerms (p : Bank.Poly A) (x : Bits A)
    (h : ∀ t ∈ p, t.length = 1) :
    Junction.parity ((linearTerms p).map x) = Bank.eval p x := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have ht := h t (by simp)
    obtain ⟨a,rfl⟩ : ∃ a, t = [a] := List.length_eq_one_iff.mp ht
    change xor (x a) (Junction.parity ((linearTerms p).map x)) =
      xor (x a && true) (Bank.eval p x)
    rw [ih (fun t ht => h t (List.mem_cons_of_mem _ ht)),Bool.and_true]

theorem poly_rows_action (ps : B → Bank.Poly A) (h : ∀ b t, t ∈ ps b → t.length = 1)
    (ψ : Ket (A ⊕ B)) :
    run (compileRows (linearTerms ∘ ps)) (cleanInput ψ) =
      cleanInput (fun x => ψ (move (values ps) controls x)) := by
  rw [rows_action]
  congr 1
  funext x
  apply congrArg ψ
  funext q
  cases q with
  | inl a => rfl
  | inr b =>
    simp [move,controls,rowValues,values,Function.comp_apply]
    exact eval_linearTerms _ _ (h b)

end DepthReduction.Circuit.LinearWriteFast
