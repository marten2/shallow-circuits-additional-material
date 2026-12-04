module

public import DepthReduction.Efficient.Pivots

/-! # Exact action of the native pivot schedule

Future ports are Fourier encodings of the receiving pivot. Incoming ports
return to zero before that pivot changes basis. Thus one state invariant
accounts for every edge, including edges that skip intermediate stages.
-/

@[expose] public section

namespace DepthReduction.Efficient.Pivots
open Circuit Slots

variable {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- Per-stage pivot gates without the port register. -/
noncomputable def logicalLayer (g : Graph V q) (s : ℕ) (had : Bool) : Layer V :=
  singleLayer (Finset.univ.filter (fun i => (g.stage i).val = s)) had

theorem pivotLayer_gates (g : Graph V q) (s : ℕ) (had : Bool) :
    (pivotLayer g s had).gates =
      (logicalLayer g s had).gates.map (Gate.rename Function.Embedding.inl) := rfl

/-- Logical phase kicked back by all ports emitted at one stage. -/
noncomputable def outgoingPhase (g : Graph V q) (s : ℕ) (ψ : Ket V) : Ket V :=
  fun x => (∏ e : Port g, if (g.stage e.val.1).val = s then
    phase (x e.val.1 && x e.val.2) else 1) * ψ x

theorem outgoing_exact (g : Graph V q) (s : ℕ) (ψ : Ket V) :
    sweep (stars g s true).gates (encoded g s ψ) =
      encoded g s (outgoingPhase g s ψ) := by
  funext x
  rw [stars_exact]
  simp only [encoded,outgoingPhase,Function.comp_apply,mul_assoc]

omit [Fintype V] in
private theorem inl_update (g : Graph V q) (x : Wires g → Bool) (v : V) (b : Bool) :
    Function.update x (.inl v) b ∘ Sum.inl = Function.update (x ∘ Sum.inl) v b := by
  funext i
  by_cases eq : i = v <;> simp [Function.comp_def,eq,Function.update_of_ne]

omit [Fintype V] in
private theorem inr_update (g : Graph V q) (x : Wires g → Bool) (e : Port g) (b : Bool) :
    Function.update x (.inr e) b ∘ Sum.inl = x ∘ Sum.inl := by
  funext v
  simp

private theorem encoding_stable (g : Graph V q) (s : ℕ) (v : V)
    (now : (g.stage v).val ≤ s) (x : Wires g → Bool) (b : Bool) (ψ : Ket V) :
    encoded g s ψ (Function.update x (.inl v) b) =
      ψ (Function.update (x ∘ Sum.inl) v b) *
        ∏ e : Port g, if s < (g.stage e.val.2).val then
          scale * phase (x (.inl e.val.2) && x (.inr e))
        else if x (.inr e) then 0 else 1 := by
  unfold encoded
  rw [inl_update]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  by_cases live : s < (g.stage e.val.2).val
  · have other : e.val.2 ≠ v := by intro eq; rw [eq] at live; omega
    simp [live,Function.update_of_ne other]
  · simp [live]

private theorem pivot_had_one (g : Graph V q) (s : ℕ) (v : V)
    (now : (g.stage v).val ≤ s) (ψ : Ket V) :
    (Gate.H (.inl v)).act (encoded g s ψ) = encoded g s ((Gate.H v).act ψ) := by
  funext x
  simp only [Gate.act]
  simp only [encoding_stable g s v now]
  simp only [encoded,Slots.H,Function.comp_apply]
  ring

private theorem pivot_T_one (g : Graph V q) (s : ℕ) (v : V) (ψ : Ket V) :
    (Gate.T (.inl v)).act (encoded g s ψ) = encoded g s ((Gate.T v).act ψ) := by
  funext x
  simp only [Gate.act,encoded,Function.comp_apply,mul_assoc]

private theorem pivot_had_sweep (g : Graph V q) (s : ℕ) (vs : List V)
    (now : ∀ v ∈ vs, (g.stage v).val ≤ s) (ψ : Ket V) :
    sweep (vs.map fun v => Gate.H (.inl v)) (encoded g s ψ) =
      encoded g s (sweep (vs.map Gate.H) ψ) := by
  induction vs generalizing ψ with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,sweep_cons,pivot_had_one g s v (now v (by simp))]
    exact ih (fun u hu => now u (by simp [hu])) _

private theorem pivot_T_sweep (g : Graph V q) (s : ℕ) (vs : List V) (ψ : Ket V) :
    sweep (vs.map fun v => Gate.T (.inl v)) (encoded g s ψ) =
      encoded g s (sweep (vs.map Gate.T) ψ) := by
  induction vs generalizing ψ with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,sweep_cons,pivot_T_one]
    exact ih _

theorem pivot_had_exact (g : Graph V q) (s t : ℕ) (past : t ≤ s) (ψ : Ket V) :
    sweep (pivotLayer g t true).gates (encoded g s ψ) =
      encoded g s (sweep (logicalLayer g t true).gates ψ) := by
  rw [pivotLayer_gates]
  simp only [logicalLayer,singleLayer,ite_true,List.map_map,Function.comp_def,Gate.rename,
    Function.Embedding.inl_apply]
  apply pivot_had_sweep
  intro v hv
  have eq : (g.stage v).val = t := by simpa using hv
  exact eq.trans_le past

theorem pivot_T_exact (g : Graph V q) (s t : ℕ) (ψ : Ket V) :
    sweep (pivotLayer g t false).gates (encoded g s ψ) =
      encoded g s (sweep (logicalLayer g t false).gates ψ) := by
  rw [pivotLayer_gates]
  simp only [logicalLayer,singleLayer,Bool.false_eq_true,ite_false,List.map_map,Function.comp_def,
    Gate.rename,Function.Embedding.inl_apply]
  exact pivot_T_sweep _ _ _ _

/-- A port state is a product conditioned on the logical pivot word. -/
noncomputable def portProduct (g : Graph V q) (f : (V → Bool) → Port g → Bool → ℂ)
    (ψ : Ket V) : Ket (Wires g) :=
  fun x => ψ (x ∘ Sum.inl) * ∏ e : Port g, f (x ∘ Sum.inl) e (x (.inr e))

private theorem port_had_one (g : Graph V q) (f : (V → Bool) → Port g → Bool → ℂ)
    (e : Port g) (ψ : Ket V) :
    (Gate.H (.inr e)).act (portProduct g f ψ) =
      portProduct g (fun z => Function.update (f z) e (Slots.H (f z e))) ψ := by
  funext x
  let y := x ∘ Sum.inl
  let rest := ∏ t ∈ Finset.univ.erase e, f y t (x (.inr t))
  have input (b : Bool) : portProduct g f ψ (Function.update x (.inr e) b) =
      ψ y * (f y e b * rest) := by
    unfold portProduct
    rw [inr_update,← Finset.mul_prod_erase _ _ (Finset.mem_univ e),Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro t ht
    rw [Function.update_of_ne (by simpa using Finset.ne_of_mem_erase ht)]
  have output : portProduct g (fun z => Function.update (f z) e (Slots.H (f z e))) ψ x =
      ψ y * (Slots.H (f y e) (x (.inr e)) * rest) := by
    unfold portProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    simp only [Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro t ht
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  rw [output]
  simp only [Gate.act,Slots.H,input]
  ring

private theorem port_had_sweep (g : Graph V q) (es : List (Port g)) (nd : es.Nodup)
    (f : (V → Bool) → Port g → Bool → ℂ) (ψ : Ket V) :
    sweep (es.map fun e => Gate.H (.inr e)) (portProduct g f ψ) =
      portProduct g (fun z e => if e ∈ es then Slots.H (f z e) else f z e) ψ := by
  induction es generalizing f with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,sweep_cons,port_had_one,ih nd.of_cons]
    congr 1
    funext z t
    by_cases eq : t = e
    · subst t
      simp [(List.nodup_cons.mp nd).1]
    · simp [eq,Function.update_of_ne]

private def basisBit (a b : Bool) : ℂ :=
  if b = a then 1 else 0

private noncomputable def fourierBit (a b : Bool) : ℂ :=
  scale * phase (a && b)

private theorem to_fourier (a : Bool) : Slots.H (basisBit a) = fourierBit a := by
  funext b
  cases a <;> cases b <;> simp [Slots.H,basisBit,fourierBit,phase]

private theorem from_fourier (a : Bool) : Slots.H (fourierBit a) = basisBit a := by
  rw [← to_fourier,Slots.H_twice]

private noncomputable def portBasis (g : Graph V q) (s : ℕ) (y : V → Bool)
    (e : Port g) : Bool → ℂ :=
  if s < (g.stage e.val.2).val then fourierBit (y e.val.2) else basisBit false

omit [DecidableEq V] in
private theorem encoded_portProduct (g : Graph V q) (s : ℕ) (ψ : Ket V) :
    encoded g s ψ = portProduct g (portBasis g s) ψ := by
  funext x
  unfold encoded portProduct
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  by_cases live : s < (g.stage e.val.2).val <;> cases x (.inr e) <;>
    simp [portBasis,live,fourierBit,basisBit]

private noncomputable def incomingBasis (g : Graph V q) (s : ℕ) (y : V → Bool)
    (e : Port g) : Bool → ℂ :=
  if (g.stage e.val.2).val = s+1 then basisBit (y e.val.2) else portBasis g s y e

private theorem incoming_H_exact (g : Graph V q) (s : ℕ) (ψ : Ket V) :
    sweep (portH g (s+1)).gates (encoded g s ψ) =
      portProduct g (incomingBasis g s) ψ := by
  rw [encoded_portProduct]
  simp only [portH,singleLayer,Layer.rename,List.map_map,Function.comp_def,ite_true,
    Gate.rename,Function.Embedding.inr_apply]
  rw [port_had_sweep _ _ (Finset.nodup_toList _)]
  congr 1
  funext x e
  by_cases now : (g.stage e.val.2).val = s+1
  · simp [now,incomingBasis,portBasis,from_fourier]
  · simp [now,incomingBasis]

private theorem incoming_uncopy_exact (g : Graph V q) (s : ℕ) (ψ : Ket V) :
    sweep (stars g (s+1) false).gates (portProduct g (incomingBasis g s) ψ) =
      encoded g (s+1) ψ := by
  let source (e : Port g) := if (g.stage e.val.2).val = s+1 then some e.val.2 else none
  funext x
  change sweep (Scatter.layer source).gates _ _ = _
  rw [Scatter.layer_act,encoded_portProduct]
  have logical : Scatter.copyWord source x ∘ Sum.inl = x ∘ Sum.inl := rfl
  simp only [portProduct,logical]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  by_cases now : (g.stage e.val.2).val = s+1
  · cases h₁ : x (.inl e.val.2) <;> cases h₂ : x (.inr e) <;>
      simp [source,incomingBasis,portBasis,basisBit,now,Scatter.copyWord,h₁,h₂]
  · have eq : s < (g.stage e.val.2).val ↔ s+1 < (g.stage e.val.2).val := by omega
    simp [source,incomingBasis,portBasis,now,eq,Scatter.copyWord]

/-- Abstract pivot action between two native T clocks. -/
noncomputable def logicalTransition (g : Graph V q) (s : ℕ) (ψ : Ket V) : Ket V :=
  sweep (logicalLayer g (s+1) false).gates
    (sweep (logicalLayer g (s+1) true).gates
      (outgoingPhase g s (sweep (logicalLayer g s true).gates ψ)))

theorem transition_exact (g : Graph V q) (s : ℕ) (ψ : Ket V) :
    run (transition g s) (encoded g s ψ) =
      encoded g (s+1) (logicalTransition g s ψ) := by
  simp only [transition,logicalTransition,run_cons,run_nil,pivot_had_exact g s s (le_refl _),
    outgoing_exact,incoming_H_exact,incoming_uncopy_exact,
    pivot_had_exact g (s+1) (s+1) (le_refl _),pivot_T_exact]

/-- Execute the middle's abstract logical operations, omitting the first
and last pivot Hadamards just as the physical middle does. -/
noncomputable def logicalMiddle (g : Graph V (q+1)) (ψ : Ket V) : Ket V :=
  (List.range q).foldl (fun χ s => logicalTransition g s χ)
    (sweep (logicalLayer g 0 false).gates ψ)

private theorem runTransitions (g : Graph V q) (s n : ℕ) (ψ : Ket V) :
    run ((List.range' s n).flatMap (transition g)) (encoded g s ψ) =
      encoded g (s+n)
        ((List.range' s n).foldl (fun χ t => logicalTransition g t χ) ψ) := by
  induction n generalizing s ψ with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,List.flatMap_cons,run_append,transition_exact,List.foldl_cons,ih]
    congr 1
    omega

theorem middle_exact (g : Graph V (q+1)) (ψ : Ket V) :
    run (middle g) (encoded g 0 ψ) = encoded g q (logicalMiddle g ψ) := by
  rw [middle,run_cons,pivot_T_exact,logicalMiddle,List.range_eq_range']
  simpa using runTransitions g 0 q (sweep (logicalLayer g 0 false).gates ψ)

omit [DecidableEq V] in
theorem final_ports_zero (g : Graph V (q+1)) (ψ : Ket V) :
    encoded g q ψ = cleanInput ψ := by
  funext x
  have past (e : Port g) : ¬q < (g.stage e.val.2).val := by
    have := (g.stage e.val.2).isLt
    omega
  simp only [encoded,past,ite_false,cleanInput]
  by_cases zero : ∀ e : Port g, x (.inr e) = false
  · simp [zero]
  · rw [ite_eq_right zero]
    obtain ⟨e,he⟩ := not_forall.mp zero
    have factor : (∏ t : Port g, if x (.inr t) then (0 : ℂ) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])
    rw [factor,mul_zero]

/-- For the first exterior, copy the receiving pivot bit into every port
and then Fourier transform every port. -/
noncomputable def loadPorts (g : Graph V q) : Program (Wires g) :=
  [Scatter.layer (fun e : Port g => some e.val.2),
   (singleLayer (Finset.univ : Finset (Port g)) true).rename Function.Embedding.inr]

omit [DecidableEq V] in
private theorem clean_ports (g : Graph V q) (ψ : Ket V) :
    cleanInput (A := Port g) ψ = portProduct g (fun _ _ => basisBit false) ψ := by
  funext x
  simp only [cleanInput,portProduct]
  by_cases zero : ∀ e : Port g, x (.inr e) = false
  · simp [zero,basisBit]
  · rw [ite_eq_right zero]
    obtain ⟨e,he⟩ := not_forall.mp zero
    have zeroProd : (∏ t : Port g, basisBit false (x (.inr t))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (by simp [basisBit,he])
    simp [zeroProd]

theorem loadPorts_exact (g : Graph V q) (ψ : Ket V) :
    run (loadPorts g) (cleanInput ψ) = encoded g 0 ψ := by
  have copied :
      sweep (Scatter.layer (fun e : Port g => some e.val.2)).gates (cleanInput ψ) =
        portProduct g (fun y e => basisBit (y e.val.2)) ψ := by
    funext x
    rw [Scatter.layer_act,clean_ports]
    have data : Scatter.copyWord (fun e : Port g => some e.val.2) x ∘ Sum.inl = x ∘ Sum.inl := rfl
    simp only [portProduct,data]
    congr 1
    apply Finset.prod_congr rfl
    intro e _
    cases h₁ : x (.inl e.val.2) <;> cases h₂ : x (.inr e) <;>
      simp [Scatter.copyWord,basisBit,h₁,h₂]
  simp only [loadPorts,run_cons,run_nil,copied,singleLayer,Layer.rename,List.map_map,
    Function.comp_def,ite_true,Gate.rename,Function.Embedding.inr_apply]
  rw [port_had_sweep _ _ (Finset.nodup_toList _),encoded_portProduct]
  congr 1
  funext x e
  have live : 0 < (g.stage e.val.2).val :=
    Nat.zero_le _ |>.trans_lt e.property.2
  simp [portBasis,live,to_fourier]

/-- The three entry clocks belong to the first exterior Clifford. -/
noncomputable def entry (g : Graph V q) : Program (Wires g) :=
  loadPorts g ++ [pivotLayer g 0 true]

/-- The final pivot Hadamards belong to the second exterior Clifford. -/
noncomputable def exit (g : Graph V (q+1)) : Program (Wires g) :=
  [pivotLayer g q true]

theorem entry_depth (g : Graph V q) : depth (entry g) = 3 := rfl
theorem exit_depth (g : Graph V (q+1)) : depth (exit g) = 1 := rfl

/-- The physical middle with its entry and exit executes the logical pivot
schedule on an arbitrary state and returns all ports to zero. -/
theorem cleanSchedule_exact (g : Graph V (q+1)) (ψ : Ket V) :
    run (entry g ++ middle g ++ exit g) (cleanInput ψ) =
      cleanInput (sweep (logicalLayer g q true).gates
        (logicalMiddle g (sweep (logicalLayer g 0 true).gates ψ))) := by
  simp only [entry,exit,run_append,loadPorts_exact,run_singleton,pivot_had_exact g 0 0 (le_refl _),
    middle_exact,pivot_had_exact g q q (le_refl _)]
  rw [final_ports_zero]

/-- The input Hadamard and T layers of one pivot stage. -/
noncomputable def startClock (g : Graph V q) (s : ℕ) (ψ : Ket V) : Ket V :=
  sweep (logicalLayer g s false).gates (sweep (logicalLayer g s true).gates ψ)

/-- The parallel X-axis T rotations at one stage. -/
noncomputable def logicalRotation (g : Graph V q) (s : ℕ) (ψ : Ket V) : Ket V :=
  sweep (logicalLayer g s true).gates (startClock g s ψ)

/-- The parallel X rotations followed by the outgoing CZ edges. -/
noncomputable def graphStep (g : Graph V q) (s : ℕ) (ψ : Ket V) : Ket V :=
  outgoingPhase g s (logicalRotation g s ψ)

private theorem graphStep_fold (g : Graph V q) (s n : ℕ) (ψ : Ket V) :
    (List.range' s n).foldl (fun χ t => logicalTransition g t χ) (startClock g s ψ) =
      startClock g (s+n) ((List.range' s n).foldl (fun χ t => graphStep g t χ) ψ) := by
  induction n generalizing s ψ with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ]
    simp only [List.foldl_cons]
    change (List.range' (s+1) n).foldl (fun χ t => logicalTransition g t χ)
      (startClock g (s+1) (graphStep g s ψ)) = _
    rw [ih]
    rw [show s + 1 + n = s + (n + 1) by omega]

omit [DecidableEq V] in
private theorem outgoing_final (g : Graph V (q+1)) (ψ : Ket V) :
    outgoingPhase g q ψ = ψ := by
  funext x
  have past (e : Port g) : (g.stage e.val.1).val ≠ q := by
    have le : (g.stage e.val.2).val ≤ q := Nat.le_of_lt_succ (g.stage e.val.2).isLt
    have lt : (g.stage e.val.1).val < (g.stage e.val.2).val := e.property.2
    omega
  simp [outgoingPhase,past]

/-- The physical schedule applies HTH by stage, with outgoing CZs after
each stage. The last stage has no outgoing edges. -/
theorem graphSchedule_exact (g : Graph V (q+1)) (ψ : Ket V) :
    run (entry g ++ middle g ++ exit g) (cleanInput ψ) =
      cleanInput ((List.range (q+1)).foldl (fun χ s => graphStep g s χ) ψ) := by
  rw [cleanSchedule_exact,List.range_succ,List.foldl_append]
  simp only [logicalMiddle,List.range_eq_range']
  change cleanInput (sweep (logicalLayer g q true).gates
    ((List.range' 0 q).foldl (fun χ s => logicalTransition g s χ) (startClock g 0 ψ))) = _
  rw [graphStep_fold]
  simp only [zero_add,List.foldl_cons,List.foldl_nil,graphStep,outgoing_final,logicalRotation]

/-- Product of the CZ phases emitted before stage `s`. -/
noncomputable def graphFrame (g : Graph V q) (s : ℕ) (ψ : Ket V) : Ket V :=
  fun x => (∏ e : Port g, if (g.stage e.val.1).val < s then
    phase (x e.val.1 && x e.val.2) else 1) * ψ x

omit [DecidableEq V] in
theorem graphFrame_zero (g : Graph V q) (ψ : Ket V) : graphFrame g 0 ψ = ψ := by
  funext x
  simp [graphFrame]

omit [DecidableEq V] in
theorem graphFrame_involution (g : Graph V q) (s : ℕ) (ψ : Ket V) :
    graphFrame g s (graphFrame g s ψ) = ψ := by
  funext x
  simp only [graphFrame,← mul_assoc,← Finset.prod_mul_distrib]
  have h (e : Port g) :
      (if (g.stage e.val.1).val < s then phase (x e.val.1 && x e.val.2) else 1) *
      (if (g.stage e.val.1).val < s then phase (x e.val.1 && x e.val.2) else 1) = 1 := by
    by_cases earlier : (g.stage e.val.1).val < s <;>
      cases x e.val.1 && x e.val.2 <;> simp [earlier,phase]
  simp [h]

omit [DecidableEq V] in
theorem graphFrame_succ (g : Graph V q) (s : ℕ) (ψ : Ket V) :
    graphFrame g (s+1) ψ = outgoingPhase g s (graphFrame g s ψ) := by
  funext x
  simp only [graphFrame,outgoingPhase,← mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  let n := (g.stage e.val.1).val
  change (if n < s+1 then _ else _) = (if n = s then _ else _) * (if n < s then _ else _)
  rcases lt_trichotomy n s with lt | eq | gt
  · simp [lt,ne_of_lt lt,Nat.lt_succ_of_lt lt]
  · simp [eq]
  · have nlt : ¬n < s+1 := by omega
    simp [nlt,ne_of_gt gt,not_lt_of_gt gt]

/-- A stage of X rotations conjugated by the earlier CZ edges. -/
noncomputable def axisStep (g : Graph V q) (s : ℕ) (ψ : Ket V) : Ket V :=
  graphFrame g s (logicalRotation g s (graphFrame g s ψ))

private theorem axisStep_frame (g : Graph V q) (s : ℕ) (ψ : Ket V) :
    graphStep g s (graphFrame g s ψ) = graphFrame g (s+1) (axisStep g s ψ) := by
  rw [graphFrame_succ]
  simp only [graphStep,axisStep,graphFrame_involution]

private theorem axisStep_fold (g : Graph V q) (s n : ℕ) (ψ : Ket V) :
    (List.range' s n).foldl (fun χ t => graphStep g t χ) (graphFrame g s ψ) =
      graphFrame g (s+n) ((List.range' s n).foldl (fun χ t => axisStep g t χ) ψ) := by
  induction n generalizing s ψ with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_succ,List.foldl_cons,axisStep_frame]
    rw [ih,show s + 1 + n = s + (n + 1) by omega]

/-- All CZ edges can be moved into a trailing Clifford frame. -/
theorem axisSchedule_exact (g : Graph V (q+1)) (ψ : Ket V) :
    run (entry g ++ middle g ++ exit g) (cleanInput ψ) =
      cleanInput (graphFrame g (q+1) ((List.range (q+1)).foldl (fun χ s => axisStep g s χ) ψ)) := by
  rw [graphSchedule_exact,List.range_eq_range',← graphFrame_zero g ψ,axisStep_fold,zero_add,
    graphFrame_zero]

end DepthReduction.Efficient.Pivots
