module

public import DepthReduction.Uniform.TerminalMergeExitTransfer
public import DepthReduction.LinearNetwork
public import DepthReduction.PreparationGraph
public import DepthReduction.CleanCompose

/-! # Exact shallow realization of the ordered exit corrections -/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile

open Circuit ExitTransfer

variable {W : Type} [DecidableEq W]

/-- Pullback of a single classical correction. A CZ has identity pullback. -/
def axisMap (a : Axis W) : LinearNetwork.Map W :=
  if a.x then LinearNetwork.gateMap (.cnot a.port a.data a.distinct)
  else LinearEquiv.refl _ _

theorem axisMap_backward (a : Axis W) (w : W → Bool) :
    LinearNetwork.backward (axisMap a) w = a.pull w := by
  apply LinearNetwork.encode_inj
  rw [LinearNetwork.encode_backward]
  funext j
  by_cases ax : a.x
  · rw [axisMap,Axis.pull,ite_eq_left ax,ite_eq_left ax]
    by_cases hj : j = a.data
    · subst j
      change ((if a.data ∈ ({a.data} : Finset W) then
          LinearNetwork.encode w a.data + LinearNetwork.encode w a.port
        else LinearNetwork.encode w a.data) : ZMod 2) = _
      rw [ite_eq_left (Finset.mem_singleton_self _)]
      simp only [LinearNetwork.encode,Function.update_self]
      cases w a.data <;> cases w a.port <;> decide
    · change ((if j ∈ ({a.data} : Finset W) then
          LinearNetwork.encode w j + LinearNetwork.encode w a.port
        else LinearNetwork.encode w j) : ZMod 2) = _
      simp [LinearNetwork.encode,hj]
  · simp [axisMap,Axis.pull,ax]

/-- The suffix pulls back before the earlier controlled-X is applied. -/
def linear : List (Axis W) → LinearNetwork.Map W
  | [] => LinearEquiv.refl _ _
  | a::as => (linear as).trans (axisMap a)

theorem linear_backward (us : List (Axis W)) (y : W → Bool) :
    LinearNetwork.backward (linear us) y = (ExitTransfer.transfer us y).1 := by
  induction us with
  | nil =>
    apply LinearNetwork.encode_inj
    rw [LinearNetwork.encode_backward]
    rfl
  | cons a as ih =>
    rw [linear,LinearNetwork.backward_trans,axisMap_backward,ih,transfer_cons]

/-- The selected control ports are never targets of another axis. -/
def PortDisjoint (us : List (Axis W)) : Prop :=
  ∀ a ∈ us, ∀ b ∈ us, a.port ≠ b.data

omit [DecidableEq W] in
theorem placeAxis_portDisjoint {A R : Type} (e : A ⊕ R ↪ W)
    (us : List (ExtractionClifford.Axis A R)) : PortDisjoint (us.map (placeAxis e)) := by
  intro a ha b hb
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
  exact e.injective.ne Sum.inr_ne_inl

/-- All the recorded X controls affecting the selected destination. -/
def xPorts (us : List (Axis W)) (j : W) : List W :=
  (us.filter fun a => a.x && decide (a.data = j)).map Axis.port

private theorem fixed_port (us : List (Axis W)) (j : W) (y : W → Bool)
    (fixed : ∀ a ∈ us, j ≠ a.data) : (ExitTransfer.transfer us y).1 j = y j := by
  induction us with
  | nil => rfl
  | cons a as ih =>
    have off := fixed a (by simp)
    have prev := ih (fun b hb => fixed b (List.mem_cons_of_mem _ hb))
    rw [transfer_cons]
    by_cases active : a.x
    · simp [Axis.pull,active,off,prev]
    · simp [Axis.pull,active,prev]

/-- On the data/port chart each output bit needs only one scan of
matching X controls. No general matrix-power query is involved. -/
theorem linear_coordinate (us : List (Axis W)) (disjoint : PortDisjoint us)
    (j : W) (y : W → Bool) :
    LinearNetwork.backward (linear us) y j =
      xor (y j) (Junction.parity ((xPorts us j).map y)) := by
  rw [linear_backward]
  induction us with
  | nil => simp [ExitTransfer.transfer,xPorts,Junction.parity]
  | cons a as ih =>
    have prev := ih (fun b hb c hc => disjoint b (List.mem_cons_of_mem _ hb)
      c (List.mem_cons_of_mem _ hc))
    have unchanged := fixed_port as a.port y (fun b hb => disjoint a (by simp)
      b (List.mem_cons_of_mem _ hb))
    rw [transfer_cons]
    by_cases active : a.x = true
    · by_cases eq : a.data = j
      · subst j
        simp [Axis.pull,xPorts,active,prev,unchanged,Junction.parity,
          Bool.xor_comm,Bool.xor_left_comm]
      · simp [Axis.pull,xPorts,active,eq,Ne.symm eq,prev]
    · simp [Axis.pull,xPorts,Bool.eq_false_iff.mpr active,prev]

/-- Exact canonical binary matrix entry using the parity of matching
record occurrences. This describes the row support from the input list. -/
theorem linear_entry (us : List (Axis W)) (disjoint : PortDisjoint us) (i j : W) :
    (linear us) (Pi.single i 1) j = 1 ↔
      xor (decide (j = i)) (Junction.parity ((xPorts us j).map fun w => decide (w = i))) = true := by
  let y : W → Bool := fun w => decide (w = i)
  have basis : LinearNetwork.encode y = Pi.single i 1 := by
    funext w
    by_cases eq : w = i <;> simp [LinearNetwork.encode,y,eq]
  have row := linear_coordinate us disjoint j y
  simp only [LinearNetwork.backward,basis,y] at row
  simpa only [decide_eq_true_eq] using (Iff.of_eq (congrArg (· = true) row))

/-- For disjoint ports and data the output phase needs just the direct CZ
edge and one additional edge for each later matching X occurrence. -/
def directAxisEdges (a : Axis W) (as : List (Axis W)) : List (W × W) :=
  if a.x then [] else (a.port,a.data)::(xPorts as a.data).map (a.port, ·)

def directEdges : List (Axis W) → List (W × W)
  | [] => []
  | a::as => directEdges as ++ directAxisEdges a as

omit [DecidableEq W] in
private theorem starBit (i : W) (xs : List W) (y : W → Bool) :
    PreparationGraph.bit (xs.map (i, ·)) y = (y i && Junction.parity (xs.map y)) := by
  induction xs with
  | nil => simp [PreparationGraph.bit,Junction.parity]
  | cons x xs ih =>
    change xor (y i && y x) (PreparationGraph.bit (xs.map (i, ·)) y) =
      (y i && xor (y x) (Junction.parity (xs.map y)))
    rw [ih]
    cases y i <;> simp

theorem directEdges_bit (us : List (Axis W)) (disjoint : PortDisjoint us) (y : W → Bool) :
    PreparationGraph.bit (directEdges us) y = (ExitTransfer.transfer us y).2 := by
  induction us with
  | nil => rfl
  | cons a as ih =>
    have tail : PortDisjoint as := fun b hb c hc => disjoint b (List.mem_cons_of_mem _ hb)
      c (List.mem_cons_of_mem _ hc)
    have port := fixed_port as a.port y (fun b hb => disjoint a (by simp)
      b (List.mem_cons_of_mem _ hb))
    have data := linear_coordinate as tail a.data y
    rw [linear_backward] at data
    rw [directEdges,PreparationGraph.bit_append,ih tail,transfer_cons]
    congr 1
    by_cases active : a.x = true
    · simp [directAxisEdges,Axis.sign,active,PreparationGraph.bit,Junction.parity]
    · rw [directAxisEdges,ite_eq_right active]
      change xor (y a.port && y a.data)
        (PreparationGraph.bit ((xPorts as a.data).map (a.port, ·)) y) = a.sign (ExitTransfer.transfer as y).1
      rw [Axis.sign,port,data,starBit,Bool.eq_false_iff.mpr active]
      cases y a.port <;> simp

theorem directEdges_length (us : List (Axis W)) :
    (directEdges us).length ≤ us.length^2 := by
  induction us with
  | nil => simp [directEdges]
  | cons a as ih =>
    have localBound : (directAxisEdges a as).length ≤ as.length+1 := by
      by_cases active : a.x
      · simp [directAxisEdges,active]
      · simp only [directAxisEdges,ite_eq_right active,List.length_cons,List.length_map,xPorts]
        simp only [Nat.add_le_add_iff_right]
        exact List.length_filter_le ..
    rw [directEdges,List.length_append,List.length_cons]
    calc
      _ ≤ as.length^2+(as.length+1) := Nat.add_le_add ih localBound
      _ ≤ (as.length+1)^2 := by rw [pow_two,pow_two,Nat.add_mul,Nat.mul_add]; omega

variable [Fintype W]

/-- Canonical support of one linear row, listed once per nonzero entry. -/
noncomputable def rowSupport (F : LinearNetwork.Map W) (j : W) : List W :=
  (Finset.univ.filter (fun i => F (Pi.single i 1) j = 1)).toList

theorem rowSupport_mem (F : LinearNetwork.Map W) (i j : W) :
    i ∈ rowSupport F j ↔ F (Pi.single i 1) j = 1 := by
  simp [rowSupport]

theorem rowSupport_length (F : LinearNetwork.Map W) (j : W) :
    (rowSupport F j).length ≤ Fintype.card W := by
  simp only [rowSupport,Finset.length_toList]
  exact Finset.card_le_univ _

theorem rowSupport_eval (F : LinearNetwork.Map W) (j : W) (y : W → Bool) :
    Bank.eval ((rowSupport F j).map fun i => [i]) y = LinearNetwork.backward F y j := by
  have eq := LinearNetwork.encode_inj ((LinearNetwork.rows_correct F y).trans
    (LinearNetwork.encode_backward F y).symm)
  exact congrFun eq j

/-- A controlled-Z contributes the product of its two linear suffix
rows. Expansion retains every occurrence, including repeated edges and loops. -/
noncomputable def axisEdges (a : Axis W) (F : LinearNetwork.Map W) : List (W × W) :=
  if a.x then [] else (rowSupport F a.port).flatMap fun i =>
    (rowSupport F a.data).map fun j => (i,j)

noncomputable def edges : List (Axis W) → List (W × W)
  | [] => []
  | a::as => edges as ++ axisEdges a (linear as)

omit [DecidableEq W] [Fintype W] in
private theorem edgeBit_eval (es : List (W × W)) (y : W → Bool) :
    PreparationGraph.bit es y = Bank.eval (es.map fun e => [e.1,e.2]) y := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [PreparationGraph.bit,Junction.parity,Bank.eval] at ih ⊢
    rw [ih]

theorem axisEdges_bit (a : Axis W) (F : LinearNetwork.Map W) (y : W → Bool) :
    PreparationGraph.bit (axisEdges a F) y = a.sign (LinearNetwork.backward F y) := by
  by_cases ax : a.x
  · simp [axisEdges,Axis.sign,ax,PreparationGraph.bit,Junction.parity]
  · rw [edgeBit_eval]
    have rows : (axisEdges a F).map (fun e => [e.1,e.2]) =
        Bank.mul ((rowSupport F a.port).map fun i => [i])
          ((rowSupport F a.data).map fun i => [i]) := by
      simp [axisEdges,ax,Bank.mul,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
    rw [rows,Bank.eval_mul,rowSupport_eval,rowSupport_eval]
    simp [Axis.sign,show a.x = false from Bool.eq_false_iff.mpr ax]

theorem edges_bit (us : List (Axis W)) (y : W → Bool) :
    PreparationGraph.bit (edges us) y = (ExitTransfer.transfer us y).2 := by
  induction us with
  | nil => rfl
  | cons a as ih =>
    rw [edges,PreparationGraph.bit_append,ih,axisEdges_bit,linear_backward,transfer_cons]

theorem axisEdges_length (a : Axis W) (F : LinearNetwork.Map W) :
    (axisEdges a F).length ≤ (Fintype.card W)^2 := by
  by_cases ax : a.x
  · simp [axisEdges,ax]
  · rw [axisEdges,ite_eq_right ax,pow_two]
    have h := Bank.flatten_bound (rowSupport F a.port)
      (fun i => (rowSupport F a.data).map fun j => (i,j)) (Fintype.card W)
      (by intros; simpa only [List.length_map] using rowSupport_length F a.data)
    exact h.trans (Nat.mul_le_mul_right _ (rowSupport_length F a.port))

theorem edges_length (us : List (Axis W)) :
    (edges us).length ≤ us.length * (Fintype.card W)^2 := by
  induction us with
  | nil => simp [edges]
  | cons a as ih =>
    simpa only [edges,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] using
      Nat.add_le_add ih (axisEdges_length a (linear as))

def first (es : List (W × W)) (i : Fin es.length) : W := (es.get i).1
def second (es : List (W × W)) (i : Fin es.length) : W := (es.get i).2

private theorem phase_parity (bs : List Bool) :
    (bs.map Slots.phase).prod = Slots.phase (Junction.parity bs) := by
  induction bs with
  | nil => simp [Slots.phase,Junction.parity]
  | cons b bs ih =>
    rw [List.map_cons,List.prod_cons,ih]
    change Slots.phase b * Slots.phase (Junction.parity bs) =
      Slots.phase (xor b (Junction.parity bs))
    cases b <;> cases Junction.parity bs <;> norm_num [Slots.phase]

omit [DecidableEq W] [Fintype W] in
theorem graphPhase_bit (es : List (W × W)) (y : W → Bool) :
    GraphPhase.phase (first es) (second es) y = Slots.phase (PreparationGraph.bit es y) := by
  have list : (List.finRange es.length).map (fun i => y (second es i) && y (first es i)) =
      es.map (fun p => y p.1 && y p.2) := by
    have h := congrArg (List.map fun p : W × W => y p.1 && y p.2) (List.map_get_finRange es)
    simpa only [List.map_map,Function.comp_def,Bool.and_comm,first,second] using h
  rw [GraphPhase.phase,← List.prod_ofFn,List.ofFn_eq_map,PreparationGraph.bit,← phase_parity]
  simpa only [List.map_map,Function.comp_def] using congrArg (fun l : List Bool => (l.map Slots.phase).prod) list

abbrev LinearWork (us : List (Axis W)) :=
  Reversible.Work (LinearNetwork.rows (linear us).symm) (LinearNetwork.rows (linear us))

abbrev GraphWork (us : List (Axis W)) (es : List (W × W)) :=
  LinearWork us ⊕ Fin es.length

/-- The linear block runs first. The diagonal block reads the resulting output
coordinate, in which the compiled suffix phase polynomial is expressed. -/
noncomputable def compileGraph (us : List (Axis W)) (es : List (W × W)) :
    Program (W ⊕ GraphWork us es) :=
  onSharedData (LinearNetwork.compile (linear us)) (GraphPhase.compile (first es) (second es))

theorem compileGraph_exact (us : List (Axis W)) (es : List (W × W))
    (sign : ∀ y, PreparationGraph.bit es y = (ExitTransfer.transfer us y).2) (ψ : Ket W) :
    run (compileGraph us es) (cleanInput ψ) = cleanInput (run (ExitTransfer.program us) ψ) := by
  rw [compileGraph,onSharedData_exact _ _ _ _ (LinearNetwork.exact_action (linear us))
    (GraphPhase.exact_action (first es) (second es))]
  congr 1
  funext y
  rw [ExitTransfer.run_transfer]
  simp only [graphPhase_bit,sign,Function.comp_apply,linear_backward]

theorem compileGraph_depth (us : List (Axis W)) (es : List (W × W)) :
    depth (compileGraph us es) ≤ 22 := by
  rw [compileGraph,onSharedData_depth]
  have h := LinearNetwork.compile_depth (linear us)
  change depth (LinearNetwork.compile (linear us)) + 5 ≤ 22
  omega

theorem compileGraph_width (us : List (Axis W)) (es : List (W × W)) :
    Fintype.card (W ⊕ GraphWork us es) ≤ 2*Fintype.card W+10*(Fintype.card W)^2+es.length := by
  have left := LinearNetwork.work_width (linear us).symm
  have right := LinearNetwork.work_width (linear us)
  simp only [GraphWork,LinearWork,Reversible.Work,Fintype.card_sum,Fintype.card_fin]
  change Fintype.card W + (Fintype.card W +
    (Fintype.card (Reversible.Scratch (LinearNetwork.rows (linear us).symm)) +
      Fintype.card (Reversible.Scratch (LinearNetwork.rows (linear us)))) +
    es.length) ≤ _
  omega

abbrev Work (us : List (Axis W)) := GraphWork us (edges us)

/-- Keep the scratch instances available without unfolding the selected
axis list or its coefficient tables at a call site. -/
noncomputable instance workDecEq (us : List (Axis W)) : DecidableEq (Work us) :=
  inferInstanceAs (DecidableEq (LinearWork us ⊕ Fin (edges us).length))

noncomputable instance workFintype (us : List (Axis W)) : Fintype (Work us) :=
  inferInstanceAs (Fintype (LinearWork us ⊕ Fin (edges us).length))

noncomputable def compile (us : List (Axis W)) : Program (W ⊕ Work us) :=
  compileGraph us (edges us)

theorem compile_exact (us : List (Axis W)) (ψ : Ket W) :
    run (compile us) (cleanInput ψ) = cleanInput (run (ExitTransfer.program us) ψ) :=
  compileGraph_exact us _ (edges_bit us) ψ

theorem compile_depth (us : List (Axis W)) : depth (compile us) ≤ 22 :=
  compileGraph_depth us _

theorem compile_width (us : List (Axis W)) :
    Fintype.card (W ⊕ Work us) ≤ 2*Fintype.card W+(10+us.length)*(Fintype.card W)^2 := by
  rw [Nat.add_mul,← Nat.add_assoc]
  exact (compileGraph_width us _).trans (Nat.add_le_add_left (edges_length us) _)

theorem clean (us : List (Axis W)) : Clean (compile us) (run (ExitTransfer.program us)) :=
  ⟨1,norm_one,fun ψ => by rw [one_smul,compile_exact]⟩

/-- A placed correction chain admits the scan-based graph. Its endpoints
keep their original physical ports. Only compiler workspace is fresh. -/
theorem placed_direct (us : List (Axis W)) (disjoint : PortDisjoint us) :
    let es := directEdges us
    Clean (compileGraph us es) (run (ExitTransfer.program us)) ∧ depth (compileGraph us es) ≤ 22 ∧
      Fintype.card (W ⊕ GraphWork us es) ≤ (2*Fintype.card W+10*(Fintype.card W)^2)+us.length^2 := by
  refine ⟨⟨1,norm_one,fun ψ => by rw [one_smul,compileGraph_exact us _ (directEdges_bit us disjoint)]⟩,
    compileGraph_depth us _,(compileGraph_width us _).trans (Nat.add_le_add_left (directEdges_length us) _)⟩

theorem classifiedInteractions_exact {A R : Type} [DecidableEq A] [DecidableEq R]
    (e : A ⊕ R ↪ W) (us : List (ExtractionClifford.Axis A R)) (ψ : Ket W) :
    let placed := us.map (placeAxis e)
    run (compileGraph placed (directEdges placed)) (cleanInput ψ) =
      cleanInput (run ((ExtractionClifford.interactions us).map (Layer.rename e)) ψ) := by
  simpa only [placedInteractions] using compileGraph_exact (us.map (placeAxis e)) _
    (directEdges_bit _ (placeAxis_portDisjoint e us)) ψ

/-- Compile the correction list directly on its existing physical chart. -/
theorem classifiedInteractions_clean {A R : Type} [DecidableEq A] [DecidableEq R]
    (e : A ⊕ R ↪ W) (us : List (ExtractionClifford.Axis A R)) :
    let placed := us.map (placeAxis e)
    let es := directEdges placed
    Clean (compileGraph placed es) (run ((ExtractionClifford.interactions us).map (Layer.rename e))) ∧
      depth (compileGraph placed es) ≤ 22 ∧
      Fintype.card (W ⊕ GraphWork placed es) ≤ 2*Fintype.card W+10*(Fintype.card W)^2+us.length^2 := by
  simpa only [placedInteractions,List.length_map] using
    placed_direct (us.map (placeAxis e)) (placeAxis_portDisjoint e us)

end DepthReduction.Uniform.ExitCompile
