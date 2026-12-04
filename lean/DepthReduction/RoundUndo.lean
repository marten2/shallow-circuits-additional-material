module

public import DepthReduction.BellProbeCopy
public import DepthReduction.NativeBlockBasis
public import DepthReduction.RoundWriteClocks

/-! # Compact reversal of the pairing round's preparation

The probe and readout clocks reverse on their original wires. The graph and
shear reverse by reapplying their respective involutions, including the
scratch used by the sign trees.
-/

@[expose] public section
namespace DepthReduction.Pairing.PreparationUndo
open Circuit

section Composition
variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]

def Undoes (p q : Program A) : Prop := ∀ ψ, run q (run p ψ) = ψ

private theorem run_eq_of_basis [Fintype A] (p q : Program A)
    (h : ∀ x, run p (NativeBank.basis x) = run q (NativeBank.basis x)) (ψ : Ket A) :
    run p ψ = run q ψ := by
  classical
  have span : ψ = ∑ x, ψ x • NativeBank.basis x := by
    funext y; simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  simp only [← linearRun_apply] at h ⊢
  rw [span,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,map_smul,h]

theorem append_undo {p q p' q' : Program A} (hp : Undoes p p') (hq : Undoes q q') :
    Undoes (p ++ q) (q' ++ p') := by
  intro ψ
  rw [run_append,run_append,hq,hp]

theorem rename_undo (e : A ≃ B) {p q : Program A} (h : Undoes p q) :
    Undoes (p.map (Layer.rename e.toEmbedding)) (q.map (Layer.rename e.toEmbedding)) := by
  intro ψ
  have out : relabel e (relabel e.symm ψ) = ψ := by
    funext x
    simp [relabel,Function.comp_def]
  conv_lhs => arg 2; arg 2; rw [← out]
  rw [rename_run,rename_run,h,out]

theorem parallel_undo [Fintype A] [Fintype B] {p p' : Program A} {q q' : Program B}
    (hp : Undoes p p') (hq : Undoes q q') : Undoes (parallel p q) (parallel p' q') := by
  intro ψ
  rw [← run_append]
  apply (run_eq_of_basis _ ([] : Program (A ⊕ B)) _ ψ).trans (run_nil ψ)
  intro x
  have e : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    funext y; cases y <;> rfl
  rw [run_append,e,NativeBank.tensor_basis,parallel_run,parallel_run,hp,hq,run_nil]

theorem idle_undo : Undoes ([] : Program A) [] := fun _ => rfl

theorem family_undo {I : Type} [Fintype B] (W : I → Type) [∀ i, DecidableEq (W i)]
    (place : ((i : I) × W i) ↪ B) (is : List I) (nd : is.Nodup)
    {p q : (i : I) → Program (W i)} (h : ∀ i, Undoes (p i) (q i)) :
    Undoes (FamilyPreparation.program W place is nd p) (FamilyPreparation.program W place is nd q) := by
  intro ψ
  rw [← run_append]
  apply (run_eq_of_basis _ ([] : Program B) _ ψ).trans (run_nil ψ)
  intro x
  rw [run_append,run_nil]
  exact FamilyPreparation.program_undo W place is nd p q x (fun i => h i _)

theorem shared_undo [Fintype A] [Fintype B] [Fintype C]
    {p p' : Program (A ⊕ B)} {q q' : Program (A ⊕ C)}
    (hp : Undoes p p') (hq : Undoes q q') :
    Undoes (onSharedData p q) (onSharedDataReverse p' q') := by
  exact append_undo (rename_undo (Equiv.sumAssoc _ _ _) (parallel_undo hp idle_undo))
    (rename_undo (swapWork (L := A) (A := C) (B := B))
      (rename_undo (Equiv.sumAssoc _ _ _) (parallel_undo hq idle_undo)))

private theorem hh (a : A) (ψ : Ket A) : (Gate.H a).act ((Gate.H a).act ψ) = ψ := by
  funext x
  simpa [Gate.act,Slots.H,Function.update_idem] using
    congrFun (Slots.H_twice (fun b => ψ (Function.update x a b))) (x a)

/-- Gates that can reverse without a phase correction. -/
def Reflection : Gate A → Prop
  | .H _ | .cnot .. | .fanout .. => True
  | .S _ | .T _ => False

private theorem gate_undo (g : Gate A) (h : Reflection g) (ψ : Ket A) :
    g.act (g.act ψ) = ψ := by
  cases g with
  | H a => exact hh a ψ
  | S | T => exact False.elim h
  | cnot a b ne =>
    funext x
    exact congrArg ψ (flipTargets_twice a {b} (by simpa using ne) x)
  | fanout a qs safe => exact fanout_self_inverse a qs safe ψ

private theorem sweep_undo (gs : List (Gate A)) (h : ∀ g ∈ gs, Reflection g) (ψ : Ket A) :
    sweep gs.reverse (sweep gs ψ) = ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons,sweep_append,sweep_cons,sweep_nil]
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    exact gate_undo g (h g (by simp)) ψ

def reflectionProgram (p : Program A) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, Reflection g

def reverse (p : Program A) : Program A := p.reverse.map Inverse.reversed

theorem reverse_depth (p : Program A) : depth (reverse p) = depth p := by
  simp [depth,reverse]

theorem reverse_undo (p : Program A) (h : reflectionProgram p) : Undoes p (reverse p) := by
  intro ψ
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    simp only [reverse,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,run_cons,
      run_append]
    change sweep l.gates.reverse (run (reverse p) (run p (sweep l.gates ψ))) = ψ
    rw [ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    exact sweep_undo l.gates (h l (by simp)) ψ

theorem reflection_append {p q : Program A} (hp : reflectionProgram p) (hq : reflectionProgram q) :
    reflectionProgram (p ++ q) := by
  intro l m
  exact (List.mem_append.mp m).elim (hp l) (hq l)

theorem reflection_rename (e : A ↪ B) {p : Program A} (h : reflectionProgram p) :
    reflectionProgram (p.map (Layer.rename e)) := by
  rintro _ hl _ hg
  obtain ⟨l,hl0,rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,hg0,rfl⟩ := List.mem_map.mp hg
  have out := h l hl0 g hg0
  cases g <;> exact out

private theorem reflection_layer {p : Layer A} {q : Layer B}
    (hp : ∀ g ∈ p.gates, Reflection g) (hq : ∀ g ∈ q.gates, Reflection g) :
    ∀ g ∈ (parallelLayer p q).gates, Reflection g := by
  intro g hg
  change g ∈ p.gates.map (Gate.rename Function.Embedding.inl) ++
    q.gates.map (Gate.rename Function.Embedding.inr) at hg
  rcases List.mem_append.mp hg with n|n
  · obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp n
    have h := hp g0 hg0
    cases g0 <;> exact h
  · obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp n
    have h := hq g0 hg0
    cases g0 <;> exact h

theorem reflection_parallel {p : Program A} {q : Program B}
    (hp : reflectionProgram p) (hq : reflectionProgram q) : reflectionProgram (parallel p q) := by
  induction p generalizing q with
  | nil =>
    rintro _ hl
    obtain ⟨l,hl0,rfl⟩ := List.mem_map.mp hl
    exact reflection_layer (by simp [idle]) (hq l hl0)
  | cons l p ih =>
    have ht : reflectionProgram p := fun k hk => hp k (List.mem_cons_of_mem _ hk)
    cases q with
    | nil =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · exact reflection_layer (hp l (by simp)) (by simp [idle])
      · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
        exact reflection_layer (ht k hk) (by simp [idle])
    | cons r q =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · exact reflection_layer (hp l (by simp)) (hq r (by simp))
      · exact ih ht (fun k hk => hq k (List.mem_cons_of_mem _ hk)) s hs

theorem reflection_family {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (place : ((i : I) × W i) ↪ B) (is : List I) (nd : is.Nodup)
    {p : (i : I) → Program (W i)} (h : ∀ i, reflectionProgram (p i)) :
    reflectionProgram (FamilyPreparation.program W place is nd p) := by
  classical
  unfold FamilyPreparation.program
  apply reflection_rename
  apply reflection_parallel _ (by simp [reflectionProgram])
  induction is with
  | nil => simp [FamilyPreparation.runTogether,reflectionProgram]
  | cons i is ih =>
    exact reflection_parallel (h i) (ih nd.of_cons)

theorem reflection_serial {gs : List (Gate A)} (h : ∀ g ∈ gs, Reflection g) :
    reflectionProgram (serial gs) := by
  rintro _ hl g hg
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  exact h g ((List.mem_singleton.mp hg).symm ▸ hk)

theorem reflection_had {bs : List A} :
    ∀ g ∈ bs.map Gate.H, Reflection g := by
  rintro _ h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  trivial

theorem reflection_scatter [Fintype A] [Fintype B] (src : B → Option A) :
    reflectionProgram [Scatter.layer src] := by
  rintro _ h g hg
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  trivial

end Composition

section Blocks
open Bank
variable {A B : Type} [DecidableEq A] [DecidableEq B]

private theorem phase_twice (x : Bool) : Slots.phase x * Slots.phase x = 1 := by
  cases x <;> norm_num [Slots.phase]

private theorem z_undo (a : A) : Undoes (serial (zGate a)) (serial (zGate a)) := by
  intro ψ; funext x
  rw [run_serial,run_serial,zGate_act,zGate_act,← mul_assoc,phase_twice,one_mul]

private theorem x_undo (a : A) : Undoes (serial (xGate a)) (serial (xGate a)) := by
  intro ψ; funext x
  rw [run_serial,run_serial,xGate_act,xGate_act,Function.update_self,Bool.not_not,
    Function.update_idem,Function.update_eq_self]

private theorem sandwich_undo {p q m : Program A}
    (hp : Undoes p q) (hq : Undoes q p) (hm : Undoes m m) :
    Undoes (p ++ m ++ q) (p ++ m ++ q) := by
  intro ψ
  simp only [run_append]
  rw [hq,hm,hp]

private theorem toffoli_undo (a b c : A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Undoes (toffoliLayers a b c ab ac bc) (toffoliLayers a b c ab ac bc) := by
  intro ψ; funext x
  rw [toffoliLayers_act,toffoliLayers_act,Function.update_of_ne ac,Function.update_of_ne bc,
    Function.update_self,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,Function.update_idem,
    Function.update_eq_self]

private theorem cz_undo (a b : A) (ab : a ≠ b) :
    Undoes (czLayers a b ab) (czLayers a b ab) := by
  intro ψ; funext x
  rw [czLayers_act,czLayers_act,← mul_assoc,phase_twice,one_mul]

private theorem tree_up_undo {α : Type} (t : AndTree α) : Undoes t.up t.down := by
  induction t with
  | leaf _ => exact idle_undo
  | node l r hl hr =>
    exact append_undo (parallel_undo (parallel_undo hl hr) idle_undo) (toffoli_undo _ _ _ _ _ _)

private theorem tree_down_undo {α : Type} (t : AndTree α) : Undoes t.down t.up := by
  induction t with
  | leaf _ => exact idle_undo
  | node l r hl hr =>
    exact append_undo (toffoli_undo _ _ _ _ _ _) (parallel_undo (parallel_undo hl hr) idle_undo)

private theorem tree_sign_undo {α : Type} (t : AndTree α) : Undoes t.sign t.sign := by
  cases t with
  | leaf _ => exact z_undo _
  | node l r =>
    exact sandwich_undo (parallel_undo (parallel_undo (tree_up_undo l) (tree_up_undo r)) idle_undo)
      (parallel_undo (parallel_undo (tree_down_undo l) (tree_down_undo r)) idle_undo) (cz_undo _ _ _)

private theorem triple_sign_undo {α : Type} (t : AndTree.Triple α) : Undoes t.sign t.sign := by
  have root : Undoes t.rootSign t.rootSign := by
    intro ψ; funext x
    rw [AndTree.Triple.rootSign,cczLayers_act,cczLayers_act,← mul_assoc,phase_twice,one_mul]
  exact sandwich_undo
    (parallel_undo (parallel_undo (tree_up_undo t.first) (tree_up_undo t.second)) (tree_up_undo t.third))
    (parallel_undo (parallel_undo (tree_down_undo t.first) (tree_down_undo t.second)) (tree_down_undo t.third))
    root

private theorem monomial_undo {α : Type} (t : List α) (short : t.length ≤ 3) :
    Undoes (NativeBank.localProgram t) (NativeBank.localProgram t) := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,t⟩⟩⟩⟩
  · change Undoes (serial (xGate () ++ zGate () ++ xGate ())) _
    change Undoes (serial (xGate () ++ zGate () ++ xGate ())) (serial (xGate () ++ zGate () ++ xGate ()))
    simpa only [serial,List.map_append] using sandwich_undo (x_undo ()) (x_undo ()) (z_undo ())
  · exact tree_sign_undo (AndTree.ofList a [])
  · exact tree_sign_undo (AndTree.ofList a [b])
  · exact triple_sign_undo (AndTree.Triple.ofList a b c [])
  · simp only [List.length_cons] at short
    omega

private theorem monomials_undo {α : Type} (p : Poly α) (h : degreeLE p 3) :
    Undoes (NativeBank.privateProgram p) (NativeBank.privateProgram p) := by
  induction p with
  | nil => exact idle_undo
  | cons t p ih =>
    exact parallel_undo (monomial_undo t (h t (by simp))) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem copy_undo [Fintype A] [Fintype B] (src : B → Option A) :
    Undoes [Scatter.layer src] [Scatter.layer src] := by
  intro ψ; funext x
  rw [run_singleton,run_singleton,Scatter.layer_act,Scatter.layer_act,Scatter.copy_twice]

private theorem bank_undo [Fintype A] (p : Poly A) (h : degreeLE p 3) :
    Undoes (NativeBank.compile p) (NativeBank.compile p) := by
  unfold NativeBank.compile
  have eq : [Scatter.layer (NativeBank.origin p)] ++
      parallel ([] : Program A) (NativeBank.privateProgram p) ++ [Scatter.layer (NativeBank.origin p)] =
      ([Scatter.layer (NativeBank.origin p)] ++ parallel ([] : Program A) (NativeBank.privateProgram p)) ++
        [Scatter.layer (NativeBank.origin p)] := rfl
  rw [eq]
  exact sandwich_undo (copy_undo _) (copy_undo _) (parallel_undo idle_undo (monomials_undo _ h))

private theorem hadamard_pair (bs : List B) (h : bs.Nodup) :
    Undoes [CoherentWrite.boundary (A := A) bs h]
      [CoherentWrite.boundary bs.reverse (List.nodup_reverse.mpr h)] := by
  intro ψ
  change sweep (CoherentWrite.had bs.reverse) (sweep (CoherentWrite.had (A := A) bs) ψ) = ψ
  simp only [CoherentWrite.had, List.map_reverse]
  apply sweep_undo
  intro k h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  trivial

private theorem hadamard_back (bs : List B) (h : bs.Nodup) :
    Undoes [CoherentWrite.boundary (A := A) bs.reverse (List.nodup_reverse.mpr h)]
      [CoherentWrite.boundary bs h] := by
  simpa only [List.reverse_reverse] using hadamard_pair (A := A) bs.reverse (List.nodup_reverse.mpr h)

theorem graph_undo [Fintype A] [Fintype B] (u v : B → A) :
    Undoes (GraphPhase.compile u v) (GraphPhase.compile u v) := by
  let bs := CoherentWrite.controls (B := B)
  let nd := Finset.nodup_toList (Finset.univ : Finset B)
  let leave := CoherentWrite.boundary (A := A) bs nd
  let enter := CoherentWrite.boundary (A := A) bs.reverse (List.nodup_reverse.mpr nd)
  change Undoes ([Scatter.layer (some ∘ v)] ++ ([enter] ++ [Scatter.layer (some ∘ u)] ++ [leave]) ++
     [Scatter.layer (some ∘ v)]) _
  exact sandwich_undo (copy_undo _) (copy_undo _) (sandwich_undo (hadamard_back bs nd) (hadamard_pair bs nd) (copy_undo _))

theorem shear_undo [Fintype A] [Fintype B] (ps : B → Poly A) (h : ∀ j, degreeLE (ps j) 2) :
    Undoes (CoherentWrite.compile ps) (CoherentWrite.compile ps) := by
  unfold CoherentWrite.compile
  let bs := CoherentWrite.controls (B := B)
  let nd := Finset.nodup_toList (Finset.univ : Finset B)
  exact sandwich_undo (parallel_undo (hadamard_pair bs nd) idle_undo)
    (parallel_undo (hadamard_back bs nd) idle_undo)
    (bank_undo _ (CoherentWrite.write_degree ps 2 h bs))

end Blocks

section Slotted
open Preparation

noncomputable def unprogram (ss : List Switch) (es : PreparationGraph.Edges Wire)
    (ambient : Finset Wire) :
    Program (Raw ss es ambient ⊕ (Fin es.length ⊕ Scratch ss es ambient)) :=
  onSharedDataReverse (GraphPhase.compile (first ss es ambient) (second ss es ambient))
    (CoherentWrite.compile (liftedRows ss es ambient))

theorem unprogram_undo (ss : List Switch) (es : PreparationGraph.Edges Wire) (ambient : Finset Wire) :
    Undoes (program ss es ambient) (unprogram ss es ambient) :=
  shared_undo (graph_undo _ _) (shear_undo _ (row_degree ss es ambient))

theorem unprogram_depth (ss : List Switch) (es : PreparationGraph.Edges Wire) (ambient : Finset Wire) :
    depth (unprogram ss es ambient) = depth (program ss es ambient) := by
  rw [unprogram, program, onSharedDataReverse_depth, onSharedData_depth, Nat.add_comm]

variable {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
variable [DecidableEq A] [DecidableEq B] [DecidableEq T]

theorem reflection_uniform :
    reflectionProgram [SignedCube.uniformLayer (A := A)] := by
  rintro _ hl
  obtain rfl := List.mem_singleton.mp hl
  exact reflection_had

omit [Fintype A] in
theorem reflection_nil : reflectionProgram ([] : Program A) := by simp [reflectionProgram]

private theorem reflection_slots (src : B → A) : reflectionProgram (slotProgram src) := by
  exact reflection_append
    (reflection_append (reflection_parallel reflection_uniform reflection_nil) (reflection_scatter _))
    reflection_uniform

/-- Remove the slot copies before undoing the graph and triangular write. -/
noncomputable def withUnslots (p : Program (A ⊕ T)) (src : B → A) : Program ((A ⊕ B) ⊕ T) :=
  parallel (reverse (slotProgram src)) ([] : Program T) ++
    (parallel p ([] : Program B)).map (Layer.rename exchange.toEmbedding)

private theorem withUnslots_undo {p q : Program (A ⊕ T)} (src : B → A) (h : Undoes p q) :
    Undoes (withSlots p src) (withUnslots q src) :=
  append_undo (rename_undo exchange (parallel_undo h idle_undo))
    (parallel_undo (reverse_undo _ (reflection_slots src)) idle_undo)

omit [Fintype T] in
private theorem withUnslots_depth (p q : Program (A ⊕ T)) (src : B → A) (h : depth q = depth p) :
    depth (withUnslots q src) = depth (withSlots p src) := by
  have e : depth (withUnslots q src) =
      depth (parallel (reverse (slotProgram src)) ([] : Program T)) + depth (parallel q ([] : Program B)) := by
    simp only [withUnslots,depth,List.length_append,List.length_map]
  rw [e,parallel_depth,reverse_depth,parallel_depth,h]
  simp only [depth,List.length_nil,Nat.max_zero]
  have d : depth (slotProgram src) = 3 := by
    simp only [slotProgram,depth,List.length_append,List.length_cons,List.length_nil]
    exact rfl
  change depth (slotProgram src) + depth p = depth (withSlots p src)
  rw [d,withSlots_depth,Nat.add_comm]

noncomputable def unslottedPaper {α : Type} [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :=
  withUnslots (unprogram (blockSwitches cut ls rs) (defaultEdges cut ls rs) (readouts cut ls rs))
    (fun b : Port cut ls rs => b.1)

set_option synthInstance.maxSize 2048 in
theorem unslottedPaper_undo {α : Type} [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :
    Undoes (slottedPaper cut ls rs) (unslottedPaper cut ls rs) :=
  withUnslots_undo _ (unprogram_undo _ _ _)

set_option synthInstance.maxSize 2048 in
theorem unslottedPaper_depth {α : Type} [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :
    depth (unslottedPaper cut ls rs) ≤ slottedDepthBound := by
  have h : depth (unslottedPaper cut ls rs) = depth (slottedPaper cut ls rs) :=
    withUnslots_depth _ _ _ (unprogram_depth ..)
  rw [h]
  exact slotted_depth _ _ _

end Slotted

section Probe

private theorem reflection_oneNativeH (k : ℕ) : reflectionProgram [Seed.Native.allH k] := by
  rintro _ hl g hg
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg
  trivial

private theorem reflection_links (k : ℕ) : reflectionProgram (ProbeProgram.Links.links k) := by
  unfold ProbeProgram.Links.links Seed.Native.choiProgram
  exact reflection_rename _ (reflection_append
    (reflection_append (reflection_parallel (reflection_oneNativeH _) reflection_nil) (reflection_scatter _))
    (reflection_parallel reflection_nil (reflection_oneNativeH _)))

theorem reflection_blockLinks {A : Type} [DecidableEq A] (cut : A → Bool)
    (ls rs : List (OldSite A)) (unique : (rs.map OldSite.id).Nodup) :
    reflectionProgram (ProbeProgram.Links.blockLinks cut ls rs unique) := by
  unfold ProbeProgram.Links.blockLinks
  apply reflection_family
  intro j
  unfold ProbeProgram.Links.prepare
  exact reflection_rename _ (reflection_parallel reflection_nil (reflection_links _))

theorem reflection_allCopies {A : Type} [DecidableEq A] (cut : A → Bool)
    (ls rs : List (OldSite A)) (unique : (rs.map OldSite.id).Nodup) :
    reflectionProgram (ProbeProgram.Load.allCopies cut ls rs unique) := by
  unfold ProbeProgram.Load.allCopies
  apply reflection_family
  intro j
  unfold ProbeProgram.Load.localProgram ProbeProgram.Load.circuit
  exact reflection_append
    (reflection_append (reflection_parallel (reflection_serial (by simp [Reflection]))
      reflection_nil) (reflection_scatter _))
    (reflection_parallel (reflection_serial (by simp [Reflection])) reflection_nil)

theorem reflection_boundary {W : Type} [Fintype W] [DecidableEq W] (cut : W → Bool) :
    reflectionProgram [TerminalChain.boundary cut] := by
  rintro _ h
  obtain rfl := List.mem_singleton.mp h
  exact reflection_had

end Probe
end DepthReduction.Pairing.PreparationUndo
