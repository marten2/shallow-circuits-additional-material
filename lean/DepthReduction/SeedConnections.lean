module

public import DepthReduction.SeedSpatial

/-! # Fixed Bell connections between spatial seed stages

All connection pairs are physically disjoint. The return live rail of a
rotated site connects to the input half at the next clock. An unrotated
site passes its original layer Choi output directly to that connection.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots

section Placement
variable {A B : Type} [DecidableEq A] [DecidableEq B]

abbrev Outside (e : A ↪ B) := {b : B // b ∉ Set.range e}

noncomputable def complete (e : A ↪ B) : A ⊕ Outside e ≃ B := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.sumCompl _)

noncomputable def placed (e : A ↪ B) (p : Program A) : Program B := by
  classical
  exact (parallel p ([] : Program (Outside e))).map (Layer.rename (complete e).toEmbedding)

theorem placed_depth (e : A ↪ B) (p : Program A) : depth (placed e p) = depth p := by
  classical
  unfold placed
  change (List.map _ _).length = _
  rw [List.length_map]
  change depth (parallel _ _) = _
  rw [parallel_depth]; exact Nat.max_zero _

theorem placed_basis (e : A ↪ B) (p : Program A) (x : B → Bool) :
    run (placed e p) (basis x) = relabel (complete e)
      (tensor (run p (basis (x ∘ e))) (basis fun b : Outside e => x b.val)) := by
  classical
  have blank : basis x = relabel (complete e)
      (tensor (basis (x ∘ e)) (basis (fun w : Outside e => x w.val))) := by
    rw [← tensor_basis]
    funext y
    have same : (y ∘ complete e = Sum.elim (x ∘ e) (fun w : Outside e => x w.val)) ↔ y = x := by
      have target : Sum.elim (x ∘ e) (fun w : Outside e => x w.val) = x ∘ complete e := by
        funext w; cases w <;> rfl
      rw [target]
      exact ⟨fun h => funext fun w => by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h ((complete e).symm w),
        fun h => h ▸ rfl⟩
    change (if y = x then _ else _) = (if _ then _ else _)
    rw [same]
  rw [blank,placed,rename_run,parallel_run,run_nil]
end Placement

def live (l : Circuit.Layer (Fin n)) (q : Fin n) : Stage n :=
  if (ofPhysical l).rotation q = .identity then .inl (.inr q)
  else .inr (.inl (q,.inr (.inr 0)))

abbrev Link (p : Program (Fin n)) := Fin p.length × Fin n

def upstream (p : Program (Fin n)) : Link p → Physical n p.length
  | (⟨0,_⟩,q) => .inl q
  | (⟨j+1,h⟩,q) => .inr (.inl (⟨j,by omega⟩,live p[j] q))

def downstream (p : Program (Fin n)) (a : Link p) : Physical n p.length :=
  .inr (.inl (a.1,.inl (.inl a.2)))

def producer {D : ℕ} : Physical n D → Option (ℕ × Fin n)
  | .inl q => some (0,q)
  | .inr (.inl (j,.inl (.inr q))) => some (j.val+1,q)
  | .inr (.inl (j,.inr (.inl (q,.inr (.inr _))))) => some (j.val+1,q)
  | _ => none

theorem producer_upstream (p : Program (Fin n)) (a : Link p) :
    producer (upstream p a) = some (a.1.val,a.2) := by
  rcases a with ⟨⟨_ | j, hj⟩,q⟩
  · rfl
  · simp only [upstream,live]; split <;> rfl

/-- The A side and B side are disjoint even when a circuit contains several
consecutive identity rotations on the same logical wire. -/
def linkPorts (p : Program (Fin n)) : Link p ⊕ Link p ↪ Physical n p.length where
  toFun := Sum.elim (upstream p) (downstream p)
  inj' := by
    rintro (a|a) (b|b) h
    · have eq := Option.some.inj ((producer_upstream p a).symm.trans
        ((congrArg producer h).trans (producer_upstream p b)))
      exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (congrArg (fun t : ℕ × Fin n => t.2) eq))
    · have eq := (producer_upstream p a).symm.trans (congrArg producer h)
      contradiction
    · have eq := (producer_upstream p b).symm.trans (congrArg producer h.symm)
      contradiction
    · apply congrArg Sum.inr; apply Prod.ext <;> simp [downstream] at h <;> first | exact h.1 | exact h.2

abbrev Turning (p : Program (Fin n)) := {a : Link p // (ofPhysical (p.get a.1)).rotation a.2 ≠ .identity}
abbrev GraphPair (p : Program (Fin n)) := Turning p × Bool × Bool

def stationPort (p : Program (Fin n)) (side : Bool) (a : GraphPair p) : Fresh n p.length :=
  .inl (a.1.val.1,bell a.1.val.2 a.2.1 side a.2.2)

theorem stationPort_name (p : Program (Fin n)) (side : Bool) (a : GraphPair p) :
    unname _ (stationPort p side a) = some (.bell a.1.val.1 a.1.val.2 a.2.1 side a.2.2) := by
  rcases a with ⟨a,(_|_),(_|_)⟩ <;> cases side <;> rfl

private theorem station_inj (p : Program (Fin n)) {s t : Bool} {a b : GraphPair p}
    (eq : stationPort p s a = stationPort p t b) : s = t ∧ a = b := by
  have h := Option.some.inj ((stationPort_name p s a).symm.trans
    ((congrArg (unname _) eq).trans (stationPort_name p t b)))
  obtain ⟨clock,wire,back,side,rail⟩ := Wire.bell.inj h
  exact ⟨side,Prod.ext (Subtype.ext (Prod.ext (Fin.ext clock) wire)) (Prod.ext back rail)⟩

def graphPorts (p : Program (Fin n)) : GraphPair p ⊕ GraphPair p ↪ Fresh n p.length where
  toFun := Sum.elim (stationPort p true) (stationPort p false)
  inj' := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (station_inj p h).2
    · cases (station_inj p h).1
    · cases (station_inj p h).1
    · exact congrArg Sum.inr (station_inj p h).2

noncomputable def numbered {I B : Type} [Fintype I] (e : I ⊕ I ↪ B) :
    Pair (Fintype.card I) ↪ B :=
  (Equiv.sumCongr (Fintype.equivFin I).symm (Fintype.equivFin I).symm).toEmbedding.trans e

/-- The fixed Bell connections consume the external data only at clock zero. -/
noncomputable def connect (p : Program (Fin n)) : Program (Physical n p.length) :=
  placed (numbered (linkPorts p)) (bellProgram id)

/-- A Hadamard on each target followed by its default CZ has the same
two-layer circuit as a CNOT followed by the target Hadamard. -/
noncomputable def graphBasis (k : ℕ) : Program (Pair k) := [copy] ++ parallel ([] : Program (Fin k)) [allH k]

noncomputable def graph (p : Program (Fin n)) : Program (Fresh n p.length) :=
  placed (numbered (graphPorts p)) (graphBasis _)

private theorem split_basis (x : Pair n → Bool) :
    basis x = tensor (basis (x ∘ Sum.inl)) (basis (x ∘ Sum.inr)) := by
  rw [← tensor_basis]; congr 1; funext i; cases i <;> rfl

private theorem copy_basis (x : Pair n → Bool) :
    sweep (copy (n := n)).gates (basis x) = basis (Scatter.copyWord some x) := by
  classical
  funext y; rw [copy,Scatter.layer_act]
  have eq : Scatter.copyWord some y = x ↔ y = Scatter.copyWord some x := by
    constructor <;> intro h <;> simpa only [Scatter.copy_twice] using congrArg (Scatter.copyWord some) h
  simp [basis,eq]

private theorem xor_char (a b c : Word n) : character (fun i => xor (a i) (b i)) c =
    character a c * character b c := by
  simp only [character,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _; cases a i <;> cases b i <;> cases c i <;> norm_num [Slots.phase]

noncomputable def phaseProduct (x y : Pair n → Bool) :=
  basis (x ∘ Sum.inl) (y ∘ Sum.inl) * (scale^n *
    (character (x ∘ Sum.inr) (y ∘ Sum.inr) * character (x ∘ Sum.inl) (y ∘ Sum.inr)))

theorem graph_basis (x y : Pair n → Bool) :
    run (graphBasis n) (basis x) y =
      (phaseProduct x y) := by
  rw [graphBasis,run_append,run_singleton,copy_basis,split_basis (Scatter.copyWord some x),parallel_run,run_nil]
  simp only [tensor,run_singleton,hadamard_basis,phaseProduct]
  change _ * (scale ^ n * character (fun i => xor (x (.inr i)) (x (.inl i))) _) = _
  rw [xor_char]; rfl

theorem connect_basis (x y : Pair n → Bool) :
    run (bellProgram id) (basis x) y =
      (scale^n * character (x ∘ Sum.inl) (y ∘ Sum.inl)) *
        basis (fun q => xor (x (.inr q)) (x (.inl q))) (y ∘ Sum.inr) := by
  rw [bellProgram,run_append,run_singleton]
  change run (parallel _ _) (sweep (copy (n := n)).gates (basis x)) y = _
  rw [copy_basis,split_basis (Scatter.copyWord some x),parallel_run,run_nil]
  change sweep (allH n).gates (basis (x ∘ Sum.inl)) _ * _ = _
  rw [hadamard_basis]; rfl

theorem connect_depth (p : Program (Fin n)) : depth (connect p) = 2 := by
  rw [connect,placed_depth]; rfl

theorem graph_depth (p : Program (Fin n)) : depth (graph p) = 2 := by
  rw [graph,placed_depth]; rfl

/-- The native resource circuit includes the fixed graph-basis changes
and all of the default matching phases before any data are connected. -/
noncomputable def prepareAll (p : Program (Fin n)) := prepare p ++ graph p

noncomputable def resource (p : Program (Fin n)) : Ket (Fresh n p.length) := by
  classical
  let e := numbered (graphPorts p)
  exact ∑ x : Fresh n p.length → Bool, state p x • relabel (complete e)
    (tensor (phaseProduct (x ∘ e)) (basis fun a : Outside e => x a.val))

theorem prepareAll_exact (p : Program (Fin n)) :
    run (prepareAll p) (basis fun _ => false) = resource p := by
  classical
  rw [prepareAll,run_append,prepare_exact]
  let φ := state p
  have eq : φ = ∑ x : Fresh n p.length → Bool, φ x • basis x := by
    funext y; simp [basis,Finset.sum_apply,mul_ite]
  change run _ φ = _
  rw [← linearRun_apply,eq,map_sum]
  simp only [map_smul,linearRun_apply]
  unfold graph resource
  apply Finset.sum_congr rfl
  intro x _
  rw [placed_basis,funext (graph_basis (x ∘ numbered (graphPorts p)))]

theorem resources (p : Program (Fin n)) :
    depth (prepareAll p) ≤ 7 ∧ mass (resource p) = 1 ∧
      Fintype.card (Physical n p.length) = 15*n*p.length + 3*n := by
  have bound := prepare_depth p
  have basisDepth := graph_depth p
  refine ⟨?_,?_,register_width ..⟩
  · change (prepare p ++ graph p).length ≤ 7
    rw [List.length_append]; change depth (prepare p) + depth (graph p) ≤ 7; omega
  · rw [← prepareAll_exact,mass_run,mass_basis]

end DepthReduction.Seed.Native.Spatial
