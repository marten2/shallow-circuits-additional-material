module

public import DepthReduction.Uniform.TerminalMergeGraphMatching

/-! # The two singleton-fanout layers of the physical merge graph -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData CircuitCode

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The edge associated to a descriptor, used only in the semantics of
the source scanner. -/
def graphEdgeAtKey {c : ActiveChain} (old : c.Register → ℕ) (i : ℕ) : Option (GraphPort c) := by
  classical
  exact if h : ∃ p : GraphPort c, graphPortKey old p = i then some h.choose else none

theorem graphEdgeAtKey_eq_some {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (i : ℕ) (p : GraphPort c) : graphEdgeAtKey old i = some p ↔ graphPortKey old p = i := by
  classical
  unfold graphEdgeAtKey
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec,fun eq => graphPortKey_injective old inj (h.choose_spec.trans eq.symm)⟩
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun eq => h ⟨p,eq⟩

def graphEdgesInKeyOrder {c : ActiveChain} (old : c.Register → ℕ) (cap : ℕ) : List (GraphPort c) :=
  (List.range cap).filterMap (graphEdgeAtKey old)

theorem graphEdgesInKeyOrder_nodup {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (cap : ℕ) : (graphEdgesInKeyOrder old cap).Nodup := by
  apply (List.nodup_range).filterMap
  intro i j p left right
  exact ((graphEdgeAtKey_eq_some old inj i p).mp left).symm.trans ((graphEdgeAtKey_eq_some old inj j p).mp right)

theorem graphEdgesInKeyOrder_mem {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (cap : ℕ) (p : GraphPort c) : p ∈ graphEdgesInKeyOrder old cap ↔ graphPortKey old p < cap := by
  simp only [graphEdgesInKeyOrder,List.mem_filterMap,List.mem_range,graphEdgeAtKey_eq_some old inj]
  exact ⟨fun ⟨i,lt,eq⟩ => eq ▸ lt,fun h => ⟨graphPortKey old p,h,rfl⟩⟩

theorem graphPortRes_injective (c : ActiveChain) : Function.Injective (graphPortRes (c := c)) := by
  rintro ⟨J,e⟩ ⟨K,f⟩ eq
  unfold graphPortRes at eq
  simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at eq
  obtain ⟨rfl,same⟩ := eq
  simp only [heq_eq_eq, Sum.inr.injEq] at same
  cases same
  rfl

theorem graphPortRes_ne_control {c : ActiveChain} (second : Bool) (p q : GraphPort c) :
    graphPortRes p ≠ .inl (graphControlHead second q) := by
  simp [graphPortRes]

def graphScatterGate {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n)
    (second : Bool) (p : GraphPort c) : Gate (Fin n) :=
  .fanout (place (.inl (graphControlHead second p))) {place (graphPortRes p)} (by
    simp only [Finset.mem_singleton]
    intro eq
    exact graphPortRes_ne_control second p p (place.injective eq.symm))

theorem graphScatterGate_encode {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n)
    (second : Bool) (p : GraphPort c) :
    GateCode.encode (graphScatterGate place second p) =
      .fanout (place (.inl (graphControlHead second p))).val [(place (graphPortRes p)).val] := by
  let q := place (graphPortRes p)
  change GateCode.fanout _ (((List.finRange n).filter (fun x => decide (x ∈ ({q} : Finset (Fin n))))).map Fin.val) = _
  congr 1
  have filtered : (List.finRange n).filter (fun x => decide (x ∈ ({q} : Finset (Fin n)))) = [q] := by
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro x
    simp
  rw [filtered]
  rfl

theorem graphScatterGate_disjoint {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n)
    (second : Bool) {p q : GraphPort c} (different : p ≠ q) :
    Disjoint (graphScatterGate place second p).support (graphScatterGate place second q).support := by
  rw [Finset.disjoint_left]
  intro wire hp hq
  simp only [graphScatterGate,Gate.support,Finset.mem_insert,Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with eq | eq
  · exact different (graphControlHead_injective c second (Sum.inl.inj (place.injective eq)))
  · exact graphPortRes_ne_control second q p (place.injective eq.symm)
  · exact graphPortRes_ne_control second p q (place.injective eq)
  · exact different (graphPortRes_injective c (place.injective eq))

def physicalGraphScatter {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ) (inj : Function.Injective old)
    (place : Res c ↪ Fin n) (second : Bool) (cap : ℕ) : Layer (Fin n) :=
  ⟨(graphEdgesInKeyOrder old cap).map (graphScatterGate place second),
    List.Pairwise.map _ (fun _ _ h => graphScatterGate_disjoint place second h) (graphEdgesInKeyOrder_nodup old inj cap)⟩

theorem physicalGraphScatter_decodes {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (second : Bool) (cap : ℕ) :
    decodeClock n ((graphEdgesInKeyOrder old cap).map fun p =>
      GateCode.fanout (place (.inl (graphControlHead second p))).val [(place (graphPortRes p)).val]) =
      some (physicalGraphScatter old inj place second cap) := by
  have exactCode := decodeClock_encode (physicalGraphScatter old inj place second cap)
  simpa only [physicalGraphScatter,List.map_map,Function.comp_def,graphScatterGate_encode] using exactCode

end

end DepthReduction.Uniform.TerminalMergeReceiver
