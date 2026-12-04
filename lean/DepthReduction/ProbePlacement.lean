module

public import DepthReduction.ProbeKernel
public import DepthReduction.ProbeLoad
public import DepthReduction.NativeBellMatching

/-! # Placing a transposition's coherent fanout on the paper block

The two data endpoints are the actual one-hot wires. All literal occurrences
share the same native Bell encoder. Each has its own pair of live paths.
-/

@[expose] public section
namespace DepthReduction.ProbeProgram.Load
open Circuit Pairing Preparation SiteCompiler

private theorem cover (m : ℕ) (odd : Bool) (p : Fin (2*m)) :
    ∃ e ∈ matching (2*m) odd false, e.1 = p.val ∨ e.2 = p.val := by
  let f := NativeBellMatching.siteMatching m odd false
  obtain ⟨⟨q,b⟩,hq⟩ := f.surjective p
  rw [← NativeBellMatching.generated_pairs]
  refine ⟨(_, _),List.mem_map.mpr ⟨q,by simp,rfl⟩,?_⟩
  cases b
  · exact Or.inl (congrArg Fin.val hq)
  · exact Or.inr (congrArg Fin.val hq)

variable {α : Type} [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
  (s : OldSite α) (m : Links.Masks s) (sw : Links.Swaps s m)

abbrev Pred := Fin ((right cut ls s).terms m.val).length
abbrev paths (j : Pred cut ls s m) := (Links.emitted cut ls s m.val sw.val j).program.length
abbrev Ports := (j : Pred cut ls s m) × Links.Port (paths cut ls s m sw j)

def position (z : Bool) := if z then SiteCompiler.A (2^s.axes.length) (m.val.length%2 == 1) sw.val else sw.val

omit [DecidableEq α] in
theorem position_bounds : sw.val < position s m sw true ∧ ∀ z, position s m sw z < 2^s.axes.length := by
  obtain ⟨_,h,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp sw.property)
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  change j = sw.val at eq; subst j
  obtain ⟨hj,lt⟩ := List.mem_filter.mp hj
  refine ⟨of_decide_eq_true lt,?_⟩
  intro z; cases z
  · exact List.mem_range.mp hj
  · exact Nat.mod_lt _ (by positivity)

def dataName (z : Bool) : Wire := .lateBell s.id (m.val.map Fin.val) (position s m sw z)
def pathName (p : Ports cut ls s m sw) := Links.name (Links.header cut ls s m.val sw.val p.1)
  (paths cut ls s m sw p.1) (.inl p.2)

def portName : Bool ⊕ Ports cut ls s m sw → Wire := Sum.elim (dataName s m sw) (pathName cut ls s m sw)

variable (hs : s ∈ rs)

include hs in
private theorem hasData (z : Bool) : ∃ i, paperName cut ls rs i = dataName s m sw z := by
  let n := 2^s.axes.length
  have hpos := (position_bounds s m sw).2 z
  have kpos : 0 < s.axes.length := by
    by_contra! bad
    have sz : s.axes.length = 0 := by omega
    have hm := List.mem_toFinset.mp m.property
    simp [subsets] at hm
    have hi := hm.1.length_le
    simp [sz] at hi
    exact hm.2 hi
  let k := s.axes.length - 1
  have size : 2*(2^k) = n := by
    change _ = 2^s.axes.length
    conv_rhs => rw [show s.axes.length = k+1 by dsimp [k]; omega,pow_succ']
  obtain ⟨pair,matchPair,hit⟩ := cover (2^k) (m.val.length%2 == 1) ⟨position s m sw z,by omega⟩
  rw [size] at matchPair
  let bell := (right cut ls s).bell m.val
  let e : Wire × Wire := (bell pair.1,bell pair.2)
  have edge : e ∈ defaultEdges cut ls rs := List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨s,hs,List.mem_append_left _ (List.mem_flatMap.mpr ⟨m.val,List.mem_toFinset.mp m.property,
      List.mem_map.mpr ⟨pair,matchPair,rfl⟩⟩)⟩)
  have mem : dataName s m sw z ∈ [e.1,e.2] := by
    rcases hit with h|h
    · exact List.mem_cons.mpr (Or.inl (congrArg bell h.symm))
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (congrArg bell h.symm))
  let w : PreparationGraph.Register (defaultEdges cut ls rs) := ⟨dataName s m sw z,
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e,edge,mem⟩)⟩
  exact ⟨Preparation.place _ _ _ w,Preparation.name_place _ _ _ w⟩

private theorem route_mem (j : Pred cut ls s m) :
    Links.emitted cut ls s m.val sw.val j ∈ routes (right cut ls s) := by
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp sw.property)
  exact List.mem_flatMap.mpr ⟨m.val,List.mem_toFinset.mp m.property,
    List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨j,by simp,congrArg (fun v => (right cut ls s).route m.val v j) eq⟩⟩⟩

include hs in
theorem hasPort (p : Bool ⊕ Ports cut ls s m sw) : ∃ i, paperName cut ls rs i = portName cut ls s m sw p := by
  cases p with
  | inl z => exact hasData cut ls rs s m sw hs z
  | inr p => exact Links.located cut ls rs s m.val sw.val p.1 hs (route_mem cut ls s m sw p.1) (.inl p.2)

theorem portName_injective : Function.Injective (portName cut ls s m sw) := by
  have path (p : Ports cut ls s m sw) : Links.owner (pathName cut ls s m sw p) =
      some (Links.header cut ls s m.val sw.val p.1) := Links.owner_name ..
  have ne (u : Bool) (p : Ports cut ls s m sw) : dataName s m sw u ≠ pathName cut ls s m sw p := by
    intro e
    have off : Links.owner (dataName s m sw u) = none := rfl
    rw [e,path] at off; cases off
  rintro (u|p) (v|q) eq
  · have h : position s m sw u = position s m sw v := Wire.lateBell.inj eq |>.2.2
    have lt := (position_bounds s m sw).1
    cases u <;> cases v
    · rfl
    · exact (lt.ne h).elim
    · exact (lt.ne h.symm).elim
    · rfl
  · exact (ne _ _ eq).elim
  · exact (ne _ _ eq.symm).elim
  · have key := Option.some.inj ((path p).symm.trans ((congrArg Links.owner eq).trans (path q)))
    have ij : p.1 = q.1 := Fin.ext (congrArg Links.Id.predicate key)
    rcases p with ⟨i,p⟩; rcases q with ⟨j,q⟩; cases ij
    have ep := Links.name_injective (Links.header cut ls s m.val sw.val i) (paths cut ls s m sw i)
      (a₁ := .inl p) (a₂ := .inl q) eq
    exact congrArg (fun w => Sum.inr (Sigma.mk i w)) (Sum.inl.inj ep)

noncomputable def placement : Bool ⊕ Ports cut ls s m sw ↪ PaperRaw cut ls rs where
  toFun p := (hasPort cut ls rs s m sw hs p).choose
  inj' := by
    intro p q e; apply portName_injective cut ls s m sw
    exact (hasPort cut ls rs s m sw hs p).choose_spec.symm.trans
      ((congrArg (paperName cut ls rs) e).trans (hasPort cut ls rs s m sw hs q).choose_spec)

theorem placement_name (p : Bool ⊕ Ports cut ls s m sw) :
    paperName cut ls rs (placement cut ls rs s m sw hs p) = portName cut ls s m sw p :=
  (hasPort cut ls rs s m sw hs p).choose_spec

abbrev remaining := {w : PaperRaw cut ls rs // w ∉ Set.range (placement cut ls rs s m sw hs)}

noncomputable def connected : (Bool ⊕ Ports cut ls s m sw) ⊕ remaining cut ls rs s m sw hs ≃ PaperRaw cut ls rs :=
  let e := placement cut ls rs s m sw hs
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

def selectors (q : Ports cut ls s m sw) := entrance (k := paths cut ls s m sw) q.1 q.2

set_option synthInstance.maxSize 2048 in
noncomputable def physical : Program (PaperRaw cut ls rs) := by
  exact (parallel (circuit (selectors cut ls s m sw)) ([] : Program (remaining cut ls rs s m sw hs))).map
    (Layer.rename (connected cut ls rs s m sw hs).toEmbedding)

set_option synthInstance.maxSize 2048 in
/-- The five actual clocks initialize all predicate entrances for one
transposition on a Bell eigenstate. The restored data endpoints stay at
their original one-hot addresses and unused block bits are retained. -/
theorem physical_eigen (a b : Bool) (φ : Ket (Ports cut ls s m sw)) (χ : Ket (remaining cut ls rs s m sw hs)) :
    let e := connected cut ls rs s m sw hs
    run (physical cut ls rs s m sw hs) (relabel e (tensor (tensor (bell a b) φ) χ)) =
      relabel e (tensor (tensor (bell a b) (fun t => φ fun q => xor (t q) (Links.live (bits a b) q.2))) χ) := by
  dsimp only
  rw [physical,rename_run,parallel_run,run_nil,eigen_exact]
  have bit (q : Ports cut ls s m sw) : tapped (selectors cut ls s m sw) (bits a b) q = Links.live (bits a b) q.2 :=
    entrance_tapped (paths cut ls s m sw) a b q.1 q.2
  simp only [bit]

end DepthReduction.ProbeProgram.Load
