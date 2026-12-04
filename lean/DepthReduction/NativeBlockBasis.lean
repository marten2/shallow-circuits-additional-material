module

public import DepthReduction.BlockPreparation
public import DepthReduction.NativeBellMatching
public import DepthReduction.CutKernel

/-! # Bell input basis on the physical block register

A Bell measurement in the H–CZ–H form begins with a Hadamard on the second
endpoint. Both possible one-hot matchings use the odd endpoints on that
side. Routed stations use the outgoing ports. When the route links have
already been prepared in the graph basis, only the one-hot endpoints need
this layer.
-/

@[expose] public section

namespace DepthReduction.Pairing.BlockBasis
open Circuit Circuit.NativeBank SiteCompiler ProbeProgram Preparation
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

def select (stationH : Bool) : Wire → Bool
  | .early _ _ j none | .lateBell _ _ j => j % 2 == 1
  | .station _ _ _ _ _ false _ _ => stationH
  | _ => false

def ports (stationH : Bool) : Finset (PaperRaw cut ls rs) :=
  Finset.univ.filter fun q => select stationH (paperName cut ls rs q)

noncomputable def program (stationH : Bool) : Program (PaperRaw cut ls rs) :=
  [TerminalChain.boundary (fun q => decide (q ∈ ports cut ls rs stationH))]

theorem depth_program (stationH : Bool) : depth (program cut ls rs stationH) = 1 := rfl

theorem mem_ports (stationH : Bool) (q : PaperRaw cut ls rs) :
    q ∈ ports cut ls rs stationH ↔ select stationH (paperName cut ls rs q) := by simp [ports]

theorem basis_action (stationH : Bool) (x y : PaperRaw cut ls rs → Bool) :
    run (program cut ls rs stationH) (basis x) y = CutKernel.entries (ports cut ls rs stationH) x y := by
  let s := ports cut ls rs stationH
  let tick : CutKernel.Tick (PaperRaw cut ls rs) := ⟨[],s⟩
  have h := CutKernel.basis_entry [tick] (by simp [CutKernel.Fresh,tick]) x y
  change run [TerminalChain.boundary _] (NativeBank.action [] (basis x)) y = _ at h
  have emptyBank : NativeBank.action ([] : Bank.Poly (PaperRaw cut ls rs)) (basis x) = basis x := by
    funext u; simp [NativeBank.action,Bank.eval,Slots.phase]
  rw [emptyBank] at h
  simpa [program,Bank.eval,Slots.phase,CutKernel.entry,tick,s] using h

/-- The matrix formula keeps every unselected qubit, including arbitrary
in-block spectators. It applies by linearity to entangled inputs. -/
theorem exact_action (stationH : Bool) (ψ : Ket (PaperRaw cut ls rs)) (y : PaperRaw cut ls rs → Bool) :
    run (program cut ls rs stationH) ψ y =
      ∑ x, ψ x * CutKernel.entries (ports cut ls rs stationH) x y := by
  classical
  have expand : ψ = ∑ x, ψ x • basis x := by
    funext z; simp [Finset.sum_apply,basis,mul_ite]
  conv_lhs => rw [← linearRun_apply,expand,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearRun_apply,basis_action]

private theorem match_side (m : ℕ) (odd flip : Bool) (i : Fin m) (b : Bool) :
    ((((NativeBellMatching.siteMatching m odd flip) (i,b)).val % 2) == 1) = b := by
  let π := NativeBellMatching.siteMatching m odd flip
  have h (j : Fin (2*m)) : (π.symm j).2 = (j.val % 2 == 1) := by
    change (if h : j.val % 2 = 0 then (_, false) else (_, true) : Fin m × Bool).2 = _
    split
    · rename_i h; simp [h]
    · rename_i h; simp [show j.val % 2 = 1 by omega]
  exact ((h (π (i,b))).symm.trans (congrArg Prod.snd (π.symm_apply_apply _)))

/-- The B and ABA matchings share the same second-endpoint basis. -/
theorem matched_ports {m : ℕ} {odd flip : Bool} {edge : ℕ × ℕ}
    (h : edge ∈ matching (2*m) odd flip) :
    (edge.1 % 2 == 1) = false ∧ (edge.2 % 2 == 1) = true := by
  rw [← NativeBellMatching.generated_pairs] at h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨match_side m odd flip i false,match_side m odd flip i true⟩

private theorem edge_present (e : Wire × Wire) (h : e ∈ defaultEdges cut ls rs) :
    ∃ a b : PaperRaw cut ls rs, paperName cut ls rs a = e.1 ∧ paperName cut ls rs b = e.2 := by
  let es := defaultEdges cut ls rs
  have mem1 : e.1 ∈ PreparationGraph.names es := List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨e,h,by simp⟩)
  have mem2 : e.2 ∈ PreparationGraph.names es := List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨e,h,by simp⟩)
  exact ⟨place _ es _ ⟨e.1,mem1⟩,place _ es _ ⟨e.2,mem2⟩,name_place ..,name_place ..⟩

private theorem endpoint_present (m : ℕ) (odd : Bool) (wire : ℕ → Wire)
    (defaultPairs : ∀ e ∈ matching (2*m) odd false, (wire e.1,wire e.2) ∈ defaultEdges cut ls rs)
    (n : Fin (2*m)) : ∃ q : PaperRaw cut ls rs, paperName cut ls rs q = wire n.val := by
  let π := NativeBellMatching.siteMatching m odd false
  obtain ⟨⟨i,b⟩,rfl⟩ := π.surjective n
  let e : ℕ × ℕ := ((π (i,false)).val,(π (i,true)).val)
  have he : e ∈ matching (2*m) odd false := by
    rw [← NativeBellMatching.generated_pairs]
    exact List.mem_map.mpr ⟨i,by simp,rfl⟩
  obtain ⟨q,t,hq,ht⟩ := edge_present cut ls rs _ (defaultPairs e he)
  cases b
  · exact ⟨q,hq⟩
  · exact ⟨t,ht⟩

private theorem even_count {k : ℕ} {sub : List (Fin k)} (h : sub ∈ subsets k) :
    ∃ m, 2^k = 2*m := by
  cases k with
  | zero => simp [subsets] at h
  | succ k => exact ⟨2^k,by simp [pow_succ,Nat.mul_comm]⟩

def hotName (s : OldSite A) (early : Bool) (sub : List (Fin s.axes.length)) (j : ℕ) :=
  if early then Wire.early s.id (sub.map Fin.val) j none else Wire.lateBell s.id (sub.map Fin.val) j

/-- For every generated matching, including the non-default choice, both
physical ports exist and exactly its second endpoint receives a Hadamard. -/
theorem one_hot_ports (s : OldSite A) (early : Bool) (hs : s ∈ if early then ls else rs)
    (sub : List (Fin s.axes.length)) (used : sub ∈ subsets s.axes.length) (flip : Bool)
    {e : ℕ × ℕ} (he : e ∈ matching (2^s.axes.length) (sub.length % 2 == 1) flip) (stationH : Bool) :
    ∃ q t : PaperRaw cut ls rs, paperName cut ls rs q = hotName s early sub e.1 ∧
      paperName cut ls rs t = hotName s early sub e.2 ∧
      q ∉ ports cut ls rs stationH ∧ t ∈ ports cut ls rs stationH := by
  obtain ⟨m,size⟩ := even_count used
  let odd := sub.length % 2 == 1
  let wire := hotName s early sub
  have base (z : ℕ × ℕ) (hz : z ∈ matching (2*m) odd false) :
      (wire z.1,wire z.2) ∈ defaultEdges cut ls rs := by
    rw [← size] at hz
    cases early with
    | false =>
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨s,by simpa using hs,List.mem_append_left _ ?_⟩
      exact List.mem_flatMap.mpr ⟨sub,used,List.mem_map.mpr ⟨z,hz,rfl⟩⟩
    | true =>
      apply List.mem_append_left
      refine List.mem_flatMap.mpr ⟨s,by simpa using hs,?_⟩
      exact List.mem_flatMap.mpr ⟨sub,used,List.mem_map.mpr ⟨z,hz,rfl⟩⟩
  rw [size,← NativeBellMatching.generated_pairs] at he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  let π := NativeBellMatching.siteMatching m odd flip
  obtain ⟨q,hq⟩ := endpoint_present cut ls rs m odd wire base (π (i,false))
  obtain ⟨t,ht⟩ := endpoint_present cut ls rs m odd wire base (π (i,true))
  refine ⟨q,t,hq,ht,?_,?_⟩
  · rw [mem_ports,hq]
    cases early <;> simp [wire,hotName,select,π,match_side]
  · rw [mem_ports,ht]
    cases early <;> simp [wire,hotName,select,π,match_side]

/-- Both physical sides of each station occur in the default graph. Apart
from the one-hot endpoints, only the outgoing side may receive an H. -/
theorem route_ports (s : OldSite A) (hs : s ∈ rs) (r : Route Wire)
    (hr : r ∈ routes (right cut ls s)) (stamp : Wire × Hop Wire) (hstamp : stamp ∈ r.program)
    (rail : Bool) (p : Fin (r.program.length+1)) (stationH : Bool) :
    ∃ a b : PaperRaw cut ls rs,
      paperName cut ls rs a = stamp.2.incoming rail p ∧
      paperName cut ls rs b = stamp.2.outgoing rail p ∧
      a ∉ ports cut ls rs stationH ∧ (b ∈ ports cut ls rs stationH ↔ stationH) := by
  let e := (stamp.2.incoming rail p,stamp.2.outgoing rail p)
  have h : e ∈ defaultEdges cut ls rs := by
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨s,hs,List.mem_append_right _ ?_⟩
    refine List.mem_flatMap.mpr ⟨r,hr,List.mem_append_left _ ?_⟩
    refine List.mem_flatMap.mpr ⟨stamp,hstamp,?_⟩
    exact List.mem_flatMap.mpr ⟨rail,by cases rail <;> simp,List.mem_map.mpr ⟨p.val,List.mem_range.mpr p.isLt,rfl⟩⟩
  obtain ⟨a,b,ha,hb⟩ := edge_present cut ls rs e h
  refine ⟨a,b,ha,hb,?_,?_⟩
  all_goals rw [mem_ports]
  all_goals obtain ⟨sub,_,hr⟩ := List.mem_flatMap.mp hr
  all_goals obtain ⟨j,_,hr⟩ := List.mem_flatMap.mp hr
  all_goals obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  all_goals obtain ⟨⟨control,k⟩,_,rfl⟩ := List.mem_map.mp hstamp
  · simp [ha,e,right,select]
  · simp [hb,e,right,select]

end DepthReduction.Pairing.BlockBasis
