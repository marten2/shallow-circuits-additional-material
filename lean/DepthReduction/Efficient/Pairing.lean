module

public import DepthReduction.Efficient.Probe
public import DepthReduction.Seed

/-! # Three-bank compiler using the six-qubit probe

The paper and optimized compilers share the seed, slot addresses and junction
assembly. This module supplies the optimized probe graph and outgoing frame.
-/

@[expose] public section

namespace DepthReduction.Efficient
open Pairing Bank Junction SiteCompiler

variable [DecidableEq α]

def path (id : SiteId) (sub : List ℕ) (swap pred : ℕ) : Probe Wire :=
  ⟨fun b => .probeExit id sub swap pred b 0, fun b => .probeExit id sub swap pred b 1,
    fun b => .probeExit id sub swap pred b 2⟩

/-- Enumerate the physical graph for every predicate and transposition of this site. -/
def probeEdges (r : OldSite α) (R : Right Wire r.axes.length) :=
  (subsets r.axes.length).flatMap fun sub =>
    (transpositions (2^r.axes.length) (sub.length%2 == 1)).flatMap fun sw =>
      (List.finRange (R.terms sub).length).flatMap fun (i : Fin (R.terms sub).length) =>
        (path r.id (sub.map Fin.val) sw.1 i).edges ((R.terms sub).get i)

def fixedEdges (es : List (Option Wire × (Wire × Wire))) := es.filterMap fun (c,e) =>
  if c.isNone then some e else none

def switchedEdges (es : List (Option Wire × (Wire × Wire))) := es.filterMap fun (c,e) =>
  c.map (fun b => (⟨b,[e]⟩ : Switch))

def errorAt (r : OldSite α) (R : Right Wire r.axes.length) (sub : List (Fin r.axes.length))
    (rail : Bool) (v : ℕ) : Poly Wire :=
  sum (((transpositions (2^r.axes.length) (sub.length%2 == 1)).filter
    (fun (j,k) => v == j || v == k)).flatMap fun (j,_) =>
      (List.finRange (R.terms sub).length).map fun (i : Fin (R.terms sub).length) =>
        (path r.id (sub.map Fin.val) j i).correction ((R.terms sub).get i) rail)

def shifted (r : OldSite α) (R : Right Wire r.axes.length) (sub : List (Fin r.axes.length))
    (rail : Bool) (e o : ℕ) :=
  lit (R.bell sub (if rail then e else o)) ++ errorAt r R sub rail e ++ errorAt r R sub rail o

def singlet (r : OldSite α) (R : Right Wire r.axes.length) (sub : List (Fin r.axes.length)) :=
  quadratic ((matching (2^r.axes.length) false false).map fun (e,o) =>
    (shifted r R sub true e o,shifted r R sub false e o))

def corrected (r : OldSite α) (R : Right Wire r.axes.length) (i : Fin r.axes.length) :=
  lit (R.z i) ++ lit (R.exit i) ++ sum (((subsets r.axes.length).filter (·.contains i)).map (singlet r R))

omit [DecidableEq α] in
theorem corrected_degree (r : OldSite α) (R : Right Wire r.axes.length) (i : Fin r.axes.length) :
    degreeLE (corrected r R i) 6 := by
  have herr sub b v : degreeLE (errorAt r R sub b v) 3 := by
    apply degree_sum; intro p hp
    obtain ⟨⟨j,k⟩,_,hh⟩ := List.mem_flatMap.mp hp
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hh
    exact Probe.correction_degree _ _ _
  have hshift sub b e o : degreeLE (shifted r R sub b e o) 3 :=
    degree_add (degree_add (degree_mono (degree_lit _) (by decide)) (herr sub b e)) (herr sub b o)
  apply degree_add (degree_add (degree_mono (degree_lit _) (by decide)) (degree_mono (degree_lit _) (by decide)))
  apply degree_sum; intro p hp
  obtain ⟨sub,_,rfl⟩ := List.mem_map.mp hp
  apply degree_quadratic (d := 3)
  intro p hp
  obtain ⟨⟨e,o⟩,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨hshift sub true e o,hshift sub false e o⟩

def frame (r : OldSite α) (R : Right Wire r.axes.length) (i : Fin r.axes.length) : FrameTerm Wire :=
  ⟨corrected r R i, degree_mono (corrected_degree r R i) (by decide)⟩

def block (outer inner : α → Bool) (ls rs : List (OldSite α)) (prev : Frames α) :=
  assembleBlock outer inner ls rs prev
    (rs.flatMap fun r => switchedEdges (probeEdges r (right inner ls r)))
    (fun r => frame r (right inner ls r))

private def Six (fs : Frames α) := ∀ z ∈ fs, ∀ i, degreeLE ((z.2 i).expand) 6

private theorem six_out (outer inner : α → Bool) (ls rs : List (OldSite α)) (prev : Frames α) :
    Six (block outer inner ls rs prev).outgoing := by
  intro z hz i
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
  exact corrected_degree r _ i

private theorem row_ten (r : Row Wire) (h : ∀ f ∈ r.incoming, degreeLE f.expand 6) :
    degreeLE r.compile 10 := by
  apply degree_mul (a := 6) (b := 4)
  · apply degree_add (degree_mono (degree_lit _) (by decide))
    apply degree_sum
    intro p hp; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp; exact h f hf
  · apply degree_add
    · apply degree_quadratic (d := 2)
      intro p hp; obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨x.degree,y.degree⟩
    · apply degree_sum; intro p hp; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
      exact degree_mono (degree_lit _) (by decide)

private theorem block_degree (outer inner : α → Bool) (ls rs : List (OldSite α)) (prev : Frames α)
    (h : Six prev) : degreeLE (Junction.compile (block outer inner ls rs prev).rows) 10 := by
  apply degree_sum; intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  apply row_ten; intro f hf
  simp only [block,assembleBlock,List.mem_append] at hq
  rcases hq with (hL|hR)|hN
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp hL
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact h z hz j
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp hR
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    simp [rightRow] at hf
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp hN
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    simp [nativeRow] at hf

private theorem writes_ten (out : List (FrameTerm Wire × Wire)) : degreeLE (writes out) 10 := by
  apply degree_sum; intro p hp
  obtain ⟨⟨f,w⟩,_,rfl⟩ := List.mem_map.mp hp
  exact degree_mono (degree_mul f.degree (degree_lit w)) (by decide)

def emit (cut : ℕ → α → Bool) (j : ℕ) (prev : Block α) : List (Poly α) → List (Poly Wire)
  | [] => [writes prev.outputs]
  | [l] =>
    let b := block (cut j) (cut (j+1)) (number j l) [] prev.outgoing
    [Junction.compile b.rows ++ writes prev.outputs,writes b.outputs]
  | l::r::tail =>
    let b := block (cut j) (cut (j+1)) (number j l) (number (j+1) r) prev.outgoing
    (Junction.compile b.rows ++ writes prev.outputs) :: emit cut (j+2) b tail

private theorem emit_bounds (cut : ℕ → α → Bool) (j : ℕ) (prev : Block α) (ps : List (Poly α))
    (h : Six prev.outgoing) : (emit cut j prev ps).length = pairCount ps.length ∧
    ∀ p ∈ emit cut j prev ps, degreeLE p 10 := by
  induction ps using List.twoStepInduction generalizing j prev with
  | nil => simp [emit,pairCount,writes_ten]
  | singleton l =>
    simp only [emit,List.length_cons,List.length_nil,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨rfl,fun p hp => hp.elim (fun eq => eq ▸ degree_add (block_degree _ _ _ _ _ h) (writes_ten _))
      (fun eq => eq ▸ writes_ten _)⟩
  | cons_cons l r rest ih =>
    have recBound := ih (j+2) _ (six_out (cut j) (cut (j+1)) (number j l) (number (j+1) r) prev.outgoing)
    simp only [emit,List.length_cons,recBound.1,List.mem_cons]
    refine ⟨by unfold pairCount; omega,?_⟩
    rintro p (rfl|hp)
    · exact degree_add (block_degree _ _ _ _ _ h) (writes_ten _)
    · exact recBound.2 p hp

def rewrite (cut : ℕ → α → Bool) (ps : List (Poly α)) := emit cut 0 ⟨[],[],[]⟩ ps

theorem rewrite_bounds (cut : ℕ → α → Bool) (ps : List (Poly α)) :
    (rewrite cut ps).length = pairCount ps.length ∧ ∀ p ∈ rewrite cut ps, degreeLE p 10 :=
  emit_bounds cut 0 _ ps (by simp [Six])

/-- One further pass takes four banks to three, after the paper's stopping rule. -/
def reduce {α : Type} [DecidableEq α] (cut : ℕ → α → Bool) (ps : List (Poly α)) :
    List (Poly α) ⊕ List (Poly Wire) :=
  if ps.length ≤ 3 then .inl ps else
    let next := rewrite cut ps
    match reduce nextCut next with
    | .inl q | .inr q => .inr q
termination_by ps.length
decreasing_by have := (rewrite_bounds cut ps).1; unfold pairCount at this; omega

def BoundedResult {α : Type} : List (Poly α) ⊕ List (Poly Wire) → Prop
  | .inl q => q.length ≤ 3 ∧ ∀ p ∈ q, degreeLE p 10
  | .inr q => q.length ≤ 3 ∧ ∀ p ∈ q, degreeLE p 10

theorem reduce_bounds {α : Type} [DecidableEq α] (cut : ℕ → α → Bool) (ps : List (Poly α))
    (arity : ∀ p ∈ ps, degreeLE p 10) : BoundedResult (reduce cut ps) := by
  by_cases short : ps.length ≤ 3
  · rw [reduce,ite_eq_left short]
    exact ⟨short,arity⟩
  · rw [reduce,ite_eq_right short]
    have h := reduce_bounds nextCut (rewrite cut ps) (rewrite_bounds cut ps).2
    dsimp only
    cases eq : reduce nextCut (rewrite cut ps) <;> rw [eq] at h <;> exact h
termination_by ps.length
decreasing_by have := (rewrite_bounds cut ps).1; unfold pairCount at this; omega

def fromCircuit (source : Circuit.Program (Fin n)) :=
  reduce Seed.cut (Seed.emit 0 (fun _ => []) (source.map Seed.ofPhysical))

theorem fromCircuit_bounds (source : Circuit.Program (Fin n)) :
    BoundedResult (fromCircuit source) :=
  reduce_bounds Seed.cut _ (fun p hp => degree_mono (Seed.emit_degree 0 (fun _ => []) (source.map Seed.ofPhysical) (by simp [degreeLE]) p hp) (by decide))

end DepthReduction.Efficient
