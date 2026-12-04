module

public import DepthReduction.BlockSize

/-! # The fifth-power site bound for the actual pairing pass -/

@[expose] public section

namespace DepthReduction.Pairing
open Bank

variable {α : Type} [DecidableEq α]

def neighborsFit (cut : ℕ → α → Bool) (j d a : ℕ) (bs : List (Poly α)) :=
  ∀ (pre : List (Poly α)) l r rest, bs = pre ++ l :: r :: rest →
    Interface (cut (j+pre.length+1)) (number (j+pre.length) l)
      (number (j+pre.length+1) r) d a

theorem all_neighbors (ps : List (Poly α)) (cut : ℕ → α → Bool) (d : ℕ)
    (arity : ∀ p ∈ ps, degreeLE p d) : neighborsFit cut 0 d (OccurrenceGraph.graph ps cut).degree ps := by
  intro pre l r rest eq
  subst ps
  let i : Fin (pre ++ l::r::rest).length := ⟨pre.length,by simp⟩
  let j : Fin (pre ++ l::r::rest).length := ⟨pre.length+1,by simp⟩
  have h := graph_interface (pre ++ l::r::rest) cut i j rfl d arity
  simpa [i,j,List.get_eq_getElem,List.getElem_append_right] using h

theorem Interface.emptyRight (c : α → Bool) (ls : List (OldSite α)) (d a : ℕ)
    (arity : ∀ s ∈ ls, s.axes.length ≤ d) (uniq : (ls.map OldSite.id).Nodup) :
    Interface c ls [] d a := by
  exact ⟨arity,by simp,uniq,by simp,by simp,by simp,by simp⟩

omit [DecidableEq α] in
private theorem numbered_length (j : ℕ) (p : Poly α) : (number j p).length = p.length := by
  simp [number]

/-- The common two-bank traversal, specified at the three list shapes used by
both compilers. A backend supplies its own physical switches and frames. -/
structure SiteEmitter (α : Type) [DecidableEq α] where
  block : (α → Bool) → (α → Bool) → List (OldSite α) → List (OldSite α) → Frames α → Block α
  run : (ℕ → α → Bool) → ℕ → Block α → List (Poly α) → List (Poly Wire)
  done : ∀ cut j prev, run cut j prev [] = [writes prev.outputs]
  single : ∀ cut j prev l,
    let b := block (cut j) (cut (j+1)) (number j l) [] prev.outgoing
    run cut j prev [l] = [Junction.compile b.rows ++ writes prev.outputs, writes b.outputs]
  pair : ∀ cut j prev l r tail,
    let b := block (cut j) (cut (j+1)) (number j l) (number (j+1) r) prev.outgoing
    run cut j prev (l::r::tail) = (Junction.compile b.rows ++ writes prev.outputs) :: run cut (j+2) b tail
  sites : ∀ {outer inner ls rs prev d a}, Interface inner ls rs d a →
    Interface outer (prev.map Sigma.fst) ls d a → FramesFit prev d a →
    let b := block outer inner ls rs prev
    (Junction.compile b.rows).length + (writes b.outputs).length ≤
      (ls.length+rs.length)*(blockConstant d*(a+1)^5)
  names : ∀ {outer inner ls rs prev}, (block outer inner ls rs prev).outgoing.map Sigma.fst = rs
  fit : ∀ {outer inner ls rs prev d a}, Interface inner ls rs d a →
    FramesFit (block outer inner ls rs prev).outgoing d a

private theorem SiteEmitter.emit_sites (E : SiteEmitter α) (cut : ℕ → α → Bool) (j d a : ℕ) (prev : Block α) (bs : List (Poly α))
    (arity : ∀ p ∈ bs, degreeLE p d) (edges : neighborsFit cut j d a bs)
    (first : ∀ l ∈ bs.head?, Interface (cut j) (prev.outgoing.map Sigma.fst) (number j l) d a)
    (fit : FramesFit prev.outgoing d a) :
    ((E.run cut j prev bs).map List.length).sum ≤
      (writes prev.outputs).length + (bs.map List.length).sum*(blockConstant d*(a+1)^5) := by
  induction bs using List.twoStepInduction generalizing j prev with
  | nil => simp [E.done]
  | singleton l =>
    let ls := number j l
    have I := Interface.emptyRight (cut (j+1)) ls d a
      (numbered_arity _ j (arity l (by simp))) (number_unique j l)
    have h := E.sites I (first l (by simp)) fit
    simp only [E.single,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_append,Nat.add_zero]
    simp only [ls,numbered_length,List.length_nil,Nat.add_zero] at h
    omega
  | cons_cons l r tail ih =>
    let b := E.block (cut j) (cut (j+1)) (number j l) (number (j+1) r) prev.outgoing
    have I : Interface (cut (j+1)) (number j l) (number (j+1) r) d a := by
      simpa using edges [] l r tail rfl
    have P := first l (by simp)
    have h := E.sites I P fit
    have subEdges : neighborsFit cut (j+2) d a tail := by
      intro pre x y rest eq
      have hh := edges (l::r::pre) x y rest (by simp [eq])
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
    have next : ∀ x ∈ tail.head?, Interface (cut (j+2)) (b.outgoing.map Sigma.fst)
        (number (j+2) x) d a := by
      intro x hx
      rw [show b.outgoing.map Sigma.fst = number (j+1) r from E.names]
      cases tail with
      | nil => simp at hx
      | cons v vs =>
        obtain rfl : v = x := by simpa using hx
        simpa [Nat.add_assoc] using edges [l] r v vs rfl
    have remainder := ih (j+2) b (fun p hp => arity p (by simp [hp])) subEdges next (E.fit I)
    rw [E.pair]
    change (Junction.compile b.rows ++ writes prev.outputs).length +
      ((E.run cut (j+2) b tail).map List.length).sum ≤ _
    change (Junction.compile b.rows).length + (writes b.outputs).length ≤ _ at h
    simp only [numbered_length] at h
    simp only [List.map_cons,List.sum_cons,List.length_append,Nat.add_mul]
    rw [Nat.add_mul] at h
    omega

/-- If the actual input occurrence graph has maximum degree a, the actual
rewrite produces at most L * K(d) * (a+1)^5 monomial occurrences. L counts
positions, so duplicate input monomials are charged separately. -/
theorem SiteEmitter.run_sites (E : SiteEmitter α) (ps : List (Poly α)) (cut : ℕ → α → Bool) (d : ℕ)
    (arity : ∀ p ∈ ps, degreeLE p d) :
    ((E.run cut 0 ⟨[],[],[]⟩ ps).map List.length).sum ≤
      (ps.map List.length).sum * (blockConstant d*((OccurrenceGraph.graph ps cut).degree+1)^5) := by
  apply (E.emit_sites cut 0 d _ ⟨[],[],[]⟩ ps arity (all_neighbors ps cut d arity) ?_ (by simp [FramesFit])).trans
  · simp [writes,sum]
  · intro l hl
    have mem : l ∈ ps := by cases ps <;> simp_all
    exact ⟨by simp,numbered_arity _ _ (arity l mem),by simp,number_unique ..,by simp,by simp,by simp⟩

private def paperEmitter : SiteEmitter α where
  block := makeBlock
  run := emit
  done := by intros; rfl
  single := by intros; rfl
  pair := by intros; rfl
  sites := block_sites
  names := outgoing_sites
  fit := outgoing_fit

theorem rewrite_sites (ps : List (Poly α)) (cut : ℕ → α → Bool) (d : ℕ)
    (arity : ∀ p ∈ ps, degreeLE p d) :
    ((rewrite cut ps).map List.length).sum ≤
      (ps.map List.length).sum * (blockConstant d*((OccurrenceGraph.graph ps cut).degree+1)^5) :=
  paperEmitter.run_sites ps cut d arity

end DepthReduction.Pairing
