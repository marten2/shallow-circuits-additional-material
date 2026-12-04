module

public import DepthReduction.ProbeProgram

/-! # Generating corrected site readouts

Subset and transposition loops mirror the unrestricted constructions in the
physical and symbolic supplements. The caller supplies the addresses of the
physical wires at the destination where this readout will be consumed.
-/

@[expose] public section

namespace DepthReduction.SiteCompiler
open Bank

/-- One-hot positions of a k-ary site. The empty subset needs no register. -/
def subsets (k : ℕ) := (List.finRange k).sublists.filter (fun s => !s.isEmpty)

def A (n : ℕ) (odd : Bool) (j : ℕ) := (n + (if odd then 0 else 2) - j) % n

def B (n j : ℕ) := (n + 1 - j) % n

/-- Even endpoints are first in both matchings. -/
def matching (n : ℕ) (odd flip : Bool) :=
  (List.range (n / 2)).map fun i =>
    let j := 2 * i
    (j, if flip then A n odd (B n (A n odd j)) else B n j)

def graphPhase (edges : List (ℕ × ℕ)) (bit : ℕ → α) : Poly α :=
  quadratic (edges.map fun (i,j) => (lit (bit i), lit (bit j)))

theorem graph_degree (edges : List (ℕ × ℕ)) (bit : ℕ → α) :
    degreeLE (graphPhase edges bit) 2 := by
  apply degree_quadratic (d := 1)
  intro e he
  obtain ⟨⟨i,j⟩, _, rfl⟩ := List.mem_map.mp he
  exact ⟨degree_lit _, degree_lit _⟩

/-- Each left subset receives the parity of the relevant written input flips.
Bell endpoints here are the copies allocated for one specific receiver. -/
structure Left (α : Type*) (k : ℕ) where
  flip : Fin k → α
  z : Fin k → α
  exit : Fin k → α
  bell : List (Fin k) → ℕ → α

def Left.singlet (l : Left α k) (s : List (Fin k)) :=
  let n := 2 ^ k
  let odd := s.length % 2 == 1
  select (sum (s.map fun i => lit (l.flip i)))
    (graphPhase (matching n odd false) (l.bell s))
    (graphPhase (matching n odd true) (l.bell s))

theorem Left.degree_singlet (l : Left α k) (s : List (Fin k)) : degreeLE (l.singlet s) 3 := by
  apply degree_select (a := 1) (b := 2) _ (graph_degree _ _) (graph_degree _ _)
  apply degree_sum
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact degree_lit _

def Left.corrected (l : Left α k) (i : Fin k) : Poly α :=
  lit (l.z i) ++ lit (l.exit i) ++ sum (((subsets k).filter (·.contains i)).map l.singlet)

theorem Left.degree_corrected (l : Left α k) (i : Fin k) : degreeLE (l.corrected i) 3 := by
  apply degree_add (degree_add (degree_mono (degree_lit _) (by decide))
    (degree_mono (degree_lit _) (by decide)))
  apply degree_sum
  intro p hp
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
  exact l.degree_singlet s

/-- Nontrivial disjoint swaps of A. Each predicate occurrence has its own
set of fresh stations, including when two predicates are textually equal. -/
def transpositions (n : ℕ) (odd : Bool) :=
  ((List.range n).filter fun j => j < A n odd j).map fun j => (j, A n odd j)

structure Right (α : Type*) (k : ℕ) where
  z : Fin k → α
  exit : Fin k → α
  bell : List (Fin k) → ℕ → α
  /-- Native summands and the individual monomials of the incoming left readouts. -/
  predicates : Fin k → Poly α
  cubic : ∀ i, degreeLE (predicates i) 3
  station : List (Fin k) → ℕ → ℕ → ℕ → ProbeProgram.Hop α
  probeExit : List (Fin k) → ℕ → ℕ → Bool → ℕ → α

def Right.terms (r : Right α k) (s : List (Fin k)) := s.flatMap r.predicates

private theorem Right.short (r : Right α k) (s : List (Fin k)) (i : Fin (r.terms s).length) :
    ((r.terms s)[i]).length ≤ 3 := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp (List.getElem_mem (l := r.terms s) i.isLt)
  exact r.cubic j _ hj

def Right.route (r : Right α k) (s : List (Fin k)) (j : ℕ) (i : Fin (r.terms s).length) :
    ProbeProgram.Route α where
  program := ((r.terms s)[i]).zipIdx.map (fun (a,h) => (a,r.station s j i h))
  exits := r.probeExit s j i
  small := by simpa using r.short s i

/-- Sum the pairwise Pauli frames landing at one physical endpoint. -/
def Right.errorAt (r : Right α k) (s : List (Fin k)) (rail : Bool) (endpoint : ℕ) : Poly α :=
  let swaps := (transpositions (2 ^ k) (s.length % 2 == 1)).filter
    (fun (a,b) => endpoint == a || endpoint == b)
  sum (swaps.flatMap fun (j,_) =>
    (List.finRange (r.terms s).length).map fun i => (r.route s j i).compile rail)

theorem Right.degree_error (r : Right α k) (s : List (Fin k)) (rail : Bool) (j : ℕ) :
    degreeLE (r.errorAt s rail j) 4 := by
  apply degree_sum
  intro p hp
  obtain ⟨⟨q,_⟩, _, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact (r.route s q i).degree rail

/-- For the phase label at the even endpoint use the ZZ frame (second rail).
For the parity label at the odd endpoint use the XX frame (first rail). -/
def Right.shifted (r : Right α k) (s : List (Fin k)) (phaseLabel : Bool) (e o : ℕ) :=
  lit (r.bell s (if phaseLabel then e else o)) ++
    r.errorAt s phaseLabel e ++ r.errorAt s phaseLabel o

theorem Right.degree_shifted (r : Right α k) (s : List (Fin k)) (phaseLabel : Bool) (e o : ℕ) :
    degreeLE (r.shifted s phaseLabel e o) 4 :=
  degree_add (degree_add (degree_mono (degree_lit _) (by decide)) (r.degree_error s phaseLabel e)) (r.degree_error s phaseLabel o)

def Right.singlet (r : Right α k) (s : List (Fin k)) :=
  quadratic ((matching (2 ^ k) false false).map fun (e,o) =>
    (r.shifted s true e o, r.shifted s false e o))

theorem Right.degree_singlet (r : Right α k) (s : List (Fin k)) : degreeLE (r.singlet s) 8 := by
  apply degree_quadratic (d := 4)
  intro p hp
  obtain ⟨⟨e,o⟩, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨r.degree_shifted s true e o, r.degree_shifted s false e o⟩

def Right.corrected (r : Right α k) (i : Fin k) : Poly α :=
  lit (r.z i) ++ lit (r.exit i) ++ sum (((subsets k).filter (·.contains i)).map r.singlet)

theorem Right.degree_corrected (r : Right α k) (i : Fin k) : degreeLE (r.corrected i) 8 := by
  apply degree_add (degree_add (degree_mono (degree_lit _) (by decide))
    (degree_mono (degree_lit _) (by decide)))
  apply degree_sum
  intro p hp
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
  exact r.degree_singlet s

/-- Package an actual generated site for use in the transfer rows. -/
def Left.frame (l : Left α k) (i : Fin k) : Junction.FrameTerm α :=
  ⟨l.corrected i, degree_mono (l.degree_corrected i) (by decide)⟩

def Right.frame (r : Right α k) (i : Fin k) : Junction.FrameTerm α :=
  ⟨r.corrected i, r.degree_corrected i⟩

end DepthReduction.SiteCompiler
