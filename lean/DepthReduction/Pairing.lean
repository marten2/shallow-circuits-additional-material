module

public import DepthReduction.SiteCompiler
public import DepthReduction.Bounds

/-! # One pass on an arbitrary chain of monomial banks

The input supplies the changing coordinates of each Hadamard cut. Sites are
numbered by (bank, monomial occurrence). Each call creates a fresh collection
of wire names. These names can themselves be the input variables of the next
pass. Only the active chain is generated here.
-/

@[expose] public section

namespace DepthReduction.Pairing
open Bank Junction SiteCompiler

structure SiteId where
  bank : ℕ
  occurrence : ℕ
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

structure OldSite (α : Type*) where
  id : SiteId
  axes : List α

/-- Local destination is none. A real destination names its entire receiving
site, irrespective of the number of literal occurrences sent to it. -/
inductive Wire where
  | source (s : SiteId) (axis : ℕ)
  | pauliZ (s : SiteId) (axis : ℕ)
  | dataExit (s : SiteId) (axis : ℕ) (destination : Option SiteId)
  | write (s : SiteId) (axis : ℕ) (destination : Option SiteId)
  | early (s : SiteId) (subset : List ℕ) (endpoint : ℕ) (destination : Option SiteId)
  | lateBell (s : SiteId) (subset : List ℕ) (endpoint : ℕ)
  | station (s : SiteId) (subset : List ℕ) (swap predicate hop : ℕ)
      (incoming rail : Bool) (path : ℕ)
  | probeExit (s : SiteId) (subset : List ℕ) (swap predicate : ℕ) (rail : Bool) (path : ℕ)
  | terminal (s : SiteId) (axis : ℕ)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def number (index : ℕ) (bank : Poly α) : List (OldSite α) :=
  bank.zipIdx.map fun (axes,pos) => ⟨⟨index,pos⟩, axes⟩

def left (s : OldSite α) (dst : Option SiteId) : Left Wire s.axes.length where
  flip i := .write s.id i dst
  z i := .pauliZ s.id i
  exit i := .dataExit s.id i dst
  bell subset j := .early s.id (subset.map Fin.val) j dst

variable [DecidableEq α]

/-- Earlier extracted axes anticommuting across this Hadamard cut. In a
coordinate bank these are exactly the occurrences of the same changing wire. -/
def predecessors (cut : α → Bool) (earlier : List (OldSite α)) (axis : α) :=
  earlier.flatMap fun s =>
    ((List.finRange s.axes.length).filter fun i => cut axis && decide (s.axes[i] = axis)).map
      fun i => (⟨s,i⟩ : (p : OldSite α) × Fin p.axes.length)

def inherited (cut : α → Bool) (earlier : List (OldSite α)) (r : OldSite α)
    (i : Fin r.axes.length) : Poly Wire :=
  lit (.write r.id i none) ++ sum ((predecessors cut earlier r.axes[i]).map
    fun ⟨s,j⟩ => (left s (some r.id)).corrected j)

theorem inherited_degree (cut : α → Bool) (earlier : List (OldSite α)) (r : OldSite α)
    (i : Fin r.axes.length) : degreeLE (inherited cut earlier r i) 3 := by
  apply degree_add (degree_mono (degree_lit _) (by decide))
  apply degree_sum
  intro p hp
  obtain ⟨⟨s,j⟩, _, rfl⟩ := List.mem_map.mp hp
  exact (left s (some r.id)).degree_corrected j

def right (cut : α → Bool) (earlier : List (OldSite α)) (r : OldSite α) : Right Wire r.axes.length where
  z i := .pauliZ r.id i
  exit i := .dataExit r.id i none
  bell subset j := .lateBell r.id (subset.map Fin.val) j
  predicates := inherited cut earlier r
  cubic := inherited_degree cut earlier r
  station s j p h :=
    ⟨fun rail path => .station r.id (s.map Fin.val) j p h true rail path,
     fun rail path => .station r.id (s.map Fin.val) j p h false rail path⟩
  probeExit s j p := .probeExit r.id (s.map Fin.val) j p

structure Switch where
  control : Wire
  difference : List (Wire × Wire)

/-- Graph phase difference of the identity and the one-step cyclic matching,
on each of the two rails. The program tests one literal per station. -/
def routeSwitches (r : ProbeProgram.Route Wire) : List Switch :=
  r.program.map fun (control,hop) =>
    let width := r.program.length + 1
    let pairs := [false,true].flatMap fun rail =>
      (List.range width).flatMap fun p =>
        [(hop.incoming rail p, hop.outgoing rail p),
         (hop.incoming rail p, hop.outgoing rail ((p+1) % width))]
    ⟨control,pairs⟩

def switches (r : Right Wire k) : List Switch :=
  (subsets k).flatMap fun s =>
    (transpositions (2 ^ k) (s.length % 2 == 1)).flatMap fun (j,_) =>
      (List.finRange (r.terms s).length).flatMap fun i => routeSwitches (r.route s j i)

/-- Gather switch differences by their literal selector. -/
def selected (all : List Switch) (test : Wire → Bool) : List (Wire × Wire) :=
  (all.filter (fun sw => test sw.control)).flatMap Switch.difference

def destinations (cut : α → Bool) (s : OldSite α) (rs : List (OldSite α)) :=
  none :: ((rs.filter fun r => r.axes.any fun a => cut a && s.axes.contains a).map (some ·.id))

def earlyEndpoint (s : OldSite α) (all : List Switch) (dest : List (Option SiteId))
    (sub : List ℕ) (j : ℕ) : Endpoint Wire :=
  ⟨dest.map (.early s.id sub j ·), selected all (fun
      | .early id ss h _ => id == s.id && ss == sub && h == j
      | _ => false)⟩

def literal (a : Wire) : Endpoint Wire := ⟨[a],[]⟩

def direct (s : OldSite α) (all : List Switch) (i : ℕ) : List (Endpoint Wire × Endpoint Wire) :=
  (selected all (fun
    | .write id j _ => id == s.id && j == i
    | _ => false)).map fun (u,v) => (literal u,literal v)

/-- The left matching is B or ABA. Substitute each early endpoint by its slot
parity plus the late quadratic terms tapped by that early logical bit. -/
def earlyPairs (s : OldSite α) (dest : List (Option SiteId)) (all : List Switch)
    (i : Fin s.axes.length) :=
  let n := 2 ^ s.axes.length
  ((subsets s.axes.length).filter (·.contains i)).flatMap fun sub =>
    let positions := sub.map Fin.val
    let odd := sub.length % 2 == 1
    let endpt := earlyEndpoint s all dest positions
    (matching n odd false ++ matching n odd true).map fun (a,b) => (endpt a, endpt b)

def leftPhase (s : OldSite α) (dest : List (Option SiteId)) (all : List Switch)
    (i : Fin s.axes.length) := earlyPairs s dest all i ++ direct s all i

/-- A block returns the rows at its input, its terminal writes at the next
junction, and the right readouts to transfer into the following block. -/
structure Block (α : Type*) where
  rows : List (Row Wire)
  outputs : List (FrameTerm Wire × Wire)
  outgoing : List ((s : OldSite α) × (Fin s.axes.length → FrameTerm Wire))

abbrev Frames (α : Type*) := List ((s : OldSite α) × (Fin s.axes.length → FrameTerm Wire))

def incoming (cut : α → Bool) (previous : Frames α) (w : α) :=
  previous.flatMap fun ⟨prev,frame⟩ =>
    ((List.finRange prev.axes.length).filter fun (j : Fin prev.axes.length) =>
      cut w && decide (prev.axes[j] = w)).map frame

def leftRow (s : OldSite α) (dest : List (Option SiteId)) (all : List Switch)
    (i : Fin s.axes.length) (frames : List (FrameTerm Wire)) : Row Wire :=
  ⟨.source s.id i, frames, leftPhase s dest all i, dest.map (.write s.id i ·)⟩

def nativeRow (s : OldSite α) (all : List Switch) (i : Fin s.axes.length) : Row Wire :=
  let z := Wire.pauliZ s.id i
  let edges := (selected all (· == z)).map fun (u,v) => (literal u,literal v)
  ⟨z, [], edges, []⟩

def rightRow (s : OldSite α) (all : List Switch) (i : Fin s.axes.length) : Row Wire :=
  ⟨.source s.id i, [], direct s all i, [.write s.id i none]⟩

/-- Common left rows, junctions and terminal writes for both probe constructions. -/
def assembleBlock (leftCut innerCut : α → Bool) (ls rs : List (OldSite α))
    (previous : Frames α) (all : List Switch)
    (frame : (s : OldSite α) → Fin s.axes.length → FrameTerm Wire) : Block α :=
  let leftRows := ls.flatMap fun s =>
    let dest := destinations innerCut s rs
    (List.finRange s.axes.length).map fun i =>
      leftRow s dest all i (incoming leftCut previous s.axes[i])
  -- The native Z Bell label is a read-only selector, including when it occurs
  -- as its own one-literal predicate in a receiving probe.
  let nativeRows := ls.flatMap fun s => (List.finRange s.axes.length).map (nativeRow s all)
  let rightRows := rs.flatMap fun s => (List.finRange s.axes.length).map (rightRow s all)
  let leftOut := ls.flatMap fun s => (List.finRange s.axes.length).map fun (i : Fin s.axes.length) =>
    ((left s none).frame i, Wire.terminal s.id i)
  let out := rs.map fun s => (⟨s,frame s⟩ : (s : OldSite α) × (Fin s.axes.length → FrameTerm Wire))
  let rightOut := out.flatMap fun ⟨s,f⟩ => (List.finRange s.axes.length).map fun (i : Fin s.axes.length) =>
    (f i, Wire.terminal s.id i)
  ⟨leftRows ++ rightRows ++ nativeRows, leftOut ++ rightOut, out⟩

def makeBlock (leftCut innerCut : α → Bool) (ls rs : List (OldSite α))
    (previous : Frames α) : Block α :=
  assembleBlock leftCut innerCut ls rs previous
    (rs.flatMap fun s => switches (right innerCut ls s)) (fun s => (right innerCut ls s).frame)

def writes (outputs : List (FrameTerm Wire × Wire)) :=
  sum (outputs.map fun (f,w) => mul f.expand (lit w))

theorem writes_degree (outputs : List (FrameTerm Wire × Wire)) : degreeLE (writes outputs) 12 := by
  apply degree_sum
  intro p hp
  obtain ⟨⟨f,w⟩, _, rfl⟩ := List.mem_map.mp hp
  exact degree_mono (degree_mul f.degree (degree_lit w)) (by decide)

/-- Pair consecutive banks, padding an unmatched last bank. A final write-only
bank carries the last frame into the exterior Clifford. The cut argument names
the boundary *before* a bank, so cut 0 is unused at the entrance. -/
def emit (cut : ℕ → α → Bool) (j : ℕ) (prev : Block α) : List (Poly α) → List (Poly Wire)
  | [] => [writes prev.outputs]
  | [l] =>
    let b := makeBlock (cut j) (cut (j+1)) (number j l) [] prev.outgoing
    [Junction.compile b.rows ++ writes prev.outputs, writes b.outputs]
  | l :: r :: tail =>
    let b := makeBlock (cut j) (cut (j+1)) (number j l) (number (j+1) r) prev.outgoing
    (Junction.compile b.rows ++ writes prev.outputs) :: emit cut (j+2) b tail

def rewrite (cut : ℕ → α → Bool) (banks : List (Poly α)) := emit cut 0 ⟨[],[],[]⟩ banks

theorem emit_arity (cut : ℕ → α → Bool) (j : ℕ) (prev : Block α) (banks : List (Poly α)) :
    ∀ p ∈ emit cut j prev banks, degreeLE p 12 := by
  induction banks using List.twoStepInduction generalizing j prev with
  | nil => simpa [emit] using writes_degree prev.outputs
  | singleton l =>
    simp only [emit, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact degree_add (compile_degree _) (writes_degree _)
    · exact writes_degree _
  | cons_cons l r tail ih =>
    simp only [emit, List.mem_cons]
    rintro p (rfl | h)
    · exact degree_add (compile_degree _) (writes_degree _)
    · exact ih _ _ p h

theorem emit_length (cut : ℕ → α → Bool) (j : ℕ) (prev : Block α) (banks : List (Poly α)) :
    (emit cut j prev banks).length = (banks.length + 1) / 2 + 1 := by
  induction banks using List.twoStepInduction generalizing j prev with
  | nil => simp [emit]
  | singleton l => simp [emit]
  | cons_cons l r tail ih => simp only [emit, List.length_cons, ih]; omega

/-- Before the next round, exactly the active Fourier coordinates of block j
change basis at boundary j+1. Terminal targets go directly to the exterior. -/
def nextCut (boundary : ℕ) : Wire → Bool
  | .source .. | .pauliZ .. | .terminal .. => false
  | .write s .. | .early s .. | .dataExit s .. | .lateBell s .. |
    .station s .. | .probeExit s .. => boundary == s.bank / 2 + 1

/-- Emit exactly n further rounds; wire names in each returned bank list are
local to its round. -/
def rounds : ℕ → List (Poly Wire) → List (Poly Wire)
  | 0, banks => banks
  | n + 1, banks => rounds n (rewrite nextCut banks)

theorem rounds_count (n : ℕ) (banks : List (Poly Wire)) :
    (rounds n banks).length = pairCount^[n] banks.length := by
  induction n generalizing banks with
  | zero => rfl
  | succ n ih =>
    rw [rounds, ih, Function.iterate_succ_apply]
    exact congrArg (pairCount^[n]) (emit_length nextCut 0 ⟨[],[],[]⟩ banks)

theorem rounds_arity (n : ℕ) (banks : List (Poly Wire)) (h : ∀ p ∈ banks, degreeLE p 12) :
    ∀ p ∈ rounds n banks, degreeLE p 12 := by
  induction n generalizing banks with
  | zero => exact h
  | succ n ih => exact ih _ (emit_arity nextCut 0 ⟨[],[],[]⟩ banks)

/-- The actual iterated bank generator terminates at four banks of arity at
most twelve. It also handles short input chains without a pairing pass. -/
theorem reduced (banks : List (Poly Wire)) (arity : ∀ p ∈ banks, degreeLE p 12) :
    let output := rounds (passes banks.length) banks
    output.length ≤ 4 ∧ ∀ p ∈ output, degreeLE p 12 := by
  exact ⟨by simpa only [rounds_count] using final_banks banks.length, rounds_arity _ _ arity⟩

end DepthReduction.Pairing
