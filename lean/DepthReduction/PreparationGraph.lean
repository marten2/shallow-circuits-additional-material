module

public import DepthReduction.GraphPhase
public import DepthReduction.Pairing

/-! # Physical default matching graph of a paper block

The graph is built on unsplit early coordinates, before the triangular shear
and Fourier slot encoding. Each route includes its accepting CZ even for an
empty predicate. The finite support includes all fixed-edge endpoints.
-/

@[expose] public section

namespace DepthReduction
open Circuit Bank Junction

namespace PreparationGraph

abbrev Edges (α : Type*) := List (α × α)
def bit (es : Edges α) (v : α → Bool) := parity (es.map fun e => v e.1 && v e.2)

theorem bit_append (es fs : Edges α) (v : α → Bool) :
    bit (es++fs) v = xor (bit es v) (bit fs v) := by
  induction es with
  | nil => simp [bit,parity]
  | cons e es ih => simpa [bit,parity,Bool.xor_assoc] using congrArg (xor (v e.1 && v e.2)) ih

variable {α : Type} [DecidableEq α]
def names (es : Edges α) := (es.flatMap (fun e => [e.1,e.2])).toFinset
abbrev Register (es : Edges α) := ↥(names es)

def first (es : Edges α) (i : Fin es.length) : Register es :=
  ⟨(es.get i).1, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,es.get_mem i,by simp⟩)⟩
def second (es : Edges α) (i : Fin es.length) : Register es :=
  ⟨(es.get i).2, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,es.get_mem i,by simp⟩)⟩

noncomputable def compile (es : Edges α) := GraphPhase.compile (first es) (second es)
def exponent (es : Edges α) (v : Register es → Bool) :=
  parity ((List.finRange es.length).map fun i => v (first es i) && v (second es i))

theorem exponent_restrict (es : Edges α) (v : α → Bool) :
    exponent es (v ∘ Subtype.val) = bit es v := by
  have h := congrArg (List.map fun e : α × α => v e.1 && v e.2) (List.map_get_finRange es)
  unfold exponent bit first second
  exact congrArg parity (by simpa only [List.map_map,Function.comp_def] using h)

private theorem phase_parity (bs : List Bool) : (bs.map Slots.phase).prod = Slots.phase (parity bs) := by
  induction bs with
  | nil => simp [Slots.phase,parity]
  | cons b bs ih =>
    simp only [List.map_cons,List.prod_cons,ih,parity,List.foldr_cons]
    cases b <;> cases bs.foldr xor false <;> norm_num [Slots.phase]

theorem native (es : Edges α) :
    Clean (compile es) (fun ψ v => Slots.phase (exponent es v)*ψ v) ∧
      depth (compile es) = 5 ∧ Fintype.card (Register es ⊕ Fin es.length) ≤ 3*es.length := by
  obtain ⟨act,dep,_⟩ := GraphPhase.resources (first es) (second es)
  have phase (v : Register es → Bool) : GraphPhase.phase (first es) (second es) v = Slots.phase (exponent es v) := by
    rw [GraphPhase.phase,← List.prod_ofFn,List.ofFn_eq_map,exponent,← phase_parity]
    simp [List.map_map,Function.comp_def,Bool.and_comm]
  refine ⟨by simpa only [compile,phase] using act,dep,?_⟩
  have h := (List.toFinset_card_le (es.flatMap (fun e => [e.1,e.2]))).trans
    (flatten_bound es (fun e => [e.1,e.2]) 2 (by simp))
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
  change (names es).card + es.length ≤ _
  change (names es).card ≤ _ at h
  omega

end PreparationGraph

namespace Pairing
open ProbeProgram SiteCompiler PreparationGraph

/-- One of the two physical matchings applied on a hop of a routed probe. -/
def hopEdges (h : Hop Wire) (n : ℕ) (shift : Bool) : Edges Wire :=
  [false,true].flatMap fun rail => (List.range n).map fun j =>
    (h.incoming rail j,h.outgoing rail (if shift then (j+1)%n else j))

def routeDefault (r : Route Wire) : Edges Wire :=
  (r.program.flatMap fun ch => hopEdges ch.2 (r.program.length+1) false) ++
    [(r.exits false r.program.length,r.exits true r.program.length)]

/-- The parity of the emitted switch taps on a single station is precisely the
difference between its identity and shifted matchings. -/
theorem hop_difference (h : Hop Wire) (n : ℕ) (v : Wire → Bool) :
    bit ([false,true].flatMap fun b => (List.range n).flatMap fun j =>
      [(h.incoming b j,h.outgoing b j),(h.incoming b j,h.outgoing b ((j+1)%n))]) v =
    xor (bit (hopEdges h n false) v) (bit (hopEdges h n true) v) := by
  have rail (b : Bool) (js : List ℕ) :
      bit (js.flatMap fun j => [(h.incoming b j,h.outgoing b j),
          (h.incoming b j,h.outgoing b ((j+1)%n))]) v =
        xor (bit (js.map fun j => (h.incoming b j,h.outgoing b j)) v)
          (bit (js.map fun j => (h.incoming b j,h.outgoing b ((j+1)%n))) v) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.flatMap_cons,List.map_cons,bit_append,ih]
      change xor (xor _ (xor _ false)) (xor _ _) = xor (xor _ _) (xor _ _)
      simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm,Bool.false_xor]
      rfl
  simp only [hopEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,bit_append,
    Bool.false_eq_true,ite_false,ite_true,rail]
  simp only [Bool.xor_assoc,Bool.xor_left_comm]

/-- Construct each right site's routes once from exactly the compiler's list
of subsets, transpositions and predicate occurrences. -/
def routes (r : Right Wire k) : List (Route Wire) :=
  (subsets k).flatMap fun s =>
    (transpositions (2^k) (s.length%2 == 1)).flatMap fun ij =>
      (List.finRange (r.terms s).length).map fun j => r.route s ij.1 j

theorem routes_switches (r : Right Wire k) : (routes r).flatMap routeSwitches = switches r := by
  simp [routes,switches,List.flatMap_assoc,List.flatMap_map]

def bellEdges (k : ℕ) (bell : List (Fin k) → ℕ → Wire) : Edges Wire :=
  (subsets k).flatMap fun sub =>
    (matching (2^k) (sub.length%2 == 1) false).map fun ij => (bell sub ij.1,bell sub ij.2)

def defaultEdges [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) : Edges Wire :=
  (ls.flatMap fun s => bellEdges s.axes.length (left s none).bell) ++
    (rs.flatMap fun s =>
      let r := right cut ls s
      bellEdges s.axes.length r.bell ++ (routes r).flatMap routeDefault)

theorem default_native [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :
    let es := defaultEdges cut ls rs
    Clean (PreparationGraph.compile es) (fun ψ v => Slots.phase (exponent es v)*ψ v) ∧
      depth (PreparationGraph.compile es) = 5 ∧ Fintype.card (Register es ⊕ Fin es.length) ≤ 3*es.length :=
  native _

end Pairing
end DepthReduction
