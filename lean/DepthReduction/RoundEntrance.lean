module

public import DepthReduction.ExtractionOrdering
public import DepthReduction.ExtractionSequence
public import DepthReduction.RoundLayout
public import DepthReduction.NativeSeed

/-! # Ordered extraction and Bell readout on the named pairing register

Each old site probes its data in the cumulative Hadamard basis. Its input
half and its probe then undergo coherent Bell readout. The Bell gates of
earlier sites commute through later extractions, including extractions that
reuse an old data wire.
-/

@[expose] public section

namespace DepthReduction.Pairing.RoundEntrance
open Bank Circuit OccurrenceGraph RoundLayout


variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

noncomputable local instance : DecidableEq (Fresh ps cut) := Classical.typeDecidableEq _

/-- Position order distinguishes repeated identical terms. -/
def sites := (List.finRange ps.length).sigma (fun j => List.finRange (ps.get j).length)

omit [DecidableEq A] in
theorem sites_nodup : (sites ps).Nodup :=
  (List.nodup_finRange _).sigma fun _ => List.nodup_finRange _

omit [DecidableEq A] in
theorem mem_sites (v : Site ps) : v ∈ sites ps := by
  rcases v with ⟨j,i⟩
  simp [sites,List.mem_sigma]

def basisAt (cut : ℕ → A → Bool) : ℕ → A → Bool
  | 0 => fun _ => false
  | j+1 => fun a => xor (basisAt cut j a) (cut (j+1) a)

noncomputable def probePort (a : RoundLayout.Axis ps) : Fresh ps cut :=
  .inl (axis ps cut a (w := .pauliZ (siteId ps a.1) a.2) (by simp [axisNames]))

namespace Placed

variable {O : Type} [DecidableEq O] (loc : RoundLayout.Axis ps → O)

def data (a : RoundLayout.Axis ps) : overRegister ps cut O := .inl (loc a)

noncomputable def probe (a : RoundLayout.Axis ps) : overRegister ps cut O := .inr (probePort ps cut a)

/-- The other Bell readout wire is the actual input half of the Choi state. -/
noncomputable def inputHalf (a : RoundLayout.Axis ps) : overRegister ps cut O :=
  .inr (.inl (axis ps cut a (w := .source (siteId ps a.1) a.2) (by simp [axisNames])))

omit [DecidableEq O] in
theorem probe_injective : Function.Injective (probe (O := O) ps cut) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  have names := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h))
  change Wire.pauliZ (siteId ps u) i.val = Wire.pauliZ (siteId ps v) j.val at names
  have eq := siteId_injective ps (Wire.pauliZ.inj names).1
  subst v
  exact congrArg (Sigma.mk u) (Fin.ext (Wire.pauliZ.inj names).2)

omit [DecidableEq O] in
theorem probe_ne_input (a b : RoundLayout.Axis ps) : probe (O := O) ps cut a ≠ inputHalf (O := O) ps cut b := by
  intro h
  have names := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h))
  change Wire.pauliZ _ _ = Wire.source _ _ at names
  cases names

noncomputable def physicalAxis (a : RoundLayout.Axis ps) : ExtractionClifford.Axis O (Fresh ps cut) :=
  ⟨loc a,probePort ps cut a,basisAt cut a.1.1.val (axisData ps a)⟩

noncomputable def probeHs (v : Site ps) : List (Gate (overRegister ps cut O)) :=
  (List.finRange (term ps v).length).map fun i => .H (probe (O := O) ps cut ⟨v,i⟩)

noncomputable def extract (v : Site ps) : List (Gate (overRegister ps cut O)) :=
  probeHs (O := O) ps cut v ++
    (List.finRange (term ps v).length).flatMap (fun i => (physicalAxis ps cut loc ⟨v,i⟩).gates) ++
    probeHs (O := O) ps cut v

noncomputable def bell (a : RoundLayout.Axis ps) : List (Gate (overRegister ps cut O)) :=
  [.cnot (probe (O := O) ps cut a) (inputHalf (O := O) ps cut a) (probe_ne_input (O := O) ps cut a a),.H (probe (O := O) ps cut a)]

theorem bell_branch (a : RoundLayout.Axis ps) (φ : Ket (overRegister ps cut O)) (y : overRegister ps cut O → Bool) :
    sweep (bell (O := O) ps cut a) φ y =
      ∑ i : Bool, Slots.scale * Slots.phase (y (probe (O := O) ps cut a) && i) *
        φ (Function.update (Function.update y (probe (O := O) ps cut a) i) (inputHalf (O := O) ps cut a)
          (xor (y (inputHalf (O := O) ps cut a)) i)) :=
  Seed.Native.bell_read _ _ _ _ _

noncomputable def stage (v : Site ps) : ExtractionOrdering.Stage (overRegister ps cut O) :=
  ⟨extract ps cut loc v,(List.finRange (term ps v).length).flatMap fun i => bell (O := O) ps cut ⟨v,i⟩⟩

theorem extract_support (v : Site ps) {g : Gate (overRegister ps cut O)} (hg : g ∈ extract ps cut loc v)
    {w : overRegister ps cut O} (hw : w ∈ g.support) :
    ∃ i : Fin (term ps v).length, w = probe (O := O) ps cut ⟨v,i⟩ ∨ w = data ps cut loc ⟨v,i⟩ := by
  have had (h : g ∈ probeHs (O := O) ps cut v) : ∃ i : Fin (term ps v).length,
      w = probe (O := O) ps cut ⟨v,i⟩ ∨ w = data ps cut loc ⟨v,i⟩ := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨i,Or.inl (by simpa [Gate.support] using hw)⟩
  rcases List.mem_append.mp hg with e|e
  · rcases List.mem_append.mp e with h|h
    · exact had h
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    refine ⟨i,?_⟩
    cases val : (physicalAxis ps cut loc ⟨v,i⟩).x with
    | false =>
      simp only [ExtractionClifford.Axis.gates,val,Bool.false_eq_true,ite_false,List.mem_cons,
        List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl
      all_goals simp_all [Gate.support,data,probe,physicalAxis,probePort]
    | true =>
      simp only [ExtractionClifford.Axis.gates,val,ite_true,List.mem_singleton] at hi
      subst g
      simpa [Gate.support,data,probe,physicalAxis,probePort] using hw
  · exact had e

theorem bell_support (a : RoundLayout.Axis ps) {g : Gate (overRegister ps cut O)}
    (hg : g ∈ bell (O := O) ps cut a) {w : overRegister ps cut O} (hw : w ∈ g.support) :
    w = probe (O := O) ps cut a ∨ w = inputHalf (O := O) ps cut a := by
  simp only [bell,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl <;> simp_all [Gate.support]

theorem independent {u v : Site ps} (ne : u ≠ v) :
    ExtractionOrdering.Independent (stage ps cut loc u) (stage ps cut loc v) := by
  intro g hg h hh
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
  apply Finset.disjoint_left.mpr
  intro w wg wh
  obtain ⟨j,hj⟩ := extract_support ps cut loc v hh wh
  rcases bell_support ps cut ⟨u,i⟩ hi wg with rfl|rfl
  · rcases hj with eq|eq
    · exact ne (congrArg Sigma.fst (probe_injective (O := O) ps cut eq))
    · cases eq
  · rcases hj with eq|eq
    · exact probe_ne_input (O := O) ps cut _ _ eq.symm
    · cases eq

/-- Execute each occurrence's data extraction and its own Bell readout. -/
noncomputable def chronological : Program (overRegister ps cut O) :=
  serial ((sites ps).flatMap (fun v => (stage ps cut loc v).interact ++ (stage ps cut loc v).privateOps))

/-- The single initial exterior, in two lists: all ordered data extractions
followed by all input-half Bell readouts. -/
noncomputable def initial : Program (overRegister ps cut O) :=
  serial (((sites ps).flatMap (fun v => (stage ps cut loc v).interact)) ++
    (sites ps).flatMap (fun v => (stage ps cut loc v).privateOps))

theorem gather_exact (ψ : Ket (overRegister ps cut O)) :
    run (initial ps cut loc) ψ = run (chronological ps cut loc) ψ := by
  simp only [initial,chronological,run_serial]
  have dis := (sites_nodup ps).imp (fun {u v} h => independent ps cut loc h)
  have sep := (List.pairwise_map.mpr dis : ((sites ps).map (stage ps cut loc)).Pairwise ExtractionOrdering.Independent)
  simpa only [List.flatMap_map,Function.comp_def] using
    (ExtractionOrdering.gather ((sites ps).map (stage ps cut loc)) sep ψ).symm

/-- Only data locations supplied by the occurrence map can occur in the
support of an entrance gate on the old register. -/
theorem old_support {l : Layer (overRegister ps cut O)} (hl : l ∈ initial ps cut loc)
    {g : Gate (overRegister ps cut O)} (hg : g ∈ l.gates) {w : O}
    (hw : Sum.inl w ∈ g.support) : ∃ a : RoundLayout.Axis ps, loc a = w := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  obtain rfl := List.mem_singleton.mp hg
  rcases List.mem_append.mp hk with he|hb
  · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp he
    obtain ⟨i,hp|hd⟩ := extract_support ps cut loc v hv hw
    · cases hp
    · exact ⟨⟨v,i⟩,(Sum.inl.inj hd).symm⟩
  · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hb
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
    rcases bell_support ps cut ⟨v,i⟩ hi hw with impossible|impossible <;> cases impossible

/-- The gathered entrance is eligible for the native constant-depth Clifford compiler. -/
theorem initial_clifford : GeneralClifford.IsClifford (initial ps cut loc) := by
  intro l hl g hg w eq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  obtain rfl := List.mem_singleton.mp hg
  rw [eq] at ha
  have noH (v : Site ps) : Gate.T w ∉ probeHs (O := O) ps cut v := by simp [probeHs]
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
    change Gate.T w ∈ extract ps cut loc v at h
    simp only [extract,List.mem_append,noH,or_false,false_or] at h
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
    cases val : (physicalAxis ps cut loc ⟨v,i⟩).x <;> simp [ExtractionClifford.Axis.gates,val] at h
  · obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
    simp [bell] at h

end Placed

noncomputable abbrev inputHalf := Placed.inputHalf (O := A) ps cut
noncomputable abbrev physicalAxis := Placed.physicalAxis ps cut (axisData ps)
noncomputable abbrev probeHs := Placed.probeHs (O := A) ps cut
noncomputable abbrev extract := Placed.extract ps cut (axisData ps)
noncomputable abbrev bell := Placed.bell (O := A) ps cut
noncomputable abbrev stage := Placed.stage ps cut (axisData ps)
noncomputable abbrev chronological := Placed.chronological ps cut (axisData ps)
noncomputable abbrev initial := Placed.initial ps cut (axisData ps)

theorem probe_injective : Function.Injective (RoundLayout.probe ps cut) :=
  Placed.probe_injective (O := A) ps cut

theorem probe_ne_input (a b : RoundLayout.Axis ps) : RoundLayout.probe ps cut a ≠ inputHalf ps cut b :=
  Placed.probe_ne_input (O := A) ps cut a b

theorem bell_branch (a : RoundLayout.Axis ps) (φ : Ket (Register ps cut)) (y : Register ps cut → Bool) :
    sweep (bell ps cut a) φ y =
      ∑ i : Bool, Slots.scale * Slots.phase (y (RoundLayout.probe ps cut a) && i) *
        φ (Function.update (Function.update y (RoundLayout.probe ps cut a) i) (inputHalf ps cut a)
          (xor (y (inputHalf ps cut a)) i)) :=
  Placed.bell_branch ps cut a φ y

theorem independent {u v : Site ps} (ne : u ≠ v) :
    ExtractionOrdering.Independent (stage ps cut u) (stage ps cut v) :=
  Placed.independent ps cut (axisData ps) ne

theorem gather_exact (ψ : Ket (Register ps cut)) :
    run (initial ps cut) ψ = run (chronological ps cut) ψ :=
  Placed.gather_exact ps cut (axisData ps) ψ

theorem initial_clifford : GeneralClifford.IsClifford (initial ps cut) :=
  Placed.initial_clifford ps cut (axisData ps)

end DepthReduction.Pairing.RoundEntrance
