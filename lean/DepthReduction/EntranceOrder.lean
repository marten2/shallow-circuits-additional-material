module

public import DepthReduction.FiniteEntrance

/-! # Gathering the probe basis changes around ordered data interactions -/

@[expose] public section
namespace DepthReduction.Pairing.RoundEntrance.Placed
open Bank Circuit ExtractionOrdering OccurrenceGraph RoundLayout ExtractionClifford

variable {A O : Type} [DecidableEq A] [DecidableEq O] (ps : List (Poly A)) (cut : ℕ → A → Bool)
variable (loc : RoundLayout.Axis ps → O)
noncomputable local instance : DecidableEq (Fresh ps cut) := Classical.typeDecidableEq _

noncomputable def axes :=
  (sites ps).flatMap fun v => (List.finRange (term ps v).length).map fun i => physicalAxis ps cut loc ⟨v,i⟩

private noncomputable def controls (v : Site ps) :=
  (List.finRange (term ps v).length).flatMap fun i => (physicalAxis ps cut loc ⟨v,i⟩).gates

private theorem disjoint_hadamard {u v : Site ps} (ne : u ≠ v)
    {g h : Gate (overRegister ps cut O)} (hg : g ∈ probeHs (O := O) ps cut u)
    (hh : h ∈ extract ps cut loc v) : Disjoint g.support h.support := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  apply Finset.disjoint_left.mpr
  intro w wg wh
  obtain rfl : w = probe ps cut ⟨u,i⟩ := by simpa [Gate.support] using wg
  obtain ⟨j,eq|eq⟩ := extract_support ps cut loc v hh wh
  · exact ne (congrArg Sigma.fst (probe_injective ps cut eq))
  · cases eq

theorem gather_lists {I : Type} {W : Type} [DecidableEq W]
    (is : List I) (nd : is.Nodup) (a b : I → List (Gate W))
    (sep : ∀ u v, u ≠ v → ∀ g ∈ b u, ∀ h ∈ a v, Disjoint g.support h.support) (φ : Ket W) :
    sweep (is.flatMap (fun i => a i ++ b i)) φ = sweep (is.flatMap b) (sweep (is.flatMap a) φ) := by
  let st (i : I) : ExtractionOrdering.Stage W := ⟨a i,b i⟩
  have independent : (is.map st).Pairwise ExtractionOrdering.Independent :=
    List.pairwise_map.mpr (nd.imp (fun {u v} h => sep u v h))
  simpa only [List.flatMap_map,Function.comp_def,st,sweep_append] using gather (is.map st) independent φ

private theorem gather_extract (φ : Ket (overRegister ps cut O)) :
    sweep ((sites ps).flatMap (extract ps cut loc)) φ =
      sweep ((sites ps).flatMap (probeHs (O := O) ps cut))
        (run (interactions (axes ps cut loc)) (sweep ((sites ps).flatMap (probeHs (O := O) ps cut)) φ)) := by
  let Hs := probeHs (O := O) ps cut
  let Cs := controls ps cut loc
  have e₁ := gather_lists (sites ps) (sites_nodup ps) (fun v => Hs v ++ Cs v) Hs
    (fun u v ne g hg h hh => disjoint_hadamard ps cut loc ne hg (List.mem_append_left _ hh)) φ
  have e₂ := gather_lists (sites ps) (sites_nodup ps) Hs Cs
    (fun u v ne g hg h hh => (disjoint_hadamard ps cut loc ne.symm hh
      (List.mem_append_left _ (List.mem_append_right _ hg))).symm) φ
  change sweep ((sites ps).flatMap fun v => (Hs v ++ Cs v) ++ Hs v) φ = _
  rw [e₁,e₂]
  simp only [interactions,run_serial,axes,List.flatMap_assoc,List.flatMap_map,Cs,Hs]
  rfl

noncomputable def freshHs := (sites ps).flatMap fun v =>
  (List.finRange (term ps v).length).map fun i => Gate.H (probePort ps cut ⟨v,i⟩)

noncomputable def sourcePort (a : RoundLayout.Axis ps) : Fresh ps cut :=
  .inl (axis ps cut a (w := .source (siteId ps a.1) a.2) (by simp [axisNames]))

noncomputable def freshBell (a : RoundLayout.Axis ps) : List (Gate (Fresh ps cut)) :=
  [.cnot (probePort ps cut a) (sourcePort ps cut a)
    (fun eq => probe_ne_input (O := A) ps cut a a (congrArg Sum.inr eq)),.H (probePort ps cut a)]

noncomputable def freshBells := (sites ps).flatMap fun v =>
  (List.finRange (term ps v).length).flatMap fun i => freshBell ps cut ⟨v,i⟩

noncomputable def frontProbe := serial (freshHs ps cut)
noncomputable def backProbe := serial (freshHs ps cut ++ freshBells ps cut)

theorem pad_serial {I J : Type} [DecidableEq I] [DecidableEq J] (gs : List (Gate J)) (φ : Ket (I ⊕ J)) :
    run (parallel ([] : Program I) (serial gs)) φ = sweep (gs.map (Gate.rename Function.Embedding.inr)) φ := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    change run (parallel ([] : Program I) (serial gs)) ((g.rename Function.Embedding.inr).act φ) = _
    exact ih _

theorem order (φ : Ket (overRegister ps cut O)) :
    run (initial ps cut loc) φ = run (parallel ([] : Program O) (backProbe ps cut))
      (run (interactions (axes ps cut loc)) (run (parallel ([] : Program O) (frontProbe ps cut)) φ)) := by
  let Hs := (sites ps).flatMap (probeHs (O := O) ps cut)
  let Bs := (sites ps).flatMap fun v => (stage ps cut loc v).privateOps
  have hs : (freshHs ps cut).map (Gate.rename Function.Embedding.inr) = Hs := by
    simp only [Hs,freshHs,List.map_flatMap,List.map_map,Function.comp_def]; rfl
  have bs : (freshBells ps cut).map (Gate.rename Function.Embedding.inr) = Bs := by
    simp only [Bs,freshBells,stage,List.map_flatMap]; rfl
  simp only [frontProbe,backProbe,pad_serial,List.map_append,hs,bs,sweep_append,initial,run_serial]
  change sweep Bs (sweep ((sites ps).flatMap (extract ps cut loc)) φ) = _
  rw [gather_extract]

end DepthReduction.Pairing.RoundEntrance.Placed
