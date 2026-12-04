module

public import DepthReduction.Efficient.ProbeSixMergedGraph
public import DepthReduction.Efficient.ProbeSixLeftBranch

/-! # Local Bell and six-qubit phases on an actual supported transcript -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Junction PreparationGraph Pairing Pairing.Preparation
open Pairing.Preparation.External Pairing.Preparation.SlotSupport
open CubicPreparation SiteCompiler ProbeProgram.Links

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

private theorem phase_add (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
  cases a <;> cases b <;> norm_num [Slots.phase]

private theorem phase_append (es fs : Edges Wire) (x : Wire → Bool) :
    Slots.phase (bit (es ++ fs) x) = Slots.phase (bit es x) * Slots.phase (bit fs x) := by
  rw [bit_append, phase_add]

private theorem phase_flat {T : Type*} (xs : List T) (es : T → Edges Wire) (x : Wire → Bool) :
    Slots.phase (bit (xs.flatMap es) x) = (xs.map fun t => Slots.phase (bit (es t) x)).prod := by
  induction xs with
  | nil => rfl
  | cons t xs ih => rw [List.flatMap_cons, phase_append, ih, List.map_cons, List.prod_cons]

private theorem phase_parity (bs : List Bool) : Slots.phase (parity bs) = (bs.map Slots.phase).prod := by
  induction bs with
  | nil => rfl
  | cons b bs ih => change Slots.phase (xor b (parity bs)) = _
                    rw [phase_add, ih, List.map_cons, List.prod_cons]

private theorem phase_total {T : Type*} (xs : List T) (f : T → Bool) :
    Slots.phase (total xs f) = (xs.map fun t => Slots.phase (f t)).prod := by
  simpa only [total, List.map_map, Function.comp_def] using phase_parity (xs.map f)

private theorem selected_flat {T : Type*} (xs : List T) (es : T → List Switch) (r : Wire → Bool) :
    selected (xs.flatMap es) r = xs.flatMap (fun t => selected (es t) r) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih]
    simp only [selected, List.filter_append, List.flatMap_append]

private theorem select_probe_flat {T : Type*} (xs : List T) (es : T → List (Option Wire × (Wire × Wire)))
    (r x : Wire → Bool) :
    Slots.phase (bit (fixedEdges (xs.flatMap es) ++ selected (switchedEdges (xs.flatMap es)) r) x) =
      (xs.map fun t => Slots.phase (bit (fixedEdges (es t) ++ selected (switchedEdges (es t)) r) x)).prod := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    simp only [List.flatMap_cons, fixedEdges, switchedEdges, List.filterMap_append, selected, List.filter_append,
      List.flatMap_append, phase_append, List.map_cons, List.prod_cons] at ih ⊢
    rw [← ih]
    ac_rfl

/-- The fixed and switched CZ phases at one right site split into its
undisturbed Bell matching and one factor per emitted detector. -/
theorem six_site_probe_phase (i : Fin rs.length) (r x : Wire → Bool) :
    let site := rs.get i
    let es := probeEdges site (right cut ls site)
    Slots.phase (bit (fixedEdges es ++ selected (switchedEdges es) r) x) =
      ∏ j : (m : Masks site) × Swaps site m × Fin (((right cut ls site).terms m.val).length),
        let job : Jobs cut ls rs := ⟨i,j⟩
        Slots.phase (eval (signs (List.finRange (jobSelectors cut ls rs job).length))
          (Sum.elim (r ∘ (jobSelectors cut ls rs job).get) (jobWord cut ls rs job x))) := by
  dsimp only
  simp_rw [native_job_graph_bits cut ls rs]
  let s := rs.get i
  let R := right cut ls s
  let E (m : List (Fin s.axes.length)) (a : ℕ) (j : Fin (R.terms m).length) :=
    (path s.id (m.map Fin.val) a j).edges ((R.terms m).get j)
  let F (es : List (Option Wire × (Wire × Wire))) :=
    Slots.phase (bit (fixedEdges es ++ selected (switchedEdges es) r) x)
  let part (m : List (Fin s.axes.length)) (a : ℕ) :=
    ((List.finRange (R.terms m).length).map (fun j => F (E m a j))).prod
  let group (m : List (Fin s.axes.length)) :=
    (((transpositions (2^s.axes.length) (m.length%2==1)).map Prod.fst).map (part m)).prod
  have expansion : F (probeEdges s R) = ((subsets s.axes.length).map group).prod := by
    unfold F probeEdges
    rw [select_probe_flat]
    simp only [select_probe_flat, group, part, List.map_map, Function.comp_def]
    rfl
  change F (probeEdges s R) =
    ∏ j : (m : Masks s) × Swaps s m × Fin ((R.terms m.val).length), F (E j.1.val j.2.1.val j.2.2)
  have subset : (subsets s.axes.length).Nodup := (List.nodup_finRange _).sublists.filter _
  rw [expansion, Fintype.prod_sigma, ← List.prod_toFinset _ subset, Finset.prod_subtype]
  apply Finset.prod_congr rfl
  intro m _
  have nd : ((transpositions (2^s.axes.length) (m.val.length%2==1)).map Prod.fst).Nodup := by
    simpa [transpositions, List.map_map, Function.comp_def] using
      (List.nodup_range (n := 2^s.axes.length)).filter
        (fun j => j < SiteCompiler.A (2^s.axes.length) (m.val.length%2==1) j)
  change group m.val = _
  unfold group
  rw [← List.prod_toFinset _ nd, Finset.prod_subtype, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro sw _
  rw [← List.ofFn_eq_map, List.prod_ofFn]
  all_goals intros
  all_goals simp

private theorem list_product_get {T : Type*} (xs : List T) (f : T → ℂ) :
    (xs.map f).prod = ∏ i : Fin xs.length, f (xs.get i) := by
  rw [← List.prod_ofFn]
  congr 1
  change xs.map f = List.ofFn (f ∘ xs.get)
  rw [← List.map_ofFn, List.ofFn_get]

/-- Split a block's pre-shear phase into the selected left Bell matching,
the fixed right Bell matching, and the true six-qubit detector phase at
each occurrence, all on one computational word. -/
theorem six_recorded_graph (outer : A → Bool) (prev : Frames A)
    (unique : ((ls ++ rs).map OldSite.id).Nodup) (v out x : Wire → Bool)
    (writes : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Pairing.Fourier.targetNames (Efficient.block outer cut ls rs prev).rows))
      (Efficient.block outer cut ls rs prev).rows v) :
    let r := Adaptive.record v out
    let leftGraph := ls.flatMap fun s => Adaptive.bells s (fun m => (left s none).subsetFlip m out)
    let rightGraph := rs.flatMap fun s => bellEdges s.axes.length (right cut ls s).bell
    Slots.phase (bit (Efficient.defaultEdges cut ls rs ++ selected (sixSwitches cut ls rs) r) x) *
      Slots.phase (sixLeftBit outer ls prev v x) =
      Slots.phase (bit leftGraph x) * Slots.phase (bit rightGraph x) *
        ∏ j : Jobs cut ls rs,
          Slots.phase (eval (signs (List.finRange (jobSelectors cut ls rs j).length))
            (Sum.elim (r ∘ (jobSelectors cut ls rs j).get) (jobWord cut ls rs j x))) := by
  intro r leftGraph rightGraph
  let e (s : OldSite A) := probeEdges s (right cut ls s)
  let leftFixed (s : OldSite A) := bellEdges s.axes.length (left s none).bell
  let rightFixed (s : OldSite A) := bellEdges s.axes.length (right cut ls s).bell
  have bell (s : OldSite A) (hs : s ∈ ls) :
      Slots.phase (bit (leftFixed s) x) *
        Slots.phase (total (subsets s.axes.length) (fun m =>
          subsetFlip s (fun i => leftLabel outer prev s i v) m &&
            subsetDifference s m (fun j => x (.early s.id (m.map Fin.val) j none)))) =
        Slots.phase (bit (Adaptive.bells s (fun m => (left s none).subsetFlip m out)) x) := by
    rw [Adaptive.bell_toggle, phase_add]
    apply congrArg (Slots.phase (bit (leftFixed s) x) * ·)
    apply congrArg Slots.phase
    unfold Adaptive.leftDiff total
    apply congrArg parity
    apply List.map_congr_left
    intro m hm
    rw [Placement.six_left_matching_selector outer cut ls rs prev unique v out writes s hs m hm]
    rfl
  have leftPhases :
      Slots.phase (bit (ls.flatMap leftFixed) x) * Slots.phase (sixLeftBit outer ls prev v x) =
        Slots.phase (bit leftGraph x) := by
    unfold sixLeftBit leftChoices leftGraph
    rw [phase_flat, phase_flat, phase_total]
    simp only [list_product_get]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact bell (ls.get i) (ls.get_mem i)
  have rightPhases :
      Slots.phase (bit (rs.flatMap (fun s => rightFixed s ++ fixedEdges (e s))) x) *
        Slots.phase (bit (selected (sixSwitches cut ls rs) r) x) =
      Slots.phase (bit rightGraph x) *
        ∏ j : Jobs cut ls rs,
          Slots.phase (eval (signs (List.finRange (jobSelectors cut ls rs j).length))
            (Sum.elim (r ∘ (jobSelectors cut ls rs j).get) (jobWord cut ls rs j x))) := by
    unfold sixSwitches
    change _ * Slots.phase (bit (selected (rs.flatMap (fun s => switchedEdges (e s))) r) x) = _
    rw [selected_flat, phase_flat, phase_flat, show rightGraph = rs.flatMap rightFixed by rfl, phase_flat]
    simp only [phase_append, list_product_get]
    rw [Fintype.prod_sigma, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_assoc, ← phase_append, six_site_probe_phase cut ls rs i r x]
  change Slots.phase (bit ((ls.flatMap leftFixed ++
      rs.flatMap (fun s => rightFixed s ++ fixedEdges (e s))) ++ selected (sixSwitches cut ls rs) r) x) * _ = _
  rw [phase_append, phase_append]
  calc
    _ = (Slots.phase (bit (ls.flatMap leftFixed) x) * Slots.phase (sixLeftBit outer ls prev v x)) *
          (Slots.phase (bit (rs.flatMap (fun s => rightFixed s ++ fixedEdges (e s))) x) *
            Slots.phase (bit (selected (sixSwitches cut ls rs) r) x)) := by ac_rfl
    _ = _ := by rw [leftPhases, rightPhases, mul_assoc]


/-- In a fixed pre-shear computational column, the entire optimized slot
readout is the product of the two Bell phases, the individual detector
phases, and the normalized raw Hadamard coefficient. -/
theorem six_recorded_column (outer : A → Bool) (prev : Frames A)
    (unique : ((ls ++ rs).map OldSite.id).Nodup) (v out : Wire → Bool) (x : SixRaw cut ls rs → Bool)
    (writes : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Pairing.Fourier.targetNames (Efficient.block outer cut ls rs prev).rows))
      (Efficient.block outer cut ls rs prev).rows v) :
    let z := sixPhysicalWord cut ls rs x
    let r := Adaptive.record v out
    let leftGraph := ls.flatMap fun s => Adaptive.bells s (fun m => (left s none).subsetFlip m out)
    let rightGraph := rs.flatMap fun s => bellEdges s.axes.length (right cut ls s).bell
    let obs := out ∘ sixSlotName cut ls rs
    run (parallel [SignedCube.uniformLayer] [])
      (sixWeightedState cut ls rs outer prev v (NativeBank.basis x))
      (Sum.elim obs (fun _ => false)) =
      if agrees (fun p : SixPort cut ls rs => p.1) obs then
        Slots.phase (bit leftGraph z) * Slots.phase (bit rightGraph z) *
          (∏ j : Jobs cut ls rs,
            Slots.phase (eval (signs (List.finRange (jobSelectors cut ls rs j).length))
              (Sum.elim (r ∘ (jobSelectors cut ls rs j).get) (jobWord cut ls rs j z)))) *
          coefficient x (out ∘ sixName cut ls rs)
      else 0 := by
  classical
  dsimp only
  rw [six_recorded_contraction cut ls rs outer prev unique v out _ writes]
  split
  next support =>
    rw [Finset.sum_eq_single x]
    · dsimp only
      simp only [NativeBank.basis, ite_true, mul_one]
      rw [six_recorded_graph cut ls rs outer prev unique v out (sixPhysicalWord cut ls rs x) writes]
    · intro y _ ne
      simp [NativeBank.basis, ne]
    · simp
  · rfl

end

end DepthReduction.Efficient.ProbeSix
