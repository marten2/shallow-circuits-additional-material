module

public import DepthReduction.Efficient.ProbeSixLoaders
public import DepthReduction.ProbeSlotColumn

/-! # Coherent physical columns of the six-qubit detector family

The loader layout and the detector layout overlap on the copied
eigenbits. Regrouping those wires after the load keeps the original Bell
pairs and all spectator amplitudes intact.
-/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank FamilyPreparation
open Pairing RoundLayout ProbeProgram

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

/-- The two physical endpoints of each transposition. -/
def dataPort (g : RoundGroup ps) (b : Bool) : Physical ps cut :=
  loadPort ps cut g (.inl b)

theorem data_port_outside_detector (g : RoundGroup ps) (b : Bool) :
    dataPort ps cut g b ∉ Set.range (embed ps cut) := by
  rintro ⟨⟨j,(s|p)|w⟩,h⟩
  · rw [embed_selector] at h
    cases h
  · rw [embed_port] at h
    have n := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj h))
    change name ps cut j p = blockName ps cut (dataBlock ps cut g b) at n
    have dataName : blockName ps cut (dataBlock ps cut g b) =
        Load.dataName ((rightSites ps g.1).get g.2.1) g.2.2.1 g.2.2.2 b :=
      Load.placement_name ..
    rw [dataName] at n
    cases n
  · rw [embed_work] at h
    cases h

/-- Everything outside the detector family and the original Bell pairs. -/
abbrev BellSpectator := {w : Physical ps cut //
  w ∉ Set.range (embed ps cut) ∧ w ∉ Set.range (fun z : RoundGroup ps × Bool => dataPort ps cut z.1 z.2)}

def dataUnused (g : RoundGroup ps) (b : Bool) : Unused ps cut :=
  ⟨dataPort ps cut g b,by
    rw [complete_range (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut)
      (fun j => Finset.mem_toList.mpr (Finset.mem_univ j))]
    exact data_port_outside_detector ps cut g b⟩

def otherDetector (w : BellSpectator ps cut) : Unused ps cut :=
  ⟨w.val,by
    rw [complete_range (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut)
      (fun j => Finset.mem_toList.mpr (Finset.mem_univ j))]
    exact w.property.1⟩

def otherLoader (w : BellSpectator ps cut) : LoaderUnused ps cut :=
  ⟨w.val,by
    rw [complete_range (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)
      (fun g => Finset.mem_toList.mpr (Finset.mem_univ g))]
    rintro ⟨⟨g,b|⟨p,b⟩⟩,h⟩
    · exact w.property.2 ⟨(g,b),h⟩
    · exact w.property.1 ⟨⟨groupJobs ps cut ⟨g,p⟩,.inl (.inr (eigenPort b))⟩,h⟩⟩

abbrev jobGroup (j : RoundJob ps cut) : RoundGroup ps := ((groupJobs ps cut).symm j).1

def bellSpectator (a b : RoundGroup ps → Bool) (φ : Ket (BellSpectator ps cut)) :
    Ket (Unused ps cut) := fun y =>
  ((groups ps).map fun g => Load.bell (a g) (b g) (y ∘ dataUnused ps cut g)).prod *
    φ (y ∘ otherDetector ps cut)

private theorem control_outside_loader (j : RoundJob ps cut) (p : Control ps cut j) :
    embed ps cut ⟨j,.inl (.inl p)⟩ ∉ Set.range (loaderEmbedding ps cut) := by
  rintro ⟨⟨g,b|⟨q,b⟩⟩,e⟩
  · rw [embed_selector] at e
    cases e
  · change embed ps cut ⟨groupJobs ps cut ⟨g,q⟩,.inl (.inr (eigenPort b))⟩ =
      embed ps cut ⟨j,.inl (.inl p)⟩ at e
    rw [embed_port,embed_selector] at e
    cases e

private theorem work_outside_loader (j : RoundJob ps cut) (w : Work ps cut j) :
    embed ps cut ⟨j,.inr w⟩ ∉ Set.range (loaderEmbedding ps cut) := by
  rintro ⟨⟨g,b|⟨q,b⟩⟩,e⟩
  · rw [embed_work] at e
    cases e
  · change embed ps cut ⟨groupJobs ps cut ⟨g,q⟩,.inl (.inr (eigenPort b))⟩ =
      embed ps cut ⟨j,.inr w⟩ at e
    rw [embed_port,embed_work] at e
    cases e

private theorem inner_outside_loader (j : RoundJob ps cut) (p : Ports)
    (h : p ∉ Set.range eigenPort) :
    embed ps cut ⟨j,.inl (.inr p)⟩ ∉ Set.range (loaderEmbedding ps cut) := by
  rintro ⟨⟨g,b|⟨q,b⟩⟩,e⟩
  · exact data_port_outside_detector ps cut g b ⟨⟨j,.inl (.inr p)⟩,e.symm⟩
  · change embed ps cut ⟨groupJobs ps cut ⟨g,q⟩,.inl (.inr (eigenPort b))⟩ =
      embed ps cut ⟨j,.inl (.inr p)⟩ at e
    exact h ⟨b,congrArg (fun z : (j : RoundJob ps cut) × Local ps cut j =>
      match z.2 with | .inl (.inr k) => k | _ => 0) ((embed ps cut).injective e)⟩

abbrev Inner := {p : Ports // p ∉ Set.range eigenPort}

def controlUnused (j : RoundJob ps cut) (p : Control ps cut j) : LoaderUnused ps cut :=
  ⟨embed ps cut ⟨j,.inl (.inl p)⟩,by
    rw [complete_range (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)
      (fun g => Finset.mem_toList.mpr (Finset.mem_univ g))]
    exact control_outside_loader ps cut j p⟩

def workUnused (j : RoundJob ps cut) (w : Work ps cut j) : LoaderUnused ps cut :=
  ⟨embed ps cut ⟨j,.inr w⟩,by
    rw [complete_range (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)
      (fun g => Finset.mem_toList.mpr (Finset.mem_univ g))]
    exact work_outside_loader ps cut j w⟩

def innerUnused (j : RoundJob ps cut) (p : Inner) : LoaderUnused ps cut :=
  ⟨embed ps cut ⟨j,.inl (.inr p.val)⟩,by
    rw [complete_range (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)
      (fun g => Finset.mem_toList.mpr (Finset.mem_univ g))]
    exact inner_outside_loader ps cut j p.val p.property⟩

def loaderSpectator (v : Wire → Bool) (φ : Ket (BellSpectator ps cut)) : Ket (LoaderUnused ps cut) :=
  fun y => if (∀ j p, y (controlUnused ps cut j p) = v ((selectors ps cut j).get p)) ∧
      (∀ j w, y (workUnused ps cut j w) = false) ∧
      (∀ j p, y (innerUnused ps cut j p) = false)
    then φ (y ∘ otherLoader ps cut) else 0

private theorem layout_eval {I B : Type} (W : I → Type) (e : ((j : I) × W j) ↪ B)
    (js : List I) (nd : js.Nodup) (χ : (j : I) → Ket (W j))
    (φ : Ket (FamilyPreparation.Unused W e js nd)) (x : B → Bool) :
    relabel (FamilyPreparation.layout W e js nd) (tensor (product W χ js) φ) x =
      ((js.map fun j => χ j (fun p => x (e ⟨j,p⟩))).prod) * φ (x ∘ Subtype.val) := by
  apply congrArg (· * φ (x ∘ Subtype.val))
  change product W χ js (x ∘ e ∘ index W js) = _
  exact product_value W js χ (x ∘ e)

private theorem all_jobs (P : RoundJob ps cut → Prop) [DecidablePred P] :
    ((jobs ps cut).map fun j => if P j then (1 : ℂ) else 0).prod =
      if ∀ j, P j then 1 else 0 := by
  rw [← List.prod_toFinset _ (jobs_nodup ps cut)]
  change (∏ j ∈ (Finset.univ : Finset (RoundJob ps cut)).toList.toFinset,
    if P j then (1 : ℂ) else 0) = _
  simp [Finset.prod_ite_zero]

omit [DecidableEq A] in
private theorem all_groups (P : RoundGroup ps → Prop) [DecidablePred P] :
    ((groups ps).map fun g => if P g then (1 : ℂ) else 0).prod =
      if ∀ g, P g then 1 else 0 := by
  rw [← List.prod_toFinset _ (groups_nodup ps)]
  change (∏ g ∈ (Finset.univ : Finset (RoundGroup ps)).toList.toFinset,
    if P g then (1 : ℂ) else 0) = _
  simp [Finset.prod_ite_zero]

private theorem eigenWord_on_port (a b p : Bool) :
    eigenWord a b (eigenPort p) = Load.bits a b p := by cases p <;> rfl

private theorem eigenWord_inner (a b : Bool) (p : Inner) :
    eigenWord a b p.val = false := by
  have z : p.val ≠ 0 := fun h => p.property ⟨false,h.symm⟩
  have o : p.val ≠ 1 := fun h => p.property ⟨true,h.symm⟩
  simp [eigenWord,z,o]

private theorem cold_test (x : Physical ps cut → Bool) (v : Wire → Bool)
    (j : RoundJob ps cut) (a b : Bool) :
    localCold ps cut v j a b (fun p => x (embed ps cut ⟨j,p⟩)) = if
      (∀ p, x (embed ps cut ⟨j,.inl (.inl p)⟩) = v ((selectors ps cut j).get p)) ∧
      (∀ w, x (embed ps cut ⟨j,.inr w⟩) = false) ∧
      (∀ p : Inner, x (embed ps cut ⟨j,.inl (.inr p.val)⟩) = false) ∧
      (∀ q : Bool, x (embed ps cut ⟨j,.inl (.inr (eigenPort q))⟩) = Load.bits a b q)
      then 1 else 0 := by
  have ports :
      (∀ p : Ports, x (embed ps cut ⟨j,.inl (.inr p)⟩) = eigenWord a b p) ↔
      (∀ p : Inner, x (embed ps cut ⟨j,.inl (.inr p.val)⟩) = false) ∧
        (∀ q : Bool, x (embed ps cut ⟨j,.inl (.inr (eigenPort q))⟩) = Load.bits a b q) := by
    constructor
    · intro h
      exact ⟨fun p => (h p.val).trans (eigenWord_inner a b p),
        fun q => (h (eigenPort q)).trans (eigenWord_on_port a b q)⟩
    · rintro ⟨hi,he⟩ p
      by_cases hn : p ∈ Set.range eigenPort
      · obtain ⟨q,rfl⟩ := hn
        exact (he q).trans (eigenWord_on_port a b q).symm
      · exact (hi ⟨p,hn⟩).trans (eigenWord_inner a b ⟨p,hn⟩).symm
  simp only [localCold,cleanInput,tensor,basis,Function.comp_def,funext_iff,ports]
  split_ifs <;> simp_all

private theorem eigen_tests (x : Physical ps cut → Bool) (a b : RoundGroup ps → Bool) :
    (∀ j q, x (embed ps cut ⟨j,.inl (.inr (eigenPort q))⟩) =
      Load.bits (a (jobGroup ps cut j)) (b (jobGroup ps cut j)) q) ↔
    (∀ g (p : Predicate ps cut g) q, x (loadPort ps cut g (.inr (p,q))) = Load.bits (a g) (b g) q) := by
  constructor
  · intro h g p q
    change x (embed ps cut ⟨groupJobs ps cut ⟨g,p⟩,.inl (.inr (eigenPort q))⟩) = _
    simpa only [jobGroup,Equiv.symm_apply_apply] using h (groupJobs ps cut ⟨g,p⟩) q
  · intro h j q
    obtain ⟨⟨g,p⟩,rfl⟩ := (groupJobs ps cut).surjective j
    change x (loadPort ps cut g (.inr (p,q))) =
      Load.bits (a (jobGroup ps cut (groupJobs ps cut ⟨g,p⟩))) (b (jobGroup ps cut (groupJobs ps cut ⟨g,p⟩))) q
    simpa only [jobGroup,Equiv.symm_apply_apply] using h g p q


private theorem aligned_cold (v : Wire → Bool) (a b xx zz : RoundGroup ps → Bool)
    (φ : Ket (BellSpectator ps cut)) :
    cold ps cut v (xx ∘ jobGroup ps cut) (zz ∘ jobGroup ps cut) (bellSpectator ps cut a b φ) =
      relabel (loaderLayout ps cut) (tensor (product (LoadArea ps cut) (fun g =>
        tensor (Load.bell (a g) (b g)) (basis (Load.bits (xx g) (zz g) ∘ Prod.snd))) (groups ps))
        (loaderSpectator ps cut v φ)) := by
  classical
  funext x
  let S := ∀ j p, x (embed ps cut ⟨j,.inl (.inl p)⟩) = v ((selectors ps cut j).get p)
  let W := ∀ j w, x (embed ps cut ⟨j,.inr w⟩) = false
  let I := ∀ (j : RoundJob ps cut) (p : Inner), x (embed ps cut ⟨j,.inl (.inr p.val)⟩) = false
  let E := ∀ g (p : Predicate ps cut g) q, x (loadPort ps cut g (.inr (p,q))) = Load.bits (xx g) (zz g) q
  have tests :
      (∀ j, (∀ p, x (embed ps cut ⟨j,.inl (.inl p)⟩) = v ((selectors ps cut j).get p)) ∧
        (∀ w, x (embed ps cut ⟨j,.inr w⟩) = false) ∧
        (∀ p : Inner, x (embed ps cut ⟨j,.inl (.inr p.val)⟩) = false) ∧
        (∀ q, x (embed ps cut ⟨j,.inl (.inr (eigenPort q))⟩) =
          Load.bits (xx (jobGroup ps cut j)) (zz (jobGroup ps cut j)) q)) ↔ S ∧ W ∧ I ∧ E := by
    simp only [forall_and, eigen_tests, S, W, I, E]
  simp only [cold, Placement.layout, loaderLayout, layout_eval, cold_test, Function.comp_apply, all_jobs, tests]
  have rhs (g : RoundGroup ps) :
      tensor (Load.bell (a g) (b g)) (basis (Load.bits (xx g) (zz g) ∘ Prod.snd))
        (fun w => x (loaderEmbedding ps cut ⟨g,w⟩)) =
      Load.bell (a g) (b g) (fun w => x (dataPort ps cut g w)) *
        (if ∀ (p : Predicate ps cut g) q, x (loadPort ps cut g (.inr (p,q))) = Load.bits (xx g) (zz g) q
          then 1 else 0) := by
    simp only [tensor, basis, Function.comp_def, funext_iff]
    have h : (∀ z : Inputs ps cut g,
        x (loaderEmbedding ps cut ⟨g, .inr z⟩) = Load.bits (xx g) (zz g) z.2) ↔
        ∀ (p : Predicate ps cut g) q, x (loadPort ps cut g (.inr (p,q))) = Load.bits (xx g) (zz g) q :=
      ⟨fun eq p q => eq (p,q),fun eq z => eq z.1 z.2⟩
    simp only [dataPort,loaderEmbedding,Function.Embedding.coeFn_mk] at h ⊢
    exact congrArg (Load.bell (a g) (b g) (fun b => x (loadPort ps cut g (.inl b))) * ·)
      (if_congr h rfl rfl)
  simp only [rhs,List.prod_map_mul,all_groups]
  change (if S ∧ W ∧ I ∧ E then 1 else 0) *
      (((groups ps).map fun g => Load.bell (a g) (b g) (fun p => x (dataPort ps cut g p))).prod *
        φ (fun w => x w.val)) =
    (((groups ps).map fun g => Load.bell (a g) (b g) (fun p => x (dataPort ps cut g p))).prod *
      (if E then 1 else 0)) * (if S ∧ W ∧ I then φ (fun w => x w.val) else 0)
  by_cases hs : S <;> by_cases ht : W <;> by_cases hi : I <;> by_cases he : E <;> simp [hs,ht,hi,he]

/-- The copied Bell eigenbits arrive on the local detector inputs. The
actual data Bell pairs and their common spectator factor are unchanged. -/
theorem loaders_on_detectors (v : Wire → Bool) (a b : RoundGroup ps → Bool)
    (φ : Ket (BellSpectator ps cut)) :
    run (loaders ps cut)
      (cold ps cut v (fun _ => false) (fun _ => false) (bellSpectator ps cut a b φ)) =
      cold ps cut v (a ∘ jobGroup ps cut) (b ∘ jobGroup ps cut) (bellSpectator ps cut a b φ) := by
  have ready := aligned_cold ps cut v a b (fun _ => false) (fun _ => false) φ
  change run (loaders ps cut)
      (cold ps cut v ((fun _ => false) ∘ jobGroup ps cut) ((fun _ => false) ∘ jobGroup ps cut)
        (bellSpectator ps cut a b φ)) = _
  rw [ready,aligned_cold ps cut v a b a b φ]
  have eq (g : RoundGroup ps) : (Load.bits false false ∘ Prod.snd : Inputs ps cut g → Bool) =
      fun _ => false := by funext q; simp [Load.bits]
  simp only [eq]
  exact loaders_exact ps cut a b (loaderSpectator ps cut v φ)

/-- The physical loader and detector family produce all six-qubit
columns when the live selectors have already been copied. -/
theorem native_columns (x : Physical ps cut → Bool) (a b : RoundGroup ps → Bool)
    (φ : Ket (BellSpectator ps cut)) (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (loaders ps cut ++ (warmup ps cut ++ readout ps cut))
      (cold ps cut (value ps cut x) (fun _ => false) (fun _ => false) (bellSpectator ps cut a b φ)) x =
    (((jobs ps cut).map fun j => localWeight ps cut j (value ps cut x)
      (a (jobGroup ps cut j)) (b (jobGroup ps cut j))).prod) *
      bellSpectator ps cut a b φ (x ∘ Subtype.val) := by
  rw [run_append,loaders_on_detectors,warm_readout_column ps cut x _ _ _ sel zero]
  rfl


private def SelectorKind : Wire → Prop
  | .write .. | .pauliZ .. | .dataExit .. | .early .. => True
  | _ => False

private theorem selector_kind (j : RoundJob ps cut) (p : Control ps cut j) :
    SelectorKind ((selectors ps cut j).get p) := by
  rcases j with ⟨k,i,m,s,q⟩
  let r := (rightSites ps k).get i
  let t := selectors ps cut ⟨k,i,m,s,q⟩
  have mem : t ∈ (right (innerCut ps cut k) (leftSites ps k) r).terms m.val := List.get_mem ..
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp mem
  have origin := inherited_origin (innerCut ps cut k) (leftSites ps k) r i t hi
  rcases origin with h|⟨_,_,whereFrom⟩
  · have hit : t.get p ∈ [.write r.id i none] :=
      (congrArg (fun u => t.get p ∈ u) h).mp (List.get_mem t p)
    change SelectorKind (t.get p)
    rw [List.mem_singleton.mp hit]
    trivial
  · have h := whereFrom (t.get p) (List.get_mem ..)
    change SelectorKind (t.get p)
    generalize t.get p = w at h ⊢
    cases w <;> first | exact trivial | exact h.elim

/-- The copied selectors are spectators for the Bell loader and the detector
readout. Their logical values can be supplied by the original block. -/
def selectorSpectator (j : RoundJob ps cut) (p : Control ps cut j) : BellSpectator ps cut :=
  ⟨.inl (.inl (selectorSource ps cut j p)),by
    have h := selector_kind ps cut j p
    constructor
    · rintro ⟨⟨j',(s|w)|a⟩,eq⟩
      · rw [embed_selector] at eq
        cases eq
      · rw [embed_port] at eq
        have named := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
        change name ps cut j' w = (selectors ps cut j).get p at named
        rw [← named] at h
        exact h
      · rw [embed_work] at eq
        cases eq
    · rintro ⟨⟨g,b⟩,eq⟩
      have named := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
      change blockName ps cut (dataBlock ps cut g b) = (selectors ps cut j).get p at named
      have dataName : blockName ps cut (dataBlock ps cut g b) =
          Load.dataName ((rightSites ps g.1).get g.2.1) g.2.2.1 g.2.2.2 b :=
        Load.placement_name ..
      rw [dataName] at named
      rw [← named] at h
      exact h⟩

private theorem copy_keeps_unused (x : Physical ps cut → Bool) (w : Unused ps cut) :
    Scatter.copyWord (copySource ps cut) x w.val = x w.val := by
  rcases w with ⟨w,off⟩
  change Scatter.copyWord (copySource ps cut) x w = x w
  cases w with
  | inl u => rfl
  | inr q =>
    exfalso
    apply off
    rw [complete_range (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut)
      (fun j => Finset.mem_toList.mpr (Finset.mem_univ j))]
    rcases q with ⟨j,p|s⟩
    · exact ⟨⟨j,.inl (.inl p)⟩,embed_selector ps cut j p⟩
    · exact ⟨⟨j,.inr s⟩,embed_work ps cut j s⟩


/-- Copy the source word without affecting the Bell factors. The spectator
ket may depend arbitrarily on coordinates other than the fixed selectors. -/
theorem copy_on_detectors (v : Wire → Bool) (a b : RoundGroup ps → Bool)
    (φ : Ket (BellSpectator ps cut))
    (supply : ∀ y, φ y ≠ 0 → ∀ j p, y (selectorSpectator ps cut j p) = v ((selectors ps cut j).get p)) :
    run [copyLayer ps cut]
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) (bellSpectator ps cut a b φ)) =
      cold ps cut v (fun _ => false) (fun _ => false) (bellSpectator ps cut a b φ) := by
  classical
  funext x
  rw [copy_exact]
  let z := Scatter.copyWord (copySource ps cut) x
  change cold ps cut _ _ _ _ z = cold ps cut _ _ _ _ x
  have same : z ∘ (Subtype.val : Unused ps cut → Physical ps cut) = x ∘ Subtype.val :=
    funext (copy_keeps_unused ps cut x)
  simp only [cold, Placement.layout, layout_eval, same]
  by_cases h : φ (fun w => x w.val) = 0
  · have zφ : bellSpectator ps cut a b φ (x ∘ Subtype.val) = 0 := by
      change _ * φ (fun w => x w.val) = 0
      rw [h,mul_zero]
    rw [zφ,mul_zero,mul_zero]
  · have localEq (j : RoundJob ps cut) :
        localCold ps cut (fun _ => false) j false false (fun p => z (embed ps cut ⟨j,p⟩)) =
        localCold ps cut v j false false (fun p => x (embed ps cut ⟨j,p⟩)) := by
      have keepPort (p : Ports) :
          z (embed ps cut ⟨j,.inl (.inr p)⟩) = x (embed ps cut ⟨j,.inl (.inr p)⟩) := by
        rw [embed_port]
        rfl
      have keepWork (w : Work ps cut j) :
          z (embed ps cut ⟨j,.inr w⟩) = x (embed ps cut ⟨j,.inr w⟩) := by
        rw [embed_work]
        change xor (x (.inr ⟨j,.inr w⟩)) false = x (.inr ⟨j,.inr w⟩)
        exact Bool.xor_false _
      have read (p : Control ps cut j) :
          z (embed ps cut ⟨j,.inl (.inl p)⟩) = false ↔
            x (embed ps cut ⟨j,.inl (.inl p)⟩) = v ((selectors ps cut j).get p) := by
        have hv := supply (fun w => x w.val) h j p
        change x (.inl (.inl (selectorSource ps cut j p))) = _ at hv
        change xor (x (embed ps cut ⟨j,.inl (.inl p)⟩)) (x (.inl (.inl (selectorSource ps cut j p)))) = false ↔ _
        rw [hv]
        cases x (embed ps cut ⟨j,.inl (.inl p)⟩) <;> cases v ((selectors ps cut j).get p) <;> decide
      rw [cold_test,cold_test]
      simp only [keepPort,keepWork,read]
    simp only [localEq]

/-- The complete physical action on one selector sector, including the
untouched Bell pairs and the reference coordinates. -/
theorem loaded_native_tensor (v : Wire → Bool) (a b : RoundGroup ps → Bool)
    (φ : Ket (BellSpectator ps cut))
    (supply : ∀ y, φ y ≠ 0 → ∀ j p, y (selectorSpectator ps cut j p) =
      v ((selectors ps cut j).get p)) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) (bellSpectator ps cut a b φ)) =
      relabel (layout ps cut) (tensor (product (Local ps cut) (fun j =>
        run (localReadout ps cut j) (localInput ps cut v j (a (jobGroup ps cut j)) (b (jobGroup ps cut j))))
        (jobs ps cut)) (bellSpectator ps cut a b φ)) := by
  rw [loaded_readout_program,List.append_assoc,List.append_assoc,run_append,
    copy_on_detectors ps cut _ _ _ _ supply,run_append,loaders_on_detectors,run_append,warmup_exact]
  change run (placedClocks ps cut).program (relabel (layout ps cut)
    (tensor (product (Local ps cut) (fun j => localInput ps cut v j
      (a (jobGroup ps cut j)) (b (jobGroup ps cut j))) (jobs ps cut)) (bellSpectator ps cut a b φ))) = _
  rw [placedClocks_exact,readout_exact]

/-- Full matrix column of the seventeen-layer named-clock readout.
The input has blank detector wires, supplied Bell pairs and arbitrary
spectators supported on the chosen selector bits. -/
theorem loaded_native_columns (x : Physical ps cut → Bool) (a b : RoundGroup ps → Bool)
    (φ : Ket (BellSpectator ps cut)) (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x)
    (supply : ∀ y, φ y ≠ 0 → ∀ j p, y (selectorSpectator ps cut j p) =
      value ps cut x ((selectors ps cut j).get p)) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) (bellSpectator ps cut a b φ)) x =
    (((jobs ps cut).map fun j => localWeight ps cut j (value ps cut x)
      (a (jobGroup ps cut j)) (b (jobGroup ps cut j))).prod) *
      bellSpectator ps cut a b φ (x ∘ Subtype.val) := by
  have clocks : (loadedReadoutClocks ps cut).program =
      [copyLayer ps cut] ++ (loaders ps cut ++ (preparedClocks ps cut).program) := by
    rw [loaded_readout_program,preparedClocks_program]
    simp only [List.append_assoc]
  rw [clocks,run_append,copy_on_detectors ps cut _ _ _ _ supply,run_append,loaders_on_detectors,
    preparedClocks_column ps cut x _ _ _ sel zero]
  rfl


private def spectatorValue (u : BellSpectator ps cut → Bool) : Wire → Bool :=
  value ps cut (fun w => if h : w ∉ Set.range (embed ps cut) ∧
    w ∉ Set.range (fun z : RoundGroup ps × Bool => dataPort ps cut z.1 z.2)
    then u ⟨w,h⟩ else false)

private theorem spectator_value_selector (u : BellSpectator ps cut → Bool) (j : RoundJob ps cut)
    (p : Control ps cut j) :
    spectatorValue ps cut u ((selectors ps cut j).get p) = u (selectorSpectator ps cut j p) := by
  have named : (selectors ps cut j).get p ∈ names ps cut := (selectorSource ps cut j p).property
  unfold spectatorValue value
  rw [dite_eq_left named]
  have h := (selectorSpectator ps cut j p).property
  change _ ∉ _ ∧ _ ∉ _ at h
  exact dite_eq_left h

/-- A coherent spectator may be entangled across selector values. The native
readout preserves those values and evaluates each branch using the same
physical column, with no fixed-selector hypothesis on the input. -/
theorem coherent_loaded_native_tensor (x : Physical ps cut → Bool) (a b : RoundGroup ps → Bool)
    (φ : Ket (BellSpectator ps cut)) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) (bellSpectator ps cut a b φ)) x =
    ((jobs ps cut).map fun j => run (localReadout ps cut j)
      (localInput ps cut (value ps cut x) j (a (jobGroup ps cut j)) (b (jobGroup ps cut j)))
      (fun p => x (embed ps cut ⟨j,p⟩))).prod * bellSpectator ps cut a b φ (x ∘ Subtype.val) := by
  classical
  let boot (ψ : Ket (BellSpectator ps cut)) :=
    cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) (bellSpectator ps cut a b ψ)
  let outWord : BellSpectator ps cut → Bool := x ∘ Subtype.val
  have expansion : boot φ = ∑ u : BellSpectator ps cut → Bool, φ u • boot (basis u) := by
    funext y
    let key : BellSpectator ps cut → Bool := y ∘ Subtype.val
    simp only [boot,cold,Placement.layout,layout_eval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    let f := ((jobs ps cut).map fun j => localCold ps cut (fun _ => false) j false false
      (fun p => y (embed ps cut ⟨j,p⟩))).prod
    let g := ((groups ps).map fun q => Load.bell (a q) (b q) (fun p => y (dataPort ps cut q p))).prod
    change f * (g * φ key) = ∑ u, φ u * (f * (g * basis u key))
    rw [Finset.sum_eq_single key]
    · simp [basis]
      ring
    · intro u _ h
      simp [basis,h.symm]
    · simp
  have absent (u : BellSpectator ps cut → Bool) (h : u ≠ outWord) :
      run (loadedReadoutClocks ps cut).program (boot (basis u)) x = 0 := by
    have support (y : BellSpectator ps cut → Bool) (nz : basis u y ≠ 0) (j : RoundJob ps cut)
        (p : Control ps cut j) :
        y (selectorSpectator ps cut j p) = spectatorValue ps cut u ((selectors ps cut j).get p) := by
      have e : y = u := by by_contra e; exact nz (by simp [basis,e])
      rw [e,spectator_value_selector]
    dsimp only [boot]
    rw [loaded_native_tensor ps cut _ _ _ _ support]
    change relabel (FamilyPreparation.layout (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut))
      _ x = _
    rw [layout_eval]
    have e : bellSpectator ps cut a b (basis u) (x ∘ Subtype.val) = 0 := by
      change _ * basis u outWord = 0
      simp [basis,h.symm]
    rw [e,mul_zero]
  have support (y : BellSpectator ps cut → Bool) (nz : basis outWord y ≠ 0) (j : RoundJob ps cut)
      (p : Control ps cut j) :
      y (selectorSpectator ps cut j p) = value ps cut x ((selectors ps cut j).get p) := by
    have e : y = outWord := by by_contra e; exact nz (by simp [basis,e])
    rw [e]
    have named : (selectors ps cut j).get p ∈ names ps cut := (selectorSource ps cut j p).property
    change x (.inl (.inl (selectorSource ps cut j p))) = _
    rw [value,dite_eq_left named]
    rfl
  change run (loadedReadoutClocks ps cut).program (boot φ) x = _
  rw [expansion,←linearRun_apply,map_sum]
  simp only [map_smul,linearRun_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single outWord]
  · dsimp only [boot]
    rw [loaded_native_tensor ps cut _ _ _ _ support]
    change φ outWord * relabel
      (FamilyPreparation.layout (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut)) _ x = _
    rw [layout_eval]
    let f := ((jobs ps cut).map fun j => run (localReadout ps cut j)
      (localInput ps cut (value ps cut x) j (a (jobGroup ps cut j)) (b (jobGroup ps cut j)))
      (fun p => x (embed ps cut ⟨j,p⟩))).prod
    let g := ((groups ps).map fun q => Load.bell (a q) (b q) (fun p => x (dataPort ps cut q p))).prod
    change φ outWord * (f * (g * basis outWord outWord)) = f * (g * φ outWord)
    simp [basis]
    ring
  · intro u _ h
    rw [absent u h,mul_zero]
  · simp


/-- On the output support, the physical detector columns reduce to the
symbolic six-qubit weights, even for a coherent spectator input. -/
theorem coherent_loaded_native_columns (x : Physical ps cut → Bool) (a b : RoundGroup ps → Bool)
    (φ : Ket (BellSpectator ps cut)) (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) (bellSpectator ps cut a b φ)) x =
    (((jobs ps cut).map fun j => localWeight ps cut j (value ps cut x)
      (a (jobGroup ps cut j)) (b (jobGroup ps cut j))).prod) *
      bellSpectator ps cut a b φ (x ∘ Subtype.val) := by
  rw [coherent_loaded_native_tensor]
  apply congrArg (· * bellSpectator ps cut a b φ (x ∘ Subtype.val))
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  exact local_column ps cut x j _ _ sel zero

/-- The column formula contracts a coherent sum of original Bell labels.
The spectator amplitudes can depend on both labels. -/
theorem coherent_loaded_native_sum (x : Physical ps cut → Bool)
    (φ : (RoundGroup ps → Bool × Bool) → Ket (BellSpectator ps cut))
    (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
        (∑ labels, bellSpectator ps cut (fun g => (labels g).1) (fun g => (labels g).2) (φ labels))) x =
    ∑ labels, (((jobs ps cut).map fun j => localWeight ps cut j (value ps cut x)
      (labels (jobGroup ps cut j)).1 (labels (jobGroup ps cut j)).2).prod) *
      bellSpectator ps cut (fun g => (labels g).1) (fun g => (labels g).2) (φ labels) (x ∘ Subtype.val) := by
  let component (labels : RoundGroup ps → Bool × Bool) :=
    bellSpectator ps cut (fun g => (labels g).1) (fun g => (labels g).2) (φ labels)
  let input := cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
  have distribute : input (∑ labels, component labels) = ∑ labels, input (component labels) := by
    funext y
    simp only [input,cold,layout,layout_eval,Finset.sum_apply,Finset.mul_sum]
  change run (loadedReadoutClocks ps cut).program (input (∑ labels, component labels)) x = _
  rw [distribute, ← linearRun_apply, map_sum]
  simp only [Finset.sum_apply,linearRun_apply]
  apply Finset.sum_congr rfl
  intro labels _
  exact coherent_loaded_native_columns ps cut x
    (fun g => (labels g).1) (fun g => (labels g).2) (φ labels) sel zero

end

end DepthReduction.Efficient.ProbeSix.Placement
