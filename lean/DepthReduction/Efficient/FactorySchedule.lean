module

public import DepthReduction.Efficient.FactorySetup
public import DepthReduction.Junction

/-! # Parallel phase and write clocks for a temporary-AND factory

Phase monomials each have a private plus pointer. A one-hot output has one
Fourier-basis target and a disjoint bundle of trees for the monomials in
that output's Boolean polynomial. That target queries all of the row's
roots in one fanout, and the product of their eigenvalues is an XOR.
All the trees are evaluated and uncomputed level by level.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule

open Circuit TemporaryAnd FamilyPreparation

variable {A : Type}

abbrev Trees (A : Type) := List (AndTree A)
abbrev Forest (ts : Trees A) := Bundle Tree.Wires ts

instance forestFinite : (ts : Trees A) → Fintype (Forest ts)
  | [] => inferInstanceAs (Fintype Empty)
  | t :: ts => by
    letI := forestFinite ts
    exact inferInstanceAs (Fintype (Tree.Wires t ⊕ Forest ts))

def forestMask (ts : Trees A) : Forest ts → Bool :=
  fun w => Tree.maskOn (index Tree.Wires ts w).1 (index Tree.Wires ts w).2

def value (x : A → Bool) (ts : Trees A) : Bool :=
  Junction.parity (ts.map fun t => t.all x)

noncomputable def forestInput (x : A → Bool) (ts : Trees A) : Ket (Forest ts) :=
  product Tree.Wires (Tree.furnished x) ts

noncomputable def forestOutput (x : A → Bool) (ts : Trees A) : Ket (Forest ts) :=
  product Tree.Wires (Tree.evaluated x) ts

theorem forest_carries (x : A → Bool) (ts : Trees A) :
    Carries (forestMask ts) (forestOutput x ts) (value x ts) := by
  induction ts with
  | nil =>
    intro y
    simp [forestOutput, product, value, Junction.parity, Slots.phase]
  | cons t ts ih =>
    change Carries (Sum.elim (Tree.maskOn t) (forestMask ts))
      (tensor (Tree.evaluated x t) (forestOutput x ts))
      (xor (t.all x) (value x ts))
    exact carries_tensor _ _ _ _ _ _ (Tree.evaluated_carries x t) ih

noncomputable def compute (ts : Trees A) : Program (Forest ts) :=
  runTogether Tree.Wires Tree.compute ts

noncomputable def uncompute (ts : Trees A) : Program (Forest ts) :=
  runTogether Tree.Wires Tree.uncompute ts

theorem compute_exact (x : A → Bool) (ts : Trees A) :
    run (compute ts) (forestInput x ts) = forestOutput x ts := by
  simp only [compute, forestInput, forestOutput, runTogether_exact, Tree.compute_exact]

theorem uncompute_exact (x : A → Bool) (ts : Trees A) :
    run (uncompute ts) (forestOutput x ts) = forestInput x ts := by
  simp only [uncompute, forestInput, forestOutput, runTogether_exact, Tree.uncompute_exact]

theorem compute_depth (ts : Trees A) (h : ∀ t ∈ ts, t.height ≤ d) :
    depth (compute ts) ≤ 3*d :=
  runTogether_depth _ _ _ _ fun t ht =>
    (Tree.compute_depth t).trans (Nat.mul_le_mul_left 3 (h t ht))

theorem uncompute_depth (ts : Trees A) (h : ∀ t ∈ ts, t.height ≤ d) :
    depth (uncompute ts) ≤ 3*d :=
  runTogether_depth _ _ _ _ fun t ht =>
    (Tree.uncompute_depth t).trans (Nat.mul_le_mul_left 3 (h t ht))

/-- An empty auxiliary port lets the same pointer circuits be used for
single roots and for bundles of roots. -/
def emptyKet : Ket Empty := fun _ => 1

abbrev PhaseWire (t : AndTree A) := Port (Tree.Wires t) Empty
abbrev WriteWire (ts : Trees A) := Port (Forest ts) Empty

variable {W : Type} [DecidableEq W]

def withData (p : Program W) : Program (Port W Empty) :=
  parallel ([] : Program Unit) (parallel p ([] : Program Empty))

theorem withData_depth (p : Program W) : depth (withData p) = depth p := by
  rw [withData, parallel_depth, parallel_depth]
  simp [depth]

theorem withData_loaded (p : Program W) (ψ : Ket W) (r : Bool) :
    run (withData p) (localLoaded ψ emptyKet r) = localLoaded (run p ψ) emptyKet r := by
  simp only [withData, localLoaded, parallel_run, run_nil]

theorem withData_bare (p : Program W) (ψ : Ket W) (r : Bool) :
    run (withData p) (barePort ψ emptyKet r) = barePort (run p ψ) emptyKet r := by
  simp only [withData, barePort, parallel_run, run_nil]

noncomputable def phaseInput (x : A → Bool) (t : AndTree A) : Ket (PhaseWire t) :=
  localLoaded (Tree.furnished x t) emptyKet false

noncomputable def writeInput (x : A → Bool) (ts : Trees A) : Ket (WriteWire ts) :=
  localLoaded (forestInput x ts) emptyKet false

noncomputable def writeOutput (x : A → Bool) (ts : Trees A) : Ket (WriteWire ts) :=
  barePort (forestInput x ts) emptyKet (value x ts)

/-- Positive powers are realized by emitting the corresponding number of
private phase monomials. The targets can all be clocked at once. -/
noncomputable def phaseCenter (t : AndTree A) : Program (PhaseWire t) :=
  phasePointer (Tree.maskOn t)

noncomputable def writeCenter (ts : Trees A) : Program (WriteWire ts) :=
  writePointer (forestMask ts)

theorem phase_center_exact (x : A → Bool) (t : AndTree A) :
    run (phaseCenter t) (localLoaded (Tree.evaluated x t) emptyKet false) =
      eighthRoot ^ (t.all x).toNat • localLoaded (Tree.evaluated x t) emptyKet false :=
  phasePointer_exact _ _ _ _ (Tree.evaluated_carries x t)

theorem write_center_exact (x : A → Bool) (ts : Trees A) :
    run (writeCenter ts) (localLoaded (forestOutput x ts) emptyKet false) =
      barePort (forestOutput x ts) emptyKet (value x ts) := by
  simpa only [writeCenter, Bool.false_xor] using
    writePointer_exact _ _ _ false _ (forest_carries x ts)

abbrev PhaseBank (ps : Trees A) := Bundle PhaseWire ps
abbrev WriteBank (ws : List (Trees A)) := Bundle WriteWire ws
abbrev Work (ps : Trees A) (ws : List (Trees A)) := PhaseBank ps ⊕ WriteBank ws

noncomputable def input (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) : Ket (Work ps ws) :=
  tensor (product PhaseWire (phaseInput x) ps) (product WriteWire (writeInput x) ws)

noncomputable def output (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) : Ket (Work ps ws) :=
  tensor (product PhaseWire (phaseInput x) ps) (product WriteWire (writeOutput x) ws)

def power (x : A → Bool) (ps : Trees A) : ℕ :=
  (ps.map (fun t => (t.all x).toNat)).sum

noncomputable def up (ps : Trees A) (ws : List (Trees A)) : Program (Work ps ws) :=
  parallel
    (runTogether PhaseWire (fun t => withData (Tree.compute t)) ps)
    (runTogether WriteWire (fun ts => withData (compute ts)) ws)

noncomputable def center (ps : Trees A) (ws : List (Trees A)) : Program (Work ps ws) :=
  parallel (runTogether PhaseWire phaseCenter ps) (runTogether WriteWire writeCenter ws)

noncomputable def down (ps : Trees A) (ws : List (Trees A)) : Program (Work ps ws) :=
  parallel
    (runTogether PhaseWire (fun t => withData (Tree.uncompute t)) ps)
    (runTogether WriteWire (fun ts => withData (uncompute ts)) ws)

noncomputable def program (ps : Trees A) (ws : List (Trees A)) : Program (Work ps ws) :=
  up ps ws ++ center ps ws ++ down ps ws

noncomputable def middleInput (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) : Ket (Work ps ws) :=
  tensor (product PhaseWire (fun t => localLoaded (Tree.evaluated x t) emptyKet false) ps)
    (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) ws)

noncomputable def middleOutput (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) : Ket (Work ps ws) :=
  tensor (product PhaseWire (fun t => localLoaded (Tree.evaluated x t) emptyKet false) ps)
    (product WriteWire (fun ts => barePort (forestOutput x ts) emptyKet (value x ts)) ws)

theorem up_exact (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) :
    run (up ps ws) (input x ps ws) = middleInput x ps ws := by
  rw [up, input, parallel_run, runTogether_exact, runTogether_exact]
  simp only [phaseInput, writeInput, withData_loaded, Tree.compute_exact, compute_exact, middleInput]

theorem down_exact (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) :
    run (down ps ws) (middleOutput x ps ws) = output x ps ws := by
  rw [down, middleOutput, parallel_run, runTogether_exact, runTogether_exact]
  simp only [withData_loaded, withData_bare, Tree.uncompute_exact, uncompute_exact, output]
  rfl

private theorem phaseProduct (x : A → Bool) (f : (t : AndTree A) → Ket (PhaseWire t))
    (ps : Trees A) :
    product PhaseWire (fun t => eighthRoot ^ (t.all x).toNat • f t) ps =
      eighthRoot ^ power x ps • product PhaseWire f ps := by
  induction ps with
  | nil => simp [power, product]
  | cons t ps ih =>
    rw [product, ih, product]
    have hp : power x (t :: ps) = (t.all x).toNat + power x ps := rfl
    rw [hp, pow_add]
    funext y
    let a := eighthRoot ^ (t.all x).toNat
    let b := eighthRoot ^ power x ps
    let c := f t (y ∘ Sum.inl)
    let d := product PhaseWire f ps (y ∘ Sum.inr)
    change (a*c)*(b*d) = (a*b)*(c*d)
    ring

theorem center_exact (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) :
    run (center ps ws) (middleInput x ps ws) =
      eighthRoot ^ power x ps • middleOutput x ps ws := by
  rw [center, middleInput, parallel_run, runTogether_exact, runTogether_exact]
  simp only [phase_center_exact, write_center_exact, phaseProduct, middleOutput]
  funext y
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  ring

/-- Evaluate every phase monomial and every write row in one parallel
schedule. The output targets are in computational coordinates. The phase
pointers and every tree are returned to their initial states. -/
theorem program_exact (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) :
    run (program ps ws) (input x ps ws) = eighthRoot ^ power x ps • output x ps ws := by
  rw [program, run_append, run_append, up_exact, center_exact, ← linearRun_apply, map_smul,
    linearRun_apply, down_exact]

theorem up_depth (ps : Trees A) (ws : List (Trees A)) (hp : ∀ t ∈ ps, t.height ≤ d)
    (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ d) :
    depth (up ps ws) ≤ 3*d := by
  rw [up, parallel_depth, max_le_iff]
  constructor
  · exact runTogether_depth _ _ _ _ (fun t ht => by
      rw [withData_depth]; exact (Tree.compute_depth t).trans (Nat.mul_le_mul_left 3 (hp t ht)))
  · exact runTogether_depth _ _ _ _ (fun ts ht => by
      rw [withData_depth]; exact compute_depth ts (hw ts ht))

theorem center_depth (ps : Trees A) (ws : List (Trees A)) :
    depth (center ps ws) ≤ 5 := by
  rw [center, parallel_depth, max_le_iff]
  constructor
  · exact runTogether_depth _ _ _ _ (fun t _ => (phasePointer_depth (Tree.maskOn t)).le)
  · exact runTogether_depth _ _ _ _ (fun ts _ => (writePointer_depth (forestMask ts)).le.trans (by decide))

theorem down_depth (ps : Trees A) (ws : List (Trees A)) (hp : ∀ t ∈ ps, t.height ≤ d)
    (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ d) :
    depth (down ps ws) ≤ 3*d := by
  rw [down, parallel_depth, max_le_iff]
  constructor
  · exact runTogether_depth _ _ _ _ (fun t ht => by
      rw [withData_depth]; exact (Tree.uncompute_depth t).trans (Nat.mul_le_mul_left 3 (hp t ht)))
  · exact runTogether_depth _ _ _ _ (fun ts ht => by
      rw [withData_depth]; exact uncompute_depth ts (hw ts ht))

theorem program_depth (ps : Trees A) (ws : List (Trees A)) (hp : ∀ t ∈ ps, t.height ≤ d)
    (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ d) :
    depth (program ps ws) ≤ 6*d+5 := by
  have hu := up_depth ps ws hp hw
  have hm := center_depth ps ws
  have hd := down_depth ps ws hp hw
  simp only [program, depth, List.length_append] at *
  omega

theorem list_height (a : A) (as : List A) (h : 1+as.length ≤ 28) :
    (AndTree.ofList a as).height ≤ 5 := by
  have hs := AndTree.height_le _ (AndTree.balanced_ofList a as)
  rw [AndTree.size_ofList] at hs
  exact hs.trans (Nat.clog_le_of_le_pow (by omega))

theorem five_level_depth (ps : Trees A) (ws : List (Trees A)) (hp : ∀ t ∈ ps, t.height ≤ 5)
    (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ 5) :
    depth (program ps ws) ≤ 35 :=
  program_depth ps ws hp hw

/-! ## Organizing copied computational literals into one prepared forest -/

noncomputable def forestRaw (x : A → Bool) (ts : Trees A) : Ket (Forest ts) :=
  product Tree.Wires (TreeSetup.raw x) ts

noncomputable def forestSetup (ts : Trees A) : Program (Forest ts) :=
  runTogether Tree.Wires TreeSetup.setup ts

theorem forest_setup_exact (x : A → Bool) (ts : Trees A) :
    run (forestSetup ts) (forestRaw x ts) = forestInput x ts := by
  simp only [forestSetup, forestInput, forestRaw, runTogether_exact, TreeSetup.setup_exact]

theorem forest_setup_depth (ts : Trees A) : depth (forestSetup ts) ≤ 3 :=
  runTogether_depth _ _ _ _ (fun t _ => TreeSetup.setup_depth t)

def setupWithPointer (p : Program W) : Program (Port W Empty) :=
  parallel (serial [.H ()]) (parallel p ([] : Program Empty))

theorem setup_with_pointer_exact (p : Program W) (ψ : Ket W) :
    run (setupWithPointer p) (barePort ψ emptyKet false) =
      localLoaded (run p ψ) emptyKet false := by
  rw [setupWithPointer, barePort, parallel_run, parallel_run, run_nil]
  congr 1

theorem setup_with_pointer_depth (p : Program W) (hp : depth p ≤ 3) :
    depth (setupWithPointer p) ≤ 3 := by
  rw [setupWithPointer, parallel_depth, max_le_iff, parallel_depth, max_le_iff]
  exact ⟨by decide, hp, Nat.zero_le _⟩

noncomputable def rawState (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) : Ket (Work ps ws) :=
  tensor
    (product PhaseWire (fun t => barePort (TreeSetup.raw x t) emptyKet false) ps)
    (product WriteWire (fun ts => barePort (forestRaw x ts) emptyKet false) ws)

noncomputable def setup (ps : Trees A) (ws : List (Trees A)) : Program (Work ps ws) :=
  parallel
    (runTogether PhaseWire (fun t => setupWithPointer (TreeSetup.setup t)) ps)
    (runTogether WriteWire (fun ts => setupWithPointer (forestSetup ts)) ws)

theorem initialize_exact (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) :
    run (setup ps ws) (rawState x ps ws) = input x ps ws := by
  rw [setup, rawState, parallel_run, runTogether_exact, runTogether_exact]
  simp only [setup_with_pointer_exact, TreeSetup.setup_exact, forest_setup_exact, input]
  rfl

theorem initialize_depth (ps : Trees A) (ws : List (Trees A)) :
    depth (setup ps ws) ≤ 3 := by
  rw [setup, parallel_depth, max_le_iff]
  exact ⟨runTogether_depth _ _ _ _ (fun t _ => setup_with_pointer_depth _ (TreeSetup.setup_depth t)),
    runTogether_depth _ _ _ _ (fun ts _ => setup_with_pointer_depth _ (forest_setup_depth ts))⟩

/-- Copying each seed variable to the occurrences named by this table
initializes the physical leaves. An absent source leaves the wire at zero. -/
def workOrigin (ps : Trees A) (ws : List (Trees A)) : Work ps ws → Option A
  | .inl w =>
    let q := index PhaseWire ps w
    match q.2 with
    | .inr (.inl u) => TreeSetup.origin q.1 u
    | _ => none
  | .inr w =>
    let q := index WriteWire ws w
    match q.2 with
    | .inr (.inl u) =>
      let t := index Tree.Wires q.1 u
      TreeSetup.origin t.1 t.2
    | _ => none

theorem raw_state_basis (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) :
    rawState x ps ws = NativeBank.basis (fun w => ((workOrigin ps ws w).map x).getD false) := by
  have basisBit : (fun z : Unit → Bool => bitBasis false (z ())) =
      NativeBank.basis (fun _ => false) := by
    funext z
    classical
    have key : z () = false ↔ z = fun _ => false :=
      ⟨fun h => funext fun ⟨⟩ => h, fun h => congrFun h ()⟩
    simp [bitBasis, NativeBank.basis, key]
  have emptyBasis : emptyKet = NativeBank.basis (fun _ => false) := by
    funext z
    classical
    have e : z = fun _ => false := funext fun i => nomatch i
    simp [emptyKet, NativeBank.basis, e]
  have bareBasis {K : Type} (x : K → Bool) :
      barePort (NativeBank.basis x) emptyKet false =
        NativeBank.basis (Sum.elim (fun _ => false) (Sum.elim x (fun _ => false))) := by
    rw [barePort, basisBit, emptyBasis, ← NativeBank.tensor_basis, ← NativeBank.tensor_basis]
  have forestBasis (ts : Trees A) :
      forestRaw x ts =
        NativeBank.basis (fun w => TreeSetup.assignment x (index Tree.Wires ts w).1 (index Tree.Wires ts w).2) := by
    rw [forestRaw, show TreeSetup.raw x = (fun t => NativeBank.basis (TreeSetup.assignment x t)) from
      funext (TreeSetup.raw_basis x)]
    exact product_basis Tree.Wires (fun w => TreeSetup.assignment x w.1 w.2) ts
  rw [rawState]
  simp only [TreeSetup.raw_basis, forestBasis, bareBasis]
  rw [show product PhaseWire
      (fun t => NativeBank.basis (Sum.elim (fun _ => false)
        (Sum.elim (TreeSetup.assignment x t) (fun _ => false)))) ps = _ from
      product_basis PhaseWire (fun z => Sum.elim (fun _ => false)
        (Sum.elim (TreeSetup.assignment x z.1) (fun _ => false)) z.2) ps,
    show product WriteWire
      (fun ts => NativeBank.basis (Sum.elim (fun _ => false)
        (Sum.elim (fun w => TreeSetup.assignment x (index Tree.Wires ts w).1 (index Tree.Wires ts w).2)
          (fun _ => false)))) ws = _ from
      product_basis WriteWire (fun z => Sum.elim (fun _ => false)
        (Sum.elim (fun w => TreeSetup.assignment x (index Tree.Wires z.1 w).1 (index Tree.Wires z.1 w).2)
          (fun _ => false)) z.2) ws,
    ← NativeBank.tensor_basis]
  congr 1
  funext w
  rcases w with w|w
  · cases h : (index PhaseWire ps w).2 with
    | inl _ => simp [workOrigin, h, Function.comp_def]
    | inr u => cases u <;> simp [workOrigin, h, Function.comp_def, TreeSetup.assignment]
  · cases h : (index WriteWire ws w).2 with
    | inl _ => simp [workOrigin, h, Function.comp_def]
    | inr u => cases u <;> simp [workOrigin, h, Function.comp_def, TreeSetup.assignment]

/-- Four blocks execute the factory locally from copied literal bits. -/
noncomputable def initialProgram (ps : Trees A) (ws : List (Trees A)) : Program (Work ps ws) :=
  setup ps ws ++ program ps ws

theorem initial_program_exact (x : A → Bool) (ps : Trees A) (ws : List (Trees A)) :
    run (initialProgram ps ws) (NativeBank.basis (fun w => ((workOrigin ps ws w).map x).getD false)) =
      eighthRoot ^ power x ps • output x ps ws := by
  rw [← raw_state_basis, initialProgram, run_append, initialize_exact, program_exact]

end DepthReduction.Efficient.Factory.Schedule
