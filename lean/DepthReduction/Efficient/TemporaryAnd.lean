module

public import DepthReduction.Efficient.Factory
public import DepthReduction.FamilyPreparation

/-! # A native temporary AND

One fanout query, one Hadamard clock, and one positive-T clock transform a
Fourier-encoded repetition state into an eigenstate for the product bit.
Every query has private copies of both input eigenstates. Seven controls per
group let the inverse use the complementary T multiplicity in one clock.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.TemporaryAnd

open Circuit NativeBank

def complement {W : Type} (selected x : W → Bool) : W → Bool :=
  fun i => xor (x i) (selected i)

/-- The sign of complementing the selected wires encodes a bit. -/
def Carries {W : Type} (selected : W → Bool) (ψ : Ket W) (a : Bool) : Prop :=
  ∀ x, ψ (complement selected x) = Slots.phase a * ψ x

structure Query where
  left : Bool
  right : Bool
  forwardPhase : Bool
  reversePhase : Bool

/-- Each group holds seven identical bits after its Hadamard clock.
Positive groups apply one forward T and seven reverse Ts. Negative groups
apply seven forward Ts and one reverse T. -/
def group (left right positive : Bool) : List Query :=
  ⟨left, right, true, true⟩ ::
    List.replicate 6 ⟨left, right, !positive, positive⟩

def queries : List Query :=
  group false false true ++ group true false false ++
    group false true false ++ group true true true

def mask (q : Query) (a b : Bool) : Bool := xor (q.left && a) (q.right && b)

abbrev Port (L R : Type) := Unit ⊕ (L ⊕ R)
abbrev Ports (L R : Type) := FamilyPreparation.Bundle (fun _ : Query => Port L R) queries
abbrev Wire (L R : Type) := Unit ⊕ Ports L R

def bitBasis (b v : Bool) : ℂ := if v = b then 1 else 0

noncomputable def bitFourier (b v : Bool) : ℂ := Slots.H (bitBasis b) v

private theorem bitFourier_value (b v : Bool) :
    bitFourier b v = Slots.scale * Slots.phase (b && v) := by
  cases b <;> cases v <;> simp [bitFourier, bitBasis, Slots.H, Slots.phase]

noncomputable def localLoaded {L R : Type} (ψ : Ket L) (φ : Ket R) (r : Bool) : Ket (Port L R) :=
  tensor (fun x => bitFourier r (x ())) (tensor ψ φ)

def localRead {L R : Type} (ψ : Ket L) (φ : Ket R) (q : Query) (r a b : Bool) : Ket (Port L R) :=
  tensor (fun x => bitBasis (xor r (mask q a b)) (x ())) (tensor ψ φ)

variable {L R : Type} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]

def selected (useLeft : L → Bool) (useRight : R → Bool) (q : Query) : Port L R → Bool
  | .inl _ => false
  | .inr (.inl i) => q.left && useLeft i
  | .inr (.inr i) => q.right && useRight i

def targets (useLeft : L → Bool) (useRight : R → Bool) (q : Query) : Finset (Port L R) :=
  Finset.univ.filter fun w => selected useLeft useRight q w = true

omit [DecidableEq L] [DecidableEq R] in
theorem mem_targets (useLeft : L → Bool) (useRight : R → Bool) (q : Query) (w : Port L R) :
    w ∈ targets useLeft useRight q ↔ selected useLeft useRight q w = true := by
  unfold targets
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ w))

def fan (useLeft : L → Bool) (useRight : R → Bool) (q : Query) : Gate (Port L R) :=
  .fanout (.inl ()) (targets useLeft useRight q) (by
    intro h
    have e := (mem_targets useLeft useRight q _).mp h
    exact Bool.noConfusion e)

def had : Gate (Port L R) := .H (.inl ())

def phaseClock (on : Bool) : Layer (Port L R) :=
  if on then ⟨[.T (.inl ())], by simp⟩ else idle

def forwardPort (useLeft : L → Bool) (useRight : R → Bool) (q : Query) : Program (Port L R) :=
  serial [fan useLeft useRight q, had] ++ [phaseClock q.forwardPhase]

def reversePort (useLeft : L → Bool) (useRight : R → Bool) (q : Query) : Program (Port L R) :=
  [phaseClock q.reversePhase] ++ serial [had, fan useLeft useRight q]

private theorem toggledBit (enabled wire v x : Bool) :
    (if (enabled && wire) = true then xor x v else x) =
      if (enabled && v) = true then xor x wire else x := by decide +revert

private theorem queryPorts (useLeft : L → Bool) (useRight : R → Bool)
    (q : Query) (ψ : Ket L) (φ : Ket R) (a b r : Bool)
    (ha : Carries useLeft ψ a) (hb : Carries useRight φ b) :
    (fan useLeft useRight q).act (localLoaded ψ φ r) =
      localLoaded ψ φ (xor r (mask q a b)) := by
  funext x
  let v := x (.inl ())
  let leftIn : L → Bool := fun i => x (.inr (.inl i))
  let rightIn : R → Bool := fun i => x (.inr (.inr i))
  let y := flipTargets (.inl ()) (targets useLeft useRight q) x
  have anchor : y (.inl ()) = v := by
    change (if (.inl () : Port L R) ∈ targets useLeft useRight q then xor v v else v) = v
    simp only [mem_targets, selected, Bool.false_eq_true, ite_false]
  have left : (fun i : L => y (.inr (.inl i))) =
      if q.left && v then complement useLeft leftIn else leftIn := by
    funext i
    change (if .inr (.inl i) ∈ targets useLeft useRight q then xor (leftIn i) v else leftIn i) = _
    simp only [mem_targets, ite_apply]
    exact toggledBit _ _ _ _
  have right : (fun i : R => y (.inr (.inr i))) =
      if q.right && v then complement useRight rightIn else rightIn := by
    funext i
    change (if .inr (.inr i) ∈ targets useLeft useRight q then xor (rightIn i) v else rightIn i) = _
    simp only [mem_targets, ite_apply]
    exact toggledBit _ _ _ _
  change bitFourier r (y (.inl ())) * (ψ (fun i => y (.inr (.inl i))) *
      φ (fun i => y (.inr (.inr i)))) =
    bitFourier (xor r (mask q a b)) v * (ψ leftIn * φ rightIn)
  rw [anchor, left, right]
  have hl := ha leftIn
  have hr := hb rightIn
  rcases q with ⟨l,t,_,_⟩
  cases l <;> cases t <;> cases r <;> cases a <;> cases b <;> cases v <;>
    simp [bitFourier_value, mask, Slots.phase, hl, hr]

omit [Fintype L] [Fintype R] in
private theorem readPort (q : Query) (ψ : Ket L) (φ : Ket R) (r a b : Bool) :
    had.act (localLoaded ψ φ (xor r (mask q a b))) = localRead ψ φ q r a b := by
  funext x
  let v := x (.inl ())
  let leftIn : L → Bool := fun i => x (.inr (.inl i))
  let rightIn : R → Bool := fun i => x (.inr (.inr i))
  have step (z : Bool) :
      localLoaded ψ φ (xor r (mask q a b)) (Function.update x (.inl ()) z) =
        bitFourier (xor r (mask q a b)) z * (ψ leftIn * φ rightIn) := by
    simp [localLoaded, tensor, leftIn, rightIn, Function.comp_def]
  change Slots.H (fun z => localLoaded ψ φ (xor r (mask q a b))
    (Function.update x (.inl ()) z)) v =
      bitBasis (xor r (mask q a b)) v * (ψ leftIn * φ rightIn)
  simp only [step]
  rw [show ∀ f : Bool → ℂ, ∀ c : ℂ, ∀ z,
    Slots.H (fun t => f t * c) z = Slots.H f z * c by
      intro f c z; simp [Slots.H]; ring]
  exact congrArg (· * (ψ leftIn * φ rightIn))
    (congrFun (Slots.H_twice (bitBasis (xor r (mask q a b)))) v)

omit [Fintype L] [Fintype R] in
private theorem unReadPort (q : Query) (ψ : Ket L) (φ : Ket R) (r a b : Bool) :
    had.act (localRead ψ φ q r a b) = localLoaded ψ φ (xor r (mask q a b)) := by
  funext x
  have step (z : Bool) : localRead ψ φ q r a b (Function.update x (.inl ()) z) =
      bitBasis (xor r (mask q a b)) z *
        (ψ (fun i => x (.inr (.inl i))) * φ (fun i => x (.inr (.inr i)))) := by
    simp [localRead, tensor, Function.comp_def]
  change Slots.H (fun z => localRead ψ φ q r a b (Function.update x (.inl ()) z)) _ = _
  simp only [step]
  simp [localLoaded, tensor, bitFourier, Slots.H, Function.comp_def]
  ring

def tPower (on bit : Bool) : ℕ := (on && bit).toNat

omit [Fintype L] [Fintype R] in
theorem phasePort (q : Query) (ψ : Ket L) (φ : Ket R) (r a b on : Bool) :
    run [phaseClock (L := L) (R := R) on] (localRead ψ φ q r a b) =
      eighthRoot ^ tPower on (xor r (mask q a b)) • localRead ψ φ q r a b := by
  funext x
  cases on with
  | false => simp [phaseClock, idle, run_singleton, tPower, sweep_nil]
  | true =>
    have e (bit v : Bool) : (if v then eighthRoot else 1) * bitBasis bit v =
        eighthRoot ^ tPower true bit * bitBasis bit v := by
      cases bit <;> cases v <;> simp [tPower, bitBasis]
    simp only [phaseClock, ite_true, run_singleton, sweep_cons, sweep_nil, Gate.act, localRead,
      tensor, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, e, mul_assoc]

theorem forwardPort_exact (useLeft : L → Bool) (useRight : R → Bool)
    (q : Query) (ψ : Ket L) (φ : Ket R) (r a b : Bool)
    (ha : Carries useLeft ψ a) (hb : Carries useRight φ b) :
    run (forwardPort useLeft useRight q) (localLoaded ψ φ r) =
      eighthRoot ^ tPower q.forwardPhase (xor r (mask q a b)) • localRead ψ φ q r a b := by
  rw [forwardPort, run_append, run_serial, sweep_cons, sweep_cons, sweep_nil,
    queryPorts useLeft useRight q ψ φ a b r ha hb, readPort, phasePort]

theorem reversePort_exact (useLeft : L → Bool) (useRight : R → Bool)
    (q : Query) (ψ : Ket L) (φ : Ket R) (r a b : Bool)
    (ha : Carries useLeft ψ a) (hb : Carries useRight φ b) :
    run (reversePort useLeft useRight q) (localRead ψ φ q r a b) =
      eighthRoot ^ tPower q.reversePhase (xor r (mask q a b)) • localLoaded ψ φ r := by
  rw [reversePort, run_append, phasePort, ← linearRun_apply, map_smul, linearRun_apply,
    run_serial, sweep_cons, sweep_cons, sweep_nil, unReadPort,
    ← queryPorts useLeft useRight q ψ φ a b r ha hb]
  rw [fan, fanout_self_inverse]

open FamilyPreparation

def forwardPower (r a b : Bool) : ℕ :=
  (queries.map fun q => tPower q.forwardPhase (xor r (mask q a b))).sum

def reversePower (r a b : Bool) : ℕ :=
  (queries.map fun q => tPower q.reversePhase (xor r (mask q a b))).sum

theorem forwardPower_and (r a b : Bool) : forwardPower r a b = andPower r a b := by
  decide +revert

theorem roundTripPower (r a b : Bool) : (forwardPower r a b + reversePower r a b) % 8 = 0 := by
  decide +revert

noncomputable def forward (useLeft : L → Bool) (useRight : R → Bool) : Program (Wire L R) :=
  parallel ([] : Program Unit)
    (runTogether (fun _ => Port L R) (forwardPort useLeft useRight) queries)

noncomputable def backward (useLeft : L → Bool) (useRight : R → Bool) : Program (Wire L R) :=
  parallel ([] : Program Unit)
    (runTogether (fun _ => Port L R) (reversePort useLeft useRight) queries)

theorem forward_depth (useLeft : L → Bool) (useRight : R → Bool) :
    depth (forward useLeft useRight) ≤ 3 := by
  rw [forward, parallel_depth]
  apply max_le (by decide)
  exact runTogether_depth _ _ _ _ (fun _ _ => Nat.le_refl _)

theorem backward_depth (useLeft : L → Bool) (useRight : R → Bool) :
    depth (backward useLeft useRight) ≤ 3 := by
  rw [backward, parallel_depth]
  apply max_le (by decide)
  exact runTogether_depth _ _ _ _ (fun _ _ => Nat.le_refl _)

noncomputable def loadedBranch (ψ : Ket L) (φ : Ket R) (r : Bool) : Ket (Wire L R) :=
  tensor (fun z => bitBasis r (z ()))
    (product (fun _ => Port L R) (fun _ => localLoaded ψ φ r) queries)

def readBranch (ψ : Ket L) (φ : Ket R) (r a b : Bool) : Ket (Wire L R) :=
  tensor (fun z => bitBasis r (z ()))
    (product (fun _ => Port L R) (fun q => localRead ψ φ q r a b) queries)

noncomputable def loaded (ψ : Ket L) (φ : Ket R) : Ket (Wire L R) :=
  Slots.scale • (loadedBranch ψ φ false + loadedBranch ψ φ true)

noncomputable def read (ψ : Ket L) (φ : Ket R) (a b : Bool) : Ket (Wire L R) :=
  Slots.scale • (andAmplitude false a b • readBranch ψ φ false a b +
    andAmplitude true a b • readBranch ψ φ true a b)

omit [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R] in
theorem product_power (ps : Query → ℕ) (f : Query → Ket (Port L R))
    (is : List Query) :
    product (fun _ => Port L R) (fun q => eighthRoot ^ ps q • f q) is =
      eighthRoot ^ (is.map ps).sum • product (fun _ => Port L R) f is := by
  induction is with
  | nil => simp [product]
  | cons q is ih =>
    rw [product, ih, product, List.map_cons, List.sum_cons, pow_add]
    funext x
    let a := eighthRoot ^ ps q
    let b := eighthRoot ^ (is.map ps).sum
    let c := f q (x ∘ Sum.inl)
    let d := product (fun _ => Port L R) f is (x ∘ Sum.inr)
    change (a*c)*(b*d) = (a*b)*(c*d)
    ring

theorem tensor_smul' {A B : Type} (c : ℂ) (f : Ket A) (g : Ket B) :
    tensor f (c • g) = c • tensor f g := by
  funext x
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  ring

theorem forward_branch (useLeft : L → Bool) (useRight : R → Bool) (ψ : Ket L) (φ : Ket R)
    (r a b : Bool) (ha : Carries useLeft ψ a) (hb : Carries useRight φ b) :
    run (forward useLeft useRight) (loadedBranch ψ φ r) =
      eighthRoot ^ forwardPower r a b • readBranch ψ φ r a b := by
  rw [forward, loadedBranch, parallel_run, run_nil, runTogether_exact]
  simp only [forwardPort_exact useLeft useRight _ ψ φ r a b ha hb, product_power,
    tensor_smul', forwardPower, readBranch]

theorem backward_branch (useLeft : L → Bool) (useRight : R → Bool) (ψ : Ket L) (φ : Ket R)
    (r a b : Bool) (ha : Carries useLeft ψ a) (hb : Carries useRight φ b) :
    run (backward useLeft useRight) (readBranch ψ φ r a b) =
      eighthRoot ^ reversePower r a b • loadedBranch ψ φ r := by
  rw [backward, readBranch, parallel_run, run_nil, runTogether_exact]
  simp only [reversePort_exact useLeft useRight _ ψ φ r a b ha hb, product_power,
    tensor_smul', reversePower, loadedBranch]

/-- The native three-clock node preserves both input eigenstates in every
private branch. The anchor branches acquire the two exact relative phases. -/
theorem forward_exact (useLeft : L → Bool) (useRight : R → Bool) (ψ : Ket L) (φ : Ket R)
    (a b : Bool) (ha : Carries useLeft ψ a) (hb : Carries useRight φ b) :
    run (forward useLeft useRight) (loaded ψ φ) = read ψ φ a b := by
  rw [loaded, ← linearRun_apply, map_smul, map_add, linearRun_apply, linearRun_apply,
    forward_branch _ _ _ _ _ _ _ ha hb, forward_branch _ _ _ _ _ _ _ ha hb]
  simp only [read, forwardPower_and, andAmplitude, ← pow_eq_pow_mod _ root_eight]

/-- The complementary T clock followed by Hadamards and fanouts erases the
temporary AND without reversing any individual T through seven clocks. -/
theorem backward_exact (useLeft : L → Bool) (useRight : R → Bool) (ψ : Ket L) (φ : Ket R)
    (a b : Bool) (ha : Carries useLeft ψ a) (hb : Carries useRight φ b) :
    run (backward useLeft useRight) (read ψ φ a b) = loaded ψ φ := by
  have cancel (r : Bool) : andAmplitude r a b * eighthRoot ^ reversePower r a b = 1 := by
    rw [andAmplitude, ← pow_eq_pow_mod (andPower r a b) root_eight, ← forwardPower_and,
      ← pow_add, pow_eq_pow_mod (forwardPower r a b + reversePower r a b) root_eight,
      roundTripPower, pow_zero]
  rw [read, ← linearRun_apply, map_smul, map_add, map_smul, map_smul, linearRun_apply,
    linearRun_apply, backward_branch _ _ _ _ _ _ _ ha hb, backward_branch _ _ _ _ _ _ _ ha hb]
  simp only [smul_smul, cancel, one_smul, loaded]

/-- The anchor and the query controls carry the encoded bit. All child wires
remain spectators when this node is queried at the next tree level. -/
def rootMask : Wire L R → Bool
  | .inl _ => true
  | .inr w =>
    match (index (fun _ : Query => Port L R) queries w).2 with
    | .inl _ => true
    | .inr _ => false

private theorem bitBasis_flip (r v m : Bool) :
    bitBasis (xor r m) (!v) = bitBasis (xor (!r) m) v := by
  cases r <;> cases v <;> cases m <;> rfl

omit [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R] in
private theorem product_flip (ψ : Ket L) (φ : Ket R) (r a b : Bool) (is : List Query)
    (x : Bundle (fun _ : Query => Port L R) is → Bool) :
    product (fun _ => Port L R) (fun q => localRead ψ φ q r a b) is
      (complement (fun w => match (index (fun _ : Query => Port L R) is w).2 with
        | .inl _ => true
        | .inr _ => false) x) =
      product (fun _ => Port L R) (fun q => localRead ψ φ q (!r) a b) is x := by
  induction is with
  | nil => rfl
  | cons q is ih =>
    let z : Port L R ⊕ Bundle (fun _ : Query => Port L R) is → Bool := x
    have left : localRead ψ φ q r a b
        (fun w => xor (z (.inl w)) (match w with | .inl _ => true | .inr _ => false)) =
        localRead ψ φ q (!r) a b (z ∘ Sum.inl) := by
      simp only [localRead, tensor, Function.comp_def, Bool.xor_true, Bool.xor_false, bitBasis_flip]
    exact congrArg₂ (· * ·) left (ih (z ∘ Sum.inr))

omit [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R] in
private theorem branch_flip (ψ : Ket L) (φ : Ket R) (r a b : Bool) (x : Wire L R → Bool) :
    readBranch ψ φ r a b (complement rootMask x) = readBranch ψ φ (!r) a b x := by
  simp only [readBranch, tensor, Function.comp_apply]
  rw [show complement rootMask x (.inl ()) = !(x (.inl ())) from Bool.xor_true ..]
  rw [show bitBasis r (!(x (.inl ()))) = bitBasis (!r) (x (.inl ())) by
    cases r <;> cases x (.inl ()) <;> rfl]
  exact congrArg (bitBasis (!r) (x (.inl ())) * ·) (product_flip ψ φ r a b queries (x ∘ Sum.inr))

omit [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R] in
theorem read_carries (ψ : Ket L) (φ : Ket R) (a b : Bool) :
    Carries rootMask (read ψ φ a b) (a && b) := by
  intro x
  simp only [read, Pi.smul_apply, Pi.add_apply, smul_eq_mul, branch_flip]
  have h₀ := and_eigen false a b
  have h₁ := and_eigen true a b
  change andAmplitude true a b = _ at h₀
  change andAmplitude false a b = _ at h₁
  conv_lhs =>
    rw [h₁]
    arg 2
    arg 2
    rw [h₀]
  simp only [Bool.not_true, Bool.not_false]
  ring


/-! ## Preparation of the node's repetition state -/

def barePort (ψ : Ket L) (φ : Ket R) (r : Bool) : Ket (Port L R) :=
  tensor (fun x => bitBasis r (x ())) (tensor ψ φ)

def bareBranch (ψ : Ket L) (φ : Ket R) (r : Bool) : Ket (Wire L R) :=
  tensor (fun z => bitBasis r (z ()))
    (product (fun _ => Port L R) (fun _ => barePort ψ φ r) queries)

def anchorBit : Wire L R → Bool
  | .inl _ => false
  | .inr w => rootMask (.inr w)

def repeatTargets [Fintype (Wire L R)] : Finset (Wire L R) :=
  Finset.univ.filter fun w => anchorBit w = true

omit [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R] in
theorem mem_repeatTargets [Fintype (Wire L R)] (w : Wire L R) :
    w ∈ repeatTargets ↔ anchorBit w = true := by
  unfold repeatTargets
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ w))

def repeatGate [Fintype (Wire L R)] : Gate (Wire L R) :=
  .fanout (.inl ()) repeatTargets (by
    intro h
    exact Bool.noConfusion ((mem_repeatTargets (.inl ())).mp h))

noncomputable def spreadHadamards : Program (Wire L R) :=
  parallel ([] : Program Unit)
    (runTogether (fun _ => Port L R) (fun _ => serial [had]) queries)

noncomputable def prepare [Fintype (Wire L R)] : Program (Wire L R) :=
  serial [.H (.inl ()), repeatGate] ++ spreadHadamards

omit [Fintype L] [Fintype R] in
theorem prepare_depth [Fintype (Wire L R)] : depth (prepare : Program (Wire L R)) ≤ 3 := by
  have tail : depth (spreadHadamards : Program (Wire L R)) ≤ 1 := by
    rw [spreadHadamards, parallel_depth]
    apply max_le (by decide)
    exact runTogether_depth _ _ _ _ (fun _ _ => Nat.le_refl _)
  unfold prepare
  change (serial [.H (.inl ()), repeatGate] ++ spreadHadamards : Program (Wire L R)).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add_left tail 2

omit [Fintype L] [Fintype R] in
private theorem read_bare (ψ : Ket L) (φ : Ket R) (r : Bool) :
    had.act (barePort ψ φ r) = localLoaded ψ φ r := by
  simpa [barePort, localRead, mask] using unReadPort (⟨false, false, false, false⟩ : Query) ψ φ r false false

omit [Fintype L] [Fintype R] in
private theorem hadamards_bare (ψ : Ket L) (φ : Ket R) (r : Bool) :
    run spreadHadamards (bareBranch ψ φ r) = loadedBranch ψ φ r := by
  rw [spreadHadamards, bareBranch, parallel_run, run_nil, runTogether_exact]
  simp only [run_serial, sweep_cons, sweep_nil, read_bare, loadedBranch]

omit [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R] in
private theorem repeatProduct (ψ : Ket L) (φ : Ket R) (r : Bool) (is : List Query)
    (x : Bundle (fun _ : Query => Port L R) is → Bool) :
    product (fun _ => Port L R) (fun _ => barePort ψ φ false) is
      (complement (fun w => match (index (fun _ : Query => Port L R) is w).2 with
        | .inl _ => r
        | .inr _ => false) x) =
      product (fun _ => Port L R) (fun _ => barePort ψ φ r) is x := by
  induction is with
  | nil => rfl
  | cons q is ih =>
    let z : Port L R ⊕ Bundle (fun _ : Query => Port L R) is → Bool := x
    have left : barePort ψ φ false
        (fun w => xor (z (.inl w)) (match w with | .inl _ => r | .inr _ => false)) =
        barePort ψ φ r (z ∘ Sum.inl) := by
      have delta (v : Bool) : bitBasis false (xor v r) = bitBasis r v := by
        cases v <;> cases r <;> rfl
      simp only [barePort, tensor, Function.comp_def, Bool.xor_false, delta]
    exact congrArg₂ (· * ·) left (ih (z ∘ Sum.inr))

def spreadBranch (ψ : Ket L) (φ : Ket R) (r : Bool) : Ket (Wire L R) :=
  tensor (fun z => bitBasis r (z ()))
    (product (fun _ => Port L R) (fun _ => barePort ψ φ false) queries)

omit [Fintype L] [Fintype R] in
theorem spreadAnchor [Fintype (Wire L R)] (ψ : Ket L) (φ : Ket R) (r : Bool) :
    (repeatGate (L := L) (R := R)).act (spreadBranch ψ φ r) = bareBranch ψ φ r := by
  funext x
  let y := flipTargets (.inl ()) (repeatTargets (L := L) (R := R)) x
  change bitBasis r (y (.inl ())) * product (fun _ => Port L R) (fun _ => barePort ψ φ false)
    queries (y ∘ Sum.inr) = bitBasis r (x (.inl ())) *
      product (fun _ => Port L R) (fun _ => barePort ψ φ r) queries (x ∘ Sum.inr)
  have anchor : y (.inl ()) = x (.inl ()) := by
    simp only [y, flipTargets, mem_repeatTargets, anchorBit, Bool.false_eq_true, ite_false]
  rw [anchor]
  by_cases h : x (.inl ()) = r
  · congr 1
    have right : y ∘ Sum.inr =
        complement (fun w => match (index (fun _ : Query => Port L R) queries w).2 with
          | .inl _ => r
          | .inr _ => false) (x ∘ Sum.inr) := by
      funext w
      simp only [y, flipTargets, mem_repeatTargets, anchorBit, rootMask, complement, Function.comp_apply, h]
      cases (index (fun _ : Query => Port L R) queries w).2 <;> simp
    rw [right, repeatProduct]
  · simp [bitBasis, h]

omit [Fintype L] [Fintype R] in
theorem hadAnchor (ψ : Ket L) (φ : Ket R) :
    (Gate.H (.inl ()) : Gate (Wire L R)).act (bareBranch ψ φ false) =
      Slots.scale • (spreadBranch ψ φ false + spreadBranch ψ φ true) := by
  funext x
  let rest := product (fun _ => Port L R) (fun _ => barePort ψ φ false) queries (x ∘ Sum.inr)
  have update (b : Bool) :
      (Function.update x (.inl ()) b) ∘ Sum.inr = x ∘ Sum.inr := by
    funext w
    simp
  have step (b : Bool) : bareBranch ψ φ false (Function.update x (.inl ()) b) =
      bitBasis false b * rest := by
    simp only [bareBranch, tensor, Function.comp_apply, Function.update_self, update, rest]
  change Slots.H (fun b => bareBranch ψ φ false (Function.update x (.inl ()) b)) (x (.inl ())) =
    Slots.scale * (bitBasis false (x (.inl ())) * rest + bitBasis true (x (.inl ())) * rest)
  simp only [step]
  have law (v : Bool) : Slots.H (fun b => bitBasis false b * rest) v =
      Slots.scale * (bitBasis false v * rest + bitBasis true v * rest) := by
    cases v <;> simp [Slots.H, bitBasis]
  exact law (x (.inl ()))

omit [Fintype L] [Fintype R] in
/-- Three initial layers create the common Fourier repetition bit. Child
amplitudes can be arbitrary at setup and are preserved on every branch. -/
theorem prepare_exact [Fintype (Wire L R)] (ψ : Ket L) (φ : Ket R) :
    run prepare (bareBranch ψ φ false) = loaded ψ φ := by
  rw [prepare, run_append, run_serial, sweep_cons, sweep_cons, sweep_nil, hadAnchor]
  change run spreadHadamards (repeatGate.linear
    (Slots.scale • (spreadBranch ψ φ false + spreadBranch ψ φ true))) = _
  rw [map_smul, map_add]
  change run spreadHadamards (Slots.scale •
    (repeatGate.act (spreadBranch ψ φ false) + repeatGate.act (spreadBranch ψ φ true))) = _
  rw [spreadAnchor, spreadAnchor, ← linearRun_apply, map_smul, map_add,
    linearRun_apply, linearRun_apply, hadamards_bare, hadamards_bare]
  rfl


/-! ## Reading an eigenvalue into a phase pointer or a write target -/

def readQuery : Query := ⟨true, false, true, false⟩

/-- A Hadamard-basis target reads the selected eigenvalue in two clocks. -/
def writePointer (use : L → Bool) : Program (Port L R) :=
  serial [fan use (fun _ => false) readQuery, had]

theorem writePointer_depth (use : L → Bool) :
    depth (writePointer (R := R) use) = 2 := rfl

theorem writePointer_exact (use : L → Bool) (ψ : Ket L) (φ : Ket R) (r a : Bool)
    (ha : Carries use ψ a) :
    run (writePointer use) (localLoaded ψ φ r) = barePort ψ φ (xor r a) := by
  have none : Carries (fun _ : R => false) φ false := by
    intro x
    have e : complement (fun _ => false) x = x := funext fun _ => Bool.xor_false _
    rw [e]
    simp [Slots.phase]
  rw [writePointer, run_serial, sweep_cons, sweep_cons, sweep_nil,
    queryPorts use (fun _ => false) readQuery ψ φ a false r ha none, readPort]
  simp [localRead, barePort, mask, readQuery]

/-- Query an AND root into a plus pointer, apply a positive T and restore
the pointer. The signed phase remains on the eigenstate. -/
def phasePointer (use : L → Bool) : Program (Port L R) :=
  forwardPort use (fun _ => false) readQuery ++ serial [had, fan use (fun _ => false) readQuery]

theorem phasePointer_depth (use : L → Bool) :
    depth (phasePointer (R := R) use) = 5 := rfl

theorem phasePointer_exact (use : L → Bool) (ψ : Ket L) (φ : Ket R) (a : Bool)
    (ha : Carries use ψ a) :
    run (phasePointer use) (localLoaded ψ φ false) =
      eighthRoot ^ a.toNat • localLoaded ψ φ false := by
  have none : Carries (fun _ : R => false) φ false := by
    intro x
    have e : complement (fun _ => false) x = x := funext fun _ => Bool.xor_false _
    rw [e]
    simp [Slots.phase]
  rw [phasePointer, run_append, forwardPort_exact use (fun _ => false) readQuery ψ φ false a false ha none,
    ← linearRun_apply, map_smul, linearRun_apply, run_serial, sweep_cons, sweep_cons, sweep_nil,
    unReadPort, ← queryPorts use (fun _ => false) readQuery ψ φ a false false ha none, fan, fanout_self_inverse]
  simp [readQuery, tPower, mask]

theorem carries_tensor {A B : Type} (p : A → Bool) (q : B → Bool) (ψ : Ket A) (φ : Ket B)
    (a b : Bool) (ha : Carries p ψ a) (hb : Carries q φ b) :
    Carries (Sum.elim p q) (tensor ψ φ) (xor a b) := by
  intro x
  change ψ (complement p (x ∘ Sum.inl)) * φ (complement q (x ∘ Sum.inr)) =
    Slots.phase (xor a b) * (ψ (x ∘ Sum.inl) * φ (x ∘ Sum.inr))
  rw [ha, hb]
  cases a <;> cases b <;> simp [Slots.phase]

/-! ## Recursive evaluation on privately loaded trees -/

omit [Fintype L] [Fintype R] in
noncomputable def onChildren (p : Program L) (q : Program R) : Program (Wire L R) :=
  parallel ([] : Program Unit) (runTogether (fun _ => Port L R)
    (fun _ => parallel ([] : Program Unit) (parallel p q)) queries)

omit [Fintype L] [Fintype R] in
theorem onChildren_depth (p : Program L) (q : Program R) :
    depth (onChildren p q) ≤ max (depth p) (depth q) := by
  rw [onChildren, parallel_depth]
  apply max_le (Nat.zero_le _)
  apply runTogether_depth
  intro _ _
  rw [parallel_depth, parallel_depth]
  simp [depth]

omit [Fintype L] [Fintype R] in
private theorem onChildren_branch (p : Program L) (q : Program R) (ψ : Ket L)
    (φ : Ket R) (r : Bool) :
    run (onChildren p q) (loadedBranch ψ φ r) =
      loadedBranch (run p ψ) (run q φ) r := by
  rw [onChildren, loadedBranch, parallel_run, run_nil, runTogether_exact]
  simp only [localLoaded, parallel_run, run_nil, loadedBranch]

omit [Fintype L] [Fintype R] in
theorem onChildren_exact (p : Program L) (q : Program R) (ψ : Ket L) (φ : Ket R) :
    run (onChildren p q) (loaded ψ φ) = loaded (run p ψ) (run q φ) := by
  rw [loaded, ← linearRun_apply, map_smul, map_add, linearRun_apply, linearRun_apply,
    onChildren_branch, onChildren_branch]
  rfl

namespace Tree

variable {α : Type}

def Wires : AndTree α → Type
  | .leaf _ => Unit
  | .node l r => Wire (Wires l) (Wires r)

instance wireEq : (t : AndTree α) → DecidableEq (Wires t)
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node l r => by
    letI := wireEq l
    letI := wireEq r
    exact inferInstanceAs (DecidableEq (Wire (Wires l) (Wires r)))

/-- Each tree node contains a fixed number of mutually disjoint copies of
its two subtrees. A type-level bundle records their wire addresses. -/
instance queryFinite (W : Type) [Fintype W] : (is : List Query) →
    Fintype (Bundle (fun _ => W) is)
  | [] => inferInstanceAs (Fintype Empty)
  | _ :: is => by
    letI := queryFinite W is
    exact inferInstanceAs (Fintype (W ⊕ Bundle (fun _ => W) is))

instance wireFinite : (t : AndTree α) → Fintype (Wires t)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node l r => by
    letI := wireFinite l
    letI := wireFinite r
    exact inferInstanceAs (Fintype (Wire (Wires l) (Wires r)))

def maskOn : (t : AndTree α) → Wires t → Bool
  | .leaf _, _ => true
  | .node _ _, w => rootMask w

noncomputable def furnished (x : α → Bool) : (t : AndTree α) → Ket (Wires t)
  | .leaf a => fun w => bitFourier (x a) (w ())
  | .node l r => loaded (furnished x l) (furnished x r)

noncomputable def evaluated (x : α → Bool) : (t : AndTree α) → Ket (Wires t)
  | .leaf a => fun w => bitFourier (x a) (w ())
  | .node l r => read (evaluated x l) (evaluated x r) (l.all x) (r.all x)

theorem evaluated_carries (x : α → Bool) (t : AndTree α) :
    Carries (maskOn t) (evaluated x t) (t.all x) := by
  cases t with
  | leaf a =>
    intro y
    change bitFourier (x a) (!y ()) = Slots.phase (x a) * bitFourier (x a) (y ())
    cases x a <;> cases y () <;> simp [bitFourier_value, Slots.phase]
  | node l r => exact read_carries _ _ _ _

noncomputable def compute : (t : AndTree α) → Program (Wires t)
  | .leaf _ => []
  | .node l r => onChildren (compute l) (compute r) ++ forward (maskOn l) (maskOn r)

noncomputable def uncompute : (t : AndTree α) → Program (Wires t)
  | .leaf _ => []
  | .node l r => backward (maskOn l) (maskOn r) ++ onChildren (uncompute l) (uncompute r)

/-- Evaluate all nodes of a level in parallel, keeping the descendant
amplitudes in their eigenstates. -/
theorem compute_exact (x : α → Bool) (t : AndTree α) :
    run (compute t) (furnished x t) = evaluated x t := by
  induction t with
  | leaf _ => rfl
  | node l r hl hr =>
    change run (onChildren (compute l) (compute r) ++ forward (maskOn l) (maskOn r))
      (loaded (furnished x l) (furnished x r)) =
        read (evaluated x l) (evaluated x r) (l.all x) (r.all x)
    rw [run_append, onChildren_exact, hl, hr]
    exact forward_exact _ _ _ _ _ _ (evaluated_carries x l) (evaluated_carries x r)

theorem uncompute_exact (x : α → Bool) (t : AndTree α) :
    run (uncompute t) (evaluated x t) = furnished x t := by
  induction t with
  | leaf _ => rfl
  | node l r hl hr =>
    change run (backward (maskOn l) (maskOn r) ++ onChildren (uncompute l) (uncompute r))
      (read (evaluated x l) (evaluated x r) (l.all x) (r.all x)) =
        loaded (furnished x l) (furnished x r)
    rw [run_append, backward_exact _ _ _ _ _ _ (evaluated_carries x l) (evaluated_carries x r),
      onChildren_exact, hl, hr]

theorem compute_depth (t : AndTree α) : depth (compute t) ≤ 3*t.height := by
  induction t with
  | leaf _ => exact Nat.zero_le _
  | node l r hl hr =>
    have sub := (onChildren_depth (compute l) (compute r)).trans ((max_le_max hl hr).trans
      (max_le (Nat.mul_le_mul_left 3 (Nat.le_max_left ..))
        (Nat.mul_le_mul_left 3 (Nat.le_max_right ..))))
    have top := forward_depth (maskOn l) (maskOn r)
    change ((onChildren (compute l) (compute r) ++ forward (maskOn l) (maskOn r))).length ≤
      3*(max l.height r.height+1)
    rw [List.length_append]
    exact (Nat.add_le_add sub top).trans_eq (by omega)

theorem uncompute_depth (t : AndTree α) : depth (uncompute t) ≤ 3*t.height := by
  induction t with
  | leaf _ => exact Nat.zero_le _
  | node l r hl hr =>
    have sub := (onChildren_depth (uncompute l) (uncompute r)).trans ((max_le_max hl hr).trans
      (max_le (Nat.mul_le_mul_left 3 (Nat.le_max_left ..))
        (Nat.mul_le_mul_left 3 (Nat.le_max_right ..))))
    have top := backward_depth (maskOn l) (maskOn r)
    change ((backward (maskOn l) (maskOn r) ++ onChildren (uncompute l) (uncompute r))).length ≤
      3*(max l.height r.height+1)
    rw [List.length_append]
    exact (Nat.add_le_add top sub).trans_eq (by omega)

/-- Up to twenty-eight literals need at most fifteen native clocks for
evaluation and fifteen more for erasing the tree. -/
theorem depth_ofList (a : α) (as : List α) (h : 1+as.length ≤ 28) :
    depth (compute (AndTree.ofList a as)) ≤ 15 ∧
      depth (uncompute (AndTree.ofList a as)) ≤ 15 := by
  have hs := AndTree.height_le _ (AndTree.balanced_ofList a as)
  rw [AndTree.size_ofList] at hs
  have hd : Nat.clog 2 (as.length+1) ≤ 5 := Nat.clog_le_of_le_pow (by omega)
  exact ⟨(compute_depth _).trans (by omega), (uncompute_depth _).trans (by omega)⟩

end Tree

end DepthReduction.Efficient.Factory.TemporaryAnd
