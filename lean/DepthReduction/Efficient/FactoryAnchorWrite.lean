module

public import DepthReduction.Efficient.FactoryFusedRowsAt
public import DepthReduction.Efficient.FactorySharedTail

/-! # 17-layer height-2 AnchorWrite engine

Generalizes `TemporaryAnd.phasePointer_exact` to arbitrary anchor bit `r : Bool`,
proves the biased mod-8 Walsh identity with identically zero constant offset for
all four bias combinations `(ba, bb)`, and builds a complete height-2 row factory
that writes conjunctions `(ba ⊕ a) ∧ (bb ⊕ b)` directly onto anchor wires in
`2 + 6 + 5 + 4 = 17` non-Clifford layers, with a 6-layer reflection exterior,
`ExitClocks`, and `EntranceClocks 17`.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.AnchorWrite

open Circuit NativeBank TemporaryAnd FamilyPreparation
open Pairing.PreparationUndo
open Schedule.LeafFusion (completeForest take_parallel take_together)
open Schedule.TreeClock (tick PhaseAt ClockAt wireLevel forestLevel dataLevel
  uncompute_clock_at forest_clock_at tick_reverse_take ExitClocks
  entrance_clocks_of_exit_clocks_reverse alignedForward alignedForward_run
  alignedForward_depth alignedForward_exit_clocks_reverse)
open Schedule.Rows (Polys power)
open Schedule.Rows.CodedPlacement.WithPhases.SharedTail (maskedPhase maskedPower)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-! ## 1. Generalizing `phasePointer_exact` to arbitrary `r : Bool` -/

/-- `phasePointer` acquires `eighthRoot ^ (xor r a).toNat` on any loaded state
carrying `a` with anchor bit `r`, preserving the loaded state. -/
theorem phasePointer_exact_at {L R : Type} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    (use : L → Bool) (ψ : Ket L) (φ : Ket R) (r a : Bool) (ha : Carries use ψ a) :
    run (phasePointer use) (localLoaded ψ φ r) =
      eighthRoot ^ (xor r a).toNat • localLoaded ψ φ r := by
  have none : Carries (fun _ : R => false) φ false := by
    intro x
    have e : complement (fun _ => false) x = x := funext fun _ => Bool.xor_false _
    rw [e]
    simp [Slots.phase]
  have hrev := reversePort_exact use (fun _ => false) readQuery ψ φ r a false ha none
  have hrevPhase : readQuery.reversePhase = false := rfl
  simp only [reversePort, hrevPhase, phaseClock, Bool.false_eq_true, ite_false, tPower,
    Bool.false_and, Bool.toNat_false, pow_zero, one_smul, List.singleton_append, run_cons,
    idle, sweep_nil] at hrev
  rw [phasePointer, run_append, forwardPort_exact use (fun _ => false) readQuery ψ φ r a false ha none,
    ← linearRun_apply, map_smul, linearRun_apply, hrev]
  simp [readQuery, tPower, mask]

/-! ## 2. Biased mod-8 Walsh identity -/

/-- Exact mod-8 phase power of the 4 anchor-coupled groups and 3 uncoupled
compensation groups for writing `(xor ba a) && (xor bb b)`. -/
def anchorPower (ba bb r a b : Bool) : ℕ :=
  r.toNat
    + (if ba then 1 else 7) * (xor r a).toNat
    + (if bb then 1 else 7) * (xor r b).toNat
    + (if xor ba bb then 7 else 1) * (xor r (xor a b)).toNat
    + (if ba then 7 else 1) * a.toNat
    + (if bb then 7 else 1) * b.toNat
    + (if xor ba bb then 1 else 7) * (xor a b).toNat

/-- In all four bias combinations `(ba, bb)`, the constant offset cancels mod 8
and the phase is `4` iff `(ba ⊕ a) ∧ (bb ⊕ b) ∧ r`. -/
theorem anchorPower_mod8 (ba bb r a b : Bool) :
    anchorPower ba bb r a b % 8 = if (xor ba a) && (xor bb b) && r then 4 else 0 := by
  decide +revert

theorem anchorPower_phase (ba bb r a b : Bool) :
    eighthRoot ^ anchorPower ba bb r a b = Slots.phase ((xor ba a) && (xor bb b) && r) := by
  rw [pow_eq_pow_mod _ root_eight, anchorPower_mod8]
  cases (xor ba a) && (xor bb b) && r <;> simp [Slots.phase, root_four]

/-! ## 3. Anchored conjunction rows and wire layout -/

/-- An anchored write row evaluates `(ba ⊕ value x treesA) ∧ (bb ⊕ value x treesB)`
directly onto its fresh anchor wire. -/
structure AnchorRow (X : Type) where
  biasA : Bool
  biasB : Bool
  treesA : Trees X
  treesB : Trees X

def AnchorRow.eval {X : Type} (row : AnchorRow X) (x : X → Bool) : Bool :=
  (xor row.biasA (value x row.treesA)) && (xor row.biasB (value x row.treesB))

def AnchorRow.coupled {X : Type} (row : AnchorRow X) : Polys X :=
  [[]] ++
  List.replicate (if row.biasA then 1 else 7) row.treesA ++
  List.replicate (if row.biasB then 1 else 7) row.treesB ++
  List.replicate (if xor row.biasA row.biasB then 7 else 1) (row.treesA ++ row.treesB)

def AnchorRow.uncoupled {X : Type} (row : AnchorRow X) : Polys X :=
  List.replicate (if row.biasA then 7 else 1) row.treesA ++
  List.replicate (if row.biasB then 7 else 1) row.treesB ++
  List.replicate (if xor row.biasA row.biasB then 1 else 7) (row.treesA ++ row.treesB)

theorem value_append {X : Type} (x : X → Bool) (ts us : Trees X) :
    value x (ts ++ us) = xor (value x ts) (value x us) := by
  induction ts with
  | nil => simp [value, Junction.parity]
  | cons t ts ih =>
    change xor (t.all x) (value x (ts ++ us)) = xor (xor (t.all x) (value x ts)) (value x us)
    rw [ih, Bool.xor_assoc]

theorem AnchorRow.coupled_height {X : Type} (row : AnchorRow X) (h : ℕ)
    (hA : ∀ t ∈ row.treesA, t.height ≤ h) (hB : ∀ t ∈ row.treesB, t.height ≤ h) :
    ∀ ts ∈ row.coupled, ∀ t ∈ ts, t.height ≤ h := by
  intro ts hts t ht
  unfold AnchorRow.coupled at hts
  rcases List.mem_append.mp hts with hts | hts
  · rcases List.mem_append.mp hts with hts | hts
    · rcases List.mem_append.mp hts with hts | hts
      · obtain rfl := List.mem_singleton.mp hts
        exact False.elim (List.not_mem_nil ht)
      · rw [List.eq_of_mem_replicate hts] at ht
        exact hA t ht
    · rw [List.eq_of_mem_replicate hts] at ht
      exact hB t ht
  · rw [List.eq_of_mem_replicate hts] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hA t ht
    · exact hB t ht

theorem AnchorRow.uncoupled_height {X : Type} (row : AnchorRow X) (h : ℕ)
    (hA : ∀ t ∈ row.treesA, t.height ≤ h) (hB : ∀ t ∈ row.treesB, t.height ≤ h) :
    ∀ ts ∈ row.uncoupled, ∀ t ∈ ts, t.height ≤ h := by
  intro ts hts t ht
  unfold AnchorRow.uncoupled at hts
  rcases List.mem_append.mp hts with hts | hts
  · rcases List.mem_append.mp hts with hts | hts
    · rw [List.eq_of_mem_replicate hts] at ht
      exact hA t ht
    · rw [List.eq_of_mem_replicate hts] at ht
      exact hB t ht
  · rw [List.eq_of_mem_replicate hts] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hA t ht
    · exact hB t ht

/-! ## 4. Coupled port bank: separating anchor+pointers from forests -/

abbrev PointerBank {X : Type} (cs : Polys X) := Bundle (fun _ : Trees X => Unit) cs
abbrev ForestBank {X : Type} (cs : Polys X) := Bundle Forest cs
abbrev AnchorCtrl {X : Type} (cs : Polys X) := Unit ⊕ PointerBank cs
abbrev CoupledWires {X : Type} (cs : Polys X) := Unit ⊕ WriteBank cs

instance pointerBankFinite {X : Type} : (cs : Polys X) → Fintype (PointerBank cs)
  | [] => inferInstanceAs (Fintype Empty)
  | _ :: cs => letI := pointerBankFinite cs; inferInstanceAs (Fintype (Unit ⊕ PointerBank cs))

instance forestBankFinite {X : Type} : (cs : Polys X) → Fintype (ForestBank cs)
  | [] => inferInstanceAs (Fintype Empty)
  | ts :: cs => letI := forestBankFinite cs; inferInstanceAs (Fintype (Forest ts ⊕ ForestBank cs))

/-- Reassemble separated pointers and forests into a standard `WriteBank`. -/
def joinWriteBank {X : Type} : (cs : Polys X) →
    (PointerBank cs ⊕ ForestBank cs) ≃ WriteBank cs
  | [] => Equiv.sumEmpty Empty Empty
  | ts :: cs =>
    (transposeSums Unit (PointerBank cs) (Forest ts) (ForestBank cs)).trans
      (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumEmpty (Forest ts) Empty).symm)
        (joinWriteBank cs))

/-- Reassemble `(anchor ⊕ pointers) ⊕ forests` into `anchor ⊕ WriteBank`. -/
def joinCoupled {X : Type} (cs : Polys X) :
    AnchorCtrl cs ⊕ ForestBank cs ≃ CoupledWires cs :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl Unit) (joinWriteBank cs))

private theorem joinWriteBank_state {X : Type} (v : Ket Unit) (f : (ts : Trees X) → Ket (Forest ts))
    (cs : Polys X) :
    relabel (joinWriteBank cs)
      (tensor (product (fun _ : Trees X => Unit) (fun _ => v) cs)
        (product Forest f cs)) =
      product WriteWire (fun ts => tensor v (tensor (f ts) emptyKet)) cs := by
  induction cs with
  | nil =>
    funext x
    simp [relabel, tensor, product]
  | cons ts cs ih =>
    funext x
    let y : WriteWire ts ⊕ WriteBank cs → Bool := x
    let s := y ∘ Sum.inr
    have ih' := congrFun ih s
    simp only [relabel, product, tensor, emptyKet, mul_one, Function.comp_def]
    change (v (fun i => y (.inl (.inl i))) *
        product (fun _ : Trees X => Unit) (fun _ => v) cs
          (fun i => s (joinWriteBank cs (.inl i)))) *
        (f ts (fun i => y (.inl (.inr (.inl i)))) *
          product Forest f cs (fun i => s (joinWriteBank cs (.inr i)))) =
      (v (fun i => y (.inl (.inl i))) * f ts (fun i => y (.inl (.inr (.inl i))))) *
        product WriteWire (fun ts => tensor v (tensor (f ts) emptyKet)) cs s
    change product (fun _ : Trees X => Unit) (fun _ => v) cs
          (fun i => s (joinWriteBank cs (.inl i))) *
        product Forest f cs (fun i => s (joinWriteBank cs (.inr i))) =
      product WriteWire (fun ts => tensor v (tensor (f ts) emptyKet)) cs s at ih'
    rw [← ih']
    ring

def anchorRepeatGate {X : Type} (cs : Polys X) : Gate (AnchorCtrl cs) :=
  .fanout (.inl ()) (Finset.univ.image Sum.inr) (by simp)

def pointerHadamards {X : Type} (cs : Polys X) : Program (AnchorCtrl cs) :=
  parallel ([] : Program Unit) (runTogether (fun _ : Trees X => Unit) (fun _ => serial [.H ()]) cs)

/-- Three-clock Clifford preparation of an anchor and its coupled pointers:
clock 1 `H` on anchor, clock 2 fanout anchor → pointers, clock 3 `H` on pointers. -/
def anchorPrep {X : Type} (cs : Polys X) : Program (AnchorCtrl cs) :=
  serial [.H (.inl ()), anchorRepeatGate cs] ++ pointerHadamards cs

theorem anchorPrep_depth {X : Type} (cs : Polys X) : depth (anchorPrep cs) ≤ 3 := by
  have ht : depth (pointerHadamards cs) ≤ 1 := by
    rw [pointerHadamards, parallel_depth]
    apply max_le (by decide)
    exact runTogether_depth _ _ _ _ (fun _ _ => Nat.le_refl _)
  unfold anchorPrep
  change (serial [.H (.inl ()), anchorRepeatGate cs] ++ pointerHadamards cs).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add_left ht 2

theorem anchorPrep_reflection {X : Type} (cs : Polys X) : reflectionProgram (anchorPrep cs) := by
  unfold anchorPrep
  apply reflection_append
  · apply reflection_serial
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> trivial
  · rw [pointerHadamards]
    apply reflection_parallel reflection_nil
    apply reflection_together
    intro _ _
    apply reflection_serial
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    trivial

private theorem pointer_had_exact {X : Type} (cs : Polys X) (r : Bool) :
    run (pointerHadamards cs)
      (tensor (leafBasis r) (product (fun _ : Trees X => Unit) (fun _ => leafBasis r) cs)) =
      tensor (leafBasis r)
        (product (fun _ : Trees X => Unit) (fun _ => fun z => bitFourier r (z ())) cs) := by
  have oneH : run (serial [Gate.H ()]) (leafBasis r) = fun z => bitFourier r (z ()) := by
    funext z
    rw [run_serial, sweep_cons, sweep_nil]
    change Slots.H (fun b => bitBasis r (Function.update z () b ())) (z ()) = _
    simp only [Function.update_self, bitFourier]
  rw [pointerHadamards, parallel_run, run_nil, runTogether_exact]
  simp only [oneH]

private theorem repeat_product_bits {X : Type} (r : Bool) (cs : Polys X) (x : PointerBank cs → Bool) :
    product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs (fun w => xor (x w) r) =
      product (fun _ : Trees X => Unit) (fun _ => leafBasis r) cs x := by
  induction cs with
  | nil => rfl
  | cons ts cs ih =>
    let y : Unit ⊕ PointerBank cs → Bool := x
    have delta (v : Bool) : bitBasis false (xor v r) = bitBasis r v := by
      cases v <;> cases r <;> rfl
    change bitBasis false (xor (y (.inl ())) r) *
        product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs
          (fun w => xor (y (.inr w)) r) =
      bitBasis r (y (.inl ())) *
        product (fun _ : Trees X => Unit) (fun _ => leafBasis r) cs (fun w => y (.inr w))
    rw [delta, ih (fun w => y (.inr w))]

private theorem anchor_repeat_exact {X : Type} (cs : Polys X) (r : Bool) :
    (anchorRepeatGate cs).act
      (tensor (leafBasis r) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs)) =
      tensor (leafBasis r) (product (fun _ : Trees X => Unit) (fun _ => leafBasis r) cs) := by
  funext x
  let y := flipTargets (.inl ()) (Finset.univ.image (Sum.inr : PointerBank cs → AnchorCtrl cs)) x
  change bitBasis r (y (.inl ())) *
      product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs (y ∘ Sum.inr) =
    bitBasis r (x (.inl ())) *
      product (fun _ : Trees X => Unit) (fun _ => leafBasis r) cs (x ∘ Sum.inr)
  have hy0 : y (.inl ()) = x (.inl ()) := by
    simp [y, flipTargets]
  rw [hy0]
  by_cases h : x (.inl ()) = r
  · congr 1
    have hyr : y ∘ Sum.inr = fun w => xor ((x ∘ Sum.inr) w) r := by
      funext w
      simp [y, flipTargets, h]
    rw [hyr, repeat_product_bits]
  · simp [bitBasis, h]

private theorem anchor_had_exact {X : Type} (cs : Polys X) (b : Bool) :
    (Gate.H (.inl ()) : Gate (AnchorCtrl cs)).act
      (tensor (leafBasis b) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs)) =
      Slots.scale •
        (tensor (leafBasis false) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs) +
          Slots.phase b •
            tensor (leafBasis true) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs)) := by
  funext x
  let rest := product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs (x ∘ Sum.inr)
  have step (z : Bool) :
      tensor (leafBasis b) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs)
        (Function.update x (.inl ()) z) = bitBasis b z * rest := by
    have upd : (Function.update x (.inl ()) z) ∘ Sum.inr = x ∘ Sum.inr := by
      funext w; simp
    simp only [tensor, leafBasis, Function.comp_apply, Function.update_self, upd, rest]
  change Slots.H (fun z => tensor (leafBasis b)
    (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs)
      (Function.update x (.inl ()) z)) (x (.inl ())) = _
  simp_rw [step]
  simp only [tensor, leafBasis, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply]
  change Slots.H (fun z => bitBasis b z * rest) (x (.inl ())) =
    Slots.scale * (bitBasis false (x (.inl ())) * rest +
      Slots.phase b * (bitBasis true (x (.inl ())) * rest))
  cases b <;> cases x (.inl ()) <;> simp [Slots.H, bitBasis, Slots.phase]

private theorem anchorPrep_take_two_exact {X : Type} (cs : Polys X) (b : Bool) :
    run ((anchorPrep cs).take 2)
      (tensor (leafBasis b) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs)) =
      Slots.scale •
        (tensor (leafBasis false) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs) +
          Slots.phase b •
            tensor (leafBasis true) (product (fun _ : Trees X => Unit) (fun _ => leafBasis true) cs)) := by
  have htake : (anchorPrep cs).take 2 = serial [.H (.inl ()), anchorRepeatGate cs] := rfl
  rw [htake, run_serial, sweep_cons, sweep_cons, sweep_nil, anchor_had_exact]
  change (anchorRepeatGate cs).linear (Slots.scale •
    (tensor (leafBasis false) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs) +
      Slots.phase b •
        tensor (leafBasis true) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs))) = _
  rw [map_smul, map_add, map_smul]
  exact congrArg (Slots.scale • ·)
    (congrArg₂ (· + ·) (anchor_repeat_exact cs false)
      (congrArg (Slots.phase b • ·) (anchor_repeat_exact cs true)))

theorem anchorPrep_exact {X : Type} (cs : Polys X) (b : Bool) :
    run (anchorPrep cs)
      (tensor (leafBasis b) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs)) =
      Slots.scale •
        (tensor (leafBasis false)
            (product (fun _ : Trees X => Unit) (fun _ => fun z => bitFourier false (z ())) cs) +
          Slots.phase b •
            tensor (leafBasis true)
              (product (fun _ : Trees X => Unit) (fun _ => fun z => bitFourier true (z ())) cs)) := by
  have hsplit : anchorPrep cs = (anchorPrep cs).take 2 ++ pointerHadamards cs := rfl
  rw [hsplit, run_append, anchorPrep_take_two_exact, ← linearRun_apply, map_smul, map_add,
    map_smul, linearRun_apply, linearRun_apply, pointer_had_exact, pointer_had_exact]

/-- Full setup of a coupled port bank (depth ≤ 3, pure reflection). -/
def coupledSetup {X : Type} (cs : Polys X) : Program (CoupledWires cs) :=
  (parallel (anchorPrep cs) (runTogether Forest forestSetup cs)).map
    (Layer.rename (joinCoupled cs).toEmbedding)

/-- Complete a coupled port bank after the first two setup clocks (depth ≤ 3 * h). -/
def coupledComplete {X : Type} (cs : Polys X) : Program (CoupledWires cs) :=
  (parallel (pointerHadamards cs) (runTogether Forest completeForest cs)).map
    (Layer.rename (joinCoupled cs).toEmbedding)

def coupledUp {X : Type} (cs : Polys X) : Program (CoupledWires cs) :=
  parallel ([] : Program Unit) (runTogether WriteWire (fun ts => withData (Schedule.compute ts)) cs)

def coupledCenter {X : Type} (cs : Polys X) : Program (CoupledWires cs) :=
  parallel ([] : Program Unit) (runTogether WriteWire (fun ts => phasePointer (forestMask ts)) cs)

def coupledDown {X : Type} (cs : Polys X) : Program (CoupledWires cs) :=
  parallel ([] : Program Unit) (runTogether WriteWire (fun ts => withData (Schedule.uncompute ts)) cs)

def coupledBareRaw {X : Type} (x : X → Bool) (cs : Polys X) (b : Bool) : Ket (CoupledWires cs) :=
  tensor (leafBasis b) (product WriteWire (fun ts => barePort (forestRaw x ts) emptyKet false) cs)

def coupledBranch {X : Type} (f : (ts : Trees X) → Ket (Forest ts)) (cs : Polys X) (r : Bool) :
    Ket (CoupledWires cs) :=
  tensor (leafBasis r) (product WriteWire (fun ts => localLoaded (f ts) emptyKet r) cs)

def coupledSuper {X : Type} (f : (ts : Trees X) → Ket (Forest ts)) (cs : Polys X) (b : Bool) :
    Ket (CoupledWires cs) :=
  Slots.scale • (coupledBranch f cs false + Slots.phase b • coupledBranch f cs true)

private theorem relabel_coupled_bare {X : Type} (x : X → Bool) (cs : Polys X) (b : Bool) :
    relabel (joinCoupled cs)
      (tensor (tensor (leafBasis b) (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs))
        (product Forest (forestRaw x) cs)) =
      coupledBareRaw x cs b := by
  funext w
  have h := congrFun (joinWriteBank_state (leafBasis false) (forestRaw x) cs) (w ∘ Sum.inr)
  trans bitBasis b (w (.inl ())) *
      relabel (joinWriteBank cs)
        (tensor (product (fun _ : Trees X => Unit) (fun _ => leafBasis false) cs)
          (product Forest (forestRaw x) cs)) (w ∘ Sum.inr)
  · exact mul_assoc _ _ _
  · exact congrArg (bitBasis b (w (.inl ())) * ·) h

private theorem relabel_coupled_branch {X : Type} (f : (ts : Trees X) → Ket (Forest ts))
    (cs : Polys X) (r : Bool) :
    relabel (joinCoupled cs)
      (tensor
        (tensor (leafBasis r)
          (product (fun _ : Trees X => Unit) (fun _ => fun z => bitFourier r (z ())) cs))
        (product Forest f cs)) =
      coupledBranch f cs r := by
  funext w
  have h := congrFun (joinWriteBank_state (fun z => bitFourier r (z ())) f cs) (w ∘ Sum.inr)
  trans bitBasis r (w (.inl ())) *
      relabel (joinWriteBank cs)
        (tensor (product (fun _ : Trees X => Unit) (fun _ => fun z => bitFourier r (z ())) cs)
          (product Forest f cs)) (w ∘ Sum.inr)
  · exact mul_assoc _ _ _
  · exact congrArg (bitBasis r (w (.inl ())) * ·) h

private theorem relabel_coupled_super {X : Type} (f : (ts : Trees X) → Ket (Forest ts))
    (cs : Polys X) (b : Bool) :
    relabel (joinCoupled cs)
      (tensor
        (Slots.scale •
          (tensor (leafBasis false)
              (product (fun _ : Trees X => Unit) (fun _ => fun z => bitFourier false (z ())) cs) +
            Slots.phase b •
              tensor (leafBasis true)
                (product (fun _ : Trees X => Unit) (fun _ => fun z => bitFourier true (z ())) cs)))
        (product Forest f cs)) =
      coupledSuper f cs b := by
  funext w
  have h0 := congrFun (relabel_coupled_branch f cs false) w
  have h1 := congrFun (relabel_coupled_branch f cs true) w
  simp only [coupledSuper, relabel, tensor, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 h1 ⊢
  rw [← h0, ← h1]
  ring

theorem coupledSetup_exact {X : Type} (x : X → Bool) (cs : Polys X) (b : Bool) :
    run (coupledSetup cs) (coupledBareRaw x cs b) = coupledSuper (forestInput x) cs b := by
  rw [coupledSetup, ← relabel_coupled_bare x cs b, rename_run, parallel_run, anchorPrep_exact,
    runTogether_exact]
  simp only [forest_setup_exact]
  exact relabel_coupled_super (forestInput x) cs b

theorem coupledSetup_reflection {X : Type} (cs : Polys X) :
    reflectionProgram (coupledSetup cs) :=
  reflection_rename _ (reflection_parallel (anchorPrep_reflection cs)
    (reflection_together _ _ _ fun ts _ => Rows.forestSetup_reflection ts))

theorem coupledSetup_depth {X : Type} (cs : Polys X) : depth (coupledSetup cs) ≤ 3 := by
  simp only [coupledSetup, depth, List.length_map]
  change depth (parallel _ _) ≤ 3
  rw [parallel_depth]
  exact max_le (anchorPrep_depth cs) (runTogether_depth _ _ _ _ fun ts _ => forest_setup_depth ts)

theorem coupledComplete_depth {X : Type} (cs : Polys X) (h : ℕ) (hh : 1 ≤ h)
    (ht : ∀ ts ∈ cs, ∀ t ∈ ts, t.height ≤ h) :
    depth (coupledComplete cs) ≤ 3 * h := by
  simp only [coupledComplete, depth, List.length_map]
  change depth (parallel _ _) ≤ 3 * h
  rw [parallel_depth]
  have hp : depth (pointerHadamards cs) ≤ 1 := by
    rw [pointerHadamards, parallel_depth]
    apply max_le (by decide)
    exact runTogether_depth _ _ _ _ fun _ _ => Nat.le_refl _
  refine max_le (hp.trans (by omega)) ?_
  apply runTogether_depth
  intro ts hts
  rw [completeForest]
  apply runTogether_depth
  intro t ht'
  exact (LeafFusion.complete_depth t).trans
    (max_le (by omega) (Nat.mul_le_mul_left 3 (ht ts hts t ht')))

theorem coupled_take_two_complete_exact {X : Type} (x : X → Bool) (cs : Polys X) :
    run ((coupledSetup cs).take 2 ++ coupledComplete cs) (coupledBareRaw x cs false) =
      coupledSuper (forestOutput x) cs false := by
  have hcomb : (coupledSetup cs).take 2 ++ coupledComplete cs =
      (parallel ((anchorPrep cs).take 2) ((runTogether Forest forestSetup cs).take 2) ++
        parallel (pointerHadamards cs) (runTogether Forest completeForest cs)).map
          (Layer.rename (joinCoupled cs).toEmbedding) := by
    simp only [coupledSetup, coupledComplete, ← List.map_take, take_parallel, List.map_append]
  have h_one (ts : Trees X) :
      run ((forestSetup ts).take 2 ++ completeForest ts) (forestRaw x ts) = forestOutput x ts := by
    rw [run_append, forestSetup, take_together, forestRaw, runTogether_exact, completeForest,
      runTogether_exact]
    simp only [LeafFusion.complete_exact, forestOutput]
  rw [hcomb, ← relabel_coupled_bare x cs false, rename_run, run_append, parallel_run, parallel_run,
    ← run_append (anchorPrep cs |>.take 2),
    show (anchorPrep cs).take 2 ++ pointerHadamards cs = anchorPrep cs from rfl,
    anchorPrep_exact, take_together, runTogether_exact, runTogether_exact]
  have hforests : product Forest
      (fun ts => run (completeForest ts) (run ((forestSetup ts).take 2) (forestRaw x ts))) cs =
      product Forest (forestOutput x) cs := by
    congr 1
    funext ts
    rw [← run_append, h_one ts]
  rw [hforests]
  exact relabel_coupled_super (forestOutput x) cs false

theorem coupledUp_exact {X : Type} (x : X → Bool) (cs : Polys X) (b : Bool) :
    run (coupledUp cs) (coupledSuper (forestInput x) cs b) =
      coupledSuper (forestOutput x) cs b := by
  have oneBranch (r : Bool) :
      run (coupledUp cs) (coupledBranch (forestInput x) cs r) =
        coupledBranch (forestOutput x) cs r := by
    rw [coupledUp, coupledBranch, parallel_run, run_nil, runTogether_exact]
    simp only [withData_loaded, compute_exact, coupledBranch]
  rw [coupledSuper, ← linearRun_apply, map_smul, map_add, map_smul, linearRun_apply,
    linearRun_apply, oneBranch, oneBranch, coupledSuper]

theorem coupledDown_exact {X : Type} (x : X → Bool) (cs : Polys X) (b : Bool) :
    run (coupledDown cs) (coupledSuper (forestOutput x) cs b) =
      coupledSuper (forestInput x) cs b := by
  have oneBranch (r : Bool) :
      run (coupledDown cs) (coupledBranch (forestOutput x) cs r) =
        coupledBranch (forestInput x) cs r := by
    rw [coupledDown, coupledBranch, parallel_run, run_nil, runTogether_exact]
    simp only [withData_loaded, uncompute_exact, coupledBranch]
  rw [coupledSuper, ← linearRun_apply, map_smul, map_add, map_smul, linearRun_apply,
    linearRun_apply, oneBranch, oneBranch, coupledSuper]

def coupledPower {X : Type} (x : X → Bool) (r : Bool) (cs : Polys X) : ℕ :=
  (cs.map fun ts => (xor r (value x ts)).toNat).sum

private theorem coupled_phase_product {X : Type} (x : X → Bool) (r : Bool) (cs : Polys X) :
    product WriteWire (fun ts => eighthRoot ^ (xor r (value x ts)).toNat •
        localLoaded (forestOutput x ts) emptyKet r) cs =
      eighthRoot ^ coupledPower x r cs •
        product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet r) cs := by
  induction cs with
  | nil => simp [coupledPower, product]
  | cons ts cs ih =>
    rw [product, ih, product]
    change tensor (eighthRoot ^ (xor r (value x ts)).toNat • _)
      (eighthRoot ^ coupledPower x r cs • _) =
      eighthRoot ^ ((xor r (value x ts)).toNat + coupledPower x r cs) • _
    rw [pow_add]
    funext y
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    ring

theorem coupledCenter_branch {X : Type} (x : X → Bool) (cs : Polys X) (r : Bool) :
    run (coupledCenter cs) (coupledBranch (forestOutput x) cs r) =
      eighthRoot ^ coupledPower x r cs • coupledBranch (forestOutput x) cs r := by
  rw [coupledCenter, coupledBranch, parallel_run, run_nil, runTogether_exact]
  simp only [phasePointer_exact_at _ _ _ _ _ (forest_carries x _), coupled_phase_product]
  funext y
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  ring

theorem coupledCenter_depth {X : Type} (cs : Polys X) : depth (coupledCenter cs) ≤ 5 := by
  rw [coupledCenter, parallel_depth]
  apply max_le (Nat.zero_le _)
  exact runTogether_depth _ _ _ _ fun ts _ => (phasePointer_depth _).le

theorem coupledDown_depth {X : Type} (cs : Polys X) (h : ℕ)
    (ht : ∀ ts ∈ cs, ∀ t ∈ ts, t.height ≤ h) :
    depth (coupledDown cs) ≤ 3 * h := by
  rw [coupledDown, parallel_depth]
  apply max_le (Nat.zero_le _)
  exact runTogether_depth _ _ _ _ fun ts hts => by
    rw [withData_depth]
    exact uncompute_depth ts (ht ts hts)

theorem coupledDown_tail {X : Type} (cs : Polys X) (h : ℕ)
    (ht : ∀ ts ∈ cs, ∀ t ∈ ts, t.height ≤ h) :
    reflectionProgram ((coupledDown cs).drop (3 * h - 2)) := by
  rw [coupledDown, drop_parallel, drop_together]
  simp only [List.drop_nil]
  apply reflection_parallel reflection_nil
  apply reflection_together
  intro ts hts
  rw [withData, drop_parallel, drop_parallel]
  simp only [List.drop_nil]
  apply reflection_parallel reflection_nil
  apply reflection_parallel _ reflection_nil
  rw [Schedule.uncompute, drop_together]
  exact reflection_together _ _ _ fun t ht' => TreeClock.uncompute_tail t h (ht ts hts t ht')

/-! ## 5. Single `AnchorRow` circuit and exact write theorem -/

abbrev AnchorWire {X : Type} (row : AnchorRow X) :=
  CoupledWires row.coupled ⊕ WriteBank row.uncoupled

def rowSetup {X : Type} (row : AnchorRow X) : Program (AnchorWire row) :=
  parallel (coupledSetup row.coupled)
    (runTogether WriteWire (fun ts => setupWithPointer (forestSetup ts)) row.uncoupled)

def rowComplete {X : Type} (row : AnchorRow X) : Program (AnchorWire row) :=
  parallel (coupledComplete row.coupled)
    (runTogether WriteWire (fun ts => withData (completeForest ts)) row.uncoupled)

def rowUp {X : Type} (row : AnchorRow X) : Program (AnchorWire row) :=
  parallel (coupledUp row.coupled)
    (runTogether WriteWire (fun ts => withData (Schedule.compute ts)) row.uncoupled)

def rowCenter {X : Type} (row : AnchorRow X) : Program (AnchorWire row) :=
  parallel (coupledCenter row.coupled)
    (runTogether WriteWire (fun ts => phasePointer (forestMask ts)) row.uncoupled)

def rowDown {X : Type} (row : AnchorRow X) : Program (AnchorWire row) :=
  parallel (coupledDown row.coupled)
    (runTogether WriteWire (fun ts => withData (Schedule.uncompute ts)) row.uncoupled)

def rowBareRaw {X : Type} (x : X → Bool) (row : AnchorRow X) (b : Bool) : Ket (AnchorWire row) :=
  tensor (coupledBareRaw x row.coupled b)
    (product WriteWire (fun ts => barePort (forestRaw x ts) emptyKet false) row.uncoupled)

def rowLoaded {X : Type} (x : X → Bool) (row : AnchorRow X) (b : Bool) : Ket (AnchorWire row) :=
  tensor (coupledSuper (forestInput x) row.coupled b)
    (product WriteWire (fun ts => localLoaded (forestInput x ts) emptyKet false) row.uncoupled)

def rowEval {X : Type} (x : X → Bool) (row : AnchorRow X) (b : Bool) : Ket (AnchorWire row) :=
  tensor (coupledSuper (forestOutput x) row.coupled b)
    (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) row.uncoupled)

private theorem power_append_c {X : Type} (x : X → Bool) (r : Bool) (cs ds : Polys X) :
    coupledPower x r (cs ++ ds) = coupledPower x r cs + coupledPower x r ds := by
  simp [coupledPower]

private theorem power_rep_c {X : Type} (x : X → Bool) (r : Bool) (n : ℕ) (ts : Trees X) :
    coupledPower x r (List.replicate n ts) = n * (xor r (value x ts)).toNat := by
  induction n with
  | zero => simp [coupledPower]
  | succ n ih =>
    change (xor r (value x ts)).toNat + coupledPower x r (List.replicate n ts) = _
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem power_append_u {X : Type} (x : X → Bool) (cs ds : Polys X) :
    Rows.power x (cs ++ ds) = Rows.power x cs + Rows.power x ds := by
  simp [Rows.power]

private theorem power_rep_u {X : Type} (x : X → Bool) (n : ℕ) (ts : Trees X) :
    Rows.power x (List.replicate n ts) = n * (value x ts).toNat := by
  induction n with
  | zero => simp [Rows.power]
  | succ n ih =>
    change (value x ts).toNat + Rows.power x (List.replicate n ts) = _
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem row_total_power {X : Type} (x : X → Bool) (row : AnchorRow X) (r : Bool) :
    coupledPower x r row.coupled + Rows.power x row.uncoupled =
      anchorPower row.biasA row.biasB r (value x row.treesA) (value x row.treesB) := by
  have hnil : coupledPower x r [[]] = r.toNat := by
    simp [coupledPower, value, Junction.parity]
  simp only [AnchorRow.coupled, AnchorRow.uncoupled, power_append_c, power_rep_c, power_append_u,
    power_rep_u, hnil, value_append, anchorPower]
  omega

private theorem uncoupled_center_exact {X : Type} (x : X → Bool) (us : Polys X) :
    run (runTogether WriteWire (fun ts => phasePointer (forestMask ts)) us)
      (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) us) =
      eighthRoot ^ Rows.power x us •
        product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) us := by
  induction us with
  | nil => simp [runTogether, product, Rows.power]
  | cons ts us ih =>
    change run (parallel (phasePointer (forestMask ts))
        (runTogether WriteWire (fun ts => phasePointer (forestMask ts)) us))
        (tensor (localLoaded (forestOutput x ts) emptyKet false)
          (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) us)) =
      eighthRoot ^ ((value x ts).toNat + Rows.power x us) •
        tensor (localLoaded (forestOutput x ts) emptyKet false)
          (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) us)
    rw [parallel_run, phasePointer_exact _ _ _ _ (forest_carries x ts), ih, pow_add]
    funext y
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    ring

theorem rowCenter_exact {X : Type} (x : X → Bool) (row : AnchorRow X) :
    run (rowCenter row) (rowEval x row false) = rowEval x row (row.eval x) := by
  rw [rowCenter, rowEval, parallel_run, uncoupled_center_exact]
  have hleft : run (coupledCenter row.coupled) (coupledSuper (forestOutput x) row.coupled false) =
      Slots.scale •
        (eighthRoot ^ coupledPower x false row.coupled • coupledBranch (forestOutput x) row.coupled false +
          eighthRoot ^ coupledPower x true row.coupled • coupledBranch (forestOutput x) row.coupled true) := by
    rw [coupledSuper, ← linearRun_apply, map_smul, map_add, map_smul, linearRun_apply,
      linearRun_apply, coupledCenter_branch, coupledCenter_branch]
    simp [Slots.phase]
  rw [hleft]
  have hf : eighthRoot ^ coupledPower x false row.coupled * eighthRoot ^ Rows.power x row.uncoupled = 1 := by
    rw [← pow_add, row_total_power, anchorPower_phase]
    simp [Slots.phase]
  have ht : eighthRoot ^ coupledPower x true row.coupled * eighthRoot ^ Rows.power x row.uncoupled =
      Slots.phase (row.eval x) := by
    rw [← pow_add, row_total_power, anchorPower_phase]
    simp [AnchorRow.eval]
  funext y
  simp only [rowEval, coupledSuper, tensor, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc
    (Slots.scale *
        (eighthRoot ^ coupledPower x false row.coupled *
            coupledBranch (forestOutput x) row.coupled false (y ∘ Sum.inl) +
          eighthRoot ^ coupledPower x true row.coupled *
            coupledBranch (forestOutput x) row.coupled true (y ∘ Sum.inl))) *
      (eighthRoot ^ Rows.power x row.uncoupled *
        product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) row.uncoupled
          (y ∘ Sum.inr))
      = Slots.scale *
          ((eighthRoot ^ coupledPower x false row.coupled * eighthRoot ^ Rows.power x row.uncoupled) *
              coupledBranch (forestOutput x) row.coupled false (y ∘ Sum.inl) +
            (eighthRoot ^ coupledPower x true row.coupled * eighthRoot ^ Rows.power x row.uncoupled) *
              coupledBranch (forestOutput x) row.coupled true (y ∘ Sum.inl)) *
          product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) row.uncoupled
            (y ∘ Sum.inr) := by ring
    _ = _ := by rw [hf, ht, one_mul]

theorem rowSetup_exact {X : Type} (x : X → Bool) (row : AnchorRow X) (b : Bool) :
    run (rowSetup row) (rowBareRaw x row b) = rowLoaded x row b := by
  rw [rowSetup, rowBareRaw, parallel_run, coupledSetup_exact, runTogether_exact]
  simp only [setup_with_pointer_exact, forest_setup_exact, rowLoaded]

theorem rowSetup_reflection {X : Type} (row : AnchorRow X) : reflectionProgram (rowSetup row) := by
  apply reflection_parallel (coupledSetup_reflection row.coupled)
  apply reflection_together
  intro ts _
  unfold setupWithPointer
  apply reflection_parallel
  · apply reflection_serial
    intro g hg; obtain rfl := List.mem_singleton.mp hg; trivial
  · exact reflection_parallel (Rows.forestSetup_reflection ts) reflection_nil

theorem rowUnsetup_exact {X : Type} (x : X → Bool) (row : AnchorRow X) (b : Bool) :
    run (reverse (rowSetup row)) (rowLoaded x row b) = rowBareRaw x row b := by
  rw [← rowSetup_exact x row b]
  exact reverse_undo _ (rowSetup_reflection row) _

theorem rowUp_exact {X : Type} (x : X → Bool) (row : AnchorRow X) (b : Bool) :
    run (rowUp row) (rowLoaded x row b) = rowEval x row b := by
  rw [rowUp, rowLoaded, parallel_run, coupledUp_exact, runTogether_exact]
  simp only [withData_loaded, compute_exact, rowEval]

theorem rowDown_exact {X : Type} (x : X → Bool) (row : AnchorRow X) (b : Bool) :
    run (rowDown row) (rowEval x row b) = rowLoaded x row b := by
  rw [rowDown, rowEval, parallel_run, coupledDown_exact, runTogether_exact]
  simp only [withData_loaded, uncompute_exact, rowLoaded]

private theorem uncoupled_take_two_complete_exact {X : Type} (x : X → Bool) (ts : Trees X) :
    run ((setupWithPointer (forestSetup ts)).take 2 ++ withData (completeForest ts))
      (barePort (forestRaw x ts) emptyKet false) =
      localLoaded (forestOutput x ts) emptyKet false := by
  rw [run_append, setupWithPointer, take_parallel, take_parallel]
  change run (withData (completeForest ts))
    (run (setupWithPointer ((forestSetup ts).take 2))
      (barePort (forestRaw x ts) emptyKet false)) = _
  rw [setup_with_pointer_exact, forestSetup, take_together, forestRaw, runTogether_exact,
    withData_loaded, completeForest, runTogether_exact]
  simp only [LeafFusion.complete_exact, forestOutput]

theorem row_take_two_complete_exact {X : Type} (x : X → Bool) (row : AnchorRow X) :
    run ((rowSetup row).take 2 ++ rowComplete row) (rowBareRaw x row false) =
      rowEval x row false := by
  rw [rowSetup, rowComplete, rowBareRaw, take_parallel, take_together, run_append, parallel_run,
    parallel_run, ← run_append (coupledSetup row.coupled |>.take 2),
    coupled_take_two_complete_exact, runTogether_exact, runTogether_exact]
  have hu : product WriteWire
      (fun ts => run (withData (completeForest ts))
        (run ((setupWithPointer (forestSetup ts)).take 2) (barePort (forestRaw x ts) emptyKet false)))
      row.uncoupled =
      product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) row.uncoupled := by
    congr 1
    funext ts
    rw [← run_append, uncoupled_take_two_complete_exact]
  rw [hu, rowEval]

theorem row_complete_run {X : Type} (x : X → Bool) (row : AnchorRow X) :
    run ((rowSetup row).take 2 ++ rowComplete row) (rowBareRaw x row false) =
      run (rowSetup row ++ rowUp row) (rowBareRaw x row false) := by
  rw [row_take_two_complete_exact, run_append, rowSetup_exact, rowUp_exact]

theorem rowSetup_depth {X : Type} (row : AnchorRow X) : depth (rowSetup row) ≤ 3 := by
  rw [rowSetup, parallel_depth]
  exact max_le (coupledSetup_depth row.coupled)
    (runTogether_depth _ _ _ _ fun ts _ => setup_with_pointer_depth _ (forest_setup_depth ts))

theorem rowComplete_depth {X : Type} (row : AnchorRow X) (h : ℕ) (hh : 1 ≤ h)
    (hA : ∀ t ∈ row.treesA, t.height ≤ h) (hB : ∀ t ∈ row.treesB, t.height ≤ h) :
    depth (rowComplete row) ≤ 3 * h := by
  rw [rowComplete, parallel_depth]
  refine max_le (coupledComplete_depth row.coupled h hh (row.coupled_height h hA hB)) ?_
  apply runTogether_depth
  intro ts hts
  rw [withData_depth, completeForest]
  apply runTogether_depth
  intro t ht
  exact (LeafFusion.complete_depth t).trans
    (max_le (by omega) (Nat.mul_le_mul_left 3 (row.uncoupled_height h hA hB ts hts t ht)))

theorem rowCenter_depth {X : Type} (row : AnchorRow X) : depth (rowCenter row) ≤ 5 := by
  rw [rowCenter, parallel_depth]
  exact max_le (coupledCenter_depth row.coupled)
    (runTogether_depth _ _ _ _ fun _ _ => (phasePointer_depth _).le)

theorem rowDown_depth {X : Type} (row : AnchorRow X) (h : ℕ)
    (hA : ∀ t ∈ row.treesA, t.height ≤ h) (hB : ∀ t ∈ row.treesB, t.height ≤ h) :
    depth (rowDown row) ≤ 3 * h := by
  rw [rowDown, parallel_depth]
  refine max_le (coupledDown_depth row.coupled h (row.coupled_height h hA hB)) ?_
  exact runTogether_depth _ _ _ _ fun ts hts => by
    rw [withData_depth]
    exact uncompute_depth ts (row.uncoupled_height h hA hB ts hts)

theorem rowDown_tail {X : Type} (row : AnchorRow X) (h : ℕ)
    (hA : ∀ t ∈ row.treesA, t.height ≤ h) (hB : ∀ t ∈ row.treesB, t.height ≤ h) :
    reflectionProgram ((rowDown row).drop (3 * h - 2)) := by
  rw [rowDown, drop_parallel, drop_together]
  apply reflection_parallel (coupledDown_tail row.coupled h (row.coupled_height h hA hB))
  apply reflection_together
  intro ts hts
  rw [withData, drop_parallel, drop_parallel]
  simp only [List.drop_nil]
  apply reflection_parallel reflection_nil
  apply reflection_parallel _ reflection_nil
  rw [Schedule.uncompute, drop_together]
  exact reflection_together _ _ _ fun t ht =>
    TreeClock.uncompute_tail t h (row.uncoupled_height h hA hB ts hts t ht)

/-! ## 6. Full AnchorWrite bank (phase rows + anchored write rows) -/

abbrev AnchorBank {X : Type} (as : List (AnchorRow X)) := Bundle AnchorWire as
abbrev BankWork {X : Type} (ps : Polys X) (as : List (AnchorRow X)) :=
  WriteBank ps ⊕ AnchorBank as

instance anchorBankFinite {X : Type} : (as : List (AnchorRow X)) → Fintype (AnchorBank as)
  | [] => inferInstanceAs (Fintype Empty)
  | r :: as => letI := anchorBankFinite as; inferInstanceAs (Fintype (AnchorWire r ⊕ AnchorBank as))

def writeBankOrigin {X : Type} (ws : Polys X) (w : WriteBank ws) : Option X :=
  let q := index WriteWire ws w
  match q.2 with
  | .inl _ => none
  | .inr (.inl f) => TreeSetup.origin (index Tree.Wires q.1 f).1 (index Tree.Wires q.1 f).2
  | .inr (.inr e) => nomatch e

def rowOrigin {X : Type} (row : AnchorRow X) : AnchorWire row → Option X
  | .inl (.inl _) => none
  | .inl (.inr w) => writeBankOrigin row.coupled w
  | .inr w => writeBankOrigin row.uncoupled w

def bankOrigin {X : Type} (ps : Polys X) (as : List (AnchorRow X)) :
    BankWork ps as → Option X
  | .inl w => writeBankOrigin ps w
  | .inr w => rowOrigin (index AnchorWire as w).1 (index AnchorWire as w).2

def bankSetup {X : Type} (ps : Polys X) (as : List (AnchorRow X)) : Program (BankWork ps as) :=
  parallel
    (runTogether WriteWire (fun ts => setupWithPointer (forestSetup ts)) ps)
    (runTogether AnchorWire rowSetup as)

def bankComplete {X : Type} (ps : Polys X) (as : List (AnchorRow X)) : Program (BankWork ps as) :=
  parallel
    (runTogether WriteWire (fun ts => withData (completeForest ts)) ps)
    (runTogether AnchorWire rowComplete as)

def bankUp {X : Type} (ps : Polys X) (as : List (AnchorRow X)) : Program (BankWork ps as) :=
  parallel
    (runTogether WriteWire (fun ts => withData (Schedule.compute ts)) ps)
    (runTogether AnchorWire rowUp as)

def maskedPhaseBank {X : Type} : (ps : Polys X) → List Bool → Program (WriteBank ps)
  | [], _ => []
  | ts :: ps, mask => parallel (maskedPhase (mask.headD true) ts) (maskedPhaseBank ps mask.tail)

def bankCenter {X : Type} (ps : Polys X) (as : List (AnchorRow X)) (mask : List Bool) :
    Program (BankWork ps as) :=
  parallel (maskedPhaseBank ps mask) (runTogether AnchorWire rowCenter as)

def bankDown {X : Type} (ps : Polys X) (as : List (AnchorRow X)) : Program (BankWork ps as) :=
  parallel
    (runTogether WriteWire (fun ts => withData (Schedule.uncompute ts)) ps)
    (runTogether AnchorWire rowDown as)

def bankUnsetup {X : Type} (ps : Polys X) (as : List (AnchorRow X)) : Program (BankWork ps as) :=
  reverse (bankSetup ps as)

theorem bankSetup_reflection {X : Type} (ps : Polys X) (as : List (AnchorRow X)) :
    reflectionProgram (bankSetup ps as) := by
  apply reflection_parallel
  · apply reflection_together
    intro ts _
    unfold setupWithPointer
    apply reflection_parallel
    · apply reflection_serial
      intro g hg; obtain rfl := List.mem_singleton.mp hg; trivial
    · exact reflection_parallel (Rows.forestSetup_reflection ts) reflection_nil
  · exact reflection_together _ _ _ fun r _ => rowSetup_reflection r

theorem bankSetup_depth {X : Type} (ps : Polys X) (as : List (AnchorRow X)) :
    depth (bankSetup ps as) ≤ 3 := by
  rw [bankSetup, parallel_depth]
  exact max_le
    (runTogether_depth _ _ _ _ fun ts _ => setup_with_pointer_depth _ (forest_setup_depth ts))
    (runTogether_depth _ _ _ _ fun r _ => rowSetup_depth r)

theorem bankComplete_depth {X : Type} (ps : Polys X) (as : List (AnchorRow X))
    (h : ℕ) (hh : 1 ≤ h)
    (hp : ∀ ts ∈ ps, ∀ t ∈ ts, t.height ≤ h)
    (ha : ∀ r ∈ as, (∀ t ∈ r.treesA, t.height ≤ h) ∧ (∀ t ∈ r.treesB, t.height ≤ h)) :
    depth (bankComplete ps as) ≤ 3 * h := by
  rw [bankComplete, parallel_depth]
  refine max_le ?_ ?_
  · apply runTogether_depth
    intro ts hts
    rw [withData_depth, completeForest]
    apply runTogether_depth
    intro t ht
    exact (LeafFusion.complete_depth t).trans
      (max_le (by omega) (Nat.mul_le_mul_left 3 (hp ts hts t ht)))
  · exact runTogether_depth _ _ _ _ fun r hr =>
      rowComplete_depth r h hh (ha r hr).1 (ha r hr).2

theorem bankCenter_depth {X : Type} (ps : Polys X) (as : List (AnchorRow X)) (mask : List Bool) :
    depth (bankCenter ps as mask) ≤ 5 := by
  rw [bankCenter, parallel_depth]
  refine max_le ?_ (runTogether_depth _ _ _ _ fun r _ => rowCenter_depth r)
  induction ps generalizing mask with
  | nil => exact Nat.zero_le _
  | cons ts ps ih =>
    change depth (parallel (maskedPhase (mask.headD true) ts) (maskedPhaseBank ps mask.tail)) ≤ 5
    rw [parallel_depth]
    exact max_le (Nat.le_refl 5) (ih _)

theorem bankDown_depth {X : Type} (ps : Polys X) (as : List (AnchorRow X)) (h : ℕ)
    (hp : ∀ ts ∈ ps, ∀ t ∈ ts, t.height ≤ h)
    (ha : ∀ r ∈ as, (∀ t ∈ r.treesA, t.height ≤ h) ∧ (∀ t ∈ r.treesB, t.height ≤ h)) :
    depth (bankDown ps as) ≤ 3 * h := by
  rw [bankDown, parallel_depth]
  refine max_le ?_ ?_
  · exact runTogether_depth _ _ _ _ fun ts hts => by
      rw [withData_depth]
      exact uncompute_depth ts (hp ts hts)
  · exact runTogether_depth _ _ _ _ fun r hr =>
      rowDown_depth r h (ha r hr).1 (ha r hr).2

theorem bankDown_tail {X : Type} (ps : Polys X) (as : List (AnchorRow X)) (h : ℕ)
    (hp : ∀ ts ∈ ps, ∀ t ∈ ts, t.height ≤ h)
    (ha : ∀ r ∈ as, (∀ t ∈ r.treesA, t.height ≤ h) ∧ (∀ t ∈ r.treesB, t.height ≤ h)) :
    reflectionProgram ((bankDown ps as).drop (3 * h - 2)) := by
  rw [bankDown, drop_parallel, drop_together, drop_together]
  apply reflection_parallel
  · apply reflection_together
    intro ts hts
    rw [withData, drop_parallel, drop_parallel]
    simp only [List.drop_nil]
    apply reflection_parallel reflection_nil
    apply reflection_parallel _ reflection_nil
    rw [Schedule.uncompute, drop_together]
    exact reflection_together _ _ _ fun t ht => TreeClock.uncompute_tail t h (hp ts hts t ht)
  · exact reflection_together _ _ _ fun r hr =>
      rowDown_tail r h (ha r hr).1 (ha r hr).2

/-! ## 7. Disjointness of `copyLiterals` on setup clocks 1 and 2 -/

private def supportsOnlyA {W : Type} [DecidableEq W] (P : W → Prop) (l : Layer W) : Prop :=
  ∀ g ∈ l.gates, ∀ w ∈ g.support, P w

private theorem supportsA_idle {W : Type} [DecidableEq W] (P : W → Prop) :
    supportsOnlyA P idle := by simp [supportsOnlyA, idle]

private theorem supportsA_rename {U V : Type} [DecidableEq U] [DecidableEq V]
    {P : U → Prop} {Q : V → Prop} {l : Layer U} (e : U ↪ V)
    (h : supportsOnlyA P l) (he : ∀ w, P w → Q (e w)) :
    supportsOnlyA Q (l.rename e) := by
  intro g hg v hv
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  rw [Gate.support_rename] at hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
  exact he w (h f hf w hw)

private theorem supportsA_parallel {U V : Type} [DecidableEq U] [DecidableEq V]
    {P : U → Prop} {Q : V → Prop} {l : Layer U} {r : Layer V}
    (hl : supportsOnlyA P l) (hr : supportsOnlyA Q r) :
    supportsOnlyA (Sum.elim P Q) (parallelLayer l r) := by
  intro g hg w hw
  rcases List.mem_append.mp hg with hg | hg
  · exact supportsA_rename Function.Embedding.inl hl (fun _ h => h) g hg w hw
  · exact supportsA_rename Function.Embedding.inr hr (fun _ h => h) g hg w hw

private theorem tickA_parallel {U V : Type} [DecidableEq U] [DecidableEq V]
    (p : Program U) (q : Program V) (i : ℕ) :
    tick (parallel p q) i = parallelLayer (tick p i) (tick q i) := by
  simp only [tick, drop_parallel]
  cases p.drop i <;> cases q.drop i <;> rfl

private theorem tickA_map {U V : Type} [DecidableEq U] [DecidableEq V]
    (p : Program U) (e : U ↪ V) (i : ℕ) :
    tick (p.map (Layer.rename e)) i = (tick p i).rename e := by
  simp only [tick, ← List.map_drop]
  cases p.drop i <;> rfl

private theorem supportsA_together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (P : (i : I) → W i → Prop) (p : (i : I) → Program (W i)) (is : List I) (j : ℕ)
    (h : ∀ i ∈ is, supportsOnlyA (P i) (tick (p i) j)) :
    supportsOnlyA (fun w => P (index W is w).1 (index W is w).2)
      (tick (runTogether W p is) j) := by
  induction is with
  | nil => simp [supportsOnlyA, runTogether, tick, idle]
  | cons i is ih =>
    change supportsOnlyA (fun w => P (index W (i :: is) w).1 (index W (i :: is) w).2)
      (tick (parallel (p i) (runTogether W p is)) j)
    have he : (fun w => P (index W (i :: is) w).1 (index W (i :: is) w).2) =
        Sum.elim (P i) (fun w => P (index W is w).1 (index W is w).2) := by
      funext w; cases w <;> rfl
    rw [he, tickA_parallel]
    exact supportsA_parallel (h i (by simp)) (ih fun k hk => h k (by simp [hk]))

private def childOrigA {X : Type} (l r : AndTree X) : Tree.Wires l ⊕ Tree.Wires r → Option X :=
  Sum.elim (TreeSetup.origin l) (TreeSetup.origin r)

private def rowOrigA {X : Type} (l r : AndTree X) (is : List Query)
    (w : Bundle (fun _ => Port (Tree.Wires l) (Tree.Wires r)) is) : Option X :=
  match (index (fun _ => Port (Tree.Wires l) (Tree.Wires r)) is w).2 with
  | .inl _ => none
  | .inr c => childOrigA l r c

private theorem join_rows_ctrlA {X : Type} (l r : AndTree X) (is : List Query) (w : Controls is) :
    rowOrigA l r is (joinRows _ _ is (.inl w)) = none := by
  induction is with
  | nil => exact nomatch w
  | cons _ is ih => cases w with | inl _ => rfl | inr q => exact ih q

private theorem join_rows_childA {X : Type} (l r : AndTree X) (is : List Query)
    (w : Children (Tree.Wires l) (Tree.Wires r) is) :
    rowOrigA l r is (joinRows _ _ is (.inr w)) =
      childOrigA l r (index (fun _ => Tree.Wires l ⊕ Tree.Wires r) is w).2 := by
  induction is with
  | nil => exact nomatch w
  | cons _ is ih => cases w with | inl _ => rfl | inr q => exact ih q

private theorem origin_node_inrA {X : Type} (l r : AndTree X)
    (w : Bundle (fun _ : Query => Port (Tree.Wires l) (Tree.Wires r)) queries) :
    TreeSetup.origin (.node l r) (.inr w) = rowOrigA l r queries w := by
  cases h : (index (fun _ : Query => Port (Tree.Wires l) (Tree.Wires r)) queries w).2 with
  | inl _ => simp [TreeSetup.origin, rowOrigA, h]
  | inr q => cases q <;> simp [TreeSetup.origin, rowOrigA, childOrigA, h]

private theorem tree_setup_tick_off {X : Type} (t : AndTree X) (j : ℕ) (hj : j ≤ 1) :
    supportsOnlyA (fun w => TreeSetup.origin t w = none) (tick (TreeSetup.setup t) j) := by
  induction t with
  | leaf _ =>
    interval_cases j <;> exact supportsA_idle _
  | node l r hl hr =>
    change supportsOnlyA _ (tick (setupNode (TreeSetup.setup l) (TreeSetup.setup r)) j)
    rw [setupNode, tickA_map, tickA_parallel]
    refine supportsA_rename (Q := fun w => TreeSetup.origin (.node l r) w = none)
      (P := Sum.elim (fun _ => True) (fun w =>
        childOrigA l r (index (fun _ => Tree.Wires l ⊕ Tree.Wires r) queries w).2 = none))
      (joinNode (Tree.Wires l) (Tree.Wires r)).toEmbedding ?_ ?_
    · apply supportsA_parallel
      · exact fun _ _ _ _ => trivial
      · apply supportsA_together (P := fun _ w => childOrigA l r w = none)
        intro _ _
        rw [tickA_parallel]
        have hs := supportsA_parallel hl hr
        intro g hg w hw
        have hh := hs g hg w hw
        cases w <;> exact hh
    · intro w hw
      cases w with
      | inl w =>
        cases w with
        | inl _ => rfl
        | inr q =>
          change TreeSetup.origin (.node l r) (.inr (joinRows _ _ queries (.inl q))) = none
          rw [origin_node_inrA]
          exact join_rows_ctrlA l r queries q
      | inr w =>
        change TreeSetup.origin (.node l r) (.inr (joinRows _ _ queries (.inr w))) = none
        rw [origin_node_inrA, join_rows_childA]
        exact hw

private theorem joinWriteBank_ptr {X : Type} (cs : Polys X) (w : PointerBank cs) :
    writeBankOrigin cs (joinWriteBank cs (.inl w)) = none := by
  induction cs with
  | nil => exact nomatch w
  | cons ts cs ih =>
    cases w with
    | inl _ => rfl
    | inr w => exact ih w

private theorem joinWriteBank_forest {X : Type} (cs : Polys X) (w : ForestBank cs) :
    writeBankOrigin cs (joinWriteBank cs (.inr w)) =
      let q := index Forest cs w
      TreeSetup.origin (index Tree.Wires q.1 q.2).1 (index Tree.Wires q.1 q.2).2 := by
  induction cs with
  | nil => exact nomatch w
  | cons ts cs ih =>
    cases w with
    | inl _ => rfl
    | inr w => exact ih w

private theorem writeBank_setup_tick_off {X : Type} (ws : Polys X) (j : ℕ) (hj : j ≤ 1) :
    supportsOnlyA (fun w => writeBankOrigin ws w = none)
      (tick (runTogether WriteWire (fun ts => setupWithPointer (forestSetup ts)) ws) j) := by
  let P : (ts : Trees X) → WriteWire ts → Prop := fun ts w =>
    match w with
    | .inl _ => True
    | .inr (.inl f) => TreeSetup.origin (index Tree.Wires ts f).1 (index Tree.Wires ts f).2 = none
    | .inr (.inr e) => nomatch e
  have h := supportsA_together WriteWire P
    (fun ts => setupWithPointer (forestSetup ts)) ws j (by
      intro ts _
      have hnil : tick ([] : Program Empty) j = idle := by cases j <;> rfl
      rw [setupWithPointer, tickA_parallel, tickA_parallel, hnil]
      have hf := supportsA_together Tree.Wires
        (fun t w => TreeSetup.origin t w = none) TreeSetup.setup ts j
        (fun t _ => tree_setup_tick_off t j hj)
      have htot := supportsA_parallel (P := fun _ : Unit => True)
        (l := tick (serial [Gate.H ()]) j) (fun _ _ _ _ => trivial)
        (supportsA_parallel hf (supportsA_idle (fun _ : Empty => True)))
      intro g hg w hw
      have hh := htot g hg w hw
      rcases w with _ | (f | e)
      · trivial
      · exact hh
      · exact nomatch e)
  intro g hg w hw
  have hh := h g hg w hw
  dsimp only [writeBankOrigin, P] at hh ⊢
  rcases he : (index WriteWire ws w).2 with _ | (f | e)
  · rfl
  · rw [he] at hh; exact hh
  · exact nomatch e

private theorem coupledSetup_tick_off {X : Type} (cs : Polys X) (j : ℕ) (hj : j ≤ 1) :
    supportsOnlyA (fun w : CoupledWires cs =>
        match w with | .inl _ => True | .inr u => writeBankOrigin cs u = none)
      (tick (coupledSetup cs) j) := by
  rw [coupledSetup, tickA_map, tickA_parallel]
  have hf := supportsA_together Forest
    (fun ts f => TreeSetup.origin (index Tree.Wires ts f).1 (index Tree.Wires ts f).2 = none)
    forestSetup cs j (fun ts _ =>
      supportsA_together Tree.Wires (fun t w => TreeSetup.origin t w = none) TreeSetup.setup ts j
        (fun t _ => tree_setup_tick_off t j hj))
  refine supportsA_rename (joinCoupled cs).toEmbedding
    (supportsA_parallel (fun _ _ _ _ => trivial) hf) ?_
  intro w hw
  rcases w with (_ | p) | f
  · trivial
  · exact joinWriteBank_ptr cs p
  · change writeBankOrigin cs (joinWriteBank cs (.inr f)) = none
    rw [joinWriteBank_forest]
    exact hw

private theorem bankSetup_tick_off {X : Type} (ps : Polys X) (as : List (AnchorRow X))
    (j : ℕ) (hj : j ≤ 1) :
    supportsOnlyA (fun w => bankOrigin ps as w = none) (tick (bankSetup ps as) j) := by
  rw [bankSetup, tickA_parallel]
  have hp := writeBank_setup_tick_off ps j hj
  have ha := supportsA_together AnchorWire (fun r w => rowOrigin r w = none) rowSetup as j (by
    intro r _
    rw [rowSetup, tickA_parallel]
    have hc := coupledSetup_tick_off r.coupled j hj
    have hu := writeBank_setup_tick_off r.uncoupled j hj
    have htot := supportsA_parallel hc hu
    intro g hg w hw
    have hh := htot g hg w hw
    rcases w with (_ | w) | w
    · rfl
    · exact hh
    · exact hh)
  have htot := supportsA_parallel hp ha
  intro g hg w hw
  have hh := htot g hg w hw
  cases w <;> exact hh

/-! ## 8. Complete 17-layer AnchorWrite engine (`Leading`, `Finish`, `Exact`, `ExitClocks`, `EntranceClocks`) -/

section Supplied

variable {X : Type} [Fintype X] [DecidableEq X]

def copyBankLiterals (ps : Polys X) (as : List (AnchorRow X)) :
    Layer (X ⊕ BankWork ps as) :=
  Scatter.layer (bankOrigin ps as)

private theorem copy_tick_disjoint (ps : Polys X) (as : List (AnchorRow X)) (j : ℕ) (hj : j ≤ 1) :
    ∀ f ∈ (copyBankLiterals ps as).gates,
      ∀ g ∈ (tick (parallel ([] : Program X) (bankSetup ps as)) j).gates,
        Disjoint f.support g.support := by
  have hsup := bankSetup_tick_off ps as j hj
  intro f hf g hg
  rw [tickA_parallel] at hg
  have hright : g ∈ (tick (bankSetup ps as) j).gates.map (Gate.rename Function.Embedding.inr) := by
    simpa [parallelLayer, tick, idle, Layer.rename] using hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hright
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  refine Finset.disjoint_left.mpr fun w hw hw' => ?_
  rw [Gate.support_rename] at hw'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw'
  have hsrc : bankOrigin ps as u = some a := (Scatter.covers (bankOrigin ps as) a (.inr u)).mp hw
  have hnone : bankOrigin ps as u = none := hsup g₀ hg₀ u hu
  rw [hsrc] at hnone
  cases hnone

theorem anchor_copy_first (ps : Polys X) (as : List (AnchorRow X)) :
    ∀ f ∈ (copyBankLiterals ps as).gates,
      ∀ g ∈ ((parallel ([] : Program X) (bankSetup ps as)).headD idle).gates,
        Disjoint f.support g.support :=
  copy_tick_disjoint ps as 0 (by decide)

theorem anchor_copy_second (ps : Polys X) (as : List (AnchorRow X)) :
    ∀ f ∈ (copyBankLiterals ps as).gates,
      ∀ g ∈ (SeedClock.second (parallel ([] : Program X) (bankSetup ps as))).gates,
        Disjoint f.support g.support :=
  copy_tick_disjoint ps as 1 (by decide)

def initBankWith (seed : Layer X) (ps : Polys X) (as : List (AnchorRow X)) :
    Program (X ⊕ BankWork ps as) :=
  let p := bankSetup ps as
  parallelLayer seed (p.headD idle) :: mergeHead (copyBankLiterals ps as)
    ((parallel [] p).drop 1) (anchor_copy_second ps as)

/-- Leaf-fused AnchorWrite prefix at downward cut `cut` (`cut = 4` gives depth `≤ 17` for height 2). -/
def anchorLeadingAt (cut : ℕ) (seed : Layer X) (ps : Polys X) (as : List (AnchorRow X))
    (mask : List Bool) : Program (X ⊕ BankWork ps as) :=
  (initBankWith seed ps as).take 2 ++
    parallel [] (bankComplete ps as ++ bankCenter ps as mask ++ (bankDown ps as).take cut)

/-- Pure-reflection exterior tail for the AnchorWrite factory (depth ≤ 6 for height 2). -/
def anchorFinishAt (cut : ℕ) (ps : Polys X) (as : List (AnchorRow X)) :
    Program (X ⊕ BankWork ps as) :=
  parallel [] ((bankDown ps as).drop cut) ++ parallel [] (bankUnsetup ps as) ++
    [copyBankLiterals ps as]

theorem anchor_leading_depth (h : ℕ) (hh : 1 ≤ h) (seed : Layer X)
    (ps : Polys X) (as : List (AnchorRow X)) (mask : List Bool)
    (hp : ∀ ts ∈ ps, ∀ t ∈ ts, t.height ≤ h)
    (ha : ∀ r ∈ as, (∀ t ∈ r.treesA, t.height ≤ h) ∧ (∀ t ∈ r.treesB, t.height ≤ h)) :
    depth (anchorLeadingAt (3 * h - 2) seed ps as mask) ≤ 6 * h + 5 := by
  have hc := bankComplete_depth ps as h hh hp ha
  have hm := bankCenter_depth ps as mask
  unfold anchorLeadingAt
  have d (p q : Program (X ⊕ BankWork ps as)) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  rw [d, parallel_depth]
  simp only [depth, List.length_take, List.length_append, List.length_nil, Nat.zero_max] at *
  omega

theorem anchor_leading_short_depth (h : ℕ) (hh : 1 ≤ h) (seed : Layer X)
    (ps : Polys X) (as : List (AnchorRow X)) (mask : List Bool)
    (hp : ∀ ts ∈ ps, ∀ t ∈ ts, t.height ≤ h)
    (ha : ∀ r ∈ as, (∀ t ∈ r.treesA, t.height ≤ h) ∧ (∀ t ∈ r.treesB, t.height ≤ h))
    (short : (bankDown ps as).length < 3 * h - 2) :
    depth (anchorLeadingAt (3 * h - 2) seed ps as mask) ≤ 6 * h + 4 := by
  have hc := bankComplete_depth ps as h hh hp ha
  have hm := bankCenter_depth ps as mask
  unfold anchorLeadingAt
  have d (p q : Program (X ⊕ BankWork ps as)) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  rw [d, parallel_depth]
  simp only [depth, List.length_take, List.length_append, List.length_nil, Nat.zero_max] at *
  omega

theorem anchor_finish_depth (h : ℕ) (hh : 1 ≤ h) (ps : Polys X) (as : List (AnchorRow X))
    (hp : ∀ ts ∈ ps, ∀ t ∈ ts, t.height ≤ h)
    (ha : ∀ r ∈ as, (∀ t ∈ r.treesA, t.height ≤ h) ∧ (∀ t ∈ r.treesB, t.height ≤ h)) :
    depth (anchorFinishAt (3 * h - 2) ps as) ≤ 6 := by
  have hd := bankDown_depth ps as h hp ha
  have hu : depth (bankUnsetup ps as) ≤ 3 := by
    rw [bankUnsetup, reverse_depth]
    exact bankSetup_depth ps as
  have d (p q : Program (X ⊕ BankWork ps as)) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  rw [anchorFinishAt, d, d, parallel_depth, parallel_depth]
  simp only [depth, List.length_drop, List.length_nil, Nat.zero_max, List.length_singleton] at *
  omega

private theorem reverse_reflection_a {W : Type} [DecidableEq W] {p : Program W}
    (hp : reflectionProgram p) : reflectionProgram (reverse p) := by
  intro l hl g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  exact hp q (List.mem_reverse.mp hq) g (List.mem_reverse.mp hg)

theorem anchor_finish_reflection (h : ℕ) (ps : Polys X) (as : List (AnchorRow X))
    (hp : ∀ ts ∈ ps, ∀ t ∈ ts, t.height ≤ h)
    (ha : ∀ r ∈ as, (∀ t ∈ r.treesA, t.height ≤ h) ∧ (∀ t ∈ r.treesB, t.height ≤ h)) :
    reflectionProgram (anchorFinishAt (3 * h - 2) ps as) := by
  unfold anchorFinishAt
  apply reflection_append
  · apply reflection_append
    · exact reflection_parallel reflection_nil (bankDown_tail ps as h hp ha)
    · exact reflection_parallel reflection_nil (reverse_reflection_a (bankSetup_reflection ps as))
  · exact reflection_scatter _

/-! ### Exact semantics of the AnchorWrite engine -/

def writeBankRawWord (x : X → Bool) (ws : Polys X) (w : WriteBank ws) : Bool :=
  ((writeBankOrigin ws w).map x).getD false

def rowRawWord (x : X → Bool) (row : AnchorRow X) (b : Bool) : AnchorWire row → Bool
  | .inl (.inl _) => b
  | .inl (.inr w) => writeBankRawWord x row.coupled w
  | .inr w => writeBankRawWord x row.uncoupled w

def anchorResultWord (x : X → Bool) (as : List (AnchorRow X)) (w : AnchorBank as) : Bool :=
  let q := index AnchorWire as w
  match q.2 with
  | .inl (.inl _) => q.1.eval x
  | .inl (.inr _) => false
  | .inr _ => false

omit [Fintype X] [DecidableEq X] in
private theorem bare_writeBank_basis (x : X → Bool) (ws : Polys X) :
    product WriteWire (fun ts => barePort (forestRaw x ts) emptyKet false) ws =
      basis (writeBankRawWord x ws) := by
  have one (ts : Trees X) : barePort (forestRaw x ts) emptyKet false =
      basis (Rows.rowWord x ts false) := by
    have b0 : (fun z : Unit → Bool => bitBasis false (z ())) = basis (fun _ => false) := by
      funext z; classical
      have key : z () = false ↔ z = fun _ => false :=
        ⟨fun h => funext fun ⟨⟩ => h, fun h => congrFun h ()⟩
      simp [bitBasis, basis, key]
    have e0 : emptyKet = basis (fun _ => false) := by
      funext z; classical
      have e : z = fun _ => false := funext fun i => nomatch i
      simp [emptyKet, basis, e]
    have f0 : forestRaw x ts = basis (fun w =>
        TreeSetup.assignment x (index Tree.Wires ts w).1 (index Tree.Wires ts w).2) := by
      rw [forestRaw, show TreeSetup.raw x = (fun t => basis (TreeSetup.assignment x t)) from
        funext (TreeSetup.raw_basis x)]
      exact product_basis Tree.Wires (fun w => TreeSetup.assignment x w.1 w.2) ts
    rw [barePort, b0, e0, f0, ← tensor_basis, ← tensor_basis]
    rfl
  simp only [one]
  rw [product_basis WriteWire (fun q => Rows.rowWord x q.1 false q.2) ws]
  congr 1
  funext w
  dsimp only [writeBankRawWord, writeBankOrigin, Function.comp_apply]
  rcases h : (index WriteWire ws w).2 with _ | (f | e)
  · simp [Rows.rowWord]
  · simp [Rows.rowWord, TreeSetup.assignment]
  · exact nomatch e

omit [Fintype X] [DecidableEq X] in
private theorem rowBareRaw_basis (x : X → Bool) (row : AnchorRow X) (b : Bool) :
    rowBareRaw x row b = basis (rowRawWord x row b) := by
  have lb : leafBasis b = basis (fun _ : Unit => b) := by
    funext z; classical
    have key : z () = b ↔ z = fun _ => b :=
      ⟨fun h => funext fun ⟨⟩ => h, fun h => congrFun h ()⟩
    simp [leafBasis, bitBasis, basis, key]
  rw [rowBareRaw, coupledBareRaw, lb, bare_writeBank_basis, bare_writeBank_basis,
    ← tensor_basis, ← tensor_basis]
  congr 1
  funext w
  rcases w with (_ | w) | w <;> rfl

omit [Fintype X] [DecidableEq X] in
private theorem bank_raw_basis (x : X → Bool) (ps : Polys X) (as : List (AnchorRow X)) :
    tensor (product WriteWire (fun ts => barePort (forestRaw x ts) emptyKet false) ps)
      (product AnchorWire (fun r => rowBareRaw x r false) as) =
      basis (fun w => ((bankOrigin ps as w).map x).getD false) := by
  rw [bare_writeBank_basis]
  simp only [rowBareRaw_basis]
  rw [product_basis AnchorWire (fun q => rowRawWord x q.1 false q.2) as, ← tensor_basis]
  congr 1
  funext w
  cases w with
  | inl w => rfl
  | inr w =>
    dsimp only [Sum.elim_inr, Function.comp_apply, bankOrigin]
    rcases h : (index AnchorWire as w).2 with (_ | u) | u
    · simp [rowRawWord, rowOrigin]
    · simp [rowRawWord, rowOrigin, writeBankRawWord]
    · simp [rowRawWord, rowOrigin, writeBankRawWord]

omit [Fintype X] [DecidableEq X] in
private theorem masked_phase_bank_exact (x : X → Bool) (ps : Polys X) (mask : List Bool) :
    run (maskedPhaseBank ps mask)
      (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) ps) =
      eighthRoot ^ maskedPower x ps mask •
        product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) ps := by
  induction ps generalizing mask with
  | nil => simp [maskedPhaseBank, maskedPower, product]
  | cons ts ps ih =>
    have h1 : run (maskedPhase (mask.headD true) ts)
        (localLoaded (forestOutput x ts) emptyKet false) =
        eighthRoot ^ (if mask.headD true then (value x ts).toNat else 0) •
          localLoaded (forestOutput x ts) emptyKet false := by
      cases mask.headD true
      · let p : Program (WriteWire ts) := serial [fan (forestMask ts) (fun _ => false) readQuery, had]
        have hp : reflectionProgram p := by
          apply reflection_serial
          intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> trivial
        have h : maskedPhase false ts = p ++ [idle] ++ reverse p := rfl
        rw [h, run_append, run_append, run_singleton,
          show (idle : Layer (WriteWire ts)).gates = [] from rfl, sweep_nil, reverse_undo p hp]
        simp
      · exact Rows.phase_exact x ts
    change run (parallel (maskedPhase (mask.headD true) ts) (maskedPhaseBank ps mask.tail))
        (tensor (localLoaded (forestOutput x ts) emptyKet false)
          (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) ps)) =
      eighthRoot ^ ((if mask.headD true then (value x ts).toNat else 0) +
          maskedPower x ps mask.tail) •
        tensor (localLoaded (forestOutput x ts) emptyKet false)
          (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) ps)
    rw [parallel_run, h1, ih, pow_add]
    funext y
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    ring

omit [Fintype X] [DecidableEq X] in
private theorem bank_program_exact (x : X → Bool) (ps : Polys X) (as : List (AnchorRow X))
    (mask : List Bool) :
    run (bankSetup ps as ++ bankUp ps as ++ bankCenter ps as mask ++ bankDown ps as ++
        bankUnsetup ps as)
      (basis fun w => ((bankOrigin ps as w).map x).getD false) =
      eighthRoot ^ maskedPower x ps mask •
        tensor (product WriteWire (fun ts => barePort (forestRaw x ts) emptyKet false) ps)
          (product AnchorWire (fun r => rowBareRaw x r (r.eval x)) as) := by
  rw [← bank_raw_basis, run_append, run_append, run_append, run_append]
  -- Setup
  rw [bankSetup, parallel_run, runTogether_exact, runTogether_exact]
  simp only [setup_with_pointer_exact, forest_setup_exact, rowSetup_exact]
  -- Up
  rw [bankUp, parallel_run, runTogether_exact, runTogether_exact]
  simp only [withData_loaded, compute_exact, rowUp_exact]
  -- Center
  rw [bankCenter, parallel_run, masked_phase_bank_exact, runTogether_exact]
  simp only [rowCenter_exact]
  have pull : tensor (eighthRoot ^ maskedPower x ps mask •
      product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) ps)
      (product AnchorWire (fun r => rowEval x r (r.eval x)) as) =
      eighthRoot ^ maskedPower x ps mask •
        tensor (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) ps)
          (product AnchorWire (fun r => rowEval x r (r.eval x)) as) := by
    funext y; simp only [tensor, Pi.smul_apply, smul_eq_mul]; ring
  rw [pull, ← run_append (bankDown ps as), ← linearRun_apply, map_smul, linearRun_apply, run_append]
  congr 1
  -- Down
  rw [bankDown, parallel_run, runTogether_exact, runTogether_exact]
  simp only [withData_loaded, uncompute_exact, rowDown_exact]
  -- Unsetup (= reverse bankSetup)
  have hsetup_out : run (bankSetup ps as)
      (tensor (product WriteWire (fun ts => barePort (forestRaw x ts) emptyKet false) ps)
        (product AnchorWire (fun r => rowBareRaw x r (r.eval x)) as)) =
      tensor (product WriteWire (fun ts => localLoaded (forestInput x ts) emptyKet false) ps)
        (product AnchorWire (fun r => rowLoaded x r (r.eval x)) as) := by
    rw [bankSetup, parallel_run, runTogether_exact, runTogether_exact]
    simp only [setup_with_pointer_exact, forest_setup_exact, rowSetup_exact]
  rw [← hsetup_out, bankUnsetup]
  exact reverse_undo _ (bankSetup_reflection ps as) _

omit [Fintype X] [DecidableEq X] in
private theorem bank_complete_run (x : X → Bool) (ps : Polys X) (as : List (AnchorRow X)) :
    run ((bankSetup ps as).take 2 ++ bankComplete ps as)
      (basis fun w => ((bankOrigin ps as w).map x).getD false) =
      run (bankSetup ps as ++ bankUp ps as)
        (basis fun w => ((bankOrigin ps as w).map x).getD false) := by
  rw [← bank_raw_basis, run_append, run_append, bankSetup, bankComplete, bankUp,
    take_parallel, take_together, take_together, parallel_run, parallel_run,
    parallel_run, parallel_run, runTogether_exact, runTogether_exact, runTogether_exact,
    runTogether_exact, runTogether_exact, runTogether_exact, runTogether_exact, runTogether_exact]
  congr 1
  · congr 1
    funext ts
    rw [← run_append, uncoupled_take_two_complete_exact, setup_with_pointer_exact,
      forest_setup_exact, withData_loaded, compute_exact]
  · congr 1
    funext r
    rw [← run_append, row_complete_run, run_append]

private theorem anchor_copy_exact (x : X → Bool) (ps : Polys X) (as : List (AnchorRow X)) :
    run [copyBankLiterals ps as] (basis (Sum.elim x (fun _ : BankWork ps as => false))) =
      tensor (basis x) (basis fun w => ((bankOrigin ps as w).map x).getD false) := by
  rw [run_singleton, copyBankLiterals, ← tensor_basis]
  funext y
  rw [Scatter.layer_act]
  have e := Scatter.copy_twice (bankOrigin ps as)
  have eqWord : Scatter.copyWord (bankOrigin ps as) (Sum.elim x (fun _ => false)) =
      Sum.elim x (fun w => ((bankOrigin ps as w).map x).getD false) := by
    funext w
    cases w with
    | inl i => rfl
    | inr w =>
      cases h : bankOrigin ps as w with
      | none => simp [Scatter.copyWord, h]
      | some a => simp [Scatter.copyWord, h]
  have iff_eq : Scatter.copyWord (bankOrigin ps as) y = Sum.elim x (fun _ => false) ↔
      y = Sum.elim x (fun w => ((bankOrigin ps as w).map x).getD false) :=
    ⟨fun h => by rw [← e y, h, eqWord], fun h => by rw [h, ← eqWord, e]⟩
  classical
  simp [basis, iff_eq]

private theorem anchor_uncopy_exact (x : X → Bool) (ps : Polys X) (as : List (AnchorRow X)) :
    run [copyBankLiterals ps as]
      (tensor (basis x)
        (tensor (product WriteWire (fun ts => barePort (forestRaw x ts) emptyKet false) ps)
          (product AnchorWire (fun r => rowBareRaw x r (r.eval x)) as))) =
      basis (Sum.elim x (Sum.elim (fun _ => false) (anchorResultWord x as))) := by
  rw [bare_writeBank_basis]
  simp only [rowBareRaw_basis]
  rw [product_basis AnchorWire (fun q => rowRawWord x q.1 (q.1.eval x) q.2) as,
    ← tensor_basis, ← tensor_basis, run_singleton, copyBankLiterals]
  funext y
  rw [Scatter.layer_act]
  have e := Scatter.copy_twice (bankOrigin ps as)
  have eqWord : Scatter.copyWord (bankOrigin ps as)
      (Sum.elim x (Sum.elim (writeBankRawWord x ps)
        ((fun q => rowRawWord x q.1 (q.1.eval x) q.2) ∘ index AnchorWire as))) =
      Sum.elim x (Sum.elim (fun _ => false) (anchorResultWord x as)) := by
    funext w
    cases w with
    | inl i => rfl
    | inr w =>
      cases w with
      | inl w =>
        simp only [Scatter.copyWord, Sum.elim_inr, bankOrigin]
        cases h : writeBankOrigin ps w <;> simp [writeBankRawWord, h]
      | inr w =>
        simp only [Scatter.copyWord, Sum.elim_inr, bankOrigin, Function.comp_apply]
        unfold anchorResultWord
        rcases h : (index AnchorWire as w).2 with (_ | u) | u
        · simp [rowRawWord, rowOrigin, h]
        · simp only [rowRawWord, rowOrigin, h]
          cases h2 : writeBankOrigin _ u <;> simp [writeBankRawWord, h2]
        · simp only [rowRawWord, rowOrigin, h]
          cases h2 : writeBankOrigin _ u <;> simp [writeBankRawWord, h2]
  have iff_eq : Scatter.copyWord (bankOrigin ps as) y =
      Sum.elim x (Sum.elim (writeBankRawWord x ps)
        ((fun q => rowRawWord x q.1 (q.1.eval x) q.2) ∘ index AnchorWire as)) ↔
      y = Sum.elim x (Sum.elim (fun _ => false) (anchorResultWord x as)) :=
    ⟨fun h => by rw [← e y, h, eqWord], fun h => by rw [h, ← eqWord, e]⟩
  classical
  simp [basis, iff_eq]

omit [Fintype X] in
private theorem anchor_init_run {W : Type} [DecidableEq W] (seed : Layer X) (p : Program W)
    (cp : Layer (X ⊕ W))
    (first : ∀ f ∈ cp.gates, ∀ g ∈ ((parallel ([] : Program X) p).headD idle).gates,
      Disjoint f.support g.support)
    (second : ∀ f ∈ cp.gates, ∀ g ∈ (SeedClock.second (parallel ([] : Program X) p)).gates,
      Disjoint f.support g.support)
    (cut : Bool) (ψ : Ket (X ⊕ W)) :
    let init := parallelLayer seed (p.headD idle) :: mergeHead cp ((parallel [] p).drop 1) second
    run (if cut then init.take 2 else init) ψ =
      run (parallel ([] : Program X) (if cut then p.take 2 else p))
        (run [cp] (run (parallel [seed] []) ψ)) := by
  let q := if cut then p.take 2 else p
  have firstQ : ∀ f ∈ cp.gates, ∀ g ∈ (parallel ([] : Program X) q).headD idle |>.gates,
      Disjoint f.support g.support := by
    have eq : (parallel ([] : Program X) q).headD idle =
        (parallel ([] : Program X) p).headD idle := by
      dsimp only [q]; cases cut <;> cases p <;> rfl
    rw [eq]; exact first
  have secondQ : ∀ f ∈ cp.gates, ∀ g ∈ (SeedClock.second (parallel ([] : Program X) q)).gates,
      Disjoint f.support g.support := by
    have eq : SeedClock.second (parallel ([] : Program X) q) =
        SeedClock.second (parallel ([] : Program X) p) := by
      dsimp only [q]; cases cut <;> rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
    rw [eq]; exact second
  have schedule :
      (let init := parallelLayer seed (p.headD idle) :: mergeHead cp ((parallel [] p).drop 1) second
       if cut then init.take 2 else init) =
        parallelLayer seed (q.headD idle) :: mergeHead cp ((parallel [] q).drop 1) secondQ := by
    dsimp only [q]
    revert firstQ secondQ first second
    cases cut <;> rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> intros <;> rfl
  change run (if cut then (_ :: mergeHead cp _ second).take 2
    else _ :: mergeHead cp _ second) ψ = _
  rw [schedule, SeedClock.copy_on_second_clock seed cp q firstQ secondQ, merge_head_run, run_cons,
    run_singleton]

/-- Exact action of the full AnchorWrite factory (`anchorLeadingAt cut ++ anchorFinishAt cut`):
applies `eighthRoot ^ maskedPower x ps mask` and writes each `r.eval x` cleanly onto
its anchor wire while returning every other work wire to `false`. -/
theorem anchor_factory_exact (cut : ℕ) (seed : Layer X) (ps : Polys X) (as : List (AnchorRow X))
    (mask : List Bool) (ψ : Ket (X ⊕ BankWork ps as)) (φ : Ket X)
    (h : run (parallel [seed] []) ψ = cleanInput φ) :
    run (anchorFinishAt cut ps as) (run (anchorLeadingAt cut seed ps as mask) ψ) =
      ∑ x : X → Bool, (φ x * eighthRoot ^ maskedPower x ps mask) •
        basis (Sum.elim x (Sum.elim (fun _ => false) (anchorResultWord x as))) := by
  classical
  have pad (a b : Program (BankWork ps as)) :
      parallel ([] : Program X) (a ++ b) = parallel [] a ++ parallel [] b := by
    simp [parallel]
  have start := anchor_init_run seed (bankSetup ps as) (copyBankLiterals ps as)
    (anchor_copy_first ps as) (anchor_copy_second ps as) true ψ
  change run ((initBankWith seed ps as).take 2) ψ = _ at start
  simp only [ite_true] at start
  rw [anchorLeadingAt, anchorFinishAt, run_append, run_append, run_append, start, h]
  have expand : cleanInput (A := BankWork ps as) φ =
      ∑ x : X → Bool, φ x • basis (Sum.elim x (fun _ => false)) := by
    funext y
    simp only [tensor_basis, clean_tensor, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    simp [basis, mul_ite]
  rw [expand, ← run_append, ← run_append, ← run_append, ← run_append, ← run_append,
    ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, linearRun_apply, run_append, run_append, run_append, run_append, run_append,
    anchor_copy_exact, parallel_run, run_nil]
  have stitch : run (parallel ([] : Program X) (bankUnsetup ps as))
      (run (parallel ([] : Program X) ((bankDown ps as).drop cut))
        (run (parallel ([] : Program X)
          (bankComplete ps as ++ bankCenter ps as mask ++ (bankDown ps as).take cut))
          (tensor (basis x)
            (run ((bankSetup ps as).take 2)
              (basis fun w => ((bankOrigin ps as w).map x).getD false))))) =
      tensor (basis x)
        (run (bankSetup ps as ++ bankUp ps as ++ bankCenter ps as mask ++ bankDown ps as ++
            bankUnsetup ps as)
          (basis fun w => ((bankOrigin ps as w).map x).getD false)) := by
    rw [parallel_run, run_nil, parallel_run, run_nil, parallel_run, run_nil]
    congr 1
    rw [run_append, run_append, ← run_append ((bankSetup ps as).take 2), bank_complete_run,
      ← run_append (bankDown ps as |>.take cut), List.take_append_drop]
    simp only [run_append]
  rw [stitch, bank_program_exact]
  have pull : tensor (basis x)
      (eighthRoot ^ maskedPower x ps mask •
        tensor (product WriteWire (fun ts => barePort (forestRaw x ts) emptyKet false) ps)
          (product AnchorWire (fun r => rowBareRaw x r (r.eval x)) as)) =
      eighthRoot ^ maskedPower x ps mask •
        tensor (basis x)
          (tensor (product WriteWire (fun ts => barePort (forestRaw x ts) emptyKet false) ps)
            (product AnchorWire (fun r => rowBareRaw x r (r.eval x)) as)) := by
    funext y; simp only [tensor, Pi.smul_apply, smul_eq_mul]; ring
  rw [pull, ← linearRun_apply, map_smul, linearRun_apply, anchor_uncopy_exact, smul_smul]

/-! ## 9. ExitClocks and EntranceClocks for the AnchorWrite engine -/

private theorem clock_idle_a {A : Type} [DecidableEq A] (s : Fin 3) (P : A → Prop) (j : ℕ) :
    ClockAt s P (tick ([] : Program A) j) := by simp [ClockAt, tick, idle]

private theorem clock_mono_a {A : Type} [DecidableEq A] {s : Fin 3} {P Q : A → Prop} {l : Layer A}
    (step : ∀ q, P q → Q q) (h : ClockAt s P l) : ClockAt s Q l := by
  intro g hg
  have data := h g hg
  cases g <;> simp only [PhaseAt] at data ⊢
  all_goals exact ⟨data.1, step _ data.2⟩

private theorem clock_map_a {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B)
    {s : Fin 3} {P : A → Prop} {Q : B → Prop} {l : Layer A}
    (step : ∀ q, P q → Q (e q)) (h : ClockAt s P l) : ClockAt s Q (l.rename e) := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  have data := h f hf
  cases f <;> simp only [PhaseAt, Gate.rename] at data ⊢
  all_goals exact ⟨data.1, step _ data.2⟩

private theorem clock_parallel_a {A B : Type} [DecidableEq A] [DecidableEq B]
    {s : Fin 3} {P : A → Prop} {Q : B → Prop} {l : Layer A} {r : Layer B}
    (hl : ClockAt s P l) (hr : ClockAt s Q r) :
    ClockAt s (Sum.elim P Q) (parallelLayer l r) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact clock_map_a Function.Embedding.inl (fun _ h => h) hl g hg
  · exact clock_map_a Function.Embedding.inr (fun _ h => h) hr g hg

private theorem clock_together_a {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (P : (i : I) → W i → Prop) (p : (i : I) → Program (W i)) (is : List I) (j : ℕ)
    {s : Fin 3} (h : ∀ i ∈ is, ClockAt s (P i) (tick (p i) j)) :
    ClockAt s (fun w => P (index W is w).1 (index W is w).2)
      (tick (runTogether W p is) j) := by
  induction is with
  | nil => simp [ClockAt, runTogether, tick, idle]
  | cons i is ih =>
    change ClockAt s (fun w => P (index W (i :: is) w).1 (index W (i :: is) w).2)
      (tick (parallel (p i) (runTogether W p is)) j)
    have addresses : (fun w => P (index W (i :: is) w).1 (index W (i :: is) w).2) =
        Sum.elim (P i) (fun w => P (index W is w).1 (index W is w).2) := by
      funext w; cases w <;> rfl
    rw [addresses, tickA_parallel]
    exact clock_parallel_a (h i (by simp)) (ih fun k hk => h k (by simp [hk]))

private theorem clock_withData_a {A : Type} [DecidableEq A] {f : A → ℕ} {p : Program A} {i d : ℕ}
    {s : Fin 3} (h : ClockAt s (fun w => f w = d) (tick p i)) :
    ClockAt s (fun w => dataLevel f w = some d) (tick (withData p) i) := by
  rw [withData, tickA_parallel, tickA_parallel]
  refine clock_mono_a ?_ (clock_parallel_a (clock_idle_a s (fun _ : Unit => False) i)
    (clock_parallel_a h (clock_idle_a s (fun _ : Empty => False) i)))
  rintro (_ | (w | w)) hw
  · exact False.elim hw
  · exact congrArg some hw
  · exact w.elim

def writeBankLevel (ws : Polys X) (w : WriteBank ws) : Option ℕ :=
  dataLevel (forestLevel (index WriteWire ws w).1) (index WriteWire ws w).2

def rowDownLevel (row : AnchorRow X) : AnchorWire row → Option ℕ
  | .inl (.inl _) => none
  | .inl (.inr w) => writeBankLevel row.coupled w
  | .inr w => writeBankLevel row.uncoupled w

def bankDownLevel (ps : Polys X) (as : List (AnchorRow X)) : BankWork ps as → Option ℕ
  | .inl w => writeBankLevel ps w
  | .inr w => rowDownLevel (index AnchorWire as w).1 (index AnchorWire as w).2

omit [Fintype X] [DecidableEq X] in
private theorem writeBank_down_clock (ws : Polys X) (d : ℕ) (s : Fin 3) :
    ClockAt s (fun w => writeBankLevel ws w = some d)
      (tick (runTogether WriteWire (fun ts => withData (Schedule.uncompute ts)) ws) (3 * d + s.val)) :=
  clock_together_a WriteWire (fun ts w => dataLevel (forestLevel ts) w = some d)
    (fun ts => withData (Schedule.uncompute ts)) ws _
    (fun ts _ => clock_withData_a (forest_clock_at ts d s))

omit [Fintype X] [DecidableEq X] in
theorem bankDown_clock_at (ps : Polys X) (as : List (AnchorRow X)) (d : ℕ) (s : Fin 3) :
    ClockAt s (fun w => bankDownLevel ps as w = some d)
      (tick (bankDown ps as) (3 * d + s.val)) := by
  rw [bankDown, tickA_parallel]
  refine clock_mono_a ?_ (clock_parallel_a (writeBank_down_clock ps d s)
    (clock_together_a AnchorWire (fun r w => rowDownLevel r w = some d) rowDown as (3 * d + s.val) (by
      intro r _
      rw [rowDown, tickA_parallel, coupledDown, tickA_parallel]
      refine clock_mono_a ?_ (clock_parallel_a
        (clock_parallel_a (clock_idle_a s (fun _ : Unit => False) (3 * d + s.val))
          (writeBank_down_clock r.coupled d s))
        (writeBank_down_clock r.uncoupled d s))
      rintro ((_ | w) | w) hw
      · exact False.elim hw
      · exact hw
      · exact hw)))
  rintro (w | w) hw <;> exact hw

private theorem reverse_append_a {A : Type} [DecidableEq A] (p q : Program A) :
    reverse (p ++ q) = reverse q ++ reverse p := by
  simp [reverse, List.reverse_append]

private theorem reverse_right_a {A B : Type} [DecidableEq A] [DecidableEq B] (q : Program B) :
    reverse (Circuit.parallel ([] : Program A) q) = Circuit.parallel [] (reverse q) := by
  change ((q.map (parallelLayer idle)).reverse.map Inverse.reversed) =
    (q.reverse.map Inverse.reversed).map (parallelLayer idle)
  rw [← List.map_reverse]
  simp only [List.map_map]
  apply List.map_congr_left
  intro l _
  cases l
  simp only [Function.comp_apply, Inverse.reversed, parallelLayer, idle, Layer.rename,
    List.map_nil, List.nil_append, List.map_reverse]

theorem exit_clocks_anchorLeadingAt (h : ℕ) (hh : 2 ≤ h) (seed : Layer X)
    (ps : Polys X) (as : List (AnchorRow X)) (mask : List Bool)
    (enough : 3 * h - 2 ≤ (bankDown ps as).length) :
    ExitClocks (reverse (anchorLeadingAt (3 * h - 2) seed ps as mask)) := by
  have refl {A : Type} [DecidableEq A] {s : Fin 3} {f : A → Prop} {l : Layer A}
      (hc : ClockAt s f l) : ClockAt s f (Inverse.reversed l) :=
    fun g hg => hc g (List.mem_reverse.mp hg)
  have hdown : ExitClocks (reverse ((bankDown ps as).take (3 * h - 2))) := by
    have t0 := tick_reverse_take (bankDown ps as) enough (by omega : 0 < 3 * h - 2)
    have t1 := tick_reverse_take (bankDown ps as) enough (by omega : 1 < 3 * h - 2)
    have t2 := tick_reverse_take (bankDown ps as) enough (by omega : 2 < 3 * h - 2)
    have e0 : 3 * h - 2 - 1 - 0 = 3 * (h - 1) + (0 : Fin 3).val := by omega
    have e1 : 3 * h - 2 - 1 - 1 = 3 * (h - 2) + (2 : Fin 3).val := by omega
    have e2 : 3 * h - 2 - 1 - 2 = 3 * (h - 2) + (1 : Fin 3).val := by omega
    have c0 := refl (bankDown_clock_at ps as (h - 1) 0)
    have c1 := refl (bankDown_clock_at ps as (h - 2) 2)
    have c2 := refl (bankDown_clock_at ps as (h - 2) 1)
    rw [← e0, ← t0] at c0
    rw [← e1, ← t1] at c1
    rw [← e2, ← t2] at c2
    constructor
    · intro g hg
      have only := c0 g hg
      cases g <;> simp [PhaseAt] at only
      exact ⟨_, rfl⟩
    · intro g hg q hq
      have bad := c1 (.H q) hq
      simp [PhaseAt] at bad
    · intro g hg f hf
      have tg := c0 g hg
      have tf := c2 f hf
      cases g <;> cases f <;> simp [PhaseAt] at tg tf
      exact Finset.disjoint_left.mpr fun w hw hw' => by
        simp only [Gate.support, Finset.mem_singleton] at hw hw'
        rw [← hw] at tg
        rw [← hw'] at tf
        exact (by omega : h - 1 ≠ h - 2) (Option.some.inj (tg.symm.trans tf))
  let tail := (bankDown ps as).take (3 * h - 2)
  have schedule : parallel ([] : Program X) (bankComplete ps as ++ bankCenter ps as mask ++ tail) =
      parallel [] (bankComplete ps as ++ bankCenter ps as mask) ++ parallel [] tail := by
    simp [parallel]
  change ExitClocks (reverse ((initBankWith seed ps as).take 2 ++
    parallel [] (bankComplete ps as ++ bankCenter ps as mask ++ tail)))
  rw [schedule, ← List.append_assoc, reverse_append_a, reverse_right_a]
  refine (ExitClocks.nil.parallel hdown).append _ ?_
  have len_t : (reverse tail).length = 3 * h - 2 := by
    simp [tail, reverse, Nat.min_eq_left enough]
  change 3 ≤ depth (parallel ([] : Program X) (reverse tail))
  rw [parallel_depth, show depth (reverse tail) = 3 * h - 2 from len_t]
  exact (by omega : 3 ≤ 3 * h - 2).trans (Nat.le_max_right ..)

theorem entrance_clocks_anchorLeadingAt (h : ℕ) (hh : 2 ≤ h) (seed : Layer X)
    (ps : Polys X) (as : List (AnchorRow X)) (mask : List Bool)
    (hp : ∀ ts ∈ ps, ∀ t ∈ ts, t.height ≤ h)
    (ha : ∀ r ∈ as, (∀ t ∈ r.treesA, t.height ≤ h) ∧ (∀ t ∈ r.treesB, t.height ≤ h)) :
    Relay.EntrancePrefill.EntranceClocks (6 * h + 5)
      (anchorLeadingAt (3 * h - 2) seed ps as mask) := by
  apply entrance_clocks_of_exit_clocks_reverse (by omega)
    (anchor_leading_depth h (by omega) seed ps as mask hp ha)
  intro heq
  have enough : 3 * h - 2 ≤ (bankDown ps as).length := by
    by_contra hlt
    have hs := anchor_leading_short_depth h (by omega) seed ps as mask hp ha (Nat.lt_of_not_ge hlt)
    omega
  exact exit_clocks_anchorLeadingAt h hh seed ps as mask enough

end Supplied

/-! ## 10. Indexing the output anchor wires of `AnchorBank` -/

def anchorAddress {X : Type} : (as : List (AnchorRow X)) → Fin as.length → AnchorBank as
  | [], i => i.elim0
  | _ :: as, i => Fin.cases (.inl (.inl (.inl ()))) (fun j => .inr (anchorAddress as j)) i

def anchorIndex {X : Type} : (as : List (AnchorRow X)) → AnchorBank as → Option (Fin as.length)
  | [], w => nomatch w
  | _ :: _, .inl (.inl (.inl _)) => some 0
  | _ :: _, .inl (.inl (.inr _)) => none
  | _ :: _, .inl (.inr _) => none
  | _ :: as, .inr w => (anchorIndex as w).map Fin.succ

theorem anchor_index_address {X : Type} (as : List (AnchorRow X)) (i : Fin as.length) :
    anchorIndex as (anchorAddress as i) = some i := by
  induction as with
  | nil => exact i.elim0
  | cons r as ih =>
    refine Fin.cases rfl (fun j => ?_) i
    change (anchorIndex as (anchorAddress as j)).map Fin.succ = some j.succ
    rw [ih j]
    rfl

theorem anchor_address_of_index {X : Type} (as : List (AnchorRow X)) (w : AnchorBank as)
    (i : Fin as.length) (h : anchorIndex as w = some i) :
    anchorAddress as i = w := by
  induction as with
  | nil => exact nomatch w
  | cons r as ih =>
    rcases w with ((_ | _) | _) | w
    · simp only [anchorIndex, Option.some.injEq] at h
      subst h
      rfl
    · simp [anchorIndex] at h
    · simp [anchorIndex] at h
    · simp only [anchorIndex, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact congrArg Sum.inr (ih w j hj)

theorem anchorResultWord_at {X : Type} (x : X → Bool) (as : List (AnchorRow X))
    (w : AnchorBank as) :
    anchorResultWord x as w =
      match anchorIndex as w with
      | some i => (as.get i).eval x
      | none => false := by
  induction as with
  | nil => exact nomatch w
  | cons r as ih =>
    rcases w with ((_ | _) | _) | w
    · rfl
    · rfl
    · rfl
    · change anchorResultWord x as w = _
      rw [ih w]
      cases h : anchorIndex as w with
      | none => simp [anchorIndex, h]
      | some j => simp [anchorIndex, h]

end
end DepthReduction.Efficient.Factory.Schedule.AnchorWrite
