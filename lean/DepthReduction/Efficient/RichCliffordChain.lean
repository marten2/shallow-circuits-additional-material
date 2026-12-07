module

public import DepthReduction.Efficient.CliffordChain
public import DepthReduction.Efficient.CliffordLinkState
public import DepthReduction.Efficient.SpreadToCliffordSeed

/-! # Rich Clifford step chains carrying explicit `PauliTable`s

Packages each `CliffordStep W` together with an explicit local `PauliTable W boundary`,
and provides the conversion from `PureHadamardBoundary` steps produced by
`SpreadToCliffordSeed`.
-/

@[expose] public section

namespace DepthReduction.Efficient

open Circuit NativeBank Paper.Composition
open CliffordLink (PauliTable pauliXZ charY bitDot phase_bitDot charY_xor_right charY_xor_left
  charY_comm lin lin_xor lin_zero singleBit)
open CliffordTurn (PureHadamardBoundary)

noncomputable section

/-- A `CliffordStep` equipped with an explicit `PauliTable` for its boundary program. -/
structure RichStep (W : Type) [Fintype W] [DecidableEq W] extends CliffordStep W where
  table : PauliTable W boundary

/-- A `CliffordStep` chain together with `PauliTable`s on every boundary. -/
structure RichChain where
  reg : Register
  steps : List (RichStep reg.Wire)

namespace RichChain

def toCliffordSteps (c : RichChain) : List (CliffordStep c.reg.Wire) :=
  c.steps.map RichStep.toCliffordStep

/-- Total number of monomials across all banks of the chain. -/
def totalMonomials (c : RichChain) : ℕ :=
  (c.steps.map fun st => st.bank.length).sum

/-- Combined size metric: wires + total monomials. -/
def mass (c : RichChain) : ℕ :=
  Fintype.card c.reg.Wire + c.totalMonomials

theorem toCliffordSteps_length (c : RichChain) :
    c.toCliffordSteps.length = c.steps.length :=
  List.length_map _

theorem toCliffordSteps_bank_sum (c : RichChain) :
    (c.toCliffordSteps.map fun st => st.bank.length).sum = c.totalMonomials := by
  simp [toCliffordSteps, totalMonomials, List.map_map, Function.comp_def]

end RichChain

/-! ## `PauliTable` for any single-layer Hadamard-only boundary -/

section PureHadamardTable

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem gateH_pauliXZ (q : W) (a b : W → Bool) (ψ : Ket W) :
    (Gate.H q).act (pauliXZ a b ψ) =
      Slots.phase (a q && b q) •
        pauliXZ (Function.update a q (b q)) (Function.update b q (a q)) ((Gate.H q).act ψ) := by
  funext x
  simp only [Gate.act, Slots.H, pauliXZ, Pi.smul_apply, smul_eq_mul]
  let rest_b := ∏ j ∈ Finset.univ.erase q, Slots.phase (b j && x j)
  have hchar_upd (v : Bool) :
      charY b (Function.update x q v) = Slots.phase (b q && v) * rest_b := by
    unfold charY
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hchar_new :
      charY (Function.update b q (a q)) x = Slots.phase (a q && x q) * rest_b := by
    unfold charY
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hx_upd (v : Bool) :
      (fun y => xor (Function.update x q v y) (a y)) =
        Function.update (fun y => xor (x y) (Function.update a q (b q) y)) q (xor v (a q)) := by
    funext y
    by_cases hy : y = q
    · subst hy; simp
    · simp [hy]
  rw [hchar_upd false, hchar_upd true, hchar_new, hx_upd false, hx_upd true]
  cases ha : a q <;> cases hb : b q <;> cases hx : x q <;>
    simp [Slots.phase] <;> ring

theorem sweep_H_pauliXZ (qs : List W) (nd : qs.Nodup) (a b : W → Bool) (ψ : Ket W) :
    sweep (qs.map Gate.H) (pauliXZ a b ψ) =
      (qs.map fun q => Slots.phase (a q && b q)).prod •
        pauliXZ (fun w => if w ∈ qs then b w else a w)
          (fun w => if w ∈ qs then a w else b w)
          (sweep (qs.map Gate.H) ψ) := by
  induction qs generalizing a b ψ with
  | nil => simp [sweep]
  | cons q qs ih =>
    obtain ⟨hfresh, hnd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, sweep_cons, gateH_pauliXZ]
    have hsweep_smul (c : ℂ) (φ : Ket W) :
        sweep (qs.map Gate.H) (c • φ) = c • sweep (qs.map Gate.H) φ := by
      have h1 : sweep (qs.map Gate.H) (c • φ) =
          run [⟨qs.map Gate.H, by
            apply List.Pairwise.map _ _ hnd
            intro u v huv; simpa [Gate.support] using huv⟩] (c • φ) := rfl
      rw [h1, ← linearRun_apply, map_smul, linearRun_apply]
      rfl
    rw [hsweep_smul, ih hnd, smul_smul, List.map_cons, List.prod_cons]
    have hprod : (qs.map fun r => Slots.phase (Function.update a q (b q) r && Function.update b q (a q) r)).prod =
        (qs.map fun r => Slots.phase (a r && b r)).prod := by
      congr 1
      apply List.map_congr_left
      intro r hr
      have hne : r ≠ q := fun h => hfresh (h ▸ hr)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    have ha' : (fun w => if w ∈ qs then Function.update b q (a q) w else Function.update a q (b q) w) =
        fun w => if w ∈ q :: qs then b w else a w := by
      funext w
      by_cases hw : w = q
      · subst hw; simp [hfresh]
      · simp [hw, Function.update_of_ne]
    have hb' : (fun w => if w ∈ qs then Function.update a q (b q) w else Function.update b q (a q) w) =
        fun w => if w ∈ q :: qs then a w else b w := by
      funext w
      by_cases hw : w = q
      · subst hw; simp [hfresh]
      · simp [hw, Function.update_of_ne]
    rw [hprod, mul_comm (Slots.phase (a q && b q)), ha', hb']
    rfl

/-- Construct a `PauliTable` for any single-layer Hadamard-only layer `l`. -/
def pauliTableOfHadamardLayer (l : Layer W) (h : ∀ g ∈ l.gates, ∃ q : W, g = .H q) :
    PauliTable W [l] := by
  let qs : List W := l.gates.filterMap fun g => match g with | .H q => some q | _ => none
  have hgates : l.gates = qs.map Gate.H := by
    have go : ∀ gs : List (Gate W), (∀ g ∈ gs, ∃ q : W, g = .H q) →
        gs = (gs.filterMap fun g => match g with | .H q => some q | _ => none).map Gate.H := by
      intro gs hgs
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        obtain ⟨q, rfl⟩ := hgs g List.mem_cons_self
        change Gate.H q :: gs = Gate.H q ::
          ((gs.filterMap fun g => match g with | .H r => some r | _ => none).map Gate.H)
        exact congrArg (Gate.H q :: ·) (ih fun f hf => hgs f (List.mem_cons_of_mem _ hf))
    exact go l.gates h
  have hnd : qs.Nodup := by
    have hpw := l.disjoint
    rw [hgates] at hpw
    have hpw' := List.pairwise_map.mp hpw
    exact List.Pairwise.imp (fun {u v} huv => by simpa [Gate.support] using huv) hpw'
  let inH : W → Bool := fun w => decide (w ∈ qs)
  let A : W → W → Bool := fun w z => decide (w = z) && inH w
  let B : W → W → Bool := fun w z => decide (w = z) && !inH w
  let U : W → W → Bool := fun w z => decide (w = z) && !inH w
  let V : W → W → Bool := fun w z => decide (w = z) && inH w
  let g (a b : W → Bool) : Bool := bitDot (fun w => inH w && a w) b
  refine PauliTable.ofConj A B U V g fun a b ψ => ?_
  have hlinA (v : W → Bool) (w : W) : lin A v w = (inH w && v w) := by
    have hrow : A w = fun z => if inH w then singleBit w z else false := by
      funext z
      by_cases hzw : z = w
      · subst hzw; cases h : inH z <;> simp [A, singleBit, h]
      · have hwz : w ≠ z := Ne.symm hzw
        cases h : inH w <;> simp [A, singleBit, hzw, hwz, h]
    rw [lin, hrow]
    cases hin : inH w
    · simpa using CliffordLink.bitDot_zero_left v
    · simpa using CliffordLink.bitDot_single_left w v
  have hlinB (v : W → Bool) (w : W) : lin B v w = (!inH w && v w) := by
    have hrow : B w = fun z => if !inH w then singleBit w z else false := by
      funext z
      by_cases hzw : z = w
      · subst hzw; cases h : inH z <;> simp [B, singleBit, h]
      · have hwz : w ≠ z := Ne.symm hzw
        cases h : inH w <;> simp [B, singleBit, hzw, hwz, h]
    rw [lin, hrow]
    cases hin : inH w
    · simpa using CliffordLink.bitDot_single_left w v
    · simpa using CliffordLink.bitDot_zero_left v
  have hphase : Slots.phase (g a b) = (qs.map fun q => Slots.phase (a q && b q)).prod := by
    rw [show g a b = bitDot (fun w => inH w && a w) b from rfl, phase_bitDot, charY]
    have hsub : qs.toFinset ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [← List.prod_toFinset _ hnd]
      apply Finset.prod_congr rfl
      intro q hq
      have hmem : q ∈ qs := List.mem_toFinset.mp hq
      simp [inH, hmem]
    · intro w _ hw
      have hnot : w ∉ qs := by simpa [List.mem_toFinset] using hw
      simp [inH, hnot, Slots.phase]
  have hX : (fun w => if w ∈ qs then b w else a w) = fun w => xor (lin U a w) (lin A b w) := by
    funext w
    change (if w ∈ qs then b w else a w) = xor (lin B a w) (lin A b w)
    rw [hlinB, hlinA]
    by_cases hw : w ∈ qs <;> simp [inH, hw]
  have hZ : (fun w => if w ∈ qs then a w else b w) = fun w => xor (lin V a w) (lin B b w) := by
    funext w
    change (if w ∈ qs then a w else b w) = xor (lin A a w) (lin B b w)
    rw [hlinA, hlinB]
    by_cases hw : w ∈ qs <;> simp [inH, hw]
  change sweep l.gates (pauliXZ a b ψ) = _
  rw [hgates, sweep_H_pauliXZ qs hnd a b ψ, hphase, hX, hZ]
  change _ = _ • pauliXZ _ _ (sweep l.gates ψ)
  rw [hgates]

/-- Lift any `PureHadamardBoundary` `CliffordStep` into a `RichStep`. -/
def RichStep.ofPureHadamard (st : CliffordStep W) (h : PureHadamardBoundary st) : RichStep W := by
  let l := Classical.choose h
  have hl : st.boundary = [l] ∧ ∀ g ∈ l.gates, ∃ q : W, g = .H q := Classical.choose_spec h
  exact
    { toCliffordStep := st
      table := hl.1.symm ▸ pauliTableOfHadamardLayer l hl.2 }

/-- Lift a list of `PureHadamardBoundary` `CliffordStep`s into a list of `RichStep`s
preserving the underlying `CliffordStep` list identically. -/
def liftPureHadamardSteps :
    (ss : List (CliffordStep W)) → (∀ st ∈ ss, PureHadamardBoundary st) → List (RichStep W)
  | [], _ => []
  | st :: ss, h =>
    RichStep.ofPureHadamard st (h st List.mem_cons_self) ::
      liftPureHadamardSteps ss (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem liftPureHadamardSteps_toCliffordSteps
    (ss : List (CliffordStep W)) (h : ∀ st ∈ ss, PureHadamardBoundary st) :
    (liftPureHadamardSteps ss h).map RichStep.toCliffordStep = ss := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    simp only [liftPureHadamardSteps, List.map_cons, ih]
    rfl

end PureHadamardTable

end
end DepthReduction.Efficient
