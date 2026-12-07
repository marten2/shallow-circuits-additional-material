module

public import DepthReduction.Uniform.ShorManySumRadixFlagTranslation
public import DepthReduction.Uniform.ShorIntervalTreeCode
public import DepthReduction.Uniform.ShorCleanAdderEmit
public import DepthReduction.Uniform.ShorCountTreeGateFields
public import DepthReduction.Uniform.LiteralTape

/-! # The whole lowest-probe translation on the source frame

For probe zero, each controlled translation adds a single bit. The
positive rows always add one. The pivot of an odd test adds one, and
the pivot of an even test adds zero. All active triples are disjoint.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorFirstProbeTranslation

open Circuit CircuitCode NativeBank ShorUniform
open ShorIntervalTreeClock ShorIntervalSource
open ShorManySumRadixFlagScatter (probes sites controls copies)
open ShorManySumRadixFlagConstants (Rows rowChart rowChart_val seedCoord_val)
open ShorManySumRadixFlagTranslation (Frame controlWire seedWire controlWire_val seedWire_val)
open ShorManySumRadixFlagPrefix (width onlineWidth)
open ShorManySumRadixCountDecode (arity sourceArity sourceArity_eval)
open ShorManySumRadixScatter (rows)
open TerminalSeedSerialize
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open ShorProductCoefficientStream (unaryBank unaryBank_output)
open SerializedNativeGateRows SerializedScan ShorCountTree
open Exact.DoubleControlledAddition (Controls)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev count (u : ℕ) := (u+1)*u+(u+1)/2

def ordinal (u j : ℕ) : ℕ × ℕ :=
  if j < (u+1)*u then (j/u,j%u+1)
  else (2*(j-(u+1)*u)+1,0)

theorem ordinal_bounds (u : ℕ) (j : Fin (count u)) :
    (ordinal u j).1 < u+1 ∧ (ordinal u j).2 < u+1 := by
  by_cases h : j.val < (u+1)*u
  · have pos : 0 < u := by by_contra! h'; simp [show u=0 by omega] at h
    simp only [ordinal, ite_eq_left h]
    exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr h, Nat.succ_lt_succ (Nat.mod_lt _ pos)⟩
  · have hi : j.val < (u+1)*u+(u+1)/2 := j.isLt
    simp only [ordinal, ite_eq_right h]
    omega

def slot (u : ℕ) (positive : 0 < probes u) (j : Fin (count u)) : Rows u :=
  ((⟨(ordinal u j).1,(ordinal_bounds u j).1⟩,⟨0,positive⟩),
    ⟨(ordinal u j).2,(ordinal_bounds u j).2⟩)

theorem slot_injective (u : ℕ) (positive : 0 < probes u) :
    Function.Injective (slot u positive) := by
  intro i j eq
  have a := congrArg (fun r : Rows u => r.1.1.val) eq
  have b := congrArg (fun r : Rows u => r.2.val) eq
  change (ordinal u i).1 = (ordinal u j).1 at a
  change (ordinal u i).2 = (ordinal u j).2 at b
  apply Fin.ext
  by_cases hi : i.val < (u+1)*u <;> by_cases hj : j.val < (u+1)*u
  · simp only [ordinal, ite_eq_left hi, ite_eq_left hj] at a b
    have left := Nat.div_add_mod i.val u
    have right := Nat.div_add_mod j.val u
    rw [a,show i.val%u = j.val%u by omega] at left
    omega
  · simp only [ordinal, ite_eq_left hi, ite_eq_right hj] at b
    omega
  · simp only [ordinal, ite_eq_right hi, ite_eq_left hj] at b
    omega
  · simp only [ordinal, ite_eq_right hi, ite_eq_right hj] at a
    omega

def siteAddress (u : ℕ) (j k : ℕ) : ℕ :=
  let (t,r) := ordinal u j
  if k < 2 then controls u+2*((t*probes u)*(u+1)+r)+k
  else onlineWidth u+(t*probes u)*sites u+r*probes u

def threePorts : Fin 3 ≃ Controls ⊕ Fin 1 :=
  (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin (2+1)).symm.trans
    (Equiv.sumCongr ShorManySumRadixFlagTranslation.controlSlot.symm (Equiv.refl _))

def smallPorts (u : ℕ) (positive : 0 < probes u) : (Σ _ : Fin (count u), Fin 3) ↪ Frame u :=
  ⟨fun q => ShorManySumRadixFlagTranslation.ports u
      ⟨slot u positive q.1,threePorts q.2⟩,by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    have e := (ShorManySumRadixFlagTranslation.ports u).injective h
    have ij := (slot_injective u positive) (congrArg Sigma.fst e)
    change i = j at ij
    subst j
    have kl : threePorts k = threePorts l := heq_iff_eq.mp (Sigma.mk.inj_iff.mp e).2
    rw [threePorts.injective kl]⟩

theorem smallPorts_val (u : ℕ) (positive : 0 < probes u)
    (j : Fin (count u)) (k : Fin 3) :
    (smallPorts u positive ⟨j,k⟩).val = siteAddress u j.val k.val := by
  fin_cases k
  · change (controlWire u (slot u positive j) (.inl ())).val = _
    rw [controlWire_val,rowChart_val]
    simp [siteAddress,slot,ShorManySumRadixFlagTranslation.controlSlot]
    rfl
  · change (controlWire u (slot u positive j) (.inr ())).val = _
    rw [controlWire_val,rowChart_val]
    simp [siteAddress,slot,ShorManySumRadixFlagTranslation.controlSlot]
    rfl
  · change (seedWire u (slot u positive j) 0).val = _
    rw [seedWire_val,seedCoord_val]
    simp [siteAddress,slot,Nat.add_assoc]

noncomputable def localProgram : Program (Fin 3) :=
  toffoliLayers 0 1 2 (by decide) (by decide) (by decide)

noncomputable def program (u : ℕ) (positive : 0 < probes u) : Program (Frame u) :=
  FamilyPreparation.program (fun _ => Fin 3) (smallPorts u positive)
    (List.finRange (count u)) (List.nodup_finRange _) (fun _ => localProgram)

theorem program_depth (u : ℕ) (positive : 0 < probes u) : depth (program u positive) = 10 := by
  have upper : depth (program u positive) ≤ 10 :=
    FamilyPreparation.program_depth _ _ _ _ _ _ (by intros; rfl)
  apply le_antisymm upper
  have pu : 0 < u := by
    by_contra! h
    have zero : u = 0 := by omega
    subst u
    exact (by decide : ¬ 0 < probes 0) positive
  have pos : 0 < count u := (Nat.mul_pos (by omega) pu).trans_le (Nat.le_add_right ..)
  unfold program FamilyPreparation.program
  change _ ≤ (List.map _ _).length
  rw [List.length_map]
  change 10 ≤ depth (parallel _ _)
  rw [parallel_depth]
  apply le_max_of_le_left
  let xs := List.finRange (count u)
  have nx : xs ≠ [] := by apply List.ne_nil_of_length_pos; simpa only [xs,List.length_finRange] using pos
  cases hx : xs with
  | nil => exact (nx hx).elim
  | cons j rest =>
    change 10 ≤ depth (FamilyPreparation.runTogether _ _ xs)
    rw [hx]
    change 10 ≤ depth (parallel localProgram (FamilyPreparation.runTogether _ _ rest))
    rw [parallel_depth]
    exact le_max_left 10 _

def clockCode (u k : ℕ) : List GateCode :=
  (List.range (count u)).flatMap fun j =>
    (toffoliCode (siteAddress u j 0) (siteAddress u j 1) (siteAddress u j 2))[k]?.getD []

def code (u : ℕ) : CircuitCode := ⟨width u,(List.range 10).map (clockCode u)⟩

private theorem port_order (u : ℕ) (positive : 0 < probes u) (j : Fin (count u)) :
    smallPorts u positive ⟨j,0⟩ < smallPorts u positive ⟨j,2⟩ := by
  change (ShorManySumRadixFlagScatter.layout u (.inr (slot u positive j,0))).val <
    onlineWidth u + _
  have fit := (ShorManySumRadixFlagScatter.layout u (.inr (slot u positive j,0))).isLt
  exact fit.trans_le (Nat.le_add_right _ _)

theorem code_encode (u : ℕ) (positive : 0 < probes u) : code u = encode (program u positive) := by
  have dep := program_depth u positive
  unfold code encode
  congr 1
  apply List.ext_getElem (by simpa [depth] using dep.symm)
  intro k a b
  have fit : k < 10 := by simpa using a
  simp only [List.getElem_map,List.getElem_range]
  have gates : (ShorIntervalTreeClock.gates (program u positive) k).map GateCode.encode = clockCode u k := by
    unfold program clockCode
    rw [family_gates,List.map_flatMap,← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    let e := portEmbedding (smallPorts u positive) j
    rw [← rename_gates,localProgram,toffoli_rename]
    have ord : e 0 < e 2 := port_order _ _ _
    rw [toffoli_code_clock _ _ _ _ _ _ ord fit]
    change (toffoliCode (smallPorts u positive ⟨j,0⟩).val
      (smallPorts u positive ⟨j,1⟩).val (smallPorts u positive ⟨j,2⟩).val)[k]?.getD [] = _
    rw [smallPorts_val,smallPorts_val,smallPorts_val]
    rfl
  have inside : k < (program u positive).length := by simpa using b
  simp only [ShorIntervalTreeClock.gates,List.getElem?_eq_getElem inside] at gates
  exact gates.symm

/-- The selected rows are exactly the nonzero increments at probe zero. -/
theorem slot_range (u : ℕ) (positive : 0 < probes u) (b : Rows u) :
    b ∈ Set.range (slot u positive) ↔
      b.1.2.val = 0 ∧ (0 < b.2.val ∨ b.1.1.val % 2 = 1) := by
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨rfl,?_⟩
    change 0 < (ordinal u j).2 ∨ (ordinal u j).1 % 2 = 1
    unfold ordinal
    split <;> simp
  · rintro ⟨probe,nonzero⟩
    by_cases hr : 0 < b.2.val
    · have up : 0 < u := Nat.zero_lt_of_lt (by omega : b.2.val-1 < u)
      let j := b.1.1.val*u+(b.2.val-1)
      have bound : j < (u+1)*u := calc
        _ < (b.1.1.val+1)*u := by dsimp [j]; rw [Nat.succ_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt b.1.1.isLt)
      refine ⟨⟨j,bound.trans_le (Nat.le_add_right ..)⟩,?_⟩
      have digit : b.2.val-1 < u := by have := b.2.isLt; omega
      have coords₁ : j/u = b.1.1.val := by
        dsimp [j]
        rw [Nat.mul_comm b.1.1.val u,Nat.mul_add_div up,Nat.div_eq_of_lt digit,Nat.add_zero]
      have coords₂ : j%u+1 = b.2.val := by
        dsimp [j]
        rw [Nat.mul_comm b.1.1.val u,Nat.mul_add_mod,Nat.mod_eq_of_lt digit]
        omega
      exact Prod.ext (Prod.ext (Fin.ext (by simpa only [slot,ordinal,ite_eq_left bound] using coords₁))
        (Fin.ext probe.symm)) (Fin.ext (by simpa only [slot,ordinal,ite_eq_left bound] using coords₂))
    · have ht : b.1.1.val % 2 = 1 := nonzero.resolve_left hr
      let j := (u+1)*u+b.1.1.val/2
      have fit : j < count u := by
        have := b.1.1.isLt
        change (u+1)*u+b.1.1.val/2 < (u+1)*u+(u+1)/2
        omega
      refine ⟨⟨j,fit⟩,?_⟩
      have large : ¬ j < (u+1)*u := by dsimp [j]; omega
      refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext probe.symm)) (Fin.ext ?_)
      · change (ordinal u j).1 = _
        rw [ordinal,ite_eq_right large]
        dsimp [j]
        rw [Nat.add_sub_cancel_left]
        omega
      · change (ordinal u j).2 = _
        rw [ordinal,ite_eq_right large]
        omega

/-- The arithmetic constant from the full translation reduces to the
single-bit mask at the first probe. -/
theorem first_increment (u : ℕ) (b : Rows u) (low : b.1.2.val = 0) :
    (ShorManySumRadixFlagTranslation.increment b).toNat =
      if b.2.val = 0 then b.1.1.val % 2 else 1 := by
  rcases b with ⟨⟨t,k⟩,r⟩
  have two : 2^(k.val+1) = 2 := by change k.val = 0 at low; rw [low]; rfl
  unfold ShorManySumRadixFlagTranslation.increment
  rw [Exact.WeightProbe.toWord_val]
  refine Fin.cases ?_ (fun j => ?_) r
  · change (-(t.val : ZMod (2^(k.val+1)))).val = if (0 : ℕ) = 0 then t.val % 2 else 1
    rw [two,ite_eq_left rfl,← ZMod.natCast_mod t.val 2]
    have mod : t.val%2 < 2 := Nat.mod_lt _ (by decide)
    generalize t.val%2 = z at *
    interval_cases z <;> decide
  · change (1 : ZMod (2^(k.val+1))).val = if j.val+1 = 0 then t.val%2 else 1
    rw [two, ite_eq_right (by omega)]
    decide

def flipWord (x : Fin 3 → Bool) : Fin 3 → Bool :=
  Function.update x 2 (xor (x 2) (x 0 && x 1))

theorem flipWord_involutive : Function.Involutive flipWord := by
  intro x
  funext k
  fin_cases k <;> simp [flipWord,Function.update_of_ne]

def flipPerm : Equiv.Perm (Fin 3 → Bool) :=
  ⟨flipWord,flipWord,flipWord_involutive,flipWord_involutive⟩

noncomputable def move (u : ℕ) (positive : 0 < probes u) : Equiv.Perm (Frame u → Bool) :=
  ShorManySumRadixFlagBank.rowPermutation (smallPorts u positive) (fun _ => flipPerm)

theorem move_on (u : ℕ) (positive : 0 < probes u) (x : Frame u → Bool) (j : Fin (count u)) :
    let a := smallPorts u positive ⟨j,0⟩
    let b := smallPorts u positive ⟨j,1⟩
    let d := smallPorts u positive ⟨j,2⟩
    move u positive x a = x a ∧ move u positive x b = x b ∧
      move u positive x d = xor (x d) (x a && x b) := by
  simp only [move,ShorManySumRadixFlagBank.rowPermutation_on]
  refine ⟨?_,?_,?_⟩ <;> rfl

theorem move_off (u : ℕ) (positive : 0 < probes u) (x : Frame u → Bool) (q : Frame u)
    (outside : q ∉ Set.range (smallPorts u positive)) : move u positive x q = x q :=
  ShorManySumRadixFlagBank.rowPermutation_off _ _ _ _ outside

/-- All other seed bits are untouched, including even pivots and
every bit at the higher probe indices. -/
theorem move_inactive_seed (u : ℕ) (positive : 0 < probes u)
    (x : Frame u → Bool) (b : Rows u) (k : Fin (b.1.2.val+1))
    (inactive : ¬ (b.1.2.val = 0 ∧ (0 < b.2.val ∨ b.1.1.val % 2 = 1))) :
    move u positive x (seedWire u b k) = x (seedWire u b k) := by
  apply move_off
  rintro ⟨⟨j,i⟩,same⟩
  let e := ShorManySumRadixFlagTranslation.ports u
  change e ⟨slot u positive j,threePorts i⟩ = e ⟨b,.inr k⟩ at same
  have row : slot u positive j = b := congrArg Sigma.fst (e.injective same)
  exact inactive ((slot_range u positive b).mp ⟨j,row⟩)

/-- The selected target bit has the same action as the full
doubly-controlled translation on that row. -/
theorem move_matches_translation (u : ℕ) (positive : 0 < probes u)
    (x : Frame u → Bool) (j : Fin (count u)) :
    move u positive x (seedWire u (slot u positive j) 0) =
      ShorManySumRadixFlagTranslation.shift u x (seedWire u (slot u positive j) 0) := by
  let row := slot u positive j
  let target := seedWire u row 0
  let a := controlWire u row (.inl ())
  let c := controlWire u row (.inr ())
  let word : BitVec 1 := if x target then 1#1 else 0#1
  have old : ∀ i : Fin (row.1.2.val+1),
      x (seedWire u row i) = word.getLsbD i.val := by
    intro i
    have iz : i.val = 0 := by have hi : i.val < 1 := i.isLt; omega
    have same : i = 0 := Fin.ext iz
    subst i
    change x target = word.getLsbD 0
    cases hx : x target <;> simp [word,hx]
  have shift := ShorManySumRadixFlagTranslation.shift_word u x row word old 0
  let inc : BitVec 1 := ShorManySumRadixFlagTranslation.increment row
  change ShorManySumRadixFlagTranslation.shift u x target =
    (word + (if x a && x c then inc else 0#1)).getLsbD 0 at shift
  have amount : inc = 1#1 := by
    have one := first_increment u row rfl
    have active := (slot_range u positive row).mp ⟨j,rfl⟩
    apply BitVec.eq_of_toNat_eq
    change (ShorManySumRadixFlagTranslation.increment row).toNat = 1
    rw [one]
    rcases active.2 with nz | odd
    · simp [Nat.ne_of_gt nz]
    · simp [odd]
  have toggle := (move_on u positive x j).2.2
  change move u positive x target = xor (x target) (x a && x c) at toggle
  change move u positive x target = ShorManySumRadixFlagTranslation.shift u x target
  rw [toggle,shift,amount]
  cases x a <;> cases x c <;> cases hx : x target <;> simp [word,hx]

private theorem index_exists {u : ℕ} (is : List (Fin (count u))) (j : Fin (count u))
    (k : Fin 3) (mem : j ∈ is) :
    ∃ a : FamilyPreparation.Bundle (fun _ : Fin (count u) => Fin 3) is,
      FamilyPreparation.index (fun _ => Fin 3) is a = ⟨j,k⟩ := by
  induction is with
  | nil => simp at mem
  | cons w tail ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨.inl k,rfl⟩
    · obtain ⟨a,ha⟩ := ih mem
      exact ⟨.inr a,ha⟩

theorem program_action (u : ℕ) (positive : 0 < probes u) (ψ : Ket (Frame u)) :
    run (program u positive) ψ = ψ ∘ (move u positive).symm := by
  apply Manuscript.Classical.run_pullback_of_basis
  intro x
  have basisAction : run (program u positive) (basis x) = basis (move u positive x) := by
    unfold program
    apply Exact.PlacedReversibleRows.run_basis
    · intro j
      rw [localProgram,toffoliLayers_basis]
      apply congrArg basis
      funext k
      exact (ShorManySumRadixFlagBank.rowPermutation_on (smallPorts u positive)
        (fun _ => flipPerm) x j k).symm
    · intro q
      apply Eq.symm
      apply move_off
      rintro ⟨⟨j,k⟩,same⟩
      obtain ⟨a,ha⟩ := index_exists (u := u) (List.finRange (count u)) j k (List.mem_finRange j)
      apply q.property
      refine ⟨a,?_⟩
      change smallPorts u positive (FamilyPreparation.index _ _ a) = _
      rwa [ha]
  rw [basisAction]
  funext y
  have iff : y = move u positive x ↔ (move u positive).symm y = x :=
    (move u positive).symm_apply_eq.symm
  by_cases h : (move u positive).symm y = x <;> simp [basis,Function.comp_apply,iff,h]

private abbrev N := smallQuery
private abbrev arithmetic := Query.arithAt

private def allPositive (s : Bool) : Query :=
  arithmetic .mul (arithmetic .add (sourceArity s) (N 1)) (sourceArity s)

private def siteCount (s : Bool) : Query :=
  arithmetic .add (allPositive s)
    (arithmetic .div (arithmetic .add (sourceArity s) (N 1)) (N 2))

private theorem siteCount_eval (s : Bool) (src : Source) (i : ℕ) :
    (siteCount s).eval src.tape i = count (arity (rows s src)) := by
  simp [siteCount,allPositive,Query.eval,Arith.eval,sourceArity_eval,N,smallQuery_eval]

private def testAt (s : Bool) (j : Query) : Query :=
  chooseQuery (lessQuery j (allPositive s)) (arithmetic .div j (sourceArity s))
    (arithmetic .add (arithmetic .mul (N 2) (arithmetic .sub j (allPositive s))) (N 1))

private def rowAt (s : Bool) (j : Query) : Query :=
  chooseQuery (lessQuery j (allPositive s))
    (arithmetic .add (arithmetic .mod j (sourceArity s)) (N 1)) (N 0)

private theorem testAt_eval (s : Bool) (src : Source) (j : Query) (i : ℕ) :
    (testAt s j).eval src.tape i = (ordinal (arity (rows s src)) (j.eval src.tape i)).1 := by
  unfold testAt
  rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _)]
  rw [lessQuery_eval]
  simp only [allPositive,Query.eval,Arith.eval,sourceArity_eval,N,smallQuery_eval]
  by_cases h : j.eval src.tape i < (arity (rows s src)+1)*arity (rows s src)
  · simp only [ordinal,ite_eq_left h,decide_eq_true h,Bool.toNat_true,ite_true]
  · simp only [ordinal,ite_eq_right h,decide_eq_false h,Bool.toNat_false,
      Nat.zero_ne_one,ite_false]

private theorem rowAt_eval (s : Bool) (src : Source) (j : Query) (i : ℕ) :
    (rowAt s j).eval src.tape i = (ordinal (arity (rows s src)) (j.eval src.tape i)).2 := by
  unfold rowAt
  rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _)]
  rw [lessQuery_eval]
  simp only [allPositive,Query.eval,Arith.eval,sourceArity_eval,N,smallQuery_eval]
  by_cases h : j.eval src.tape i < (arity (rows s src)+1)*arity (rows s src)
  · simp only [ordinal,ite_eq_left h,decide_eq_true h,Bool.toNat_true,ite_true]
  · simp only [ordinal,ite_eq_right h,decide_eq_false h,Bool.toNat_false,
      Nat.zero_ne_one,ite_false]

private def dataWidth (s : Bool) : Query :=
  arithmetic .add (ShorManySumRadixFlagScatter.controlCount s) (ShorManySumRadixFlagScatter.copyCount s)

private def fullWidth (s : Bool) : Query :=
  arithmetic .add (dataWidth s)
    (arithmetic .mul (ShorManySumRadixFlagScatter.siteCount s) (ShorManySumRadixFlagScatter.siteCount s))

private theorem fullWidth_eval (s : Bool) (src : Source) (i : ℕ) :
    (fullWidth s).eval src.tape i = width (arity (rows s src)) := by
  simp [fullWidth,dataWidth,Query.eval,Arith.eval,
    ShorManySumRadixFlagScatter.controlCount_eval,ShorManySumRadixFlagScatter.copyCount_eval,
    ShorManySumRadixFlagScatter.siteCount_eval,ShorManySumRadixFlagPrefix.width,onlineWidth,ShorManySumRadixFlagPrefix.seedWidth,
    ShorCountingSeed.width,ShorCountingSeed.side]

private def addressQuery (s : Bool) (j : Query) (k : ℕ) : Query :=
  let t := arithmetic .mul (testAt s j) (ShorManySumRadixFlagScatter.probeCount s)
  let r := rowAt s j
  if k < 2 then
    arithmetic .add (arithmetic .add (ShorManySumRadixFlagScatter.controlCount s)
      (arithmetic .mul (N 2) (arithmetic .add
        (arithmetic .mul t (arithmetic .add (sourceArity s) (N 1))) r))) (N k)
  else
    arithmetic .add (arithmetic .add (dataWidth s)
      (arithmetic .mul t (ShorManySumRadixFlagScatter.siteCount s)))
      (arithmetic .mul r (ShorManySumRadixFlagScatter.probeCount s))

private theorem addressQuery_eval (s : Bool) (src : Source) (j : Query) (k i : ℕ) :
    (addressQuery s j k).eval src.tape i = siteAddress (arity (rows s src)) (j.eval src.tape i) k := by
  unfold addressQuery siteAddress
  split <;> simp [*,arithmetic,Query.eval,Arith.eval,dataWidth,onlineWidth,testAt_eval,rowAt_eval,
    ShorManySumRadixFlagScatter.controlCount_eval,ShorManySumRadixFlagScatter.copyCount_eval,
    ShorManySumRadixFlagScatter.probeCount_eval,ShorManySumRadixFlagScatter.siteCount_eval,
    sourceArity_eval,N,smallQuery_eval]

private def wireFields (g : GateCode) : List (Bool × ℕ) :=
  [(false,opcode g),(true,primary g)] ++
    match g with
    | .cnot _ target => [(true,target)]
    | .fanout _ targets => (false,targets.length) :: targets.map (true,·)
    | _ => []

private theorem wireFields_map (g : GateCode) (addr : ℕ → ℕ) :
    (wireFields g).map (fun (move,i) => if move then addr i else i) =
      nativeGateFields (g.mapWires addr) := by
  cases g <;> simp [wireFields,nativeGateFields,opcode,primary,extraFields,GateCode.mapWires,Function.comp_def]

private def template (k : ℕ) := (toffoliCode 0 1 2)[k]?.getD []
private def fields (k : ℕ) := (template k).flatMap wireFields
private def fieldCount (s : Bool) (k : ℕ) : Query := arithmetic .mul (siteCount s) (N (fields k).length)

private def fieldAt (s : Bool) (k : ℕ) : Query :=
  let pos := positionQuery (fieldCount s k).outputDegree
  let site := arithmetic .div pos (N (fields k).length)
  let field := arithmetic .mod pos (N (fields k).length)
  ShorCleanAdder.seek field ((fields k).map fun (move,a) => if move then addressQuery s site a else N a)

private theorem fieldCount_eval (s : Bool) (k : ℕ) (src : Source) (i : ℕ) :
    (fieldCount s k).eval src.tape i = count (arity (rows s src))*(fields k).length := by
  simp [fieldCount,Query.eval,Arith.eval,siteCount_eval,N,smallQuery_eval]

private theorem fieldAt_eval (s : Bool) (k : ℕ) (src : Source)
    (j : Fin (count (arity (rows s src)))) (r : Fin (fields k).length) :
    (fieldAt s k).eval src.tape (j.val*(fields k).length+r.val) =
      let (move,a) := (fields k)[r.val]
      if move then siteAddress (arity (rows s src)) j.val a else a := by
  let F := (fields k).length
  let p := j.val*F+r.val
  have pos : 0 < F := Nat.zero_lt_of_lt r.isLt
  have valid : p < count (arity (rows s src))*F := calc
    _ < (j.val+1)*F := by dsimp [p]; rw [Nat.succ_mul]; exact Nat.add_lt_add_left r.isLt _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
  have room := valid.trans ((fieldCount_eval s k src 0) ▸ (fieldCount s k).eval_lt src.tape 0)
  have atPos := positionQuery_eval _ src.tape p room
  have ds : p/F=j.val ∧ p%F=r.val := by
    dsimp [p]
    rw [Nat.mul_comm j.val F,Nat.mul_add_div pos,Nat.div_eq_of_lt r.isLt,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt r.isLt]
    exact ⟨rfl,rfl⟩
  let site := arithmetic .div (positionQuery (fieldCount s k).outputDegree) (N F)
  let field := arithmetic .mod (positionQuery (fieldCount s k).outputDegree) (N F)
  have first : site.eval src.tape p = j.val := by simp [site,Query.eval,Arith.eval,N,smallQuery_eval,atPos,ds.1]
  have next : field.eval src.tape p = r.val := by simp [field,Query.eval,Arith.eval,N,smallQuery_eval,atPos,ds.2]
  change (ShorCleanAdder.seek field _).eval src.tape p = _
  rw [ShorCleanAdder.seek_eval,next,List.getElem?_map,List.getElem?_eq_getElem r.isLt]
  cases h : (fields k)[r.val] with
  | mk move a =>
    cases move
    · exact smallQuery_eval _ _ _
    · change (addressQuery s site a).eval src.tape p = _
      rw [addressQuery_eval,first]
      rfl

private theorem fields_payload (u k j : ℕ) (fit : k<10) :
    ((fields k).map (fun (move,a) => if move then siteAddress u j a else a)).flatMap putNat =
      ((toffoliCode (siteAddress u j 0) (siteAddress u j 1) (siteAddress u j 2))[k]?.getD []).flatMap putGate := by
  have move : (template k).map (GateCode.mapWires (siteAddress u j)) =
      (toffoliCode (siteAddress u j 0) (siteAddress u j 1) (siteAddress u j 2))[k]?.getD [] := by
    interval_cases k <;> rfl
  rw [← move,fields,List.map_flatMap,List.flatMap_assoc,List.flatMap_map]
  apply List.flatMap_congr
  intro g _
  rw [wireFields_map,nativeGateFields_bytes]

private def clockStream (s : Bool) (k : ℕ) : Transducer :=
  (emitUnary (arithmetic .mul (siteCount s) (N (template k).length))).append
    (unaryBank (fieldCount s k) (fieldAt s k))

private theorem clockStream_output (s : Bool) (src : Source) (k : ℕ) (fit : k<10) :
    (clockStream s k).output src.tape = Input.ofList (putList putGate (clockCode (arity (rows s src)) k)) := by
  let u := arity (rows s src)
  rw [clockStream,Transducer.append_output,emitUnary_output,unaryBank_output,Input.append_ofList]
  have countEq : (arithmetic .mul (siteCount s) (N (template k).length)).eval src.tape 0 =
      (clockCode u k).length := by
    simp only [clockCode,siteCount_eval,Query.eval,Arith.eval,smallQuery_eval,N,u,
      List.length_flatMap,toffoliCode_clock_length,List.map_const',List.length_range,
      List.sum_replicate,Nat.nsmul_eq_mul]
    exact congrArg (count (arity (rows s src))*·) (toffoliCode_clock_length 0 1 2 k)
  rw [countEq,fieldCount_eval,putList,clockCode,ShorManySum.rectangle,List.flatMap_assoc]
  apply congrArg Input.ofList
  have payload (j : ℕ) (hj : j < count u) :
      (List.range (fields k).length).flatMap (fun r => putNat ((fieldAt s k).eval src.tape
        (j*(fields k).length+r))) =
      ((toffoliCode (siteAddress u j 0) (siteAddress u j 1) (siteAddress u j 2))[k]?.getD []).flatMap putGate := by
    rw [← fields_payload u k j fit,← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map]
    have convert : (List.finRange (fields k).length).flatMap
        (fun r => putNat ((fieldAt s k).eval src.tape (j*(fields k).length+r.val))) =
        (List.finRange (fields k).length).flatMap (fun r =>
          let (move,a) := (fields k)[r.val]
          putNat (if move then siteAddress u j a else a)) := by
      apply List.flatMap_congr
      intro r _
      rw [fieldAt_eval s k src ⟨j,hj⟩ r]
    rw [convert]
    conv_rhs => rw [← List.ofFn_getElem (xs := fields k),List.ofFn_eq_map,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro j hj
  exact payload j (List.mem_range.mp hj)

private def emitClocks (s : Bool) (start : ℕ) : ℕ → Transducer
  | 0 => literalTape []
  | k+1 => (clockStream s start).append (emitClocks s (start+1) k)

private theorem emitClocks_output (s : Bool) (src : Source) (start k : ℕ) (fit : start+k≤10) :
    (emitClocks s start k).output src.tape = Input.ofList ((List.range k).flatMap
      (fun i => putList putGate (clockCode (arity (rows s src)) (start+i)))) := by
  induction k generalizing start with
  | zero => exact literalTape_output [] _
  | succ k ih =>
    rw [emitClocks,Transducer.append_output,clockStream_output _ _ _ (by omega),
      ih (start+1) (by omega),Input.append_ofList,List.range_succ_eq_map,
      List.flatMap_cons,List.flatMap_map]
    simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]

/-- Every active lowest-probe row is emitted directly from the
supplied-square source. Neither a gate list nor coefficient advice
is supplied. -/
@[no_expose] def emit (s : Bool) : Transducer :=
  (emitUnary (fullWidth s)).append ((emitUnary (N 10)).append (emitClocks s 0 10))

theorem emit_output (s : Bool) (src : Source) :
    (emit s).output src.tape = Input.ofList (code (arity (rows s src))).bits := by
  rw [emit,Transducer.append_output,Transducer.append_output,emitUnary_output,fullWidth_eval,
    emitUnary_output,smallQuery_eval,emitClocks_output _ _ _ _ (by decide),Input.append_ofList,Input.append_ofList]
  simp [code,bits,putList,List.flatMap_map]

theorem emit_read (s : Bool) (src : Source) (positive : 0 < probes (arity (rows s src))) :
    read ((emit s).output src.tape).toList = some ⟨width (arity (rows s src)),
      program (arity (rows s src)) positive⟩ := by
  rw [emit_output,code_encode _ positive,Input.toList_ofList,read_encode_bits]

theorem emit_workspace (s : Bool) :
    ∃ C, ∀ n, (emit s).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit s).workspaceBits_le⟩


theorem polynomial_width (u : ℕ) : width u ≤ 5*(u+1)^4 := by
  let m := u+1
  have p : probes u ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h : sites u ≤ m^2 := by
    change m*probes u ≤ _
    rw [pow_two]
    exact Nat.mul_le_mul_left _ p
  have c : copies u ≤ 2*m^3 := by
    calc
      _ ≤ m^2*m*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
      _ = _ := by ring
  have seed : ShorManySumRadixFlagPrefix.seedWidth u ≤ m^4 := by
    change sites u * sites u ≤ _
    exact (Nat.mul_le_mul h h).trans_eq (by ring)
  have m4 : m ≤ m^4 := Nat.le_self_pow (by decide) _
  have m2 : m^2 ≤ m^4 := Nat.pow_le_pow_right (by dsimp [m]; omega) (by decide)
  have m3 : m^3 ≤ m^4 := Nat.pow_le_pow_right (by dsimp [m]; omega) (by decide)
  have u4 : u ≤ m^4 := (Nat.le_succ _).trans m4
  change u+sites u+copies u+ShorManySumRadixFlagPrefix.seedWidth u ≤ 5*m^4
  omega

/-- The source read, full phase-one action, and physical resource bounds
of this lowest-probe stage. -/
theorem emit_exact (s : Bool) (src : Source) (positive : 0 < probes (arity (rows s src))) :
    let u := arity (rows s src)
    let p := program u positive
    read ((emit s).output src.tape).toList = some ⟨width u,p⟩ ∧
      depth p = 10 ∧ width u ≤ 5*(u+1)^4 ∧
      ∀ ψ, run p ψ = ψ ∘ (move u positive).symm :=
  ⟨emit_read s src positive,program_depth _ positive,polynomial_width _,program_action _ positive⟩

end DepthReduction.Uniform.ShorFirstProbeTranslation
