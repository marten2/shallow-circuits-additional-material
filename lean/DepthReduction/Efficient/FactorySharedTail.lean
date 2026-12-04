module

public import DepthReduction.Efficient.ConjugateFactoryPlaced
public import DepthReduction.Efficient.FactoryFusedRows

/-! # Conjugate factory prefixes sharing a physical Clifford tail -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases.SharedTail

open Circuit NativeBank TemporaryAnd FamilyPreparation
open Pairing.PreparationUndo

noncomputable section

local instance sharedSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance sharedSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

/-- An unused phase pointer still goes through the same read and un-read. -/
def maskedPhase {X : Type} (active : Bool) (ts : Trees X) : Program (WriteWire ts) :=
  serial [fan (forestMask ts) (fun _ => false) readQuery, had] ++
    [TemporaryAnd.phaseClock active] ++ serial [had, fan (forestMask ts) (fun _ => false) readQuery]

private theorem masked_phase_exact {X : Type} (active : Bool) (x : X → Bool) (ts : Trees X) :
    run (maskedPhase active ts) (localLoaded (forestOutput x ts) emptyKet false) =
      eighthRoot ^ (if active then (value x ts).toNat else 0) •
        localLoaded (forestOutput x ts) emptyKet false := by
  cases active
  · let p : Program (WriteWire ts) := serial [fan (forestMask ts) (fun _ => false) readQuery, had]
    have hp : reflectionProgram p := by
      apply reflection_serial
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> trivial
    have h : maskedPhase false ts = p ++ [idle] ++ reverse p := rfl
    rw [h, run_append, run_append, run_singleton, show (idle : Layer (WriteWire ts)).gates = [] from rfl,
      sweep_nil, reverse_undo p hp]
    simp
  · exact phase_exact x ts

def maskedPower {X : Type} (x : X → Bool) : Polys X → List Bool → ℕ
  | [], _ => 0
  | ts :: ps, mask =>
    (if mask.headD true then (value x ts).toNat else 0) + maskedPower x ps mask.tail

def maskedBank {X : Type} : (ps ws : Polys X) → List Bool → Program (WriteBank (ps ++ ws))
  | [], ws, _ => runTogether WriteWire writeCenter ws
  | ts :: ps, ws, mask => parallel (maskedPhase (mask.headD true) ts) (maskedBank ps ws mask.tail)

def maskedCenter {X : Type} (ps ws : Polys X) (mask : List Bool) : Program (Rows.Work ps ws) :=
  parallel ([] : Program (PhaseBank ([] : Trees X))) (maskedBank ps ws mask)

private theorem masked_bank_exact {X : Type} (x : X → Bool) (ps ws : Polys X) (mask : List Bool) :
    run (maskedBank ps ws mask)
        (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) (ps ++ ws)) =
      eighthRoot ^ maskedPower x ps mask • midBank x ps ws := by
  induction ps generalizing mask with
  | nil =>
    simp only [maskedBank, List.nil_append, runTogether_exact, write_center_exact, midBank, maskedPower,
      pow_zero, one_smul]
  | cons ts ps ih =>
    change run (parallel (maskedPhase (mask.headD true) ts) (maskedBank ps ws mask.tail))
        (tensor (localLoaded (forestOutput x ts) emptyKet false)
          (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) (ps ++ ws))) =
      eighthRoot ^ (_ + maskedPower x ps mask.tail) •
        tensor (localLoaded (forestOutput x ts) emptyKet false) (midBank x ps ws)
    rw [parallel_run, masked_phase_exact, ih, pow_add]
    funext y
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    ring

theorem masked_center_exact {X : Type} (x : X → Bool) (ps ws : Polys X) (mask : List Bool) :
    run (maskedCenter ps ws mask) (Schedule.middleInput x [] (ps ++ ws)) =
      eighthRoot ^ maskedPower x ps mask • tensor (blank X) (midBank x ps ws) := by
  rw [maskedCenter, Schedule.middleInput, parallel_run, run_nil, masked_bank_exact]
  funext y
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  change 1 * (_ * _) = _ * (1 * _)
  simp only [one_mul]

theorem masked_center_depth {X : Type} (ps ws : Polys X) (mask : List Bool) :
    depth (maskedCenter ps ws mask) ≤ 5 := by
  rw [maskedCenter, parallel_depth]
  apply max_le (Nat.zero_le _)
  induction ps generalizing mask with
  | nil =>
    exact runTogether_depth _ _ _ _ (fun ts _ => (writePointer_depth (forestMask ts)).le.trans (by decide))
  | cons ts ps ih =>
    change depth (parallel (maskedPhase (mask.headD true) ts) (maskedBank ps ws mask.tail)) ≤ 5
    rw [parallel_depth]
    exact max_le (Nat.le_refl 5) (ih _)

def maskedLeading {X : Type} [Fintype X] [DecidableEq X] (seed : Layer X) (ps ws : Polys X)
    (mask : List Bool) : Program (X ⊕ Rows.Work ps ws) :=
  LeafFusion.leadingWithCenter seed ps ws (maskedCenter ps ws mask)

theorem masked_leading_depth {X : Type} [Fintype X] [DecidableEq X] (seed : Layer X) (ps ws : Polys X)
    (mask : List Bool) (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    depth (maskedLeading seed ps ws mask) ≤ 35 :=
  LeafFusion.leading_with_center_depth seed ps ws _ (masked_center_depth ps ws mask) h

private theorem masked_program_exact {X : Type} (x : X → Bool) (ps ws : Polys X) (mask : List Bool) :
    run (setup [] (ps ++ ws) ++ up [] (ps ++ ws) ++ maskedCenter ps ws mask ++ down [] (ps ++ ws))
      (basis fun w => ((workOrigin [] (ps ++ ws) w).map x).getD false) =
      eighthRoot ^ maskedPower x ps mask • output x ps ws := by
  rw [← raw_state_basis, run_append, run_append, run_append, initialize_exact, up_exact, masked_center_exact,
    ← linearRun_apply, map_smul, linearRun_apply, down_exact]

private theorem masked_full_run {X : Type} [Fintype X] [DecidableEq X] (seed : Layer X)
    (ps ws : Polys X) (mask : List Bool) (ψ : Ket (X ⊕ Rows.Work ps ws))
    (φ : Ket X) (h : run (parallel [seed] []) ψ = cleanInput φ) :
    run (finish ps ws) (run (maskedLeading seed ps ws mask) ψ) =
      run (cleanup ps ws) (run (parallel ([] : Program X)
        (setup [] (ps ++ ws) ++ up [] (ps ++ ws) ++ maskedCenter ps ws mask ++ down [] (ps ++ ws)))
        (run [copyLiterals [] (ps ++ ws)] (run (parallel [seed] []) ψ))) := by
  have pad (p q : Program (Rows.Work ps ws)) :
      parallel ([] : Program X) (p ++ q) = parallel [] p ++ parallel [] q := by simp [parallel]
  rw [maskedLeading, LeafFusion.leading_with_center_exact seed ps ws _ ψ φ h,
    LeafFusion.initializeWith, run_append, SeedClock.copy_on_second_clock seed (copyLiterals [] (ps ++ ws))
    (setup [] (ps ++ ws)) (copy_separate [] (ps ++ ws)) (SeedClock.copy_second [] (ps ++ ws)),
    merge_head_run, finish, run_append, Rows.tail, copiedTail, Schedule.tail]
  rw [← run_append (parallel ([] : Program X)
    (up [] (ps ++ ws) ++ maskedCenter ps ws mask ++ (down [] (ps ++ ws)).take 13))
    (parallel [] ((down [] (ps ++ ws)).drop 13)), ← pad]
  rw [List.append_assoc, List.take_append_drop]
  simp only [pad, run_append, run_cons, run_nil]

private theorem masked_finish_exact {X : Type} [Fintype X] [DecidableEq X]
    (seed : Layer X) (ps ws : Polys X) (mask : List Bool) (ψ : Ket (X ⊕ Rows.Work ps ws))
    (φ : Ket X) (h : run (parallel [seed] []) ψ = cleanInput φ) :
    run (finish ps ws) (run (maskedLeading seed ps ws mask) ψ) =
      ∑ x : X → Bool, (φ x * eighthRoot ^ maskedPower x ps mask) •
        basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x ps ws))) := by
  classical
  rw [masked_full_run seed ps ws mask ψ φ h, h]
  have expand : cleanInput (A := Rows.Work ps ws) φ =
      ∑ x : X → Bool, φ x • basis (Sum.elim x (fun _ => false)) := by
    funext y
    simp only [tensor_basis, clean_tensor, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    simp [basis, mul_ite]
  rw [expand, ← run_append, ← run_append, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, linearRun_apply, run_append, run_append, copy_literals_exact,
    parallel_run, run_nil, masked_program_exact]
  have pull : tensor (basis x)
      (eighthRoot ^ maskedPower x ps mask • output x ps ws) =
      eighthRoot ^ maskedPower x ps mask • tensor (basis x) (output x ps ws) := by
    funext y
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    ring
  rw [pull, ← linearRun_apply, map_smul, linearRun_apply, cleanup_exact, cleared_eq, smul_smul]

private theorem first_mask_power {X : Type} (x : X → Bool) (ps : Polys X) :
    maskedPower x (replicateRows ps) (ps.flatMap fun _ => [true, false, false, false, false, false, false]) =
      power x ps := by
  induction ps with
  | nil => rfl
  | cons ts ps ih =>
    simp only [replicateRows, List.flatMap_cons, List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, maskedPower, List.headD_cons, List.tail_cons, ite_true, Bool.false_eq_true,
      ite_false, Nat.zero_add] at ih ⊢
    rw [ih]
    rfl

abbrev Work (k : ℕ) := NegativeWork k
abbrev Register (k : ℕ) := NegativeRegister k

def positivePrefix (k : ℕ) : Program (Register k) :=
  placeRows k (negativePhases k) (maskedLeading SignedCube.uniformLayer (negativePhases k) (codedWrites k)
    ((codedPhases k).flatMap fun _ => [true, false, false, false, false, false, false]))

def negativePrefix (k : ℕ) : Program (Register k) :=
  placeRows k (negativePhases k) (LeafFusion.leadingWithCenter SignedCube.uniformLayer
    (negativePhases k) (codedWrites k) (Rows.center (negativePhases k) (codedWrites k)))

def commonTail (k : ℕ) : Program (Register k) :=
  exterior k (negativePhases k)

theorem positive_prefix_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : depth (positivePrefix k) ≤ 35 := by
  rw [positivePrefix, place_depth]
  exact masked_leading_depth _ _ _ _ (negative_height k lo hi)

theorem negative_prefix_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : depth (negativePrefix k) ≤ 35 := by
  rw [negativePrefix, place_depth]
  exact LeafFusion.leading_with_center_depth _ _ _ _ (Rows.center_depth _ _) (negative_height k lo hi)

theorem common_tail_clifford (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    GeneralClifford.IsClifford (commonTail k) :=
  exterior_clifford k _ (negative_height k lo hi)

private theorem zero_tensor {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  rw [← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem relabel_zero {A B : Type} (e : A ≃ B) :
    relabel e (basis (fun _ : A => false)) = basis (fun _ : B => false) := by
  classical
  funext y
  have key : y ∘ e = (fun _ => false) ↔ y = (fun _ => false) := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (e.symm i)
    · intro h
      rw [h]
      rfl
  simp [relabel, basis, key]

theorem negative_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (negativePrefix (k+1) ++ commonTail (k+1)) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k+1) => false))
        (conjKet (siteState (codedAmplitude k (Encoded.normalization k)))))
        (basis (fun _ : Work (k+1) => false)) := by
  let actual := k+1
  let ps := negativePhases actual
  let ws := codedWrites actual
  have seed :
      run (parallel [SignedCube.uniformLayer] ([] : Program (Rows.Work ps ws)))
        (basis (fun _ : Seed actual ⊕ Rows.Work ps ws => false)) =
        cleanInput (fun _ => Slots.scale ^ Fintype.card (Seed actual)) := by
    rw [← zero_tensor, parallel_run, run_nil, ← clean_tensor]
    congr 1
    funext x
    exact SignedCube.uniform_action x
  have init : relabel (rowLayout actual ps)
      (tensor (basis (fun _ : Seed actual ⊕ Rows.Work ps ws => false))
        (basis (fun _ : DecoderWork actual => false))) = basis (fun _ => false) := by
    rw [zero_tensor, relabel_zero]
  have same : run (negativePrefix actual) (basis fun _ => false) =
      run (phasePrefix actual ps) (basis fun _ => false) := by
    rw [negativePrefix, phasePrefix, ← init, place_exact, place_exact,
      LeafFusion.leading_with_center_exact _ _ _ _ _ _ seed]
    rfl
  rw [run_append, same, ← run_append]
  change run (phasePrefix actual ps ++ exterior actual ps) (basis fun _ => false) = _
  rw [← prepare_split]
  exact WithPhases.negative_exact k lo

private theorem place_append (k : ℕ) (ps : Polys (Seed k)) (p q : Program (Seed k ⊕ FactoryWorkFor k ps)) :
    placeRows k ps (p ++ q) = placeRows k ps p ++ placeRows k ps q := by
  have h (u : Program (Seed k ⊕ FactoryWorkFor k ps)) :
      parallel u ([] : Program (DecoderWork k)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [placeRows, h, List.map_append]

private def maskFor (k : ℕ) : List Bool :=
  (codedPhases k).flatMap fun _ => [true, false, false, false, false, false, false]

set_option maxHeartbeats 700000 in
private theorem positive_logical (k : ℕ) :
    run (positivePrefix k ++ commonTail k) (basis fun _ => false) =
      tensor (logical k (codedPhases k)) (basis (fun _ : Work k => false)) := by
  let ps := negativePhases k
  let ws := codedWrites k
  let q := maskedLeading SignedCube.uniformLayer ps ws (maskFor k) ++ finish ps ws
  let start := basis (fun _ : Seed k ⊕ FactoryWorkFor k ps => false)
  have prefix_action : run q start =
      ∑ x : Seed k → Bool, (Slots.scale ^ Fintype.card (Seed k) * eighthRoot ^ power x (codedPhases k)) •
        basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x ps ws))) := by
    have seed : run (parallel [SignedCube.uniformLayer] ([] : Program (FactoryWorkFor k ps))) start =
        cleanInput (fun _ => Slots.scale ^ Fintype.card (Seed k)) := by
      rw [show start = tensor (basis (fun _ : Seed k => false))
        (basis (fun _ : FactoryWorkFor k ps => false)) from zero_tensor.symm]
      rw [parallel_run, run_nil, ← clean_tensor]
      congr 1
      funext x
      exact SignedCube.uniform_action x
    change run (maskedLeading SignedCube.uniformLayer ps ws (maskFor k) ++ finish ps ws) start = _
    rw [run_append, masked_finish_exact _ _ _ _ _ _ seed]
    simp only [ps, ws, negativePhases, maskFor, first_mask_power]
  have initial : relabel (rowLayout k ps)
       (tensor start (basis (fun _ : DecoderWork k => false))) = basis (fun _ => false) := by
    change relabel (rowLayout k ps) (tensor (basis (fun _ => false)) (basis (fun _ => false))) = _
    rw [zero_tensor, relabel_zero]
  have split : positivePrefix k ++ commonTail k =
      placeRows k ps q ++ (correct k ps ++ erase k ps) := by
    simp only [positivePrefix, commonTail, exterior, q, ps, ws, maskFor, place_append, List.append_assoc]
  rw [← initial, split, run_append, place_exact, prefix_action]
  have port_sum (f : (Seed k → Bool) → Ket (Seed k ⊕ FactoryWorkFor k ps)) :
      relabel (rowLayout k ps) (tensor (∑ x, f x) (basis (fun _ : DecoderWork k => false))) =
        ∑ x : Seed k → Bool, relabel (rowLayout k ps) (tensor (f x) (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp [relabel, tensor, Finset.sum_apply, Finset.sum_mul]
  rw [port_sum, ← linearRun_apply, map_sum]
  have expand : tensor (logical k (codedPhases k)) (basis (fun _ : Work k => false)) =
      ∑ x : Seed k → Bool, (Slots.scale ^ Fintype.card (Seed k) * eighthRoot ^ power x (codedPhases k)) •
        tensor (basis (ResourceEncoding.outputWord (A := Seed k) (CodeSeed.controlledEncode k x)))
          (basis (fun _ : Work k => false)) := by
    funext w
    simp [logical, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [expand]
  apply Finset.sum_congr rfl
  intro x _
  have scalar (c : ℂ) (φ : Ket (Seed k ⊕ FactoryWorkFor k ps)) :
      relabel (rowLayout k ps) (tensor (c • φ) (basis (fun _ : DecoderWork k => false))) =
        c • relabel (rowLayout k ps) (tensor φ (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp [relabel, tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [scalar, map_smul, linearRun_apply, word_placed, run_append, correct_basis, erase_basis]

theorem positive_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (positivePrefix (k+1) ++ commonTail (k+1)) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k+1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))))
        (basis (fun _ : Work (k+1) => false)) := by
  rw [positive_logical]
  congr 1
  have h := WithPhases.positive_exact k lo
  rw [prepare_logical] at h
  funext y
  let z := fun _ : WorkFor (k+1) (codedPhases (k+1)) => false
  have e := congrFun h (Sum.elim y z)
  change logical (k+1) (codedPhases (k+1)) y * basis z z =
    tensor (basis (fun _ : Seed (k+1) => false)) (siteState (codedAmplitude k (Encoded.normalization k))) y *
      basis z z at e
  have bz : basis z z = 1 := by classical simp [basis]
  simpa only [bz, mul_one] using e

private theorem reverse_append {W : Type} [DecidableEq W] (p q : Program W) :
    reverse (p ++ q) = reverse q ++ reverse p := by
  simp only [reverse, List.reverse_append, List.map_append]

private theorem reverse_undo_of_real_basis {W : Type} [Fintype W] [DecidableEq W] (p : Program W)
    (h : ∀ x, conjKet (run p (basis x)) = run p (basis x)) : Undoes p (reverse p) := by
  classical
  intro ψ
  have expand : ψ = ∑ x, ψ x • basis x := by
    funext y
    simp [basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have act (x : W → Bool) : run (p ++ reverse p) (basis x) = basis x := by
    rw [run_append]
    simpa only [h x, conjKet_basis] using reverse_conj_undo p (basis x)
  rw [← run_append, ← linearRun_apply]
  conv_lhs => arg 2; rw [expand]
  conv_rhs => rw [expand]
  simp only [map_sum, map_smul, linearRun_apply, act]

private theorem correct_undo (k : ℕ) (ps : Polys (Seed k)) : Undoes (correct k ps) (reverse (correct k ps)) := by
  apply reverse_undo_of_real_basis
  intro x
  have split :
      basis x = tensor (tensor (basis fun s => x (.inl (.inl s))) (basis fun s => x (.inl (.inr s))))
          (basis fun w => x (.inr w)) := by
    rw [← tensor_basis, ← tensor_basis]
    congr 1
    funext w
    rcases w with (w | w) | w <;> rfl
  rw [split, correct, parallel_run, parallel_run, run_nil, run_nil, CodedPlacement.toggle_basis]
  simp only [conjKet_tensor, conjKet_basis]

/-- The affine X correction is real, so transposing the shared Clifford
tail is an exact inverse on all states. -/
theorem common_tail_undo (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    Undoes (commonTail k) (reverse (commonTail k)) := by
  let ps := negativePhases k
  have cleanupReflection : reflectionProgram (placeRows k ps (finish ps (codedWrites k))) :=
    reflection_rename _ (reflection_parallel (Rows.finish_reflection ps _ (negative_height k lo hi)) reflection_nil)
  have eraseReflection : reflectionProgram (erase k ps) :=
    reflection_rename _ (reflection_parallel (FastDecoder.compile_reflection k) reflection_nil)
  unfold commonTail exterior
  rw [reverse_append, reverse_append]
  exact append_undo (append_undo (reverse_undo _ cleanupReflection) (correct_undo _ _))
    (reverse_undo _ eraseReflection)

theorem reverse_common_tail_clifford (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    GeneralClifford.IsClifford (reverse (commonTail k)) := by
  intro l hl g hg i
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  exact common_tail_clifford k lo hi r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

theorem clear_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (reverse (commonTail (k+1)) ++ reverse (negativePrefix (k+1)))
      (tensor (tensor (basis (fun _ : Seed (k+1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))))
        (basis (fun _ : Work (k+1) => false))) =
      basis fun _ => false := by
  rw [← reverse_append]
  apply (reverse_of_conj _ (basis fun _ => false) _ ?_).trans (conjKet_basis _)
  rw [negative_exact k lo, conjKet_tensor, conjKet_tensor, conjKet_basis, conjKet_basis]

/-- The suffix can clear the prefix's state while the Clifford tail and its
inverse are absorbed into the surrounding operations. -/
theorem suffix_undo_prefix (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) :
    run (reverse (negativePrefix (k+1))) (run (positivePrefix (k+1)) (basis fun _ => false)) =
      basis fun _ => false := by
  have cancel := clear_exact k lo
  rw [← positive_exact k lo, run_append, run_append, common_tail_undo _ lo hi] at cancel
  exact cancel

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases.SharedTail
