module

public import DepthReduction.SeedExit
public import DepthReduction.CutKernel

/-! # Execution of the emitted seed banks on the complete physical register

Each scheduled Hadamard crosses its wire once. For specified input and
output words the value read by every bank is consequently determined by
the clock of its wire. The matrix element includes both the Hadamard
entries and the Kronecker deltas for all the unmeasured wires.
-/

@[expose] public section
namespace DepthReduction.Circuit.CutKernel
open Bank Slots NativeBank TerminalChain

variable {W : Type} [DecidableEq W] [Fintype W]

def crossed (time : W → Option ℕ) (j : ℕ) : Finset W :=
  Finset.univ.filter fun w => ((time w).map (fun i => decide (i < j))).getD false = true

def crossing (time : W → Option ℕ) (j : ℕ) : Finset W :=
  Finset.univ.filter fun w => time w = some j

omit [DecidableEq W] in
@[simp] theorem crossed_zero (time : W → Option ℕ) : crossed time 0 = ∅ := by
  ext w; cases h : time w <;> simp [crossed,h]

theorem crossed_succ (time : W → Option ℕ) (j : ℕ) :
    crossed time (j+1) = crossed time j ∪ crossing time j := by
  ext w; cases h : time w <;> simp [crossed,crossing,h]; omega

omit [DecidableEq W] in
theorem crossing_fresh (time : W → Option ℕ) (j : ℕ) : Disjoint (crossing time j) (crossed time j) := by
  apply Finset.disjoint_left.mpr; intro w hw
  have bit := (Finset.mem_filter.mp hw).2
  simp [crossed,bit]

def schedule (time : W → Option ℕ) (j : ℕ) : List (Poly W) → List (Tick W)
  | [] => []
  | p::ps => ⟨p,crossing time j⟩ :: schedule time (j+1) ps

def history (time : W → Option ℕ) (x y : Bits W) (j : ℕ) : List (Poly W) → ℂ
  | [] => 1
  | p::ps => phase (eval p (mix (crossed time j) x y)) * history time x y (j+1) ps

private theorem valid_schedule (time : W → Option ℕ) (j : ℕ) (ps : List (Poly W)) :
    Fresh (crossed time j) (schedule time j ps) := by
  induction ps generalizing j with
  | nil => trivial
  | cons p ps ih => exact ⟨crossing_fresh time j,crossed_succ time j ▸ ih (j+1)⟩

private theorem entry_schedule (time : W → Option ℕ) (j : ℕ) (ps : List (Poly W)) (x y : Bits W) :
    entry (crossed time j) x y (schedule time j ps) =
      history time x y j ps * entries (crossed time (j + ps.length)) x y := by
  induction ps generalizing j with
  | nil => simp [schedule,history,entry]
  | cons p ps ih =>
    simp only [schedule,history,entry,List.length_cons,← crossed_succ,ih,mul_assoc]
    rw [show j + 1 + ps.length = j + (ps.length+1) by omega]

/-- One matrix action for all the diagonal banks and their scheduled cuts.
The formula is valid with additional entangled wires in the same register. -/
theorem scheduled_sum (time : W → Option ℕ) (ps : List (Poly W)) (φ : Ket W) (y : Bits W) :
    execute ((schedule time 0 ps).map Tick.step) φ y =
      ∑ x, φ x * (history time x y 0 ps * entries (crossed time ps.length) x y) := by
  classical
  have basisAction (x : Bits W) := basis_entry (schedule time 0 ps) (by simpa using valid_schedule time 0 ps) x y
  have h (x : Bits W) := entry_schedule time 0 ps x y
  simp only [crossed_zero,Nat.zero_add] at h
  have ex : φ = ∑ x, φ x • basis x := by funext z; simp [basis,Finset.sum_apply,mul_ite]
  calc
    _ = (executeLinear _ (∑ x, φ x • basis x)) y := by rw [← ex,executeLinear_apply]
    _ = _ := by simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,executeLinear_apply,basisAction,h]

end DepthReduction.Circuit.CutKernel

namespace DepthReduction.Seed.Native.Spatial
open Circuit Bank Circuit.CutKernel Circuit.TerminalChain NativeBank

variable (p : Program (Fin n))

def transition : Physical n p.length → Option ℕ
  | .inl _ => none
  | .inr a => match unname _ a with
    | some (.write j _) => some j
    | some (.bell j q ..) => if rotates p j q then some j else none
    | _ => none

theorem transition_at (j : ℕ) (w : Physical n p.length) :
    transition p w = some j ↔ physicalCut p (j+1) w = true := by
  cases w with
  | inl _ => simp [transition,physicalCut]
  | inr a =>
    cases h : unname p.length a with
    | none => simp [transition,physicalCut,h]
    | some w =>
      cases w <;> simp [transition,physicalCut,h]
      all_goals first | exact eq_comm | exact fun _ => eq_comm

noncomputable def values (x : Bits (Physical n p.length)) (w : Wire n) : Bool := by
  classical
  exact if h : Valid p.length w then x (.inr (locate p.length w h)) else false

private theorem values_active (x : Bits (Physical n p.length)) (w : (chain p).Register) :
    values p x w.val = x (.inr (active p w)) := by
  unfold values; rw [dite_eq_left (active_valid p w)]; rfl

def liftBank (b : { b // b ∈ (chain p).banks }) : Poly (Physical n p.length) :=
  ((chain p).restrictBank b).map (List.map fun i => Sum.inr (active p i))

def liftedBanks := (chain p).banks.attach.map (liftBank p)

private theorem eval_map {I J : Type} (f : I → J) (v : Bits J) (ps : Poly I) :
    eval (ps.map (List.map f)) v = eval ps (v ∘ f) := by
  induction ps with
  | nil => rfl
  | cons w ws ih => change xor _ (eval (ws.map _) _) = xor _ (eval ws _); rw [ih]; simp [List.all_map]

theorem lift_eval (b) (x : Bits (Physical n p.length)) : eval (liftBank p b) x = eval b.val (values p x) := by
  rw [liftBank,eval_map,← ActiveChain.restrict_eval (chain p) b (values p x)]
  congr 1; funext i; exact (values_active p x i).symm

noncomputable def scheduledSteps : List (Step (Physical n p.length)) :=
  (schedule (transition p) 0 (liftedBanks p)).map Tick.step

noncomputable def bankFactors (x y : Bits (Physical n p.length)) (j : ℕ) : List (Poly (Wire n)) → ℂ
  | [] => 1
  | b::bs => Slots.phase (eval b (values p (mix (crossed (transition p) j) x y))) * bankFactors x y (j+1) bs

private theorem lifted_history (x y : Bits (Physical n p.length)) (j : ℕ)
    (bs : List {b // b ∈ (chain p).banks}) :
    history (transition p) x y j (bs.map (liftBank p)) = bankFactors p x y j (bs.map Subtype.val) := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    change Slots.phase _ * history _ _ _ _ _ = Slots.phase _ * bankFactors _ _ _ _ _
    rw [lift_eval,ih]; rfl

/-- Direct matrix action of the emitted seed, including the actual physical
basis changes of every rotating station and the final write-only bank. -/
theorem scheduled_amplitude (φ : Ket (Physical n p.length)) (y : Bits (Physical n p.length)) :
    execute (scheduledSteps p) φ y =
      ∑ x, φ x * (bankFactors p x y 0 (emit 0 (fun _ => []) (p.map ofPhysical)) *
        entries (crossed (transition p) (p.length+1)) x y) := by
  rw [scheduledSteps,scheduled_sum]
  simp only [liftedBanks,lifted_history,List.length_map,List.length_attach]
  have len : (chain p).banks.length = p.length + 1 := by simp [chain,emit_length]
  rw [len]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun bs : List (Poly (Wire n)) =>
    φ x * (bankFactors p x y 0 bs * entries (crossed (transition p) (p.length+1)) x y))
    (List.attach_map_subtype_val (chain p).banks)

end DepthReduction.Seed.Native.Spatial
