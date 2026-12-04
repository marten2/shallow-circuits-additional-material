module

public import DepthReduction.Efficient.FactoryRows

/-! # Returning row factory work to zero

Reverse the Clifford furnishing while leaving the written pointer bits on
fresh output wires. The same seed fanout then erases the private copies.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows

open Circuit TemporaryAnd FamilyPreparation
open Pairing.PreparationUndo

variable {X : Type}

private theorem prepare_reflection :
    reflectionProgram (TemporaryAnd.prepare (L := Empty) (R := Empty)) := by
  rw [TemporaryAnd.prepare]
  apply reflection_append
  · exact reflection_serial (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl|rfl <;> trivial)
  · rw [spreadHadamards]
    apply reflection_parallel reflection_nil
    apply reflection_together
    intro q _
    exact reflection_serial (by
      intro g hg
      obtain rfl := List.mem_singleton.mp hg
      trivial)

theorem treeSetup_reflection (t : AndTree X) : reflectionProgram (TreeSetup.setup t) := by
  induction t with
  | leaf a =>
    change reflectionProgram ([idle, idle] ++ serial [.H ()])
    apply reflection_append
    · intro l hl g hg
      rcases List.mem_cons.mp hl with eq|rest
      · subst l
        exact False.elim (List.not_mem_nil hg)
      · obtain eq := List.mem_singleton.mp rest
        subst l
        exact False.elim (List.not_mem_nil hg)
    · exact reflection_serial (by
        intro g hg
        obtain rfl := List.mem_singleton.mp hg
        trivial)
  | node l r hl hr =>
    change reflectionProgram (setupNode (TreeSetup.setup l) (TreeSetup.setup r))
    unfold setupNode
    apply reflection_rename
    apply reflection_parallel prepare_reflection
    apply reflection_together
    intro _ _
    exact reflection_parallel hl hr

theorem forestSetup_reflection (ts : Trees X) : reflectionProgram (forestSetup ts) :=
  reflection_together _ _ _ (fun t _ => treeSetup_reflection t)

private theorem setupWithPointer_reflection {W : Type} [DecidableEq W]
    (p : Program W) (h : reflectionProgram p) : reflectionProgram (setupWithPointer p) := by
  unfold setupWithPointer
  apply reflection_parallel _ (reflection_parallel h reflection_nil)
  apply reflection_serial
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  trivial

noncomputable def unsetupForest (ts : Trees X) : Program (Forest ts) :=
  reverse (forestSetup ts)

theorem unsetupForest_exact (x : X → Bool) (ts : Trees X) :
    run (unsetupForest ts) (forestInput x ts) = forestRaw x ts := by
  rw [← forest_setup_exact x ts]
  exact reverse_undo _ (forestSetup_reflection ts) _

noncomputable def unsetupPhase (ts : Trees X) : Program (WriteWire ts) :=
  reverse (setupWithPointer (forestSetup ts))

theorem unsetupPhase_exact (x : X → Bool) (ts : Trees X) :
    run (unsetupPhase ts) (writeInput x ts) = barePort (forestRaw x ts) emptyKet false := by
  rw [writeInput, ← forest_setup_exact x ts, ← setup_with_pointer_exact]
  exact reverse_undo _ (setupWithPointer_reflection _ (forestSetup_reflection ts)) _

noncomputable def unsetupWrite (ts : Trees X) : Program (WriteWire ts) :=
  withData (unsetupForest ts)

theorem unsetupWrite_exact (x : X → Bool) (ts : Trees X) :
    run (unsetupWrite ts) (writeOutput x ts) = barePort (forestRaw x ts) emptyKet (value x ts) := by
  rw [unsetupWrite, writeOutput, withData_bare, unsetupForest_exact]

noncomputable def unsetupBank : (ps ws : Polys X) → Program (WriteBank (ps ++ ws))
  | [], ws => runTogether WriteWire unsetupWrite ws
  | ts :: ps, ws => parallel (unsetupPhase ts) (unsetupBank ps ws)

noncomputable def unsetup (ps ws : Polys X) : Program (Work ps ws) :=
  parallel ([] : Program (PhaseBank ([] : Trees X))) (unsetupBank ps ws)

def rowWord (x : X → Bool) (ts : Trees X) (bit : Bool) : WriteWire ts → Bool :=
  Sum.elim (fun _ => bit)
    (Sum.elim (fun w => TreeSetup.assignment x (index Tree.Wires ts w).1 (index Tree.Wires ts w).2)
      (fun _ => false))

private theorem bare_row_basis (x : X → Bool) (ts : Trees X) (b : Bool) :
    barePort (forestRaw x ts) emptyKet b = NativeBank.basis (rowWord x ts b) := by
  have basisBit : (fun z : Unit → Bool => bitBasis b (z ())) = NativeBank.basis (fun _ => b) := by
    funext z
    classical
    have key : z () = b ↔ z = fun _ => b :=
      ⟨fun h => funext fun ⟨⟩ => h, fun h => congrFun h ()⟩
    simp [bitBasis, NativeBank.basis, key]
  have emptyBasis : emptyKet = NativeBank.basis (fun _ => false) := by
    funext z
    classical
    have e : z = fun _ => false := funext fun i => nomatch i
    simp [emptyKet, NativeBank.basis, e]
  have forestBasis : forestRaw x ts = NativeBank.basis (fun w =>
      TreeSetup.assignment x (index Tree.Wires ts w).1 (index Tree.Wires ts w).2) := by
    rw [forestRaw, show TreeSetup.raw x = (fun t => NativeBank.basis (TreeSetup.assignment x t)) from
      funext (TreeSetup.raw_basis x)]
    exact product_basis Tree.Wires (fun w => TreeSetup.assignment x w.1 w.2) ts
  rw [barePort, basisBit, emptyBasis, forestBasis, ← NativeBank.tensor_basis, ← NativeBank.tensor_basis]
  rfl

def bankWord (x : X → Bool) : (ps ws : Polys X) → WriteBank (ps ++ ws) → Bool
  | [], ws, w => rowWord x (index WriteWire ws w).1 (value x (index WriteWire ws w).1)
      (index WriteWire ws w).2
  | ts :: _ps, _ws, .inl w => rowWord x ts false w
  | _ :: ps, ws, .inr w => bankWord x ps ws w

def workWord (x : X → Bool) (ps ws : Polys X) : Work ps ws → Bool :=
  Sum.elim (fun _ => false) (bankWord x ps ws)

private theorem unsetup_bank_exact (x : X → Bool) (ps ws : Polys X) :
    run (unsetupBank ps ws) (outBank x ps ws) = NativeBank.basis (bankWord x ps ws) := by
  induction ps with
  | nil =>
    simp only [unsetupBank, outBank, runTogether_exact, unsetupWrite_exact, bare_row_basis]
    exact product_basis WriteWire (fun q => rowWord x q.1 (value x q.1) q.2) ws
  | cons ts ps ih =>
    change run (parallel (unsetupPhase ts) (unsetupBank ps ws))
      (tensor (writeInput x ts) (outBank x ps ws)) = _
    rw [parallel_run, unsetupPhase_exact, bare_row_basis, ih, ← NativeBank.tensor_basis]
    congr 1
    funext w
    cases w <;> rfl

theorem unsetup_exact (x : X → Bool) (ps ws : Polys X) :
    run (unsetup ps ws) (output x ps ws) = NativeBank.basis (workWord x ps ws) := by
  rw [unsetup, output, parallel_run, run_nil, unsetup_bank_exact]
  have b : blank X = NativeBank.basis (fun _ => false) := by
    funext z
    classical
    have e : z = fun _ => false := funext fun w => nomatch w
    simp [blank, NativeBank.basis, e]
  rw [b, ← NativeBank.tensor_basis]
  rfl

theorem unsetup_depth (ps ws : Polys X) : depth (unsetup ps ws) ≤ 3 := by
  rw [unsetup, parallel_depth]
  apply max_le (Nat.zero_le _)
  induction ps with
  | nil =>
    apply runTogether_depth
    intro ts _
    rw [unsetupWrite, withData_depth, unsetupForest, reverse_depth]
    exact forest_setup_depth ts
  | cons ts ps ih =>
    change depth (parallel (unsetupPhase ts) (unsetupBank ps ws)) ≤ 3
    rw [parallel_depth, unsetupPhase, reverse_depth]
    exact max_le (setup_with_pointer_depth _ (forest_setup_depth ts)) ih

variable [Fintype X] [DecidableEq X]

noncomputable def cleanup (ps ws : Polys X) : Program (X ⊕ Work ps ws) :=
  parallel [] (unsetup ps ws) ++ [copyLiterals [] (ps ++ ws)]

def cleared (x : X → Bool) (ps ws : Polys X) : X ⊕ Work ps ws → Bool :=
  Scatter.copyWord (workOrigin [] (ps ++ ws)) (Sum.elim x (workWord x ps ws))

theorem cleanup_exact (x : X → Bool) (ps ws : Polys X) :
    run (cleanup ps ws) (tensor (NativeBank.basis x) (output x ps ws)) =
      NativeBank.basis (cleared x ps ws) := by
  rw [cleanup, run_append, parallel_run, run_nil, unsetup_exact, ← NativeBank.tensor_basis]
  funext y
  rw [run_singleton, copyLiterals, Scatter.layer_act]
  have e := Scatter.copy_twice (workOrigin [] (ps ++ ws))
  have h : Scatter.copyWord (workOrigin [] (ps ++ ws)) y = Sum.elim x (workWord x ps ws) ↔
      y = cleared x ps ws :=
    ⟨fun h => by rw [← e y, h, cleared], fun h => by rw [h, cleared, e]⟩
  classical
  simp [NativeBank.basis, h]

theorem cleanup_depth (ps ws : Polys X) : depth (cleanup ps ws) ≤ 4 := by
  have h := unsetup_depth ps ws
  simp only [cleanup, depth, List.length_append, List.length_singleton]
  change depth (parallel ([] : Program X) (unsetup ps ws)) + 1 ≤ 4
  rw [parallel_depth]
  exact Nat.add_le_add_right (max_le (Nat.zero_le _) h) _

/-- The only surviving factory work wires are the designated write pointers. -/
def writeBits (x : X → Bool) : (ps ws : Polys X) → WriteBank (ps ++ ws) → Bool
  | [], ws, w =>
    let q := index WriteWire ws w
    match q.2 with
    | .inl _ => value x q.1
    | .inr _ => false
  | _ :: _ps, _ws, .inl _ => false
  | _ :: ps, ws, .inr w => writeBits x ps ws w

omit [Fintype X] [DecidableEq X] in
private theorem bank_clear (x : X → Bool) (ps ws : Polys X) (w : WriteBank (ps ++ ws)) :
    xor (bankWord x ps ws w) (((workOrigin [] (ps ++ ws) (.inr w)).map x).getD false) =
      writeBits x ps ws w := by
  induction ps with
  | nil =>
    cases eq : (index WriteWire ws w).2 with
    | inl p => simp [bankWord, writeBits, workOrigin, rowWord, eq]
    | inr p => cases p <;> simp [bankWord, writeBits, workOrigin, rowWord, eq, TreeSetup.assignment]
  | cons ts ps ih =>
    cases w with
    | inl w =>
      rcases w with a|(f|e)
      · rfl
      · change xor (TreeSetup.assignment x (index Tree.Wires ts f).1 (index Tree.Wires ts f).2)
          (TreeSetup.assignment x (index Tree.Wires ts f).1 (index Tree.Wires ts f).2) = false
        exact Bool.xor_self _
      · exact nomatch e
    | inr w => exact ih w

omit [Fintype X] [DecidableEq X] in
theorem cleared_eq (x : X → Bool) (ps ws : Polys X) :
    cleared x ps ws = Sum.elim x (Sum.elim (fun _ => false) (writeBits x ps ws)) := by
  funext w
  rcases w with _|w
  · rfl
  · cases w with
    | inl w => exact nomatch w
    | inr w => exact bank_clear x ps ws w

noncomputable def finish (ps ws : Polys X) : Program (X ⊕ Work ps ws) :=
  tail ps ws ++ cleanup ps ws

theorem finish_depth (ps ws : Polys X) (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    depth (finish ps ws) ≤ 6 := by
  have ht := tail_depth ps ws h
  have hc := cleanup_depth ps ws
  simp only [finish, depth, List.length_append] at *
  omega

theorem finish_exact (ψ : Ket X) (ps ws : Polys X) :
    run (finish ps ws) (run (leading ps ws) (cleanInput ψ)) =
      ∑ x : X → Bool, (ψ x * eighthRoot ^ power x ps) •
        NativeBank.basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x ps ws))) := by
  classical
  rw [finish, run_append, Rows.exact, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, linearRun_apply, cleanup_exact, cleared_eq]

end DepthReduction.Efficient.Factory.Schedule.Rows
