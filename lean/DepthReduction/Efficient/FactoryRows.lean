module

public import DepthReduction.Efficient.FactoryFront

/-! # Temporary-AND factories for Boolean polynomial rows

Each phase and write output queries the XOR of all roots in its private
forest. The phase pointer receives T only after the full row has been read.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows

open Circuit TemporaryAnd FamilyPreparation
open Pairing.PreparationUndo

variable {X : Type}

abbrev Polys (X : Type) := List (Trees X)

abbrev Work (ps ws : Polys X) := Schedule.Work [] (ps ++ ws)

noncomputable def phase (ts : Trees X) : Program (WriteWire ts) :=
  phasePointer (forestMask ts)

theorem phase_exact (x : X → Bool) (ts : Trees X) :
    run (phase ts) (localLoaded (forestOutput x ts) emptyKet false) =
      eighthRoot ^ (value x ts).toNat • localLoaded (forestOutput x ts) emptyKet false :=
  phasePointer_exact _ _ _ _ (forest_carries x ts)

noncomputable def bankCenter : (ps ws : Polys X) → Program (WriteBank (ps ++ ws))
  | [], ws => runTogether WriteWire writeCenter ws
  | ts :: ps, ws => parallel (phase ts) (bankCenter ps ws)

noncomputable def center (ps ws : Polys X) : Program (Work ps ws) :=
  parallel ([] : Program (PhaseBank ([] : Trees X))) (bankCenter ps ws)

noncomputable def outBank (x : X → Bool) : (ps ws : Polys X) → Ket (WriteBank (ps ++ ws))
  | [], ws => product WriteWire (writeOutput x) ws
  | ts :: ps, ws => tensor (writeInput x ts) (outBank x ps ws)

noncomputable def midBank (x : X → Bool) : (ps ws : Polys X) → Ket (WriteBank (ps ++ ws))
  | [], ws => product WriteWire (fun ts => barePort (forestOutput x ts) emptyKet (value x ts)) ws
  | ts :: ps, ws => tensor (localLoaded (forestOutput x ts) emptyKet false) (midBank x ps ws)

def blank (X : Type) : Ket (PhaseBank ([] : Trees X)) := fun _ => 1

noncomputable def output (x : X → Bool) (ps ws : Polys X) : Ket (Work ps ws) :=
  tensor (blank X) (outBank x ps ws)

def power (x : X → Bool) (ps : Polys X) : ℕ :=
  (ps.map fun ts => (value x ts).toNat).sum

private theorem bank_center_exact (x : X → Bool) (ps ws : Polys X) :
    run (bankCenter ps ws)
        (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) (ps ++ ws)) =
      eighthRoot ^ power x ps • midBank x ps ws := by
  induction ps with
  | nil =>
    simp only [bankCenter, List.nil_append, runTogether_exact, write_center_exact, midBank, power,
      List.map_nil, List.sum_nil, pow_zero, one_smul]
  | cons ts ps ih =>
    change run (parallel (phase ts) (bankCenter ps ws))
        (tensor (localLoaded (forestOutput x ts) emptyKet false)
          (product WriteWire (fun ts => localLoaded (forestOutput x ts) emptyKet false) (ps ++ ws))) =
      eighthRoot ^ ((value x ts).toNat + power x ps) •
        tensor (localLoaded (forestOutput x ts) emptyKet false) (midBank x ps ws)
    rw [parallel_run, phase_exact, ih, pow_add]
    funext y
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    ring

theorem center_exact (x : X → Bool) (ps ws : Polys X) :
    run (center ps ws) (Schedule.middleInput x [] (ps ++ ws)) =
      eighthRoot ^ power x ps • tensor (blank X) (midBank x ps ws) := by
  rw [center, Schedule.middleInput, parallel_run, run_nil, bank_center_exact]
  funext y
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  change 1 * (_ * _) = _ * (1 * _)
  simp only [one_mul]

private theorem bank_down_exact (x : X → Bool) (ps ws : Polys X) :
    run (runTogether WriteWire (fun ts => withData (uncompute ts)) (ps ++ ws))
      (midBank x ps ws) = outBank x ps ws := by
  induction ps with
  | nil =>
    simp only [List.nil_append, midBank, runTogether_exact, withData_bare, uncompute_exact, outBank]
    rfl
  | cons ts ps ih =>
    change run (parallel (withData (uncompute ts))
        (runTogether WriteWire (fun ts => withData (uncompute ts)) (ps ++ ws)))
        (tensor (localLoaded (forestOutput x ts) emptyKet false) (midBank x ps ws)) =
      tensor (localLoaded (forestInput x ts) emptyKet false) (outBank x ps ws)
    rw [parallel_run, withData_loaded, uncompute_exact, ih]

theorem down_exact (x : X → Bool) (ps ws : Polys X) :
    run (down [] (ps ++ ws)) (tensor (blank X) (midBank x ps ws)) = output x ps ws := by
  rw [down, runTogether, parallel_run, run_nil, bank_down_exact, output]

theorem center_depth (ps ws : Polys X) : depth (center ps ws) ≤ 5 := by
  rw [center, parallel_depth]
  apply max_le (Nat.zero_le _)
  induction ps with
  | nil =>
    exact runTogether_depth _ _ _ _ (fun ts _ => (writePointer_depth (forestMask ts)).le.trans (by decide))
  | cons ts ps ih =>
    change depth (parallel (phase ts) (bankCenter ps ws)) ≤ 5
    rw [parallel_depth]
    exact max_le (phasePointer_depth _).le ih

noncomputable def program (ps ws : Polys X) : Program (Work ps ws) :=
  setup [] (ps ++ ws) ++ up [] (ps ++ ws) ++ center ps ws ++ down [] (ps ++ ws)

theorem program_exact (x : X → Bool) (ps ws : Polys X) :
    run (program ps ws) (NativeBank.basis (fun w => ((workOrigin [] (ps ++ ws) w).map x).getD false)) =
      eighthRoot ^ power x ps • output x ps ws := by
  rw [← raw_state_basis, program, run_append, run_append, run_append, initialize_exact,
    up_exact, center_exact, ← linearRun_apply, map_smul, linearRun_apply, down_exact]

section Supplied

variable [Fintype X] [DecidableEq X]

/-- The literal fanout shares the first setup clock. The center of the
schedule applies T to each complete Boolean row and writes the other rows. -/
noncomputable def leading (ps ws : Polys X) : Program (X ⊕ Work ps ws) :=
  mergeHead (copyLiterals [] (ps ++ ws)) (parallel [] (setup [] (ps ++ ws)))
    (copy_separate [] (ps ++ ws)) ++
  parallel [] (up [] (ps ++ ws) ++ center ps ws ++ (down [] (ps ++ ws)).take 13)

noncomputable def tail (ps ws : Polys X) : Program (X ⊕ Work ps ws) :=
  copiedTail [] (ps ++ ws)

theorem leading_depth (ps ws : Polys X) (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    depth (leading ps ws) ≤ 36 := by
  have hs := initialize_depth ([] : Trees X) (ps ++ ws)
  have hu := up_depth [] (ps ++ ws) (by simp) h
  have hm := center_depth ps ws
  have merge {W : Type} [DecidableEq W] (l : Layer W) (p : Program W)
      (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support) :
      depth (mergeHead l p cross) = max 1 (depth p) := by
    cases p <;> simp [mergeHead, depth]
  simp only [leading, show ∀ (p q : Program (X ⊕ Work ps ws)),
    depth (p ++ q) = depth p + depth q from fun p q => List.length_append]
  rw [merge, parallel_depth, parallel_depth]
  simp only [depth, List.length_nil, zero_le, max_eq_right, List.length_append, List.length_take] at *
  omega

omit [Fintype X] in
theorem tail_depth (ps ws : Polys X) (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    depth (tail ps ws) ≤ 2 := by
  rw [tail, copiedTail, parallel_depth]
  exact max_le (Nat.zero_le _) (Schedule.tail_depth [] (ps ++ ws) (by simp) h)

omit [Fintype X] in
theorem tail_clifford (ps ws : Polys X) (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    reflectionProgram (tail ps ws) :=
  reflection_parallel reflection_nil (Schedule.tail_clifford [] (ps ++ ws) (by simp) h)

private theorem fused_run {ps ws : Polys X} (ψ : Ket (X ⊕ Work ps ws)) :
    run (tail ps ws) (run (leading ps ws) ψ) =
      run ([copyLiterals [] (ps ++ ws)] ++ parallel [] (program ps ws)) ψ := by
  have merge {W : Type} [DecidableEq W] (l : Layer W) (p : Program W)
      (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support) (ψ : Ket W) :
      run (mergeHead l p cross) ψ = run (l :: p) ψ := by
    cases p <;> simp [mergeHead, run_cons, sweep_append, idle]
  have append {W : Type} [DecidableEq W] (p q : Program W) :
      parallel ([] : Program X) (p ++ q) = parallel [] p ++ parallel [] q := by
    simp [parallel]
  rw [leading, run_append, merge, tail, copiedTail, Schedule.tail, ← run_append]
  rw [← append, List.append_assoc, List.take_append_drop]
  simp only [program, List.append_assoc, append, run_append, List.singleton_append, run_cons]

/-- The row-XOR factory applies the phases and writes coherently to an
arbitrary input. Its trees and pointers remain available to be unfurnished. -/
theorem exact (ψ : Ket X) (ps ws : Polys X) :
    run (tail ps ws) (run (leading ps ws) (cleanInput ψ)) =
      ∑ x : X → Bool, (ψ x * eighthRoot ^ power x ps) • tensor (NativeBank.basis x) (output x ps ws) := by
  classical
  let basis0 (x : X → Bool) := NativeBank.basis (Sum.elim x (fun _ : Work ps ws => false))
  have expand : cleanInput ψ = ∑ x : X → Bool, ψ x • basis0 x := by
    funext y
    simp only [basis0, NativeBank.tensor_basis, clean_tensor, tensor,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    simp [NativeBank.basis, mul_ite]
  rw [fused_run, expand, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, linearRun_apply, run_append, copy_literals_exact, parallel_run, run_nil, program_exact]
  have move (c : ℂ) (f : Ket X) (g : Ket (Work ps ws)) : tensor f (c • g) = c • tensor f g := by
    funext z
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    ring
  rw [move, smul_smul]

end Supplied

section PolynomialRows

/-- Turn each nonconstant monomial into a balanced private AND tree. -/
def ofPoly (p : Bank.Poly X) : Trees X :=
  p.filterMap fun | [] => none | a :: as => some (AndTree.ofList a as)

/-- The constant coefficient is the parity of the empty monomials. -/
def bias (p : Bank.Poly X) : Bool := Junction.parity (p.map List.isEmpty)

theorem ofPoly_value (x : X → Bool) (p : Bank.Poly X) :
    xor (bias p) (value x (ofPoly p)) = Bank.eval p x := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    cases m with
    | nil =>
      change xor (xor true (bias p)) (value x (ofPoly p)) = xor true (Bank.eval p x)
      rw [Bool.xor_assoc, ih]
    | cons a as =>
      change xor (xor false (bias p)) (xor ((AndTree.ofList a as).all x) (value x (ofPoly p))) =
        xor ((a :: as).all x) (Bank.eval p x)
      rw [Bool.false_xor, Bool.xor_left_comm, ih, AndTree.all_ofList]

theorem ofPoly_height (p : Bank.Poly X) (d : ℕ) (h : Bank.degreeLE p (2^d)) :
    ∀ t ∈ ofPoly p, t.height ≤ d := by
  intro t ht
  obtain ⟨m,hm,eq⟩ := List.mem_filterMap.mp ht
  cases m with
  | nil => simp at eq
  | cons a as =>
    change some (AndTree.ofList a as) = some t at eq
    obtain rfl := Option.some.inj eq
    have hs := AndTree.height_le _ (AndTree.balanced_ofList a as)
    rw [AndTree.size_ofList] at hs
    exact hs.trans (Nat.clog_le_of_le_pow (by simpa [Nat.add_comm] using h (a :: as) hm))

/-- Complement a phase row by using seven equal phase pointers and a
constant eighth root. All seven pointers still share the same clocks. -/
def phasePolys (ps : List (Bank.Poly X)) : Polys X :=
  ps.flatMap fun p => List.replicate (if bias p then 7 else 1) (ofPoly p)

def phaseConstant (ps : List (Bank.Poly X)) : ℕ := (ps.map fun p => (bias p).toNat).sum

theorem phasePolys_height (ps : List (Bank.Poly X)) (d : ℕ)
    (h : ∀ p ∈ ps, Bank.degreeLE p (2^d)) : ∀ ts ∈ phasePolys ps, ∀ t ∈ ts, t.height ≤ d := by
  intro ts ht
  obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp ht
  rw [List.eq_of_mem_replicate ht]
  exact ofPoly_height p d (h p hp)

private theorem power_repeat (x : X → Bool) (n : ℕ) (ts : Trees X) :
    power x (List.replicate n ts) = n * (value x ts).toNat := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    have hs : power x (List.replicate (n+1) ts) = (value x ts).toNat + power x (List.replicate n ts) := by
      rw [List.replicate_succ]
      rfl
    rw [hs, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem one_phase (x : X → Bool) (p : Bank.Poly X) :
    eighthRoot ^ (bias p).toNat *
      eighthRoot ^ ((if bias p then 7 else 1) * (value x (ofPoly p)).toNat) =
      eighthRoot ^ (Bank.eval p x).toNat := by
  rw [← ofPoly_value]
  cases b : bias p <;> cases v : value x (ofPoly p) <;> simp
  calc
    eighthRoot * eighthRoot ^ 7 = eighthRoot ^ 1 * eighthRoot ^ 7 := by rw [pow_one]
    _ = 1 := by rw [← pow_add]; exact root_eight

theorem phasePolys_power (x : X → Bool) (ps : List (Bank.Poly X)) :
    eighthRoot ^ phaseConstant ps * eighthRoot ^ power x (phasePolys ps) =
      eighthRoot ^ ((ps.map fun p => (Bank.eval p x).toNat).sum) := by
  induction ps with
  | nil => simp [phaseConstant, phasePolys, power]
  | cons p ps ih =>
    have hc : phaseConstant (p :: ps) = (bias p).toNat + phaseConstant ps := rfl
    have hp : power x (phasePolys (p :: ps)) =
        (if bias p then 7 else 1) * (value x (ofPoly p)).toNat + power x (phasePolys ps) := by
      change power x (List.replicate (if bias p then 7 else 1) (ofPoly p) ++ phasePolys ps) = _
      have e (us vs : Polys X) : power x (us ++ vs) = power x us + power x vs := by simp [power]
      rw [e, power_repeat]
    simp only [hc, hp, List.map_cons, List.sum_cons, pow_add]
    calc
      _ = (eighthRoot ^ (bias p).toNat *
          eighthRoot ^ ((if bias p then 7 else 1) * (value x (ofPoly p)).toNat)) *
          (eighthRoot ^ phaseConstant ps * eighthRoot ^ power x (phasePolys ps)) := by ring
      _ = _ := by rw [one_phase, ih]

end PolynomialRows

end DepthReduction.Efficient.Factory.Schedule.Rows
