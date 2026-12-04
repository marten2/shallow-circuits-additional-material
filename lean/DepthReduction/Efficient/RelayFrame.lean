module

public import DepthReduction.SpreadTeleport

/-! # Exact record phase of a coherent Clifford relay

Transporting the Bell Pauli through the Clifford yields a binary linear
frame and a diagonal correction on the Bell records. The diagonal is
compiled here into single S phases and products of two bits. The sign of
the Bell convention is included, so the corrected records have constant
amplitude and can be reset by Hadamards.
-/

@[expose] public section

namespace DepthReduction.Efficient.Relay
open Circuit Seed Seed.Native

/-- Exponent modulo four as single-wire S phases and pair signs. Repeated
occurrences are allowed and get independent copies in the relay. -/
structure RecordPhase (A : Type*) where
  singles : List A
  pairs : List (A × A)

namespace RecordPhase

def one : RecordPhase A := ⟨[],[]⟩
def append (p q : RecordPhase A) : RecordPhase A := ⟨p.singles++q.singles,p.pairs++q.pairs⟩
def inverse (p : RecordPhase A) : RecordPhase A := ⟨p.singles++p.singles++p.singles,p.pairs⟩

noncomputable def rotate (b : Bool) : ℂ := if b then Complex.I else 1

noncomputable def eval (p : RecordPhase A) (x : A → Bool) : ℂ :=
  (p.singles.map (rotate ∘ x)).prod *
    (p.pairs.map fun (a,b) => Slots.phase (x a && x b)).prod

theorem eval_one (x : A → Bool) : eval one x = 1 := by simp [eval,one]

theorem eval_append (p q : RecordPhase A) (x : A → Bool) :
    eval (append p q) x = eval p x * eval q x := by
  simp [eval,append]
  ring

private theorem rotate_four (a : Bool) : rotate a ^ 4 = 1 := by
  cases a <;> simp [rotate,show (4:ℕ)=2*2 by decide]

private theorem square_sign (a : Bool) : Slots.phase a ^ 2 = 1 := by
  cases a <;> norm_num [Slots.phase]

private theorem prod_pow_eq_pow_prod {α : Type*} (xs : List α) (f : α → ℂ) (m : ℕ) :
    (xs.map (fun x => f x ^ m)).prod = (xs.map f).prod ^ m := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [mul_pow, ih]

theorem eval_inverse (p : RecordPhase A) (x : A → Bool) :
    eval (inverse p) x * eval p x = 1 := by
  let s := (p.singles.map (rotate ∘ x)).prod
  let t := (p.pairs.map fun (a,b) => Slots.phase (x a && x b)).prod
  have hs : s^4 = 1 := by
    rw [← prod_pow_eq_pow_prod]
    simp [rotate_four]
  have ht : t^2 = 1 := by
    rw [← prod_pow_eq_pow_prod]
    simp [square_sign]
  simp only [eval,inverse,List.map_append,List.prod_append]
  change (s*s*s*t)*(s*t) = 1
  calc
    _ = s^4*t^2 := by ring
    _ = 1 := by simp [hs,ht]

private theorem split_sign (a b c : Bool) :
    Slots.phase (xor a b && c) = Slots.phase (a && c) * Slots.phase (b && c) := by
  cases a <;> cases b <;> cases c <;> norm_num [Slots.phase]

theorem parity_sign (xs : List A) (x : A → Bool) (b : Bool) :
    Slots.phase (Junction.parity (xs.map x) && b) =
      (xs.map fun a => Slots.phase (x a && b)).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simpa only [List.map_cons, Junction.parity, List.foldr_cons, List.prod_cons,
      split_sign] using congrArg (Slots.phase (x a && b) * ·) ih

private theorem parity_sign_right (xs : List A) (x : A → Bool) (b : Bool) :
    Slots.phase (b && Junction.parity (xs.map x)) =
      (xs.map fun a => Slots.phase (b && x a)).prod := by
  simpa only [Bool.and_comm] using parity_sign xs x b

/-- A pair of binary parities contributes a CZ for every pair of entries. -/
def cross (xs ys : List A) : RecordPhase A :=
  ⟨[], xs.flatMap fun a => ys.map fun b => (a,b)⟩

theorem eval_cross (xs ys : List A) (x : A → Bool) :
    eval (cross xs ys) x =
      Slots.phase (Junction.parity (xs.map x) && Junction.parity (ys.map x)) := by
  rw [parity_sign]
  induction xs with
  | nil => simp [cross,eval]
  | cons a xs ih =>
    simp only [cross,eval,List.map_nil,List.prod_nil,one_mul,List.flatMap_cons,List.map_append,
      List.prod_append,List.map_map,List.map_cons,List.prod_cons]
    have h : ((xs.flatMap fun a => ys.map fun b => (a,b)).map
        (fun ab => Slots.phase (x ab.1 && x ab.2))).prod = eval (cross xs ys) x := by
      simp [eval,cross]
    rw [h,ih,parity_sign_right]
    rfl

/-- S on a parity expands into a singleton S per bit and a sign per
unordered pair of occurrences. -/
def ofParity : List A → RecordPhase A
  | [] => one
  | a::as => append ⟨[a], as.map fun b => (a,b)⟩ (ofParity as)

theorem eval_ofParity (xs : List A) (x : A → Bool) :
    eval (ofParity xs) x = rotate (Junction.parity (xs.map x)) := by
  induction xs with
  | nil => simp [ofParity,eval_one,Junction.parity,rotate]
  | cons a as ih =>
    rw [ofParity,eval_append,ih]
    have h : eval ⟨[a],as.map fun b => (a,b)⟩ x =
        rotate (x a) * Slots.phase (x a && Junction.parity (as.map x)) := by
      rw [parity_sign_right]
      simp [eval,Function.comp_def]
    rw [h]
    change (rotate (x a) * Slots.phase (x a && Junction.parity (as.map x))) *
      rotate (Junction.parity (as.map x)) = rotate (xor (x a) (Junction.parity (as.map x)))
    cases x a <;> cases Junction.parity (as.map x) <;> simp [rotate,Slots.phase,Complex.I_mul_I]

theorem eval_inverse_parity (xs : List A) (x : A → Bool) :
    eval (inverse (ofParity xs)) x =
      if Junction.parity (xs.map x) then -Complex.I else 1 := by
  have h := eval_inverse (ofParity xs) x
  rw [eval_ofParity] at h
  cases hb : Junction.parity (xs.map x)
  · simpa [rotate,hb] using h
  · simp only [rotate,hb,ite_true] at h ⊢
    calc
      _ = eval (inverse (ofParity xs)) x * (Complex.I * -Complex.I) := by simp [Complex.I_mul_I]
      _ = -Complex.I := by rw [← mul_assoc,h,one_mul]

end RecordPhase

open RecordPhase

abbrev Rows (n : ℕ) := Coord n → List (Coord n)

def identityRows : Rows n := fun i => [i]

def gatePhase (rows : Rows n) : Gate (Fin n) → RecordPhase (Coord n)
  | .H q => cross (rows (q,.X)) (rows (q,.Z))
  | .S q => inverse (ofParity (rows (q,.X)))
  | .T _ | .cnot .. | .fanout .. => one

def transportedPhase (rows : Rows n) : List (Gate (Fin n)) → RecordPhase (Coord n)
  | [] => one
  | g::gs => append (gatePhase rows g) (transportedPhase (transferGate g rows) gs)

def transportRows (p : Program (Fin n)) : Rows n :=
  (p.flatMap Layer.gates).foldl (fun rows g => transferGate g rows) identityRows

def bellPhase (n : ℕ) : RecordPhase (Coord n) :=
  ⟨[],(List.finRange n).map fun i => ((i,.X),(i,.Z))⟩

def rawPhase (p : Program (Fin n)) : RecordPhase (Coord n) :=
  append (bellPhase n) (transportedPhase identityRows (p.flatMap Layer.gates))

def correctionPhase (p : Program (Fin n)) : RecordPhase (Coord n) := inverse (rawPhase p)

private theorem gate_transport (g : Gate (Fin n)) (rows : Rows n)
    (v : PauliBits n) (ψ : Ket (Fin n)) :
    sweep (cliffordGates [g]) (pauliAct (rowBits rows v) ψ) =
      (gatePhase rows g).eval v •
        pauliAct (rowBits (transferGate g rows) v) (sweep (cliffordGates [g]) ψ) := by
  cases g with
  | H q =>
    change (Gate.H q).act (pauliAct (rowBits rows v) ψ) = _
    rw [gatePhase,eval_cross]
    exact H_transport q rows v ψ
  | S q =>
    change (Gate.S q).act (pauliAct (rowBits rows v) ψ) = _
    rw [gatePhase,eval_inverse_parity]
    exact S_transport q rows v ψ
  | cnot c q ne =>
    simpa [cliffordGates,gatePhase,eval_one,sweep_cons] using cnot_transport c q ne rows v ψ
  | fanout c qs safe =>
    simpa [cliffordGates,gatePhase,eval_one,sweep_cons] using fanout_transport c qs safe rows v ψ
  | T q =>
    change pauliAct (rowBits rows v) ψ = (RecordPhase.one).eval v • pauliAct (rowBits rows v) ψ
    rw [eval_one,one_smul]

private theorem list_transport (gs : List (Gate (Fin n))) (rows : Rows n)
    (v : PauliBits n) (ψ : Ket (Fin n)) :
    sweep (cliffordGates gs) (pauliAct (rowBits rows v) ψ) =
      (transportedPhase rows gs).eval v •
        pauliAct (rowBits (gs.foldl (fun rows g => transferGate g rows) rows) v)
          (sweep (cliffordGates gs) ψ) := by
  induction gs generalizing rows ψ with
  | nil =>
    change pauliAct (rowBits rows v) ψ = (RecordPhase.one).eval v • pauliAct (rowBits rows v) ψ
    rw [eval_one,one_smul]
  | cons g gs ih =>
    have cut : cliffordGates (g::gs) = cliffordGates [g] ++ cliffordGates gs :=
      List.filter_append (l₁ := [g]) (l₂ := gs)
    rw [cut,sweep_append,gate_transport,←linearSweep_apply,map_smul,linearSweep_apply,
      ih,transportedPhase,eval_append,smul_smul,List.foldl_cons,sweep_append]

private theorem id_frame (v : PauliBits n) : rowBits identityRows v = v := by
  funext i
  simp [identityRows,rowBits,Junction.parity]

/-- The phases lost by unsigned symplectic transport are exactly the
evaluated quadratic record polynomial. -/
theorem transported (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p)
    (v : PauliBits n) (ψ : Ket (Fin n)) :
    run p (pauliAct v ψ) = (transportedPhase identityRows (p.flatMap Layer.gates)).eval v •
      pauliAct (rowBits (transportRows p) v) (run p ψ) := by
  have h := list_transport (p.flatMap Layer.gates) identityRows v ψ
  simp only [id_frame,CliffordFactor.clifford_flatten p cl] at h
  simpa only [HadamardFree.flatten_run,transportRows] using h

private theorem bell_eval (μ ν : Word n) : (bellPhase n).eval (bellBits μ ν) = character μ ν := by
  simp only [bellPhase,eval,List.map_nil,List.prod_nil,one_mul,List.map_map,
    bellBits,character]
  exact (Fin.prod_univ_def _).symm

/-- This is the exact Bell-output amplitude on each computational
record and each live output, including its order-dependent phase. -/
theorem bell_output (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p)
    (ψ : Ket (Fin n)) (μ ν y : Word n) :
    run (parallel (bellProgram id) []) (Spread.attach p ψ) (Sum.elim (Sum.elim ν μ) y) =
      Slots.scale^(2*n) * (rawPhase p).eval (bellBits μ ν) *
        pauliAct (rowBits (transportRows p) (bellBits μ ν)) (run p ψ) y := by
  rw [Spread.bell_action,teleport_action]
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [bell_pauli,←linearRun_apply,map_smul,linearRun_apply,transported p cl]
  simp only [rawPhase,eval_append,bell_eval,Pi.smul_apply,smul_eq_mul,Function.comp_def,Sum.elim_inr]
  ring

/-- The correction first applies the record phase and the record–data
Z phase, then adds the linear bit-flip mask to the live register. -/
noncomputable def correct (p : Program (Fin n)) (φ : Ket (Triple n)) : Ket (Triple n) := fun z =>
  let ν := fun i => z (.inl (.inl i))
  let μ := fun i => z (.inl (.inr i))
  let v := bellBits μ ν
  let f := rowBits (transportRows p) v
  let y := shiftedBits f (z ∘ Sum.inr)
  (correctionPhase p).eval v * signWeight f y * φ (Sum.elim (Sum.elim ν μ) y)

private theorem sign_square (f : PauliBits n) (y : Word n) :
    signWeight f y * signWeight f y = 1 := by
  rw [← pow_two,signWeight,← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  cases f (i,.Z) <;> cases y i <;> norm_num [Slots.phase]

/-- The live Clifford factors exactly from the Bell records with a uniform
record state. This supplies the reset condition for the delayed cleanup. -/
theorem correct_bell_output (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p)
    (ψ : Ket (Fin n)) (z : Triple n → Bool) :
    correct p (run (parallel (bellProgram id) []) (Spread.attach p ψ)) z =
      Slots.scale^(2*n) * run p ψ (z ∘ Sum.inr) := by
  let ν := fun i => z (.inl (.inl i))
  let μ := fun i => z (.inl (.inr i))
  let v := bellBits μ ν
  let f := rowBits (transportRows p) v
  let y := shiftedBits f (z ∘ Sum.inr)
  have twice : shiftedBits f y = z ∘ Sum.inr := by
    funext i
    simp [y,shiftedBits]
  change (correctionPhase p).eval v * signWeight f y *
    run (parallel (bellProgram id) []) (Spread.attach p ψ) (Sum.elim (Sum.elim ν μ) y) = _
  rw [bell_output p cl,pauliAct,twice]
  calc
    _ = ((correctionPhase p).eval v * (rawPhase p).eval v) *
        (signWeight f y * signWeight f y) * (Slots.scale^(2*n) * run p ψ (z ∘ Sum.inr)) := by
      change (correctionPhase p).eval v * signWeight f y *
        (Slots.scale^(2*n) * (rawPhase p).eval v * (signWeight f y * run p ψ (z ∘ Sum.inr))) = _
      ring
    _ = _ := by rw [correctionPhase,eval_inverse,sign_square,one_mul,one_mul]

end DepthReduction.Efficient.Relay
