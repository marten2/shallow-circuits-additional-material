module

public import DepthReduction.Seed
public import DepthReduction.Teleportation
public import DepthReduction.Readout
public import DepthReduction.LinearAction

/-! # Branch action of the emitted seed banks

The Fourier contraction sums over all pre-Hadamard write bits of a bank.
Its only supported output is the corrected Bell label. The surviving phase
switches both station matchings. After the Bell readout the generated frame
is the one in the two-rail teleportation branch, for either rotation sign.
-/

@[expose] public section

namespace DepthReduction.Seed
open Bank

instance : Fintype Axis := ⟨{.X,.Z}, fun i => by cases i <;> simp⟩

/-- The pre-Hadamard write coordinates are independent Fourier variables. -/
def atTargets (j : ℕ) (raw : Wire n → Bool) (t : Coord n → Bool) : Wire n → Bool
  | .write k i => if k = j then t i else raw (.write k i)
  | w => raw w

def stationGraph (j : ℕ) (q : Fin n) (raw : Wire n → Bool) (swap : Bool) : Bool :=
  let station (back : Bool) := Readout.graph swap
    (fun rail => raw (.bell j q back true rail)) (fun rail => raw (.bell j q back false rail))
  xor (station false) (station true)

/-- The eight generated edges are exactly the difference of the default and
switched matchings, in the fixed endpoint basis on both stations. -/
theorem switchPhase_eval (j : ℕ) (q : Fin n) (raw : Wire n → Bool) :
    eval (switchPhase j q) raw = xor (stationGraph j q raw false) (stationGraph j q raw true) := by
  simp [switchPhase,stationGraph,Readout.graph,quadratic,sum,lit,mul,eval,
    Bool.xor_comm,Bool.xor_left_comm]

def difference (l : Layer n) (j : ℕ) (raw : Wire n → Bool) (i : Coord n) :=
  if i.2 = .X ∧ l.rotation i.1 ≠ .identity then
    xor (stationGraph j i.1 raw false) (stationGraph j i.1 raw true) else false

def correctedLabel (l : Layer n) (j : ℕ) (raw : Wire n → Bool) (prev : Coord n → Poly (Wire n)) (i : Coord n) :=
  xor (raw (.source j i)) (Junction.parity ((l.transfer i).map fun a => eval (prev a) raw))

/-- Prior-stage labels do not read any of this stage's write targets. -/
def Independent (j : ℕ) (prev : Coord n → Poly (Wire n)) : Prop :=
  ∀ raw t i, eval (prev i) (atTargets j raw t) = eval (prev i) raw

theorem first_independent : Independent (n := n) j (fun _ => []) := by intro _ _ _; rfl

theorem frame_independent (l : Layer n) (j : ℕ) : Independent (j+1) (frame l j) := by
  intro raw t ⟨q,ax⟩
  cases h : l.rotation q <;> cases ax <;>
    simp [frame,h,seedFrame,eval_add,eval_select,eval_lit,eval_mul,atTargets]

private theorem phase_parity (xs : List ι) (f : ι → Bool) :
    Slots.phase (Junction.parity (xs.map f)) = (xs.map (fun x => Slots.phase (f x))).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Slots.phase (xor (f x) (Junction.parity _)) = Slots.phase (f x) * (xs.map (fun y => Slots.phase (f y))).prod
    rw [←ih]
    cases f x <;> cases Junction.parity (xs.map f) <;> norm_num [Slots.phase]

private theorem coords_product (f : Coord n → ℂ) :
    ((coords n).map f).prod = ∏ i, f i := by
  have nd : (coords n).Nodup := (List.nodup_finRange n).product
    (show [Axis.X,Axis.Z].Nodup by decide)
  have all : (coords n).toFinset = Finset.univ := by
    ext ⟨q,ax⟩
    cases ax <;> simp [coords]
  rw [← List.prod_toFinset _ nd,all]

theorem bank_phase (l : Layer n) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (fresh : Independent j prev) (raw : Wire n → Bool) (t : Coord n → Bool) :
    Slots.phase (eval (bank l j prev) (atTargets j raw t)) =
      ∏ i, Slots.phase (correctedLabel l j raw prev i && xor (difference l j raw i) (t i)) := by
  simp only [bank,Junction.eval_sum,List.map_map,Function.comp_def,phase_parity,coords_product]
  apply Finset.prod_congr rfl
  intro i _
  simp only [eval_mul,eval_add,eval_lit,Junction.eval_sum,List.map_map,Function.comp_def,
    fresh raw t,correctedLabel,phase,difference]
  split
  · simp [switchPhase_eval,atTargets,stationGraph,Bool.xor_comm]
  · simp [show ∀ v : Wire n → Bool, eval [] v = false from fun _ => rfl,atTargets]

/-- Product of the normalized Hadamard kernel and the normalized plus
preparation on all write targets, with Bell coordinates held fixed. -/
noncomputable def writeKernel (t out : Coord n → Bool) : ℂ :=
  ∏ i, (Slots.scale * Slots.scale * Slots.phase (out i && t i))

private theorem write_bit (u g o : Bool) :
    (∑ t : Bool, (Slots.scale * Slots.scale * Slots.phase (o && t)) * Slots.phase (u && xor g t)) =
      if o = u then Slots.phase (u && g) else 0 := by
  cases u <;> cases g <;> cases o <;> norm_num [Fintype.sum_bool,Slots.phase,Slots.scale_sq]

/-- Contract every Fourier target of an actual generated seed bank at once.
For any number of source wires, the post-Hadamard output must be the
corrected label, and the surviving amplitude is exactly the switch phase. -/
theorem bank_write (l : Layer n) (j : ℕ) (prev : Coord n → Poly (Wire n)) (fresh : Independent j prev)
    (raw : Wire n → Bool) (out : Coord n → Bool) :
    (∑ t : Coord n → Bool, writeKernel t out * Slots.phase (eval (bank l j prev) (atTargets j raw t))) =
      if out = correctedLabel l j raw prev then
        ∏ i, Slots.phase (out i && difference l j raw i) else 0 := by
  simp only [writeKernel,bank_phase l j prev fresh,←Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => (Slots.scale * Slots.scale * Slots.phase (out i && t)) *
    Slots.phase (correctedLabel l j raw prev i && xor (difference l j raw i) t))]
  simp only [write_bit,Finset.prod_ite_zero,Finset.mem_univ,true_implies]
  by_cases h : out = correctedLabel l j raw prev
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right (fun he => h (funext he))]

def record (j : ℕ) (q : Fin n) (raw : Wire n → Bool) (back : Bool) : Teleportation.Record :=
  ⟨raw (.bell j q back true false),raw (.bell j q back true true),
   raw (.bell j q back false false),raw (.bell j q back false true)⟩

theorem generated_frame (l : Layer n) (j : ℕ) (q : Fin n) (raw : Wire n → Bool)
    (rot : l.rotation q ≠ .identity) :
    let x := raw (.write j (q,.X))
    let z := raw (.write j (q,.Z))
    (eval (frame l j (q,.X)) raw,eval (frame l j (q,.Z)) raw) =
      (Teleportation.frameX x (record j q raw false) (record j q raw true),
       Teleportation.frameZ x z (record j q raw false) (record j q raw true)) := by
  cases h : l.rotation q <;> simp_all [frame,seedFrame,eval_add,eval_select,eval_lit,eval_mul,
    Teleportation.frameX,Teleportation.frameZ,record]

/-- Both signed seed branches leave precisely the Pauli correction computed
by the frame polynomials of this stage, including the record-only scalar
and dummy rail. -/
theorem generated_branch (l : Layer n) (j : ℕ) (q : Fin n) (raw : Wire n → Bool)
    (rot : l.rotation q ≠ .identity) (input : Bool) :
    let ε : Teleportation.Exponent := if l.rotation q = .T then 1 else -1
    let branch := Teleportation.seed ε (raw (.write j (q,.X))) (raw (.write j (q,.Z)))
      (record j q raw false) (record j q raw true)
    branch input = ⟨xor (eval (frame l j (q,.X)) raw) input,(branch false).bottom,
      (branch false).exp + ε * Teleportation.bit input +
        4 * Teleportation.bit (eval (frame l j (q,.Z)) raw && input)⟩ := by
  dsimp only
  have frames := generated_frame l j q raw rot
  rw [(Prod.mk.inj frames).1,(Prod.mk.inj frames).2]
  apply Teleportation.seed_branch
  split <;> simp

open Circuit

/-- Physical gates retained in the boundary Clifford. -/
def cliffordGates (gs : List (Gate (Fin n))) := gs.filter fun | .T _ => false | _ => true

private def rotationWires (gs : List (Gate (Fin n))) := gs.filterMap fun | .T q => some q | _ => none

private noncomputable def rotationWeight (ws : List (Fin n)) (x : Fin n → Bool) : ℂ :=
  (ws.map fun q => if x q then eighthRoot else 1).prod

private theorem pull_weight (q : Fin n) (g : Gate (Fin n)) (hq : q ∉ g.support) (ψ : Ket (Fin n)) :
    g.act (fun y => (if y q then eighthRoot else 1) * ψ y) =
      fun y => (if y q then eighthRoot else 1) * g.act ψ y := by
  funext y
  cases g with
  | H k =>
    have ne : q ≠ k := by simpa [Gate.support] using hq
    cases b : y q <;> simp [Gate.act,Slots.H,Function.update_of_ne,ne,b]; ring
  | S k | T k => simp only [Gate.act]; ring
  | cnot c k h =>
    have ne : q ≠ k := by simpa [Gate.support] using (fun hmem => hq (Finset.mem_insert_of_mem hmem) : q ∉ ({k} : Finset _))
    simp [Gate.act,flipTargets,ne]
  | fanout c qs h =>
    have ne : q ∉ qs := fun hm => hq (Finset.mem_insert_of_mem hm)
    simp [Gate.act,flipTargets,ne]

private theorem pull_sweep (q : Fin n) (gs : List (Gate (Fin n)))
    (hq : ∀ g ∈ gs, q ∉ g.support) (ψ : Ket (Fin n)) :
    sweep gs (fun y => (if y q then eighthRoot else 1) * ψ y) =
      fun y => (if y q then eighthRoot else 1) * sweep gs ψ y := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [sweep_cons,pull_weight q g (hq g (by simp)),ih (fun g hg => hq g (by simp [hg]))]
    rfl

private theorem split_gates (gs : List (Gate (Fin n))) (dis : gs.Pairwise (fun g h => Disjoint g.support h.support))
    (ψ : Ket (Fin n)) (y : Fin n → Bool) :
    sweep gs ψ y = rotationWeight (rotationWires gs) y * sweep (cliffordGates gs) ψ y := by
  induction gs generalizing ψ with
  | nil => simp [sweep,rotationWeight,rotationWires,cliffordGates]
  | cons g gs ih =>
    obtain ⟨off,tail⟩ := List.pairwise_cons.mp dis
    rw [sweep_cons,ih tail]
    cases g with
    | H q | S q | fanout c qs h | cnot c q h =>
      simp [rotationWires,cliffordGates,sweep_cons]
    | T q =>
      have hq : ∀ g ∈ cliffordGates gs, q ∉ g.support := fun g hg =>
        Finset.disjoint_left.mp (off g (List.mem_filter.mp hg).1) (Finset.mem_singleton_self q)
      change rotationWeight (rotationWires gs) y * sweep (cliffordGates gs)
        (fun z => (if z q then eighthRoot else 1) * ψ z) y =
        ((if y q then eighthRoot else 1) * rotationWeight (rotationWires gs) y) * sweep (cliffordGates gs) ψ y
      rw [pull_sweep _ _ hq]; ring

private theorem rotationWires_mem (gs : List (Gate (Fin n))) (q : Fin n) :
    q ∈ rotationWires gs ↔ Gate.T q ∈ gs := by
  constructor
  · intro h
    obtain ⟨g,hg,eq⟩ := List.mem_filterMap.mp h
    cases g <;> simp_all
  · intro h
    exact List.mem_filterMap.mpr ⟨.T q,h,rfl⟩

private theorem rotationWires_nodup (gs : List (Gate (Fin n)))
    (dis : gs.Pairwise (fun g h => Disjoint g.support h.support)) :
    (rotationWires gs).Nodup := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih =>
    obtain ⟨off,tail⟩ := List.pairwise_cons.mp dis
    cases g with
    | H q | S q | cnot c q h | fanout c qs h => exact ih tail
    | T q =>
      apply List.nodup_cons.mpr ⟨?_,ih tail⟩
      intro hw
      have dup := off _ ((rotationWires_mem gs q).mp hw)
      exact Finset.disjoint_left.mp dup (Finset.mem_singleton_self q) (Finset.mem_singleton_self q)

theorem ofPhysical_rotates (l : Circuit.Layer (Fin n)) (q : Fin n) :
    (ofPhysical l).rotation q = .T ↔ Gate.T q ∈ l.gates := by
  simp only [ofPhysical,ite_eq_left_iff,reduceCtorEq,imp_false,not_not,List.any_eq_true]
  constructor
  · rintro ⟨g,hg,h⟩
    cases g <;> simp_all
  · intro h
    exact ⟨.T q,h,by simp⟩

/-- The original physical clock layer acts as its boundary Clifford followed
by exactly the parallel T sites specified by the generated seed layer. -/
theorem ofPhysical_action (l : Circuit.Layer (Fin n)) (ψ : Ket (Fin n)) (y : Fin n → Bool) :
    run [l] ψ y = (∏ q, if (ofPhysical l).rotation q = .T ∧ y q then eighthRoot else 1) *
      sweep (cliffordGates l.gates) ψ y := by
  rw [run_singleton,split_gates _ l.disjoint]
  congr 1
  rw [rotationWeight,← List.prod_toFinset _ (rotationWires_nodup _ l.disjoint)]
  simp_rw [ite_and]
  rw [← Finset.prod_filter (s := Finset.univ) (fun q => (ofPhysical l).rotation q = .T)]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext q
  simp [rotationWires_mem,ofPhysical_rotates]


/-- Binary X and Z components of a Pauli, in the output-sign convention
Z^z X^x. Changing conventions multiplies the whole Pauli by a scalar. -/
abbrev PauliBits (n : ℕ) := Coord n → Bool

def shiftedBits (f : PauliBits n) (y : Fin n → Bool) := fun i => xor (y i) (f (i,.X))

def signWeight (f : PauliBits n) (y : Fin n → Bool) : ℂ := ∏ i, Slots.phase (f (i,.Z) && y i)

def pauliAct (f : PauliBits n) (ψ : Ket (Fin n)) (y : Fin n → Bool) :=
  signWeight f y * ψ (shiftedBits f y)

def rowBits (rows : Coord n → List (Coord n)) (label : Coord n → Bool) : PauliBits n :=
  fun i => Junction.parity ((rows i).map label)

private theorem parity_cons (b : Bool) (xs : List Bool) : Junction.parity (b::xs) = xor b (Junction.parity xs) := rfl

private theorem parity_append (a b : List Bool) :
    Junction.parity (a++b) = xor (Junction.parity a) (Junction.parity b) := by
  induction a with
  | nil => simp [Junction.parity]
  | cons i a ih => simpa [Junction.parity,Bool.xor_assoc] using congrArg (xor i) ih

private def setPair (f : PauliBits n) (q : Fin n) (a b : Bool) : PauliBits n := fun i =>
  if i.1 = q then (if i.2 = .X then a else b) else f i

private def spectator (f : PauliBits n) (q : Fin n) (y : Fin n → Bool) : ℂ :=
  ∏ i ∈ Finset.univ.erase q, Slots.phase (f (i,.Z) && y i)

private theorem split_pauli (f : PauliBits n) (q : Fin n) (a b t : Bool) (y : Fin n → Bool) (ψ : Ket (Fin n)) :
    pauliAct (setPair f q a b) ψ (Function.update y q t) =
      spectator f q y * Slots.phase (b && t) * ψ (Function.update (shiftedBits f y) q (xor t a)) := by
  have weight : signWeight (setPair f q a b) (Function.update y q t) =
      Slots.phase (b && t) * spectator f q y := by
    rw [signWeight,← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    simp only [setPair,ite_true,Function.update_self,reduceCtorEq,ite_false]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.ne_of_mem_erase hi,Function.update_of_ne]
  have shifted : shiftedBits (setPair f q a b) (Function.update y q t) =
      Function.update (shiftedBits f y) q (xor t a) := by
    funext i
    by_cases hi : i = q <;> simp [shiftedBits,setPair,hi,Function.update_of_ne]
  rw [pauliAct,weight,shifted]; ring

private theorem original_pair (f : PauliBits n) (q : Fin n) :
    setPair f q (f (q,.X)) (f (q,.Z)) = f := by
  funext ⟨i,b⟩
  by_cases hi : i = q <;> cases b <;> simp [setPair,hi]

private theorem H_bits (q : Fin n) (rows : Coord n → List (Coord n)) (v : Coord n → Bool) :
    rowBits (transferGate (.H q) rows) v =
      setPair (rowBits rows v) q (rowBits rows v (q,.Z)) (rowBits rows v (q,.X)) := by
  funext ⟨i,b⟩
  by_cases hi : i = q <;> cases b <;> simp [transferGate,setPair,rowBits,hi]

private theorem S_bits (q : Fin n) (rows : Coord n → List (Coord n)) (v : Coord n → Bool) :
    rowBits (transferGate (.S q) rows) v =
      setPair (rowBits rows v) q (rowBits rows v (q,.X)) (xor (rowBits rows v (q,.Z)) (rowBits rows v (q,.X))) := by
  funext ⟨i,b⟩
  by_cases hi : i = q <;> cases b <;> simp [transferGate,setPair,rowBits,hi,parity_append]

private theorem H_local (a b o : Bool) (F : Bool → ℂ) :
    Slots.H (fun t => Slots.phase (b && t) * F (xor t a)) o =
      Slots.phase (a && b) * Slots.phase (a && o) * Slots.H F (xor o b) := by
  cases a <;> cases b <;> cases o <;> simp [Slots.H,Slots.phase] <;> ring_nf <;> simp

theorem H_transport (q : Fin n) (rows : Coord n → List (Coord n)) (v : Coord n → Bool) (ψ : Ket (Fin n)) :
    let f := rowBits rows v
    (Gate.H q).act (pauliAct f ψ) = fun y =>
      Slots.phase (f (q,.X) && f (q,.Z)) * pauliAct (rowBits (transferGate (.H q) rows) v) ((Gate.H q).act ψ) y := by
  let f := rowBits rows v
  intro f'
  change (Gate.H q).act (pauliAct f ψ) = _
  funext y
  let F := fun t => ψ (Function.update (shiftedBits f y) q t)
  have orig t := split_pauli f q (f (q,.X)) (f (q,.Z)) t y ψ
  rw [original_pair] at orig
  have res := split_pauli f q (f (q,.Z)) (f (q,.X)) (y q) y ((Gate.H q).act ψ)
  rw [Function.update_eq_self] at res
  rw [H_bits,res]
  change Slots.H (fun t => pauliAct f ψ (Function.update y q t)) (y q) = _
  simp_rw [orig]
  have localH := H_local (f (q,.X)) (f (q,.Z)) (y q) F
  simp only [Gate.act,Function.update_self,Function.update_idem]
  simp only [Slots.H,F] at localH ⊢
  linear_combination spectator f q y * localH

theorem S_transport (q : Fin n) (rows : Coord n → List (Coord n)) (v : Coord n → Bool) (ψ : Ket (Fin n)) :
    let f := rowBits rows v
    (Gate.S q).act (pauliAct f ψ) = fun y =>
      (if f (q,.X) then -Complex.I else 1) * pauliAct (rowBits (transferGate (.S q) rows) v) ((Gate.S q).act ψ) y := by
  let f := rowBits rows v
  intro f'
  funext y
  have orig := split_pauli f q (f (q,.X)) (f (q,.Z)) (y q) y ψ
  rw [original_pair,Function.update_eq_self] at orig
  have res := split_pauli f q (f (q,.X)) (xor (f (q,.Z)) (f (q,.X))) (y q) y ((Gate.S q).act ψ)
  rw [Function.update_eq_self] at res
  change (if y q then Complex.I else 1) * pauliAct f ψ y = _
  rw [S_bits,res,orig]
  change _ = (if f (q,.X) then _ else _) * _
  simp only [Gate.act,Function.update_self]
  cases f (q,.X) <;> cases f (q,.Z) <;> cases y q <;> simp [Slots.phase] <;>
    ring_nf <;> simp [Complex.I_sq]

private def targetList (qs : Finset (Fin n)) := (List.finRange n).filter (fun q => q ∈ qs)

private def targetParity (qs : Finset (Fin n)) (f : PauliBits n) :=
  Junction.parity ((targetList qs).map (fun q => f (q,.Z)))

private def fanBits (c : Fin n) (qs : Finset (Fin n)) (f : PauliBits n) : PauliBits n := fun (q,ax) =>
  match ax with
  | .X => flipTargets c qs (fun i => f (i,.X)) q
  | .Z => if q = c then xor (f (q,.Z)) (targetParity qs f) else f (q,.Z)

private theorem targetParity_rows (qs : Finset (Fin n)) (rows : Coord n → List (Coord n)) (v : Coord n → Bool)
    (xs : List (Fin n)) :
    Junction.parity (((xs.flatMap fun q => if q ∈ qs then rows (q,.Z) else []).map v)) =
      Junction.parity ((xs.filter (fun q => q ∈ qs)).map (fun q => rowBits rows v (q,.Z))) := by
  induction xs with
  | nil => rfl
  | cons q qs' ih =>
    by_cases h : q ∈ qs <;> simp [h,parity_append,parity_cons,ih,rowBits]

private theorem fan_bits (c : Fin n) (qs : Finset (Fin n)) (hc : c ∉ qs)
    (rows : Coord n → List (Coord n)) (v : Coord n → Bool) :
    rowBits (transferGate (.fanout c qs hc) rows) v = fanBits c qs (rowBits rows v) := by
  funext ⟨i,ax⟩
  by_cases hi : i = c <;> by_cases ht : i ∈ qs <;> cases ax <;>
    simp_all [transferGate,rowBits,fanBits,flipTargets,parity_append,targetParity_rows,targetParity,targetList]

private theorem targetList_singleton (q : Fin n) : targetList {q} = [q] := by
  have hnd : (targetList {q}).Nodup := (List.nodup_finRange n).filter _
  have mem : ∀ i, i ∈ targetList {q} ↔ i = q := by simp [targetList]
  cases h : targetList {q} with
  | nil => simp [h] at mem
  | cons a tail =>
    have ha := (mem a).mp (h ▸ List.mem_cons_self)
    subst a
    congr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    have he := (mem i).mp (h ▸ List.mem_cons_of_mem q hi)
    exact (List.nodup_cons.mp (h ▸ hnd)).1 (he ▸ hi)

private theorem cnot_bits (c q : Fin n) (hc : c ≠ q) (rows : Coord n → List (Coord n)) (v : Coord n → Bool) :
    rowBits (transferGate (.cnot c q hc) rows) v = fanBits c {q} (rowBits rows v) := by
  funext ⟨i,b⟩
  by_cases ht : i = q <;> by_cases hi : i = c <;> cases b <;>
    simp_all [transferGate,rowBits,fanBits,flipTargets,parity_append,targetParity,targetList_singleton,parity_cons,show Junction.parity [] = false by rfl]

private theorem phase_and_xor (a b c : Bool) : Slots.phase (a && xor b c) =
    Slots.phase (a && b) * Slots.phase (a && c) := by
  cases a <;> cases b <;> cases c <;> norm_num [Slots.phase]

private theorem weight_parity (qs : Finset (Fin n)) (f : PauliBits n) (o : Bool) :
    Slots.phase (targetParity qs f && o) = ∏ i ∈ qs, Slots.phase (f (i,.Z) && o) := by
  cases o with
  | false => simp [Slots.phase]
  | true =>
    simp only [Bool.and_true,targetParity,phase_parity]
    rw [←List.prod_toFinset (fun i => Slots.phase (f (i,.Z))) (show (targetList qs).Nodup from (List.nodup_finRange n).filter _)]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext i
    simp [targetList]

private theorem fan_weight (c : Fin n) (qs : Finset (Fin n)) (f : PauliBits n) (y : Fin n → Bool) :
    signWeight f (flipTargets c qs y) = signWeight (fanBits c qs f) y := by
  have lhs : signWeight f (flipTargets c qs y) = signWeight f y * Slots.phase (targetParity qs f && y c) := by
    rw [weight_parity,signWeight,signWeight,← show (Finset.univ.filter (· ∈ qs)) = qs by ext; simp,
      Finset.prod_filter,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ qs <;> simp [flipTargets,h,phase_and_xor]
  rw [lhs]
  have rhs : signWeight (fanBits c qs f) y = signWeight f y *
      ∏ i, (if i = c then Slots.phase (targetParity qs f && y c) else 1) := by
    rw [signWeight,signWeight,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = c
    · simp [fanBits,hi,Bool.and_comm,phase_and_xor]
    · simp [fanBits,hi]
  simpa using rhs.symm

private theorem fan_intertwines (c : Fin n) (qs : Finset (Fin n)) (hc : c ∉ qs) (f : PauliBits n)
    (ψ : Ket (Fin n)) (y : Fin n → Bool) :
    pauliAct f ψ (flipTargets c qs y) = pauliAct (fanBits c qs f) (fun u => ψ (flipTargets c qs u)) y := by
  simp only [pauliAct,fan_weight]
  congr 2
  funext i
  by_cases h : i ∈ qs <;> simp [flipTargets,shiftedBits,fanBits,h,hc,Bool.xor_comm,Bool.xor_left_comm]

/-- Both data-controlled native gates transport the complete Pauli frame with
the rows used by the compiler, with global phase exactly one. -/
theorem fanout_transport (c : Fin n) (qs : Finset (Fin n)) (hc : c ∉ qs)
    (rows : Coord n → List (Coord n)) (v : Coord n → Bool) (ψ : Ket (Fin n)) :
    (Gate.fanout c qs hc).act (pauliAct (rowBits rows v) ψ) =
      pauliAct (rowBits (transferGate (.fanout c qs hc) rows) v) ((Gate.fanout c qs hc).act ψ) := by
  rw [fan_bits]
  exact funext (fan_intertwines c qs hc (rowBits rows v) ψ)

theorem cnot_transport (c q : Fin n) (hc : c ≠ q)
    (rows : Coord n → List (Coord n)) (v : Coord n → Bool) (ψ : Ket (Fin n)) :
    (Gate.cnot c q hc).act (pauliAct (rowBits rows v) ψ) =
      pauliAct (rowBits (transferGate (.cnot c q hc) rows) v) ((Gate.cnot c q hc).act ψ) := by
  rw [cnot_bits]
  exact funext (fan_intertwines c {q} (by simpa using hc) (rowBits rows v) ψ)

private theorem one_transport (g : Gate (Fin n)) (rows : Coord n → List (Coord n)) (v : Coord n → Bool) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ ψ,
      sweep (cliffordGates [g]) (pauliAct (rowBits rows v) ψ) =
        η • pauliAct (rowBits (transferGate g rows) v) (sweep (cliffordGates [g]) ψ) := by
  cases g with
  | H q =>
    refine ⟨Slots.phase (rowBits rows v (q,.X) && rowBits rows v (q,.Z)),?_,H_transport q rows v⟩
    unfold Slots.phase; split <;> simp
  | S q =>
    refine ⟨if rowBits rows v (q,.X) then -Complex.I else 1,?_,S_transport q rows v⟩
    split <;> simp
  | cnot c q h =>
    exact ⟨1,norm_one,fun ψ => (cnot_transport c q h rows v ψ).trans (one_smul _ _).symm⟩
  | fanout c qs hc =>
    exact ⟨1,norm_one,fun ψ => (fanout_transport c qs hc rows v ψ).trans (one_smul _ _).symm⟩
  | T q => exact ⟨1,norm_one,fun _ => (one_smul _ _).symm⟩

theorem list_transport (gs : List (Gate (Fin n))) (rows : Coord n → List (Coord n)) (v : Coord n → Bool) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ ψ,
      sweep (cliffordGates gs) (pauliAct (rowBits rows v) ψ) =
        η • pauliAct (rowBits (gs.foldl (fun rows g => transferGate g rows) rows) v) (sweep (cliffordGates gs) ψ) := by
  induction gs generalizing rows with
  | nil => exact ⟨1,norm_one,fun _ => (one_smul _ _).symm⟩
  | cons g gs ih =>
    obtain ⟨a,ha,first⟩ := one_transport g rows v
    obtain ⟨b,hb,tail⟩ := ih (transferGate g rows)
    refine ⟨a*b,by simp [ha,hb],?_⟩
    intro ψ
    have cut : cliffordGates (g::gs) = cliffordGates [g] ++ cliffordGates gs := by
      exact List.filter_append (l₁ := [g]) (l₂ := gs)
    rw [cut,sweep_append,first,←linearSweep_apply,map_smul,linearSweep_apply,tail,sweep_append,smul_smul]
    rfl

/-- The row lists generated by the source compiler give the physical Pauli
transport through the entire boundary Clifford. The phase may depend on the
frame and the layer, and is the same for every logical input. -/
theorem ofPhysical_transport (l : Circuit.Layer (Fin n)) (v : Coord n → Bool) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ ψ,
      sweep (cliffordGates l.gates) (pauliAct v ψ) =
        η • pauliAct (rowBits (ofPhysical l).transfer v) (sweep (cliffordGates l.gates) ψ) := by
  have idRows : rowBits (fun i => [i]) v = v := by funext i; simp [rowBits,Junction.parity]
  simpa only [ofPhysical,idRows] using list_transport l.gates (fun i => [i]) v


private theorem phase_norm (a : Bool) : ‖Slots.phase a‖ = 1 := by cases a <;> simp [Slots.phase]

private theorem pauli_smul (f : PauliBits n) (z : ℂ) (ψ : Ket (Fin n)) :
    pauliAct f (z • ψ) = z • pauliAct f ψ := by
  funext y; simp only [pauliAct,Pi.smul_apply,smul_eq_mul]; ring

/-- Multiplication of two ordered Pauli frames retains the sign from moving
the first X mask through the second Z mask. -/
theorem pauli_product (f g : PauliBits n) (ψ : Ket (Fin n)) :
    pauliAct f (pauliAct g ψ) =
      (∏ i, Slots.phase (g (i,.Z) && f (i,.X))) • pauliAct (fun i => xor (f i) (g i)) ψ := by
  funext y
  simp only [pauliAct,Pi.smul_apply,smul_eq_mul]
  have bits : shiftedBits g (shiftedBits f y) = shiftedBits (fun i => xor (f i) (g i)) y := by
    funext i; simp [shiftedBits]
  rw [bits,←mul_assoc,←mul_assoc]
  congr 1
  simp only [signWeight,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change Slots.phase (_ && _) * Slots.phase (_ && xor _ _) = _ * Slots.phase (xor _ _ && _)
  generalize f (i,.X) = a, f (i,.Z) = b, g (i,.Z) = c, y i = o
  cases a <;> cases b <;> cases c <;> cases o <;> norm_num [Slots.phase]

/-- A Bell connection contributes its native Pauli after transporting the
incoming frame across the physical boundary Clifford. Its product has
exactly the corrected label written by the seed bank. -/
theorem connected_transport (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (raw : Wire n → Bool) : ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ ψ,
      pauliAct (fun i => raw (.source j i))
        (sweep (cliffordGates l.gates) (pauliAct (fun i => eval (prev i) raw) ψ)) =
        η • pauliAct (correctedLabel (ofPhysical l) j raw prev) (sweep (cliffordGates l.gates) ψ) := by
  let m := rowBits (ofPhysical l).transfer (fun i => eval (prev i) raw)
  let s := fun i => raw (.source j i)
  let z := ∏ i, Slots.phase (m (i,.Z) && s (i,.X))
  obtain ⟨a,ha,action⟩ := ofPhysical_transport l (fun i => eval (prev i) raw)
  refine ⟨a*z,by simp [z,ha,norm_prod,phase_norm],?_⟩
  intro ψ
  rw [action,pauli_smul,pauli_product,smul_smul]
  rfl

/-- The terminal bank generated by the empty tail of emit. -/
def outputBank (prev : Coord n → Poly (Wire n)) := sum ((coords n).map fun i => mul (prev i) (lit (.output i)))

def atOutputs (raw : Wire n → Bool) (t : Coord n → Bool) : Wire n → Bool
  | .output i => t i
  | w => raw w

def OutputIndependent (prev : Coord n → Poly (Wire n)) :=
  ∀ raw t i, eval (prev i) (atOutputs raw t) = eval (prev i) raw

theorem frame_output_independent (l : Layer n) (j : ℕ) : OutputIndependent (frame l j) := by
  intro raw t ⟨q,a⟩
  cases h : l.rotation q <;> cases a <;>
    simp [frame,h,seedFrame,eval_add,eval_select,eval_lit,eval_mul,atOutputs]

/-- The last emitted bank writes the complete outgoing frame to output
targets. Its Fourier transform has no residual phase. -/
theorem output_write (prev : Coord n → Poly (Wire n)) (fresh : OutputIndependent prev)
    (raw : Wire n → Bool) (out : Coord n → Bool) :
    (∑ t : Coord n → Bool, writeKernel t out * Slots.phase (eval (outputBank prev) (atOutputs raw t))) =
      if out = (fun i => eval (prev i) raw) then 1 else 0 := by
  simp only [outputBank,Junction.eval_sum,List.map_map,Function.comp_def,phase_parity,coords_product,
    eval_mul,eval_lit,atOutputs,fresh raw,writeKernel,←Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => (Slots.scale * Slots.scale * Slots.phase (out i && t)) *
    Slots.phase (eval (prev i) raw && t))]
  have hw (v o : Bool) : (∑ t : Bool, (Slots.scale * Slots.scale * Slots.phase (o && t)) *
    Slots.phase (v && t)) = if o = v then 1 else 0 := by simpa [Slots.phase] using write_bit v false o
  simp only [hw,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one]
  exact if_congr (Iff.intro funext (fun e i => congrFun e i)) rfl rfl

end DepthReduction.Seed
