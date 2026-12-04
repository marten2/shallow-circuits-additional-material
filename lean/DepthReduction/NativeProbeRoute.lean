module

public import DepthReduction.NativeChoi
public import DepthReduction.PairingSemantics
public import DepthReduction.PreparationGraph

/-! # Native normalized contraction of the paper's path probes

At a selected station every path, including the dummy paths, participates in
a physical EPR preparation and a Bell connection. The incoming endpoints
supply the Z labels and the outgoing endpoints supply the X labels.
-/

@[expose] public section

namespace DepthReduction.ProbeProgram.Native
open Circuit NativeBank Seed.Native ProbeAmplitude

def value (x : Bit) := x == 1
def sign (x : Bit) := Slots.phase (value x)
def word (w : Fin n → Bit) := fun q => value (w q)

private theorem value_add (a b : Bit) : value (a+b) = xor (value a) (value b) := by decide +revert

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  simp only [sign,value_add]
  cases value a <;> cases value b <;> norm_num [Slots.phase]

private theorem value_mul (a b : Bit) : value (a*b) = (value a && value b) := by decide +revert

private theorem sum_sign (s : Finset ι) (f : ι → Bit) : sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [sign,value,Slots.phase]
  | insert i s hi ih => simp [hi,sign_add,ih]

theorem character_pair (x z : Fin n → Bit) : character (word x) (word z) = sign (pair z x) := by
  rw [pair,sum_sign]
  simp [character,word,sign,value_mul,Bool.and_comm]

noncomputable def signedState (s : State (Fin n)) : Ket (Fin n) := sign s.sign • basis (word s.word)

/-- One native Choi circuit and its two Bell outcome registers. The matching
of physical wires is the inverse permutation when indexed by output port. -/
noncomputable def hopBranch (h : ProbeAmplitude.Hop (Fin n)) (ψ : Ket (Fin n)) : Ket (Fin n) := fun out =>
  run (teleportMatched h.matchRail.symm []) (tripleInput ψ) (Sum.elim (Sum.elim (word h.z) (word h.x)) out)

theorem hop_smul (h : ProbeAmplitude.Hop (Fin n)) (c : ℂ) (ψ : Ket (Fin n)) :
    hopBranch h (c • ψ) = c • hopBranch h ψ := by
  funext y
  simp only [hopBranch,teleport_matched_exact,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; ring

theorem hop_exact (h : ProbeAmplitude.Hop (Fin n)) (s : State (Fin n)) :
    hopBranch h (signedState s) = Slots.scale^(2*n) • signedState (hop h s) := by
  rw [signedState,hop_smul]
  funext out
  simp only [hopBranch,teleport_matched_basis,run_nil,Sum.elim_inl,Sum.elim_inr,
    Pi.smul_apply,smul_eq_mul,signedState,hop,sign_add]
  change sign s.sign * (Slots.scale^(2*n) * character (word s.word) (word h.z) *
    basis (fun i => xor (value (s.word (h.matchRail.symm i))) (value (h.x i))) out) = _
  rw [character_pair]
  have w : word (fun j => s.word (h.matchRail.symm j) + h.x j) = _ :=
    funext (fun j => value_add (s.word (h.matchRail.symm j)) (h.x j))
  rw [w]
  ring

/-- Contract a whole bundle in program order, without discarding idle paths. -/
noncomputable def contract (hs : List (ProbeAmplitude.Hop (Fin n))) (ψ : Ket (Fin n)) : Ket (Fin n) :=
  hs.foldl (fun φ h => hopBranch h φ) ψ

theorem contract_smul (hs : List (ProbeAmplitude.Hop (Fin n))) (c : ℂ) (ψ : Ket (Fin n)) :
    contract hs (c • ψ) = c • contract hs ψ := by
  induction hs generalizing ψ with
  | nil => rfl
  | cons h hs ih => change contract hs (hopBranch h (c • ψ)) = _; rw [hop_smul,ih]; rfl

theorem contract_exact (hs : List (ProbeAmplitude.Hop (Fin n))) (s : State (Fin n)) :
    contract hs (signedState s) = Slots.scale^(2*n*hs.length) • signedState (ProbeAmplitude.run hs s) := by
  induction hs generalizing s with
  | nil => simp [contract,ProbeAmplitude.run]
  | cons h hs ih =>
    change contract hs (hopBranch h (signedState s)) = _
    rw [hop_exact,contract_smul,ih,smul_smul,←pow_add]
    simp [ProbeAmplitude.run,Nat.mul_add,Nat.add_comm]

theorem physicalHop_exact (n : ℕ) (v : α → Bool) (rail : Bool) (stamp : α × ProbeProgram.Hop α)
    (s : State (Fin (n+1))) :
    let h := physicalHop n v rail stamp
    hopBranch h (signedState s) = Slots.scale^(2*(n+1)) • signedState (hop h s) :=
  hop_exact ..

def exitBank (p : Fin n) : Bank.Poly (Register n) := [[.inl p,.inr p]]

noncomputable def exitProgram (p : Fin n) :=
  NativeBank.compile (exitBank p) ++ parallel (parallel [allH n] [allH n]) ([] : Program (NativeBank.Work (exitBank p)))

/-- Apply the accepting CZ and read both complete bundles in X. The output
argument fixes every X record and returns all workspace to zero. -/
noncomputable def exitAmp (p : Fin n) (r t : Fin n → Bit) (ψ φ : Ket (Fin n)) :=
  run (exitProgram p) (cleanInput (tensor ψ φ)) (Sum.elim (Sum.elim (word r) (word t)) (fun _ => false))

private theorem exit_formula (p : Fin n) (r t : Fin n → Bit) (ψ φ : Ket (Fin n)) :
    exitAmp p r t ψ φ = run (parallel [allH n] [allH n]) (NativeBank.action (exitBank p) (tensor ψ φ))
      (Sum.elim (word r) (word t)) := by
  simp only [exitAmp,exitProgram,run_append,NativeBank.compile_exact,logical_action,cleanInput,Sum.elim_inr]
  rfl

private theorem exit_basis (p : Fin n) (a b r t : Fin n → Bit) :
    exitAmp p r t (basis (word a)) (basis (word b)) =
      Slots.scale^(2*n) * sign (a p*b p) * sign (pair r a) * sign (pair t b) := by
  have phase : NativeBank.action (exitBank p) (tensor (basis (word a)) (basis (word b))) =
      sign (a p*b p) • tensor (basis (word a)) (basis (word b)) := by
    funext y
    by_cases ea : y ∘ Sum.inl = word a <;> by_cases eb : y ∘ Sum.inr = word b
    · have ha := congrFun ea p
      have hb := congrFun eb p
      simp [NativeBank.action,exitBank,Bank.eval,tensor,basis,ea,eb,sign,value_mul] at *
      rw [ha,hb]; rfl
    all_goals simp [NativeBank.action,tensor,basis,ea,eb]
  rw [exit_formula,phase,←linearRun_apply,map_smul,linearRun_apply,parallel_run,run_singleton,run_singleton]
  change sign _ * (sweep (allH n).gates (basis (word a)) (word r) * sweep (allH n).gates (basis (word b)) (word t)) = _
  rw [hadamard_basis,hadamard_basis,character_pair,character_pair,show 2*n=n+n by omega,pow_add]
  ring

private theorem exit_scalars (p : Fin n) (r t : Fin n → Bit) (c d : ℂ) (ψ φ : Ket (Fin n)) :
    exitAmp p r t (c • ψ) (d • φ) = c*d*exitAmp p r t ψ φ := by
  have lin : NativeBank.action (exitBank p) (tensor (c • ψ) (d • φ)) =
      (c*d) • NativeBank.action (exitBank p) (tensor ψ φ) := by
    funext y; simp only [NativeBank.action,tensor,Pi.smul_apply,smul_eq_mul]; ring
  rw [exit_formula,lin,←linearRun_apply,map_smul,linearRun_apply,exit_formula]
  rfl

/-- Full native branch of the route addressed by the paper bank, including
the accepting graph edge, all readout amplitudes and the zero-input scalar. -/
theorem routed_probe (r : Route α) (v : α → Bool) (a b : Bit) :
    let k := r.program.length
    let p := Fin.last k
    let left := contract (r.hops v false) (signedState (insertBit vacuum 0 a 0))
    let right := contract (r.hops v true) (signedState (insertBit vacuum 0 b 0))
    exitAmp p (r.exitWord v false) (r.exitWord v true) left right =
      Slots.scale^(2*(k+1)*(2*k+1)) *
        sign (r.exponent v 0 0 + bit (r.controls.all v)*a*b +
          a*bit (Bank.eval (r.compile false) v) + b*bit (Bank.eval (r.compile true) v)) := by
  dsimp only
  rw [←Route.exponent_eq]
  rw [contract_exact,contract_exact,exit_scalars]
  simp only [signedState,exit_scalars,exit_basis,Route.exponent,ProbeAmplitude.read,sign_add,Route.hops,List.length_map]
  rw [show ∀ k : ℕ, 2*(k+1)*(2*k+1) = (2*(k+1)*k + 2*(k+1)*k) + 2*(k+1) by intro k; ring, pow_add,pow_add]
  ring

open CoherentWrite

abbrev Port (n : ℕ) := Bool × Fin (n+1)
abbrev Control (n : ℕ) := Option (Port n)
abbrev GraphRegister (n : ℕ) := Control n ⊕ Port n

/-- For every outgoing rail/address the two candidates are its own port and
the predecessor under cyclic rotation. The header bit selects the matching. -/
def portPolynomial (p : Port n) : Bank.Poly (Control n) :=
  Bank.select (Bank.lit none) (Bank.lit (some p)) (Bank.lit (some (p.1,(finRotate _).symm p.2)))

def graphWord (n : ℕ) (v : α → Bool) (stamp : α × ProbeProgram.Hop α) : GraphRegister n → Bool :=
  Sum.elim (fun | none => v stamp.1 | some (b,i) => v (stamp.2.incoming b i))
    (fun (b,i) => v (stamp.2.outgoing b i))

/-- The conjugated native signs act on an arbitrary coherent word, including
a superposition of selector values and targets entangled with the controls. -/
theorem coherent_ports (n : ℕ) (ψ : Ket (GraphRegister n)) :
    run (CoherentWrite.compile (portPolynomial (n := n))) (cleanInput ψ) =
      cleanInput (fun x => ψ (Sum.elim (x ∘ Sum.inl) (fun p => xor (x (.inr p))
        (x (.inl (some (p.1,if x (.inl none) then (finRotate _).symm p.2 else p.2))))))) := by
  rw [write_exact]
  apply congrArg cleanInput
  funext x; apply congrArg ψ; funext p
  cases p with
  | inl a => rfl
  | inr p =>
    obtain ⟨b,i⟩ := p
    cases h : x (.inl none) <;> simp [move,controls,values,portPolynomial,Bank.eval_select,Bank.eval_lit,
      Function.comp_def,h]

private theorem phaseEdges (es : List (α × α)) (v : α → Bool) :
    Slots.phase (PreparationGraph.bit es v) =
      (es.map fun p => Slots.phase (v p.1 && v p.2)).prod := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    have phase_add (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
      cases a <;> cases b <;> norm_num [Slots.phase]
    change Slots.phase (xor _ (PreparationGraph.bit ps v)) = _
    rw [phase_add,ih]; rfl

private theorem indexed_product (n : ℕ) (f : ℕ → ℂ) : ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  rw [←List.prod_ofFn]
  congr 1; apply List.ext_getElem <;> simp

private theorem hop_index (n : ℕ) (v : Pairing.Wire → Bool) (stamp : Pairing.Wire × ProbeProgram.Hop Pairing.Wire)
    (b : Bool) (i : Fin (n+1)) :
    ((physicalHop n v b stamp).matchRail i).val = if v stamp.1 then (i.val+1)%(n+1) else i.val := by
  cases h : v stamp.1 <;> simp only [physicalHop,h,ite_true,Bool.false_eq_true,ite_false,Equiv.refl_apply]
  rw [finRotate_apply,Fin.val_add]
  simp [Nat.add_mod_mod]

/-- Exact equality with the graph computed by the paper compiler on its own
wire addresses. In the shifted matching the physical successor wraps from
the final port to zero. -/
theorem emitted_graph (n : ℕ) (v : Pairing.Wire → Bool) (stamp : Pairing.Wire × ProbeProgram.Hop Pairing.Wire) :
    Slots.phase (PreparationGraph.bit (Pairing.hopEdges stamp.2 (n+1) (v stamp.1)) v) =
      signs (values (portPolynomial (n := n))) controls (graphWord n v stamp) := by
  have one (b : Bool) :
      (∏ i : Fin (n+1), Slots.phase (v (stamp.2.incoming b i) &&
        v (stamp.2.outgoing b (if v stamp.1 then (i.val+1)%(n+1) else i.val)))) =
      ∏ i : Fin (n+1), CoherentWrite.sign (values portPolynomial) (b,i) (graphWord n v stamp) := by
    rw [← Equiv.prod_comp ((physicalHop n v b stamp).matchRail)
      (fun i => CoherentWrite.sign (values portPolynomial) (b,i) (graphWord n v stamp))]
    apply Finset.prod_congr rfl
    intro i _
    rw [←hop_index n v stamp b i]
    cases h : v stamp.1 <;> simp [CoherentWrite.sign,values,portPolynomial,Bank.eval_select,Bank.eval_lit,
      graphWord,Function.comp_def,physicalHop,h,Bool.and_comm]
  rw [phaseEdges]
  simp only [Pairing.hopEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
    List.prod_append,List.map_map,Function.comp_def,indexed_product,one]
  simp only [signs,controls,Finset.prod_map_toList,Fintype.prod_prod_type,Fintype.prod_bool]
  exact mul_comm ..

/-- Each switch in the emitted program plus its prepared default realizes
the coherent graph of that physical station on both rails. -/
theorem emitted_switch (r : Route Pairing.Wire) (v : Pairing.Wire → Bool) (sw : Pairing.Switch)
    (occurs : sw ∈ Pairing.routeSwitches r) :
    ∃ stamp ∈ r.program, sw.control = stamp.1 ∧
      Slots.phase (xor (PreparationGraph.bit (Pairing.hopEdges stamp.2 (r.program.length+1) false) v)
        (v sw.control && PreparationGraph.bit sw.difference v)) =
        signs (values (portPolynomial (n := r.program.length))) controls (graphWord r.program.length v stamp) := by
  obtain ⟨stamp,hs,rfl⟩ := List.mem_map.mp occurs
  refine ⟨stamp,hs,rfl,?_⟩
  rw [← emitted_graph r.program.length v stamp]
  change Slots.phase (xor _ (v stamp.1 && PreparationGraph.bit _ v)) = _
  rw [Pairing.hop_difference]
  cases h : v stamp.1 <;> simp

end DepthReduction.ProbeProgram.Native
