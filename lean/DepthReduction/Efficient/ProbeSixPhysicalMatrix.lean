module

public import DepthReduction.Efficient.ProbeSixPhysicalWiring
public import DepthReduction.Efficient.ProbeSixFixedTranscript
public import DepthReduction.NamedWriteMatrix

/-! # Matrix entries on the physical six-qubit round layout -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.PhysicalMatrix

open Bank Circuit Circuit.TerminalChain Circuit.CutKernel Circuit.HiddenCuts
open Paper.Composition Pairing.RoundWriteKernel
open Circuit.NativeBank (basis tensor_basis)
open Slots (phase)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

abbrev Round (s : RoundState) := nextRound s (physicalExtra s)
abbrev layout (s : RoundState) := roundLayout s (physicalExtra s)
abbrev banks (s : RoundState) := WriteKernel.stages s.chain.cut s.chain.banks

theorem step_count (s : RoundState) : (Round s).chain.steps.length = (banks s).length := by
  rw [ActiveChain.steps_length]
  change (Efficient.rewrite s.chain.cut s.chain.banks).length = _
  rw [← WriteKernel.stage_banks, List.length_map]

/-- The active write matrix and the independent spectator kernel on the
actual optimized layout. The spectator input may be any joint ket. -/
theorem physical_matrix (s : RoundState) (x y : Basis) (η : Ket (Round s).spectators.Wire)
    (z : (Round s).spectators.Wire → Bool) :
    let bs := banks s
    let input := relabel (layout s) (tensor (basis (x ∘ Subtype.val)) η)
    let output := (Sum.elim (y ∘ Subtype.val) z) ∘ (layout s).symm
    execute (physicalSteps s) input output =
      ((∏ i : Clock bs, phase (eval (bs.get i).bank (mixed i.val x y))) *
        entries (before bs bs.length) (x ∘ Subtype.val) (y ∘ Subtype.val)) *
        run (ticks (spectatorCut s) 1 (Round s).chain.steps.length) η z := by
  intro bs state dest
  have middle : execute (Round s).chain.steps (basis (x ∘ Subtype.val)) (y ∘ Subtype.val) =
      (∏ i : Clock bs, phase (eval (bs.get i).bank (mixed i.val x y))) *
        entries (before bs bs.length) (x ∘ Subtype.val) (y ∘ Subtype.val) := by
    let F (ps : List (Poly Pairing.Wire)) :=
      let c : ActiveChain := ⟨Pairing.Wire, ps, Pairing.nextCut⟩
      execute c.steps (basis (x ∘ Subtype.val)) (y ∘ Subtype.val)
    have eq := congrArg F (WriteKernel.stage_banks s.chain.cut s.chain.banks)
    exact eq.symm.trans (WriteKernel.scheduled_matrix s.chain.cut s.chain.banks x y)
  change execute ((scheduled _ _ 1 (Round s).chain.steps).map (renameStep (layout s)))
    (relabel (layout s) (tensor (basis (x ∘ Subtype.val)) η)) dest = _
  rw [rename_execute, scheduled_product]
  have back : dest ∘ layout s = Sum.elim (y ∘ Subtype.val) z := by
    funext i
    change Sum.elim (y ∘ Subtype.val) z ((layout s).symm (layout s i)) = _
    rw [Equiv.symm_apply_apply]
  simp only [relabel, back, tensor]
  exact congrArg
    (fun v => v * run (ticks (spectatorCut s) 1 (Round s).chain.steps.length) η z) middle


/-- Extract the bit of each public name, including names omitted from the
active bank support. -/
def raw (s : RoundState) (x : PhysicalWire s → Bool) : Basis := fun w =>
  if h : w ∈ Placement.roundNames s.chain.banks s.chain.cut then
    x (.inr (.inl (.inl (.inl ⟨w,h⟩))))
  else false

@[simp] theorem raw_named (s : RoundState) (x : PhysicalWire s → Bool)
    (w : Placement.RoundNamed s.chain.banks s.chain.cut) :
    raw s x w.val = x (.inr (.inl (.inl (.inl w)))) := by
  simp [raw,w.property]

theorem raw_active (s : RoundState) (x : PhysicalWire s → Bool)
    (w : (Round s).chain.Register) :
    raw s x w.val = x (layout s (.inl w)) := by
  let q : Placement.RoundNamed s.chain.banks s.chain.cut :=
    ⟨w.val, Finset.mem_union_right _ w.property⟩
  exact raw_named s x q

def cutAt (s : RoundState) (j : ℕ) : PhysicalWire s → Bool
  | .inr (.inl (.inl (.inl w))) => Pairing.nextCut j w.val
  | _ => false

abbrev cuts (s : RoundState) :=
  Pairing.NamedWriteMatrix.seen (cutAt s) (banks s).length

def diagonal (s : RoundState) (x y : PhysicalWire s → Bool) :=
  ∏ i : Clock (banks s), phase (eval ((banks s).get i).bank (mixed i.val (raw s x) (raw s y)))

private theorem basis_relabel {U V : Type} (e : U ≃ V) (x : V → Bool) :
    relabel e (basis (x ∘ e)) = basis x := by
  classical
  funext y
  have h : y ∘ e = x ∘ e ↔ y = x := by
    constructor
    · intro h
      funext v
      obtain ⟨u,rfl⟩ := e.surjective v
      exact congrFun h u
    · exact congrArg (· ∘ e)
  simp [relabel,basis,h]

set_option maxHeartbeats 1200000 in
/-- Full matrix entry in physical names, including unused junction
coordinates, earlier data, and the factory workspace. -/
theorem matrix (s : RoundState) (x y : PhysicalWire s → Bool) :
    execute (physicalSteps s) (basis x) y = diagonal s x y * entries (cuts s) x y := by
  classical
  let bs := banks s
  let n := bs.length
  let a (z : PhysicalWire s → Bool) := raw s z ∘ Subtype.val (p := fun w => w ∈ (Round s).chain.wires)
  let b (z : PhysicalWire s → Bool) := z ∘ layout s ∘ Sum.inr
  have split (z : PhysicalWire s → Bool) : Sum.elim (a z) (b z) = z ∘ layout s := by
    funext i
    cases i with
    | inl w => exact raw_active s z w
    | inr w => rfl
  have back (z : PhysicalWire s → Bool) :
      Sum.elim (a z) (b z) ∘ (layout s).symm = z := by
    rw [split]
    funext w
    simp [Function.comp_def]
  have state : relabel (layout s) (tensor (basis (a x)) (basis (b x))) = basis x := by
    rw [← tensor_basis, split, basis_relabel]
  have eq := physical_matrix s (raw s x) (raw s y) (basis (b x)) (b y)
  let tested (w : Pairing.Wire) :=
    Pairing.nextCut ((Pairing.owner w).bank / 2 + 1) w &&
      decide ((Pairing.owner w).bank / 2 + 1 ≤ n)
  let hval (w : Pairing.Wire) : ℂ :=
    if tested w then Slots.scale * phase (raw s x w && raw s y w)
    else if raw s y w = raw s x w then 1 else 0
  let factor (ps : List (Poly Pairing.Wire)) :=
    ∏ w : (⟨Pairing.Wire, ps, Pairing.nextCut⟩ : ActiveChain).Register, hval w.val
  have actEq : entries (before bs n) (raw s x ∘ Subtype.val) (raw s y ∘ Subtype.val) =
      ∏ w : (Round s).chain.Register, hval w.val := by
    apply Eq.trans _ (congrArg factor (WriteKernel.stage_banks s.chain.cut s.chain.banks))
    apply Finset.prod_congr rfl
    intro w _
    simp [before,hval,tested,n]
  change execute (physicalSteps s) (relabel _ (tensor (basis (a x)) (basis (b x))))
      (Sum.elim (a y) (b y) ∘ _) =
    (diagonal s x y * entries (before bs n) (raw s x ∘ Subtype.val) (raw s y ∘ Subtype.val)) * _ at eq
  rw [state,back,Pairing.NamedWriteMatrix.hidden_matrix _ (spectator_cut_unique s),step_count,actEq] at eq
  rw [eq,mul_assoc]
  congr 1
  let f (q : PhysicalWire s) :=
    if q ∈ cuts s then Slots.scale * phase (x q && y q)
    else if y q = x q then 1 else (0 : ℂ)
  change _ = ∏ q, f q
  rw [← (layout s).prod_comp f, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro w _
    have hits : layout s (.inl w) ∈ cuts s ↔ tested w.val := by
      simp only [cuts,Pairing.NamedWriteMatrix.seen,tested,Finset.mem_filter,Finset.mem_univ,true_and,
        Bool.and_eq_true,decide_eq_true_eq]
      change (∃ k, 0 < k ∧ k ≤ n ∧ Pairing.nextCut k w.val) ↔ _
      rcases w with ⟨w,hw⟩
      cases w <;> simp [Pairing.nextCut,Pairing.owner]
    simp only [f,hval,hits,raw_active]
  · apply Finset.prod_congr rfl
    intro w _
    have hits : layout s (.inr w) ∈ cuts s ↔
        w ∈ Pairing.NamedWriteMatrix.seen (spectatorCut s) n := by
      simp only [cuts,Pairing.NamedWriteMatrix.seen,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    simp only [f,hits,b,Function.comp_apply]
    rfl


private theorem diagonal_mix (s : RoundState) (x y : PhysicalWire s → Bool) :
    diagonal s x (mix (cuts s) x y) = diagonal s x y := by
  classical
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  funext w
  dsimp only [mixed]
  split
  · rename_i h
    by_cases hw : w ∈ Placement.roundNames s.chain.banks s.chain.cut
    · let q : PhysicalWire s := .inr (.inl (.inl (.inl ⟨w,hw⟩)))
      have hit : q ∈ cuts s := by
        have hh := Bool.and_eq_true_iff.mp h
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
        exact ⟨(Pairing.owner w).bank/2+1, by omega,
          (of_decide_eq_true hh.2).trans (Nat.le_of_lt i.isLt),hh.1⟩
      simp [raw,hw,mix,show (.inr (.inl (.inl (.inl ⟨w,hw⟩)))) = q from rfl,hit]
    · simp [raw,hw]
  · rfl

open Pairing.RoundWriteClocks in
abbrev oldTerminalTargets (s : RoundState) : Finset s.fresh.Wire :=
  targets s.chain.banks s.chain.cut endBit

abbrev terminalEmbed (s : RoundState) : s.fresh.Wire ↪ PhysicalWire s :=
  Function.Embedding.inr.trans (oldOnPhysical s)

/-- The physical ports on which the exterior applies its final Hadamards. -/
def terminalTargets (s : RoundState) : Finset (PhysicalWire s) :=
  (oldTerminalTargets s).map (terminalEmbed s)

open Pairing.RoundWriteClocks in
theorem terminal_cut_fresh (s : RoundState) {q : PhysicalWire s}
    (terminal : q ∈ terminalTargets s) : q ∉ cuts s := by
  classical
  unfold terminalTargets at terminal
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp terminal
  have bit : onFresh endBit u = true := (mem_targets _ _ _ _).mp hu
  have off (j : ℕ) : cutAt s j (terminalEmbed s u) = false := by
    obtain u|u := u
    · change endBit u.val = true at bit
      change Pairing.nextCut j u.val = false
      obtain ⟨name,_⟩ := u
      cases name <;> simp_all [endBit,Pairing.nextCut]
    · cases bit
  intro h
  obtain ⟨j,_,_,hit⟩ := (Finset.mem_filter.mp h).2
  change cutAt s j (terminalEmbed s u) = true at hit
  rw [off j] at hit
  cases hit


private theorem fixed_off_readout {s : RoundState} {x y : PhysicalWire s → Bool}
    (nonzero : entries (cuts s ∪ terminalTargets s) x y ≠ 0) {q : PhysicalWire s}
    (off : q ∉ cuts s ∪ terminalTargets s) : x q = y q := by
  by_contra neq
  apply nonzero
  exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [off, Ne.symm neq])

open Pairing.RoundWriteClocks in
theorem stationary_of_nonzero_entries (s : RoundState) {x y : PhysicalWire s → Bool}
    (nonzero : entries (cuts s ∪ terminalTargets s) x y ≠ 0) :
    WriteKernel.Stationary (raw s x) (raw s y) := by
  classical
  intro w nonterminal uncut
  by_cases hw : w ∈ Placement.roundNames s.chain.banks s.chain.cut
  · let n : Placement.RoundNamed s.chain.banks s.chain.cut := ⟨w,hw⟩
    let q : PhysicalWire s := .inr (.inl (.inl (.inl n)))
    have uncutPhysical : q ∉ cuts s := by
      intro hit
      obtain ⟨k,_,_,on⟩ := (Finset.mem_filter.mp hit).2
      change Pairing.nextCut k w = true at on
      exact uncut ((Pairing.nextCut_owner on) ▸ on)
    have unterminated : q ∉ terminalTargets s := by
      intro hit
      obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp (show q ∈ (oldTerminalTargets s).map (terminalEmbed s) from hit)
      have bit : onFresh endBit u = true := (mem_targets _ _ _ _).mp hu
      obtain u|u := u
      · change Sum.inr (Sum.inl (Sum.inl (Sum.inl (⟨u.val,_⟩ : Placement.RoundNamed
            s.chain.banks s.chain.cut)))) = q at eq
        have same : u.val = w := congrArg Subtype.val
          (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj eq))))
        change endBit u.val = true at bit
        rw [same] at bit
        cases w <;> simp_all [endBit,Pairing.TerminalWrites.nonterminal]
      · cases bit
    rw [raw_named s x n, raw_named s y n]
    exact fixed_off_readout nonzero (Finset.notMem_union.mpr ⟨uncutPhysical,unterminated⟩)
  · simp [raw,hw]

/-- The old data register is an unmodified spectator during the bank
schedule and the terminal readout. -/
theorem old_word_of_nonzero_entries (s : RoundState) {x y : PhysicalWire s → Bool}
    (nonzero : entries (cuts s ∪ terminalTargets s) x y ≠ 0) :
    x ∘ Sum.inl = y ∘ Sum.inl := by
  classical
  funext w
  apply fixed_off_readout nonzero
  apply Finset.notMem_union.mpr
  constructor
  · intro hit
    obtain ⟨j,_,_,on⟩ := (Finset.mem_filter.mp hit).2
    cases on
  · intro hit
    obtain ⟨u,_,eq⟩ := Finset.mem_map.mp
      (show Sum.inl w ∈ (oldTerminalTargets s).map (terminalEmbed s) from hit)
    cases eq

open Pairing.RoundWriteClocks in
private theorem terminal_sweep (s : RoundState) (ψ : Ket (PhysicalWire s)) :
    run (physicalTerminalRead s) ψ =
      sweep (((oldTerminalTargets s).toList.map (terminalEmbed s)).map Gate.H) ψ := by
  let qs := oldTerminalTargets s
  let chosen : Finset s.fresh.Wire := Finset.univ.filter (fun w => decide (w ∈ qs) = true)
  have filter_eq : chosen = qs := by ext w; simp [chosen]
  change sweep ((chosen.toList.map Gate.H).map (Gate.rename Function.Embedding.inr) |>.map
    (Gate.rename (oldOnPhysical s))) ψ = _
  rw [filter_eq]
  simp only [List.map_map]
  rfl

set_option maxHeartbeats 1200000 in
/-- The terminal Hadamards contribute one further Fourier entry at each
terminal target and leave the bank phase unchanged. -/
theorem terminal_matrix (s : RoundState) (x y : PhysicalWire s → Bool) :
    run (physicalTerminalRead s) (execute (physicalSteps s) (basis x)) y =
      diagonal s x y * entries (cuts s ∪ terminalTargets s) x y := by
  classical
  let qs := (oldTerminalTargets s).toList.map (terminalEmbed s)
  have nd : qs.Nodup := (oldTerminalTargets s).nodup_toList.map (terminalEmbed s).injective
  have set_eq : qs.toFinset = terminalTargets s := by
    ext w
    simp [qs,terminalTargets]
  have fresh (w : PhysicalWire s) (hw : w ∈ qs) : w ∉ cuts s := by
    apply terminal_cut_fresh s
    rw [← set_eq]
    exact List.mem_toFinset.mpr hw
  have mid : execute (physicalSteps s) (basis x) =
      fun z => diagonal s x (mix (cuts s) x z) * entries (cuts s) x z := by
    funext z
    rw [matrix,diagonal_mix]
  rw [terminal_sweep,mid]
  change sweep (qs.map Gate.H) _ _ = _
  rw [on_cuts _ qs nd fresh, set_eq]
  exact congrArg (· * entries (cuts s ∪ terminalTargets s) x y) (diagonal_mix s x y)

/-- Full amplitude expansion after all internal and terminal readouts,
allowing arbitrary correlated input on the other physical wires. -/
theorem terminal_amplitude (s : RoundState) (ψ : Ket (PhysicalWire s)) (y : PhysicalWire s → Bool) :
    run (physicalTerminalRead s) (execute (physicalSteps s) ψ) y =
      ∑ x, ψ x * (diagonal s x y * entries (cuts s ∪ terminalTargets s) x y) := by
  classical
  have expand : ψ = ∑ x, ψ x • basis x := by
    funext w
    simp [Finset.sum_apply,basis,mul_ite]
  rw [← linearRun_apply, ← executeLinear_apply]
  conv_lhs => rw [expand, map_sum, map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    linearRun_apply,executeLinear_apply,terminal_matrix]

end
end DepthReduction.Efficient.ProbeSix.PhysicalMatrix
