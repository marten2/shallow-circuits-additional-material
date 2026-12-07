module

public import DepthReduction.Uniform.TerminalMergeExteriorOut
public import DepthReduction.Uniform.TerminalMergeCutHeadHadamard
public import DepthReduction.Uniform.TerminalMergeCutHeadStability

/-! # Identify the serialized output mask with the actual manuscript row -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem retireRank_live_lt {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c))) (r : Res c)
    (live : resourceRelabel h r ∈ retireRoster rows) :
    (retireFreshNumbering h rows r).val < (retireRoster rows).length := by
  rw [retireFreshNumbering_active h rows r live]
  letI : DecidableEq (Res c) := Merge.decRes c
  letI : BEq (Res c) := @instBEqOfDecidableEq _ (Merge.decRes c)
  exact List.idxOf_lt_length_of_mem live

private theorem preserveRetireNumbering {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (early : (retireFreshNumbering h rows r).val < workspacePrefix rows) :
    cutHeadNumbering h rows order old inj r = retireFreshNumbering h rows r := by
  have e := endpointFreshNumbering_prefix h rows old inj r early
  have low : (endpointFreshNumbering h rows old inj r).val < endpointTail h rows := by
    rw [e]
    exact early.trans_le (Nat.le_add_right ..)
  have g := graphFreshNumbering_prefix h rows old inj r low
  rw [cutHeadNumbering_prefix h rows order old inj r (by rw [g]; exact low.trans_le (Nat.le_add_right ..)),g,e]

theorem retireBlock_cover {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c) :
    ((retireRoster rows).length ≤ (cutHeadNumbering h rows order old inj r).val ∧
      (cutHeadNumbering h rows order old inj r).val < workspacePrefix rows) ↔
      isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires := by
  let head := cutHeadNumbering h rows order old inj
  let retired := retireFreshNumbering h rows
  have transport (r : Res c) : isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires ↔
      (retireRoster rows).length ≤ (retired r).val ∧ (retired r).val < workspacePrefix rows := by
    rw [not_congr (retireRoster_mem_of_transport h rows order r).symm]
    by_cases live : resourceRelabel h r ∈ retireRoster rows
    · have low := retireRank_live_lt h rows r live
      simp only [live,not_true_eq_false,and_false,false_iff]
      exact fun yes => (Nat.not_le_of_lt low) yes.1
    · obtain ⟨lower,rest⟩ := retireFreshNumbering_off h rows r live
      have inside : (retired r).val < workspacePrefix rows ↔ isRetRes c r = true := by
        rw [← rest]
        unfold workspacePrefix
        change (retired r).val < _ ↔ (retired r).val - (retireRoster rows).length < _
        change (retireRoster rows).length ≤ (retired r).val at lower
        omega
      change (retireRoster rows).length ≤ (retired r).val at lower
      simp only [live,not_false_eq_true,and_true,lower,true_and,inside]
  change ((retireRoster rows).length ≤ (head r).val ∧ (head r).val < workspacePrefix rows) ↔ _
  constructor
  · rintro ⟨lower,upper⟩
    let w := retired.symm (head r)
    have oldWire : retired w = head r := retired.apply_symm_apply _
    have arg : (retired w).val < workspacePrefix rows := by rw [oldWire]; exact upper
    have agree := preserveRetireNumbering h rows order old inj w arg
    have same : w = r := head.injective (agree.trans oldWire)
    rw [← same]
    exact (transport w).mpr ⟨by rw [oldWire]; exact lower,arg⟩
  · intro on
    obtain ⟨lower,upper⟩ := (transport r).mp on
    rw [show head r = retired r from preserveRetireNumbering h rows order old inj r upper]
    exact ⟨lower,upper⟩

private theorem retiringW2_transported (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain) :
    physicalRetiringW2Cut s h rows old inj (cutHeadAmbient s h rows order old inj (.inr r)) =
      retiringW2 s.chain (.inr r) := by
  let e := endpointAmbient s h rows old inj
  let f := cutHeadAmbient s h rows order old inj
  have forward (w : Res s.chain) (on : retiringW2 s.chain (.inr w) = true) : f (.inr w) = e (.inr w) := by
    rcases w with ⟨J,⟨a,hw⟩⟩ | b | x | z
    · cases a <;> simp only [retiringW2,Bool.false_eq_true] at on
      case work a =>
        exact cutHeadAmbient_endpoint s h rows order old inj J a true
    all_goals simp only [retiringW2,Bool.false_eq_true] at on
  change (match e.symm (f (.inr r)) with | .inl _ => false | .inr w => retiringW2 s.chain (.inr w)) =
    retiringW2 s.chain (.inr r)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro on
    cases pos : e.symm (f (.inr r)) with
    | inl v => rw [pos] at on; contradiction
    | inr w =>
      rw [pos] at on
      have same : e (.inr w) = f (.inr r) := pos ▸ e.apply_symm_apply _
      have eq := f.injective ((forward w on).trans same)
      cases eq
      exact on
  · intro on
    rw [forward r on,Equiv.symm_apply_apply]
    exact on

set_option maxHeartbeats 850000 in
/-- On the common cut-head chart the emitted interval mask selects
exactly the original output Hadamard wires. -/
theorem outputIntervalCut_exact (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (w : (s.old.sum (Merge.mergeEmitter.fresh s)).Wire) :
    physicalOutputIntervalCut s h rows old inj (cutHeadAmbient s h rows order old inj w) =
      (match w with | .inl _ => false | .inr r => outHadamard s.chain r) := by
  let f := cutHeadAmbient s h rows order old inj
  let oldW := (activeNames s.chain).length + Fintype.card s.spectators.Wire
  cases w with
  | inl v =>
    have key : (f (.inl v)).val = (retainedLayout s.chain s.spectators (Fintype.equivFin _) v).val := rfl
    have early : (f (.inl v)).val < oldW := key ▸ (retainedLayout s.chain s.spectators (Fintype.equivFin _) v).isLt
    have first : ¬oldW + (retireRoster rows).length ≤ (f (.inl v)).val := by omega
    have next : ¬oldW + graphTail h rows ≤ (f (.inl v)).val := by omega
    have same : f (.inl v) = endpointAmbient s h rows old inj (.inl v) := rfl
    let cutCount := Fintype.card {x : Res s.chain // isCutPairHead x = true} -
      ((retireRoster rows).filter isCutPairHead).length
    have noRet : ¬(oldW+(retireRoster rows).length ≤ (f (.inl v)).val ∧
        (f (.inl v)).val < oldW+workspacePrefix rows) := fun a => first a.1
    have noCut : ¬(oldW+graphTail h rows ≤ (f (.inl v)).val ∧
        (f (.inl v)).val < oldW+graphTail h rows+cutCount) := fun a => next a.1
    change (decide _ || (decide _ || physicalRetiringW2Cut s h rows old inj (f (.inl v)))) = false
    rw [decide_eq_false noRet,decide_eq_false noCut,Bool.false_or,Bool.false_or,same]
    change (match (endpointAmbient s h rows old inj).symm ((endpointAmbient s h rows old inj) (.inl v)) with
      | .inl _ => false | .inr r => retiringW2 s.chain (.inr r)) = false
    rw [Equiv.symm_apply_apply]
  | inr r =>
    have retPart : (oldW + (retireRoster rows).length ≤ (f (.inr r)).val ∧
        (f (.inr r)).val < oldW + workspacePrefix rows) ↔
        isRetRes s.chain r = true ∧ (Sum.inr r : Pos s.chain) ∉ (mergeChain s.chain).wires := by
      change (_ ≤ oldW + (cutHeadNumbering h rows order old inj r).val ∧
        oldW + (cutHeadNumbering h rows order old inj r).val < _) ↔ _
      rw [← retireBlock_cover h rows order old inj r]
      omega
    dsimp only [oldW,f] at retPart
    have cutPart := cutHeadAmbient_cover s h rows order old inj r
    rw [inactiveCutHead_card] at cutPart
    have cutRet : isRetRes s.chain r = true → isCutRes s.chain r = true := by
      rcases r with w | ⟨w,j⟩ | b | q <;> simp [isRetRes,isCutRes]
    unfold physicalOutputIntervalCut outHadamard
    dsimp only
    rw [retiringW2_transported s h rows order old inj r,← Bool.or_assoc]
    apply congrArg (fun a => a || retiringW2 s.chain (.inr r))
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      retPart,cutPart]
    by_cases ret : isRetRes s.chain r = true
    · simp [ret,cutRet ret]
    · have off : isRetRes s.chain r = false := Bool.eq_false_iff.mpr ret
      simp [off]


/-- The actual manuscript output boundary read in the final physical chart. -/
def physicalOutputHadamardCut (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (i : Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) : Bool :=
  match (cutHeadAmbient s h rows order old inj).symm i with
  | .inl _ => false
  | .inr r => outHadamard s.chain r

theorem outputIntervalCut_eq (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    physicalOutputIntervalCut s h rows old inj = physicalOutputHadamardCut s h rows order old inj := by
  funext i
  let e := cutHeadAmbient s h rows order old inj
  have atIndex := outputIntervalCut_exact s h rows order old inj (e.symm i)
  simpa only [e,Equiv.apply_symm_apply,physicalOutputHadamardCut] using atIndex

end

end DepthReduction.Uniform.TerminalMergeReceiver
