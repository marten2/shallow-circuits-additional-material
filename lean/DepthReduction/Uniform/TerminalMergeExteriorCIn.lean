module

public import DepthReduction.Uniform.TerminalMergeExteriorMask
public import DepthReduction.Uniform.TerminalMergeEndpointLayout

/-! # Physical input routing row on the constructive endpoint chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalSourceNamedFrame TerminalMergeSchedule

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The merge routing Hadamards in the same chart used for Bell endpoints. -/
def physicalInputRoutingCut (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (i : Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) : Bool :=
  match (endpointAmbient s h rows name inj).symm i with
  | .inl (.inl a) => cInHadamard s.chain (.inl a)
  | .inl (.inr _) => false
  | .inr w => cInHadamard s.chain (.inr w)

private theorem inputRoutingCut_split (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (i : Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) :
    (physicalOldRoutingCut s.chain _ i ||
      decide (∃ w : Res s.chain, (endpointAmbient s h rows name inj (.inr w)).val = i.val ∧
        exteriorWorkHadamard s.chain false w = true)) = physicalInputRoutingCut s h rows name inj i := by
  let e := endpointAmbient s h rows name inj
  have pos := congrArg Fin.val (e.apply_symm_apply i)
  change (e (e.symm i)).val = i.val at pos
  change _ = (match e.symm i with
    | .inl (.inl a) => cInHadamard s.chain (.inl a)
    | .inl (.inr _) => false
    | .inr w => cInHadamard s.chain (.inr w))
  have witness (w : Res s.chain) (q : (e (.inr w)).val = i.val) : e.symm i = .inr w := by
    rw [← show e (.inr w) = i from Fin.ext q, Equiv.symm_apply_apply]
  cases loc : e.symm i with
  | inl v =>
    cases v with
    | inl a =>
      rw [loc] at pos
      change (activeDepthLayout s.chain a).val = i.val at pos
      have low := pos ▸ (activeDepthLayout s.chain a).isLt
      have no : ¬∃ w : Res s.chain, (e (.inr w)).val = i.val ∧
          exteriorWorkHadamard s.chain false w = true := by
        rintro ⟨w,q,_⟩
        have impossible := witness w q
        rw [loc] at impossible
        contradiction
      rw [decide_eq_false no,Bool.or_false,physicalOldRoutingCut,dite_eq_left low]
      have idx : (⟨i.val,low⟩ : Fin (activeNames s.chain).length) = activeDepthLayout s.chain a := Fin.ext pos.symm
      rw [idx,Equiv.symm_apply_apply]
    | inr v =>
      rw [loc] at pos
      change (activeNames s.chain).length + ((Fintype.equivFin _) v).val = i.val at pos
      have low : ¬i.val < (activeNames s.chain).length := by omega
      have no : ¬∃ w : Res s.chain, (e (.inr w)).val = i.val ∧
          exteriorWorkHadamard s.chain false w = true := by
        rintro ⟨w,q,_⟩
        have impossible := witness w q
        rw [loc] at impossible
        contradiction
      rw [decide_eq_false no,physicalOldRoutingCut,dite_eq_right low]
      rfl
  | inr w =>
    rw [loc] at pos
    change (activeNames s.chain).length + Fintype.card s.spectators.Wire +
      (endpointFreshNumbering h rows name inj w).val = i.val at pos
    have low : ¬i.val < (activeNames s.chain).length := by omega
    rw [physicalOldRoutingCut,dite_eq_right low,Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨v,q,on⟩
      have identified := witness v q
      rw [loc] at identified
      cases identified
      exact on
    · intro on
      exact ⟨w,congrArg Fin.val (show e (.inr w) = i from loc ▸ e.apply_symm_apply i),on⟩

/-- Emit every old and fresh input routing H in one native clock. -/
def inputRoutingRowSerializer (width : Query) (resolve : ℕ → Query → Query) : Transducer :=
  exteriorMaskRowSerializer width (orQuery (oldRoutingMask width.outputDegree)
    (freshWorkRoutingMask false width.outputDegree resolve))

set_option maxHeartbeats 650000 in
theorem inputRoutingRowSerializer_output (width : Query) (resolve : ℕ → Query → Query)
    (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (size : width.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))
    (resolveWork : let t := mergeTape cuts (encodedBanks s.chain name)
      ∀ (k : ℕ) (code : Query) (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (p : ℕ),
      p < (t.length+2)^k →
      code.eval t p = factorPositionCode (fun x : s.chain.Register => name x.val) (workPos J a) →
      (resolve k code).eval t p =
        (endpointAmbient s h rows (fun x => name x.val)
          (inj.comp Subtype.val_injective) (.inr (exteriorWorkResource J a))).val) :
    (inputRoutingRowSerializer width resolve).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList putGate (sortedBoundaryRow
        (physicalInputRoutingCut s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)))) := by
  let k := width.outputDegree
  let e := endpointAmbient s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)
  let place : Res s.chain ↪ _ := Function.Embedding.inr.trans e.toEmbedding
  apply exteriorMaskRowSerializer_output _ _ _ _ size
  intro i
  have cap := size ▸ width.eval_lt (mergeTape cuts (encodedBanks s.chain name)) 0
  have room := i.isLt.trans cap
  have old := oldRoutingMask_eval k s.chain name inj cuts table hd i.val room
  have fresh := freshWorkRoutingMask_eval false k _ resolve s.chain name inj cuts table hd place i.val room
    (fun J a p room code => resolveWork _ _ J a p room code)
  rw [orQuery_eval old fresh]
  exact congrArg Bool.toNat (inputRoutingCut_split s h rows _ _ i)

end

end DepthReduction.Uniform.TerminalMergeReceiver
