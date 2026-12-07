module

public import DepthReduction.Uniform.TerminalMergePrepWritePrefix

/-! # The existing pass allocation contains the emitted write scratch interval -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev PrepWritePairScratch (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).WriteWork

def prepWriteScratchResource (c : ActiveChain) (p : PrepWritePairScratch c) : Res c :=
  .inr (.inr (.inr ⟨p.1,.inr (.inr (.inr (.inl p.2)))⟩))

private theorem prepWriteScratchResource_injective (c : ActiveChain) :
    Function.Injective (prepWriteScratchResource c) := by
  rintro ⟨J,x⟩ ⟨K,y⟩ same
  simp only [prepWriteScratchResource,Sum.inr.injEq,Sigma.mk.inj_iff] at same
  obtain ⟨rfl,z⟩ := same
  have eq := eq_of_heq z
  simp only [Sum.inr.injEq,Sum.inl.injEq] at eq
  cases eq
  rfl

private theorem prepWriteScratch_outside_banks {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (p : PrepWritePairScratch c) :
    prepWriteScratchResource c p ∉ retireRoster rows := by
  let r := prepWriteScratchResource c p
  have fixed : resourceRelabel h r = r := rfl
  intro live
  have hw := (retireRoster_mem_of_transport h rows order r).mp (fixed.symm ▸ live)
  have ht := (transported_wires h (.inr r)).mpr hw
  rw [receiverRelabel_fresh,fixed] at ht
  have appears : (Sum.inr r : Pos c) ∈ (transportedChain bs h).banks.flatMap List.flatten :=
    List.mem_toFinset.mp ht
  have named := transportedPosition_named h old appears
  change none = some _ at named
  contradiction

private theorem prepWriteScratch_after {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (p : PrepWritePairScratch c) :
    graphTail h rows + Fintype.card (InactiveCutHead rows) ≤
      (prepHeadNumbering h rows order old inj (prepWriteScratchResource c p)).val := by
  let r := prepWriteScratchResource c p
  let g := graphFreshNumbering h rows old inj
  let cut := cutHeadNumbering h rows order old inj
  have fixed : resourceRelabel h r = r := rfl
  have lateGraph : graphTail h rows ≤ (g r).val := by
    refine graphFreshNumbering_tail h rows order old inj r ?_ ?_
    · apply endpointFreshNumbering_tail h rows old inj r
      · rw [fixed]
        exact prepWriteScratch_outside_banks h rows order old p
      · rfl
      · rfl
    · rintro ⟨J,x⟩ clash
      rcases p with ⟨K,y⟩
      change graphPortRes ⟨J,x⟩ = prepWriteScratchResource c ⟨K,y⟩ at clash
      simp only [graphPortRes,prepWriteScratchResource,Sum.inr.injEq,Sigma.mk.inj_iff] at clash
      obtain ⟨rfl,eq⟩ := clash
      cases eq_of_heq eq
  have lateCut : graphTail h rows ≤ (cut r).val := by
    by_contra! lower
    let x := g.symm (cut r)
    have early : (g x).val < graphTail h rows := by rw [show g x = cut r from g.apply_symm_apply _]; exact lower
    have same := cutHeadNumbering_prefix h rows order old inj x early
    have xr : x = r := cut.injective (same.trans (g.apply_symm_apply _))
    exact (Nat.not_lt_of_ge lateGraph) (xr ▸ early)
  have off : isCutPairHead (resourceRelabel h r) ≠ true := by
    rw [fixed]
    exact Bool.false_ne_true
  have outside : ¬ (cut r).val < graphTail h rows + Fintype.card (InactiveCutHead rows) := by
    intro inside
    exact off ((cutHeadNumbering_cover h rows order old inj r).mp ⟨lateCut,inside⟩).1
  rw [prepHeadNumbering_fixed h rows order old inj r (fun hyp => off hyp.1)]
  exact Nat.le_of_not_gt outside

set_option maxHeartbeats 650000 in
/-- All of the native cubic work fits in the unused suffix of the actual
pass allocation. The witness is the existing write scratch, so no extra
ancillas are assumed to fit. -/
theorem prepWriteScratchFits (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (bank : Poly (Pos s.chain)) (perm : bank.Perm (actualPrepWriteBank s.chain)) :
    prepWritePrefix s h rows + 3*bank.length ≤
      (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain) := by
  let c := s.chain
  let tail := graphTail h rows + Fintype.card (InactiveCutHead rows)
  let number := prepHeadNumbering h rows order old inj
  let slot (p : PrepWritePairScratch c) := (number (prepWriteScratchResource c p)).val
  have ge (p : PrepWritePairScratch c) : tail ≤ slot p := prepWriteScratch_after h rows order old inj p
  let rank (p : PrepWritePairScratch c) : Fin (Fintype.card (Res c) - tail) :=
    ⟨slot p-tail,Nat.sub_lt_sub_right (ge p) (number (prepWriteScratchResource c p)).isLt⟩
  have inject : Function.Injective rank := by
    intro p q eq
    have eqRank := congrArg Fin.val eq
    change slot p-tail = slot q-tail at eqRank
    have same : slot p = slot q := by have hp := ge p; have hq := ge q; omega
    exact prepWriteScratchResource_injective c (number.injective (Fin.ext same))
  have fits := Fintype.card_le_of_injective rank inject
  rw [Fintype.card_fin,Fintype.card_sigma] at fits
  have tailFits : tail ≤ Fintype.card (Res c) := cutHeadNumbering_fits h rows order old inj
  have work := prepWriteScratchWidth c bank perm
  change ∑ J : Fin (nPairs c), Fintype.card (pairData c J).WriteWork ≤ _ at fits
  change ((activeNames c).length + Fintype.card s.spectators.Wire + graphTail h rows +
    Fintype.card (InactiveCutHead rows)) + 3*bank.length ≤
      (activeNames c).length + Fintype.card s.spectators.Wire + Fintype.card (Res c)
  dsimp only [tail] at fits tailFits
  omega

end

end DepthReduction.Uniform.TerminalMergeReceiver
