module

public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalAmps
public import DepthReduction.Uniform.TerminalMergePrepSwapBellAction
public import DepthReduction.Uniform.TerminalMergeCatalystFamily

/-! # Exact four-stage swap on the original clean pair family -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def cleanBellPairOp (P : PairData) (inv : Bool) : Ket P.Res → Ket P.Res :=
  if inv then P.onRes (run P.bellConjInvProg) else P.onRes (run P.bellConjProg)

private theorem paddedBellPairOp_exact (P : PairData) (φ : Ket P.Res) : ∀ inv : Bool,
    @run P.PWire P.pWireDec (if inv then P.uBellInvProg else P.uBellProg) (catalystZeroPad φ) =
      catalystZeroPad (cleanBellPairOp P inv φ)
  | false => by
    rw [ite_eq_right Bool.false_ne_true,cleanBellPairOp,ite_eq_right Bool.false_ne_true]
    simpa only [cleanInput_catalystZeroPad] using P.uBell_exact φ
  | true => by
    rw [ite_eq_left rfl,cleanBellPairOp,ite_eq_left rfl]
    simpa only [cleanInput_catalystZeroPad] using P.uBellInv_exact φ

/-- The two original Bell clocks preserve the pair-clean family on the same
physical placement used for the outer and inner native controlled swaps. -/
theorem physicalPrepBell_cleanPairAmps {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (bound stride : ℕ) (inv : Bool)
    (arity : ∀ J : Fin (nPairs c), ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound)
    (fit : ∀ J : Fin (nPairs c), (pairData c J).D2.length ≤ stride)
    (φ : ∀ J : Fin (nPairs c), Ket (pairData c J).Res) (rest : Ket (Fin N))
    (independent : IndependentOfPairs c place rest) :
    run (physicalPrepBell place bound stride inv) (cleanPairAmps c place φ rest) =
      cleanPairAmps c place (fun J => cleanBellPairOp (pairData c J) inv (φ J)) rest := by
  let W := fun J : Fin (nPairs c) => (pairData c J).PWire
  let e := (pairPlace c).trans place
  let js := List.finRange (nPairs c)
  let nd := List.nodup_finRange (nPairs c)
  let p := fun J : Fin (nPairs c) => if inv then (pairData c J).uBellInvProg else (pairData c J).uBellProg
  let χ : ∀ J, Ket (W J) := fun J => cleanInput (φ J)
  let η : ∀ J, Ket (W J) := fun J => cleanInput (cleanBellPairOp (pairData c J) inv (φ J))
  letI : ∀ J, DecidableEq (W J) := fun J => (pairData c J).pWireDec
  have rows : (fun J => run (p J) (χ J)) = η :=
    funext fun J => by
      change @run _ (pairData c J).pWireDec (p J) (cleanInput (φ J)) =
        cleanInput (cleanBellPairOp (pairData c J) inv (φ J))
      simp only [cleanInput_catalystZeroPad]
      exact paddedBellPairOp_exact (pairData c J) (φ J) inv
  calc
    _ = run ((manuscriptPrepBell c inv).map (Layer.rename place)) (cleanPairAmps c place φ rest) :=
      physicalPrepBell_action place bound stride inv arity fit _
    _ = run (FamilyPreparation.program W e js nd p) (fun x => TelFamily.amps W e js χ x * rest x) :=
      TelFamily.program_widen W (pairPlace c) js nd place p _
    _ = (fun x => TelFamily.amps W e js (fun J => run (p J) (χ J)) x * rest x) :=
      TelFamily.program_amps W e js nd p χ rest independent
    _ = _ := congrArg (fun f x => TelFamily.amps W e js f x * rest x) rows

/-- The outer swap, Bell clocks, inner swap and inverse Bell clocks give the
manuscript `U_sw` pair states on the shared physical chart. -/
theorem physicalPrepSwap_cleanPairAmps {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (bound stride : ℕ)
    (arity : ∀ J : Fin (nPairs c), ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound)
    (fit : ∀ J : Fin (nPairs c), (pairData c J).D2.length ≤ stride)
    (φ : ∀ J : Fin (nPairs c), Ket (pairData c J).Res) (rest : Ket (Fin N))
    (independent : IndependentOfPairs c place rest) :
    run (physicalPrepBell place bound stride true)
      (run (physicalPrepBell place bound stride false)
        (cleanPairAmps c place φ rest ∘ globalSwapMove c false place) ∘ globalSwapMove c true place) =
      cleanPairAmps c place (fun J => (pairData c J).onRes (pairData c J).uSwOp (φ J)) rest := by
  rw [globalSwapMove_cleanPairAmps _ _ _ _ _ independent,
    physicalPrepBell_cleanPairAmps _ _ _ _ arity fit _ _ independent,
    globalSwapMove_cleanPairAmps _ _ _ _ _ independent,
    physicalPrepBell_cleanPairAmps _ _ _ _ arity fit _ _ independent]
  apply congrArg (fun family => cleanPairAmps c place family rest)
  funext J
  let P := pairData c J
  let ψ := φ J
  have compose : P.uSwOp = run P.bellConjInvProg ∘
      (P.innerSwOp ∘ (run P.bellConjProg ∘ P.outerSwOp)) := rfl
  change P.onRes (run P.bellConjInvProg) (P.onRes P.innerSwOp
    (P.onRes (run P.bellConjProg) (P.onRes P.outerSwOp ψ))) = P.onRes P.uSwOp ψ
  rw [compose, P.onRes_comp _ _ (P.keepsData_comp (P.keepsData_comp P.keepsData_outerSwOp
    P.keepsData_bellConj) P.keepsData_innerSwOp),
    P.onRes_comp _ _ (P.keepsData_comp P.keepsData_outerSwOp P.keepsData_bellConj),
    P.onRes_comp _ _ P.keepsData_outerSwOp]

end

end DepthReduction.Uniform.TerminalMergeReceiver
