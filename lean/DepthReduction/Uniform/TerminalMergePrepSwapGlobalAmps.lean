module

public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalMove
public import DepthReduction.Uniform.TerminalMergePrepTelAction

/-! # Controlled-swap action on clean pair amplitudes -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The placed clean pair kets and an independent ambient spectator. -/
def cleanPairAmps {W : Type} (c : ActiveChain) (place : Res c ↪ W)
    (φ : ∀ J : Fin (nPairs c), Ket (pairData c J).Res) (rest : Ket W) : Ket W :=
  fun x => TelFamily.amps (fun J : Fin (nPairs c) => (pairData c J).PWire)
    ((pairPlace c).trans place) (List.finRange (nPairs c)) (fun J => cleanInput (φ J)) x * rest x

/-- This predicate allows any spectator on wires outside the pair family. -/
def IndependentOfPairs {W : Type} (c : ActiveChain) (place : Res c ↪ W) (rest : Ket W) : Prop :=
  ∀ x y, (∀ b, ¬ TelFamily.uses (fun J : Fin (nPairs c) => (pairData c J).PWire)
    ((pairPlace c).trans place) (List.finRange (nPairs c)) b → x b = y b) → rest x = rest y

def cleanSwapPairOp (P : PairData) (inner : Bool) : Ket P.Res → Ket P.Res :=
  if inner then P.onRes P.innerSwOp else P.onRes P.outerSwOp

theorem cleanSwapPairOp_word (P : PairData) (inner : Bool) (φ : Ket P.Res) (x : P.Res → Bool) :
    cleanSwapPairOp P inner φ x = φ (manuscriptPairSwapWord P inner x) := by
  cases inner
  · change P.onRes P.outerSwOp φ x = _
    unfold outerSwOp
    rw [P.onRes_perm P.outerSwMap (fun _ _ => rfl)]
    rfl
  · change P.onRes P.innerSwOp φ x = _
    unfold innerSwOp
    rw [P.onRes_perm P.innerSwMap (fun _ _ => rfl)]
    rfl

/-- The controlled swap sends each pair to the correct manuscript state.
All original pair scratch coordinates and the independent spectator are fixed. -/
theorem globalSwapMove_cleanPairAmps {W : Type} (c : ActiveChain) (inner : Bool) (place : Res c ↪ W)
    (φ : ∀ J : Fin (nPairs c), Ket (pairData c J).Res) (rest : Ket W)
    (independent : IndependentOfPairs c place rest) :
    cleanPairAmps c place φ rest ∘ globalSwapMove c inner place =
      cleanPairAmps c place (fun J => cleanSwapPairOp (pairData c J) inner (φ J)) rest := by
  classical
  funext x
  let y := globalSwapMove c inner place x
  have idem : rest y = rest x := by
    apply independent
    intro b hb
    apply globalSwapMove_off_pairs
    rintro ⟨J,r⟩ h
    exact hb ⟨J,List.mem_finRange J,.inl r,h⟩
  have loc (J : Fin (nPairs c)) :
      cleanInput (φ J) (fun q => y (place (pairPlace c ⟨J,q⟩))) =
      cleanInput (cleanSwapPairOp (pairData c J) inner (φ J))
        (fun q => x (place (pairPlace c ⟨J,q⟩))) := by
    have scratch (q : (pairData c J).Scratch) : y (place (pairPlace c ⟨J,.inr q⟩)) =
        x (place (pairPlace c ⟨J,.inr q⟩)) := by
      apply globalSwapMove_off_pairs
      intro a h
      have eq := place.injective h
      cases eq
    simp only [cleanInput,scratch]
    rw [cleanSwapPairOp_word]
    have reads : (fun r => y (place (pairPlace c ⟨J,.inl r⟩))) =
        manuscriptPairSwapWord (pairData c J) inner (fun r => x (place (pairPlace c ⟨J,.inl r⟩))) := by
      funext r
      exact globalSwapMove_pair c inner place x J r
    rw [show (fun q => y (place (pairPlace c ⟨J,q⟩))) ∘ Sum.inl =
      manuscriptPairSwapWord (pairData c J) inner (fun r => x (place (pairPlace c ⟨J,.inl r⟩))) from reads]
    rfl
  change cleanPairAmps c place φ rest y = _
  unfold cleanPairAmps
  rw [idem]
  apply congrArg (· * rest x)
  unfold TelFamily.amps
  apply congrArg List.prod
  exact List.map_congr_left (fun J _ => loc J)

end

end DepthReduction.Uniform.TerminalMergeReceiver
