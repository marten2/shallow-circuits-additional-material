module

public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalAmps
public import DepthReduction.Uniform.TerminalMergeCatalystFamily

/-! # The pair-family amplitude contract on the complete catalyst chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

abbrev PairFamilyUnused (c : ActiveChain) :=
  FamilyPreparation.Unused (fun J : Fin (nPairs c) => (pairData c J).PWire)
    (pairPlace c) (List.finRange (nPairs c)) (List.nodup_finRange _)

/-- The original ambient ket and the unchanged zeros outside the pairs. -/
def paddedPairFamilyRest {A Z W : Type} (c : ActiveChain) (chart : (A ⊕ Res c) ⊕ Z ≃ W)
    (ψ : Ket A) : Ket W := by
  classical
  exact fun x => ψ (fun a => x (chart (.inl (.inl a)))) *
    if (∀ r : PairFamilyUnused c, x (chart (.inl (.inr r.val))) = false) ∧
       (∀ z : Z, x (chart (.inr z)) = false) then 1 else 0

/-- The padded spectator reads no wires used by the pair preparation. -/
theorem paddedPairFamilyRest_independent {A Z W : Type} (c : ActiveChain)
    (chart : (A ⊕ Res c) ⊕ Z ≃ W) (ψ : Ket A) :
    let place := Function.Embedding.inr.trans (Function.Embedding.inl.trans chart.toEmbedding)
    IndependentOfPairs c place (paddedPairFamilyRest c chart ψ) := by
  classical
  intro place x y same
  have old (a : A) : x (chart (.inl (.inl a))) = y (chart (.inl (.inl a))) := by
    apply same
    rintro ⟨J,_,q,h⟩
    change chart (.inl (.inr (pairPlace c ⟨J,q⟩))) = chart (.inl (.inl a)) at h
    have Eq := chart.injective h
    cases Eq
  have extra (z : Z) : x (chart (.inr z)) = y (chart (.inr z)) := by
    apply same
    rintro ⟨J,_,q,h⟩
    change chart (.inl (.inr (pairPlace c ⟨J,q⟩))) = chart (.inr z) at h
    have Eq := chart.injective h
    cases Eq
  have unused (r : PairFamilyUnused c) : x (chart (.inl (.inr r.val))) = y (chart (.inl (.inr r.val))) := by
    apply same
    rintro ⟨J,hJ,q,h⟩
    change chart (.inl (.inr (pairPlace c ⟨J,q⟩))) = chart (.inl (.inr r.val)) at h
    have Eq := Sum.inr.inj (Sum.inl.inj (chart.injective h))
    obtain ⟨v,hv⟩ := Pair.index_surj (fun J : Fin (nPairs c) => (pairData c J).PWire)
      (List.finRange (nPairs c)) J hJ q
    exact r.property ⟨v,(congrArg (pairPlace c) hv).trans Eq⟩
  simp only [paddedPairFamilyRest,old,extra,unused]

/-- An actual paired manuscript preparation on zero input has the placed
coefficient product expected by the native swap. This also applies after a
pair-local clean swap. -/
theorem paddedPairFamily_cleanPairAmps {A Z W : Type} (c : ActiveChain)
    (chart : (A ⊕ Res c) ⊕ Z ≃ W) (ψ : Ket A)
    (p : (J : Fin (nPairs c)) → Program (pairData c J).PWire)
    (φ : ∀ J : Fin (nPairs c), Ket (pairData c J).Res)
    (lp : ∀ J, run (p J) (NativeBank.basis fun _ => false) = catalystZeroPad (φ J)) :
    let place := Function.Embedding.inr.trans (Function.Embedding.inl.trans chart.toEmbedding)
    let family := FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire)
      (pairPlace c) (List.finRange (nPairs c)) (List.nodup_finRange _) p
    relabel chart (catalystZeroPad (tensor ψ (run family (NativeBank.basis fun _ => false)))) =
      cleanPairAmps c place φ (paddedPairFamilyRest c chart ψ) := by
  classical
  let P := fun J : Fin (nPairs c) => (pairData c J).PWire
  let js := List.finRange (nPairs c)
  let nd := List.nodup_finRange (nPairs c)
  let e := pairPlace c
  let E := FamilyPreparation.layout P e js nd
  intro place family
  funext x
  let y : Res c → Bool := fun r => x (chart (.inl (.inr r)))
  let a : A → Bool := fun v => x (chart (.inl (.inl v)))
  have split := congrFun (FamilyPreparation.program_basis P e js nd p (fun _ => false)) y
  change run family (NativeBank.basis fun _ => false) y =
    FamilyPreparation.product P (fun J => run (p J) (NativeBank.basis fun _ => false)) js
      (y ∘ E ∘ Sum.inl) * NativeBank.basis (fun _ : PairFamilyUnused c => false) (y ∘ E ∘ Sum.inr) at split
  rw [funext lp] at split
  have product : FamilyPreparation.product P (fun J => catalystZeroPad (φ J)) js (y ∘ E ∘ Sum.inl) =
      (js.map fun J => catalystZeroPad (φ J) (fun w => y (e ⟨J,w⟩))).prod :=
    Pair.product_apply P (fun J => catalystZeroPad (φ J)) e y js (y ∘ E ∘ Sum.inl)
      (fun q => congrArg y (Pair.layout_inl P e js nd q))
  rw [product] at split
  have reads : (y ∘ E ∘ Sum.inr) = (fun r : PairFamilyUnused c => x (chart (.inl (.inr r.val)))) := by
    funext r
    change y (E (.inr r)) = _
    rw [Pair.layout_inr]
  rw [reads] at split
  simp only [relabel,catalystZeroPad,Function.comp_apply,tensor]
  change (if ∀ z : Z, x (chart (.inr z)) = false then
      ψ a * run family (NativeBank.basis fun _ => false) y else 0) = _
  rw [split]
  unfold cleanPairAmps paddedPairFamilyRest TelFamily.amps
  have wordZero : (fun r : PairFamilyUnused c => x (chart (.inl (.inr r.val)))) = (fun _ => false) ↔
      ∀ r : PairFamilyUnused c, x (chart (.inl (.inr r.val))) = false :=
    ⟨fun h r => congrFun h r,fun h => funext h⟩
  simp only [NativeBank.basis,wordZero,cleanInput_catalystZeroPad]
  let amp := (js.map fun J => catalystZeroPad (φ J) (fun w => y (e ⟨J,w⟩))).prod
  let suffix := ∀ z : Z, x (chart (.inr z)) = false
  let idle := ∀ r : PairFamilyUnused c, x (chart (.inl (.inr r.val))) = false
  change (if suffix then ψ a * (amp * (if idle then 1 else 0)) else 0) =
    amp * (ψ a * (if idle ∧ suffix then 1 else 0))
  by_cases hs : suffix <;> by_cases hu : idle <;>
    simp only [hs,hu,and_self,and_true,and_false,ite_true,ite_false,mul_one,mul_zero]
  exact mul_comm _ _

end

end DepthReduction.Uniform.TerminalMergeReceiver
