module

public import DepthReduction.Uniform.TerminalMergePrepWriteWholeBank

/-! # The whole emitted bank is the actual pair preparation write polynomial -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev WriteTarget (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).RecT
private abbrev PortIndex (c : ActiveChain) := Fin (nPairs c * (activeNames c).length)

private def preTargetAt (c : ActiveChain) (i : PortIndex c) : Option (WriteTarget c) :=
  let J := (finProdFinEquiv.symm i).1
  let a := (activeDepthLayout c).symm (finProdFinEquiv.symm i).2
  if live : inPair c J.val a.val = true then
    let b : ActiveY c J := ⟨a,live⟩
    if shared : ySide c J b = .y1 then some ⟨J,.inl ⟨b,shared⟩⟩ else none
  else none

private def preTargetIndex (c : ActiveChain) : WriteTarget c → Option (PortIndex c)
  | ⟨J,.inl a⟩ => some (finProdFinEquiv (J,activeDepthLayout c a.val.val))
  | ⟨_,.inr _⟩ => none

private theorem preTargetAt_inv (c : ActiveChain) (i : PortIndex c) (x : WriteTarget c)
    (eq : preTargetAt c i = some x) : preTargetIndex c x = some i := by
  unfold preTargetAt at eq
  dsimp only at eq
  split at eq
  · split at eq
    · cases eq
      simp only [preTargetIndex,Equiv.apply_symm_apply,Prod.mk.eta]
    · cases eq
  · cases eq

private def preTargets (c : ActiveChain) : List (WriteTarget c) :=
  (List.finRange _).filterMap (preTargetAt c)

private theorem preTargets_nodup (c : ActiveChain) : (preTargets c).Nodup := by
  apply (List.nodup_finRange _).filterMap
  intro i j w hi hj
  exact Option.some.inj ((preTargetAt_inv c i w (Option.mem_def.mp hi)).symm.trans
    (preTargetAt_inv c j w (Option.mem_def.mp hj)))

private theorem preTargets_mem (c : ActiveChain) (x : WriteTarget c) :
    x ∈ preTargets c ↔ x.2.isLeft = true := by
  constructor
  · intro mem
    obtain ⟨i,_,e⟩ := List.mem_filterMap.mp mem
    have inverse := preTargetAt_inv c i x e
    rcases x with ⟨J,b | b⟩
    · rfl
    · cases inverse
  · rcases x with ⟨J,b | b⟩
    · intro _
      let i : PortIndex c := finProdFinEquiv (J,activeDepthLayout c b.val.val)
      refine List.mem_filterMap.mpr ⟨i,List.mem_finRange _,?_⟩
      unfold preTargetAt
      dsimp only [i]
      rw [Equiv.symm_apply_apply]
      dsimp only
      rw [Equiv.symm_apply_apply,dite_eq_left b.val.property,dite_eq_left b.property]
    · simp

private def kappaTargets (c : ActiveChain) : List (WriteTarget c) :=
  (List.finRange (nPairs c)).sigma (fun J =>
    (Finset.univ : Finset (PrepWriteKappaTarget (pairData c J))).toList.map Sum.inr)

private theorem kappaTargets_nodup (c : ActiveChain) : (kappaTargets c).Nodup :=
  (List.nodup_finRange _).sigma (fun _ => (Finset.nodup_toList _).map Sum.inr_injective)

private theorem kappaTargets_mem (c : ActiveChain) (x : WriteTarget c) :
    x ∈ kappaTargets c ↔ x.2.isLeft = false := by
  rcases x with ⟨J,b | b⟩ <;> simp [kappaTargets,List.mem_sigma]

private def actualWriteTargets (c : ActiveChain) : List (WriteTarget c) :=
  (List.finRange (nPairs c)).sigma (fun J => CoherentWrite.controls (B := (pairData c J).RecT))

private theorem actualWriteTargets_nodup (c : ActiveChain) : (actualWriteTargets c).Nodup :=
  (List.nodup_finRange _).sigma (fun _ => Finset.nodup_toList _)

private theorem writeTargets_perm (c : ActiveChain) :
    (preTargets c ++ kappaTargets c).Perm (actualWriteTargets c) := by
  have nodup : (preTargets c ++ kappaTargets c).Nodup := by
    refine List.nodup_append.mpr ⟨preTargets_nodup c,kappaTargets_nodup c,?_⟩
    intro x hpre y hkap eq
    subst y
    exact Bool.noConfusion (((preTargets_mem c x).mp hpre).symm.trans ((kappaTargets_mem c x).mp hkap))
  apply (List.perm_ext_iff_of_nodup nodup (actualWriteTargets_nodup c)).mpr
  intro x
  rcases x with ⟨J,b | b⟩ <;>
    simp [actualWriteTargets,List.mem_sigma,CoherentWrite.controls,preTargets_mem,kappaTargets_mem]

private def writeRow (c : ActiveChain) (x : WriteTarget c) : Poly (Pos c) :=
  rename (prepWriteTargetPosition c x.1) (CoherentWrite.row ((pairData c x.1).uFRows x.2) x.2)

private theorem writeRow_preAt (c : ActiveChain) (i : PortIndex c) :
    ((preTargetAt c i).map (writeRow c)).getD [] = prepWritePreSite c i := by
  unfold preTargetAt prepWritePreSite
  dsimp only
  split
  · split <;> rfl
  · rfl

private theorem preTargets_bank (c : ActiveChain) :
    (preTargets c).flatMap (writeRow c) = prepWritePreBank c := by
  rw [preTargets,prepWritePreBank,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  rw [← writeRow_preAt]
  cases preTargetAt c i <;> simp

private theorem kappaTargets_bank (c : ActiveChain) :
    (kappaTargets c).flatMap (writeRow c) = prepWriteKappaBank c := by
  unfold kappaTargets prepWriteKappaBank List.sigma
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro J _
  rw [List.flatMap_map,List.flatMap_map]
  rfl

/-- All pair-local coherent write polynomials, with controls and heads
placed onto the common merge fresh resource type. -/
def actualPrepWriteBank (c : ActiveChain) : Poly (Pos c) :=
  (List.finRange (nPairs c)).flatMap fun J =>
    rename (prepWriteTargetPosition c J) (CoherentWrite.polynomial (pairData c J).uFRows CoherentWrite.controls)

private theorem actualWriteTargets_bank (c : ActiveChain) :
    (actualWriteTargets c).flatMap (writeRow c) = actualPrepWriteBank c := by
  unfold actualWriteTargets actualPrepWriteBank List.sigma
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro J _
  simp only [List.flatMap_map,writeRow,CoherentWrite.polynomial,Bank.sum,rename,
    List.flatten_eq_flatMap,List.flatMap_map,List.map_flatMap,id_eq]

theorem prepWriteWholeBank_perm_actual (c : ActiveChain) :
    (prepWriteWholeBank c).Perm (actualPrepWriteBank c) := by
  have same := (writeTargets_perm c).flatMap (f := writeRow c) (g := writeRow c)
    (fun _ _ => List.Perm.refl _)
  rw [List.flatMap_append,preTargets_bank,kappaTargets_bank,actualWriteTargets_bank] at same
  exact same

end

end DepthReduction.Uniform.TerminalMergeReceiver
