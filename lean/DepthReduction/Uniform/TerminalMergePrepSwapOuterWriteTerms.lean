module

public import DepthReduction.Uniform.TerminalMergePrepSwapCatalystAction
public import DepthReduction.Uniform.TerminalMergeCandidateScheduleBank

/-! # Count every selected outer-swap control occurrence -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Efficient ControlledSwap

noncomputable section

set_option backward.isDefEq.respectTransparency false

def selectedOuterBit {n : ℕ} (S : CatalystSplitting.Subsets n) (i : ℕ) : Option (Fin n) :=
  if hi : i < n then
    if (⟨i,hi⟩ : Fin n) ∈ S.val then some ⟨i,hi⟩ else none
  else none

theorem selectedOuterBit_eq_some {n : ℕ} (S : CatalystSplitting.Subsets n) (i : ℕ) (p : Fin n) :
    selectedOuterBit S i = some p ↔ i = p.val ∧ p ∈ S.val := by
  constructor
  · intro h
    unfold selectedOuterBit at h
    split at h
    · split at h
      · rename_i mem
        injection h with eq
        exact ⟨congrArg Fin.val eq,eq ▸ mem⟩
      · contradiction
    · contradiction
  · rintro ⟨rfl,h⟩
    simp [selectedOuterBit,p.isLt,h]

theorem selectedOuterBit_perm {n : ℕ} (S : CatalystSplitting.Subsets n) (limit : ℕ) (fit : n ≤ limit) :
    ((List.range limit).filterMap (selectedOuterBit S)).Perm S.val.toList := by
  have noDup := (List.nodup_range (n := limit)).filterMap
    (f := selectedOuterBit S) (fun a b x h₁ h₂ =>
      ((selectedOuterBit_eq_some S a x).mp h₁).1.trans ((selectedOuterBit_eq_some S b x).mp h₂).1.symm)
  apply (List.perm_ext_iff_of_nodup noDup (Finset.nodup_toList _)).mpr
  intro p
  simp only [List.mem_filterMap,selectedOuterBit_eq_some,List.mem_range,Finset.mem_toList]
  exact ⟨fun ⟨_,_,_,hp⟩ => hp,fun hp => ⟨p.val,p.isLt.trans_le fit,rfl,hp⟩⟩

/-- Only outer sites enter the writer roster. The inner case has no outer
control and is omitted at the occurrence-selection step. -/
def outerSwapControl {c : ActiveChain} (a : CatalystSite c) :
    Fin (catalystSiteArity a) → Option (Res c) :=
  match a with
  | ⟨J,.inl m⟩ => fun p => some (.inl ⟨J,(pairData c J).outerCtlRes ((pairData c J).ctl1 m p)⟩)
  | ⟨J,.inr (.inl m)⟩ => fun p => some (.inl ⟨J,(pairData c J).outerCtlRes (.inl ((pairData c J).wire2 m p))⟩)
  | ⟨_,.inr (.inr _)⟩ => fun _ => none

def outerSwapTerm {c : ActiveChain} (p : CatalystSwapSite c) (i : ℕ) : Option (List (Res c)) :=
  (selectedOuterBit p.2.1 i).bind fun b => (outerSwapControl p.1 b).map fun ctl =>
    [catalystSwapRes p false,ctl,catalystSwapRes p true]

def outerSwapTerms {c : ActiveChain} (bound : ℕ) (p : CatalystSwapSite c) : Poly (Res c) :=
  (List.range (max bound 5)).filterMap (outerSwapTerm p)

def manuscriptOuterSwapBank (c : ActiveChain) : Poly (Res c) :=
  (List.finRange (nPairs c)).flatMap fun J : Fin (nPairs c) =>
    let P := pairData c J.val
    ((Finset.univ : Finset P.OuterPair).toList).flatMap fun d =>
      (P.outerControls d).map (fun q =>
        [.inl ⟨J,P.outerLo d⟩,.inl ⟨J,P.outerCtlRes q⟩,.inl ⟨J,P.outerHi d⟩])

theorem outerSwapTerms_manuscript {c : ActiveChain} (J : Fin (nPairs c))
    (d : (pairData c J).OuterPair) (bound : ℕ) (bounded : DegreeLE c bound) :
    (outerSwapTerms bound (outerCatalystSwap J d)).Perm
      (((pairData c J).outerControls d).map (fun q =>
        [.inl ⟨J,(pairData c J).outerLo d⟩,.inl ⟨J,(pairData c J).outerCtlRes q⟩,.inl ⟨J,(pairData c J).outerHi d⟩])) := by
  rcases d with ⟨m,S,u⟩ | ⟨m,S,u⟩
  · let row (p : Fin ((pairData c J).k1 m)) : List (Res c) :=
      [.inl ⟨J,(pairData c J).outerLo (.inl ⟨m,S,u⟩)⟩,
       .inl ⟨J,(pairData c J).outerCtlRes ((pairData c J).ctl1 m p)⟩,
       .inl ⟨J,(pairData c J).outerHi (.inl ⟨m,S,u⟩)⟩]
    rw [outerSwapTerms]
    rw [show outerSwapTerm (outerCatalystSwap J (.inl ⟨m,S,u⟩)) =
        (fun i => (selectedOuterBit S i).map row) from by
      funext i
      unfold outerSwapTerm
      change ((selectedOuterBit S i).bind fun b => some (row b)) = _
      cases selectedOuterBit S i <;> rfl]
    rw [← List.map_filterMap]
    simp only [outerControls,List.map_map]
    change ((List.range (max bound 5)).filterMap (selectedOuterBit S) |>.map row).Perm (S.val.toList.map row)
    exact (selectedOuterBit_perm S _ (catalystSiteArity_le (⟨J,.inl m⟩ : CatalystSite c) bounded)).map row
  · let row (p : Fin ((pairData c J).k2 m)) : List (Res c) :=
      [.inl ⟨J,(pairData c J).outerLo (.inr ⟨m,S,u⟩)⟩,
       .inl ⟨J,(pairData c J).outerCtlRes (.inl ((pairData c J).wire2 m p))⟩,
       .inl ⟨J,(pairData c J).outerHi (.inr ⟨m,S,u⟩)⟩]
    rw [outerSwapTerms]
    rw [show outerSwapTerm (outerCatalystSwap J (.inr ⟨m,S,u⟩)) =
        (fun i => (selectedOuterBit S i).map row) from by
      funext i
      unfold outerSwapTerm
      change ((selectedOuterBit S i).bind fun b => some (row b)) = _
      cases selectedOuterBit S i <;> rfl]
    rw [← List.map_filterMap]
    simp only [outerControls,List.map_map]
    change ((List.range (max bound 5)).filterMap (selectedOuterBit S) |>.map row).Perm (S.val.toList.map row)
    exact (selectedOuterBit_perm S _ (catalystSiteArity_le (⟨J,.inr (.inl m)⟩ : CatalystSite c) bounded)).map row

theorem outerSwapRosterTerms_perm {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (bound cap : ℕ) (bounded : DegreeLE c bound) (covers : ∀ a : CatalystSite c, catalystSiteKey old a < cap) :
    ((catalystSwapRoster old bound cap false).flatMap (outerSwapTerms bound)).Perm (manuscriptOuterSwapBank c) := by
  apply ((catalystSwapRoster_perm old inj bound cap bounded false covers).flatMap
    (fun x _ => List.Perm.refl _)).trans
  unfold manuscriptSwapSites manuscriptOuterSwapBank
  rw [List.flatMap_assoc]
  apply List.Perm.flatMap (List.Perm.refl _)
  intro J _
  rw [manuscriptSwapSitesAt,ite_eq_right (by decide : false ≠ true),List.flatMap_map]
  apply List.Perm.flatMap (List.Perm.refl _)
  intro d _
  exact outerSwapTerms_manuscript J d bound bounded

end

end DepthReduction.Uniform.TerminalMergeReceiver
