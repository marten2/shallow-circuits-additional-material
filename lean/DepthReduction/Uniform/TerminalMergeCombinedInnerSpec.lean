module

public import DepthReduction.Manuscript.MergeChain

/-! # Split the combined inner switches by their label kind -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData

noncomputable section

def nativeInnerLabel {P : PairData} : Lit P → Bool
  | .beta1 _ | .alpha2 _ => true
  | _ => false

def nativeInnerSelected (c : ActiveChain) (J : Fin (nPairs c)) (z : (pairData c J).SlotIdx) : Prop :=
  z.2.2.succ.succ ∈ z.2.1.val ∧ nativeInnerLabel ((pairData c J).litOf z.1) = true

def nativeInnerKeys (c : ActiveChain) (J : Fin (nPairs c)) : List (pairData c J).SlotIdx := by
  classical
  exact (Finset.univ.filter (nativeInnerSelected c J)).toList

theorem nativeInnerKeys_nodup (c : ActiveChain) (J : Fin (nPairs c)) :
    (nativeInnerKeys c J).Nodup :=
  Finset.nodup_toList _

theorem nativeInnerKeys_mem (c : ActiveChain) (J : Fin (nPairs c))
    (z : (pairData c J).SlotIdx) : z ∈ nativeInnerKeys c J ↔ nativeInnerSelected c J z := by
  unfold nativeInnerKeys
  simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]

def nativeInnerTerm (c : ActiveChain) (J : Fin (nPairs c)) (z : (pairData c J).SlotIdx) :
    Poly (Sym c) :=
  let P := pairData c J
  mul (switchSym c J z.1 z.2.2)
    (Manuscript.rename (pairPos c J) (dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1)))

def nativeInnerPart (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Sym c) :=
  (nativeInnerKeys c J).flatMap (nativeInnerTerm c J)

theorem nativeInnerPart_keys (c : ActiveChain) (J : Fin (nPairs c)) :
    nativeInnerPart c J = (nativeInnerKeys c J).flatMap (nativeInnerTerm c J) := rfl

def edgeInnerLabel {P : PairData} : (f : Lit P) → Fin f.t → Bool
  | .edge .., q => decide (q.val = 2)
  | _, _ => false

private theorem native_edge_disjoint {P : PairData} (f : Lit P) (q : Fin f.t) :
    nativeInnerLabel f = true → edgeInnerLabel f q = false := by
  cases f <;> simp [nativeInnerLabel,edgeInnerLabel]

private theorem otherInnerLabel_empty (c : ActiveChain) (J : Fin (nPairs c))
    (f : Lit (pairData c J)) (q : Fin f.t)
    (plain : nativeInnerLabel f = false) (edge : edgeInnerLabel f q = false) :
    switchSymL c J f q = [] := by
  cases f <;> simp [nativeInnerLabel,edgeInnerLabel] at plain edge ⊢
  all_goals simp [switchSymL,edge]

def edgeInnerSelected (c : ActiveChain) (J : Fin (nPairs c)) (z : (pairData c J).SlotIdx) : Prop :=
  z.2.2.succ.succ ∈ z.2.1.val ∧ edgeInnerLabel ((pairData c J).litOf z.1) z.2.2 = true

def edgeInnerPart (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Sym c) := by
  classical
  exact (Finset.univ.filter (edgeInnerSelected c J)).toList.flatMap fun z =>
    mul (switchSym c J z.1 z.2.2)
      (Manuscript.rename (pairPos c J) (dqR ((pairData c J).catIn z.1 z.2.1) ((pairData c J).kinCoord z.1 z.2.1)))

private theorem splitInnerParts {A B : Type} (ls : List A) (q r : A → Bool) (piece : A → List B)
    (disjoint : ∀ a, q a = true → r a = false)
    (empty : ∀ a, q a = false → r a = false → piece a = []) :
    ((ls.filter q).flatMap piece ++ (ls.filter r).flatMap piece).Perm (ls.flatMap piece) := by
  induction ls with
  | nil => rfl
  | cons a tail ih =>
    cases on : q a
    · cases edge : r a
      · simpa [on,edge,empty a on edge] using ih
      · simp only [List.filter_cons,on,edge,ite_true,ite_false,Bool.false_eq_true,List.flatMap_cons]
        have swap := (List.perm_append_comm (l₁ := (tail.filter q).flatMap piece)
          (l₂ := piece a)).append_right ((tail.filter r).flatMap piece)
        have swap' : ((tail.filter q).flatMap piece ++ (piece a ++ (tail.filter r).flatMap piece)).Perm
            (piece a ++ ((tail.filter q).flatMap piece ++ (tail.filter r).flatMap piece)) := by
          simpa only [List.append_assoc] using swap
        exact swap'.trans (ih.append_left (piece a))
    · simpa [on,disjoint a on,List.append_assoc] using ih.append_left (piece a)

theorem innerSwSym_parts_perm (c : ActiveChain) (J : Fin (nPairs c)) :
    (nativeInnerPart c J ++ edgeInnerPart c J).Perm (innerSwSym c J) := by
  classical
  let P := pairData c J
  let sites : List P.SlotIdx :=
    (Finset.univ.filter fun z : P.SlotIdx => z.2.2.succ.succ ∈ z.2.1.val).toList
  let q := fun z : P.SlotIdx => nativeInnerLabel (P.litOf z.1)
  let r := fun z : P.SlotIdx => edgeInnerLabel (P.litOf z.1) z.2.2
  let piece := fun z : P.SlotIdx => mul (switchSym c J z.1 z.2.2)
    (Manuscript.rename (pairPos c J) (dqR (P.catIn z.1 z.2.1) (P.kinCoord z.1 z.2.1)))
  have native : (sites.filter q).Perm (Finset.univ.filter (nativeInnerSelected c J)).toList := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr
    intro z
    simp [List.mem_filter,q,nativeInnerSelected,P]
  have edge : (sites.filter r).Perm (Finset.univ.filter (edgeInnerSelected c J)).toList := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr
    intro z
    simp [List.mem_filter,r,edgeInnerSelected,P]
  have prep : (nativeInnerPart c J ++ edgeInnerPart c J).Perm
      ((sites.filter q).flatMap piece ++ (sites.filter r).flatMap piece) :=
    (native.symm.flatMap (fun _ _ => List.Perm.refl _)).append
      (edge.symm.flatMap (fun _ _ => List.Perm.refl _))
  apply prep.trans
  unfold innerSwSym Bank.sum
  rw [List.flatten_eq_flatMap,List.flatMap_map]
  apply splitInnerParts sites q r piece
  · intro z on
    exact native_edge_disjoint _ _ on
  · intro z noNative noEdge
    have h : switchSym c J z.1 z.2.2 = [] := otherInnerLabel_empty c J _ _ noNative noEdge
    simp [piece,h,mul]

end

end DepthReduction.Uniform.TerminalMergeSchedule
