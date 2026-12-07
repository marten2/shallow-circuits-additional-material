module

public import DepthReduction.Uniform.TerminalMergePrepWriteEmit

/-! # The single coherent write underlying the preparation of all pairs -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput TerminalOrigins TerminalCompose

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev GlobalWriteIn (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).KinW
abbrev GlobalWriteOut (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).RecT

def globalWriteRows (c : ActiveChain) (b : GlobalWriteOut c) : Poly (GlobalWriteIn c) :=
  rename (Sigma.mk b.1) ((pairData c b.1).uFRows b.2)

/-- The global controls and targets are nested disjoint embeddings of
the original pair-local logical wires. -/
def globalWritePos (c : ActiveChain) : GlobalWriteIn c ⊕ GlobalWriteOut c ↪ Pos c where
  toFun
    | .inl a => prepWriteTargetPosition c a.1 (.inl a.2)
    | .inr b => prepWriteTargetPosition c b.1 (.inr b.2)
  inj' := by
    rintro (⟨J,a⟩ | ⟨J,a⟩) (⟨K,b⟩ | ⟨K,b⟩) eq <;>
      have heads := Sum.inl.inj (Sum.inr.inj eq) <;>
      obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp heads <;>
      have arg := (pairData c J).uFEa.injective (eq_of_heq same) <;>
      cases arg <;> rfl

theorem globalWritePos_local (c : ActiveChain) (J : Fin (nPairs c))
    (v : (pairData c J).KinW ⊕ (pairData c J).RecT) :
    globalWritePos c (Sum.map (Sigma.mk J) (Sigma.mk J) v) =
      prepWriteTargetPosition c J v := by
  cases v <;> rfl

private def globalPlacedRow (c : ActiveChain) (b : GlobalWriteOut c) : Poly (Pos c) :=
  rename (globalWritePos c) (CoherentWrite.row (globalWriteRows c b) b)

private theorem globalPlacedRow_eq (c : ActiveChain) (J : Fin (nPairs c)) (b : (pairData c J).RecT) :
    globalPlacedRow c ⟨J,b⟩ =
      rename (prepWriteTargetPosition c J) (CoherentWrite.row ((pairData c J).uFRows b) b) := by
  unfold globalPlacedRow globalWriteRows CoherentWrite.row rename
  simp only [List.map_map,List.map_append,List.map_cons,List.map_nil,Function.comp_def]
  rfl

private theorem globalWriteControls_perm (c : ActiveChain) :
    (CoherentWrite.controls (B := GlobalWriteOut c)).Perm
      ((List.finRange (nPairs c)).sigma fun J => CoherentWrite.controls (B := (pairData c J).RecT)) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    ((List.nodup_finRange _).sigma fun _ => Finset.nodup_toList _)).mpr
  rintro ⟨J,b⟩
  simp [CoherentWrite.controls,List.mem_sigma]

/-- The placed phase polynomial uses all targets in source pair order
up to a permutation of the exact term occurrences. -/
theorem actualPrepWriteBank_perm_global (c : ActiveChain) :
    (actualPrepWriteBank c).Perm
      (rename (globalWritePos c) (CoherentWrite.polynomial (globalWriteRows c) CoherentWrite.controls)) := by
  have shape :
      (((List.finRange (nPairs c)).sigma fun J => CoherentWrite.controls (B := (pairData c J).RecT)).flatMap
        (globalPlacedRow c)) = actualPrepWriteBank c := by
    unfold List.sigma actualPrepWriteBank
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro J _
    simp only [List.flatMap_map,Function.comp_def,globalPlacedRow_eq,CoherentWrite.polynomial,Bank.sum,rename,
      List.flatten_eq_flatMap,List.flatMap_map,List.map_flatMap,id_eq]
  have pull :
      (CoherentWrite.controls (B := GlobalWriteOut c)).flatMap (globalPlacedRow c) =
        rename (globalWritePos c) (CoherentWrite.polynomial (globalWriteRows c) CoherentWrite.controls) := by
    simp only [globalPlacedRow,CoherentWrite.polynomial,Bank.sum,rename,List.flatten_eq_flatMap,
      List.flatMap_map,List.map_flatMap,Function.comp_def,id_eq]
    rfl
  rw [← shape,← pull]
  exact (globalWriteControls_perm c).symm.flatMap (fun _ _ => List.Perm.refl _)

/-- The source prefix contains every global control and target; this is
an actual physical embedding without any gate-placement hypothesis. -/
def globalWriteNumbering (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    GlobalWriteIn s.chain ⊕ GlobalWriteOut s.chain ↪ Fin (prepWritePrefix s h rows) where
  toFun v :=
    ⟨(alignedPrepAmbient s h rows order old inj (wl (globalWritePos s.chain v))).val,by
      rcases v with ⟨J,w⟩ | ⟨J,w⟩
      · exact prepWriteHead_below_prefix s h rows order old inj J (.inl w)
      · exact prepWriteHead_below_prefix s h rows order old inj J (.inr w)⟩
  inj' := fun a b eq => (globalWritePos s.chain).injective
    (wl_injective ((alignedPrepAmbient s h rows order old inj).injective (Fin.ext (congrArg (fun i : Fin (prepWritePrefix s h rows) => i.val) eq))))

@[simp] theorem globalWriteNumbering_val (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (w : GlobalWriteIn s.chain ⊕ GlobalWriteOut s.chain) :
    (globalWriteNumbering s h rows order old inj w).val =
      (alignedPrepAmbient s h rows order old inj (wl (globalWritePos s.chain w))).val := rfl

set_option maxHeartbeats 650000 in
theorem numberedPrepWriteBank_perm_global (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (cubic : Poly (Pos s.chain)) (numbered : Poly (Fin (prepWritePrefix s h rows)))
    (perm : cubic.Perm (actualPrepWriteBank s.chain))
    (numbers : numbered.map (List.map Fin.val) =
      cubic.map (List.map (fun x => (alignedPrepAmbient s h rows order old inj (wl x)).val))) :
    numbered.Perm (rename (globalWriteNumbering s h rows order old inj)
      (CoherentWrite.polynomial (globalWriteRows s.chain) CoherentWrite.controls)) := by
  apply (List.map_perm_map_iff (List.map_injective_iff.mpr Fin.val_injective)).mp
  rw [numbers]
  have joined := (perm.trans (actualPrepWriteBank_perm_global s.chain)).map
    (List.map fun x => (alignedPrepAmbient s h rows order old inj (wl x)).val)
  simpa only [rename,List.map_map,Function.comp_def,globalWriteNumbering_val] using joined

end

end DepthReduction.Uniform.TerminalMergeReceiver
