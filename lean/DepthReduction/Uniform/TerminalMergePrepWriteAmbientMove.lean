module

public import DepthReduction.Uniform.TerminalMergePrepWriteAmbientAction
public import DepthReduction.Uniform.TerminalMergePrepWriteGlobalExact
public import DepthReduction.Uniform.TerminalMergePrepWritePairMap

/-! # The native writer realizes the manuscript pair permutation on the pass register -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalOrigins TerminalInput TerminalCompose

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

def writePairAmbientPlace (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    PairWriteResources s.chain ↪ Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  (Function.Embedding.inl.trans Function.Embedding.inr).trans (alignedPrepAmbient s h rows order old inj).toEmbedding

theorem globalWriteNumbering_in_ambient (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (fits : prepWritePrefix s h rows ≤ (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :
    (globalWriteNumbering s h rows order old inj).trans
      (Function.Embedding.inl.trans (writePrefixLayout _ _ fits).toEmbedding) =
      (globalWriteResource s.chain).trans (writePairAmbientPlace s h rows order old inj) := by
  ext x
  cases x <;> rfl

/-- The gate program read on the writer's numerical prefix and its private slots
acts on the full prepared input by the pair permutation, with no phase change. -/
theorem numberedPrepWrite_ambient_move (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (cubic : Poly (Pos s.chain)) (numbered : Poly (Fin (prepWritePrefix s h rows)))
    (perm : cubic.Perm (actualPrepWriteBank s.chain))
    (numbers : numbered.map (List.map Fin.val) =
      cubic.map (List.map (fun x => (alignedPrepAmbient s h rows order old inj (wl x)).val)))
    (fits : prepWritePrefix s h rows + (bankSlots numbered).length ≤
      (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))
    (ψ : Ket (Fin (prepWritePrefix s h rows))) :
    let n := prepWritePrefix s h rows
    let m := n+(bankSlots numbered).length
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let A := writePrefixLayout n N (by omega)
    let l := Function.Embedding.inl.trans (writePrefixLayout m N fits).toEmbedding
    let targets := (numbered.map (List.map Fin.val)).map fun r => r[2]?.getD 0
    let gate := sortedBoundary (fun j : Fin m => decide (j.val ∈ targets))
    let P := [gate] ++ terminalBankProgram numbered ++ [gate]
    let ξ := relabel A (cleanInput ψ)
    run (P.map (Layer.rename l)) ξ =
      fun x => ξ (pairUFMove s.chain (writePairAmbientPlace s h rows order old inj) x) := by
  classical
  let e := globalWriteNumbering s h rows order old inj
  let U := CoherentWrite.move (CoherentWrite.values (globalWriteRows s.chain)) CoherentWrite.controls
  have act := numberedPrepWriteSandwich_global s h rows order old inj cubic numbered perm numbers ψ
  have top := writePrefix_lift_action fits (bankNumbering numbered) _ ψ _ act
  apply top.trans
  have pref : prepWritePrefix s h rows ≤ (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain) := by omega
  have move := writePrefix_glue_pull pref e U ψ
  dsimp only at move
  rw [show e.trans (Function.Embedding.inl.trans (writePrefixLayout _ _ pref).toEmbedding) =
    (globalWriteResource s.chain).trans (writePairAmbientPlace s h rows order old inj) from
    globalWriteNumbering_in_ambient s h rows order old inj pref] at move
  exact move

end

end DepthReduction.Uniform.TerminalMergeReceiver
