module

public import DepthReduction.Uniform.TerminalMergeExtractionSupport
public import DepthReduction.Uniform.TerminalMergeExtractionSelectedRows

/-! # Extraction with a receiver chosen in the emitted order

A frame correction reads one member of a copied record family. Its circuit
depends on this choice. The measured merge gadget is supported on transcripts
on which all members of each family agree.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition ExtractionClifford
  TerminalInput TerminalMergeRecords

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

def selectPort {A R : Type} (f : Equiv.Perm R) (u : Axis A R) : Axis A R :=
  {u with port := f u.port}

theorem selectedWord {A R : Type} [DecidableEq A] (f : Equiv.Perm R)
    (lo : List (Axis A R)) (r : R → Bool) (ψ : Ket A) :
    word (lo.map (selectPort f)) r ψ = word lo (r ∘ f) ψ := by
  induction lo generalizing ψ with
  | nil => rfl
  | cons u us ih => exact ih _

private theorem selectedInteractions {A R : Type} [DecidableEq A] [DecidableEq R]
    (f : Equiv.Perm R) (lo : List (Axis A R)) :
    interactions (lo.map (selectPort f)) =
      (interactions lo).map (Layer.rename (Equiv.sumCongr (Equiv.refl A) f).toEmbedding) := by
  induction lo with
  | nil => rfl
  | cons u us ih =>
    simp only [interactions, List.map_cons, List.flatMap_cons, Circuit.serial, List.map_append] at ih ⊢
    rw [ih]
    congr 1
    cases u with
    | mk data port x => cases x <;> rfl

/-- This gadget changes the controls of the extraction axes to the
representatives selected by the emitted bank order. -/
def selectedReceiverGadget (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) : Gadget mergeEmitter s :=
  { mergeGadget s with
    axes := (mergeAxes s.chain s.spectators.Wire).map (selectPort (resourceRelabel h).symm) }

/-- The selected frame erases the measured branches with an absolute phase. -/
theorem selectedReceiverGadget_branches (s : RoundState) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) :
    (selectedReceiverGadget s h).Branches := by
  intro r
  let f := resourceRelabel h
  by_cases fixed : r ∘ f = r
  · obtain ⟨c,hc⟩ := merge_branches s hd hro r
    refine ⟨c,fun x => ?_⟩
    change slice ((mergeGadget s).measured x) r =
      word ((mergeAxes s.chain s.spectators.Wire).map (selectPort f.symm)) r _
    have back : r ∘ f.symm = r := by
      funext a
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (congrFun fixed (f.symm a)).symm
    rw [selectedWord,back]
    exact hc x
  · refine ⟨0,fun x => ?_⟩
    have empty : slice ((mergeGadget s).measured x) r = 0 := by
      funext y
      by_contra hn
      exact fixed (measured_receiver_invariant s hd hro h x (Sum.elim y r) hn)
    change slice ((mergeGadget s).measured x) r = word _ r (0 • _)
    rw [empty,word_scale,zero_smul]

/-- Number the original axes with the receiver permutation first. On the
common physical register the resulting circuit implements the selected
gadget's frame corrections on every ambient ket. -/
theorem selectedExtractionClocks_action (s : RoundState) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    {n : ℕ} (e : Wl s.chain s.spectators.Wire ≃ Fin n) :
    let route := Equiv.sumCongr (Equiv.refl s.old.Wire) (resourceRelabel h).symm
    ∃ p, (CircuitCode.mk n (numberedExtractionClocks (route.trans e)
      ((List.finRange _).flatMap (extractionSiteAxes s.chain s.spectators.Wire)))).decode = some p ∧
      ∀ ψ, run p (relabel e ψ) =
        relabel e (run (interactions (selectedReceiverGadget s h).axes.reverse) ψ) := by
  let f := (resourceRelabel h).symm
  let route := Equiv.sumCongr (Equiv.refl s.old.Wire) f
  let axes := (List.finRange _).flatMap (extractionSiteAxes s.chain s.spectators.Wire)
  refine ⟨_,numberedExtractionClocks_decode (route.trans e) axes,fun ψ => ?_⟩
  let φ := relabel route.symm ψ
  have restore : relabel route φ = ψ := Kernels.relabel_relabel_symm _ _
  have input : relabel e ψ = relabel (route.trans e) φ := congrArg (relabel e) restore.symm
  rw [input,rename_run,extractionSiteAxes_action s.chain hd s.spectators.Wire φ]
  change relabel e (relabel route _) =
    relabel e (run (interactions (((mergeAxes s.chain s.spectators.Wire).map (selectPort f)).reverse)) ψ)
  rw [← List.map_reverse,selectedInteractions,← restore,rename_run]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
