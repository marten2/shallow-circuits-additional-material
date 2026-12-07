module

public import DepthReduction.Uniform.ShorCountTreeClean
public import DepthReduction.Uniform.TerminalOrigins

/-! # Concrete numbered coordinates for the coherent count tree -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open Circuit NativeBank TerminalOrigins

noncomputable def physicalWidth : ℕ → ℕ
  | 0 => 2 + (1 + (bankSlots leafBank).length)
  | d+1 => size (d+1)+1 +
      ((physicalWidth d + physicalWidth d) + (bankSlots (ShorCountCombine.bank (size d) (size d))).length)

def unitNumber : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv x := by cases x; rfl
  right_inv x := Subsingleton.elim _ _

noncomputable def numbering : (d : ℕ) → Wires d ≃ Fin (physicalWidth d)
  | 0 =>
    (Equiv.sumCongr (Equiv.refl (Fin 2))
      ((Equiv.sumCongr unitNumber (bankNumbering leafBank)).trans
        (finSumFinEquiv (m := 1)))).trans finSumFinEquiv
  | d+1 =>
    let recChart := numbering d
    let kids := (Equiv.sumCongr recChart recChart).trans finSumFinEquiv
    let payload := (Equiv.sumCongr kids (bankNumbering (ShorCountCombine.bank (size d) (size d)))).trans
      finSumFinEquiv
    (Equiv.sumCongr (Equiv.refl _) payload).trans finSumFinEquiv

theorem numbering_root (d : ℕ) (q : Output d) : (numbering d (.inl q)).val = q.val := by
  cases d <;> rfl

theorem numbering_left (d : ℕ) (q : Wires d) :
    (numbering (d+1) (.inr (.inl (.inl q)))).val = size (d+1)+1+(numbering d q).val := rfl

theorem numbering_right (d : ℕ) (q : Wires d) :
    (numbering (d+1) (.inr (.inl (.inr q)))).val =
      size (d+1)+1+(physicalWidth d+(numbering d q).val) := rfl

theorem numbering_nodeWork (d : ℕ) (q : NodeWork d) :
    (numbering (d+1) (.inr (.inr q))).val =
      size (d+1)+1+(physicalWidth d+physicalWidth d+
        (bankNumbering (ShorCountCombine.bank (size d) (size d)) q).val) := rfl

theorem physicalWidth_le (d : ℕ) : physicalWidth d ≤ 100*(size d)^4 := by
  have eq := Fintype.card_congr (numbering d)
  rw [Fintype.card_fin] at eq
  rw [← eq]
  exact workspace_le d

noncomputable def writeNumbering (d : ℕ) : Ports d ≃ Fin (physicalWidth d+(size d+1)) :=
  (Equiv.sumCongr (numbering d) (Equiv.refl _)).trans finSumFinEquiv

noncomputable def numberedCountWrite (d : ℕ) : Program (Fin (physicalWidth d+(size d+1))) :=
  (countWrite d).map (Layer.rename (writeNumbering d).toEmbedding)

theorem numberedCountWrite_action (d : ℕ) (ψ : Assignment d × (Output d → Bool) → ℂ) :
    run (numberedCountWrite d) (relabel (writeNumbering d) (inputKet d ψ)) =
      relabel (writeNumbering d)
        (∑ x : Assignment d × (Output d → Bool), ψ x • basis
          (Sum.elim (startWord d x.1) (fun j => xor (x.2 j) (Exact.WeightFlagDecoder.oneHot (count d x.1) j)))) := by
  rw [numberedCountWrite,rename_run,countWrite_action]

theorem numberedCountWrite_depth (d : ℕ) : depth (numberedCountWrite d) ≤ 36+65*d := by
  simpa only [numberedCountWrite,depth,List.length_map] using countWrite_depth d

theorem numberedCountWrite_width (d : ℕ) :
    physicalWidth d+(size d+1) ≤ 102*(size d)^4 := by
  have h := physicalWidth_le d
  have count := Nat.le_self_pow (by decide : 4 ≠ 0) (size d)
  have positive : 0 < size d := by rw [size_pow]; positivity
  omega

end DepthReduction.Uniform.ShorCountTree
