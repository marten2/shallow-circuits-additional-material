module

public import DepthReduction.Uniform.TerminalMergeBanksRouting

/-! # Source monomial indices of the first stage

Under the merge hypotheses the pair extraction drops no literal.
The first-stage sender index, arity, and literal positions therefore
refer to raw old-bank positions even if an individual literal repeats.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript Merge Pair PairData TerminalMergeRecords

theorem firstSourceBank_eq (c : ActiveChain) (hd : IsHD c) (hro : NoReadOnly c)
    (name : c.Name → ℕ) (J : ℕ) :
    ((encodedBanks c name)[2*J]?.getD []) =
      (pairData c J).D1.map (List.map fun a => name a.val.val) := by
  have h := congrArg (List.map (List.map name)) (pairData_D1 hd hro J)
  simp only [List.map_map,Function.comp_def,List.map_map] at h
  rw [h]
  unfold encodedBanks bankAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases c.banks[2*J]? <;> rfl

theorem firstSourceTerm_eq (c : ActiveChain) (hd : IsHD c) (hro : NoReadOnly c)
    (name : c.Name → ℕ) (J : ℕ) (i : (pairData c J).T1) :
    ((encodedBanks c name)[2*J]?.getD [])[i.val.val]? =
      some (((pairData c J).D1.get i.val).map fun a => name a.val.val) := by
  rw [firstSourceBank_eq c hd hro name J,List.getElem?_map,
    List.getElem?_eq_getElem i.val.isLt]
  rfl

theorem firstSourceLiteral_eq (c : ActiveChain) (hd : IsHD c) (hro : NoReadOnly c)
    (name : c.Name → ℕ) (J : ℕ) (i : (pairData c J).T1) (p : Fin ((pairData c J).k1 i)) :
    (((encodedBanks c name)[2*J]?.getD [])[i.val.val]?.getD [])[p.val]? =
      some (name ((pairData c J).wire1 i p).val.val) := by
  rw [firstSourceTerm_eq c hd hro name J i,Option.getD_some,List.getElem?_map,
    List.getElem?_eq_getElem p.isLt]
  rfl

end DepthReduction.Uniform.TerminalMergeBanks
