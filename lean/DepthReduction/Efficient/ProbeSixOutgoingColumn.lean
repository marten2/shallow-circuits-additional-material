module

public import DepthReduction.Efficient.ProbeSixNumberedColumn
public import DepthReduction.Efficient.ProbeSixBell

/-! # The outgoing native Bell row of a numbered mask -/

public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank
open Pairing RoundLayout ProbeProgram SiteCompiler

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

/-- The number of pairs in the outgoing matching on a numbered mask. -/
def outgoingCount (m : NumberedMask ps) := 2^((maskSite ps m).axes.length-1)

omit [DecidableEq A] in
private theorem outgoing_size (m : NumberedMask ps) :
    2^(maskSite ps m).axes.length = 2 * outgoingCount ps m := by
  have mem := List.mem_toFinset.mp m.2.2.property
  have used : m.2.2.val ≠ [] := by simpa using (List.mem_filter.mp mem).2
  obtain ⟨j,_⟩ := List.exists_mem_of_ne_nil _ used
  have positive : 0 < (maskSite ps m).axes.length := Nat.zero_lt_of_lt j.isLt
  let k := (maskSite ps m).axes.length-1
  have succ : (maskSite ps m).axes.length = k+1 := (Nat.sub_add_cancel (Nat.succ_le_of_lt positive)).symm
  change 2^(maskSite ps m).axes.length = 2 * 2^k
  rw [succ, pow_succ']

/-- The actual outgoing Bell matching, B or ABA according to the mask parity. -/
def outgoingMatching (m : NumberedMask ps) :
    BellMatching.Matching (Fin (outgoingCount ps m)) (MaskData ps m) :=
  (NativeBellMatching.siteMatching (outgoingCount ps m) (m.2.2.val.length % 2 == 1) false).trans
    (finCongr (outgoing_size ps m).symm)

/-- A native outgoing Bell readout on this register and its local scratch. -/
def outgoingMaskProgram (m : NumberedMask ps) :
    Program (MaskData ps m ⊕ Fin (outgoingCount ps m)) := NativeBellMatching.matched (outgoingMatching ps m)

omit [DecidableEq A] in
theorem outgoing_mask_depth (m : NumberedMask ps) : depth (outgoingMaskProgram ps m) = 7 :=
  NativeBellMatching.matched_depth _

omit [DecidableEq A] in
theorem outgoing_mask_scratch_support (m : NumberedMask ps) (ψ : Ket (MaskData ps m))
    (x : MaskData ps m ⊕ Fin (outgoingCount ps m) → Bool)
    (dirty : ¬ ∀ p, x (.inr p) = false) :
    run (outgoingMaskProgram ps m) (cleanInput ψ) x = 0 := by
  rw [outgoingMaskProgram, NativeBellMatching.matched_action, cleanInput]
  exact ite_eq_right dirty

private theorem readout_row (n k : ℕ) (size : n = 2*k) (odd : Bool)
    (state : Fin n → Bool) (out : ℕ → Bool) :
    let π := (NativeBellMatching.siteMatching k odd false).trans (finCongr size.symm)
    Preparation.SiteBellReadout.path n odd false state out =
      BellMatching.amplitude π (fun i => out (π (i,true)).val) (fun i => out (π (i,false)).val) state := by
  subst n
  simp only [finCongr_refl, Equiv.trans_refl]
  rw [Preparation.SiteBellReadout.generated, ← NativeBellMatching.generated_pairs, List.map_map,
    ← List.ofFn_eq_map, List.prod_ofFn, BellMatching.amplitude]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_def, Preparation.SiteBellReadout.atNat_val]

/-- The native outgoing circuit applied to the numbered mask matrix realizes
exactly its normalized mask branch. -/
theorem outgoing_mask_branch (m : NumberedMask ps) (v : Wire → Bool)
    (q : ZMod (2^(maskSite ps m).axes.length)) :
    run (outgoingMaskProgram ps m)
      (cleanInput (ProbeSix.maskMatrix (innerCut ps cut m.1) (leftSites ps m.1)
        (rightSites ps m.1) m.2.1 m.2.2 v q))
      (Sum.elim (fun p => v (maskName ps ⟨m,p⟩)) fun _ => false) =
    ProbeSix.maskBranch (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1) m.2.1 m.2.2 v q := by
  let matrix := ProbeSix.maskMatrix (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1) m.2.1 m.2.2 v q
  let π := outgoingMatching ps m
  unfold outgoingMaskProgram ProbeSix.maskBranch
  rw [NativeBellMatching.with_reference π (fun _ : Unit => matrix) () (fun p => v (maskName ps ⟨m,p⟩))]
  apply Finset.sum_congr rfl
  intro state _
  apply congrArg (· * matrix state)
  exact (readout_row _ _ (outgoing_size ps m) (m.2.2.val.length % 2 == 1) state
    (fun p => v (.lateBell (maskSite ps m).id (m.2.2.val.map Fin.val) p))).symm

end
end DepthReduction.Efficient.ProbeSix.Placement
