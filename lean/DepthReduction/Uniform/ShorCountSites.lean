module

public import DepthReduction.Exact.RadixResources
public import DepthReduction.Uniform.ShorCountScale

/-! # Ordered physical blocks for child count preparers -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountSites

open Exact.RadixColumn Exact.SumCosetPrep ShorCountScale

/-- The padded column has one test per possible count, with one
probe for each bit of that count. -/
def childSites (b : ℕ) : ℕ := (2^b)^2 * (2*b)

theorem countRows (b : ℕ) : Size b+1 = (2^b)^2 :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

def siteChart (b : ℕ) : Site b ≃ Fin (childSites b) :=
  (Equiv.prodCongr (finCongr (countRows b)) (finCongr (child_probe_width b))).trans
    finProdFinEquiv

theorem siteChart_val (b : ℕ) (s : Site b) :
    (siteChart b s).val = (2*b)*s.1.val+s.2.val := by
  change s.2.val+(2*b)*s.1.val = _
  omega

theorem siteChart_test (b : ℕ) (i : Fin (childSites b)) :
    ((siteChart b).symm i).1.val = i.val/(2*b) := rfl

theorem siteChart_probe (b : ℕ) (i : Fin (childSites b)) :
    ((siteChart b).symm i).2.val = i.val%(2*b) := rfl

/-- Each ordered site has one complete child block, with the same
amount of space even when the numbered probe is small. -/
def blockChart (b W : ℕ) : Site b × Fin W ≃ Fin (childSites b * W) :=
  (Equiv.prodCongr (siteChart b) (Equiv.refl _)).trans finProdFinEquiv

theorem blockChart_val (b W : ℕ) (s : Site b) (i : Fin W) :
    (blockChart b W (s,i)).val = W*((2*b)*s.1.val+s.2.val)+i.val := by
  change i.val+W*(siteChart b s).val = _
  rw [siteChart_val,Nat.add_comm]

def probeCountQuery (F : ℕ) : Query :=
  .arithAt .mul (ShorProductCandidateTape.smallConstant 2) (radixDigitsQuery F)

theorem probeCountQuery_eval (F : ℕ) (positive : 0 < F) (t : Input)
    (large : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    (probeCountQuery F).eval t i = 2*radixDigits F t.length i := by
  change (ShorProductCandidateTape.smallConstant 2).eval t i * (radixDigitsQuery F).eval t i = _
  rw [ShorProductCandidateTape.smallConstant_eval _ _ _ (by decide),
    radixDigitsQuery_eval F positive t large i fit]

def siteCountQuery (F : ℕ) : Query :=
  .arithAt .mul (childScaleQuery F) (probeCountQuery F)

theorem siteCountQuery_eval (F : ℕ) (positive : 0 < F) (t : Input)
    (large : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    (siteCountQuery F).eval t i = childSites (radixDigits F t.length i) := by
  change (childScaleQuery F).eval t i * (probeCountQuery F).eval t i = _
  rw [childScaleQuery_eval F positive t large i fit,probeCountQuery_eval F positive t large i fit]
  simp only [levelScale, childSites, ← pow_mul]
  rw [Nat.mul_comm 2 (radixDigits F t.length i)]

theorem siteCountQuery_workspace (F : ℕ) :
    ∃ C, ∀ n, (siteCountQuery F).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(siteCountQuery F).workspaceBits_le⟩

end DepthReduction.Uniform.ShorCountSites
