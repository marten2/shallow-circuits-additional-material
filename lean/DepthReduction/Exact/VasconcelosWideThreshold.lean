module

public import DepthReduction.Exact.VasconcelosWideResources
public import DepthReduction.Exact.VasconcelosWideCompareOracle
public import DepthReduction.Exact.VasconcelosWideDispatcher

/-! # Wide XOR threshold oracle with shared workspace -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideThreshold

open Circuit Manuscript LocalParallel
open VasconcelosWideCircuit VasconcelosWidePlan VasconcelosWideTree
open VasconcelosWideResources VasconcelosWideCompareOracle
open VasconcelosWideDispatcher (ThresholdCertificate)
open SmallRegister.IntervalFlags (addressValue addressWord)

noncomputable section

/-- Inputs use the low wires of a padded arena with a spare high bit.
Every cutoff uses the same workspace and exact gate envelope. -/
theorem threshold_exists (m r k : ℕ) (hr : 1 ≤ r) (pad : m < width r k)
    {fan cap : ℝ} (hc : 1 ≤ cap)
    (fits : ∀ i < k, (branch r i : ℝ) ≤ fan ∧ (branch r i : ℝ)+1 ≤ cap) :
    Nonempty (ThresholdCertificate m fan cap (2*(3+8*k)+1)
      (2*((3+15*k)*width r k)+1) (Fintype.card (Arena r k))) := by
  classical
  let n := width r k
  let e := (Fin.castLEEmb pad.le).trans (dataPort r k)
  let R : Paper.Composition.Register := ⟨Scratch e, inferInstance, inferInstance⟩
  refine ⟨⟨R, ?_, ?_⟩⟩
  · have h := scratch_card_add e
    change Fintype.card (Scratch e) ≤ _
    omega
  intro M
  let z := addressWord n (min M (2^m))
  let pred (x : Fin m → Bool) := decide (addressValue m x < M)
  let inp (x : Fin m → Bool) := initWord r k (padWord pad.le x)
  let out (x : Fin m → Bool) := resultWord r k (padWord pad.le x) z
  obtain ⟨D,G,allowed⟩ := compute_cost r k hr z hc fits
  have read (x : Fin m → Bool) : inp x ∘ e = x := by
    funext j
    change initWord r k (padWord pad.le x) (dataPort r k (Fin.castLE pad.le j)) = _
    exact (congrFun (init_data r k (padWord pad.le x)) _).trans (padWord_low pad.le x j)
  have zero (x : Fin m → Bool) (j : Arena r k) (off : j ∉ Set.range e) : inp x j = false := by
    by_cases hh : j ∈ Set.range (dataPort r k)
    · obtain ⟨a,rfl⟩ := hh
      have ha : m ≤ a.val := by
        by_contra! lt
        exact off ⟨⟨a.val,lt⟩, congrArg (dataPort r k) (Fin.ext rfl)⟩
      exact (congrFun (init_data r k (padWord pad.le x)) a).trans (padWord_high pad.le x a ha)
    · exact init_off_data r k _ _ hh
  have root_value (x : Fin m → Bool) : out x (root r k false) = pred x := by
    change resultWord r k (padWord pad.le x) z (root r k false) = _
    rw [result_root]
    exact padded_comparison pad x M
  obtain ⟨q,hqD,hqG,hq,_,act⟩ := clean_oracle (compute r k z) e (root r k false) pred
    inp out allowed read zero (fun x => compute_basis r k _ z) root_value
  exact ⟨q,hq,hqD.le.trans (by omega),hqG.le.trans (by omega),act⟩

end
end DepthReduction.Exact.VasconcelosWideThreshold
