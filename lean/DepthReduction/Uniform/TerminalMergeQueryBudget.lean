module

public import DepthReduction.Uniform.Logspace

/-! # The existing pullback budget across successive merge tapes

This bounds the certificate of literal query nesting. It does not bound
the space of other evaluators for the same serialized operands.
-/

@[expose] public section

namespace DepthReduction.Uniform

/-- The immediate query syntax obtained by recomputing a list of serialized stages in sequence. -/
def successivePullback : List Transducer → Query → Query
  | [], q => q
  | e :: stages, q => .pullback (successivePullback stages q) e.lengthQuery e.bitQuery

/-- The nested query scans exactly the successive virtual tapes. -/
theorem successivePullback_eval (stages : List Transducer) (q : Query) (t : Input) (i : ℕ) :
    (successivePullback stages q).eval t i = q.eval (stages.foldl (fun u m => m.output u) t) i := by
  induction stages generalizing t with
  | nil => rfl
  | cons m stages ih => exact ih (m.output t)

private theorem successivePullback_words (stages : List Transducer) (q : Query) :
    q.workWords + 4 * stages.length ≤ (successivePullback stages q).workWords := by
  induction stages with
  | nil => simp [successivePullback]
  | cons e stages ih =>
    simp only [successivePullback, Query.workWords, List.length_cons]
    omega

private theorem successivePullback_degree (stages : List Transducer) (q : Query) :
    q.workDegree ≤ (successivePullback stages q).workDegree := by
  induction stages with
  | nil => exact Nat.le_refl _
  | cons e stages ih =>
    simp only [successivePullback, Query.workDegree]
    apply ih.trans
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (le_max_left ..)

/-- Each extra re-evaluation level charges at least four root-sized words
in the existing `Query.workspaceBits` certificate, even after compacting
the virtual tape. -/
theorem successivePullback_rootCost (stages : List Transducer) (q : Query) (n : ℕ)
    (positive : 0 < q.workDegree) :
    (q.workWords + 4 * stages.length) * Nat.clog 2 (n+2) ≤ (successivePullback stages q).workspaceBits n := by
  unfold Query.workspaceBits
  refine Nat.mul_le_mul (successivePullback_words stages q) (Nat.clog_mono_right 2 ?_)
  exact Nat.le_self_pow (Nat.ne_zero_of_lt (positive.trans_le (successivePullback_degree stages q))) _

end DepthReduction.Uniform
