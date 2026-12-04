module

public import DepthReduction.LeftEigenvalueReadout
public import DepthReduction.RightEigenvalueReadout
public import DepthReduction.PairChoiData
public import DepthReduction.PairControlAgreement

/-! # Native signed Choi rows on the supported transcript of a pairing pass -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit OrderedData OccurrenceGraph RoundLayout Paper.Composition FixedTranscript
open Preparation SiteReadout SlotSupport SiteCompiler Catalyst
open Paper.Composition.RoundState (xorShift)
noncomputable section

/-- A basis coefficient of the native sign state at equal data halves and
the indicated one-hot position in every subset. -/
def physicalSignEntry : (n : ℕ) → Left.Data n → Left.Locations n → ℂ
  | 0,_,_ => 1
  | k+1,a,q => SignResource.state k (SignResource.physicalWord k a q)

/-- The pointwise eigenvalue equation used by the native data contraction. -/
def signedRow {n : ℕ} (μ z d m : Left.Data n) (M : Left.Matrix n) := ∃ weight : ℂ, ∀ e : Left.Data n,
    (∑ q, M (xorShift μ e) q * (walsh e z * physicalSignEntry n (xorShift μ e) q)) =
      weight * (Slots.phase (RoundState.coordAll (fun i => xor (e i) (d i))) *
        Seed.Native.character (fun i => xor (e i) (d i)) m)

/-- A site with no data coordinates has just one eigenvalue equation. -/
theorem signedRow_zero (μ z d m : Left.Data 0) (M : Left.Matrix 0) : signedRow μ z d m M := by
  classical
  let e₀ : Left.Data 0 := fun _ => false
  let c := ∑ q, M (RoundState.xorShift μ e₀) q * (walsh e₀ z * physicalSignEntry 0 (RoundState.xorShift μ e₀) q)
  refine ⟨-c,fun e => ?_⟩
  rw [show e = e₀ from Subsingleton.elim _ _]
  change c = -c * _
  simp [RoundState.coordAll,Slots.phase,Seed.Native.character]

private theorem from_left {n : ℕ} (pos : 0 < n) (l : SiteCompiler.Left Wire n) (r : Wire → Bool) (M : Left.Matrix n)
    (h : Left.SignedBranch l r M) (μ d m : Left.Data n) (off : ∀ i, r (l.flip i) = xor (μ i) (d i))
    (terminal : ∀ i, m i = eval (l.corrected i) r) :
    signedRow μ (r ∘ l.z) d m M := by
  cases n with
  | zero => omega
  | succ k =>
    exact ⟨Left.eigenScalar k l r μ,Left.eigenSample_frame k l r M h μ d m off terminal⟩

private theorem from_right {n : ℕ} (pos : 0 < n) (l : SiteCompiler.Right Wire n) (r : Wire → Bool) (M : Right.Matrix n)
    (h : Right.SignedBranch l r M) (μ d m : Right.Data n) (off : ∀ i, eval (l.predicates i) r = xor (μ i) (d i))
    (terminal : ∀ i, m i = eval (l.corrected i) r) :
    signedRow μ (r ∘ l.z) d m M := by
  cases n with
  | zero => omega
  | succ k =>
    exact ⟨Right.eigenScalar k l r μ,Right.eigenSample_frame k l r M h μ d m off terminal⟩

variable (s : RoundState) (out : s.fresh.Wire → Bool)
local notation "P" => s.chain.banks
local notation "R" => record s out

def sourceOutcome (v : Site P) (i : Fin (term P v).length) := R (.source (siteId P v) i)
def probeOutcome (v : Site P) (i : Fin (term P v).length) := R (.pauliZ (siteId P v) i)

theorem left_signedRow (b : Pair s) (v : Site P) (atLeft : v.1.val = 2*b.val)
    (pos : 0 < (term P v).length) (good : FixedTranscript.supported s out) (locality : CutLocal P s.chain.cut)
    (M : Left.Matrix (term P v).length) (h : Left.SignedBranch (left (oldSite P v) none) R M) :
    signedRow (sourceOutcome s out v) (probeOutcome s out v) (s.rowOffset out v) (s.rowControl out v) M := by
  have labels := left_row s out b v atLeft
  exact from_left pos (left (oldSite P v) none) R M h _ _ _
    (fun i => (labels i good locality).2 none (by simp [destinations])) (fun i => (labels i good locality).1)

theorem right_signedRow (b : Pair s) (v : Site P) (atRight : v.1.val = 2*b.val+1)
    (pos : 0 < (term P v).length) (good : FixedTranscript.supported s out) (locality : CutLocal P s.chain.cut)
    (agree : agrees (fun p : Port (crossing s b) (lefts s b) (rights s b) => p.1) (observed s out b))
    (M : Right.Matrix (term P v).length) (h : Right.SignedBranch (right (crossing s b) (lefts s b) (oldSite P v)) R M) :
    signedRow (sourceOutcome s out v) (probeOutcome s out v) (s.rowOffset out v) (s.rowControl out v) M := by
  have labels := right_row s out b v atRight
  exact from_right pos _ R M h _ _ _ (fun i => (labels i good locality agree).2.2) (fun i => (labels i good locality agree).1)

end
end DepthReduction.Pairing.BlockResidual
