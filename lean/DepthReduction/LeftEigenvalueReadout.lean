module

public import DepthReduction.PairEigenvalueReadout
public import DepthReduction.LeftSignContraction

/-! # Physical signed left Choi rows for arbitrary extracted eigenvalue words -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Left
open Bank Circuit Slots Catalyst SiteCompiler Seed.Native
noncomputable section

/-- The local input index is the physical input Choi half. The scalar
multiplying the signed state is the native Bell readout on the data half. -/
def eigenSample (k : ℕ) (l : SiteCompiler.Left Wire (k+1)) (r : Wire → Bool) (M : Matrix (k+1))
    (μ e : Data (k+1)) :=
  let a := SignResource.flipWord e μ
  ∑ q : Locations (k+1), M a q * (scale^(k+1) * character e (r ∘ l.z) *
    SignResource.state k (SignResource.physicalWord k a q))

def eigenScalar (k : ℕ) (l : SiteCompiler.Left Wire (k+1)) (r : Wire → Bool) (μ : Data (k+1)) :=
  let off := r ∘ l.flip
  let norm := scale^(2*(k+1)) * (scale^(k+1) * scale^Fintype.card (Encoding.Input (pivotMask k) k))
  let bra := fun m : SignResource.Rows k => l.oneHotBra (maskPositions _ m.val) r
  norm * (character (SignResource.flipWord off μ) (r ∘ l.z) * character off (r ∘ l.exit)) *
    transcriptOverlap (k+1) k bra

theorem eigenSample_exact (k : ℕ) (l : SiteCompiler.Left Wire (k+1)) (r : Wire → Bool) (M : Matrix (k+1))
    (h : SignedBranch l r M) (μ e : Data (k+1)) :
    let x := fun i => xor (e i) (xor (r (l.flip i)) (μ i))
    eigenSample k l r M μ e = eigenScalar k l r μ * (Slots.phase (Paper.Composition.RoundState.coordAll x) *
      character x (fun i => eval (l.corrected i) r)) := by
  let x := fun i => xor (e i) (xor (r (l.flip i)) (μ i))
  rcases eq : List.ofFn x with _|⟨c,cs⟩
  · have size := congrArg List.length eq; simp at size
  · have size : k = cs.length := Nat.succ.inj (by simpa only [List.length_ofFn,List.length_cons] using congrArg List.length eq)
    subst k
    have get : (c::cs).get = x := by
      funext i
      change (c::cs)[i.val] = _
      rw [getElem_congr_coll eq.symm]
      rw [List.getElem_ofFn]
      rfl
    have align : SignResource.flipWord (SignResource.flipWord (c::cs).get (r ∘ l.flip)) μ = e := by
      rw [get]; funext i
      change xor (xor (xor (e i) (xor (r (l.flip i)) (μ i))) (r (l.flip i))) (μ i) = e i
      cases e i <;> cases r (l.flip i) <;> cases μ i <;> rfl
    have all : (c::cs).all id = Paper.Composition.RoundState.coordAll x := by
      rw [←eq,List.ofFn_eq_map,List.all_map]; rfl
    have sample := h c cs rfl μ
    dsimp only at sample
    rw [align,all,get] at sample
    exact sample

/-- Divide out the native Bell outcome in the assigned flip bit. The
physical row then supplies the data Fourier operator's exact signed sample. -/
theorem eigenSample_frame (k : ℕ) (l : SiteCompiler.Left Wire (k+1)) (r : Wire → Bool) (M : Matrix (k+1))
    (h : SignedBranch l r M) (μ d m : Data (k+1)) (off : ∀ i, r (l.flip i) = xor (μ i) (d i))
    (terminal : ∀ i, m i = eval (l.corrected i) r) (e : Data (k+1)) :
    eigenSample k l r M μ e = eigenScalar k l r μ *
      (Slots.phase (Paper.Composition.RoundState.coordAll (fun i => xor (e i) (d i))) *
      character (fun i => xor (e i) (d i)) m) := by
  have shift (i) : xor (r (l.flip i)) (μ i) = d i := by rw [off]; cases μ i <;> cases d i <;> rfl
  simpa only [shift,←funext terminal] using eigenSample_exact k l r M h μ e

end
end DepthReduction.Pairing.Preparation.SiteReadout.Left
