module

public import DepthReduction.LeftSiteReadout
public import DepthReduction.SiteProbeProduct

/-! # Complete generated left-site sign contraction -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Left
open Circuit Bank Junction SiteCompiler Seed.Native Slots SlotSupport Catalyst
noncomputable section

abbrev Data (n : ℕ) := Fin n → Bool
abbrev Locations (n : ℕ) := LiveMask n → ZMod (2^n)
abbrev Matrix (n : ℕ) := Data n → Locations n → ℂ

/-- Fourier readout of the data exits, the selected Bell column on every
one-hot mask, and a Bell connection to the actual signed Choi resource. -/
def SignedBranch {n : ℕ} (l : SiteCompiler.Left Wire n) (r : Wire → Bool) (M : Matrix n) : Prop :=
  ∀ b : Bool, ∀ bs : List Bool, ∀ arity : n = bs.length+1,
    let L : SiteCompiler.Left Wire (bs.length+1) := arity ▸ l
    let K : Matrix (bs.length+1) := arity ▸ M
    let bits := b :: bs
    let off := r ∘ L.flip
    let z := r ∘ L.z
    let d := r ∘ L.exit
    ∀ μ : Data (bs.length+1),
      let e := SignResource.flipWord (SignResource.flipWord bits.get off) μ
      let a := SignResource.flipWord e μ
      let norm := scale^(2*(bs.length+1)) * (scale^(bs.length+1) *
        scale^Fintype.card (Encoding.Input (pivotMask bs.length) bs.length))
      let bra := fun m : SignResource.Rows bs.length => L.oneHotBra (maskPositions _ m.val) r
      (∑ q : Locations (bs.length+1), K a q * (scale^(bs.length+1) * Seed.Native.character e z *
        SignResource.state bs.length (SignResource.physicalWord bs.length a q))) =
        (norm * (Seed.Native.character (SignResource.flipWord off μ) z * Seed.Native.character off d) *
          transcriptOverlap bits.length bs.length bra) *
          (phase (bits.all id) * Seed.Native.character bits.get (fun j => eval (L.corrected j) r))

private theorem coeff_character (a d : Data n) :
    coefficient a d = scale^n * Seed.Native.character a d := by
  simp [coefficient,Seed.Native.character,Finset.prod_mul_distrib]

private theorem from_column (l : SiteCompiler.Left Wire n) (r : Wire → Bool) (M : Matrix n)
    (col : ∀ a q, M a q = coefficient a (r ∘ l.exit) * ∏ m, SignResource.rawLeft l r m (q m)) :
    SignedBranch l r M := by
  intro b bs arity
  subst n
  dsimp only
  intro μ
  have eq := SignResource.left_branch b bs l r μ
  dsimp only at eq
  rw [←eq]
  apply Finset.sum_congr rfl
  intro q _
  rw [col,coeff_character,SignResource.connect_basis]
  change _ = _ * (scale^_ * _ * _ * SignResource.state _ (SignResource.physicalWord _ _ _))
  rw [two_mul (bs.length+1),pow_add]
  simp only [List.length_cons]
  ring

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
    (unique : ((ls++rs).map OldSite.id).Nodup) (i : Fin ls.length)

def measuredColumn (v out : Wire → Bool) : Matrix (ls.get i).axes.length := fun a q =>
  let x := assignment cut ls rs unique i (a,fun m p => decide ((p.val : ZMod (2^(ls.get i).axes.length)) = q m))
  ∑ z, row cut ls rs v out (.inl i) z * CutKernel.entries (prePorts cut ls rs i) x z

/-- A physical left-site subsector has the emitted monomial sign and
corrected outgoing Pauli character, for every old input and transcript. -/
theorem signed_site (v out : Wire → Bool) :
    SignedBranch (left (ls.get i) none) out (measuredColumn cut ls rs unique i v out) :=
  from_column _ _ _ (occupied cut ls rs unique i v out)

/-- The same sign contraction with the precise local matrix factor of the
actual full probe stage used in the physical pass. -/
theorem signed_probe (right : (rs.map OldSite.id).Nodup) (v out : Wire → Bool) :
    SignedBranch (left (ls.get i) none) out (fun a q =>
      let x := assignment cut ls rs unique i (a,fun m p => decide ((p.val : ZMod (2^(ls.get i).axes.length)) = q m))
      ∑ z, row cut ls rs v out (.inl i) z * probeKernel cut ls rs unique right (.inl i) x z) := by
  rw [left_probeKernel cut ls rs unique right i]
  have eq (x y : Ports cut ls rs i → Bool) :
      basisKernel cut ls rs false (.inl i) x y = CutKernel.entries (prePorts cut ls rs i) x y := by
    unfold basisKernel CutKernel.entries
    apply Finset.prod_congr rfl; intro q _
    have same : q.val ∈ BlockBasis.ports cut ls rs false ↔ q ∈ prePorts cut ls rs i := by
      simp [BlockBasis.ports,prePorts]
    simp only [same]
  simp only [eq]
  exact signed_site cut ls rs unique i v out

end
end DepthReduction.Pairing.Preparation.SiteReadout.Left
