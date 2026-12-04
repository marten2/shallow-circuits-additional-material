module

public import DepthReduction.RightSignReadout

/-! # Complete signed Choi contraction of the concrete right-site columns -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit Bank Junction SiteCompiler Seed.Native Slots SlotSupport Catalyst
noncomputable section

abbrev Data (n : ℕ) := Fin n → Bool
abbrev Locations (n : ℕ) := LiveMask n → ZMod (2^n)
abbrev Matrix (n : ℕ) := Data n → Locations n → ℂ

/-- The normalized observed right-site branch contains a record factor for
each routed subset, the signed Choi overlap and the corrected output Pauli. -/
def SignedBranch {n : ℕ} (r : SiteCompiler.Right Wire n) (v : Wire → Bool) (M : Matrix n) : Prop :=
  ∀ b : Bool, ∀ bs : List Bool, ∀ arity : n = bs.length+1,
    let R : SiteCompiler.Right Wire (bs.length+1) := arity ▸ r
    let K : Matrix (bs.length+1) := arity ▸ M
    let bits := b :: bs
    let off := fun i => eval (R.predicates i) v
    let z := v ∘ R.z
    let d := v ∘ R.exit
    ∀ μ : Data (bs.length+1),
      let e := SignResource.flipWord (SignResource.flipWord bits.get off) μ
      let a := SignResource.flipWord e μ
      let norm := scale^(2*(bs.length+1)) * (scale^(bs.length+1) *
        scale^Fintype.card (Encoding.Input (pivotMask bs.length) bs.length))
      let bra := fun m : SignResource.Rows bs.length => R.oneHotBra (maskPositions _ m.val) v
      let records := ∏ m : SignResource.Rows bs.length, RightReadout.totalGain R (maskPositions _ m.val) v *
        RightReadout.phaseRecord R (maskPositions _ m.val) v
      (∑ q : Locations (bs.length+1), K a q * (scale^(bs.length+1) * Seed.Native.character e z *
        SignResource.state bs.length (SignResource.physicalWord bs.length a q))) =
        records * ((norm * (Seed.Native.character (SignResource.flipWord off μ) z * Seed.Native.character off d) *
          transcriptOverlap bits.length bs.length bra) *
          (phase (bits.all id) * Seed.Native.character bits.get (fun j => eval (R.corrected j) v)))

def genericBranch (r : SiteCompiler.Right α n) (sub : List (Fin n)) (v : α → Bool) (p : ZMod (2^n)) :=
  ∑ y : Fin (2^n) → Bool, genericRead r sub v y * RightReadout.loadedMatrix r sub v p y

theorem from_column (r : SiteCompiler.Right Wire n) (v : Wire → Bool) (M : Matrix n)
    (col : ∀ a q, M a q = coefficient a (v ∘ r.exit) * ∏ m, genericBranch r (maskPositions _ m.val) v (q m)) :
    SignedBranch r v M := by
  intro b bs arity
  subst n
  dsimp only
  intro μ
  have eq := SignResource.right_physical_branch b bs r v μ
  dsimp only at eq
  rw [←eq]
  apply Finset.sum_congr rfl; intro q _
  rw [col,SignResource.connect_basis]
  have native (m : LiveMask (bs.length+1)) : genericBranch r (maskPositions _ m.val) v (q m) =
      RightReadout.branch r (maskPositions _ m.val) v (q m) := by
    simp only [genericBranch,RightReadout.branch,genericRead_correct]
  simp only [native]
  have c (a d : Data (bs.length+1)) : coefficient a d = scale^(bs.length+1) * Seed.Native.character a d := by
    simp [coefficient,Seed.Native.character,Finset.prod_mul_distrib]
  rw [c]
  change _ = _ * (scale^_ * _ * _ * SignResource.state _ (SignResource.physicalWord _ _ _))
  rw [two_mul (bs.length+1),pow_add]
  simp only [List.length_cons]
  ring

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)

def measuredColumn (v : Wire → Bool) : Matrix (rs.get i).axes.length := fun a q =>
  let s := rs.get i
  ∑ y : LiveMask s.axes.length → Fin (2^s.axes.length) → Bool,
    (∑ z, signRow cut ls rs i v z * CutKernel.entries (signPre s) (signAssignment _ (a,y)) z) *
      ∏ m, nativeMatrix cut ls rs i (maskId s m) v (q m) (y m)

/-- The native default Bell measurements and the actual two-rail probe
matrices at every subset implement the normalized corrected right-site sign. -/
theorem signed_site (v : Wire → Bool) : SignedBranch (spec cut ls rs i) v (measuredColumn cut ls rs i v) := by
  apply from_column
  intro a q
  rw [measuredColumn,sign_loaded]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl; intro m _
  exact nativeMask_eq cut ls rs i (maskId _ m) v (q m)

end
end DepthReduction.Pairing.Preparation.SiteReadout.Right
