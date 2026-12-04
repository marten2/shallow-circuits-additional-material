module

public import DepthReduction.Efficient.BellInvolutionPivot
public import DepthReduction.Efficient.CodedFactory
public import DepthReduction.Efficient.FamilyClocks

/-! # A terminal monomial sign from the coded catalyst tuple

Each nonempty mask receives its own copy of the selected input parity.
The two Bell reflections act on the whole coded tuple in parallel. The
tuple coefficient can correlate all the rows.
-/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit Circuit.FamilyPreparation NativeBank
open Catalyst Catalyst.SignResource Catalyst.Encoding
open Efficient.Factory (SiteTuple SiteAmplitude ShiftEigen siteShift siteShift_registerStep)
open BellInvolution (ClockWire)
open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

/-- Reflection sign depends only on the mask. -/
def positive (k : ℕ) (m : Rows k) : Bool :=
  (controlWord (k+1) (fun _ => false) false false m.val).1

def selector (k : ℕ) (x : Fin (k+1) → Bool) (m : Rows k) : Unit → Bool :=
  fun _ => (controlWord (k+1) x false false m.val).2

private theorem orientation (n : ℕ) (m : BitMask n) (x y : Fin n → Bool) (o a b : Bool) :
    (controlWord n x o a m).1 = (controlWord n y o b m).1 := by
  induction n generalizing o a b with
  | zero => rfl
  | succ n ih =>
    obtain ⟨p,m⟩ := m
    cases p with
    | false => exact ih m (x ∘ Fin.succ) (y ∘ Fin.succ) o a b
    | true => exact ih m (x ∘ Fin.succ) (y ∘ Fin.succ) (!o) (xor a (x 0)) (xor b (y 0))

abbrev Register (k : ℕ) (m : Rows k) :=
  ClockWire (2^(k+1)) (positive k m) [()]

def masks (k : ℕ) : List (Rows k) := Finset.univ.toList

abbrev Wire (k : ℕ) := Bundle (Register k) (masks k)

def rowClocks (k : ℕ) (m : Rows k) : Pivots.NamedClocks (Register k m) 2 :=
  BellInvolution.namedClocks (2^(k+1)) (positive k m) [()]

/-- All nonempty masks share the same two native T clocks. -/
def clocks (k : ℕ) : Pivots.NamedClocks (Wire k) 2 :=
  FamilyClocks.batch (Register k) (rowClocks k) (masks k)

def program (k : ℕ) : Program (Wire k) := (clocks k).program

def rowState (k : ℕ) (x : Fin (k+1) → Bool) (m : Rows k) (r : Position k) : Ket (Register k m) :=
  cleanInput (basis (Sum.elim (selector k x m) (BellInvolution.hot (2^(k+1)) r)))

def tuple (k : ℕ) (x : Fin (k+1) → Bool) (r : SiteTuple k) : Ket (Wire k) :=
  product (Register k) (fun m => rowState k x m (r m)) (masks k)

/-- The supplied parity copies and the unreflected encoded catalyst.
The one-hot labels are summed with their full joint coefficient. -/
def state (k : ℕ) (x : Fin (k+1) → Bool) (κ : SiteAmplitude k) : Ket (Wire k) :=
  ∑ q : SiteTuple k, κ q • tuple k x q

private theorem row_exact (b : Bool) (bs : List Bool) (m : Rows bs.length) (r : SiteTuple bs.length) :
    run (rowClocks bs.length m).program (rowState bs.length (b::bs).get m (r m)) =
      rowState bs.length (b::bs).get m (siteShift (b::bs).get r m) := by
  let k := bs.length
  let bits := b :: bs
  let x := bits.get
  let u := selector k x m
  have controls : Catalyst.controls bits false false m.val =
      (positive k m, Junction.parity (([()] : List Unit).map u)) := by
    rw [← control_eq]
    apply Prod.ext
    · exact orientation _ m.val x (fun _ => false) false false false
    · simp [u, selector, Junction.parity, k, bits, x]
  have shift : BellInvolution.nextLabel (2^(k+1)) (positive k m) [()] u (r m) =
      siteShift x r m :=
    (BellInvolution.nextLabel_registerStep _ _ _ _ _ _ _ controls).trans
      (congrFun (siteShift_registerStep b bs r) m).symm
  change run (BellInvolution.namedClocks (2^(k+1)) (positive k m) [()]).program
      (rowState k x m (r m)) = rowState k x m (siteShift x r m)
  rw [BellInvolution.namedClocks_program, rowState, BellInvolution.basis_action, shift]
  rfl

set_option maxHeartbeats 1500000 in
theorem tuple_exact (b : Bool) (bs : List Bool) (r : SiteTuple bs.length) :
    run (program bs.length) (tuple bs.length (b::bs).get r) =
      tuple bs.length (b::bs).get (siteShift (b::bs).get r) := by
  let k := bs.length
  let x := (b::bs).get
  let input := fun m => rowState k x m (r m)
  have h : (fun m => run (rowClocks k m).program (input m)) =
      (fun m => rowState k x m (siteShift x r m)) := funext fun m => row_exact b bs m r
  change run (FamilyClocks.batch (Register k) (rowClocks k) (masks k)).program
      (product (Register k) input (masks k)) =
    product (Register k) (fun m => rowState k x m (siteShift x r m)) (masks k)
  rw [FamilyClocks.batch_exact, h]

/-- The entire joint catalyst, including all parity copies and private
scratch, is returned with the monomial sign. -/
theorem eigen_exact (b : Bool) (bs : List Bool) (κ : SiteAmplitude bs.length) (hκ : ShiftEigen κ) :
    run (program bs.length) (state bs.length (b::bs).get κ) =
      Slots.phase ((b::bs).all id) • state bs.length (b::bs).get κ := by
  let k := bs.length
  let bits := b :: bs
  let x := bits.get
  let s := Slots.phase (bits.all id)
  let e := Equiv.addRight (fun m : Rows k => (Catalyst.weight bits false m.val : Position k))
  have shift (r : SiteTuple k) : e r = siteShift x r := by
    rw [siteShift_registerStep b bs]
    funext m
    exact (Catalyst.registerStep_eq bits m.val (r m)).symm
  have square : s * s = 1 := by
    dsimp only [s]
    cases bits.all id <;> simp [Slots.phase]
  have eigen (r : SiteTuple k) : κ (e r) = s * κ r := by
    rw [shift]
    exact hκ b bs rfl r
  simp only [state]
  rw [← linearRun_apply, map_sum]
  simp only [map_smul, linearRun_apply, tuple_exact]
  change (∑ q : SiteTuple k, κ q • tuple k x (siteShift x q)) =
    s • ∑ q : SiteTuple k, κ q • tuple k x q
  calc
    _ = ∑ q : SiteTuple k, s • (κ (e q) • tuple k x (e q)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [← shift, smul_smul, eigen, ← mul_assoc, square, one_mul]
    _ = _ := by
      rw [← Finset.smul_sum, Equiv.sum_comp e (fun q => κ q • tuple k x q)]

theorem coded_exact (b : Bool) (bs : List Bool) (lo : 3 ≤ bs.length+1) :
    let κ := Factory.codedAmplitude bs.length (Factory.Encoded.normalization bs.length)
    run (program bs.length) (state bs.length (b::bs).get κ) =
      Slots.phase ((b::bs).all id) • state bs.length (b::bs).get κ :=
  eigen_exact b bs _ (Factory.Coded.amplitude_shift_all bs.length lo)

end

end DepthReduction.Efficient.TerminalBellBank
