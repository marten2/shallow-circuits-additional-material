module

public import DepthReduction.SpreadReduction

/-! # Width of the paper construction in the original source parameters

Both prefactors are fixed polynomials in the source width and depth. For a
bounded-spread source all dependence on the spread is in the exponential
base. The exponent constants include the fixed native encoder clocks. -/

@[expose] public section
namespace DepthReduction.Paper.Envelopes
open Seed.Native.Spatial
open Seed.Native.Spread (Source)
noncomputable section

def ordinaryPolynomial (n d : ℕ) :=
  let k := 3*n+1
  widthPolynomial k (76*d) ((76*d)*(234*k)+12*k)

def ordinaryConstant := 4*76^2*((widthBase*3746).log2+1)

/-- Converts the explicit right side of `ordinary_source_bound` directly
to a polynomial times a fixed-base exponential in the source depth. -/
theorem ordinary (n d : ℕ) :
    let k := 3*n+1
    let D := 76*d
    let L := D*(234*k)+12*k
    widthPolynomial k D L * (widthBase*3746)^(4*(D+2)^2) ≤
      ordinaryPolynomial n d * 2^(ordinaryConstant*(d+1)^2) := by
  dsimp only
  apply Nat.mul_le_mul_left
  let h := (widthBase*3746).log2+1
  have base : widthBase*3746 ≤ 2^h := Nat.lt_log2_self.le
  have exp : 4*(76*d+2)^2 ≤ 4*(76*(d+1))^2 := by gcongr; omega
  calc
    _ ≤ (2^h)^(4*(76*d+2)^2) := Nat.pow_le_pow_left base _
    _ ≤ (2^h)^(4*(76*(d+1))^2) := Nat.pow_le_pow_right (by positivity) exp
    _ = _ := by rw [←pow_mul]; apply congrArg (2^·); unfold ordinaryConstant h; ring

def encodedWidth (n d b : ℕ) := 2*((2*n+1)+(d+1)*Seed.Native.Spread.Source.widthPerClifford n b+d*n)
def encodedDepth (d : ℕ) := 14*(d+1)+76*d

/-- Evaluate the encoder width at unit spread and count the linear factors
in the site polynomial before taking out powers of the spread. -/
def spreadPolynomial (n d : ℕ) :=
  let K := encodedWidth n d 1
  let D := encodedDepth d
  widthPolynomial K D (D*(2*K*(13*9))+12*K)

def spreadConstant := 4 + 4*90^2*((36864*widthBase).log2+3)

private theorem scalePolynomial {k K L L₀ D u : ℕ} (positive : 1 ≤ u) (width : k ≤ K*u) (sites : L ≤ L₀*u) :
    widthPolynomial k D L ≤ widthPolynomial K D L₀ * u^2 := by
  let M (w l : ℕ) := 12*l + (15*w*D+3*w)+(D+1)*l*Pairing.RoundLayout.roundWidthConstant 12
  have capped : M k L ≤ M (K*u) (L₀*u) := by dsimp only [M]; gcongr
  have lim : M k L ≤ M K L₀*u := capped.trans_eq (by unfold M; ring)
  have up : u ≤ u^2 := by simpa [sq] using Nat.mul_le_mul_left u positive
  have lin := lim.trans (Nat.mul_le_mul_left _ up)
  have quad := Nat.pow_le_pow_left lim 2
  have last := sites.trans (Nat.mul_le_mul_left _ up)
  change 205*M k L + 258*(M k L)^2+25*L ≤ (205*M K L₀+258*(M K L₀)^2+25*L₀)*u^2
  nlinarith only [lin,quad,last]

private theorem width_scale (n d b : ℕ) : encodedWidth n d b ≤ encodedWidth n d 1*(b+2) := by
  let x := 2*((2*n+1)+(d+1)*(69*(2*n)+86*(2*n)^2)+d*n)
  let y := 2*(d+1)*(2*n)
  have shape (t : ℕ) : encodedWidth n d t = x+y*t := by
    dsimp only [encodedWidth,Seed.Native.Spread.Source.widthPerClifford,x,y]; ring
  rw [shape,shape,mul_one,add_mul]
  apply Nat.add_le_add
  · simpa using Nat.mul_le_mul_left x (by omega : 1 ≤ b+2)
  · apply Nat.mul_le_mul_left; omega

theorem spread_numeric (n d b : ℕ) :
    let D := encodedDepth d
    let k := encodedWidth n d b
    let a := 2*(b+2)
    let L := D*(2*k*((1+6*a)*9))+12*k
    widthPolynomial k D L * (4096*widthBase*(a+2)^2)^(4*(D+2)^2) ≤
      spreadPolynomial n d * (b+2)^(spreadConstant*(d+1)^2) := by
  intro D k a L
  let u := b+2
  let K := encodedWidth n d 1
  let L₀ := D*(2*K*(13*9))+12*K
  let h := (36864*widthBase).log2+1
  have two : 2 ≤ u := by dsimp [u]; omega
  have ku : k ≤ K*u := width_scale n d b
  have uu : u ≤ u^2 := by simpa [sq] using Nat.mul_le_mul_left u (by omega : 1 ≤ u)
  have k₂ := ku.trans (Nat.mul_le_mul_left K uu)
  have sites : L ≤ L₀*u^2 := by
    have term : 1+6*a ≤ 13*u := by change 1+6*(2*u) ≤ 13*u; omega
    calc
      L ≤ D*(2*(K*u)*((13*u)*9))+12*(K*u^2) := by dsimp only [L]; gcongr
      _ = _ := by dsimp [L₀]; ring
  have poly := scalePolynomial (D := D) ((by omega : 1 ≤ u).trans uu) k₂ sites
  have P : widthPolynomial k D L ≤ spreadPolynomial n d * u^4 := by
    change _ ≤ widthPolynomial K D L₀ * u^4
    simpa only [←pow_mul] using poly
  have constant : 36864*widthBase ≤ u^h := (Nat.lt_log2_self.le).trans (Nat.pow_le_pow_left two h)
  have aplus : a+2 ≤ 3*u := by change 2*u+2 ≤ 3*u; omega
  have base : 4096*widthBase*(a+2)^2 ≤ u^(h+2) := by
    calc
      _ ≤ 4096*widthBase*(3*u)^2 := by gcongr
      _ = (36864*widthBase)*u^2 := by ring
      _ ≤ u^h*u^2 := Nat.mul_le_mul_right _ constant
      _ = _ := (pow_add ..).symm
  have dep : D+2 ≤ 90*(d+1) := by dsimp [D,encodedDepth]; omega
  have exp : 4*(D+2)^2 ≤ 4*(90*(d+1))^2 := by gcongr
  have power : (4096*widthBase*(a+2)^2)^(4*(D+2)^2) ≤ (u^(h+2))^(4*(90*(d+1))^2) :=
    (Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right (by positivity) exp)
  refine (Nat.mul_le_mul P power).trans ?_
  rw [mul_assoc,←pow_mul,←pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  change 4+(h+2)*(4*(90*(d+1))^2) ≤ (4+4*90^2*(h+2))*(d+1)^2
  nlinarith

/-- Converts the encoder's own wire and clock counts in
`Seed.Native.Spread.Source.reduction` to the width/depth/spread bound. -/
theorem spread {n b : ℕ} (s : Source n b) :
    let D := s.clocks
    let k := s.wires
    let a := 2*(b+2)
    let L := D*(2*k*((1+6*a)*9))+12*k
    widthPolynomial k D L * (4096*widthBase*(a+2)^2)^(4*(D+2)^2) ≤
      spreadPolynomial n s.tDepth * (b+2)^(spreadConstant*(s.tDepth+1)^2) :=
  spread_numeric n s.tDepth b

end
end DepthReduction.Paper.Envelopes
