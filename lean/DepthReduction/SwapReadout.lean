module

public import DepthReduction.PairingSemantics
public import DepthReduction.Efficient.Probe

/-! # Data action of the routed SWAP detector

The two copied eigenbits are the XX and ZZ Bell labels. Contracting the
detector and returning to the computational basis gives an actual SWAP
(or the identity), followed by the XX and ZZ Pauli errors.
-/

@[expose] public section

namespace DepthReduction.SwapReadout
open Slots Teleportation Bank

abbrev PairKet := Bool → Bool → ℂ

noncomputable def encode (ψ : PairKet) (xx zz : Bool) :=
  ∑ i : Bool, ∑ j : Bool, bra zz xx i j * ψ i j

noncomputable def decode (f : PairKet) (i j : Bool) :=
  ∑ xx : Bool, ∑ zz : Bool, bra zz xx i j * f xx zz

theorem decode_encode (ψ : PairKet) : decode (encode ψ) = ψ := by
  funext i j
  cases i <;> cases j <;>
    simp [encode,decode,bra,phase] <;>
    first | linear_combination (2*ψ false false)*scale_sq
          | linear_combination (2*ψ false true)*scale_sq
          | linear_combination (2*ψ true false)*scale_sq
          | linear_combination (2*ψ true true)*scale_sq

def action (sw ex ez : Bool) (ψ : PairKet) (i j : Bool) :=
  phase (ez && xor i j) * (if sw then ψ (xor j ex) (xor i ex) else ψ (xor i ex) (xor j ex))

def sign (sw ex ez xx zz : Bool) :=
  phase (xor (sw && xx && zz) (xor (ex && xx) (ez && zz)))

theorem intertwine (sw ex ez : Bool) (ψ : PairKet) (xx zz : Bool) :
    encode (action sw ex ez ψ) xx zz = sign sw ex ez xx zz * encode ψ xx zz := by
  cases sw <;> cases ex <;> cases ez <;> cases xx <;> cases zz <;>
    simp [action,encode,sign,bra,phase] <;> ring

theorem contracted (sw ex ez : Bool) (ψ : PairKet) (c : ℂ) (weights : PairKet)
    (h : ∀ xx zz, weights xx zz = c * sign sw ex ez xx zz) :
    decode (fun x z => weights x z * encode ψ x z) = fun i j => c * action sw ex ez ψ i j := by
  have row : (fun x z => weights x z * encode ψ x z) = fun x z => c * encode (action sw ex ez ψ) x z := by
    funext x z; rw [h,intertwine]; ring
  rw [row]
  conv_rhs => rw [← decode_encode (action sw ex ez ψ)]
  funext i j
  simp only [decode,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro z _
  ring

noncomputable def zsign (b : ProbeAmplitude.Bit) : ℂ := if b = 0 then 1 else -1

private theorem factor (s : ProbeAmplitude.Bit) (sw ex ez x z : Bool) :
    let bit := ProbeProgram.bit
    zsign (s+bit sw*bit x*bit z+bit x*bit ex+bit z*bit ez) =
      zsign s * sign sw ex ez x z := by
  let code := xor (sw && x && z) (xor (ex && x) (ez && z))
  have heq : (s+ProbeProgram.bit sw*ProbeProgram.bit x*ProbeProgram.bit z+
      ProbeProgram.bit x*ProbeProgram.bit ex+ProbeProgram.bit z*ProbeProgram.bit ez = 0) ↔
        (s = 0 ↔ code = false) := by dsimp only [code]; decide +revert
  change (if _ = 0 then 1 else -1) = (if s = 0 then 1 else -1) * phase code
  rw [if_congr heq rfl rfl]
  by_cases hs : s = 0 <;> cases hc : code <;> simp [hs,phase]

theorem paper (r : SiteCompiler.Right α k) (sub : List (Fin k)) (j : ℕ) (v : α → Bool) (ψ : PairKet) :
    decode (fun xx zz => zsign (r.swapExponent sub j v (ProbeProgram.bit xx) (ProbeProgram.bit zz)) *
      encode ψ xx zz) = fun i l => zsign (r.swapExponent sub j v 0 0) *
        action (eval (r.terms sub) v) (eval (r.swapError sub j false) v)
          (eval (r.swapError sub j true) v) ψ i l := by
  apply contracted
  intro xx zz
  rw [SiteCompiler.Right.swapExponent_eq]
  apply factor

theorem six_qubit (c d m e h f g s t : Bool) (ψ : PairKet) :
    decode (fun x z => (Efficient.Probe.branch x z c d m e h f g s t : ℂ) * encode ψ x z) =
      fun i j => (phase (Efficient.Probe.scalar m f g s t)/8) *
        action (c && d && m) (Efficient.Probe.err e s g c m) (Efficient.Probe.err h t f d m) ψ i j := by
  apply contracted
  intro x z
  rw [Efficient.Probe.branch_exact]
  generalize Efficient.Probe.scalar m f g s t = a, Efficient.Probe.err e s g c m = b,
    Efficient.Probe.err h t f d m = q, (c && d && m) = sw
  cases a <;> cases b <;> cases q <;> cases sw <;> cases x <;> cases z <;>
    norm_num [sign,phase]

end DepthReduction.SwapReadout
