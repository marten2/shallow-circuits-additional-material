module

public import DepthReduction.Uniform.ShorCountingReadoutBankEmit
public import DepthReduction.Uniform.ShorManySumRadixCountDecode

/-! # Instantiate the numbered readout on the supplied-square source -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagReadoutSource

open Circuit CircuitCode ShorUniform ShorManySum ShorManySumRadixScatter ShorManySumRadixCountDecode
open Exact.ShorModExp
open ShorCountingReadoutBankChart (bankWidth bankChart numberedProgram numberedProgram_depth numberedProgram_exact)
open ShorManySumRadixFlagReadout (Frame toggle)
open ShorManySumRadixFlagSupport (Supported markWord)
open ShorManySumRadixFlagScatter (probes)
set_option synthInstance.maxSize 4096

/-- The actual CRT bound contains at least the two distinct odd primes
3 and 5, so both reconstruction sums use a count arity above the small
readout range. -/
theorem sourceArity_ge_eight (subtotal : Bool) (src : Source) :
    8 ≤ arity (rows subtotal src) := by
  have K : 5 ≤ src.crtBound := by unfold Source.crtBound; omega
  have below : ({3,5} : Finset ℕ) ⊆ (Nat.primesLE src.crtBound).erase 2 := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨by decide,Nat.mem_primesLE.mpr ⟨by omega,by decide⟩⟩
    · exact Finset.mem_erase.mpr ⟨by decide,Nat.mem_primesLE.mpr ⟨K,by decide⟩⟩
  have arms : 2 ≤ sourceArms src := by
    change 2 ≤ oddBankSize src.crtBound
    rw [oddBankSize,Fintype.card_coe]
    exact (by decide : ({3,5} : Finset ℕ).card = 2).ge.trans (Finset.card_le_card below)
  have r : 2 ≤ rows subtotal src := by cases subtotal <;> simp [rows] <;> omega
  have b : 2 ≤ digitBits (rows subtotal src) :=
    (by decide : 2 ≤ Nat.clog 2 3).trans (Nat.clog_mono_right 2 (by omega))
  have pow : 2^2 ≤ 2^digitBits (rows subtotal src) := Nat.pow_le_pow_right (by decide) b
  exact (by decide : 8 ≤ 2*(2*2^2)).trans (Nat.mul_le_mul r (Nat.mul_le_mul b pow))

/-- The entire parallel readout is emitted from the original supplied-square
input, with its source-derived arity and no further advice. -/
@[no_expose] def emitSourceBank (subtotal : Bool) : Transducer :=
  ShorCountingReadoutBankEmit.emit (sourceArity subtotal)

theorem emitSourceBank_read (subtotal : Bool) (src : Source) :
    let u := arity (rows subtotal src)
    read ((emitSourceBank subtotal).output src.tape).toList = some ⟨bankWidth u,numberedProgram u⟩ :=
  ShorCountingReadoutBankEmit.emit_read (sourceArity subtotal) src.tape _ (sourceArity_eval subtotal src)
    (sourceArity_ge_eight subtotal src)

theorem emitSourceBank_depth (subtotal : Bool) (src : Source) :
    let u := arity (rows subtotal src)
    depth (numberedProgram u) ≤ 40*Nat.clog 2 (probes u+1)+59 :=
  numberedProgram_depth _

/-- The placed readout toggles the all-zero flags with phase one on every
ambient frame ket, and returns all of its private work to zero. -/
theorem emitSourceBank_toggle (subtotal : Bool) (src : Source)
    (ψ : Ket (Frame (arity (rows subtotal src)))) :
    let u := arity (rows subtotal src)
    run (numberedProgram u) (relabel (bankChart u) (cleanInput ψ)) =
      relabel (bankChart u) (cleanInput (ψ ∘ toggle u)) := by
  let u := arity (rows subtotal src)
  change run (numberedProgram u) (relabel (bankChart u) (cleanInput ψ)) = _
  rw [numberedProgram,rename_run]
  apply congrArg (relabel (bankChart u))
  simpa only [ShorCountingReadoutEmit.bank,one_smul,List.prod_replicate,List.map_const',one_pow] using
    (ShorManySumRadixFlagReadout.program_action (u := u)
      ⟨ShorCountingReadoutEmit.Work (probes u),inferInstance,inferInstance⟩
      (ShorCountingReadoutEmit.siteProgram (probes u)) 1
      (fun φ => by rw [ShorCountingReadoutEmit.siteProgram_clean,one_smul]) ψ)

/-- On the established signed-probe support the decoded physical bank
writes the exact weight flags and restores the readout work to zero. -/
theorem emitSourceBank_exact (subtotal : Bool) (src : Source)
    (ψ : Ket (Frame (arity (rows subtotal src)))) (h : Supported ψ) :
    let u := arity (rows subtotal src)
    run (numberedProgram u) (relabel (bankChart u) (cleanInput ψ)) =
      relabel (bankChart u) (cleanInput (ψ ∘ markWord)) :=
  numberedProgram_exact ψ h

theorem emitSourceBank_workspace (subtotal : Bool) :
    ∃ C, ∀ n, (emitSourceBank subtotal).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ShorCountingReadoutBankEmit.emit_workspace _

end DepthReduction.Uniform.ShorManySumRadixFlagReadoutSource
