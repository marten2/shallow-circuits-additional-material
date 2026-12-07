module

public import DepthReduction.Uniform.ShorCountTerminalBank
public import DepthReduction.Uniform.ShorManySumRadixCountDecode

/-! # Terminal signed-resource bank from the supplied-square source -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixTerminalBank

open ShorUniform
open ShorManySumRadixScatter (rows)
open ShorManySumRadixCountDecode (arity sourceArity sourceArity_eval)
open ShorWideCorrectionTape (blankLength)
open ShorCountScale ShorCountFixedWidth ShorCountTerminalLevel ShorCountTerminalBank
open ShorCountBankLayout
open TerminalSeedSerialize (smallQuery smallQuery_eval)

/-- The extra virtual tape is all zeros. Its computed length is exactly
large enough for every probe of the source's actual counting arity. -/
@[no_expose] def scaleQuery (subtotal : Bool) : Query :=
  .arithAt .mul (smallQuery 2) (.arithAt .add (sourceArity subtotal) (smallQuery 1))

theorem scaleQuery_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (scaleQuery subtotal).eval src.tape i = 2*(arity (rows subtotal src)+1) := by
  simp only [scaleQuery,Query.eval,Arith.eval,smallQuery_eval,sourceArity_eval]

def scaleTape (subtotal : Bool) (src : Source) : Input :=
  (blankLength (scaleQuery subtotal)).output src.tape

theorem scaleTape_length (subtotal : Bool) (src : Source) :
    (scaleTape subtotal src).length = 2*(arity (rows subtotal src)+1) :=
  scaleQuery_eval subtotal src 0

/-- For either CRT sum, output every resource of the deepest child bank
on its numbered layout directly from the supplied-square source. -/
theorem emitLastActiveSourceBank (subtotal : Bool) :
    ∃ F A E : ℕ, 0 < F ∧ ∃ two : 2 ≤ widthExponent F A E,
      ∃ (machine : Transducer) (C D : ℕ),
        (∀ n, machine.workspaceBits n ≤ C*Nat.clog 2 (n+2)) ∧
          ∀ (src : Source),
            let t := scaleTape subtotal src
            cutoffExponent F ≤ t.length.log2 →
            let i := (terminalLevelQuery F).eval t 0
            let b := radixDigits F t.length i
            EmitsBank machine src.tape (widthExponent F A E) b (2*cutoffExponent F) two ∧
              bankWidth b (2*cutoffExponent F) (workWidth (widthExponent F A E) b) ≤
                (src.tape.length+2)^D := by
  obtain ⟨F,A,E,pos,two,out,space,emit⟩ := emitLastActiveBank
  let generator := out.comp (blankLength (scaleQuery subtotal))
  let exp := 2*cutoffExponent F+4+widthExponent F A E
  refine ⟨F,A,E,pos,two,generator,_,(scaleQuery subtotal).outputDegree*exp,
    generator.workspaceBits_le,fun src nonbase => ?_⟩
  let t := scaleTape subtotal src
  have stream : generator.output src.tape = out.output t := Transducer.comp_output _ _ _
  obtain ⟨act,width⟩ := emit t nonbase
  refine ⟨?_,width.trans ?_⟩
  · unfold EmitsBank at act ⊢
    rw [stream]
    exact act
  · rw [pow_mul]
    have h : t.length < (src.tape.length+2)^(scaleQuery subtotal).outputDegree :=
      (scaleQuery subtotal).eval_lt src.tape 0
    exact Nat.pow_le_pow_left h.le _

end DepthReduction.Uniform.ShorManySumRadixTerminalBank
