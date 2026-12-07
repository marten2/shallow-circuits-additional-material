module

public import DepthReduction.Uniform.TerminalIndexedRecord

/-! # Address indexed queries over a virtual source

An ordinary source transformation can change the input length, so
record addresses are repacked from the original stride to the virtual
source stride before forwarding the request and local byte offset. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedCut

open TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking

private def virtualPower (base : Query) : ℕ → Query
  | 0 => smallQuery 1
  | d+1 => .arithAt .mul (virtualPower base d) base

private theorem virtualPower_eval (base : Query) (d : ℕ) (t : Input) (p : ℕ) :
    (virtualPower base d).eval t p = (base.eval t p)^d := by
  induction d with
  | zero => simp [virtualPower]
  | succ d ih => simp only [virtualPower,Query.eval,Arith.eval,ih,Nat.pow_succ]

private def virtualStride (source : Transducer) (d : ℕ) : Query :=
  virtualPower (.arithAt .add (.reindex source.lengthQuery (smallQuery 0)) (smallQuery 2)) d

private theorem virtualStride_eval (source : Transducer) (d : ℕ) (t : Input) (p : ℕ) :
    (virtualStride source d).eval t p = ((source.output t).length+2)^d := by
  simp only [virtualStride,virtualPower_eval,Query.eval,Arith.eval,smallQuery_eval]
  rfl

private def throughTape (q : Query) (m : Transducer) : Query :=
  .pullback q m.lengthQuery m.bitQuery

private def recodeAddress (k : ℕ) (out : Query) (m : Transducer) (d : ℕ) : Query :=
  .arithAt .add (.arithAt .mul (packedRequest k out.outputDegree) (virtualStride m d))
    (packedOffset k out.outputDegree)

/-- Run an indexed producer over the virtual output of an ordinary
source transducer while keeping the external request unchanged. -/
@[no_expose] def indexedPrecompose (k : ℕ) (outer source : Transducer) : Transducer :=
  let len := throughTape outer.lengthQuery source
  ⟨len, .reindex (throughTape outer.bitQuery source)
    (recodeAddress k len source outer.lengthQuery.outputDegree)⟩

theorem indexedPrecompose_output (k l : ℕ) (outer source : Transducer) (t : Input) (r : ℕ)
    (fit : r < (t.length+2)^k) (virtualFit : r < ((source.output t).length+2)^l) :
    indexedOutput k (indexedPrecompose k outer source) t r =
      indexedOutput l outer (source.output t) r := by
  let v := source.output t
  let len := throughTape outer.lengthQuery source
  let a := indexedOutput k (indexedPrecompose k outer source) t r
  let b := indexedOutput l outer v r
  have vf : r < (v.length+2)^l := virtualFit
  have size : a.length = b.length := by
    change outer.lengthQuery.eval v (r%(t.length+2)^k) =
      outer.lengthQuery.eval v (r%(v.length+2)^l)
    rw [Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt vf]
  apply Input.eq_of_read size
  intro p
  by_cases h : p < a.length
  · have hb : p < b.length := size ▸ h
    have loc : p < (t.length+2)^len.outputDegree := h.trans (len.eval_lt _ _)
    obtain ⟨req,off⟩ := packedSplit_eval k len.outputDegree t r p fit loc
    rw [Input.read,dite_eq_left h,Input.read,dite_eq_left hb]
    change (outer.bitQuery.eval v ((recodeAddress k len source outer.lengthQuery.outputDegree).eval t
      (Query.requestAddress k len.outputDegree t.length r p))).testBit 0 =
      (outer.bitQuery.eval v (Query.requestAddress l outer.lengthQuery.outputDegree v.length r p)).testBit 0
    rw [show Query.requestAddress k len.outputDegree t.length r p =
      addressOf t len.outputDegree r p by simp [Query.requestAddress,addressOf,Nat.mod_eq_of_lt fit]]
    change (outer.bitQuery.eval v
      ((packedRequest k len.outputDegree).eval t (addressOf t len.outputDegree r p) *
        (virtualStride source outer.lengthQuery.outputDegree).eval t (addressOf t len.outputDegree r p) +
        (packedOffset k len.outputDegree).eval t (addressOf t len.outputDegree r p))).testBit 0 = _
    rw [req,off,virtualStride_eval,Query.requestAddress,Nat.mod_eq_of_lt vf]
  · rw [Input.read,dite_eq_right h,Input.read,dite_eq_right (by rwa [← size])]

end DepthReduction.Uniform.TerminalNamedCut
