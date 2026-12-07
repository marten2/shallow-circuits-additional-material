module

public import DepthReduction.Uniform.ShorProductCandidateTape

/-! # Composition and windows of indexed binary streams -/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideStream

open ShorProductCandidateTape ShorProductCoefficientStream ShorProductExtensionPacking
open ShorProductExtensionFrames

/-- Apply an ordinary transducer in each source context and pass the
local output position to its bit query. -/
def indexedComp (k : ℕ) (outer source : Transducer) : Transducer :=
  let length := Query.pullbackAt k outer.lengthQuery source.lengthQuery source.bitQuery
  ⟨length, .pullbackIndexed k length.outputDegree outer.bitQuery source.lengthQuery source.bitQuery⟩

theorem indexedComp_output (k : ℕ) (outer source : Transducer) (t : Input) (r : ℕ)
    (hr : r < (t.length+2)^k) :
    indexedOutput k (indexedComp k outer source) t r = outer.output (indexedOutput k source t r) := by
  let m := indexedComp k outer source
  let s := indexedOutput k source t r
  let a := indexedOutput k m t r
  let b := outer.output s
  have len : a.length = b.length := by
    change m.lengthQuery.eval t (r%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt hr]
    rfl
  apply Input.eq_of_read len
  intro i
  by_cases h : i < a.length
  · have h' : i < b.length := len ▸ h
    let d := m.lengthQuery.outputDegree
    have iFit : i < (t.length+2)^d := h.trans (m.lengthQuery.eval_lt _ _)
    let p := addressOf t d r i
    have pos : Query.requestAddress k d t.length r i = p := by
      simp [Query.requestAddress, addressOf, p, Nat.mod_eq_of_lt hr]
    have pFit : p < (t.length+2)^(k+d) := by
      rw [← pos]
      exact Query.requestAddress_lt iFit
    obtain ⟨rq, off⟩ := Query.requestAddress_decode (degree := k) (request := r) iFit
    rw [pos, Nat.mod_eq_of_lt hr] at rq
    rw [pos] at off
    rw [Input.read, dite_eq_left h, Input.read, dite_eq_left h']
    change ((Query.pullbackIndexed k d outer.bitQuery source.lengthQuery source.bitQuery).eval t
      (Query.requestAddress k d t.length r i)).testBit 0 = (outer.bitQuery.eval s i).testBit 0
    rw [pos, Query.eval, Nat.mod_eq_of_lt pFit, rq, off]
    dsimp only [s, indexedOutput]
    rw [Nat.mod_eq_of_lt hr]
  · rw [Input.read, dite_eq_right h, Input.read, dite_eq_right (by rwa [← len])]

/-- Concatenate two context-dependent streams. The local splitters of
the comparison frame drop its length header before the result is read. -/
def indexedJoin (k : ℕ) (left right : Transducer) : Transducer :=
  indexedComp k ((arm false).append (arm true)) (packFrames k left right)

theorem indexedJoin_output (k : ℕ) (left right : Transducer) (t : Input) (r : ℕ)
    (hr : r < (t.length+2)^k) :
    indexedOutput k (indexedJoin k left right) t r =
      (indexedOutput k left t r).append (indexedOutput k right t r) := by
  rw [indexedJoin, indexedComp_output _ _ _ _ _ hr, packFrames_output, Transducer.append_output,
    arm_output, arm_output]
  rfl

/-- Select a zero-extended window of a context-dependent stream using
a source-computed start position and output width. -/
@[no_expose] def indexedWindow (k : ℕ) (source : Transducer) (start width : Query) : Transducer :=
  let req := packedRequest k width.outputDegree
  let loc := packedOffset k width.outputDegree
  let column := Query.arithAt .add (.reindex start req) loc
  let address := packAddress source.lengthQuery.outputDegree req column
  let fits := Query.arithAt .less column (.reindex source.lengthQuery req)
  ⟨width, .arithAt .mul fits (.reindex source.bitQuery address)⟩

theorem indexedWindow_output (k : ℕ) (source : Transducer) (start width : Query) (t : Input)
    (r : ℕ) (hr : r < (t.length+2)^k) :
    let src := indexedOutput k source t r
    indexedOutput k (indexedWindow k source start width) t r =
      (⟨width.eval t r, fun j => src.read (start.eval t r+j.val)⟩ : Input) := by
  let src := indexedOutput k source t r
  let out := indexedOutput k (indexedWindow k source start width) t r
  let expected : Input := ⟨width.eval t r, fun j => src.read (start.eval t r+j.val)⟩
  have len : out.length = expected.length := by
    change width.eval t (r%(t.length+2)^k) = width.eval t r
    rw [Nat.mod_eq_of_lt hr]
  apply Input.eq_of_read len
  intro i
  by_cases h : i < expected.length
  · have h' : i < out.length := by rwa [len]
    have iFit : i < (t.length+2)^width.outputDegree := h.trans (width.eval_lt t r)
    let d := width.outputDegree
    let packed := addressOf t d r i
    let req := packedRequest k d
    let loc := packedOffset k d
    let column := Query.arithAt .add (.reindex start req) loc
    let address := packAddress source.lengthQuery.outputDegree req column
    let fits := Query.arithAt .less column (.reindex source.lengthQuery req)
    obtain ⟨rq, idx⟩ := packedSplit_eval k d t r i hr iFit
    have ci : column.eval t packed = start.eval t r+i := by
      change start.eval t (req.eval t packed)+loc.eval t packed = _
      rw [rq, idx]
    have ls : src.length = source.lengthQuery.eval t r := by
      change source.lengthQuery.eval t (r%(t.length+2)^k) = _
      rw [Nat.mod_eq_of_lt hr]
    rw [Input.read, dite_eq_left h', Input.read, dite_eq_left h]
    change ((fits.eval t (Query.requestAddress k d t.length r i)) *
      source.bitQuery.eval t (address.eval t (Query.requestAddress k d t.length r i))).testBit 0 =
      src.read (start.eval t r+i)
    rw [show Query.requestAddress k d t.length r i = packed by
      simp [Query.requestAddress, addressOf, packed, Nat.mod_eq_of_lt hr]]
    change ((if column.eval t packed < source.lengthQuery.eval t (req.eval t packed) then 1 else 0) *
      source.bitQuery.eval t (address.eval t packed)).testBit 0 = _
    rw [ci, rq, ← ls]
    by_cases inside : start.eval t r+i < src.length
    · rw [ite_eq_left inside, Nat.one_mul, packAddress_eval, rq, ci, Input.read, dite_eq_left inside]
      change _ = (source.bitQuery.eval t (Query.requestAddress k source.lengthQuery.outputDegree
        t.length r (start.eval t r+i))).testBit 0
      simp [Query.requestAddress, addressOf, Nat.mod_eq_of_lt hr]
    · rw [ite_eq_right inside, Nat.zero_mul, Nat.zero_testBit, Input.read, dite_eq_right inside]
  · rw [Input.read, dite_eq_right (by rwa [len]), Input.read, dite_eq_right h]

/-- Pick one of two equally wide streams by a source-computed flag. -/
@[no_expose] def indexedChoice (k : ℕ) (width flag : Query) (yes no : Transducer) : Transducer :=
  let req := packedRequest k width.outputDegree
  let loc := packedOffset k width.outputDegree
  let selection := Query.reindex flag req
  let addr (m : Transducer) := packAddress m.lengthQuery.outputDegree req loc
  let a := Query.reindex yes.bitQuery (addr yes)
  let b := Query.reindex no.bitQuery (addr no)
  ⟨width, .arithAt .add (.arithAt .mul selection a)
    (.arithAt .mul (.arithAt .sub (smallConstant 1) selection) b)⟩

theorem indexedChoice_output (k : ℕ) (width flag : Query) (yes no : Transducer)
    (t : Input) (r : ℕ) (hr : r < (t.length+2)^k) (select : Bool)
    (flagValue : flag.eval t r = select.toNat)
    (yesWidth : (indexedOutput k yes t r).length = width.eval t r)
    (noWidth : (indexedOutput k no t r).length = width.eval t r) :
    indexedOutput k (indexedChoice k width flag yes no) t r =
      if select then indexedOutput k yes t r else indexedOutput k no t r := by
  let a := indexedOutput k (indexedChoice k width flag yes no) t r
  let y := indexedOutput k yes t r
  let n := indexedOutput k no t r
  let out := if select then y else n
  have len : a.length = width.eval t r := by
    change width.eval t (r%(t.length+2)^k) = width.eval t r
    rw [Nat.mod_eq_of_lt hr]
  have olen : out.length = width.eval t r := by
    cases select <;> simp [out, y, n, yesWidth, noWidth]
  apply Input.eq_of_read (len.trans olen.symm)
  intro i
  by_cases h : i < width.eval t r
  · have ai : i < a.length := by rwa [len]
    have fit : i < (t.length+2)^width.outputDegree := h.trans (width.eval_lt t r)
    let d := width.outputDegree
    let j := addressOf t d r i
    let req := packedRequest k d
    let loc := packedOffset k d
    let addr (m : Transducer) := packAddress m.lengthQuery.outputDegree req loc
    have yi : i < y.length := by rwa [yesWidth]
    have ni : i < n.length := by rwa [noWidth]
    obtain ⟨rq, off⟩ := packedSplit_eval k d t r i hr fit
    have addrEq (m : Transducer) : (addr m).eval t j =
        Query.requestAddress k m.lengthQuery.outputDegree t.length r i := by
      change (packAddress m.lengthQuery.outputDegree req loc).eval t j = _
      rw [packAddress_eval, rq, off]
      simp [Query.requestAddress, addressOf, Nat.mod_eq_of_lt hr]
    rw [Input.read, dite_eq_left ai]
    change ((flag.eval t (req.eval t (Query.requestAddress k d t.length r i)) *
      yes.bitQuery.eval t ((addr yes).eval t (Query.requestAddress k d t.length r i))) +
      (((smallConstant 1).eval t (Query.requestAddress k d t.length r i) -
        flag.eval t (req.eval t (Query.requestAddress k d t.length r i))) *
        no.bitQuery.eval t ((addr no).eval t (Query.requestAddress k d t.length r i)))).testBit 0 = _
    rw [show Query.requestAddress k d t.length r i = j by
      simp [Query.requestAddress, addressOf, j, Nat.mod_eq_of_lt hr],
      rq, addrEq, addrEq, smallConstant_eval _ _ _ (by decide), flagValue]
    cases select
    · simp only [Bool.toNat_false, Nat.zero_mul, Nat.sub_zero, Nat.one_mul, Nat.zero_add]
      change _ = n.read i
      rw [Input.read, dite_eq_left ni]
      rfl
    · simp only [Bool.toNat_true, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      change _ = y.read i
      rw [Input.read, dite_eq_left yi]
      rfl
  · rw [Input.read, dite_eq_right (by rwa [len]), Input.read, dite_eq_right (by rwa [olen])]

end DepthReduction.Uniform.ShorWideStream
