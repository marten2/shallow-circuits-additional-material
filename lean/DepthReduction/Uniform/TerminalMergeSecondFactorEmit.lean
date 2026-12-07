module

public import DepthReduction.Uniform.TerminalMergeSecondFactorQuery
public import DepthReduction.Uniform.TerminalIndexedTick

/-! # Emit the descriptor selected by a bounded factor request -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalMergeReceiver TerminalSeedSerialize
  TerminalSerializedChain ShorProductExtensionPacking ShorWideStream CircuitCode

def nativeFactorNameQuery (tag : ℕ) (wire : Query) : Query :=
  pairQuery (smallQuery tag) wire

def pairFactorNameQuery (mono subset endpoint : Query) : Query :=
  pairQuery (smallQuery 3) (pairQuery mono (pairQuery subset endpoint))

def edgeFactorNameQuery (mono subset endpoint partner literal : Query) : Query :=
  pairQuery (smallQuery 4) (pairQuery mono (pairQuery subset (pairQuery endpoint (pairQuery partner literal))))

theorem betaFactorNameQuery_eval {P : PairData} (wire : P.Y → ℕ) (a : P.Y)
    (w : Query) (t : Input) (i : ℕ) (h : w.eval t i = wire a) :
    (nativeFactorNameQuery 0 w).eval t i = factorName wire (Lit.beta1 a) := by
  simp only [nativeFactorNameQuery,pairQuery_eval,smallQuery_eval,h,factorName]

theorem eraseFactorNameQuery_eval {P : PairData} (wire : P.Y → ℕ)
    (a : {a : P.Y // P.side a = .y1}) (w : Query) (t : Input) (i : ℕ) (h : w.eval t i = wire a.val) :
    (nativeFactorNameQuery 1 w).eval t i = factorName wire (Lit.erase a) := by
  simp only [nativeFactorNameQuery,pairQuery_eval,smallQuery_eval,h,factorName]

theorem alphaFactorNameQuery_eval {P : PairData} (wire : P.Y → ℕ) (a : P.Y)
    (w : Query) (t : Input) (i : ℕ) (h : w.eval t i = wire a) :
    (nativeFactorNameQuery 2 w).eval t i = factorName wire (Lit.alpha2 a) := by
  simp only [nativeFactorNameQuery,pairQuery_eval,smallQuery_eval,h,factorName]

theorem pairFactorNameQuery_eval {P : PairData} (wire : P.Y → ℕ)
    (a : P.T1) (T : CatalystSplitting.Subsets (P.k1 a)) (u : ZMod (2^P.k1 a))
    (mono subset endpoint : Query) (t : Input) (i : ℕ)
    (hm : mono.eval t i = a.val.val) (hs : subset.eval t i = subsetName T)
    (hu : endpoint.eval t i = u.val) :
    (pairFactorNameQuery mono subset endpoint).eval t i = factorName wire (Lit.pair a T u) := by
  simp only [pairFactorNameQuery,pairQuery_eval,smallQuery_eval,hm,hs,hu,factorName]

theorem edgeFactorNameQuery_eval {P : PairData} (wire : P.Y → ℕ)
    (a : P.T1) (T : CatalystSplitting.Subsets (P.k1 a)) (u v : ZMod (2^P.k1 a)) (p : Fin (P.k1 a))
    (mono subset endpoint partner literal : Query) (t : Input) (i : ℕ)
    (hm : mono.eval t i = a.val.val) (hs : subset.eval t i = subsetName T)
    (hu : endpoint.eval t i = u.val) (hv : partner.eval t i = v.val) (hp : literal.eval t i = p.val) :
    (edgeFactorNameQuery mono subset endpoint partner literal).eval t i = factorName wire (Lit.edge a T u v p) := by
  simp only [edgeFactorNameQuery,pairQuery_eval,smallQuery_eval,hm,hs,hu,hv,hp,factorName]

/-- Emit a single unary descriptor when the source support test holds.
The output is empty for an absent candidate. -/
def factorEmitter (degree : ℕ) (present descriptor : Query) : Transducer :=
  let full := indexedUnaryValue degree descriptor
  indexedWindow degree full (smallQuery 0) (.arithAt .mul present full.lengthQuery)

theorem factorEmitter_output {P : PairData} (degree : ℕ) (present descriptor : Query)
    (wire : P.Y → ℕ) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (f : Lit P)
    (t : Input) (i : ℕ) (room : i < (t.length+2)^degree)
    (guard : present.eval t i = (decide (f ∈ P.hPrime m S)).toNat)
    (code : descriptor.eval t i = factorName wire f) :
    indexedOutput degree (factorEmitter degree present descriptor) t i =
      Input.ofList (if f ∈ P.hPrime m S then putNat (factorName wire f) else []) := by
  let full := indexedUnaryValue degree descriptor
  let src := indexedOutput degree full t i
  let value := Input.ofList (putNat (factorName wire f))
  have same : src = value := by
    rw [show src = indexedOutput degree (indexedUnaryValue degree descriptor) t i from rfl,
      indexedUnaryValue_output _ _ _ _ room,code]
  have len := congrArg Input.length same
  change full.lengthQuery.eval t (i%(t.length+2)^degree) = value.length at len
  rw [Nat.mod_eq_of_lt room] at len
  rw [factorEmitter,indexedWindow_output _ _ _ _ _ _ room]
  let width := (Query.arithAt .mul present full.lengthQuery).eval t i
  have widthEq : width = (decide (f ∈ P.hPrime m S)).toNat * value.length := by
    change present.eval t i * full.lengthQuery.eval t i = _
    rw [guard,len]
  let out : Input := ⟨width, fun j => src.read ((smallQuery 0).eval t i+j.val)⟩
  change out = _
  by_cases yes : f ∈ P.hPrime m S
  · rw [ite_eq_left yes]
    change out = value
    have hl : out.length = value.length := by simp [out,widthEq,yes]
    apply Input.eq_of_read hl
    intro p
    by_cases hp : p < value.length
    · have inside := hl.symm ▸ hp
      rw [Input.read,dite_eq_left inside]
      change src.read ((smallQuery 0).eval t i+p) = _
      rw [smallQuery_eval,Nat.zero_add,same]
    · have outside := fun h : p < out.length => hp (hl ▸ h)
      simp only [Input.read,dite_eq_right outside,dite_eq_right hp]
  · rw [ite_eq_right yes]
    have hl : out.length = 0 := by simp [out,widthEq,yes]
    apply Input.eq_of_read (show out.length = (Input.ofList []).length from hl)
    intro p
    have outside : ¬ p < out.length := by omega
    simp [Input.read,outside,Input.ofList]

/-- Emit a selected switched factor directly from its source and request
fields, checking the two-bank multiplicity and matching guards. -/
def edgeFactorEmitter (bound degree : ℕ)
    (pair left leftSubset right rightSubset endpoint partner literal : Query) : Transducer :=
  factorEmitter degree
    (edgeFactorPresent bound degree pair left leftSubset right rightSubset endpoint partner literal)
    (edgeFactorNameQuery left leftSubset endpoint partner literal)

theorem edgeFactorEmitter_output (bound degree : ℕ)
    (pair left leftSubset right rightSubset endpoint partner literal : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : (pairData c J).T1) (T : CatalystSplitting.Subsets ((pairData c J).k1 a))
    (u v : ZMod (2^((pairData c J).k1 a))) (p : Fin ((pairData c J).k1 a))
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree)
    (boundRight : (pairData c J).k2 m ≤ bound) (boundLeft : (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t i = J.val) (rVal : right.eval t i = m.val.val)
    (sVal : rightSubset.eval t i = subsetName S) (lVal : left.eval t i = a.val.val)
    (tVal : leftSubset.eval t i = subsetName T) (uVal : endpoint.eval t i = u.val)
    (vVal : partner.eval t i = v.val) (pVal : literal.eval t i = p.val) :
    let wire := fun a : ActiveY c J => name a.val.val
    let f : Lit (pairData c J) := Lit.edge a T u v p
    indexedOutput degree
      (edgeFactorEmitter bound degree pair left leftSubset right rightSubset endpoint partner literal) t i =
      Input.ofList (if f ∈ (pairData c J).hPrime m S then putNat (factorName wire f) else []) := by
  dsimp only
  exact factorEmitter_output degree _ _ (fun w : ActiveY c J => name w.val.val)
    m S (Lit.edge a T u v p) t i room
    (edgeFactorPresent_eval bound degree pair left leftSubset right rightSubset endpoint partner literal
      c name inj cuts table hd hro J m S a T u v p t i raw room boundRight boundLeft jVal rVal sVal lVal
      tVal uVal vVal pVal)
    (edgeFactorNameQuery_eval _ a T u v p _ _ _ _ _ t i lVal tVal uVal vVal pVal)

end DepthReduction.Uniform.TerminalMergeSchedule
