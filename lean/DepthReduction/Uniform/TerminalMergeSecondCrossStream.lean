module

public import DepthReduction.Uniform.TerminalMergeSecondCrossFactors

/-! # Serialized source-backed pair and edge descriptor streams -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalMergeReceiver
  TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking CircuitCode

def crossFactorCapacity (bound rows : ℕ) : ℕ := rows * 2^bound * (bound+1) * 2^bound

noncomputable def crossFactors (kind : CrossFactorKind) (P : PairData) (m : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 m)) (bound : ℕ) : List (Lit P) :=
  (List.range (crossFactorCapacity bound P.D1.length)).filterMap (crossFactorAt kind P m S bound)

def crossFactorCount (degree bound : ℕ) (pair : Query) : Query :=
  Query.arithAt .mul (Query.arithAt .mul (Query.arithAt .mul
    (bankSizeQuery degree pair) (slotModulus bound)) (smallQuery (bound+1))) (slotModulus bound)

theorem crossFactorCount_eval (degree bound : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (jVal : pair.eval t r = J.val) :
    (crossFactorCount degree bound pair).eval t r = crossFactorCapacity bound (pairData c J).D1.length := by
  simp only [crossFactorCount,Query.eval,Arith.eval,crossFactorCapacity,slotModulus_eval,smallQuery_eval]
  rw [bankSizeQuery_eval degree pair c name cuts hd hro J t r raw room jVal]

/-- Enumerate the packed D₁ row, subset, occurrence, and coordinate array
for one requested D₂ piece, omitting the slots that have no factor. -/
@[no_expose] def crossFactorStream (degree bound : ℕ) (kind : CrossFactorKind)
    (pair mono subset : Query) : Transducer :=
  let count := crossFactorCount degree bound pair
  let request := packedRequest degree count.outputDegree
  let slot := packedOffset degree count.outputDegree
  let j := Query.reindex pair request
  let m := Query.reindex mono request
  let s := Query.reindex subset request
  let k := degree+count.outputDegree
  let name := crossFactorCode kind bound k j slot
  let flag := crossFactorFlag kind bound k j m s slot
  let stride := packAddress name.outputDegree (smallQuery 1) (smallQuery 0)
  maskedUnaryBank degree count stride flag name

theorem crossFactorStream_output (degree bound : ℕ) (kind : CrossFactorKind)
    (pair mono subset : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m₀ : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m₀))
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (arity : (pairData c J).k2 m₀ ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m₀.val.val) (sVal : subset.eval t r = subsetName S) :
    let wire := fun w : ActiveY c J => name w.val.val
    indexedOutput degree (crossFactorStream degree bound kind pair mono subset) t r =
      Input.ofList ((crossFactors kind (pairData c J) m₀ S bound).flatMap (putNat ∘ factorName wire)) := by
  let P := pairData c J
  let wire : P.Y → ℕ := fun w => name (show ActiveY c J from w).val.val
  let n := crossFactorCapacity bound P.D1.length
  let count := crossFactorCount degree bound pair
  let d := count.outputDegree
  let request := packedRequest degree d
  let slot := packedOffset degree d
  let j := Query.reindex pair request
  let m := Query.reindex mono request
  let s := Query.reindex subset request
  let k := degree+d
  let field := crossFactorCode kind bound k j slot
  let flag := crossFactorFlag kind bound k j m s slot
  let stride := packAddress field.outputDegree (smallQuery 1) (smallQuery 0)
  have bLen : count.eval t r = n := crossFactorCount_eval degree bound pair c name cuts hd hro J t r raw room jVal
  have widthAt (i : ℕ) : stride.eval t i = (t.length+2)^field.outputDegree := by
    rw [show stride = packAddress field.outputDegree (smallQuery 1) (smallQuery 0) from rfl,
      packAddress_eval,smallQuery_eval,smallQuery_eval,addressOf,Nat.one_mul,Nat.add_zero]
  have onSlot (i : ℕ) (hi : i < n) :
      let address := addressOf t d r i
      flag.eval t address = (crossFactorAt kind P m₀ S bound i).isSome.toNat ∧
      ∀ f, crossFactorAt kind P m₀ S bound i = some f → field.eval t address = factorName wire f := by
    intro address
    have inSlot : i < (t.length+2)^d := hi.trans (bLen ▸ count.eval_lt t r)
    obtain ⟨rq,off⟩ := packedSplit_eval degree d t r i room inSlot
    have requestFit : address < (t.length+2)^k := by
      have fits := Query.requestAddress_lt (degree := degree) (request := r) inSlot
      simpa [address,Query.requestAddress,addressOf,Nat.mod_eq_of_lt room] using fits
    have atJ : j.eval t address = J.val := by change pair.eval t (request.eval t address) = _; rw [rq,jVal]
    have atM : m.eval t address = m₀.val.val := by change mono.eval t (request.eval t address) = _; rw [rq,mVal]
    have atS : s.eval t address = subsetName S := by change subset.eval t (request.eval t address) = _; rw [rq,sVal]
    exact crossFactorSlot_eval kind bound k j m s slot c name inj cuts table hd hro J m₀ S
      t address i raw requestFit arity atJ atM atS off
  change indexedOutput degree (maskedUnaryBank degree count stride flag field) t r = _
  rw [maskedUnaryBank_output _ _ _ _ _ _ _ room (by rw [widthAt]; positivity)]
  · rw [bLen]
    let rawRow := fun i => if 0 < flag.eval t (addressOf t d r i)
      then putNat (field.eval t (addressOf t d r i)) else []
    let modelRow := fun i => ((crossFactorAt kind P m₀ S bound i).map (putNat ∘ factorName wire)).getD []
    change Input.ofList ((List.range n).flatMap rawRow) =
      Input.ofList ((crossFactors kind P m₀ S bound).flatMap (putNat ∘ factorName wire))
    have rows : (List.range n).map rawRow = (List.range n).map modelRow := by
      apply List.map_congr_left
      intro i hi
      obtain ⟨fg,values⟩ := onSlot i (List.mem_range.mp hi)
      change (if 0 < flag.eval t (addressOf t d r i) then putNat (field.eval t (addressOf t d r i)) else []) =
        ((crossFactorAt kind P m₀ S bound i).map (putNat ∘ factorName wire)).getD []
      rw [fg]
      cases eq : crossFactorAt kind P m₀ S bound i with
      | none => simp
      | some f => simp [values f eq]
    apply congrArg Input.ofList
    change ((List.range n).map rawRow).flatten = _
    rw [rows]
    have flattened (slots : List ℕ) :
        (slots.map modelRow).flatten =
          (slots.filterMap (crossFactorAt kind P m₀ S bound)).flatMap (putNat ∘ factorName wire) := by
      induction slots with
      | nil => rfl
      | cons i is ih =>
        cases eq : crossFactorAt kind P m₀ S bound i <;> simp [modelRow,eq,ih]
    exact flattened _
  · intro i _ _
    rw [widthAt]
    exact field.eval_lt t _

end DepthReduction.Uniform.TerminalMergeSchedule
