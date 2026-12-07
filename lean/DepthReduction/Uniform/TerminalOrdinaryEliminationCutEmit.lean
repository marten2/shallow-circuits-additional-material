module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationCutCopies

/-! # Emit the private portion of a cut

The output list retains exactly the marked predecessor coordinates.
Its unary count and its field payload are recomputed from the same
addressed mask, with neither part stored in work space.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode Manuscript TerminalSourceOrdinaryFrame TerminalNameFlatten TerminalSerializedChain TerminalSeedSerialize
  ShorCRTBankRank ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

def emittedRowsCount (k : ℕ) (length mask : Query) : Query :=
  .pullbackAt k countOuter length mask

def emittedRowsNames (k : ℕ) (length mask value : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (emittedRowsCount k length mask))
    (maskedUnaryBank k length (packAddress value.outputDegree (smallQuery 1) (smallQuery 0)) mask value)

theorem emittedRowsNames_output (k : ℕ) (length mask value : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k)
    (flags : ∀ j < length.eval t r, mask.eval t (addressOf t length.outputDegree r j) ≤ 1) :
    let v := indexedOutput k ⟨length,mask⟩ t r
    indexedOutput k (emittedRowsNames k length mask value) t r =
      Input.ofList (putTerm ((selected v v.length).map fun j =>
        value.eval t (addressOf t length.outputDegree r j))) := by
  let d := length.outputDegree
  let v := indexedOutput k ⟨length,mask⟩ t r
  let fields := fun j => value.eval t (addressOf t d r j)
  let step := packAddress value.outputDegree (smallQuery 1) (smallQuery 0)
  have len : v.length = length.eval t r := by
    change length.eval t (r%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt room]
  have count : (emittedRowsCount k length mask).eval t r = (selected v v.length).length := by
    change countOuter.eval v 0 = _
    unfold selected
    rw [countOuter_eval,hits,← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
      List.toFinset_filter,List.toFinset_range]
  have stride : step.eval t r = (t.length+2)^value.outputDegree := by
    simp [step,packAddress_eval,addressOf]
  have selectedBit (j : ℕ) (hi : j < v.length) :
      v.read j = decide (0 < mask.eval t (addressOf t d r j)) := by
    rw [Input.read,dite_eq_left hi]
    have reindex : Query.requestAddress k d t.length r j = addressOf t d r j := by
      simp [addressOf,Query.requestAddress,Nat.mod_eq_of_lt room]
    change (mask.eval t (Query.requestAddress k d t.length r j)).testBit 0 = _
    rw [reindex]
    have flag : mask.eval t (addressOf t d r j) ≤ 1 := flags j (len ▸ hi)
    have e : mask.eval t (addressOf t d r j) = 0 ∨ mask.eval t (addressOf t d r j) = 1 := by omega
    rcases e with e|e <;> simp [e]
  change indexedOutput k (emittedRowsNames k length mask value) t r =
    Input.ofList (putTerm ((selected v v.length).map fields))
  rw [emittedRowsNames,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    count,maskedUnaryBank_output k length step mask value t r room
      (by rw [stride]; exact Nat.pow_pos (by omega))
      (fun j _ _ => by rw [stride]; exact value.eval_lt _ _),Input.append_ofList]
  simp only [putTerm,putList,List.length_map,List.flatMap_map]
  apply congrArg (fun xs => Input.ofList (putNat (selected v v.length).length ++ xs))
  change (List.range (length.eval t r)).flatMap (fun j =>
    if 0 < mask.eval t (addressOf t d r j) then putNat (fields j) else []) =
    (selected v v.length).flatMap (putNat ∘ fields)
  rw [← len]
  unfold selected
  have slot (j : ℕ) (hj : j ∈ List.range v.length) :
      (if 0 < mask.eval t (addressOf t d r j) then putNat (fields j) else []) =
      if v.read j then putNat (fields j) else [] := by
    rw [selectedBit j (List.mem_range.mp hj)]
    by_cases h : 0 < mask.eval t (addressOf t d r j) <;> simp [h]
  rw [List.flatMap_congr slot]
  induction List.range v.length with
  | nil => rfl
  | cons j js ih =>
    cases flag : v.read j <;> simp [flag,ih]

def ordinaryPrivateCutTape (k : ℕ) : Transducer :=
  emittedRowsNames k (copySlots k) (cutCopyField k true) (cutCopyField k false)

def emittedPrivateNames (k : ℕ) (t : Input) (b : ℕ) : List ℕ :=
  let v := indexedOutput k ⟨copySlots k,cutCopyField k true⟩ t b
  (selected v v.length).map
    (fun j => (cutCopyField k false).eval t (addressOf t (copySlots k).outputDegree b j))

theorem ordinaryPrivateCutTape_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k : ℕ) (b : Fin ((tapeRelayBanks p).length+1))
    (fit : b.val < ((encode p).bits.length+2)^k) :
    let t := Input.ofList (encode p).bits
    indexedOutput k (ordinaryPrivateCutTape k) t b.val =
      Input.ofList (putTerm (emittedPrivateNames k t b.val)) := by
  apply emittedRowsNames_output _ _ _ _ _ _ fit
  intro j hj
  have h := (cutCopyField_eval p ordinary k b fit j hj).1
  rw [h]
  split
  · exact Bool.toNat_le _
  · omega

end DepthReduction.Uniform.TerminalOrdinaryElimination
