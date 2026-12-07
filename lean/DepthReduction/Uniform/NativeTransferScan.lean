module

public import DepthReduction.Uniform.SerializedNativeGateRows
public import DepthReduction.Uniform.ShorProductCoefficientStream

/-! # Source-indexed fanout target predicates

The query evaluates the target field at each valid ordinal by rereading the
original clock. No transfer table or bounded fanout promise is needed. -/

@[expose] public section

namespace DepthReduction.Uniform.NativeTransferScan

open CircuitCode SerializedScan TerminalSeedSerialize ShorCRTBankRank
  ShorProductExtensionPacking ShorProductCoefficientStream SerializedNativeGateRows

/-- Count satisfying entries of a virtual indexed tape. The tape is read
through the length and bit queries, so it need not be materialized. -/
@[no_expose] def scanCount (degree : ℕ) (len : Query) (test : Query → Query → Query) : Query :=
  .pullbackAt degree countOuter len
    (test (packedRequest degree len.outputDegree) (packedOffset degree len.outputDegree))

/-- The selected records are exactly the records satisfying the source
predicate up to any prefix of this virtual tape. -/
theorem scan_hits (degree : ℕ) (len : Query) (test : Query → Query → Query)
    (t : Input) (r N : ℕ) (ok : r < (t.length+2)^degree) (findLen : len.eval t r = N)
    (P : ℕ → Prop) [DecidablePred P]
    (findBit : ∀ i < N, ∀ b x : Query, ∀ s,
      s < (t.length+2)^(degree+len.outputDegree) →
      b.eval t s = r → x.eval t s = i → (test b x).eval t s = (decide (P i)).toNat) :
    let m := indexedOutput degree
      ⟨len,test (packedRequest degree len.outputDegree) (packedOffset degree len.outputDegree)⟩ t r
    m.length = N ∧ ∀ i < N, m.read i = decide (P i) := by
  let mask := test (packedRequest degree len.outputDegree) (packedOffset degree len.outputDegree)
  let m := indexedOutput degree ⟨len,mask⟩ t r
  have ln : m.length = N := by
    change len.eval t (r % (t.length+2)^degree) = N
    rwa [Nat.mod_eq_of_lt ok]
  refine ⟨ln,fun i hi => ?_⟩
  change m.read i = _
  have cap : i < (t.length+2)^len.outputDegree := hi.trans (findLen ▸ len.eval_lt t r)
  have bit : (i : ℕ) < m.length := ln.symm ▸ hi
  rw [Input.read,dite_eq_left bit]
  change (mask.eval t (Query.requestAddress degree len.outputDegree t.length r i)).testBit 0 = _
  have adr : Query.requestAddress degree len.outputDegree t.length r i = addressOf t len.outputDegree r i := by
    unfold Query.requestAddress
    rw [Nat.mod_eq_of_lt ok]
    rfl
  have split := packedSplit_eval degree len.outputDegree t r i ok cap
  have fit : addressOf t len.outputDegree r i < (t.length+2)^(degree+len.outputDegree) :=
    adr ▸ Query.requestAddress_lt (degree := degree) (request := r) cap
  rw [adr,show mask.eval t (addressOf t len.outputDegree r i) = (decide (P i)).toNat from
    findBit i hi _ _ _ fit split.1 split.2]
  cases decide (P i) <;> rfl

theorem scanCount_eval (degree : ℕ) (len : Query) (test : Query → Query → Query)
    (t : Input) (r N : ℕ) (ok : r < (t.length+2)^degree) (findLen : len.eval t r = N)
    (P : ℕ → Prop) [DecidablePred P]
    (findBit : ∀ i < N, ∀ b x : Query, ∀ s,
      s < (t.length+2)^(degree+len.outputDegree) →
      b.eval t s = r → x.eval t s = i → (test b x).eval t s = (decide (P i)).toNat) :
    (scanCount degree len test).eval t r = ((Finset.range N).filter P).card := by
  let m := indexedOutput degree
    ⟨len,test (packedRequest degree len.outputDegree) (packedOffset degree len.outputDegree)⟩ t r
  obtain ⟨ln,matchBit⟩ := scan_hits _ _ _ _ _ _ ok findLen P findBit
  change ∀ i < N, m.read i = decide (P i) at matchBit
  change countOuter.eval m 0 = _
  rw [countOuter_eval,hits,ln]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  exact and_congr_right (fun hi => by rw [matchBit i hi]; simp)

/-- Ordinal of the first matching gate in the raw native clock. -/
@[no_expose] def scanFirst (degree : ℕ) (len : Query) (test : Query → Query → Query) : Query :=
  .pullbackAt degree (selectOuter.reindex (smallQuery 0)) len
    (test (packedRequest degree len.outputDegree) (packedOffset degree len.outputDegree))

theorem scanFirst_eval (degree : ℕ) (len : Query) (test : Query → Query → Query)
    (t : Input) (r N : ℕ) (ok : r < (t.length+2)^degree) (findLen : len.eval t r = N)
    (P : ℕ → Prop) [DecidablePred P]
    (findBit : ∀ i < N, ∀ b x : Query, ∀ s,
      s < (t.length+2)^(degree+len.outputDegree) →
      b.eval t s = r → x.eval t s = i → (test b x).eval t s = (decide (P i)).toNat)
    (j : Fin N) (hit : P j.val) (first : ∀ i < j.val, ¬ P i) :
    (scanFirst degree len test).eval t r = j.val := by
  let m := indexedOutput degree
    ⟨len,test (packedRequest degree len.outputDegree) (packedOffset degree len.outputDegree)⟩ t r
  obtain ⟨ln,matchBit⟩ := scan_hits _ _ _ _ _ _ ok findLen P findBit
  change ∀ i < N, m.read i = decide (P i) at matchBit
  have noEarlier : hits m j.val = 0 := by
    unfold hits
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    simpa [matchBit i (hi.1.trans j.isLt),first i hi.1] using hi.2
  have see := selectOuter_eval m j.val (ln.symm ▸ j.isLt) (by simp [matchBit _ j.isLt,hit])
  change selectOuter.eval m ((smallQuery 0).eval m 0) = _
  rwa [smallQuery_eval,← noEarlier]

@[no_expose] def scanAny (degree : ℕ) (len : Query) (test : Query → Query → Query) : Query :=
  lessQuery (smallQuery 0) (scanCount degree len test)

theorem scanAny_eval (degree : ℕ) (len : Query) (test : Query → Query → Query)
    (t : Input) (r N : ℕ) (ok : r < (t.length+2)^degree) (findLen : len.eval t r = N)
    (P : ℕ → Prop) [DecidablePred P]
    (findBit : ∀ i < N, ∀ b x : Query, ∀ s,
      s < (t.length+2)^(degree+len.outputDegree) →
      b.eval t s = r → x.eval t s = i → (test b x).eval t s = (decide (P i)).toNat) :
    (scanAny degree len test).eval t r = (decide (∃ i < N, P i)).toNat := by
  rw [scanAny,lessQuery_eval,smallQuery_eval,scanCount_eval _ _ _ _ _ _ ok findLen P findBit]
  have equivalent : 0 < ((Finset.range N).filter P).card ↔ ∃ i < N, P i := by
    rw [Finset.card_pos]
    simp [Finset.Nonempty]
  simp [equivalent]

/-- Readdress a source record query at a clock and its gate ordinal. -/
@[no_expose] def gateAt (field : Fin 8) (clock slot : Query) : Query :=
  .reindex (gateQuery field) (clockWireAddress clock slot)

theorem gateAt_eval (c : CircuitCode) (j : Fin c.clocks.length)
    (k : Fin c.clocks[j.val].length) (clock slot : Query) (r : ℕ)
    (hj : clock.eval (Input.ofList c.bits) r = j.val)
    (hk : slot.eval (Input.ofList c.bits) r = k.val) :
    (gateAt 1 clock slot).eval (Input.ofList c.bits) r = opcode c.clocks[j.val][k.val] ∧
      (gateAt 2 clock slot).eval (Input.ofList c.bits) r = primary c.clocks[j.val][k.val] := by
  simp only [gateAt,Query.eval,clockWireAddress_eval,hj,hk]
  exact gateQuery_eval c j k

/-- Count supplied native gates at a clock. -/
@[no_expose] def gateCountAt (clock : Query) : Query :=
  .reindex gateCountQuery (clockWireAddress clock (smallQuery 0))

theorem gateCountAt_eval (c : CircuitCode) (j : Fin c.clocks.length) (clock : Query) (r : ℕ)
    (hj : clock.eval (Input.ofList c.bits) r = j.val) :
    (gateCountAt clock).eval (Input.ofList c.bits) r = c.clocks[j.val].length := by
  simp only [gateCountAt,Query.eval,clockWireAddress_eval,hj,smallQuery_eval]
  exact gateCountQuery_eval c j

/-- True if the named wire occurs in a fanout's target fields. -/
@[no_expose] def fanoutTargets (degree : ℕ) (clock slot wire : Query) : Query :=
  scanAny degree (extraFieldQuery clock slot (smallQuery 0)) fun req at_ =>
    eqQuery (extraFieldQuery (.reindex clock req) (.reindex slot req)
      (.arithAt .add at_ (smallQuery 1))) (.reindex wire req)

theorem fanoutTargets_eval (degree : ℕ) (c : CircuitCode) (j : Fin c.clocks.length)
    (k : Fin c.clocks[j.val].length) (clock slot wire : Query) (r control w : ℕ) (xs : List ℕ)
    (ok : r < (c.bits.length+2)^degree)
    (shape : c.clocks[j.val][k.val] = .fanout control xs)
    (hj : clock.eval (Input.ofList c.bits) r = j.val)
    (hk : slot.eval (Input.ofList c.bits) r = k.val)
    (hw : wire.eval (Input.ofList c.bits) r = w) :
    (fanoutTargets degree clock slot wire).eval (Input.ofList c.bits) r = (decide (w ∈ xs)).toNat := by
  let t := Input.ofList c.bits
  let d := extraFieldQuery clock slot (smallQuery 0)
  have d0 : 0 < (extraFields c.clocks[j.val][k.val]).length := by simp [shape,extraFields]
  have len : d.eval t r = xs.length := by
    have e := extraFieldQuery_eval j k ⟨0,d0⟩ clock slot (smallQuery 0) r hj hk (smallQuery_eval ..)
    simpa [d,shape,extraFields] using e
  let P (i : ℕ) : Prop := xs[i]? = some w
  let bit (req at_ : Query) := eqQuery (extraFieldQuery (.reindex clock req) (.reindex slot req)
    (.arithAt .add at_ (smallQuery 1))) (.reindex wire req)
  have found := scanAny_eval degree d bit t r xs.length ok len P
  have each (i : ℕ) (hi : i < xs.length) (req addr : Query) (s : ℕ)
      (_fit : s < (t.length+2)^(degree+d.outputDegree))
      (hr : req.eval t s = r) (ha : addr.eval t s = i) :
      (bit req addr).eval t s = (decide (P i)).toNat := by
    have inside : i+1 < (extraFields c.clocks[j.val][k.val]).length := by
      simpa only [shape,extraFields,List.length_cons,Nat.add_lt_add_iff_right] using hi
    have e := extraFieldQuery_eval j k ⟨i+1,inside⟩ (.reindex clock req) (.reindex slot req)
      (.arithAt .add addr (smallQuery 1)) s
      (by change clock.eval t (req.eval t s) = j.val; rwa [hr])
      (by change slot.eval t (req.eval t s) = k.val; rwa [hr])
      (by change addr.eval t s + (smallQuery 1).eval t s = i+1; rw [ha,smallQuery_eval])
    simp only [shape,extraFields,List.getElem_cons_succ] at e
    dsimp only [bit]
    rw [eqQuery_eval,e]
    change (decide (xs[i] = wire.eval t (req.eval t s))).toNat = _
    change wire.eval t r = w at hw
    simp [P,hr,hw,hi]
  have ex : (∃ i < xs.length, P i) ↔ w ∈ xs := by
    constructor
    · rintro ⟨i,hi,e⟩
      exact List.mem_iff_getElem.mpr ⟨i,hi,by simpa [P,hi] using e⟩
    · intro wmem
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp wmem
      exact ⟨i,hi,by simp [P,hi,e]⟩
  change (scanAny degree d bit).eval t r = _
  rw [found each]
  simp [ex]

end DepthReduction.Uniform.NativeTransferScan
