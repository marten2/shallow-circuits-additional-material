module

public import DepthReduction.Uniform.TerminalMergeSecondFactorEmit

/-! # Enumerate the native second-stage factors from the selected D₂ row

One bounded scan tests each genuine literal position. A repeated wire
can contribute only at its first position, while the support test
retains the parity of all selected repetitions. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalNameFlatten CircuitCode ShorProductCoefficientStream
  ShorProductExtensionPacking

inductive NativeFactorKind where
  | beta | erase | alpha
  deriving DecidableEq

def NativeFactorKind.tag : NativeFactorKind → ℕ
  | .beta => 0
  | .erase => 1
  | .alpha => 2

def NativeFactorKind.literal (kind : NativeFactorKind) (P : PairData) (a : P.Y) : Option (Lit P) :=
  match kind with
  | .beta => some (.beta1 a)
  | .erase => if h : P.side a = .y1 then some (.erase ⟨a,h⟩) else none
  | .alpha => some (.alpha2 a)

def firstRightOccurrence (P : PairData) (m : P.T2) (p : Fin (P.k2 m)) : Prop :=
  ∀ q : Fin (P.k2 m), q.val < p.val → P.wire2 m q ≠ P.wire2 m p

instance (P : PairData) (m : P.T2) (p : Fin (P.k2 m)) :
    Decidable (firstRightOccurrence P m p) := by
  unfold firstRightOccurrence
  infer_instance

noncomputable def nativeFactorAt (kind : NativeFactorKind) (P : PairData) (m : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 m)) (p : Fin (P.k2 m)) : Option (Lit P) :=
  if firstRightOccurrence P m p then
    (kind.literal P (P.wire2 m p)).filter (fun f => decide (f ∈ P.hPrime m S))
  else none

private def earlierMatch (degree : ℕ) (pair mono slot : Query) (j : ℕ) : Query :=
  andQuery (lessQuery (smallQuery j) slot)
    (eqQuery (secondMergeLiteralQuery degree pair mono (smallQuery j))
      (secondMergeLiteralQuery degree pair mono slot))

@[no_expose] def firstRightOccurrenceQuery (bound degree : ℕ) (pair mono slot : Query) : Query :=
  eqQuery (sumQueries (earlierMatch degree pair mono slot) bound) (smallQuery 0)

theorem firstRightOccurrenceQuery_eval (bound degree : ℕ) (pair mono slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (p : Fin ((pairData c J).k2 m))
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val) (pVal : slot.eval t i = p.val) :
    (firstRightOccurrenceQuery bound degree pair mono slot).eval t i =
      (decide (firstRightOccurrence (pairData c J) m p)).toNat := by
  have selected := secondMergeLiteralQuery_source degree pair mono slot c name cuts hd hro J m p
    t i raw room jVal mVal pVal
  have zero (j : ℕ) :
      (earlierMatch degree pair mono slot j).eval t i = 0 ↔
        ∀ q : Fin ((pairData c J).k2 m), q.val = j → q.val < p.val →
          (pairData c J).wire2 m q ≠ (pairData c J).wire2 m p := by
    by_cases before : j < p.val
    · let q : Fin ((pairData c J).k2 m) := ⟨j,before.trans p.isLt⟩
      have word := secondMergeLiteralQuery_source degree pair mono (smallQuery j) c name cuts hd hro
        J m q t i raw room jVal mVal (smallQuery_eval _ _ _)
      change (lessQuery (smallQuery j) slot).eval t i *
        (eqQuery (secondMergeLiteralQuery degree pair mono (smallQuery j))
          (secondMergeLiteralQuery degree pair mono slot)).eval t i = 0 ↔ _
      simp only [lessQuery_eval,eqQuery_eval,smallQuery_eval,pVal,before,decide_true,Bool.toNat_true,
        Nat.one_mul,word,selected,inj.eq_iff,Bool.toNat_eq_zero,decide_eq_false_iff_not]
      constructor
      · intro no k hk _
        have same : k = q := Fin.ext hk
        subst k
        exact fun eq => no (congrArg (fun w : ActiveY c J => w.val.val) eq)
      · intro no eq
        exact no q rfl before (Subtype.ext (Subtype.ext eq))
    · change (lessQuery (smallQuery j) slot).eval t i * _ = 0 ↔ _
      rw [lessQuery_eval,smallQuery_eval,pVal, decide_eq_false before,Bool.toNat_false,Nat.zero_mul]
      exact ⟨fun _ q eq lt => (before (eq ▸ lt)).elim,fun _ => rfl⟩
  have total : (∑ j ∈ Finset.range bound, (earlierMatch degree pair mono slot j).eval t i) = 0 ↔
      firstRightOccurrence (pairData c J) m p := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · intro all q before
      have qb : q.val < bound := q.isLt.trans_le arity
      exact (zero q.val).mp (all q.val (Finset.mem_range.mpr qb)) q rfl before
    · intro yes j _
      exact (zero j).mpr (fun q _ before => yes q before)
  simp only [firstRightOccurrenceQuery,eqQuery_eval,sumQueries_eval,smallQuery_eval,total]

def nativeChoicePresent (kind : NativeFactorKind) (bound degree : ℕ)
    (pair mono subset wire : Query) : Query :=
  match kind with
  | .beta => betaFactorPresent bound degree pair mono subset wire
  | .erase => andQuery (secondSideQuery false pair wire) (eraseFactorPresent bound degree pair mono subset wire)
  | .alpha => alphaFactorPresent bound degree pair mono subset wire

private theorem nativeChoicePresent_eval (kind : NativeFactorKind) (bound degree : ℕ)
    (pair mono subset wire : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : ActiveY c J) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (sVal : subset.eval t i = subsetName S) (aVal : wire.eval t i = name a.val.val) :
    (nativeChoicePresent kind bound degree pair mono subset wire).eval t i =
      ((kind.literal (pairData c J) a).filter (fun f => decide (f ∈ (pairData c J).hPrime m S))).isSome.toNat := by
  cases kind with
  | beta =>
    rw [nativeChoicePresent,betaFactorPresent_eval bound degree pair mono subset wire c name inj cuts table hd hro
      J m S a t i raw room arity jVal mVal sVal aVal]
    simp [NativeFactorKind.literal]
  | alpha =>
    rw [nativeChoicePresent,alphaFactorPresent_eval bound degree pair mono subset wire c name inj cuts table hd hro
      J m S a t i raw room arity jVal mVal sVal aVal]
    simp [NativeFactorKind.literal]
  | erase =>
    have side := secondSideQuery_eval false c name cuts table J a pair wire i t raw jVal aVal
    change (secondSideQuery false pair wire).eval t i =
      (decide ((pairData c J).side a = .y1)).toNat at side
    by_cases yes : (pairData c J).side a = .y1
    · have e := eraseFactorPresent_eval bound degree pair mono subset wire c name inj cuts table hd hro
        J m S ⟨a,yes⟩ t i raw room arity jVal mVal sVal aVal
      rw [nativeChoicePresent,andQuery_eval side e,decide_eq_true yes]
      have same : ySide c J a = .y1 := yes
      simp [NativeFactorKind.literal,same]
    · rw [nativeChoicePresent]
      change (secondSideQuery false pair wire).eval t i * _ = _
      rw [side,decide_eq_false yes,Bool.toNat_false,Nat.zero_mul]
      have same : ySide c J a ≠ .y1 := yes
      simp [NativeFactorKind.literal,same]

def nativeFactorFlag (kind : NativeFactorKind) (bound degree : ℕ)
    (pair mono subset slot : Query) : Query :=
  andQuery (firstRightOccurrenceQuery bound degree pair mono slot)
    (nativeChoicePresent kind bound degree pair mono subset (secondMergeLiteralQuery degree pair mono slot))

theorem nativeFactorFlag_eval (kind : NativeFactorKind) (bound degree : ℕ)
    (pair mono subset slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (p : Fin ((pairData c J).k2 m))
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (sVal : subset.eval t i = subsetName S) (pVal : slot.eval t i = p.val) :
    (nativeFactorFlag kind bound degree pair mono subset slot).eval t i =
      (nativeFactorAt kind (pairData c J) m S p).isSome.toNat := by
  have first := firstRightOccurrenceQuery_eval bound degree pair mono slot c name inj cuts hd hro
    J m p t i raw room arity jVal mVal pVal
  have wire := secondMergeLiteralQuery_source degree pair mono slot c name cuts hd hro
    J m p t i raw room jVal mVal pVal
  have chosen := nativeChoicePresent_eval kind bound degree pair mono subset _ c name inj cuts table hd hro
    J m S ((pairData c J).wire2 m p) t i raw room arity jVal mVal sVal wire
  rw [nativeFactorFlag,andQuery_eval first chosen]
  by_cases h : firstRightOccurrence (pairData c J) m p <;> simp [nativeFactorAt,h]

theorem nativeFactorAt_eq_some_iff (kind : NativeFactorKind) (P : PairData)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (p : Fin (P.k2 m)) (f : Lit P) :
    nativeFactorAt kind P m S p = some f ↔
      firstRightOccurrence P m p ∧ kind.literal P (P.wire2 m p) = some f ∧ f ∈ P.hPrime m S := by
  unfold nativeFactorAt
  by_cases first : firstRightOccurrence P m p
  · rw [if_pos first]
    cases q : kind.literal P (P.wire2 m p) with
    | none => simp
    | some x =>
      by_cases used : x ∈ P.hPrime m S
      · simp only [Option.filter_some,used,decide_true,ite_true,Option.some.injEq,first,true_and]
        exact ⟨fun h => ⟨h,h ▸ used⟩,And.left⟩
      · simp only [Option.filter_some,used,decide_false,ite_false,reduceCtorEq,Option.some.injEq,first,true_and]
        exact ⟨False.elim,fun ⟨h,u⟩ => used (h.symm ▸ u)⟩
  · simp [first]

theorem nativeFactorCode_eval (kind : NativeFactorKind) {P : PairData} (wire : P.Y → ℕ)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (p : Fin (P.k2 m)) (f : Lit P)
    (emits : nativeFactorAt kind P m S p = some f)
    (q : Query) (t : Input) (i : ℕ) (code : q.eval t i = wire (P.wire2 m p)) :
    (nativeFactorNameQuery kind.tag q).eval t i = factorName wire f := by
  classical
  have pres : kind.literal P (P.wire2 m p) = some f :=
    ((nativeFactorAt_eq_some_iff kind P m S p f).mp emits).2.1
  cases kind with
  | beta =>
    have eq : Lit.beta1 (P.wire2 m p) = f := by simpa [NativeFactorKind.literal,Option.some.injEq] using pres
    subst f
    exact betaFactorNameQuery_eval wire _ _ _ _ code
  | alpha =>
    have eq : Lit.alpha2 (P.wire2 m p) = f := by simpa [NativeFactorKind.literal,Option.some.injEq] using pres
    subst f
    exact alphaFactorNameQuery_eval wire _ _ _ _ code
  | erase =>
    by_cases yes : P.side (P.wire2 m p) = .y1
    · have eq : Lit.erase ⟨P.wire2 m p,yes⟩ = f := by
        simpa [NativeFactorKind.literal,yes,Option.some.injEq] using pres
      subst f
      exact eraseFactorNameQuery_eval wire _ _ _ _ code
    · simp [NativeFactorKind.literal,yes] at pres

noncomputable def nativeFactors (kind : NativeFactorKind) (P : PairData) (m : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 m)) : List (Lit P) :=
  (List.finRange (P.k2 m)).filterMap (nativeFactorAt kind P m S)

/-- Per-tag factor descriptors in first-occurrence order on the D₂
row. The fixed scan visits each actual literal of that row. -/
@[no_expose] def nativeFactorStream (degree bound : ℕ) (kind : NativeFactorKind)
    (pair mono subset : Query) : Transducer :=
  let count := secondArityQuery degree pair mono
  let request := packedRequest degree count.outputDegree
  let slot := packedOffset degree count.outputDegree
  let j := Query.reindex pair request
  let m := Query.reindex mono request
  let s := Query.reindex subset request
  let k := degree+count.outputDegree
  let name := nativeFactorNameQuery kind.tag (secondMergeLiteralQuery k j m slot)
  let flag := nativeFactorFlag kind bound k j m s slot
  let stride := packAddress name.outputDegree (smallQuery 1) (smallQuery 0)
  maskedUnaryBank degree count stride flag name

theorem nativeFactorStream_output (degree bound : ℕ) (kind : NativeFactorKind)
    (pair mono subset : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m₀ : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m₀))
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (arity : (pairData c J).k2 m₀ ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m₀.val.val) (sVal : subset.eval t r = subsetName S) :
    let wire := fun w : ActiveY c J => name w.val.val
    indexedOutput degree (nativeFactorStream degree bound kind pair mono subset) t r =
      Input.ofList ((nativeFactors kind (pairData c J) m₀ S).flatMap (putNat ∘ factorName wire)) := by
  let P := pairData c J
  let wire : P.Y → ℕ := fun w => name (show ActiveY c J from w).val.val
  let n := P.k2 m₀
  let count := secondArityQuery degree pair mono
  let d := count.outputDegree
  let request := packedRequest degree d
  let slot := packedOffset degree d
  let j := Query.reindex pair request
  let m := Query.reindex mono request
  let s := Query.reindex subset request
  let k := degree+d
  let field := nativeFactorNameQuery kind.tag (secondMergeLiteralQuery k j m slot)
  let flag := nativeFactorFlag kind bound k j m s slot
  let stride := packAddress field.outputDegree (smallQuery 1) (smallQuery 0)
  have bLen : count.eval t r = n := secondArityQuery_source degree pair mono c name cuts hd hro J m₀ t r
    raw room jVal mVal
  have widthAt (i : ℕ) : stride.eval t i = (t.length+2)^field.outputDegree := by
    rw [show stride = packAddress field.outputDegree (smallQuery 1) (smallQuery 0) from rfl,
      packAddress_eval,smallQuery_eval,smallQuery_eval,addressOf,Nat.one_mul,Nat.add_zero]
  have onSlot (i : ℕ) (hi : i < n) :
      let p : Fin n := ⟨i,hi⟩
      let address := addressOf t d r i
      flag.eval t address = (nativeFactorAt kind P m₀ S p).isSome.toNat ∧
      ∀ f, nativeFactorAt kind P m₀ S p = some f → field.eval t address = factorName wire f := by
    intro p address
    have inSlot : i < (t.length+2)^d := hi.trans (bLen ▸ count.eval_lt t r)
    obtain ⟨rq,off⟩ := packedSplit_eval degree d t r i room inSlot
    have requestFit : address < (t.length+2)^k := by
      have fits := Query.requestAddress_lt (degree := degree) (request := r) inSlot
      simpa [address,Query.requestAddress,addressOf,Nat.mod_eq_of_lt room] using fits
    have atJ : j.eval t address = J.val := by change pair.eval t (request.eval t address) = _; rw [rq,jVal]
    have atM : m.eval t address = m₀.val.val := by change mono.eval t (request.eval t address) = _; rw [rq,mVal]
    have atS : s.eval t address = subsetName S := by change subset.eval t (request.eval t address) = _; rw [rq,sVal]
    refine ⟨nativeFactorFlag_eval kind bound k j m s slot c name inj cuts table hd hro J m₀ S p t address
      raw requestFit arity atJ atM atS off,?_⟩
    intro f present
    have nameAt := secondMergeLiteralQuery_source k j m slot c name cuts hd hro J m₀ p t address
      raw requestFit atJ atM off
    exact nativeFactorCode_eval kind wire m₀ S p f present _ _ _ nameAt
  change indexedOutput degree (maskedUnaryBank degree count stride flag field) t r = _
  rw [maskedUnaryBank_output _ _ _ _ _ _ _ room (by rw [widthAt]; positivity)]
  · rw [bLen]
    let rawRow := fun i => if 0 < flag.eval t (addressOf t d r i)
      then putNat (field.eval t (addressOf t d r i)) else []
    let modelRow := fun p : Fin n => ((nativeFactorAt kind P m₀ S p).map (putNat ∘ factorName wire)).getD []
    change Input.ofList ((List.range n).flatMap rawRow) =
      Input.ofList ((nativeFactors kind P m₀ S).flatMap (putNat ∘ factorName wire))
    have rows : (List.range n).map rawRow = (List.finRange n).map modelRow := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hn : i < n := by simpa only [List.length_map,List.length_range] using hi
      simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
      obtain ⟨fg,values⟩ := onSlot i hn
      change (if 0 < flag.eval t (addressOf t d r i) then putNat (field.eval t (addressOf t d r i)) else []) =
        ((nativeFactorAt kind P m₀ S ⟨i,hn⟩).map (putNat ∘ factorName wire)).getD []
      rw [fg]
      cases eq : nativeFactorAt kind P m₀ S ⟨i,hn⟩ with
      | none => simp
      | some f => simp [values f eq]
    apply congrArg Input.ofList
    change ((List.range n).map rawRow).flatten = _
    rw [rows]
    have flattened (slots : List (Fin n)) :
        (slots.map modelRow).flatten =
          (slots.filterMap (nativeFactorAt kind P m₀ S)).flatMap (putNat ∘ factorName wire) := by
      induction slots with
      | nil => rfl
      | cons p ps ih =>
        cases eq : nativeFactorAt kind P m₀ S p <;> simp [modelRow,eq,ih]
    exact flattened _
  · intro i _ _
    rw [widthAt]
    exact field.eval_lt t _

end DepthReduction.Uniform.TerminalMergeSchedule
