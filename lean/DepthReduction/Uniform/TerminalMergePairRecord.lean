module

public import DepthReduction.Uniform.TerminalMergeMembership

/-! # Fixed pair-wire records for the merge pass

A record packs pair membership, ownership, incoming-frame activation,
and outgoing route. Each bit is recomputed from the queried neighboring
banks and cuts. No occurrence table is supplied.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeRecords

open CircuitCode SerializedScan TerminalNameFlatten TerminalSerializedChain

def numeral (n : ℕ) : Query := .counter ⟨0,n,.set 0 (.const n)⟩

theorem numeral_eval (n : ℕ) (input : Input) (pos : ℕ) : (numeral n).eval input pos = n := by
  have lower : 2^n ≤ (input.length+2)^(n+1) :=
    (Nat.pow_le_pow_left (by omega : 2 ≤ input.length+2) n).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  change n % (input.length+2)^(n+1) = _
  exact Nat.mod_eq_of_lt (Nat.lt_two_pow_self.trans_le lower)

theorem mergePosition_bound (input : Input) (index name : ℕ)
    (idx : index ≤ 2*input.length+2) (wire : name < input.length+1) :
    mergePosition input index name < (input.length+2)^4 := by
  let n := input.length
  have init : mergePosition input index name < (index+1)*(n+1) := by
    change index*(n+1)+name < _
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_lt_add_left wire _
  have large : (index+1)*(n+1) ≤ (2*(n+2))*(n+2) :=
    Nat.mul_le_mul (by dsimp only [n]; omega) (by omega)
  have total : (2*(n+2))*(n+2) ≤ (n+2)^3 := by
    calc
      (2*(n+2))*(n+2) = (n+2)^2*2 := by rw [Nat.pow_two]; ac_rfl
      _ ≤ (n+2)^2*(n+2) := Nat.mul_le_mul_left _ (by omega)
      _ = (n+2)^3 := (Nat.pow_succ _ _).symm
  exact init.trans_le (large.trans (total.trans (Nat.pow_le_pow_right (by omega) (by decide))))

def positionValue : Query := .counter ⟨0,3,.set 0 .position⟩
def strideValue : Query := .counter ⟨0,3,.set 0 (.arith .add .length (.const 1))⟩

theorem strideValue_eval (input : Input) (pos : ℕ) : strideValue.eval input pos = input.length+1 := by
  let cap := (input.length+2)^4
  have large : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (4:ℕ))
  change ((input.length%cap+1%cap)%cap) = _
  rw [Nat.mod_eq_of_lt (show input.length < cap by omega),
    Nat.mod_eq_of_lt (show 1 < cap by omega),Nat.mod_eq_of_lt (show input.length+1 < cap by omega)]

def pairIndexValue : Query := .arithAt .div positionValue strideValue
def pairNameValue : Query := .arithAt .mod positionValue strideValue

theorem pairKey_eval (input : Input) (j name : ℕ) (idx : j ≤ input.length)
    (wire : name < input.length+1) :
    pairIndexValue.eval input (mergePosition input j name) = j ∧
      pairNameValue.eval input (mergePosition input j name) = name := by
  have p : positionValue.eval input (mergePosition input j name) = mergePosition input j name :=
    Nat.mod_eq_of_lt (mergePosition_bound input j name (by omega) wire)
  constructor
  · change positionValue.eval input _ / strideValue.eval input _ = _
    rw [p,strideValue_eval]
    dsimp only [mergePosition]
    rw [Nat.mul_comm j, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt wire,Nat.zero_add]
  · change positionValue.eval input _ % strideValue.eval input _ = _
    rw [p,strideValue_eval]
    dsimp only [mergePosition]
    rw [Nat.mul_comm j,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt wire]

def pairRowIndex (previous : Bool) (d : ℕ) (j : ℕ) : ℕ :=
  if previous then 2*j-1 else 2*j+d

def pairRowRequest (previous : Bool) (d : ℕ) : Query :=
  let twice := Query.arithAt .mul (numeral 2) pairIndexValue
  let i := if previous then Query.arithAt .sub twice (numeral 1)
    else .arithAt .add twice (numeral d)
  .arithAt .add (.arithAt .mul i strideValue) pairNameValue

theorem pairRowRequest_eval (input : Input) (previous : Bool) (d j name : ℕ)
    (idx : j ≤ input.length) (nameBound : name < input.length+1) :
    (pairRowRequest previous d).eval input (mergePosition input j name) =
      mergePosition input (pairRowIndex previous d j) name := by
  obtain ⟨i,k⟩ := pairKey_eval input j name idx nameBound
  cases previous <;> simp only [pairRowRequest,Query.eval,Arith.eval,i,k,numeral_eval,strideValue_eval,
    pairRowIndex,Bool.false_eq_true,ite_false,ite_true] <;> rfl

def atPairRow (cut previous : Bool) (d : ℕ) : Query :=
  .reindex (if cut then probeCut else probeBank) (pairRowRequest previous d)

theorem atPairRow_eval (cuts : List (List ℕ)) (banks : NamedBanks) (cut previous : Bool)
    (d j name : ℕ) (idx : j ≤ (mergeTape cuts banks).length)
    (wire : name < (mergeTape cuts banks).length+1) (offset : d ≤ 2) :
    (atPairRow cut previous d).eval (mergeTape cuts banks) (mergePosition (mergeTape cuts banks) j name) =
      (if cut then rawCut cuts (pairRowIndex previous d j) name else
        rawUse banks (pairRowIndex previous d j) name).toNat := by
  let input := mergeTape cuts banks
  let i := pairRowIndex previous d j
  have route := pairRowRequest_eval input previous d j name idx wire
  have idx' : j ≤ input.length := idx
  have fit : mergePosition input i name < (input.length+2)^4 := by
    apply mergePosition_bound _ _ _ _ wire
    change i ≤ 2*input.length+2
    dsimp only [i,pairRowIndex]
    split <;> omega
  change (if cut then probeCut else probeBank).eval input
    ((pairRowRequest previous d).eval input (mergePosition input j name)) = _
  rw [route]
  cases cut
  · exact probeBank_eval cuts banks i name wire fit
  · exact probeCut_eval cuts banks i name wire fit

def andQuery (a b : Query) : Query := .arithAt .mul a b
def orQuery (a b : Query) : Query := .arithAt .less (numeral 0) (.arithAt .add a b)
def notQuery (a : Query) : Query := .arithAt .sub (numeral 1) a

theorem andQuery_eval {a b : Query} {input : Input} {pos : ℕ} {x y : Bool}
    (ha : a.eval input pos = x.toNat) (hb : b.eval input pos = y.toNat) :
    (andQuery a b).eval input pos = (x && y).toNat := by
  simp only [andQuery,Query.eval,Arith.eval,ha,hb]
  cases x <;> cases y <;> decide

theorem orQuery_eval {a b : Query} {input : Input} {pos : ℕ} {x y : Bool}
    (ha : a.eval input pos = x.toNat) (hb : b.eval input pos = y.toNat) :
    (orQuery a b).eval input pos = (x || y).toNat := by
  change (if (numeral 0).eval input pos < a.eval input pos+b.eval input pos then 1 else 0) = _
  rw [numeral_eval,ha,hb]
  cases x <;> cases y <;> decide

theorem notQuery_eval {a : Query} {input : Input} {pos : ℕ} {x : Bool}
    (ha : a.eval input pos = x.toNat) : (notQuery a).eval input pos = (!x).toNat := by
  change (numeral 1).eval input pos-a.eval input pos = _
  rw [numeral_eval,ha]
  cases x <;> decide

def inPairQuery : Query :=
  orQuery (orQuery (andQuery (atPairRow true false 0) (atPairRow false false 0))
    (atPairRow true false 1)) (andQuery (atPairRow true false 2) (atPairRow false false 1))

def noninitialQuery : Query := .arithAt .less (numeral 0) pairIndexValue

def twoSidedQuery : Query :=
  andQuery (andQuery (andQuery noninitialQuery (atPairRow true false 0)) (atPairRow false true 0))
    (atPairRow false false 0)

def ownedByQuery : Query :=
  orQuery (orQuery (atPairRow true false 1) (andQuery (atPairRow true false 2) (atPairRow false false 1)))
    (andQuery (atPairRow true false 0) (notQuery (andQuery noninitialQuery (atPairRow false true 0))))

def outgoingRouteQuery : Query :=
  .arithAt .mul (atPairRow false false 1) (.arithAt .add (numeral 1) (atPairRow false false 2))

def rawInPair (cuts : List (List ℕ)) (banks : NamedBanks) (j name : ℕ) : Bool :=
  ((rawCut cuts (2*j) name && rawUse banks (2*j) name) || rawCut cuts (2*j+1) name) ||
    (rawCut cuts (2*j+2) name && rawUse banks (2*j+1) name)

def rawTwoSided (cuts : List (List ℕ)) (banks : NamedBanks) (j name : ℕ) : Bool :=
  decide (j ≠ 0) && rawCut cuts (2*j) name && rawUse banks (2*j-1) name && rawUse banks (2*j) name

def rawOwnedBy (cuts : List (List ℕ)) (banks : NamedBanks) (j name : ℕ) : Bool :=
  (rawCut cuts (2*j+1) name || (rawCut cuts (2*j+2) name && rawUse banks (2*j+1) name)) ||
    (rawCut cuts (2*j) name && !(decide (j ≠ 0) && rawUse banks (2*j-1) name))

-- The three numeric tags encode rightOnly, leftOnly, and both.
def rawRouteCode (banks : NamedBanks) (j name : ℕ) : ℕ :=
  (rawUse banks (2*j+1) name).toNat * (1+(rawUse banks (2*j+2) name).toNat)

theorem pairFieldQueries_eval (cuts : List (List ℕ)) (banks : NamedBanks) (j name : ℕ)
    (idx : j ≤ (mergeTape cuts banks).length) (wire : name < (mergeTape cuts banks).length+1) :
    let input := mergeTape cuts banks
    let pos := mergePosition input j name
    inPairQuery.eval input pos = (rawInPair cuts banks j name).toNat ∧
      twoSidedQuery.eval input pos = (rawTwoSided cuts banks j name).toNat ∧
      ownedByQuery.eval input pos = (rawOwnedBy cuts banks j name).toNat ∧
      outgoingRouteQuery.eval input pos = rawRouteCode banks j name := by
  let input := mergeTape cuts banks
  let pos := mergePosition input j name
  have cut (d : ℕ) (h : d ≤ 2) :
      (atPairRow true false d).eval input pos = (rawCut cuts (2*j+d) name).toNat :=
    atPairRow_eval cuts banks true false d j name idx wire h
  have use (d : ℕ) (h : d ≤ 2) :
      (atPairRow false false d).eval input pos = (rawUse banks (2*j+d) name).toNat :=
    atPairRow_eval cuts banks false false d j name idx wire h
  have prev : (atPairRow false true 0).eval input pos = (rawUse banks (2*j-1) name).toNat :=
    atPairRow_eval cuts banks false true 0 j name idx wire (by decide)
  have active : noninitialQuery.eval input pos = (decide (j ≠ 0)).toNat := by
    change (if (numeral 0).eval input pos < pairIndexValue.eval input pos then 1 else 0) = _
    rw [numeral_eval,(pairKey_eval input j name idx wire).1]
    by_cases z : j = 0
    · simp [z]
    · simp [z,Nat.pos_of_ne_zero z]
  have use₀ : (atPairRow false false 0).eval input pos = (rawUse banks (2*j) name).toNat :=
    by simpa only [Nat.add_zero] using use 0 (by decide)
  have cut₀ : (atPairRow true false 0).eval input pos = (rawCut cuts (2*j) name).toNat :=
    by simpa only [Nat.add_zero] using cut 0 (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · exact orQuery_eval (orQuery_eval (andQuery_eval cut₀ use₀) (cut 1 (by decide)))
      (andQuery_eval (cut 2 (by decide)) (use 1 (by decide)))
  · exact andQuery_eval (andQuery_eval (andQuery_eval active cut₀) prev) use₀
  · exact orQuery_eval (orQuery_eval (cut 1 (by decide)) (andQuery_eval (cut 2 (by decide)) (use 1 (by decide))))
      (andQuery_eval cut₀ (notQuery_eval (andQuery_eval active prev)))
  · change (atPairRow false false 1).eval input pos *
      ((numeral 1).eval input pos+(atPairRow false false 2).eval input pos) = _
    rw [use 1 (by decide),use 2 (by decide),numeral_eval]
    rfl

def scaledQuery (k : ℕ) (q : Query) : Query := .arithAt .mul (numeral k) q

def pairRecordQuery : Query :=
  .arithAt .add inPairQuery (.arithAt .add (scaledQuery 2 twoSidedQuery)
    (.arithAt .add (scaledQuery 4 ownedByQuery) (scaledQuery 8 outgoingRouteQuery)))

def encodePairRecord (inside two owner : Bool) (route : ℕ) : ℕ :=
  inside.toNat + (2*two.toNat + (4*owner.toNat + 8*route))

theorem pairRecordQuery_eval (cuts : List (List ℕ)) (banks : NamedBanks) (j name : ℕ)
    (idx : j ≤ (mergeTape cuts banks).length) (wire : name < (mergeTape cuts banks).length+1) :
    pairRecordQuery.eval (mergeTape cuts banks) (mergePosition (mergeTape cuts banks) j name) =
      encodePairRecord (rawInPair cuts banks j name) (rawTwoSided cuts banks j name)
        (rawOwnedBy cuts banks j name) (rawRouteCode banks j name) := by
  obtain ⟨inside,two,owner,routing⟩ := pairFieldQueries_eval cuts banks j name idx wire
  simp only [pairRecordQuery,scaledQuery,Query.eval,Arith.eval,inside,two,owner,routing,numeral_eval,
    encodePairRecord]

end DepthReduction.Uniform.TerminalMergeRecords
