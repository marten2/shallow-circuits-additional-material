module

public import DepthReduction.Uniform.TerminalMergeOuterWidth
public import DepthReduction.Uniform.TerminalMergeGraphEdgeLayout

/-! # A source-derived bounded search domain for graph keys -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain ShorProductCoefficientStream PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def pairCeil : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => Nat.pair (pairCeil n x) (pairCeil n x)

private theorem pairCeil_mono (x : ℕ) {a b : ℕ} (h : a ≤ b) : pairCeil a x ≤ pairCeil b x :=
  Nat.le_induction le_rfl (fun n _ le => le.trans (Nat.left_le_pair (pairCeil n x) (pairCeil n x))) b h

private theorem belowCeilPair (d : ℕ) {m n x : ℕ} (a : m < pairCeil d x) (b : n < pairCeil d x) :
    Nat.pair m n < pairCeil (d+1) x :=
  (Nat.pair_lt_pair_left n a).trans (Nat.pair_lt_pair_right _ b)

private theorem fieldBelowCeil {a x : ℕ} (h : a < x) (d : ℕ) : a < pairCeil d x :=
  h.trans_le (pairCeil_mono x (Nat.zero_le d))

private theorem catalystName_below {k leaf : ℕ} (r : CatalystSplitting.Reg k) (fit : 2^k ≤ leaf) :
    catalystName r < pairCeil 1 leaf :=
  belowCeilPair 0 ((subsetName_lt r.1).trans_le fit) (r.2.val_lt.trans_le fit)

private theorem graphFactorName_below {P : PairData} (word : P.Y → ℕ) (f : Lit P) (leaf : ℕ)
    (tags : 7 < leaf) (names : ∀ a, word a < leaf)
    (terms : ∀ m : P.T1, m.val.val < leaf) (powers : ∀ m : P.T1, 2^P.k1 m ≤ leaf) :
    factorName word f < pairCeil 5 leaf := by
  have tag (a : ℕ) (h : a ≤ 7) (d : ℕ) : a < pairCeil d leaf := fieldBelowCeil (h.trans_lt tags) d
  cases f with
  | beta1 a =>
    exact (belowCeilPair 0 (tag 0 (by decide) 0) (names a)).trans_le (pairCeil_mono leaf (by decide))
  | erase a =>
    exact (belowCeilPair 0 (tag 1 (by decide) 0) (names a.val)).trans_le (pairCeil_mono leaf (by decide))
  | alpha2 a =>
    exact (belowCeilPair 0 (tag 2 (by decide) 0) (names a)).trans_le (pairCeil_mono leaf (by decide))
  | pair m S u =>
    have mlt : m.val.val < pairCeil 0 leaf := terms m
    have slt : subsetName S < pairCeil 0 leaf := (subsetName_lt S).trans_le (powers m)
    have ult : u.val < pairCeil 0 leaf := u.val_lt.trans_le (powers m)
    exact (belowCeilPair 2 (tag 3 (by decide) 2) (belowCeilPair 1 (fieldBelowCeil mlt 1) (belowCeilPair 0 slt ult))).trans_le
      (pairCeil_mono leaf (by decide))
  | edge m S u v p =>
    have mlt : m.val.val < pairCeil 0 leaf := terms m
    have slt : subsetName S < pairCeil 0 leaf := (subsetName_lt S).trans_le (powers m)
    have ult : u.val < pairCeil 0 leaf := u.val_lt.trans_le (powers m)
    have vlt : v.val < pairCeil 0 leaf := v.val_lt.trans_le (powers m)
    have plt : p.val < pairCeil 0 leaf := p.isLt.trans_le ((Nat.lt_two_pow_self (n := P.k1 m)).le.trans (powers m))
    exact belowCeilPair 4 (tag 4 (by decide) 4) (belowCeilPair 3 (fieldBelowCeil mlt 3)
      (belowCeilPair 2 (fieldBelowCeil slt 2) (belowCeilPair 1 (fieldBelowCeil ult 1) (belowCeilPair 0 vlt plt))))

private theorem graphWireName_below {P : PairData} (word : P.Y → ℕ)
    (ρ : P.CatIdx) (v : CatalystSplitting.Reg (P.catArity ρ)) (leaf : ℕ)
    (tags : 7 < leaf) (names : ∀ a, word a < leaf)
    (left : ∀ m : P.T1, m.val.val < leaf) (right : ∀ m : P.T2, m.val.val < leaf)
    (powers : ∀ ρ : P.CatIdx, 2^P.catArity ρ ≤ leaf) :
    factorWireName word (P.catWire ρ v) < pairCeil 10 leaf := by
  have tag (a : ℕ) (h : a ≤ 7) (d : ℕ) : a < pairCeil d leaf := fieldBelowCeil (h.trans_lt tags) d
  rcases ρ with m | m | ⟨m,S,u,f⟩
  · have mlt : m.val.val < pairCeil 0 leaf := left m
    have cat := catalystName_below v (powers (.inl m))
    exact (belowCeilPair 2 (tag 5 (by decide) 2) (belowCeilPair 1 (fieldBelowCeil mlt 1) cat)).trans_le (pairCeil_mono leaf (by decide))
  · have mlt : m.val.val < pairCeil 0 leaf := right m
    have cat := catalystName_below v (powers (.inr (.inl m)))
    exact (belowCeilPair 2 (tag 6 (by decide) 2) (belowCeilPair 1 (fieldBelowCeil mlt 1) cat)).trans_le (pairCeil_mono leaf (by decide))
  · have mlt : m.val.val < pairCeil 0 leaf := right m
    have slt : subsetName S < pairCeil 0 leaf := (subsetName_lt S).trans_le (powers (.inr (.inl m)))
    have ult : u.val.val < pairCeil 0 leaf := u.val.val_lt.trans_le (powers (.inr (.inl m)))
    have lit := graphFactorName_below word ((P.hPrime m S).get f) leaf tags names left (fun i => powers (.inl i))
    have vp : 2^(P.tOf ⟨m,S,u,f⟩+2) ≤ leaf := powers (.inr (.inr ⟨m,S,u,f⟩))
    have cat : catalystName v < pairCeil 1 leaf := catalystName_below v vp
    have data : Nat.pair (factorName word ((P.hPrime m S).get f)) (catalystName v) < pairCeil 6 leaf :=
      belowCeilPair 5 lit (cat.trans_le (pairCeil_mono leaf (by decide)))
    exact belowCeilPair 9 (tag 7 (by decide) 9) (belowCeilPair 8 (fieldBelowCeil mlt 8)
      (belowCeilPair 7 (fieldBelowCeil slt 7) (belowCeilPair 6 (fieldBelowCeil ult 6) data)))

private def pairCeilQuery : ℕ → Query → Query
  | 0, x => x
  | n+1, x => let q := pairCeilQuery n x; pairQuery q q

private theorem pairCeilQuery_eval (h : ℕ) (base : Query) (t : Input) (i : ℕ) :
    (pairCeilQuery h base).eval t i = pairCeil h (base.eval t i) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [pairCeilQuery,pairQuery_eval,ih,pairCeil]

/-- A fixed-depth nesting of arithmetic pairing queries bounds all graph
keys. The raw operand length bounds wire and monomial indices. The fixed
arity bounds every subset, swap coordinate and inner factor field. -/
@[no_expose] def graphKeyLimitQuery (bound : ℕ) : Query :=
  pairCeilQuery 13 (.arithAt .add strideValue (smallQuery (2^(max bound 5) + 8)))

/-- Every actual graph key appears in the source-derived scan domain. -/
theorem graphKeyLimitQuery_covers (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (bounded : DegreeLE c bound)
    (i : ℕ) (p : GraphPort c) :
    graphPortKey (fun a : c.Register => name a.val) p <
      (graphKeyLimitQuery bound).eval (mergeTape cuts (encodedBanks c name)) i := by
  rcases p with ⟨J,ρ,S,e⟩
  let t := mergeTape cuts (encodedBanks c name)
  let P := pairData c J
  let old := fun a : c.Register => name a.val
  let leaf := t.length+1+(2^(max bound 5)+8)
  have leafCover : t.length+1 ≤ leaf := Nat.le_add_right ..
  have tags : 7 < leaf := ((by decide : 7 < 8).trans_le (Nat.le_add_left 8 (2^(max bound 5)))).trans_le (Nat.le_add_left ..)
  have fitsL (m : P.T1) : m.val.val < leaf := by
    have cap : P.D1.length ≤ t.length := allocationBank_fits false c name cuts hd hro J.val
    exact (m.val.isLt.trans_le cap).trans_le ((Nat.le_succ t.length).trans leafCover)
  have fitsR (m : P.T2) : m.val.val < leaf := by
    have cap : P.D2.length ≤ t.length := allocationBank_fits true c name cuts hd hro J.val
    exact (m.val.isLt.trans_le cap).trans_le ((Nat.le_succ t.length).trans leafCover)
  have arity (ρ' : P.CatIdx) : P.catArity ρ' ≤ max bound 5 := by
    rcases ρ' with m | m | x
    · exact (Width.k1_le bounded J.val m).trans (Nat.le_max_left ..)
    · exact (Width.k2_le bounded J.val m).trans (Nat.le_max_left ..)
    · have h := P.tOf_le x
      change P.tOf x+2 ≤ max bound 5
      exact (show P.tOf x+2 ≤ 5 by omega).trans (Nat.le_max_right ..)
  have power (ρ' : P.CatIdx) : 2^P.catArity ρ' ≤ leaf :=
    (Nat.pow_le_pow_right (by decide) (arity ρ')).trans ((Nat.le_add_right _ 8).trans (Nat.le_add_left ..))
  have names (a : P.Y) : old (show ActiveY c J from a).val < leaf := by
    have fit : old (show ActiveY c J from a).val < t.length+1 := encodedName_fits c name cuts a.val
    exact fit.trans_le (Nat.le_add_right ..)
  have pair : J.val < pairCeil 0 leaf := by
    have idx : J.val ≤ t.length := encodedPairIndex_fits c name cuts J
    exact (Nat.lt_succ_of_le idx).trans_le leafCover
  have one : 1 < pairCeil 0 leaf := (by decide : 1 ≤ 7).trans_lt tags
  have control (u : ZMod (2^P.catArity ρ)) :
      factorPositionCode old (.inr (.inl ⟨J,P.catRes ρ (S,u)⟩)) < pairCeil 12 leaf := by
    change Nat.pair 1 (Nat.pair J.val (factorWireName (fun a : P.Y => old a.val) (P.catWire ρ (S,u)))) < _
    exact belowCeilPair 11 (fieldBelowCeil one 11) (belowCeilPair 10 (fieldBelowCeil pair 10)
      (graphWireName_below _ ρ (S,u) leaf tags names fitsL fitsR power))
  change Nat.pair (factorPositionCode old (.inr (.inl ⟨J,P.catRes ρ (S,e.val.1)⟩)))
      (factorPositionCode old (.inr (.inl ⟨J,P.catRes ρ (S,e.val.2)⟩))) < (graphKeyLimitQuery bound).eval t i
  rw [graphKeyLimitQuery,pairCeilQuery_eval]
  change _ < pairCeil 13 (strideValue.eval t i + (smallQuery (2^(max bound 5)+8)).eval t i)
  rw [strideValue_eval,smallQuery_eval]
  exact belowCeilPair 12 (control e.val.1) (control e.val.2)

theorem graphKeyLimitQuery_workspace (bound : ℕ) :
    ∃ C, ∀ n, (graphKeyLimitQuery bound).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(graphKeyLimitQuery bound).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
