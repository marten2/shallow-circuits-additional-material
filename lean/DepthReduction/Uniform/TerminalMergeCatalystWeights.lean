module

public import DepthReduction.Uniform.TerminalMergeCatalystRoster
public import DepthReduction.Uniform.TerminalMergeCanonicalKappa

/-! # Exact raw-source weighted offsets for canonical catalyst sites -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def catalystSiteKey {c : ActiveChain} (old : c.Register → ℕ) (site : CatalystSite c) : ℕ :=
  graphPortKey old (catalystSiteEdge site)

theorem catalystSiteKey_injective {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) :
    Function.Injective (catalystSiteKey old) := by
  intro a b eq
  exact (graphCatalystSite_roundtrip a).symm.trans
    ((congrArg graphCatalystSite (graphPortKey_injective old inj eq)).trans (graphCatalystSite_roundtrip b))

def catalystSiteAtKey {c : ActiveChain} (old : c.Register → ℕ) (key : ℕ) : Option (CatalystSite c) :=
  ((graphEdgeAtKey old key).filter catalystRepTest).map graphCatalystSite

theorem catalystSiteAtKey_eq_some {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (key : ℕ) (a : CatalystSite c) : catalystSiteAtKey old key = some a ↔ catalystSiteKey old a = key := by
  constructor
  · intro h
    unfold catalystSiteAtKey at h
    cases e : graphEdgeAtKey old key with
    | none => simp [e] at h
    | some p =>
      by_cases good : catalystRepTest p = true
      · rw [e] at h
        have val : graphCatalystSite p = a := by
          simpa only [Option.filter_some,good,if_true,Option.map_some,Option.some.injEq] using h
        rw [← val,catalystSiteKey,(catalystRepTest_iff p).mp good]
        exact (graphEdgeAtKey_eq_some old inj key p).mp e
      · have bad := Bool.eq_false_iff.mpr good
        rw [e] at h
        simp only [Option.filter_some,bad,Bool.false_eq_true,if_false,Option.map_none,reduceCtorEq] at h
  · intro h
    have e : graphEdgeAtKey old key = some (catalystSiteEdge a) :=
      (graphEdgeAtKey_eq_some old inj key (catalystSiteEdge a)).mpr h
    have good : catalystRepTest (catalystSiteEdge a) = true :=
      (catalystRepTest_iff _).mpr (by rw [graphCatalystSite_roundtrip])
    simp only [catalystSiteAtKey,e,Option.filter_some,good,if_true,Option.map_some,graphCatalystSite_roundtrip]

/-- Compile a fixed-size arity table from the canonical template family.
Only the arity is queried from the input. -/
@[no_expose] def catalystSizeQuery (arity : Query) (width : ℕ → ℕ) : ℕ → Query
  | 0 => smallQuery (width 0)
  | n+1 => chooseQuery (eqQuery arity (smallQuery (n+1))) (smallQuery (width (n+1))) (catalystSizeQuery arity width n)

theorem catalystSizeQuery_eval (arity : Query) (width : ℕ → ℕ) (bound : ℕ) (t : Input) (i : ℕ)
    (fit : arity.eval t i ≤ bound) : (catalystSizeQuery arity width bound).eval t i = width (arity.eval t i) := by
  induction bound with
  | zero =>
    rw [catalystSizeQuery,smallQuery_eval,show arity.eval t i = 0 by omega]
  | succ n ih =>
    rw [catalystSizeQuery,chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),eqQuery_eval,smallQuery_eval]
    by_cases hit : arity.eval t i = n+1
    · simp [hit,smallQuery_eval]
    · simp [hit,ih (by omega)]

private def catalystSiteWeightAt (k bound : ℕ) (edge : Query) (width : ℕ → ℕ) : Query :=
  chooseQuery (catalystSiteAdmitted k bound edge)
    (catalystSizeQuery (catalystSiteArityQuery k edge) width (max bound 5)) (smallQuery 0)

private theorem catalystSiteWeightAt_eval (k bound : ℕ) (edge : Query) (width : ℕ → ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun a : c.Register => name a.val
    (catalystSiteWeightAt k bound edge width).eval t i =
      ((catalystSiteAtKey old (edge.eval t i)).map (width ∘ catalystSiteArity)).getD 0 := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  have actual : (catalystSiteAdmitted k bound edge).eval t i =
      (((graphEdgeAtKey old (edge.eval t i)).map catalystRepTest).getD false).toNat :=
    catalystSiteAdmitted_eval k bound edge c name inj cuts table hd hro bounded i room
  dsimp only
  rw [catalystSiteWeightAt,chooseQuery_eval _ _ _ _ _ (actual ▸ Bool.toNat_le _),actual,catalystSiteAtKey]
  cases found : graphEdgeAtKey old (edge.eval t i) with
  | none => simp [smallQuery_eval]
  | some p =>
    by_cases good : catalystRepTest p = true
    · have code := (graphEdgeAtKey_eq_some old (inj.comp Subtype.val_injective) (edge.eval t i) p).mp found
      have ar : (catalystSiteArityQuery k edge).eval t i = catalystSiteArity (graphCatalystSite p) :=
        catalystSiteArityQuery_eval k edge c name cuts hd hro p t i rfl room code.symm
      simp only [good,Option.map_some,Option.getD_some,Bool.toNat_true,ite_true,Option.filter_some,
        Function.comp_def]
      rw [catalystSizeQuery_eval _ _ _ _ _ (ar.symm ▸ catalystSiteArity_le _ bounded),ar]
    · have bad := Bool.eq_false_iff.mpr good
      simp only [bad,Option.map_some,Option.getD_some,Bool.toNat_false,Nat.zero_ne_one,ite_false,
        smallQuery_eval,Option.filter_some,Bool.false_eq_true,Option.map_none,Option.getD_none]

private def catalystPrefixWeightAt (k bound : ℕ) (limit target : Query) (width : ℕ → ℕ) : Query :=
  let d := limit.outputDegree
  let slot := packedOffset k d
  let focus := Query.reindex target (packedRequest k d)
  .arithAt .mul (lessQuery slot focus) (catalystSiteWeightAt (k+d) bound slot width)

/-- Sum the chosen width over the actual site occurrences below the
source-key boundary. The key scanner and weights use no supplied roster. -/
@[no_expose] def catalystPrefixWidthQuery (k bound : ℕ) (target : Query) (width : ℕ → ℕ) : Query :=
  let limit := graphKeyLimitQuery bound
  indexedAllocationSum k limit (catalystPrefixWeightAt k bound limit target width)

def catalystPrefixWidth {c : ActiveChain} (old : c.Register → ℕ) (key : ℕ) (width : ℕ → ℕ) : ℕ :=
  ∑ a : CatalystSite c, if catalystSiteKey old a < key then width (catalystSiteArity a) else 0

theorem catalystPrefixWidthQuery_eval (k bound : ℕ) (target : Query) (width : ℕ → ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun a : c.Register => name a.val
    (catalystPrefixWidthQuery k bound target width).eval t r = catalystPrefixWidth old (target.eval t r) width := by
  classical
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  let ij : Function.Injective old := inj.comp Subtype.val_injective
  let limit := graphKeyLimitQuery bound
  let d := limit.outputDegree
  let q := packedOffset k d
  let focus := Query.reindex target (packedRequest k d)
  let f := catalystPrefixWeightAt k bound limit target width
  let measure := fun a : CatalystSite c => if catalystSiteKey old a < target.eval t r then width (catalystSiteArity a) else 0
  have per (i : ℕ) (hi : i < limit.eval t r) :
      f.eval t (addressOf t d r i) = ∑ a : CatalystSite c, if catalystSiteKey old a = i then measure a else 0 := by
    let b := addressOf t d r i
    have slotFits := hi.trans (limit.eval_lt t r)
    obtain ⟨parent,slot⟩ := packedSplit_eval k d t r i room slotFits
    have room' : r < (t.length+2)^k := room
    have fits : b < (t.length+2)^(k+d) := by
      simpa only [b,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room'] using
        Query.requestAddress_lt (degree := k) (request := r) slotFits
    have boundary : focus.eval t b = target.eval t r := by
      change target.eval t ((packedRequest k d).eval t b) = _
      rw [show (packedRequest k d).eval t b = r from parent]
    have val := catalystSiteWeightAt_eval (k+d) bound q width c name inj cuts table hd hro bounded b fits
    change (catalystSiteWeightAt (k+d) bound q width).eval t b = _ at val
    change (lessQuery q focus).eval t b * (catalystSiteWeightAt (k+d) bound q width).eval t b = _
    rw [lessQuery_eval,boundary,show q.eval t b = i from slot,val,show q.eval t b = i from slot]
    cases found : catalystSiteAtKey old i with
    | none =>
      simp only [Option.map_none,Option.getD_none,Nat.mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro a _
      apply ite_eq_right
      intro matchKey
      have there := (catalystSiteAtKey_eq_some old ij i a).mpr matchKey
      rw [found] at there
      contradiction
    | some a =>
      have matchKey := (catalystSiteAtKey_eq_some old ij i a).mp found
      rw [Finset.sum_eq_single a]
      · rw [if_pos matchKey]
        by_cases below : i < target.eval t r <;> simp [measure,matchKey,below]
      · intro w _ ne
        exact ite_eq_right (fun eq => ne (catalystSiteKey_injective old ij (eq.trans matchKey.symm)))
      · simp
  change (indexedAllocationSum k limit f).eval t r = ∑ a, measure a
  rw [indexedAllocationSum_eval _ _ _ _ _ room,Finset.sum_congr rfl (fun i hi => per i (Finset.mem_range.mp hi)),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (catalystSiteKey old a)]
  · simp
  · intro i _ ne
    exact ite_eq_right (Ne.symm ne)
  · intro notIn
    exact (notIn (Finset.mem_range.mpr (graphKeyLimitQuery_covers bound c name cuts hd hro bounded r (catalystSiteEdge a)))).elim

end

end DepthReduction.Uniform.TerminalMergeReceiver
