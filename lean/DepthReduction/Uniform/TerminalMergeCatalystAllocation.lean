module

public import DepthReduction.Uniform.TerminalMergeCatalystWeights

/-! # Number canonical seed and work blocks after the existing ambient chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def canonicalSeedWidth (arity : ℕ) : ℕ := Fintype.card (CatalystSplitting.PrepInput (arity-1))
def canonicalWorkWidth (arity : ℕ) : ℕ := Fintype.card (CatalystSplitting.PrepWork (arity-1))

def catalystTotalWidth (c : ActiveChain) (width : ℕ → ℕ) : ℕ :=
  ∑ a : CatalystSite c, width (catalystSiteArity a)

/-- The selected prefix delimits disjoint consecutive site blocks. -/
theorem catalystPrefixWidth_add_le {c : ActiveChain} (old : c.Register → ℕ) (width : ℕ → ℕ)
    (a : CatalystSite c) (bound : ℕ) (hit : catalystSiteKey old a < bound) :
    catalystPrefixWidth old (catalystSiteKey old a) width + width (catalystSiteArity a) ≤
      catalystPrefixWidth old bound width := by
  classical
  unfold catalystPrefixWidth
  rw [← show (∑ b : CatalystSite c, if b = a then width (catalystSiteArity b) else 0) = width (catalystSiteArity a) by simp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  by_cases same : b = a
  · subst same
    simp [hit]
  · by_cases less : catalystSiteKey old b < catalystSiteKey old a
    · simp [same,less,less.trans hit]
    · simp [same,less]

theorem catalystPrefixWidth_fit {c : ActiveChain} (old : c.Register → ℕ) (width : ℕ → ℕ) (a : CatalystSite c) :
    catalystPrefixWidth old (catalystSiteKey old a) width + width (catalystSiteArity a) ≤ catalystTotalWidth c width := by
  refine le_trans (catalystPrefixWidth_add_le old width a (catalystSiteKey old a+1) (Nat.lt_succ_self _)) ?_
  unfold catalystPrefixWidth catalystTotalWidth
  apply Finset.sum_le_sum
  intro b _
  split <;> omega

def numberedCatalystBlock {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (width : ℕ → ℕ) : (Σ a : CatalystSite c, Fin (width (catalystSiteArity a))) ↪ Fin (catalystTotalWidth c width) where
  toFun p := ⟨catalystPrefixWidth old (catalystSiteKey old p.1) width + p.2.val,
    (Nat.add_lt_add_left p.2.isLt _).trans_le (catalystPrefixWidth_fit old width p.1)⟩
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have placed := congrArg Fin.val eq
    change catalystPrefixWidth old (catalystSiteKey old a) width + i.val =
      catalystPrefixWidth old (catalystSiteKey old b) width + j.val at placed
    obtain lt | equal | gt := lt_trichotomy (catalystSiteKey old a) (catalystSiteKey old b)
    · have h := catalystPrefixWidth_add_le old width a _ lt
      have isLt := i.isLt
      omega
    · obtain rfl := catalystSiteKey_injective old inj equal
      have same : i = j := Fin.ext (Nat.add_left_cancel placed)
      cases same
      rfl
    · have h := catalystPrefixWidth_add_le old width b _ gt
      have isLt := j.isLt
      omega

abbrev CanonicalSeedSlots (c : ActiveChain) := Σ a : CatalystSite c, CatalystSplitting.PrepInput (catalystSiteArity a - 1)
abbrev CanonicalWorkSlots (c : ActiveChain) := Σ a : CatalystSite c, CatalystSplitting.PrepWork (catalystSiteArity a - 1)

def canonicalSeedNumbering {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) :
    CanonicalSeedSlots c ↪ Fin (catalystTotalWidth c canonicalSeedWidth) :=
  (Equiv.sigmaCongrRight (fun _ => Fintype.equivFin _)).toEmbedding.trans
    (numberedCatalystBlock old inj canonicalSeedWidth)

def canonicalWorkNumbering {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) :
    CanonicalWorkSlots c ↪ Fin (catalystTotalWidth c canonicalWorkWidth) :=
  (Equiv.sigmaCongrRight (fun _ => Fintype.equivFin _)).toEmbedding.trans
    (numberedCatalystBlock old inj canonicalWorkWidth)

/-- Preserve every previously checked address. New canonical seed slots
form the next interval, followed by canonical work slots. -/
def canonicalCatalystAllocation {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) (n : ℕ) :
    Fin n ⊕ CanonicalSeedSlots c ⊕ CanonicalWorkSlots c ↪
      Fin (n + (catalystTotalWidth c canonicalSeedWidth + catalystTotalWidth c canonicalWorkWidth)) :=
  ((Equiv.refl (Fin n)).toEmbedding.sumMap
    (((canonicalSeedNumbering old inj).sumMap (canonicalWorkNumbering old inj)).trans finSumFinEquiv.toEmbedding)).trans
      finSumFinEquiv.toEmbedding

theorem canonicalCatalystAllocation_old {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) (n : ℕ)
    (q : Fin n) : (canonicalCatalystAllocation old inj n (.inl q)).val = q.val := rfl

theorem canonicalCatalystAllocation_seed {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) (n : ℕ)
    (q : CanonicalSeedSlots c) : (canonicalCatalystAllocation old inj n (.inr (.inl q))).val = n +
      (catalystPrefixWidth old (catalystSiteKey old q.1) canonicalSeedWidth + (Fintype.equivFin _ q.2).val) := rfl

theorem canonicalCatalystAllocation_work {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) (n : ℕ)
    (q : CanonicalWorkSlots c) : (canonicalCatalystAllocation old inj n (.inr (.inr q))).val = n +
      (catalystTotalWidth c canonicalSeedWidth +
        (catalystPrefixWidth old (catalystSiteKey old q.1) canonicalWorkWidth + (Fintype.equivFin _ q.2).val)) := rfl

/-- The complete seed or work extent can be computed without a supplied
arity list. The argument is a fixed family of template widths. -/
@[no_expose] def rawCatalystTotalWidthQuery (bound : ℕ) (width : ℕ → ℕ) : Query :=
  catalystPrefixWidthQuery 0 bound (graphKeyLimitQuery bound) width

theorem rawCatalystTotalWidthQuery_eval (bound : ℕ) (width : ℕ → ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) :
    let t := mergeTape cuts (encodedBanks c name)
    (rawCatalystTotalWidthQuery bound width).eval t 0 = catalystTotalWidth c width := by
  dsimp only
  rw [rawCatalystTotalWidthQuery,catalystPrefixWidthQuery_eval 0 bound _ _ c name inj cuts table hd hro bounded 0 (by simp)]
  unfold catalystPrefixWidth catalystTotalWidth
  apply Finset.sum_congr rfl
  intro a _
  exact ite_eq_left (graphKeyLimitQuery_covers bound c name cuts hd hro bounded 0 (catalystSiteEdge a))

@[no_expose] def rawCanonicalSeedAddress (k bound : ℕ) (ambient site ordinal : Query) : Query :=
  .arithAt .add (.reindex ambient (smallQuery 0))
    (.arithAt .add (catalystPrefixWidthQuery k bound site canonicalSeedWidth) ordinal)

@[no_expose] def rawCanonicalWorkAddress (k bound : ℕ) (ambient site ordinal : Query) : Query :=
  .arithAt .add (.reindex ambient (smallQuery 0))
    (.arithAt .add (.reindex (rawCatalystTotalWidthQuery bound canonicalSeedWidth) (smallQuery 0))
      (.arithAt .add (catalystPrefixWidthQuery k bound site canonicalWorkWidth) ordinal))

theorem rawCanonicalSeedAddress_eval (k bound : ℕ) (ambient site ordinal : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (n : ℕ) (q : CanonicalSeedSlots c)
    (base : ambient.eval (mergeTape cuts (encodedBanks c name)) 0 = n)
    (key : site.eval (mergeTape cuts (encodedBanks c name)) r = catalystSiteKey (fun a : c.Register => name a.val) q.1)
    (index : ordinal.eval (mergeTape cuts (encodedBanks c name)) r = (Fintype.equivFin _ q.2).val) :
    let t := mergeTape cuts (encodedBanks c name)
    (rawCanonicalSeedAddress k bound ambient site ordinal).eval t r =
      (canonicalCatalystAllocation (fun a : c.Register => name a.val) (inj.comp Subtype.val_injective) n (.inr (.inl q))).val := by
  let t := mergeTape cuts (encodedBanks c name)
  change ambient.eval t ((smallQuery 0).eval t r) + ((catalystPrefixWidthQuery k bound site canonicalSeedWidth).eval t r + ordinal.eval t r) = _
  rw [smallQuery_eval,base,catalystPrefixWidthQuery_eval k bound _ _ c name inj cuts table hd hro bounded r room,key,index,
    canonicalCatalystAllocation_seed]

theorem rawCanonicalWorkAddress_eval (k bound : ℕ) (ambient site ordinal : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (n : ℕ) (q : CanonicalWorkSlots c)
    (base : ambient.eval (mergeTape cuts (encodedBanks c name)) 0 = n)
    (key : site.eval (mergeTape cuts (encodedBanks c name)) r = catalystSiteKey (fun a : c.Register => name a.val) q.1)
    (index : ordinal.eval (mergeTape cuts (encodedBanks c name)) r = (Fintype.equivFin _ q.2).val) :
    let t := mergeTape cuts (encodedBanks c name)
    (rawCanonicalWorkAddress k bound ambient site ordinal).eval t r =
      (canonicalCatalystAllocation (fun a : c.Register => name a.val) (inj.comp Subtype.val_injective) n (.inr (.inr q))).val := by
  let t := mergeTape cuts (encodedBanks c name)
  change ambient.eval t ((smallQuery 0).eval t r) + ((rawCatalystTotalWidthQuery bound canonicalSeedWidth).eval t ((smallQuery 0).eval t r) +
    ((catalystPrefixWidthQuery k bound site canonicalWorkWidth).eval t r + ordinal.eval t r)) = _
  rw [smallQuery_eval,base,rawCatalystTotalWidthQuery_eval bound _ c name inj cuts table hd hro bounded,
    catalystPrefixWidthQuery_eval k bound _ _ c name inj cuts table hd hro bounded r room,key,index,canonicalCatalystAllocation_work]

end

end DepthReduction.Uniform.TerminalMergeReceiver
