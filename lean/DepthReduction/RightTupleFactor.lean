module

public import DepthReduction.RightOccupiedColumn
public import DepthReduction.CoefficientSignTuples
public import DepthReduction.OccurrenceReadout
public import DepthReduction.SignSitePorts

/-! # Actual right-site factors on the supported physical Choi tuples -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Circuit NativeBank Paper.Composition RoundLayout Preparation SiteReadout
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable (s : RoundState) (b : Pair s) (i : Fin (rights s b).length)

abbrev rightUnique : ((rights s b).map OldSite.id).Nodup :=
  number_unique (2*b.val+1) (bankAt s.chain.banks (2*b.val+1))

private theorem card_eq {X : Type} {a b : Fintype X} : @Fintype.card X a = @Fintype.card X b := by
  cases Subsingleton.elim a b; rfl

theorem right_tuple_column (r : s.fresh.Wire → Bool) (u : SignTuple ((rights s b).get i).axes.length) :
    siteFactor s b r (.inr i) (probeKernel (crossing s b) (lefts s b) (rights s b) (sites_distinct s b)
      (rightUnique s b) (.inr i) (column s.chain.banks s.chain.cut ⟨b,.inr i⟩ u)) =
      Right.measuredColumn (crossing s b) (lefts s b) (rights s b) i (record s r) u.1 u.2 * spectator s b i := by
  let cut := crossing s b
  let ls := lefts s b
  let rs := rights s b
  let x := column s.chain.banks s.chain.cut ⟨b,.inr i⟩ u
  let v := record s r
  have same : Adaptive.record v v = v := by funext w; cases w <;> rfl
  have input : x ∘ Right.signPort cut ls rs i = Right.siteWord rs i u.1 u.2 := by
    funext w; exact column_at s.chain.banks s.chain.cut ⟨b,.inr i⟩ u w
  have path (p : Right.Paths cut ls rs i) : x (Right.pathPort cut ls rs i (rightUnique s b) p) = false := by
    apply column_else
    rintro ⟨w,eq⟩
    have both := (Right.sectors cut ls rs i (rightUnique s b)).injective (a₁ := Sum.inl w) (a₂ := Sum.inr p) eq
    cases both
  have rest (p : Right.Remainder cut ls rs i (rightUnique s b)) : x p.val = false := by
    apply column_else
    rintro ⟨w,eq⟩
    exact p.property ⟨Sum.inl w,eq⟩
  unfold spectator
  exact (Right.occupied_clean cut ls rs i (sites_distinct s b) (rightUnique s b) v v x u.1 u.2 input path rest).trans (by rw [same]; congr 2; exact card_eq)

/-- Specialization to the weighted tuples in `coefficient_tuples`. -/
theorem right_tuple_factor (r : s.fresh.Wire → Bool) (t : SignTuples s.chain.banks) :
    let u := localTuple s.chain.banks t ⟨b,.inr i⟩
    siteFactor s b r (.inr i) (signSites s (tupleWord s t) b (.inr i)) =
      Right.measuredColumn (crossing s b) (lefts s b) (rights s b) i (record s r) u.1 u.2 * spectator s b i := by
  intro u
  unfold signSites
  rw [show tupleWord s t = drawn s.chain.banks s.chain.cut t from rfl,sampled_probeSite]
  exact right_tuple_column s b i r u

private theorem left_basis {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (j : Fin ls.length)
    (x y : SiteReadout.Fiber cut ls rs (.inl j) → Bool) :
    basisKernel cut ls rs false (.inl j) x y = CutKernel.entries (Left.prePorts cut ls rs j) x y := by
  unfold basisKernel CutKernel.entries
  apply Finset.prod_congr rfl; intro q _
  have same : q.val ∈ BlockBasis.ports cut ls rs false ↔ q ∈ Left.prePorts cut ls rs j := by
    simp [BlockBasis.ports,Left.prePorts]
  simp only [same]

private theorem left_native {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
    (uniq : ((ls++rs).map OldSite.id).Nodup) (right : (rs.map OldSite.id).Nodup) (j : Fin ls.length)
    (v : Wire → Bool) (u : SignTuple (ls.get j).axes.length) :
    let x := Left.assignment cut ls rs uniq j (u.1,fun m p => decide ((p.val : ZMod _) = u.2 m))
    (∑ z, row cut ls rs v v (.inl j) z * probeKernel cut ls rs uniq right (.inl j) x z) =
      Left.measuredColumn cut ls rs uniq j v v u.1 u.2 := by
  intro x
  rw [left_probeKernel]
  simp only [left_basis]
  rfl

theorem left_tuple_factor (j : Fin (lefts s b).length) (r : s.fresh.Wire → Bool) (t : SignTuples s.chain.banks) :
    let u := localTuple s.chain.banks t ⟨b,.inl j⟩
    siteFactor s b r (.inl j) (signSites s (tupleWord s t) b (.inl j)) =
      Left.measuredColumn (crossing s b) (lefts s b) (rights s b) (sites_distinct s b) j (record s r) (record s r) u.1 u.2 := by
  intro u
  unfold signSites
  rw [show tupleWord s t = drawn s.chain.banks s.chain.cut t from rfl,sampled_probeSite,left_column]
  exact left_native (crossing s b) (lefts s b) (rights s b) (sites_distinct s b) (rightUnique s b) j (record s r) u

/-- The physical measurement of either side of a generated output block,
evaluated on a column of the prepared sign resource. -/
theorem tuple_factor (r : s.fresh.Wire → Bool) (t : SignTuples s.chain.banks) (j : Sites s b) :
    let u := localTuple s.chain.banks t ⟨b,j⟩
    siteFactor s b r j (signSites s (tupleWord s t) b j) = recordColumn s r ⟨b,j⟩ u.1 u.2 := by
  cases j with
  | inl j => exact left_tuple_factor s b j r t
  | inr j => exact right_tuple_factor s b j r t

end
end DepthReduction.Pairing.BlockResidual
