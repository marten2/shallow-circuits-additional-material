module

public import DepthReduction.ChoiRoles
public import DepthReduction.SignSampleColumns
public import DepthReduction.BareSiteResource
public import DepthReduction.AdaptiveBlock
public import DepthReduction.LeftSiteReadout

/-! # Computing physical sign samples at every raw port and exterior wire -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Circuit NativeBank Bank OccurrenceGraph Preparation SiteReadout RoundEntrance.Placed Catalyst
noncomputable section
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

def tupleInput {n : ℕ} (u : SignTuple n) : SignPorts n → Bool :=
  Sum.elim u.1 (fun (m,j) => decide ((j.val : ZMod (2^n)) = u.2 m))

def dataTuple {s t : OldSite A} (e : s = t) (u : SignTuple s.axes.length) : SignTuple t.axes.length :=
  cast (congrArg (fun h : OldSite A => SignTuple h.axes.length) e) u

def localTuple (t : SignTuples ps) (q : BlockSite ps) : SignTuple (atSite ps q).axes.length :=
  dataTuple (occurrence_old ps q) (t (occurrenceOf ps q))

theorem output_sample : ∀ n (u : SignTuple n) (w : SignPorts n), signTupleWord n u (outputChoi n w) = tupleInput u w
  | 0, _, .inl i => nomatch i
  | 0, _, .inr (m,_) => False.elim (m.property rfl)
  | _+1, _, .inl _ => rfl
  | k+1, u, .inr (m,j) => by
    change decide (u.2 m = (j.val : ZMod (2^(k+1)))) = decide ((j.val : ZMod (2^(k+1))) = u.2 m)
    by_cases h : u.2 m = (j.val : ZMod (2^(k+1)))
    · simp [h]
    · simp [h,Ne.symm h]

theorem input_sample : ∀ n (u : SignTuple n) (w : Fin n), signTupleWord n u (inputChoi n w) = u.1 w
  | 0, _, i => nomatch i
  | _+1, _, _ => rfl

omit [DecidableEq A] in
theorem sampled_transport {s t : OldSite A} (e : s = t) (u : SignTuple s.axes.length) (w : SignPorts t.axes.length) :
    signTupleWord _ u (siteOutput e w) = tupleInput (dataTuple e u) w := by subst t; exact output_sample _ _ _

def drawn (t : SignTuples ps) := sampleWord ps cut (tupleSamples ps t)

theorem source_sample (t : SignTuples ps) (v : Site ps) (j : Fin (term ps v).length) :
    drawn ps cut t (sourcePort ps cut ⟨v,j⟩) = (t v).1 j := by
  rw [←sourceAddress ps cut v j]
  exact (sample_at ps cut (tupleSamples ps t) v (inputChoi _ j)).trans (input_sample _ _ _)

theorem port_sample (t : SignTuples ps) (q : BlockSite ps) (w : SignPorts (atSite ps q).axes.length) :
    drawn ps cut t (siteRaw ps cut q (signAt ps cut q w)) = tupleInput (localTuple ps t q) w := by
  rw [←siteOutput_address ps cut q w]
  exact (sample_at ps cut (tupleSamples ps t) (occurrenceOf ps q) (siteOutput (occurrence_old ps q) w)).trans
    (sampled_transport (occurrence_old ps q) (t (occurrenceOf ps q)) w)

theorem raw_source_ne (q : BlockSite ps) (r : siteFiber ps cut q) (a : Axis ps) :
    siteRaw ps cut q r ≠ sourcePort ps cut a := by
  intro eq
  have names : paperName (innerCut ps cut q.1) (leftSites ps q.1) (rightSites ps q.1) r.val = Wire.source (siteId ps a.1) a.2 :=
    congrArg Subtype.val (Sum.inl.inj eq)
  have read := Adaptive.named_read (innerCut ps cut q.1) (leftSites ps q.1) (rightSites ps q.1) (.inl r.val)
  change Adaptive.readWire (paperName _ _ _ r.val) at read
  rw [names] at read; exact read

theorem raw_inj : Function.Injective (fun p : (q : BlockSite ps) × siteFiber ps cut q => siteRaw ps cut p.1 p.2) := by
  rintro ⟨⟨b,i⟩,x⟩ ⟨⟨c,j⟩,y⟩ eq
  have raw := (rawBlocks ps cut).injective eq
  obtain rfl : b = c := congrArg Sigma.fst raw
  have same : x.val = y.val := Sigma.mk.inj_iff.mp raw |>.2 |> eq_of_heq
  let l := layout (innerCut ps cut b) (leftSites ps b) (rightSites ps b) (bothUnique ps cut b)
  have ij : (⟨i,x⟩ : (_ : Index (leftSites ps b) (rightSites ps b)) × _) = ⟨j,y⟩ := l.injective same
  obtain rfl : i = j := congrArg Sigma.fst ij
  exact congrArg (Sigma.mk (β := siteFiber ps cut) (⟨b,i⟩ : BlockSite ps)) (Subtype.ext same)

theorem spare_port_zero (t : SignTuples ps) (q : BlockSite ps) (r : siteFiber ps cut q)
    (away : r ∉ Set.range (signAt ps cut q)) :
    drawn ps cut t (siteRaw ps cut q r) = false := by
  apply sample_else
  rintro ⟨u,h⟩
  rcases choi_cases ps cut u with ⟨v,src⟩|⟨q',w,hit⟩
  · exact raw_source_ne ps cut q r v (h.symm.trans src)
  have same := raw_inj ps cut (a₁ := ⟨q,r⟩) (a₂ := ⟨q',signAt ps cut q' w⟩) (h.symm.trans hit)
  obtain rfl : q = q' := congrArg Sigma.fst same
  exact away ⟨w,(eq_of_heq (Sigma.mk.inj_iff.mp same).2).symm⟩

/-- The raw column of a single occurrence. Route, station and other non-sign
registers start at zero. -/
def column (q : BlockSite ps) (u : SignTuple (atSite ps q).axes.length) : siteFiber ps cut q → Bool :=
  Function.extend (signAt ps cut q) (tupleInput u) (fun _ => false)

theorem column_at (q : BlockSite ps) (u) (w) :
    column ps cut q u (signAt ps cut q w) = tupleInput u w :=
  (signAt ps cut q).injective.extend_apply ..

theorem column_else (q : BlockSite ps) (u) (r : siteFiber ps cut q) (h : r ∉ Set.range (signAt ps cut q)) :
    column ps cut q u r = false := Function.extend_apply' _ _ _ h

theorem sampled_column (t : SignTuples ps) (q : BlockSite ps) :
    (fun r => drawn ps cut t (siteRaw ps cut q r)) = column ps cut q (localTuple ps t q) := by
  funext r
  by_cases hit : r ∈ Set.range (signAt ps cut q)
  · obtain ⟨w,rfl⟩ := hit; rw [port_sample,column_at]
  · rw [spare_port_zero ps cut t q r hit,column_else ps cut q _ r hit]

theorem sampled_probeSite (t : SignTuples ps) (b : PairIndex ps) (i : Index (leftSites ps b) (rightSites ps b)) :
    probeSite ps cut b (drawn ps cut t) i =
      probeKernel (innerCut ps cut b) (leftSites ps b) (rightSites ps b) (bothUnique ps cut b)
        (number_unique (2*b.val+1) (bankAt ps (2*b.val+1))) i (column ps cut ⟨b,i⟩ (localTuple ps t ⟨b,i⟩)) :=
  congrArg (probeKernel _ _ _ _ _ i) (sampled_column ps cut t ⟨b,i⟩)

theorem left_column (b : PairIndex ps) (i : Fin (leftSites ps b).length)
    (u : SignTuple ((leftSites ps b).get i).axes.length) :
    column ps cut ⟨b,.inl i⟩ u = Left.assignment (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (bothUnique ps cut b) i (u.1,fun m j => decide ((j.val : ZMod _) = u.2 m)) := by
  funext r
  let e := leftLayout (innerCut ps cut b) (leftSites ps b) (rightSites ps b) (bothUnique ps cut b) i
  obtain ⟨w,rfl⟩ := e.surjective r
  change column ps cut ⟨b,.inl i⟩ u (signAt ps cut ⟨b,.inl i⟩ w) = _
  apply (column_at ps cut ⟨b,.inl i⟩ u w).trans
  let z : Left.Samples (leftSites ps b) i := (u.1,fun m j => decide ((j.val : ZMod _) = u.2 m))
  cases w with
  | inl d => exact (Left.assignment_exit (innerCut ps cut b) (leftSites ps b) (rightSites ps b) (bothUnique ps cut b) i z d).symm
  | inr v => exact (Left.assignment_hot (innerCut ps cut b) (leftSites ps b) (rightSites ps b) (bothUnique ps cut b) i z v.1 v.2).symm

theorem outside_samples (t : SignTuples ps) (w : Fresh ps cut) (raw : w ∉ Set.range (rawBlocks ps cut))
    (source : w ∉ Set.range (sourcePort ps cut)) : drawn ps cut t w = false := by
  apply sample_else
  rintro ⟨u,eq⟩
  rcases choi_cases ps cut u with ⟨v,h⟩|⟨q,r,h⟩
  · exact source ⟨v,h.symm.trans eq⟩
  · exact raw ⟨⟨q.1,(signAt ps cut q r).val⟩,h.symm.trans eq⟩

theorem exterior_samples {t u : SignTuples ps} (same : ∀ v, (t v).1 = (u v).1)
    (w : Fresh ps cut) (raw : w ∉ Set.range (rawBlocks ps cut)) : drawn ps cut t w = drawn ps cut u w := by
  by_cases input : w ∈ Set.range (sourcePort ps cut)
  · obtain ⟨⟨v,d⟩,rfl⟩ := input; rw [source_sample,source_sample,same]
  · rw [outside_samples ps cut t w raw input,outside_samples ps cut u w raw input]

end
end DepthReduction.Pairing.RoundLayout
