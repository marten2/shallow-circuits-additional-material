module

public import DepthReduction.Efficient.ProbeSixRecordedGraph
public import DepthReduction.Efficient.DirectSixFactorySplit

/-! # Left Bell readout on the optimized raw register -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Junction Pairing Pairing.Preparation SiteReadout SiteCompiler
open CubicPreparation Slots PreparationGraph
open Pairing.Preparation.SlotSupport (coefficient)
open Pairing.Shear

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

/-- Any declared readout is allocated in the optimized raw register. -/
theorem six_readout_at {w : Wire} (hw : w ∈ readouts cut ls rs) :
    ∃ q, sixName cut ls rs q = w := by
  let ss := sixSwitches cut ls rs
  by_cases e : w ∈ earlyNames ss
  · exact ⟨.inr ⟨w,e⟩,rfl⟩
  by_cases l : w ∈ lateNames ss
  · exact ⟨.inl (.inl ⟨w,l⟩),rfl⟩
  have live : w ∈ sixReadouts cut ls rs := Finset.mem_union_left _ hw
  exact ⟨.inl (.inr ⟨w,Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_right _ live,fun h => (Finset.mem_union.mp h).elim e l⟩⟩),rfl⟩

theorem six_left_readout_live (unique : ((ls ++ rs).map OldSite.id).Nodup) (i : Fin ls.length)
    (p : Left.Ports cut ls rs i) : paperName cut ls rs p.val ∈ readouts cut ls rs := by
  let s := ls.get i
  obtain ⟨w,rfl⟩ := (leftLayout cut ls rs unique i).surjective p
  change paperName cut ls rs (signPorts cut ls rs (.inl i) w).val ∈ readouts cut ls rs
  rw [signPorts_name]
  apply List.mem_toFinset.mpr
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨s,ls.get_mem i,?_⟩
  rcases w with d|⟨m,j⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨d, by simp, rfl⟩)
  · have used : maskPositions s.axes.length m.val ∈ subsets s.axes.length :=
      ((emittedMaskEquiv s.axes.length) m).property
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,used,List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩⟩)

def sixLeftRaw (unique : ((ls ++ rs).map OldSite.id).Nodup) (i : Fin ls.length)
    (p : Left.Ports cut ls rs i) : SixRaw cut ls rs :=
  (six_readout_at cut ls rs (six_left_readout_live cut ls rs unique i p)).choose

@[simp] theorem six_left_raw_name (unique : ((ls ++ rs).map OldSite.id).Nodup) (i : Fin ls.length)
    (p : Left.Ports cut ls rs i) : sixName cut ls rs (sixLeftRaw cut ls rs unique i p) =
      paperName cut ls rs p.val :=
  (six_readout_at cut ls rs (six_left_readout_live cut ls rs unique i p)).choose_spec

/-- The old physical left exit and one-hot addresses embed into the new raw
register together. Their indexed site and their physical name are unchanged. -/
def sixLeftEmbedding (unique : ((ls ++ rs).map OldSite.id).Nodup) :
    ((i : Fin ls.length) × Left.Ports cut ls rs i) ↪ SixRaw cut ls rs where
  toFun z := sixLeftRaw cut ls rs unique z.1 z.2
  inj' := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    change sixLeftRaw cut ls rs unique i p = sixLeftRaw cut ls rs unique j q at h
    have names := congrArg (sixName cut ls rs) h
    rw [six_left_raw_name, six_left_raw_name] at names
    have raw := raw_injective cut ls rs names
    have siteEq : (site ls rs (.inl i)).id = (site ls rs (.inl j)).id :=
      p.property.symm.trans ((congrArg owner names).trans q.property)
    obtain rfl : i = j := Sum.inl.inj (site_unique ls rs unique siteEq)
    exact congrArg (Sigma.mk i) (Subtype.ext raw)

abbrev OutsideSixLeft (unique : ((ls ++ rs).map OldSite.id).Nodup) :=
  {q : SixRaw cut ls rs // q ∉ Set.range (sixLeftEmbedding cut ls rs unique)}

instance (unique : ((ls ++ rs).map OldSite.id).Nodup) : Fintype (OutsideSixLeft cut ls rs unique) :=
  Fintype.ofFinite _

def leftLayoutSix (unique : ((ls ++ rs).map OldSite.id).Nodup) :
    (((i : Fin ls.length) × Left.Ports cut ls rs i) ⊕ OutsideSixLeft cut ls rs unique) ≃ SixRaw cut ls rs :=
  (Equiv.sumCongr (Equiv.ofInjective _ (sixLeftEmbedding cut ls rs unique).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (sixLeftEmbedding cut ls rs unique)))

/-- The physical one-hot route Hadamards restrict exactly to the initial
left Bell Hadamards already used in the measured left column. -/
theorem placed_left_pre_cut (ps : List (Poly A)) (cuts : ℕ → A → Bool)
    (s : Placement.NumberedLeft ps) (p : Placement.LeftLocal ps cuts s) :
    oneHotBellMask ps cuts (Placement.leftPort ps cuts s p) = true ↔
      p ∈ Left.prePorts (RoundLayout.innerCut ps cuts s.1)
        (RoundLayout.leftSites ps s.1) (RoundLayout.rightSites ps s.1) s.2 := by
  simp only [Left.prePorts, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- The cubic block's indexed left coordinate is the physical route's
numbered left address. -/
theorem six_left_numbered_address (ps : List (Poly A)) (cuts : ℕ → A → Bool)
    (s : Placement.NumberedLeft ps) (p : Placement.LeftLocal ps cuts s) :
    let r := sixLeftRaw (RoundLayout.innerCut ps cuts s.1)
      (RoundLayout.leftSites ps s.1) (RoundLayout.rightSites ps s.1)
      (RoundLayout.bothUnique ps cuts s.1) s.2 p
    sixRoundAddresses ps cuts ⟨s.1,.inl (.inl r)⟩ =
      .inl (Placement.fromPhysical ps cuts (Placement.leftPort ps cuts s p)) := by
  intro r
  rw [six_round_addresses_named]
  let q := RoundLayout.block ps cuts ⟨s.1,.inl p.val⟩
  let w : Placement.Named ps cuts := ⟨q.val,Finset.mem_union_left _ q.property⟩
  have key : sixRoundNamed ps cuts ⟨s.1,.inl r⟩ = w := by
    apply Subtype.ext
    exact six_left_raw_name (RoundLayout.innerCut ps cuts s.1)
      (RoundLayout.leftSites ps s.1) (RoundLayout.rightSites ps s.1)
      (RoundLayout.bothUnique ps cuts s.1) s.2 p
  rw [key]
  rfl

/-- Split the normalized six-qubit raw Hadamard coefficient at all left
physical locations, retaining the full right and spectator coefficient. -/
theorem six_left_coefficient (unique : ((ls ++ rs).map OldSite.id).Nodup)
    (x : SixRaw cut ls rs → Bool) (out : Wire → Bool) :
    coefficient x (out ∘ sixName cut ls rs) =
      (∏ i : Fin ls.length, coefficient (x ∘ sixLeftRaw cut ls rs unique i)
        (fun p => out (paperName cut ls rs p.val))) *
      coefficient (fun p : OutsideSixLeft cut ls rs unique => x p.val)
        (fun p => out (sixName cut ls rs p.val)) := by
  let f (q : SixRaw cut ls rs) := scale * phase (x q && out (sixName cut ls rs q))
  change (∏ q, f q) = _
  rw [← (leftLayoutSix cut ls rs unique).prod_comp f, Fintype.prod_sum_type, Fintype.prod_sigma]
  apply congrArg (· * coefficient (fun p : OutsideSixLeft cut ls rs unique => x p.val)
    (fun p => out (sixName cut ls rs p.val)))
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro p _
  change scale * phase (x (sixLeftRaw cut ls rs unique i p) &&
    out (sixName cut ls rs (sixLeftRaw cut ls rs unique i p))) =
      scale * phase (x (sixLeftRaw cut ls rs unique i p) && out (paperName cut ls rs p.val))
  rw [six_left_raw_name]


private theorem left_named_value (unique : ((ls ++ rs).map OldSite.id).Nodup) (i : Fin ls.length)
    (x : SixRaw cut ls rs → Bool) (q : Left.Ports cut ls rs i) :
    sixPhysicalWord cut ls rs x (paperName cut ls rs q.val) =
      rawWord cut ls rs (.inl i) (x ∘ sixLeftRaw cut ls rs unique i) (paperName cut ls rs q.val) := by
  let z := x ∘ sixLeftRaw cut ls rs unique i
  have leftBit := congrFun (six_physical_named cut ls rs x) (sixLeftRaw cut ls rs unique i q)
  change sixPhysicalWord cut ls rs x (sixName cut ls rs (sixLeftRaw cut ls rs unique i q)) = z q at leftBit
  rw [six_left_raw_name] at leftBit
  have rightBit := congrFun (physicalWord_named cut ls rs (fun p =>
      if h : owner (paperName cut ls rs p) = (site ls rs (.inl i)).id then z ⟨p,h⟩ else false)) q.val
  change rawWord cut ls rs (.inl i) z (paperName cut ls rs q.val) = _ at rightBit
  rw [dite_eq_left q.property] at rightBit
  exact leftBit.trans rightBit.symm

private theorem left_entry_graph (unique : ((ls ++ rs).map OldSite.id).Nodup) (v out : Wire → Bool)
    (x : SixRaw cut ls rs → Bool) (i : Fin ls.length) :
    bit (Adaptive.bells (ls.get i) (fun m => (left (ls.get i) none).subsetFlip m out))
      (sixPhysicalWord cut ls rs x) =
      bit (siteEdges cut ls rs v out (.inl i)) (rawWord cut ls rs (.inl i) (x ∘ sixLeftRaw cut ls rs unique i)) := by
  let s := ls.get i
  have flip (m : List (Fin s.axes.length)) :
      (left s none).subsetFlip m out = parity (m.map (fun j : Fin s.axes.length => out (.write s.id j none))) := by
    simp [Left.subsetFlip, left, eval_sum, List.map_map, Function.comp_def, eval_lit]
  change bit (Adaptive.bells s (fun m => (left s none).subsetFlip m out)) _ =
    bit (Adaptive.bells s (fun m => parity (m.map (fun j : Fin s.axes.length => out (.write s.id j none))))) _
  simp only [← flip]
  apply congrArg parity
  apply List.map_congr_left
  intro e he
  obtain ⟨sub,hsub,edges⟩ := List.mem_flatMap.mp he
  obtain ⟨⟨a,b⟩,matched,rfl⟩ := List.mem_map.mp edges
  have bounds (n : ℕ) (pos : 0 < n) (odd fire : Bool) (e : ℕ × ℕ)
      (h : e ∈ matching n odd fire) : e.1 < n ∧ e.2 < n := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have hi := List.mem_range.mp hj
    constructor
    · change 2*j < n; omega
    · cases fire <;> exact Nat.mod_lt _ pos
  have bound := bounds (2^s.axes.length) (by positivity) _ _ (a,b) matched
  have name (j : ℕ) (hj : j < 2^s.axes.length) :
      sixPhysicalWord cut ls rs x ((left s none).bell sub j) =
        rawWord cut ls rs (.inl i) (x ∘ sixLeftRaw cut ls rs unique i) ((left s none).bell sub j) := by
    obtain ⟨m,eq⟩ := (emittedMaskEquiv s.axes.length).surjective ⟨sub,hsub⟩
    let q := Left.hot cut ls rs i m ⟨j,hj⟩
    have named : paperName cut ls rs q.val = (left s none).bell (maskPositions _ m.val) j :=
      signPorts_name cut ls rs (.inl i) (.inr (m,⟨j,hj⟩))
    have chosen : maskPositions s.axes.length m.val = sub := congrArg Subtype.val eq
    rw [chosen] at named
    rw [← named]
    exact left_named_value cut ls rs unique i x q
  rw [name a bound.1, name b bound.2]

private theorem left_phase_product (unique : ((ls ++ rs).map OldSite.id).Nodup) (v out : Wire → Bool)
    (x : SixRaw cut ls rs → Bool) :
    phase (bit (ls.flatMap (fun s => Adaptive.bells s (fun m => (left s none).subsetFlip m out)))
      (sixPhysicalWord cut ls rs x)) =
      ∏ i : Fin ls.length, phase (bit (siteEdges cut ls rs v out (.inl i))
        (rawWord cut ls rs (.inl i) (x ∘ sixLeftRaw cut ls rs unique i))) := by
  let z := sixPhysicalWord cut ls rs x
  let g (s : OldSite A) := Adaptive.bells s (fun m => (left s none).subsetFlip m out)
  have group (xs : List (OldSite A)) : phase (bit (xs.flatMap g) z) =
      (xs.map (fun s => phase (bit (g s) z))).prod := by
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      rw [List.flatMap_cons, bit_append, List.map_cons, List.prod_cons, ← ih]
      cases bit (g s) z <;> cases bit (xs.flatMap g) z <;> norm_num [phase]
  change phase (bit (ls.flatMap g) z) = _
  rw [group]
  conv_lhs => rw [← List.ofFn_get ls, List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg phase (left_entry_graph cut ls rs unique v out x i)

/-- Multiply the actual left Bell phase by exactly its share of the
normalized raw H coefficient. The untouched right and spectator
coordinates retain an independent coefficient. -/
theorem six_left_row_factor (unique : ((ls ++ rs).map OldSite.id).Nodup) (v out : Wire → Bool)
    (x : SixRaw cut ls rs → Bool) :
    phase (bit (ls.flatMap (fun s => Adaptive.bells s (fun m => (left s none).subsetFlip m out)))
      (sixPhysicalWord cut ls rs x)) * coefficient x (out ∘ sixName cut ls rs) =
      (∏ i : Fin ls.length, row cut ls rs v out (.inl i) (x ∘ sixLeftRaw cut ls rs unique i)) *
      coefficient (fun p : OutsideSixLeft cut ls rs unique => x p.val)
        (fun p => out (sixName cut ls rs p.val)) := by
  rw [left_phase_product cut ls rs unique v, six_left_coefficient cut ls rs unique, ← mul_assoc,
    ← Finset.prod_mul_distrib]
  rfl

/-- On an occupied factory column, the local row with the restriction of
the actual initial physical Hadamard mask gives the normalized left Bell
coefficient. -/
theorem placed_left_route_column (ps : List (Poly A)) (cuts : ℕ → A → Bool)
    (t : RoundLayout.SignTuples ps) (s : Placement.NumberedLeft ps) (v out : Wire → Bool) :
    let k := RoundLayout.innerCut ps cuts s.1
    let ll := RoundLayout.leftSites ps s.1
    let rr := RoundLayout.rightSites ps s.1
    let u := RoundLayout.localTuple ps t (Placement.leftBlockSite ps s)
    (∑ z : Placement.LeftLocal ps cuts s → Bool, row k ll rr v out (.inl s.2) z *
      CutKernel.entries (Finset.univ.filter (fun p => oneHotBellMask ps cuts (Placement.leftPort ps cuts s p)))
        (Placement.placedSampleWord ps cuts t ∘ Placement.leftPort ps cuts s) z) =
      Left.measuredColumn k ll rr (RoundLayout.bothUnique ps cuts s.1) s.2 v out u.1 u.2 := by
  dsimp only
  have mask : Finset.univ.filter (fun p : Placement.LeftLocal ps cuts s =>
      oneHotBellMask ps cuts (Placement.leftPort ps cuts s p)) =
      Left.prePorts (RoundLayout.innerCut ps cuts s.1)
        (RoundLayout.leftSites ps s.1) (RoundLayout.rightSites ps s.1) s.2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact placed_left_pre_cut ps cuts s p
  rw [mask]
  exact Placement.placed_left_column ps cuts t s v out


/-- Restrict an arbitrary physical H layer to the left sign sites and all
other raw wires without imposing any constraint on the latter. -/
theorem six_left_pre_entries (unique : ((ls ++ rs).map OldSite.id).Nodup)
    (H : Finset (SixRaw cut ls rs)) (x z : SixRaw cut ls rs → Bool)
    (mask : ∀ i p, sixLeftRaw cut ls rs unique i p ∈ H ↔ p ∈ Left.prePorts cut ls rs i) :
    CutKernel.entries H x z =
      (∏ i : Fin ls.length, CutKernel.entries (Left.prePorts cut ls rs i)
        (x ∘ sixLeftRaw cut ls rs unique i) (z ∘ sixLeftRaw cut ls rs unique i)) *
      CutKernel.entries (Finset.univ.filter (fun p : OutsideSixLeft cut ls rs unique => p.val ∈ H))
        (x ∘ Subtype.val) (z ∘ Subtype.val) := by
  let f (q : SixRaw cut ls rs) := if q ∈ H then scale * phase (x q && z q) else if z q = x q then 1 else 0
  change (∏ q, f q) = _
  rw [← (leftLayoutSix cut ls rs unique).prod_comp f, Fintype.prod_sum_type, Fintype.prod_sigma]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    unfold CutKernel.entries
    apply Finset.prod_congr rfl
    intro p _
    change (if sixLeftRaw cut ls rs unique i p ∈ H then _ else _) =
      (if p ∈ Left.prePorts cut ls rs i then _ else _)
    simp only [mask, Function.comp_apply]
    rfl
  · unfold CutKernel.entries
    apply Finset.prod_congr rfl
    intro p _
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    rfl

def leftWordSplit (unique : ((ls ++ rs).map OldSite.id).Nodup) :
    (SixRaw cut ls rs → Bool) ≃ ((i : Fin ls.length) → Left.Ports cut ls rs i → Bool) ×
      (OutsideSixLeft cut ls rs unique → Bool) :=
  (((leftLayoutSix cut ls rs unique).arrowCongr (Equiv.refl Bool)).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.piCurry (fun (i : Fin ls.length) (_ : Left.Ports cut ls rs i) => Bool)) (Equiv.refl _))

/-- Sum the initial H and final adaptive left Bell factors locally, even
when the remaining right and spectator readout kernel is arbitrary. -/
theorem six_left_contract (unique : ((ls ++ rs).map OldSite.id).Nodup)
    (H : Finset (SixRaw cut ls rs)) (x : SixRaw cut ls rs → Bool) (v out : Wire → Bool)
    (other : Ket (OutsideSixLeft cut ls rs unique))
    (mask : ∀ i p, sixLeftRaw cut ls rs unique i p ∈ H ↔ p ∈ Left.prePorts cut ls rs i) :
    (∑ z : SixRaw cut ls rs → Bool, CutKernel.entries H x z *
      (phase (bit (ls.flatMap (fun s => Adaptive.bells s (fun m => (left s none).subsetFlip m out)))
        (sixPhysicalWord cut ls rs z)) * coefficient z (out ∘ sixName cut ls rs)) *
        other (z ∘ Subtype.val)) =
      (∏ i : Fin ls.length, ∑ a : Left.Ports cut ls rs i → Bool,
        CutKernel.entries (Left.prePorts cut ls rs i) (x ∘ sixLeftRaw cut ls rs unique i) a *
          row cut ls rs v out (.inl i) a) *
      ∑ b : OutsideSixLeft cut ls rs unique → Bool,
        CutKernel.entries (Finset.univ.filter (fun p : OutsideSixLeft cut ls rs unique => p.val ∈ H))
          (x ∘ Subtype.val) b *
        coefficient b (fun p => out (sixName cut ls rs p.val)) * other b := by
  let e := leftWordSplit cut ls rs unique
  let L (i : Fin ls.length) (a : Left.Ports cut ls rs i → Bool) :=
    CutKernel.entries (Left.prePorts cut ls rs i) (x ∘ sixLeftRaw cut ls rs unique i) a *
      row cut ls rs v out (.inl i) a
  let R (b : OutsideSixLeft cut ls rs unique → Bool) :=
    CutKernel.entries (Finset.univ.filter (fun p : OutsideSixLeft cut ls rs unique => p.val ∈ H))
      (x ∘ Subtype.val) b *
    coefficient b (fun p => out (sixName cut ls rs p.val)) * other b
  calc
    _ = ∑ z : SixRaw cut ls rs → Bool, (∏ i : Fin ls.length, L i ((e z).1 i)) * R (e z).2 := by
      apply Finset.sum_congr rfl
      intro z _
      rw [six_left_pre_entries cut ls rs unique H x z mask, six_left_row_factor cut ls rs unique v out z]
      change _ = (∏ i : Fin ls.length, L i (z ∘ sixLeftRaw cut ls rs unique i)) * R (z ∘ Subtype.val)
      unfold L R
      rw [Finset.prod_mul_distrib]
      simp only [Function.comp_def]
      ring
    _ = _ := by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Fintype.prod_sum L]

end

end DepthReduction.Efficient.ProbeSix
