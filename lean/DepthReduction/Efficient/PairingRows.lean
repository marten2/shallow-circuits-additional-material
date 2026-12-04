module

public import DepthReduction.Efficient.CatalystContraction
public import DepthReduction.OccurrenceMeasurement
public import DepthReduction.OccurrenceCoefficients
public import DepthReduction.CoefficientBellTuples

/-! # Generated pairing measurement rows with a choice of catalyst

The left and right row kernels retain their physical Bell routes. A family
of signed-shift eigenstates changes their weights on the one-hot tuples and
the resulting record scalar. The logical sign and output frame stay fixed.
-/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout
open Circuit Bank Slots Catalyst SiteCompiler Seed.Native
open SlotSupport (coefficient)
open Efficient.Factory (SiteAmplitude ShiftEigen siteState overlap)
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Amplitudes := (k : ℕ) → SiteAmplitude k

/-- Physical sign coefficient at a common data word and its occupied positions. -/
def resourceEntry (κ : Amplitudes) :
    (n : ℕ) → Left.Data n → Left.Locations n → ℂ
  | 0,_,_ => 1
  | k+1,a,q => siteState (κ k) (SignResource.physicalWord k a q)

theorem resourceEntry_paper (n : ℕ) (a : Left.Data n) (q : Left.Locations n) :
    resourceEntry Efficient.Factory.paperAmplitude n a q = BlockResidual.physicalSignEntry n a q := by
  cases n with
  | zero => rfl
  | succ k => exact congrFun (Efficient.Factory.paper_siteState k) _

/-- An occurrence gives an input-independent record scalar before the
outer Walsh transform, with precisely the corrected output frame. -/
def ResourceRow {n : ℕ} (κ : Amplitudes) (μ z d m : Left.Data n) (M : Left.Matrix n) : Prop :=
  ∃ weight : ℂ, ∀ e : Left.Data n,
    (∑ q, M (Paper.Composition.RoundState.xorShift μ e) q *
      (OrderedData.walsh e z * resourceEntry κ n (Paper.Composition.RoundState.xorShift μ e) q)) =
    weight * (phase (Paper.Composition.RoundState.coordAll (fun i => xor (e i) (d i))) *
      character (fun i => xor (e i) (d i)) m)

namespace Left

/-- Local branch property of the generated left physical readout for a
replacement catalyst. -/
def ResourceBranch (κ : Amplitudes) {n : ℕ} (l : SiteCompiler.Left Wire n)
    (r : Wire → Bool) (M : Matrix n) : Prop :=
  ∀ b : Bool, ∀ bs : List Bool, ∀ arity : n = bs.length+1,
    let L : SiteCompiler.Left Wire (bs.length+1) := arity ▸ l
    let K : Matrix (bs.length+1) := arity ▸ M
    let bits := b :: bs
    let off := r ∘ L.flip
    let z := r ∘ L.z
    let d := r ∘ L.exit
    ∀ μ : Data (bs.length+1),
      let e := SignResource.flipWord (SignResource.flipWord bits.get off) μ
      let a := SignResource.flipWord e μ
      let norm := scale^(2*(bs.length+1)) * scale^(bs.length+1)
      let bra := fun m : SignResource.Rows bs.length => L.oneHotBra (maskPositions _ m.val) r
      (∑ q : Locations (bs.length+1), K a q * (scale^(bs.length+1) * character e z *
        resourceEntry κ (bs.length+1) a q)) =
        (norm * (character (SignResource.flipWord off μ) z * character off d) *
          overlap (κ bs.length) bra) *
          (phase (bits.all id) * character bits.get (fun j => eval (L.corrected j) r))

theorem resource_from_column (κ : Amplitudes) (hκ : ∀ k, ShiftEigen (κ k))
    (l : SiteCompiler.Left Wire n) (r : Wire → Bool) (M : Matrix n)
    (col : ∀ a q, M a q = coefficient a (r ∘ l.exit) * ∏ m, SignResource.rawLeft l r m (q m)) :
    ResourceBranch κ l r M := by
  intro b bs arity
  subst n
  dsimp only
  intro μ
  have eq := Efficient.Factory.left_branch b bs (κ bs.length) (hκ bs.length) l r μ
  dsimp only at eq
  rw [←eq]
  apply Finset.sum_congr rfl
  intro q _
  rw [col, Efficient.Factory.connect_basis]
  have c (a d : Data (bs.length+1)) : coefficient a d = scale^(bs.length+1) * character a d := by
    simp [coefficient,character,Finset.prod_mul_distrib]
  rw [c]
  simp only [resourceEntry]
  change _ = _ * (scale^_ * _ * _ * siteState _ (SignResource.physicalWord _ _ _))
  rw [two_mul (bs.length+1),pow_add]
  simp only [List.length_cons]
  ring

theorem resource_site (κ : Amplitudes) (hκ : ∀ k, ShiftEigen (κ k))
    {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
    (unique : ((ls++rs).map OldSite.id).Nodup) (i : Fin ls.length) (v out : Wire → Bool) :
    ResourceBranch κ (left (ls.get i) none) out (measuredColumn cut ls rs unique i v out) :=
  resource_from_column κ hκ _ _ _ (occupied cut ls rs unique i v out)

def resourceScalar (κ : Amplitudes) (k : ℕ) (l : SiteCompiler.Left Wire (k+1))
    (r : Wire → Bool) (μ : Data (k+1)) :=
  let off := r ∘ l.flip
  let norm := scale^(2*(k+1)) * scale^(k+1)
  let bra := fun m : SignResource.Rows k => l.oneHotBra (maskPositions _ m.val) r
  norm * (character (SignResource.flipWord off μ) (r ∘ l.z) * character off (r ∘ l.exit)) *
    overlap (κ k) bra

theorem resource_row (κ : Amplitudes) (k : ℕ) (l : SiteCompiler.Left Wire (k+1))
    (r : Wire → Bool) (M : Matrix (k+1)) (h : ResourceBranch κ l r M)
    (μ d m : Data (k+1)) (off : ∀ i, r (l.flip i) = xor (μ i) (d i))
    (terminal : ∀ i, m i = eval (l.corrected i) r) :
    ResourceRow κ μ (r ∘ l.z) d m M := by
  refine ⟨resourceScalar κ k l r μ,fun e => ?_⟩
  let x := fun i => xor (e i) (d i)
  rcases eq : List.ofFn x with _|⟨c,cs⟩
  · have size := congrArg List.length eq
    simp at size
  · have size : k = cs.length := Nat.succ.inj (by simpa only [List.length_ofFn,List.length_cons] using congrArg List.length eq)
    subst k
    have get : (c::cs).get = x := by
      funext i
      change (c::cs)[i.val] = _
      rw [getElem_congr_coll eq.symm,List.getElem_ofFn]
      rfl
    have align : SignResource.flipWord (SignResource.flipWord (c::cs).get (r ∘ l.flip)) μ = e := by
      rw [get]
      funext i
      change xor (xor (xor (e i) (d i)) (r (l.flip i))) (μ i) = e i
      rw [off]
      cases e i <;> cases d i <;> cases μ i <;> rfl
    have all : (c::cs).all id = Paper.Composition.RoundState.coordAll x := by
      rw [←eq,List.ofFn_eq_map,List.all_map]
      rfl
    have sample := h c cs rfl μ
    dsimp only at sample
    rw [align,all,get] at sample
    simp only [List.length_cons] at sample
    change _ = resourceScalar κ cs.length l r μ * (phase (Paper.Composition.RoundState.coordAll x) * character x m)
    have sh : SignResource.flipWord e μ = Paper.Composition.RoundState.xorShift μ e := rfl
    rw [funext terminal]
    simpa only [resourceScalar,OrderedData.walsh,Seed.Native.Spatial.walsh,sh] using sample

end Left

namespace Right

/-- Local routed right readout with an arbitrary signed-shift resource. -/
def ResourceBranch (κ : Amplitudes) {n : ℕ} (r : SiteCompiler.Right Wire n)
    (v : Wire → Bool) (M : Matrix n) : Prop :=
  ∀ b : Bool, ∀ bs : List Bool, ∀ arity : n = bs.length+1,
    let R : SiteCompiler.Right Wire (bs.length+1) := arity ▸ r
    let K : Matrix (bs.length+1) := arity ▸ M
    let bits := b :: bs
    let off := fun i => eval (R.predicates i) v
    let z := v ∘ R.z
    let d := v ∘ R.exit
    ∀ μ : Data (bs.length+1),
      let e := SignResource.flipWord (SignResource.flipWord bits.get off) μ
      let a := SignResource.flipWord e μ
      let norm := scale^(2*(bs.length+1)) * scale^(bs.length+1)
      let bra := fun m : SignResource.Rows bs.length => R.oneHotBra (maskPositions _ m.val) v
      let records := ∏ m : SignResource.Rows bs.length, RightReadout.totalGain R (maskPositions _ m.val) v *
        RightReadout.phaseRecord R (maskPositions _ m.val) v
      (∑ q : Locations (bs.length+1), K a q * (scale^(bs.length+1) * character e z *
        resourceEntry κ (bs.length+1) a q)) =
        records * ((norm * (character (SignResource.flipWord off μ) z * character off d) *
          overlap (κ bs.length) bra) *
          (phase (bits.all id) * character bits.get (fun j => eval (R.corrected j) v)))

theorem resource_from_column (κ : Amplitudes) (hκ : ∀ k, ShiftEigen (κ k))
    (r : SiteCompiler.Right Wire n) (v : Wire → Bool) (M : Matrix n)
    (col : ∀ a q, M a q = coefficient a (v ∘ r.exit) * ∏ m, genericBranch r (maskPositions _ m.val) v (q m)) :
    ResourceBranch κ r v M := by
  intro b bs arity
  subst n
  dsimp only
  intro μ
  have eq := Efficient.Factory.right_physical_branch b bs (κ bs.length) (hκ bs.length) r v μ
  dsimp only at eq
  rw [←eq]
  apply Finset.sum_congr rfl
  intro q _
  rw [col, Efficient.Factory.connect_basis]
  have native (m : LiveMask (bs.length+1)) : genericBranch r (maskPositions _ m.val) v (q m) =
      RightReadout.branch r (maskPositions _ m.val) v (q m) := by
    simp only [genericBranch,RightReadout.branch,genericRead_correct]
  simp only [native]
  have c (a d : Data (bs.length+1)) : coefficient a d = scale^(bs.length+1) * character a d := by
    simp [coefficient,character,Finset.prod_mul_distrib]
  rw [c]
  simp only [resourceEntry]
  change _ = _ * (scale^_ * _ * _ * siteState _ (SignResource.physicalWord _ _ _))
  rw [two_mul (bs.length+1),pow_add]
  simp only [List.length_cons]
  ring

theorem resource_site (κ : Amplitudes) (hκ : ∀ k, ShiftEigen (κ k))
    {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)
    (v : Wire → Bool) :
    ResourceBranch κ (spec cut ls rs i) v (measuredColumn cut ls rs i v) := by
  apply resource_from_column κ hκ
  intro a q
  rw [measuredColumn,sign_loaded]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro m _
  exact nativeMask_eq cut ls rs i (maskId _ m) v (q m)

def resourceScalar (κ : Amplitudes) (k : ℕ) (r : SiteCompiler.Right Wire (k+1))
    (v : Wire → Bool) (μ : Data (k+1)) :=
  let off := fun i => eval (r.predicates i) v
  let norm := scale^(2*(k+1)) * scale^(k+1)
  let bra := fun m : SignResource.Rows k => r.oneHotBra (maskPositions _ m.val) v
  let records := ∏ m : SignResource.Rows k, RightReadout.totalGain r (maskPositions _ m.val) v *
    RightReadout.phaseRecord r (maskPositions _ m.val) v
  records * (norm * (character (SignResource.flipWord off μ) (v ∘ r.z) * character off (v ∘ r.exit)) *
    overlap (κ k) bra)

theorem resource_row (κ : Amplitudes) (k : ℕ) (r : SiteCompiler.Right Wire (k+1))
    (v : Wire → Bool) (M : Matrix (k+1)) (h : ResourceBranch κ r v M)
    (μ d m : Data (k+1)) (off : ∀ i, eval (r.predicates i) v = xor (μ i) (d i))
    (terminal : ∀ i, m i = eval (r.corrected i) v) :
    ResourceRow κ μ (v ∘ r.z) d m M := by
  refine ⟨resourceScalar κ k r v μ,fun e => ?_⟩
  let x := fun i => xor (e i) (d i)
  rcases eq : List.ofFn x with _|⟨c,cs⟩
  · have size := congrArg List.length eq
    simp at size
  · have size : k = cs.length := Nat.succ.inj (by simpa only [List.length_ofFn,List.length_cons] using congrArg List.length eq)
    subst k
    have get : (c::cs).get = x := by
      funext i
      change (c::cs)[i.val] = _
      rw [getElem_congr_coll eq.symm,List.getElem_ofFn]
      rfl
    have align : SignResource.flipWord (SignResource.flipWord (c::cs).get (fun i => eval (r.predicates i) v)) μ = e := by
      rw [get]
      funext i
      change xor (xor (xor (e i) (d i)) (eval (r.predicates i) v)) (μ i) = e i
      rw [off]
      cases e i <;> cases d i <;> cases μ i <;> rfl
    have all : (c::cs).all id = Paper.Composition.RoundState.coordAll x := by
      rw [←eq,List.ofFn_eq_map,List.all_map]
      rfl
    have sample := h c cs rfl μ
    dsimp only at sample
    rw [get] at align
    simp only [List.length_cons] at align
    simp only [List.length_cons,all,get] at sample
    rw [align] at sample
    change _ = resourceScalar κ cs.length r v μ * (phase (Paper.Composition.RoundState.coordAll x) * character x m)
    have sh : SignResource.flipWord e μ = Paper.Composition.RoundState.xorShift μ e := rfl
    rw [funext terminal]
    simpa only [resourceScalar,OrderedData.walsh,Seed.Native.Spatial.walsh,sh,mul_assoc] using sample

end Right

end
end DepthReduction.Pairing.Preparation.SiteReadout

namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit OrderedData OccurrenceGraph Paper.Composition RoundLayout Preparation SiteReadout SlotSupport
open Paper.Composition.RoundState (xorShift)
noncomputable section
set_option synthInstance.maxSize 4096

private theorem left_resourceRow (κ : Amplitudes) {n : ℕ} (pos : 0 < n)
    (l : SiteCompiler.Left Wire n) (r : Wire → Bool) (M : Left.Matrix n)
    (h : Left.ResourceBranch κ l r M) (μ d m : Left.Data n)
    (off : ∀ i, r (l.flip i) = xor (μ i) (d i)) (terminal : ∀ i, m i = eval (l.corrected i) r) :
    ResourceRow κ μ (r ∘ l.z) d m M := by
  cases n with
  | zero => omega
  | succ k => exact Left.resource_row κ k l r M h μ d m off terminal

private theorem right_resourceRow (κ : Amplitudes) {n : ℕ} (pos : 0 < n)
    (l : SiteCompiler.Right Wire n) (r : Wire → Bool) (M : Right.Matrix n)
    (h : Right.ResourceBranch κ l r M) (μ d m : Right.Data n)
    (off : ∀ i, eval (l.predicates i) r = xor (μ i) (d i)) (terminal : ∀ i, m i = eval (l.corrected i) r) :
    ResourceRow κ μ (r ∘ l.z) d m M := by
  cases n with
  | zero => omega
  | succ k => exact Right.resource_row κ k l r M h μ d m off terminal

private theorem left_resource_transport (κ : Amplitudes) {A : Type} {x y : OldSite A}
    (eq : x = y) (r : Wire → Bool) (M : Left.Matrix y.axes.length)
    (h : Left.ResourceBranch κ (left y none) r M) :
    Left.ResourceBranch κ (left x none) r (transportedColumn eq M) := by
  subst y
  exact h

private theorem right_resource_transport (κ : Amplitudes) {A : Type} [DecidableEq A]
    (cut : A → Bool) (ls : List (OldSite A)) {x y : OldSite A} (eq : x = y)
    (r : Wire → Bool) (M : Right.Matrix y.axes.length)
    (h : Right.ResourceBranch κ (right cut ls y) r M) :
    Right.ResourceBranch κ (right cut ls x) r (transportedColumn eq M) := by
  subst y
  exact h

private theorem scale_resourceRow (κ : Amplitudes) {n : ℕ} {μ z d m : Left.Data n} {M : Left.Matrix n}
    (w : ℂ) (h : ResourceRow κ μ z d m M) :
    ResourceRow κ μ z d m (fun a p => M a p * w) := by
  obtain ⟨c,h⟩ := h
  refine ⟨c*w,fun e => ?_⟩
  calc _ = (∑ q, M (xorShift μ e) q * (walsh e z * resourceEntry κ _ (xorShift μ e) q)) * w := by
         rw [Finset.sum_mul]
         exact Finset.sum_congr rfl fun _ _ => by ring
       _ = _ := by rw [h]; ring

variable (s : RoundState) (r : s.fresh.Wire → Bool)
local notation "P" => s.chain.banks
local notation "R" => record s r

set_option maxHeartbeats 1000000 in
/-- The actual emitted block column gives a signed row at each old site. -/
theorem occurrence_resource (κ : Amplitudes) (hκ : ∀ k, Efficient.Factory.ShiftEigen (κ k))
    (positive : ∀ v : Site P, 0 < (term P v).length)
    (good : FixedTranscript.supported s r) (locality : CutLocal P s.chain.cut)
    (agree : slotsConsistent s r) (v : Site P) :
    ResourceRow κ (sourceOutcome s r v) (probeOutcome s r v) (s.rowOffset r v) (s.rowControl r v)
      (occurrenceColumn s r v) := by
  obtain ⟨⟨b,i|i⟩,rfl⟩ := occurrence_surjective P v
  · rw [occurrenceColumn_forward]
    let v := occurrenceOf P ⟨b,.inl i⟩
    have labels := left_row s r b v rfl
    apply left_resourceRow κ (positive v) (left (oldSite P v) none) R
    · exact left_resource_transport κ (bankOccurrence_old P i) R _
        (Left.resource_site κ hκ (crossing s b) (lefts s b) (rights s b) (sites_distinct s b) i R R)
    · intro j
      exact (labels j good locality).2 none (by simp [destinations])
    · intro j
      exact (labels j good locality).1
  · rw [occurrenceColumn_forward]
    let v := occurrenceOf P ⟨b,.inr i⟩
    let M := Right.measuredColumn (crossing s b) (lefts s b) (rights s b) i R
    let eq := bankOccurrence_old P i
    have labels := right_row s r b v rfl
    have col := right_resource_transport κ (crossing s b) (lefts s b) eq R M
      (Right.resource_site κ hκ (crossing s b) (lefts s b) (rights s b) i R)
    have native := right_resourceRow κ (positive v) _ R _ col _ _ _
      (fun j => (labels j good locality (agree b)).2.2)
      (fun j => (labels j good locality (agree b)).1)
    have transport {x y : OldSite s.chain.Name} (h : x = y) (A : Right.Matrix y.axes.length) (w : ℂ) :
        transportedColumn h (fun a p => A a p * w) = (fun a p => transportedColumn h A a p * w) := by
      subst y
      rfl
    change ResourceRow κ _ _ _ _ (transportedColumn eq (fun a p => M a p * spectator s b i))
    rw [transport]
    exact scale_resourceRow κ _ native

/-- The Bell and site contraction of a tuple superposition with independent
one-hot Choi resource coefficients and the physical pair readout. -/
def resourceCoefficient (κ : Amplitudes) (c : s.ProbeControls) : ℂ :=
  globalScale s r * ∑ t : SignTuples P,
    (∏ v : Site P, walshPair s r c v (t v).1 * resourceEntry κ (term P v).length (t v).1 (t v).2) *
      readSites s r (tupleWord s t)

/-- A catalyst obeying the shift law gives the same chronological Fourier row
in every transcript of the generated pair readout. -/
theorem resource_coefficient (κ : Amplitudes) (hκ : ∀ k, Efficient.Factory.ShiftEigen (κ k))
    (positive : ∀ v : Site P, 0 < (term P v).length) (locality : CutLocal P s.chain.cut) :
    ∃ weight : ℂ, ∀ c : s.ProbeControls,
      resourceCoefficient s r κ c = weight * ∏ v : Site P, s.rowCoefficient r v (c v) := by
  classical
  by_cases keep : FixedTranscript.supported s r ∧ slotsConsistent s r
  · choose w rows using occurrence_resource s r κ hκ positive keep.1 locality keep.2
    refine ⟨globalScale s r * (∏ v : Site P, w v * readNormalization (s.rowOffset r v) (s.rowControl r v)),
      fun c => ?_⟩
    unfold resourceCoefficient
    rw [mul_assoc]
    congr 1
    calc
      _ = ∑ t : SignTuples P, ∏ v : Site P,
          walsh (c v) (xorShift (sourceOutcome s r v) (t v).1) *
          walsh (xorShift (sourceOutcome s r v) (t v).1) (probeOutcome s r v) *
          resourceEntry κ (term P v).length (t v).1 (t v).2 *
          occurrenceColumn s r v (t v).1 (t v).2 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [product_occurrence_columns,← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro v _
        simp only [walshPair,source_outcome_eq,probe_outcome_eq]
      _ = _ := s.choi_position_coefficient r c (fun v => Left.Locations (term P v).length)
        (sourceOutcome s r) (probeOutcome s r)
        (fun v => resourceEntry κ (term P v).length) (occurrenceColumn s r) w rows
  · refine ⟨0,fun c => ?_⟩
    simp [resourceCoefficient,globalScale,keep]

/-- Specializing the resource coefficient to the paper state recovers the
already verified native pass coefficient. -/
theorem resource_coefficient_paper (c : s.ProbeControls) :
    resourceCoefficient s r Efficient.Factory.paperAmplitude c = s.nativeCoefficient r c := by
  rw [coefficient_walsh]
  simp only [resourceCoefficient,resourceEntry_paper,physicalSignEntry_tuple]

end
end DepthReduction.Pairing.BlockResidual
