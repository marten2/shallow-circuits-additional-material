module

public import DepthReduction.Efficient.ProbeSixFactoryColumns
public import DepthReduction.Efficient.ProbeSixJunctionRecords
public import DepthReduction.LeftSignContraction
public import DepthReduction.SignSitePorts

/-! # The left Bell branch on the numbered six-qubit round -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.Placement

open Bank Circuit Pairing RoundLayout SiteCompiler ProbeProgram
open Preparation Preparation.SiteReadout

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

abbrev NumberedLeft := (b : PairIndex ps) × Fin (leftSites ps b).length
abbrev leftBlockSite (s : NumberedLeft ps) : BlockSite ps := ⟨s.1,.inl s.2⟩
abbrev LeftLocal (s : NumberedLeft ps) := siteFiber ps cut (leftBlockSite ps s)

/-- Place the complete left exit and Bell register on the current physical round. -/
def leftPort (s : NumberedLeft ps) (p : LeftLocal ps cut s) : Physical ps cut :=
  oldWire ps cut (siteRaw ps cut (leftBlockSite ps s) p)

/-- The left registers can be placed in parallel on the numbered round. -/
def leftEmbedding : ((s : NumberedLeft ps) × LeftLocal ps cut s) ↪ Physical ps cut where
  toFun z := leftPort ps cut z.1 z.2
  inj' := by
    rintro ⟨⟨b,i⟩,p⟩ ⟨⟨c,j⟩,q⟩ eq
    have same := raw_inj ps cut (a₁ := ⟨leftBlockSite ps ⟨b,i⟩,p⟩)
      (a₂ := ⟨leftBlockSite ps ⟨c,j⟩,q⟩) ((oldWire ps cut).injective eq)
    have site : (⟨b,.inl i⟩ : BlockSite ps) = ⟨c,.inl j⟩ := congrArg Sigma.fst same
    obtain rfl : b = c := congrArg Sigma.fst site
    obtain rfl : i = j := Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp site).2)
    obtain rfl : p = q := eq_of_heq (Sigma.mk.inj_iff.mp same).2
    rfl

private def leftName : Wire → Prop
  | .early _ _ _ none | .dataExit _ _ none => True
  | _ => False

private theorem raw_left_name (s : NumberedLeft ps) (p : LeftLocal ps cut s) :
    leftName (paperName (innerCut ps cut s.1) (leftSites ps s.1) (rightSites ps s.1) p.val) := by
  let e := leftLayout (innerCut ps cut s.1) (leftSites ps s.1) (rightSites ps s.1) (bothUnique ps cut s.1) s.2
  obtain ⟨w,rfl⟩ := e.surjective p
  change leftName (paperName (innerCut ps cut s.1) (leftSites ps s.1) (rightSites ps s.1)
    (signPorts (innerCut ps cut s.1) (leftSites ps s.1) (rightSites ps s.1) (.inl s.2) w).val)
  rw [signPorts_name (innerCut ps cut s.1) (leftSites ps s.1) (rightSites ps s.1) (.inl s.2) w]
  cases w <;> trivial

private theorem left_port_named (s : NumberedLeft ps) (p : LeftLocal ps cut s) :
    ∃ w : Placement.Named ps cut, leftPort ps cut s p = .inl (.inl w) ∧ leftName w.val := by
  let w := RoundLayout.block ps cut ⟨s.1,.inl p.val⟩
  exact ⟨⟨w.val, Finset.mem_union_left _ w.property⟩, rfl, raw_left_name ps cut s p⟩

/-- On the left register, a named output is read on the same physical bit. -/
theorem value_left_port (x : Physical ps cut → Bool) (s : NumberedLeft ps) (p : LeftLocal ps cut s) :
    value ps cut x (paperName (innerCut ps cut s.1) (leftSites ps s.1) (rightSites ps s.1) p.val) =
      x (leftPort ps cut s p) := by
  let q := RoundLayout.block ps cut ⟨s.1,.inl p.val⟩
  have live : paperName (innerCut ps cut s.1) (leftSites ps s.1) (rightSites ps s.1) p.val ∈ names ps cut :=
    Finset.mem_union_left _ q.property
  rw [value, dite_eq_left live]
  rfl

/-- The left Bell register is separate from the receiving masks. -/
theorem left_port_outside_masks (s : NumberedLeft ps) (p : LeftLocal ps cut s) :
    leftPort ps cut s p ∉ Set.range (maskPort ps cut) := by
  obtain ⟨l,placed,hl⟩ := left_port_named ps cut s p
  rintro ⟨q,eq⟩
  obtain ⟨r,mask,named⟩ := maskPort_named ps cut q
  rw [mask, placed] at eq
  have same : r.val = l.val := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
  rw [← same, named] at hl
  exact hl

private theorem left_port_outside_detector (s : NumberedLeft ps) (p : LeftLocal ps cut s) :
    leftPort ps cut s p ∉ Set.range (embed ps cut) := by
  obtain ⟨l,placed,hl⟩ := left_port_named ps cut s p
  rintro ⟨⟨j,(c|r)|w⟩,eq⟩
  · rw [embed_selector, placed] at eq
    cases eq
  · rw [embed_port, placed] at eq
    have same : name ps cut j r = l.val := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
    rw [← same] at hl
    exact hl
  · rw [embed_work, placed] at eq
    cases eq

private theorem data_inside_masks (g : RoundGroup ps) (side : Bool) :
    dataPort ps cut g side ∈ Set.range (maskPort ps cut) := by
  obtain ⟨b,i,m,sw⟩ := g
  obtain ⟨e,rfl⟩ := (Preparation.SiteReadout.Right.swapEquiv (rightSites ps b) i m).surjective sw
  exact ⟨⟨⟨b,i,m⟩,RightReadout.endpoint e side⟩,maskPort_endpoint ps cut ⟨b,i,m⟩ e side⟩

/-- The left Bell row reads only spectator coordinates of the right detector. -/
def leftSpectator (s : NumberedLeft ps) (p : LeftLocal ps cut s) : OutsideMasks ps cut :=
  ⟨⟨leftPort ps cut s p, by exact left_port_outside_detector ps cut s p, by
    rintro ⟨⟨g,b⟩,eq⟩
    exact left_port_outside_masks ps cut s p (eq ▸ data_inside_masks ps cut g b)⟩,
    left_port_outside_masks ps cut s p⟩

/-- The physical left input word of an occupied factory tuple. -/
theorem placed_left_assignment (t : SignTuples ps) (s : NumberedLeft ps) :
    let u := localTuple ps t (leftBlockSite ps s)
    placedSampleWord ps cut t ∘ leftPort ps cut s =
      Left.assignment (innerCut ps cut s.1) (leftSites ps s.1) (rightSites ps s.1)
        (bothUnique ps cut s.1) s.2 (u.1,fun m p => decide ((p.val : ZMod _) = u.2 m)) := by
  intro u
  have sample : placedSampleWord ps cut t ∘ leftPort ps cut s =
      RoundLayout.column ps cut (leftBlockSite ps s) u := by
    rw [← sampled_column ps cut t (leftBlockSite ps s)]
    funext p
    change placedSampleWord ps cut t (oldWire ps cut (siteRaw ps cut (leftBlockSite ps s) p)) = _
    rw [placedSampleWord, (oldWire ps cut).injective.extend_apply]
    rfl
  exact sample.trans (left_column ps cut s.1 s.2 u)

/-- Evaluate the adaptive left Bell row and the preceding odd-endpoint
basis changes on a word from the physical left spectator coordinates. -/
def leftDetectorRow (s : NumberedLeft ps) (v out : Wire → Bool) (x : LeftLocal ps cut s → Bool) : ℂ :=
  let k := innerCut ps cut s.1
  let ls := leftSites ps s.1
  let rs := rightSites ps s.1
  ∑ z, row k ls rs v out (.inl s.2) z * CutKernel.entries (Left.prePorts k ls rs s.2) x z

/-- On the actual factory input, the left column has its exact normalized
exit and adaptive Bell row. -/
theorem placed_left_column (t : SignTuples ps) (s : NumberedLeft ps) (v out : Wire → Bool) :
    let u := localTuple ps t (leftBlockSite ps s)
    leftDetectorRow ps cut s v out (placedSampleWord ps cut t ∘ leftPort ps cut s) =
      Left.measuredColumn (innerCut ps cut s.1) (leftSites ps s.1) (rightSites ps s.1)
        (bothUnique ps cut s.1) s.2 v out u.1 u.2 := by
  intro u
  rw [placed_left_assignment ps cut t s]
  rfl

/-- Read the left row on its spectator coordinates. Its amplitude is the
normalized product of the exit coefficient and the occupied Bell factors. -/
theorem left_spectator_column (t : SignTuples ps) (s : NumberedLeft ps) (v out : Wire → Bool) :
    let u := localTuple ps t (leftBlockSite ps s)
    let l := left ((leftSites ps s.1).get s.2) none
    let θ : OutsideMasks ps cut → Bool := fun w => placedSampleWord ps cut t w.val.val
    leftDetectorRow ps cut s v out (fun p => θ (leftSpectator ps cut s p)) =
      SlotSupport.coefficient u.1 (out ∘ l.exit) *
        ∏ m, Catalyst.SignResource.rawLeft l out m (u.2 m) := by
  intro u l θ
  change leftDetectorRow ps cut s v out (placedSampleWord ps cut t ∘ leftPort ps cut s) = _
  rw [placed_left_column ps cut t s v out]
  exact Left.occupied (innerCut ps cut s.1) (leftSites ps s.1) (rightSites ps s.1)
    (bothUnique ps cut s.1) s.2 v out u.1 u.2


private theorem transport_write_support (src dst : List (Junction.Row Wire)) (v out : Wire → Bool)
    (targets : Pairing.Fourier.targetNames src = Pairing.Fourier.targetNames dst)
    (labels : Junction.Fourier.labels id src v = Junction.Fourier.labels id dst v)
    (support : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Pairing.Fourier.targetNames src)) src v) :
    out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Pairing.Fourier.targetNames dst)) dst v := by
  funext w
  have src_member : w.val ∈ Pairing.Fourier.targetNames src := targets.symm ▸ w.property
  have at_write : out w.val = Junction.Fourier.labels id src v w.val :=
    congrFun support (⟨w.val,src_member⟩ : Pairing.Fourier.Target src)
  exact at_write.trans (congrFun labels w.val)

/-- The left matching in the optimized Junction is selected by the same
occupied-subset parity as the native left Bell row. -/
theorem six_left_matching_selector (outer inner : A → Bool) (ls rs : List (OldSite A))
    (prev : Frames A) (unique : ((ls ++ rs).map OldSite.id).Nodup) (v out : Wire → Bool)
    (writes : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Pairing.Fourier.targetNames (Efficient.block outer inner ls rs prev).rows))
      (Efficient.block outer inner ls rs prev).rows v)
    (s : OldSite A) (hs : s ∈ ls) (sub : List (Fin s.axes.length))
    (emitted : sub ∈ subsets s.axes.length) :
    External.subsetFlip s (fun i => External.leftLabel outer prev s i v) sub =
      (left s none).subsetFlip sub out := by
  have old_writes := transport_write_support _ _ v out (six_target_names outer inner ls rs prev)
    (six_fourier_labels id outer inner ls rs prev v) writes
  let f (i : Fin s.axes.length) := External.leftLabel outer prev s i v
  have write_value (i : Fin s.axes.length) : out (.write s.id i none) = f i :=
    Pairing.Fourier.left_destination outer inner ls rs prev unique v out s hs i none
      (List.mem_cons_self ..) old_writes
  have nd := (List.mem_sublists.mp (List.mem_filter.mp emitted).1).nodup (List.nodup_finRange _)
  have perm : ((List.finRange s.axes.length).filter sub.contains).Perm sub := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ (List.nodup_finRange _)) nd).mpr
    intro i
    simp
  change Junction.parity (((List.finRange s.axes.length).filter sub.contains).map f) =
    eval (sum (sub.map (fun i => lit (.write s.id i none)))) out
  simp only [Junction.eval_sum, List.map_map, Function.comp_def, eval_lit, write_value]
  exact (perm.map f).foldr_eq' (f := xor) (fun x _ y _ z => Bool.xor_left_comm y x z) false

end
end DepthReduction.Efficient.ProbeSix.Placement
