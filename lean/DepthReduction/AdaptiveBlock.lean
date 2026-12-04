module

public import DepthReduction.AdaptiveEdges
public import DepthReduction.BlockExternal

/-! # The physical adaptive contraction of an emitted pairing block

Fix the preceding bank's readouts, and allow all local raw samples and slot
copies to vary. Each emitted graph weight is evaluated on those named wires
before the Fourier readout. This gives the adaptive matching path sum on
the original unslotted resource, including the internal Bell selectors.
-/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.Adaptive
open Bank Circuit Slots Junction Shear SlotSupport External
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

/-- The basis components which belong to the graph and its slot encoding. -/
def readWire : Wire → Prop
  | .early .. | .dataExit .. | .lateBell .. | .station .. | .probeExit .. => True
  | _ => False

private theorem read_raw (q : PaperRaw cut ls rs) : readWire (paperName cut ls rs q) := by
  rcases q with (l|z)|e
  · obtain ⟨sw,hs,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp l.property)
    obtain ⟨ab,he,hw⟩ := List.mem_flatMap.mp hm
    obtain ⟨r,hr,hsw⟩ := List.mem_flatMap.mp hs
    obtain ⟨sub,_,hsub⟩ := List.mem_flatMap.mp hsw
    obtain ⟨ij,_,hij⟩ := List.mem_flatMap.mp hsub
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hij
    obtain ⟨⟨v,hop⟩,hh,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨a,k⟩,_,eq⟩ := List.mem_map.mp hh
    cases eq
    obtain ⟨rail,_,pair⟩ := List.mem_flatMap.mp he
    obtain ⟨p,_,eq⟩ := List.mem_flatMap.mp pair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at eq hw
    change readWire l.val
    rcases eq with rfl|rfl <;> rcases hw with hw|hw <;> rw [hw] <;> trivial
  · change readWire z.val
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp z.property).1 with h|h
    · obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
      have pos : ∀ {k} (f : List (Fin k) → ℕ → Wire), (∀ sub j, readWire (f sub j)) →
          e ∈ bellEdges k f → readWire z.val := by
        intro k f all hf
        obtain ⟨sub,_,hh⟩ := List.mem_flatMap.mp hf
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hh
        rcases (by simpa using hw : z.val = _ ∨ z.val = _) with h|h <;> rw [h] <;> apply all
      rcases List.mem_append.mp he with l|r
      · obtain ⟨_,_,hs⟩ := List.mem_flatMap.mp l; exact pos _ (by intros; trivial) hs
      obtain ⟨r,_,hh⟩ := List.mem_flatMap.mp r
      rcases List.mem_append.mp hh with main|path
      · exact pos _ (by intros; trivial) main
      obtain ⟨path,hp,hh⟩ := List.mem_flatMap.mp path
      obtain ⟨sub,_,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨ij,_,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hh with hop|ex
      · obtain ⟨⟨v,h⟩,hm,hop⟩ := List.mem_flatMap.mp hop
        obtain ⟨⟨a,k⟩,_,eq⟩ := List.mem_map.mp hm; cases eq
        obtain ⟨rail,_,hp⟩ := List.mem_flatMap.mp hop
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
        rcases (by simpa using hw : z.val = _ ∨ z.val = _) with h|h <;> rw [h] <;> trivial
      · obtain rfl := List.mem_singleton.mp ex
        rcases (by simpa using hw : z.val = _ ∨ z.val = _) with h|h <;> rw [h] <;> trivial
    · have ex (s : OldSite A) (h : z.val ∈ exitNames s) : readWire z.val := by
        obtain ⟨i,_,eq⟩ := List.mem_map.mp h; rw [←eq]; trivial
      rcases List.mem_append.mp (List.mem_toFinset.mp h) with ds|hs
      · rcases List.mem_append.mp ds with l|r
        · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp l
          rcases List.mem_append.mp h with h|h
          · exact ex _ h
          obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
          obtain ⟨j,_,eq⟩ := List.mem_map.mp h; rw [←eq]; trivial
        · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp r; exact ex _ h
      · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hs
        obtain ⟨r,_,h⟩ := List.mem_flatMap.mp hp
        obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨ij,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        obtain ⟨rail,_,hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨j,_,eq⟩ := List.mem_map.mp hm; rw [←eq]; trivial
  · change readWire e.val
    obtain ⟨sw,_,h⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp e.property)
    generalize sw.control = w at h
    cases w <;> simp [tap] at h
    all_goals rw [←h]; trivial

theorem named_read (q : PaperRaw cut ls rs ⊕ Port cut ls rs) : readWire (names cut ls rs q) := by
  cases q with
  | inl q => exact read_raw cut ls rs q
  | inr p =>
    have keep (w : Wire) (d : SiteId) : readWire (toDestination w d) = readWire w := by cases w <;> rfl
    exact (keep _ _).symm ▸ read_raw cut ls rs p.1

/-- A coherent basis sample on the allocated bits of the block, with
everything else read from the incoming valuation. -/
noncomputable def sample (v : Wire → Bool) (x : PaperRaw cut ls rs ⊕ Port cut ls rs → Bool) (w : Wire) : Bool := by
  classical
  exact if h : ∃ q, names cut ls rs q = w then x h.choose else v w

theorem sample_named (I : Interface cut ls rs d a) (v : Wire → Bool) (x : PaperRaw cut ls rs ⊕ Port cut ls rs → Bool) :
    sample cut ls rs v x ∘ names cut ls rs = x := by
  funext q
  have h : ∃ p, names cut ls rs p = names cut ls rs q := ⟨q,rfl⟩
  simp [sample,h,all_names_injective I h.choose_spec]

private theorem sample_fixed (v : Wire → Bool) (x : PaperRaw cut ls rs ⊕ Port cut ls rs → Bool)
    (w : Wire) (h : ¬readWire w) : sample cut ls rs v x w = v w := by
  unfold sample; split <;> rename_i found
  · obtain ⟨p,rfl⟩ := found; exact False.elim (h (named_read cut ls rs p))
  · rfl

theorem names_cut (j : ℕ) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j)
    (q : PaperRaw cut ls rs ⊕ Port cut ls rs) : nextCut (j+1) (names cut ls rs q) := by
  obtain ⟨s,hs,eq⟩ := name_owner cut ls rs q
  have r := named_read cut ls rs q
  change owner (names cut ls rs q) = s.id at eq
  generalize names cut ls rs q = w at eq r ⊢
  have st := (congrArg (fun id => SiteId.bank id / 2) eq).trans (same s hs)
  cases w <;> simp_all [readWire,nextCut,owner]

theorem sample_prior (j : ℕ) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j)
    (v : Wire → Bool) (x : PaperRaw cut ls rs ⊕ Port cut ls rs → Bool) (w : Wire)
    (prior : ∀ k, nextCut k w → k=j) : sample cut ls rs v x w = v w := by
  unfold sample
  split
  · rename_i found; obtain ⟨p,rfl⟩ := found
    have := prior _ (names_cut cut ls rs j same p)
    omega
  · rfl

theorem label_sample (j : ℕ) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j)
    (outer : A → Bool) (prev : Block A) (old : PrevAt j prev) (v : Wire → Bool)
    (x : PaperRaw cut ls rs ⊕ Port cut ls rs → Bool) (s : OldSite A) (i : Fin s.axes.length) :
    leftLabel outer prev.outgoing s i (sample cut ls rs v x) = leftLabel outer prev.outgoing s i v := by
  unfold leftLabel
  rw [sample_fixed cut ls rs v x (.source s.id i) (by simp [readWire])]
  apply congrArg (xor _)
  apply congrArg parity
  apply List.map_congr_left
  intro f hf
  obtain ⟨p,hp,hi⟩ := List.mem_flatMap.mp hf
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  exact Fourier.eval_fixed (old.1 p hp k) _ _ (sample_prior cut ls rs j same v x)

theorem controls_sample (j : ℕ) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j)
    (outer : A → Bool) (prev : Block A) (old : PrevAt j prev) (v : Wire → Bool)
    (x : PaperRaw cut ls rs ⊕ Port cut ls rs → Bool) :
    controls outer ls rs prev.outgoing (sample cut ls rs v x) = controls outer ls rs prev.outgoing v := by
  funext w; simp only [controls,label_sample cut ls rs j same outer prev old]
  simp only [sample_fixed cut ls rs v x (.source _ _) (by simp [readWire]),
    sample_fixed cut ls rs v x (.pauliZ _ _) (by simp [readWire])]


def externalBit (cut outer : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (v z : Wire → Bool) :=
  xor (leftChoices ls (fun s i => leftLabel outer prev s i v)
    (fun s sub i => z (.early s.id (sub.map Fin.val) i none)))
    (PreparationGraph.bit (selected (blockSwitches cut ls rs) (controls outer ls rs prev v)) z)

theorem sampled_graph (j : ℕ) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j)
    (outer : A → Bool) (prev : Block A) (old : PrevAt j prev) (I : Interface cut ls rs d a)
    (v : Wire → Bool) (x : PaperRaw cut ls rs ⊕ Port cut ls rs → Bool) :
    let rows := (makeBlock outer cut ls rs prev.outgoing).rows
    let src := fun p : Port cut ls rs => p.1
    Fourier.graph rows (sample cut ls rs v x) = externalBit cut outer ls rs prev.outgoing v
      (physicalWord cut ls rs (movePaper cut ls rs (merge src x))) := by
  dsimp only
  rw [physical_graph outer cut ls rs prev.outgoing I.leftUnique]
  simp only [mergedWord,sample_named cut ls rs I,label_sample cut ls rs j same outer prev old,
    controls_sample cut ls rs j same outer prev old,externalBit]

/-- The selected left one-hot matching uses precisely the parity of the
corrected incoming labels in its subset. -/
def flip (outer : A → Bool) (prev : Frames A) (v : Wire → Bool) (s : OldSite A) :=
  subsetFlip s (fun i => leftLabel outer prev s i v)

private theorem phase_add (a b : Bool) : phase (xor a b) = phase a * phase b := by
  cases a <;> cases b <;> norm_num [phase]

set_option synthInstance.maxSize 2048 in
/-- Contract the actual generated junction graph phase, slotted physical
graph preparation, and normalized Hadamard readouts for an arbitrary
incoming resource ket. Unsupported receiver copies vanish, and every
supported coefficient uses the adaptive graph at that measured record. -/
theorem native_block (j : ℕ) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j)
    (outer : A → Bool) (prev : Block A) (old : PrevAt j prev) (I : Interface cut ls rs d a)
    (v r : Wire → Bool) (ψ : Ket (PaperRaw cut ls rs)) :
    let src := fun p : Port cut ls rs => p.1
    let rows := (makeBlock outer cut ls rs prev.outgoing).rows
    let obs := r ∘ names cut ls rs
    let es := edges cut ls rs (flip outer prev.outgoing v)
      (fun w => xor (controls outer ls rs prev.outgoing v w) (tappedSwitch r w))
    run (parallel [SignedCube.uniformLayer] []) (fun z =>
      phase (Fourier.graph rows (sample cut ls rs v (z ∘ Sum.inl))) *
        run (slottedPaper cut ls rs) (cleanInput (cleanInput ψ)) z)
      (Sum.elim obs (fun _ => false)) =
      if agrees src obs then
        ∑ z : PaperRaw cut ls rs → Bool,
          phase (PreparationGraph.bit es (physicalWord cut ls rs z)) * ψ z * coefficient z (r ∘ paperName cut ls rs)
      else 0 := by
  dsimp only
  let ss := blockSwitches cut ls rs
  let ex := fun z => phase (externalBit cut outer ls rs prev.outgoing v (physicalWord cut ls rs z))
  simp only [sampled_graph cut ls rs j same outer prev old I]
  rw [slotted_contraction cut ls rs r ex ψ]
  split
  · apply Finset.sum_congr rfl; intro z _
    let word := physicalWord cut ls rs z
    let sc := controls outer ls rs prev.outgoing v
    have h := edges_toggle cut ls rs (flip outer prev.outgoing v) sc (tappedSwitch r) word
    apply congrArg (· * coefficient z (r ∘ paperName cut ls rs))
    rw [mul_assoc (ex z)]
    rw [←mul_assoc]
    apply congrArg (· * ψ z)
    change phase _ * phase _ = phase _
    rw [←phase_add,h,PreparationGraph.bit_append]
    apply congrArg phase
    change xor (xor (parity (ls.map fun s => leftDiff s (flip outer prev.outgoing v s) word)) (PreparationGraph.bit (selected ss sc) word))
      (xor (PreparationGraph.bit (defaultEdges cut ls rs) word) (PreparationGraph.bit (selected ss (tappedSwitch r)) word)) = _
    simp only [ss,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  · rfl

end DepthReduction.Pairing.Preparation.Adaptive
