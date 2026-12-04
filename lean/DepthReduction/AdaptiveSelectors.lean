module

public import DepthReduction.AdaptiveBlock
public import DepthReduction.BlockControlValues

/-! # Recovering the adaptive graph from the physical measurement record -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.Adaptive
open Bank Slots Circuit Junction SiteCompiler Shear SlotSupport External
variable {A : Type} [DecidableEq A]

/-- Direct Bell Z readouts do not change basis at this cut. -/
def record (v out : Wire → Bool) (w : Wire) :=
  match w with
  | .pauliZ .. | .source .. => v w
  | _ => out w

private theorem ctl_off (outer : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A) (v : Wire → Bool)
    (w loc : Wire) (tapOn : tap w = some loc) : controls outer ls rs prev v w = false := by
  have neg : (∀ s i, writeTest s i w = false) ∧ ∀ s i, (w == .pauliZ s i) = false := by
    cases w <;> simp_all [tap,writeTest]
  have zero {ι : Type} (xs : List ι) : total xs (fun _ => false) = false := by
    induction xs with | nil => rfl | cons h t ih => exact (Bool.false_xor _).trans ih
  simp [controls,axesTotal,neg,zero]

theorem switch_record (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (v out : Wire → Bool) (unique : ((ls++rs).map OldSite.id).Nodup)
    (slots : agrees (fun p : Port cut ls rs => p.1) (out ∘ names cut ls rs))
    (writes : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Fourier.targetNames (makeBlock outer cut ls rs prev).rows)) (makeBlock outer cut ls rs prev).rows v)
    (sw : Switch) (hsw : sw ∈ blockSwitches cut ls rs) :
    xor (controls outer ls rs prev v sw.control) (tappedSwitch out sw.control) = record v out sw.control := by
  let P := fun w => w = sw.control →
    xor (controls outer ls rs prev v w) (tappedSwitch out w) = record v out w
  have localEq (w loc : Wire) (dst : SiteId) (h : w = sw.control)
      (ht : tap w = some loc) (hd : dst ∈ recipients cut ls rs loc)
      (address : toDestination loc dst = w) (notNative : record v out w = out w) : P w := by
    intro _
    have he : loc ∈ earlyNames (blockSwitches cut ls rs) :=
      List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨sw,hsw,h ▸ ht⟩)
    let q : PaperRaw cut ls rs := .inr ⟨loc,he⟩
    obtain ⟨i,eq⟩ := List.get_of_mem hd
    let p : Port cut ls rs := ⟨q,i⟩
    have named : portName cut ls rs p = w := (congrArg (toDestination loc) eq).trans address
    have repeated : out (portName cut ls rs p) = out loc := slots p
    rw [named] at repeated
    simp [tappedSwitch,ht,ctl_off outer ls rs prev v w loc ht,notNative,repeated]
  obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp hsw
  obtain ⟨sub,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨ij,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨idx,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨⟨w,hop⟩,hm,eq⟩ := List.mem_map.mp hs
  have addr : sw.control = w := congrArg Switch.control eq.symm
  obtain ⟨⟨u,k⟩,hu,e⟩ := List.mem_map.mp hm
  cases e
  have literal := List.fst_mem_of_mem_zipIdx hu
  let R := right cut ls r
  let term := (R.terms sub).get idx
  change w ∈ term at literal
  have ht : term ∈ R.terms sub := List.get_mem ..
  obtain ⟨axis,_,ct⟩ := List.mem_flatMap.mp ht
  change term ∈ inherited cut ls r axis at ct
  have derive : From P (inherited cut ls r axis) := by
    apply from_add
    · apply from_lit; intro _
      simpa [record,tappedSwitch,tap] using External.right_write outer cut ls rs prev v out unique r hr axis writes
    · apply from_rows
      intro q hpred
      obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hpred
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      obtain ⟨active,coord⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hi).2
      have contact : r.id ∈ slotReceivers cut p rs := List.mem_map.mpr ⟨r,List.mem_filter.mpr
        ⟨hr,List.any_eq_true.mpr ⟨r.axes[axis],List.getElem_mem _,Bool.and_eq_true_iff.mpr
        ⟨active,List.contains_iff_mem.mpr (of_decide_eq_true coord ▸ List.getElem_mem _)⟩⟩⟩,rfl⟩
      have receives : ∀ x, x = Wire.dataExit p.id i none ∨ (∃ s k, x = .early p.id s k none) →
          r.id ∈ recipients cut ls rs x := by
        rintro w (rfl|⟨b,k,rfl⟩) <;> exact List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp⟩,contact⟩
      apply from_left
      · intro _
        simpa [record,tappedSwitch,tap,left] using native_ctl outer ls rs prev v unique p hp i
      · intro h
        exact localEq _ _ r.id h rfl (receives _ (Or.inl rfl)) rfl rfl h
      · intro k _
        have hd : some r.id ∈ destinations cut p rs := List.mem_cons_of_mem _ (by
          simpa [destinations,slotReceivers,List.map_map] using
            (List.mem_map.mpr ⟨r.id,contact,rfl⟩ : some r.id ∈ (slotReceivers cut p rs).map some))
        simpa [left,tappedSwitch,tap,record] using External.left_write outer cut ls rs prev v out unique p hp k (some r.id) hd writes
      · intro b k h
        exact localEq _ _ r.id h rfl (receives _ (Or.inr ⟨_,_,rfl⟩)) rfl rfl h
  have answer := (derive term ct).2 w literal addr.symm
  rw [addr]; exact answer

private theorem word_flip (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (v out : Wire → Bool) (unique : ((ls++rs).map OldSite.id).Nodup)
    (writes : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Fourier.targetNames (makeBlock outer cut ls rs prev).rows)) (makeBlock outer cut ls rs prev).rows v)
    (s : OldSite A) (hs : s ∈ ls) (sub : List (Fin s.axes.length)) (hsub : sub ∈ subsets s.axes.length) :
    flip outer prev v s sub = parity (sub.map (fun (i : Fin s.axes.length) => out (.write s.id i none))) := by
  have nd := (List.mem_sublists.mp (List.mem_filter.mp hsub).1).nodup (List.nodup_finRange _)
  have perm : ((List.finRange s.axes.length).filter sub.contains).Perm sub := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ (List.nodup_finRange _)) nd).mpr
    intro i; simp
  have lab (i : Fin s.axes.length) : leftLabel outer prev s i v = out (.write s.id i none) :=
    (Fourier.left_destination outer cut ls rs prev unique v out s hs i none (List.mem_cons_self ..) writes).symm
  unfold flip subsetFlip
  simp only [lab]
  exact (perm.map _).foldr_eq' (f := xor) (fun x _ y _ z => Bool.xor_left_comm y x z) false

/-- The actual graph on a supported measurement record. -/
def recordedEdges (cut : A → Bool) (ls rs : List (OldSite A)) (v out : Wire → Bool) :=
  edges cut ls rs (fun s sub => parity (sub.map fun (i : Fin s.axes.length) => out (.write s.id i none))) (record v out)

theorem adaptive_record (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (v out : Wire → Bool) (unique : ((ls++rs).map OldSite.id).Nodup)
    (slots : agrees (fun p : Port cut ls rs => p.1) (out ∘ names cut ls rs))
    (writes : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Fourier.targetNames (makeBlock outer cut ls rs prev).rows)) (makeBlock outer cut ls rs prev).rows v) :
    edges cut ls rs (flip outer prev v) (fun w => xor (controls outer ls rs prev v w) (tappedSwitch out w)) =
      recordedEdges cut ls rs v out := by
  unfold recordedEdges edges
  apply congrArg₂ (· ++ ·)
  · apply List.flatMap_congr; intro s hs
    unfold bells
    apply List.flatMap_congr; intro sub hsub
    rw [word_flip outer cut ls rs prev v out unique writes s hs sub hsub]
  · apply List.flatMap_congr; intro s hs
    apply congrArg (_ ++ ·)
    apply List.flatMap_congr; intro r hr
    unfold routeEdges
    apply congrArg (· ++ _)
    apply List.flatMap_congr; intro ch hch
    have lift : routeSwitches r ⊆ blockSwitches cut ls rs := by
      intro sw hsw
      apply List.mem_flatMap.mpr ⟨s,hs,?_⟩
      rw [←routes_switches]
      exact List.mem_flatMap.mpr ⟨r,hr,hsw⟩
    let make (pair : Wire × ProbeProgram.Hop Wire) : Switch :=
      Switch.mk pair.1 ([false,true].flatMap fun b => (List.range (r.program.length+1)).flatMap fun j =>
        [(pair.2.incoming b j,pair.2.outgoing b j),(pair.2.incoming b j,pair.2.outgoing b ((j+1)%(r.program.length+1)))])
    have member : make ch ∈ routeSwitches r := List.mem_map.mpr ⟨ch,hch,rfl⟩
    exact congrArg (hopEdges ch.2 (r.program.length+1))
      (switch_record outer cut ls rs prev v out unique slots writes (make ch) (@lift (make ch) member))


set_option synthInstance.maxSize 2048 in
/-- The complete slotted physical graph kernel on a supported private-write
branch. Every fixed edge, selected Bell matching, station and accepting CZ
is evaluated using the actual measured literal on that branch. -/
theorem recorded_contraction (outer cut : A → Bool) (ls rs : List (OldSite A))
    (j : ℕ) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j)
    (prev : Block A) (old : PrevAt j prev) (I : Interface cut ls rs d a)
    (unique : ((ls++rs).map OldSite.id).Nodup) (v out : Wire → Bool)
    (writes : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Fourier.targetNames (makeBlock outer cut ls rs prev.outgoing).rows)) (makeBlock outer cut ls rs prev.outgoing).rows v)
    (ψ : Ket (PaperRaw cut ls rs)) :
    let src := fun p : Port cut ls rs => p.1
    let obs := out ∘ names cut ls rs
    run (parallel [SignedCube.uniformLayer] []) (fun z =>
      phase (Junction.Fourier.graph (makeBlock outer cut ls rs prev.outgoing).rows (sample cut ls rs v (z ∘ Sum.inl))) *
        run (slottedPaper cut ls rs) (cleanInput (cleanInput ψ)) z) (Sum.elim obs (fun _ => false)) =
      if agrees src obs then
        ∑ z : PaperRaw cut ls rs → Bool,
          phase (PreparationGraph.bit (recordedEdges cut ls rs v out) (physicalWord cut ls rs z)) *
            ψ z * coefficient z (out ∘ paperName cut ls rs)
      else 0 := by
  dsimp only
  rw [native_block cut ls rs j same outer prev old I]
  split
  · rename_i h; rw [adaptive_record outer cut ls rs prev.outgoing v out unique h writes]
  · rfl

end DepthReduction.Pairing.Preparation.Adaptive
