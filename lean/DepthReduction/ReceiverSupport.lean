module

public import DepthReduction.SlotSupport
public import DepthReduction.PrivateLabels
public import DepthReduction.PairingBranch

/-! # Incoming frame at a physical receiver

The slot encoder's repetition condition supplies each receiving site's
exit and early Bell records. The Fourier writes supply the local and remote
Bell flip bits. Together these identify the predicate actually read by every
right probe.
-/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SlotSupport
open Bank Circuit Junction SiteCompiler Branch

variable {W : Type} [DecidableEq W]

abbrev names (cut : W → Bool) (ls rs : List (OldSite W)) :=
  Sum.elim (paperName cut ls rs) (portName cut ls rs)

private theorem sourceOf (cut : W → Bool) (ls rs : List (OldSite W)) (p : Port cut ls rs) :
    Shear.tap (portName cut ls rs p) = some (paperName cut ls rs p.1) :=
  (port_specs cut ls rs (paperName cut ls rs p.1) p.2).1

/-- A nonzero post-Hadamard transcript gives physical copy agreement at
each actual destination, for arbitrary joint diagonal weights. -/
theorem ports_agree (cut : W → Bool) (ls rs : List (OldSite W)) (f weight : Ket (PaperRaw cut ls rs))
    (out : Pairing.Wire → Bool) :
    let src := fun p : Port cut ls rs => p.1
    transform (fun w => weight (merge src w) * encoded src f w) (out ∘ names cut ls rs) ≠ 0 →
      ∀ p : Port cut ls rs, out (portName cut ls rs p) = out (paperName cut ls rs p.1) := by
  intro src active
  rw [encoded_cut] at active
  by_contra bad
  exact active (ite_eq_right (show ¬agrees src (out ∘ names cut ls rs) from bad))

private theorem matching_bounds (n : ℕ) (positive : 0 < n) (odd flip : Bool)
    (p : ℕ × ℕ) (hp : p ∈ matching n odd flip) : p.1 < n ∧ p.2 < n := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hi := List.mem_range.mp hj
  constructor
  · change 2*j < n; omega
  · cases flip <;> exact Nat.mod_lt _ positive

omit [DecidableEq W] in
/-- On every supported transcript, the receiving copy of the expanded
left-frame polynomial equals its local copy. Agreement of endpoints is
needed only at the finite rail positions in an emitted matching. -/
private theorem receiver_frame (s : OldSite W) (dst : SiteId) (out : Wire → Bool)
    (writes : ∀ i : Fin s.axes.length, out (.write s.id i (some dst)) = out (.write s.id i none))
    (exits : ∀ i : Fin s.axes.length, out (.dataExit s.id i (some dst)) = out (.dataExit s.id i none))
    (early : ∀ sub ∈ subsets s.axes.length, ∀ j : Fin (2^s.axes.length),
      out (.early s.id (sub.map Fin.val) j (some dst)) = out (.early s.id (sub.map Fin.val) j none))
    (i : Fin s.axes.length) :
    eval ((left s (some dst)).corrected i) out = eval ((left s none).corrected i) out := by
  have graph (sub : List (Fin s.axes.length)) (hs : sub ∈ subsets s.axes.length) (odd flip : Bool) :
      eval (graphPhase (matching (2^s.axes.length) odd flip) ((left s (some dst)).bell sub)) out =
        eval (graphPhase (matching (2^s.axes.length) odd flip) ((left s none).bell sub)) out := by
    simp only [graphPhase,quadratic,Junction.eval_sum,List.map_map,Function.comp_def,eval_mul,eval_lit]
    congr 1
    apply List.map_congr_left; intro e he
    have h := matching_bounds _ (by positivity) _ _ e he
    change (out (.early s.id (sub.map Fin.val) e.1 (some dst)) && out (.early s.id (sub.map Fin.val) e.2 (some dst))) = _
    rw [early sub hs ⟨e.1,h.1⟩,early sub hs ⟨e.2,h.2⟩]
    rfl
  have sing (sub : List (Fin s.axes.length)) (hs : sub ∈ subsets s.axes.length) :
      eval ((left s (some dst)).singlet sub) out = eval ((left s none).singlet sub) out := by
    simp only [Left.singlet,eval_select,graph sub hs,Junction.eval_sum,List.map_map,Function.comp_def,eval_lit]
    simp only [left,writes]
    rfl
  simp only [Left.corrected,eval_add,eval_lit,Junction.eval_sum,List.map_map,Function.comp_def,left]
  rw [exits]; congr 2
  apply List.map_congr_left
  intro sub hs
  exact sing sub (List.mem_filter.mp hs).1

/-- The readouts of each copied control are sufficient to compute the right-site incoming frame. -/
theorem receiver_predicate_of_copies (outer inner : W → Bool) (ls rs : List (OldSite W)) (prev : Frames W)
    (unique : ((ls++rs).map OldSite.id).Nodup) (v out : Wire → Bool) (r : OldSite W) (hr : r ∈ rs)
    (i : Fin r.axes.length) :
    let rows := (makeBlock outer inner ls rs prev).rows
    out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype (· ∈ Fourier.targetNames rows)) rows v →
    (∀ p : Port inner ls rs, out (portName inner ls rs p) = out (paperName inner ls rs p.1)) →
    eval (inherited inner ls r i) out =
      xor (v (.source r.id i)) (inner r.axes[i] && collected (leftRows ls out) r.axes[i]) := by
  intro rows privateBits copied
  rw [← Fourier.right_write outer inner ls rs prev unique v out r hr i privateBits]
  apply inherited_from_frames
  intro s hs member on
  have contact : r.id ∈ slotReceivers inner s rs := List.mem_map.mpr ⟨r,List.mem_filter.mpr
    ⟨hr,List.any_eq_true.mpr ⟨r.axes[i],List.getElem_mem i.isLt,by simpa only [Bool.and_eq_true,List.contains_iff_mem] using And.intro on member⟩⟩,rfl⟩
  apply receiver_frame
  · intro k
    rw [Fourier.left_destination outer inner ls rs prev unique v out s hs k (some r.id)
      (List.mem_cons_of_mem _ (by simpa [destinations,slotReceivers,List.map_map] using
        (List.mem_map.mpr ⟨r.id,contact,rfl⟩ : some r.id ∈ (slotReceivers inner s rs).map some))) privateBits]
    exact (Fourier.left_destination outer inner ls rs prev unique v out s hs k none (List.mem_cons_self ..) privateBits).symm
  · intro k
    obtain ⟨p,hp⟩ := has_exit_slot inner ls rs s hs k contact
    have source := sourceOf inner ls rs p
    rw [hp] at source
    exact (congrArg out hp.symm).trans ((copied p).trans (congrArg out (Option.some.inj source.symm)))
  · intro sub hsub j
    obtain ⟨p,hp⟩ := has_early_slot inner ls rs s hs sub hsub j contact
    have source := sourceOf inner ls rs p
    rw [hp] at source
    exact (congrArg out hp.symm).trans ((copied p).trans (congrArg out (Option.some.inj source.symm)))

/-- Concrete right probe predicates equal the anticommutation offsets of the
old physical data. The premises are exactly the surviving private-write and
slot amplitudes at the junction. -/
theorem receiver_predicate (outer inner : W → Bool) (ls rs : List (OldSite W)) (prev : Frames W)
    (unique : ((ls++rs).map OldSite.id).Nodup) (v out : Wire → Bool) (r : OldSite W) (hr : r ∈ rs)
    (i : Fin r.axes.length) (f weight : Ket (PaperRaw inner ls rs)) :
    let rows := (makeBlock outer inner ls rs prev).rows
    let src := fun p : Port inner ls rs => p.1
    out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype (· ∈ Fourier.targetNames rows)) rows v →
    transform (fun w => weight (merge src w) * encoded src f w) (out ∘ names inner ls rs) ≠ 0 →
    eval (inherited inner ls r i) out =
      xor (v (.source r.id i)) (inner r.axes[i] && collected (leftRows ls out) r.axes[i]) := by
  intro rows src privateBits slotBits
  have copied := ports_agree inner ls rs f weight out slotBits
  exact receiver_predicate_of_copies outer inner ls rs prev unique v out r hr i privateBits copied

private theorem parity_perm {bs cs : List Bool} (p : bs.Perm cs) : parity bs = parity cs :=
  p.foldr_eq' (f := xor) (fun x _ y _ z => Bool.xor_left_comm y x z) false

/-- Evaluate the abstract parity map at a physical raw coordinate by
enumerating its designated recipients in generator order. -/
theorem merge_named (cut : W → Bool) (ls rs : List (OldSite W)) (v : Wire → Bool) (q : PaperRaw cut ls rs) :
    let name := paperName cut ls rs q
    let src := fun p : Port cut ls rs => p.1
    merge src (v ∘ names cut ls rs) q =
      xor (v name) (parity ((recipients cut ls rs name).map (fun d => v (toDestination name d)))) := by
  intro name src
  let ds := recipients cut ls rs name
  let ports := (Finset.univ.filter fun p : Port cut ls rs => src p = q).toList
  let tag (i : Fin ds.length) : Port cut ls rs := ⟨q,i⟩
  have tag_inj : Function.Injective tag := by intro i j e; exact (Sigma.mk.inj_iff.mp e).2.eq
  have perm : ports.Perm ((List.finRange ds.length).map tag) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((List.nodup_finRange _).map tag_inj)).mpr
    rintro ⟨z,i⟩
    constructor
    · intro hi
      obtain rfl : z = q := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
      exact List.mem_map.mpr ⟨i,by simp,rfl⟩
    · intro hi
      obtain ⟨j,_,eq⟩ := List.mem_map.mp hi
      have same := congrArg Sigma.fst eq
      exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same.symm⟩)
  change xor (v name) (parity (ports.map (fun p => v (portName cut ls rs p)))) = _
  apply congrArg (xor (v name))
  rw [parity_perm (perm.map (fun p => v (portName cut ls rs p))),List.map_map]
  change parity ((List.finRange ds.length).map (fun i => v (toDestination name (ds.get i)))) = _
  have words := congrArg (List.map (fun d => v (toDestination name d))) (List.map_get_finRange ds)
  exact congrArg parity (by simpa only [List.map_map,Function.comp_def] using words)

omit [DecidableEq W] in
private theorem select_self (ss : List (OldSite W)) (nd : (ss.map OldSite.id).Nodup)
    (s : OldSite W) (hs : s ∈ ss) : (ss.filter (fun r => r.id == s.id)) = [s] := by
  have lens := unique_filter ss nd s.id
  have hit : s ∈ (ss.filter fun r => r.id == s.id) := List.mem_filter.mpr ⟨hs,by simp⟩
  generalize ss.filter (fun r => r.id == s.id) = xs at lens hit ⊢
  cases xs with
  | nil => contradiction
  | cons q qs =>
    obtain rfl : qs = [] := List.eq_nil_of_length_eq_zero (by simpa using lens)
    rw [List.mem_singleton] at hit
    rw [hit]

/-- The junction's substituted left endpoint is the true slot parity plus
the tapped station shear, with the physical receiver multiplicities. -/
theorem left_endpoint (inner : W → Bool) (ls rs : List (OldSite W)) (v : Wire → Bool)
    (s : OldSite W) (hs : s ∈ ls) (nd : (ls.map OldSite.id).Nodup) (sub : List (Fin s.axes.length))
    (j : ℕ) (q : PaperRaw inner ls rs) (hq : paperName inner ls rs q = .early s.id (sub.map Fin.val) j none) :
    let ss := blockSwitches inner ls rs
    let src := fun p : Port inner ls rs => p.1
    eval (earlyEndpoint s ss (destinations inner s rs) (sub.map Fin.val) j).expand v =
      xor (merge src (v ∘ names inner ls rs) q)
        (PreparationGraph.bit (selected ss (fun w => decide (Shear.tap w = some (.early s.id (sub.map Fin.val) j none)))) v) := by
  dsimp only
  rw [early_endpoint,merge_named]
  simp only [hq,recipients,select_self ls nd s hs,List.flatMap_singleton,slotReceivers,destinations,
    List.map_cons,List.map_map,Function.comp_def,toDestination]
  rfl

noncomputable def blockAmplitude (cut : W → Bool) (ls rs : List (OldSite W))
    (f : Ket (PaperRaw cut ls rs)) : Ket (PaperRaw cut ls rs) :=
  let ss := blockSwitches cut ls rs
  let es := defaultEdges cut ls rs
  let raw := readouts cut ls rs
  fun x => GraphPhase.phase (first ss es raw) (second ss es raw) (moved ss es raw x) * f (moved ss es raw x)

set_option synthInstance.maxSize 2048 in
/-- The full native default-graph, shear and slot preparation is followed
by the parity-dependent junction weight and a Hadamard cut. All its
preparation scratch is returned to zero. -/
theorem prepared_cut (cut : W → Bool) (ls rs : List (OldSite W)) (f weight : Ket (PaperRaw cut ls rs)) :
    let src := fun p : Port cut ls rs => p.1
    run (parallel [SignedCube.uniformLayer] []) (fun z =>
      weight (merge src (z ∘ Sum.inl)) * run (slottedPaper cut ls rs) (cleanInput (cleanInput f)) z) =
      cleanInput (repeated src (transform (fun x => weight x * blockAmplitude cut ls rs f x))) := by
  intro src
  rw [slotted_exact]
  let localState := blockAmplitude cut ls rs f
  have same {T : Type} [Fintype T] :
      (fun z : (PaperRaw cut ls rs ⊕ Port cut ls rs) ⊕ T → Bool =>
        weight (merge src (z ∘ Sum.inl)) * cleanInput (encoded src localState) z) =
      cleanInput (fun w => weight (merge src w) * encoded src localState w) := by
    funext z
    unfold cleanInput
    split <;> simp
  calc
    _ = run (parallel [SignedCube.uniformLayer] []) (cleanInput (fun w => weight (merge src w) * encoded src localState w)) :=
      congrArg (run _) same
    _ = _ := by rw [logical_action]; exact congrArg cleanInput (encoded_cut src localState weight)

end DepthReduction.Pairing.Preparation.SlotSupport
