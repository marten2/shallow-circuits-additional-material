module

public import DepthReduction.JunctionOrigin
public import DepthReduction.BlockSize

/-! # Counting marked occurrences on the post-Hadamard side of a cut

One crossing wire identifies a right site of the preceding block. Its
corrected frames are used only by neighbors of that site. Each copied frame
is multiplied by the quadratic-sized phase of the receiving left row.
-/

@[expose] public section

namespace DepthReduction.Pairing
open Bank Junction SiteCompiler

variable [DecidableEq α] {prevCut outer inner : α → Bool} {ps rs ls ns : List (OldSite α)} {d a : ℕ}

def rightFrames (cut : α → Bool) (ls rs : List (OldSite α)) : Frames α :=
  rs.map fun r => ⟨r,(right cut ls r).frame⟩

private def incomingPart (B : FrameBackend α) (prevCut outer : α → Bool) (ps rs : List (OldSite α)) (x : α) :=
  sum ((incoming outer (B.frames prevCut ps rs) x).map FrameTerm.expand)

private theorem incoming_pin (B : FrameBackend α) {nextSite : OldSite α} (i : Fin nextSite.axes.length) (w : Wire) (b : ℕ)
    (hw : nextCut b w) {t : List Wire} (ht : t ∈ marked w (incomingPart B prevCut outer ps rs nextSite.axes[i])) :
    ∃ r ∈ rs, frameReceiver w = some r.id ∧ touches outer r nextSite := by
  obtain ⟨mem,hit⟩ := List.mem_filter.mp ht
  obtain ⟨q,hq,hm⟩ := List.mem_flatten.mp mem
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
  obtain ⟨z,hz,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hc,eq⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2
  exact ⟨r,hr,B.receiver prevCut ps r j hm (by simpa using hit) b hw,
    (touches_iff ..).mpr ⟨_,List.getElem_mem _,hc,of_decide_eq_true eq ▸ List.getElem_mem _⟩⟩

private theorem incoming_marked (B : FrameBackend α) (I : Interface prevCut ps rs d a) (x : α) (w : Wire) (b : ℕ)
    (hw : nextCut b w) : (marked w (incomingPart B prevCut outer ps rs x)).length ≤ d*(markedFrameConstant d*(a+1)) := by
  let id := (frameReceiver w).getD (owner w)
  let js (r : OldSite α) := (List.finRange r.axes.length).filter fun j => outer x && decide (r.axes[j] = x)
  let part (r : OldSite α) := (js r).flatMap fun j => marked w ((B.read prevCut ps r j).expand)
  have heq : marked w (incomingPart B prevCut outer ps rs x) = rs.flatMap part := by
    simp [incomingPart,FrameBackend.frames,incoming,marked,part,js,sum,List.flatMap_def,List.map_flatten,
      List.filter_flatten,List.map_map,Function.comp_def,List.flatten_flatten]
  rw [heq]
  apply (sparse_flatMap rs part (fun r => r.id == id) _ ?_ ?_).trans
  · simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d*(markedFrameConstant d*(a+1))) (unique_filter rs I.rightUnique id)
  · intro r hr
    apply (flatten_bound _ _ _ (fun j _ => B.marked_read I r hr j w)).trans
    exact Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans (by simpa using I.rightArity r hr))
  · intro r _ off
    apply List.flatMap_eq_nil_iff.mpr
    intro j _
    apply marked_empty
    intro t ht hm
    simp [id,B.receiver prevCut ps r j ht hm b hw] at off

private theorem row_mark (r : Row Wire) (w : Wire) (fresh : FreshRow w r) :
    (marked w r.compile).length ≤ (marked w (sum (r.incoming.map FrameTerm.expand))).length *
      (rowBody r).length := by
  have h := marked_product w r.label (rowBody r)
  have hb := marked_empty w (rowBody r) (fun t ht hm => (fresh.2 t ht).2 w hm rfl)
  have hn : marked w (lit r.native) = [] := by simp [marked,lit,Ne.symm fresh.1]
  change (marked w (mul r.label (rowBody r))).length ≤ _
  simpa only [Row.label,marked_append,hn,List.nil_append,hb,List.length_nil,Nat.mul_zero,Nat.add_zero] using h

private theorem left_body (B : FrameBackend α) (I : Interface inner ls ns d a) {s : OldSite α} (hs : s ∈ ls)
    (i : Fin s.axes.length) (fs : List (FrameTerm Wire)) :
    (rowBody (leftRow s (destinations inner s ns) (B.switches inner ls ns) i fs)).length ≤
      phaseConstant d*(a+1)^2 := by
  have targets (xs : List Wire) : (sum (xs.map lit)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons w xs ih => simpa [sum,lit,List.map_map] using congrArg Nat.succ ih
  simp only [rowBody,leftRow,List.length_append,targets,List.length_map]
  exact I.left_phase_of_taps s hs i _ (B.taps _ _ _)

def postConstant (d : ℕ) := d*(d*markedFrameConstant d)*phaseConstant d

/-- Terms carrying a mark from an incoming corrected label. -/
def carried (w : Wire) (row : Row Wire) :=
  mul (marked w (sum (row.incoming.map FrameTerm.expand))) (rowBody row)

/-- Terms with a mark in the new phase, weighted by the full label. -/
def phased (w : Wire) (row : Row Wire) := mul row.label (marked w (rowBody row))

theorem FrameBackend.carried_bound (B : FrameBackend α) (prior : Interface prevCut ps rs d a) (cross : Interface outer rs ls d a)
    (current : Interface inner ls ns d a) (w : Wire) (boundary : ℕ) (hw : nextCut boundary w) :
    (sum ((B.block outer inner ls ns (B.frames prevCut ps rs)).rows.map (carried w))).length ≤
      postConstant d*(a+1)^4 := by
  let prev := B.frames prevCut ps rs
  let all := B.switches inner ls ns
  let L (s : OldSite α) (i : Fin s.axes.length) :=
    leftRow s (destinations inner s ns) all i (incoming outer prev s.axes[i])
  let arows (sites : List (OldSite α)) (f : (s : OldSite α) → Fin s.axes.length → Row Wire) :=
    sites.flatMap fun s => (List.finRange s.axes.length).map (f s)
  let X := arows ls L
  let Y := arows ns (fun s => rightRow s all)
  let Z := arows ls (fun s => nativeRow s all)
  let rows := (B.block outer inner ls ns prev).rows
  have eq : rows = X ++ Y ++ Z := rfl
  let hits := carried w
  have zero (r : Row Wire) (_ : r ∈ rows) (hn : r.incoming = []) : hits r = [] := by
    simp [hits,carried,hn,sum,marked,mul]
  have kill (r : Row Wire) (hr : r ∈ Y ++ Z) : hits r = [] := by
    apply zero r (by rw [eq,List.append_assoc]; exact List.mem_append_right _ hr)
    rcases List.mem_append.mp hr with h|h
    all_goals obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
    all_goals obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    all_goals rfl
  let part (s : OldSite α) := (List.finRange s.axes.length).flatMap (fun i => hits (L s i))
  have total : sum (rows.map hits) = ls.flatMap part := by
    rw [eq,List.append_assoc,List.map_append]
    simp only [sum,List.flatten_append]
    change (X.flatMap hits) ++ (Y ++ Z).flatMap hits = _
    rw [List.flatMap_eq_nil_iff.mpr kill,List.append_nil]
    simp [X,arows,part,List.flatMap_assoc,List.flatMap_map]
  have rowBound s (_ : s ∈ ls) (i : Fin s.axes.length) : (hits (L s i)).length ≤
      (marked w (incomingPart B prevCut outer ps rs s.axes[i])).length*(rowBody (L s i)).length := (length_mul ..).le
  have step (s : OldSite α) (hs : s ∈ ls) : (part s).length ≤
      d*((d*(markedFrameConstant d*(a+1)))*(phaseConstant d*(a+1)^2)) := by
    apply (flatten_bound _ _ _ ?_).trans
    · apply Nat.mul_le_mul_right; simpa using current.leftArity s hs
    · intro i _
      exact (rowBound s hs i).trans (Nat.mul_le_mul (incoming_marked (outer := outer) B prior _ w boundary hw)
        (left_body B current hs i _))
  have witness (s : OldSite α) (hs : s ∈ ls) (nonempty : part s ≠ []) :
      ∃ r ∈ rs, frameReceiver w = some r.id ∧ touches outer r s := by
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp ht
    have hlen := rowBound s hs i
    have pos := List.length_pos_of_mem hit
    have ne : marked w (incomingPart B prevCut outer ps rs s.axes[i]) ≠ [] := by
      intro e
      change (hits (L s i)).length ≤ (marked w (incomingPart B prevCut outer ps rs s.axes[i])).length*_ at hlen
      rw [e,List.length_nil,Nat.zero_mul] at hlen
      exact (Nat.not_lt_of_ge hlen) pos
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ ne
    exact incoming_pin B i w boundary hw hu
  change (sum (rows.map hits)).length ≤ _
  rw [total]
  by_cases existsRoot : ∃ r ∈ rs, frameReceiver w = some r.id
  · obtain ⟨r,hr,key⟩ := existsRoot
    apply (sparse_flatMap ls part (touches outer r) _ step ?_).trans
    · apply (Nat.mul_le_mul_right _ (cross.forward r hr)).trans
      dsimp only [postConstant]
      calc
        _ ≤ (a+1)*(d*(d*(markedFrameConstant d*(a+1))*(phaseConstant d*(a+1)^2))) := by gcongr; omega
        _ = _ := by ring
    · intro s hs off
      by_contra hn
      obtain ⟨v,hv,hk,touch⟩ := witness s hs hn
      have eq := same_id prior.rightUnique hv hr (Option.some.inj (hk.symm.trans key))
      simp_all
  · have nil := List.flatMap_eq_nil_iff.mpr (show ∀ s ∈ ls, part s = [] by
        intro s hs; by_contra hn
        obtain ⟨r,hr,key,_⟩ := witness s hs hn
        exact existsRoot ⟨r,hr,key⟩)
    rw [nil]; exact Nat.zero_le _

theorem carried_bound (prior : Interface prevCut ps rs d a) (cross : Interface outer rs ls d a)
    (current : Interface inner ls ns d a) (w : Wire) (boundary : ℕ) (hw : nextCut boundary w) :
    (sum ((makeBlock outer inner ls ns (rightFrames prevCut ps rs)).rows.map (carried w))).length ≤
      postConstant d*(a+1)^4 :=
  paperFrames.carried_bound prior cross current w boundary hw

theorem sum_length_mono (xs : List β) (f g : β → Poly Wire)
    (h : ∀ x ∈ xs, (f x).length ≤ (g x).length) :
    (sum (xs.map f)).length ≤ (sum (xs.map g)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x ++ sum (xs.map f)).length ≤ (g x ++ sum (xs.map g)).length
    simpa only [List.length_append] using Nat.add_le_add (h x (by simp)) (ih (fun u hu => h u (by simp [hu])))

/-- The marked multiplicity in all junction rows read after the indicated
Hadamards. The address conditions say the current block is freshly allocated.
The outer interface is the cut between the two pairs of banks. -/
theorem post_junction (prior : Interface prevCut ps rs d a) (cross : Interface outer rs ls d a)
    (current : Interface inner ls ns d a) (w : Wire) (boundary : ℕ) (hw : nextCut boundary w)
    (leftFresh : ∀ s ∈ ls, s.id ≠ owner w) (rightFresh : ∀ s ∈ ns, s.id ≠ owner w) :
    (marked w (Junction.compile (makeBlock outer inner ls ns (rightFrames prevCut ps rs)).rows)).length ≤
      postConstant d*(a+1)^4 := by
  let rows := (makeBlock outer inner ls ns (rightFrames prevCut ps rs)).rows
  change (marked w (sum (rows.map Row.compile))).length ≤ _
  rw [marked_sum]
  apply (sum_length_mono rows _ (carried w) ?_).trans (carried_bound prior cross current w boundary hw)
  intro r hr
  simpa only [carried,length_mul] using row_mark r w (junction_fresh _ w leftFresh rightFresh hr)

end DepthReduction.Pairing
