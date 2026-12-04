module

public import DepthReduction.NativeWriteReadout

/-! # Fixed transcript controls for the surviving one-round path sum

Every label refers to previously read coordinates or to stationary native
Bell bits. The latter agree with their final transcript on the support of
the passive boundary kernel. Only the raw graph endpoints remain summed.
-/

@[expose] public section
namespace DepthReduction.Pairing.FixedTranscript
open Bank Circuit TerminalChain NativeBank CutKernel Paper.Composition RoundWriteKernel Slots
open TerminalWrites JointWrites Junction NamedWriteMatrix
noncomputable section

def Visible (j : ℕ) (w : Wire) := nonterminal w ∧ ∀ k, nextCut k w → k = j

def LabelsAt (j : ℕ) (b : JunctionBank) :=
  (∀ r ∈ b.rows, From (Visible j) r.label) ∧ (∀ z ∈ b.outputs, From (Visible j) z.1.expand) ∧
  (∀ r ∈ b.rows, From (fun w => (owner w).bank/2 = j) r.graphPhase)

variable {A : Type} [DecidableEq A]

private theorem visible_frame {j : ℕ} {p : Poly Wire} (h : From nonterminal p)
    (t : From (fun w => ∀ k, nextCut k w → k = j) p) : From (Visible j) p :=
  fun m hm => ⟨(h m hm).1,fun w hw => ⟨(h m hm).2 w hw,(t m hm).2 w hw⟩⟩

private theorem labels (j : ℕ) (prev : Block A) (valid : Valid j prev) (outer cut : A → Bool)
    (ls rs : List (OldSite A)) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j) :
    LabelsAt j ⟨(makeBlock outer cut ls rs prev.outgoing).rows,prev.outputs⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    apply from_add
    · apply from_lit
      simp only [makeBlock,assembleBlock,List.mem_append] at hr
      rcases hr with (h|h)|h <;> obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h <;>
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp h <;>
        simp [Visible,leftRow,rightRow,nativeRow,nonterminal,nextCut]
    · apply from_rows; intro f hf
      simp only [makeBlock,assembleBlock,List.mem_append] at hr
      rcases hr with (h|h)|h
      · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hf
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
        exact visible_frame (valid.native z hz k) (valid.stage.1 z hz k)
      · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        contradiction
      · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        contradiction
  · intro z hz
    apply visible_frame (valid.ports z hz).1
    intro m hm
    have also : m ++ [z.2] ∈ writes prev.outputs := List.mem_flatten.mpr
      ⟨mul z.1.expand (lit z.2),List.mem_map.mpr ⟨z,hz,rfl⟩,List.mem_flatMap.mpr
        ⟨m,hm,List.mem_map.mpr ⟨_,List.mem_singleton_self _,rfl⟩⟩⟩
    exact ⟨((valid.ports z hz).1 m hm).1,fun w hw => (valid.stage.2 _ also).2 w (List.mem_append_left _ hw)⟩

  · intro r hr m hm
    have terms := (Fourier.row_fixed outer cut ls rs prev.outgoing r hr).2 m hm
    refine ⟨terms.1,?_⟩
    intro w hw
    by_contra different
    have other (s : OldSite A) (h : s ∈ ls++rs) : s.id ≠ owner w :=
      fun eq => different (eq ▸ same s h)
    have absent := junction_fresh prev.outgoing w (fun s h => other s (List.mem_append_left _ h))
      (fun s h => other s (List.mem_append_right _ h)) hr
    exact ((absent.2 m (List.mem_append_left _ hm)).2 w hw) rfl

set_option maxHeartbeats 600000 in
private theorem layout_at (cut : ℕ → A → Bool) (j : ℕ) (p : Block A) (ps : List (Poly A)) (valid : Valid j p) :
    ∀ i b, (layout cut (2*j) p ps)[i]? = some b → LabelsAt (j+i) b := by
  have endStage (k : ℕ) (p : Block A) (h : Valid k p) :
      LabelsAt k ⟨[],p.outputs⟩ := labels k p h (fun _ => false) (fun _ => false) [] [] (by simp)
  have full (k : ℕ) (p : Block A) (h : Valid k p) (l r : Poly A) : LabelsAt k
      ⟨(adjacent k (cut (2*k)) (cut (2*k+1)) l r p.outgoing).rows,p.outputs⟩ :=
    labels k p h _ _ _ _ (fun s hs => (List.mem_append.mp hs).elim
      (numbered_block k l (by omega) s) (numbered_block k r (by omega) s))
  induction ps using List.twoStepInduction generalizing j p with
  | nil =>
    rintro (_|i) b eq
    · obtain rfl := Option.some.inj eq; exact endStage j p valid
    · simp [layout] at eq
  | singleton l =>
    rintro (_|(_|i)) b eq
    · obtain rfl := Option.some.inj eq; exact full j p valid l []
    · obtain rfl := Option.some.inj eq; exact endStage _ _ (adjacent_valid j _ _ l [] _)
    · simp [layout] at eq
  | cons_cons l r ps ih =>
    rintro (_|i) b eq
    · obtain rfl := Option.some.inj eq; exact full j p valid l r
    · let new := adjacent j (cut (2*j)) (cut (2*j+1)) l r p.outgoing
      have e : (layout cut (2*(j+1)) new ps)[i]? = some b := by simpa [new,adjacent,layout,Nat.mul_add] using eq
      simpa only [Nat.succ_add,Nat.add_succ] using ih (j+1) new (adjacent_valid ..) i b e

theorem labels_at (cut : ℕ → A → Bool) (ps : List (Poly A)) (i : Clock (stages cut ps)) :
    LabelsAt i.val ((stages cut ps).get i) := by
  simpa only [Nat.zero_add,List.get_eq_getElem] using layout_at cut 0 _ ps empty_valid i.val _ (List.getElem?_eq_getElem i.isLt)

variable (s : RoundState)

private theorem stationary (base out : s.fresh.Wire → Bool) (nz : remainder s base out ≠ 0)
    (w : Wire) (non : nonterminal w) (off : nextCut ((owner w).bank/2+1) w = false) :
    raw s (into s base) w = raw s (into s out) w := by
  classical
  unfold raw; split
  · rename_i hw
    let q : s.fresh.Wire := .inl ⟨w,hw⟩
    have stop : RoundWriteClocks.startBit w = false := by cases w <;> simp_all [nonterminal,nextCut,owner,RoundWriteClocks.startBit]
    have no : q ∉ Set.range (address s) := by
      rintro ⟨v,e⟩
      have hit : q ∈ NamedWriteMatrix.selected s := Finset.mem_map.mpr ⟨v,Finset.mem_univ _,e⟩
      have test := (RoundWriteClocks.mem_targets _ _ _ q).mp ((selected_eq s) ▸ hit)
      change RoundWriteClocks.startBit w = true at test
      rw [stop] at test; contradiction
    have noT : q ∉ terminal s := by
      intro h
      have tag := (RoundWriteClocks.mem_targets _ _ _ q).mp h
      change RoundWriteClocks.endBit w = true at tag
      cases w <;> simp_all [RoundWriteClocks.endBit,nonterminal]
    have noI : q ∉ internal s := by
      intro hit
      obtain ⟨k,_,_,h⟩ : ∃ k, 0 < k ∧ k ≤ (banks s).length ∧ s.cutAt k (.inr q) := by
        simpa only [internal,seen,Finset.mem_filter,Finset.mem_univ,true_and] using hit
      change nextCut k w = true at h
      rw [nextCut_owner h,off] at h; contradiction
    change base q = out q
    by_contra ne
    have zero : boundaryWeight s (internal s ∪ terminal s) base out q = 0 := by
      have nh : q ∉ internal s ∪ terminal s := fun h => (Finset.mem_union.mp h).elim noI noT
      simp only [boundaryWeight,ite_eq_right nh,ite_eq_right (Ne.symm ne)]
    exact nz (Finset.prod_eq_zero (Finset.mem_univ (⟨q,no⟩ : offWrite s)) zero)
  · rfl

private theorem seen_equal (base out : s.fresh.Wire → Bool) (nz : remainder s base out ≠ 0)
    (j : ℕ) (w : Wire) (hv : Visible j w) :
    mixed j (raw s (into s base)) (raw s (into s out)) w = raw s (into s out) w := by
  let k := (owner w).bank/2+1
  change (if nextCut k w && decide (k ≤ j) then raw s (into s out) w else raw s (into s base) w) = _
  by_cases cut : nextCut k w
  · have time := hv.2 _ cut
    simp only [cut,decide_eq_true time.le,Bool.and_self,ite_true]
  · have stop := Bool.eq_false_iff.mpr cut
    simpa only [stop,Bool.false_and,Bool.false_eq_true,ite_false] using stationary s base out nz w hv.1 stop

theorem label_eq (base out : s.fresh.Wire → Bool) (nz : remainder s base out ≠ 0)
    (i : Clock (banks s)) (r : Row Wire) (hr : r ∈ ((banks s).get i).rows) :
    let x := raw s (into s base)
    let y := raw s (into s out)
    eval r.label (mixed i.val x y) = eval r.label y := by
  apply TerminalWrites.eval_eq
  intro t ht w hw
  exact seen_equal s base out nz i.val w (((labels_at s.chain.cut s.chain.banks i).1 r hr t ht).2 w hw)

theorem terminal_eq (base out : s.fresh.Wire → Bool) (nz : remainder s base out ≠ 0)
    (i : Clock (banks s)) (z : FrameTerm Wire × Wire) (hz : z ∈ ((banks s).get i).outputs) :
    let x := raw s (into s base)
    let y := raw s (into s out)
    eval z.1.expand (mixed i.val x y) = eval z.1.expand y := by
  apply TerminalWrites.eval_eq
  intro t ht w hw
  exact seen_equal s base out nz i.val w (((labels_at s.chain.cut s.chain.banks i).2.1 z hz t ht).2 w hw)

def graph (b : JunctionBank) (record endpoints : Basis) :=
  parity (b.rows.map fun r => eval r.label record && eval r.graphPhase endpoints)

def supported (out : s.fresh.Wire → Bool) := ∀ i : Clock (banks s),
  Supported ((banks s).get i) (raw s (into s out)) (raw s (into s out))

theorem fixed_graph (base out : s.fresh.Wire → Bool) (nz : remainder s base out ≠ 0) (i : Clock (banks s)) :
    let x := raw s (into s base)
    let y := raw s (into s out)
    Junction.Fourier.graph ((banks s).get i).rows (mixed i.val x y) = graph ((banks s).get i) y x := by
  apply congrArg parity; apply List.map_congr_left; intro r hr
  rw [label_eq s base out nz i r hr]
  apply congrArg (_ && ·)
  apply TerminalWrites.eval_eq; intro m hm w hw
  have time := (((labels_at s.chain.cut s.chain.banks i).2.2 r hr) m hm).2 w hw
  simp [mixed,time]

open scoped Classical in
/-- The native pass reads one fixed output transcript. Its consistency
test and every switch choice depend only on that transcript. -/
theorem native_matrix (base out : s.fresh.Wire → Bool) (clean : ∀ v, base (address s v) = false) :
    let bs := banks s
    let x := raw s (into s base)
    let y := raw s (into s out)
    run (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut) (s.freshMiddle 1 s.advance.chain.steps
      (run (RoundWriteClocks.prepare s.chain.banks s.chain.cut) (basis base))) out =
      (if supported s out then ∏ i : Clock bs, phase (graph (bs.get i) y x) else 0) *
        remainder s base out := by
  classical
  intro bs x y
  rw [native_plus_matrix s base out clean]
  by_cases nz : remainder s base out = 0
  · simp [nz]
  have ok (i : Clock bs) : Supported (bs.get i) (mixed i.val x y) y ↔ Supported (bs.get i) y y := by
    have rows := label_eq s base out nz i
    have ports := terminal_eq s base out nz i
    constructor
    · rintro ⟨hr,hp⟩
      exact ⟨fun r h w t => (hr r h w t).trans (rows r h), fun z h => (hp z h).trans (ports z h)⟩
    · rintro ⟨hr,hp⟩
      exact ⟨fun r h w t => (hr r h w t).trans (rows r h).symm, fun z h => (hp z h).trans (ports z h).symm⟩
  have allOk := forall_congr' ok
  exact congrArg (· * remainder s base out) (if_congr allOk (Finset.prod_congr rfl fun i _ => congrArg phase (fixed_graph s base out nz i)) rfl)

end
end DepthReduction.Pairing.FixedTranscript
