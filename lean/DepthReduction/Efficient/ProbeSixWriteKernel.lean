module

public import DepthReduction.RoundWriteKernel
public import DepthReduction.Efficient.ProbeSixLocality

/-! # Chronological write contraction for the six-qubit junctions -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.WriteKernel

open Bank Junction Slots Pairing SiteCompiler TerminalWrites JointWrites RoundWriteKernel

variable {A : Type} [DecidableEq A]

/-- The optimized generator has the same write-lane ordering as the
chronological schedule, with the six-qubit rows and output frames. -/
def layout (cut : ℕ → A → Bool) (k : ℕ) (prev : Block A) : List (Poly A) → Stages
  | [] => [⟨[],prev.outputs⟩]
  | [l] =>
    let b := Efficient.block (cut k) (cut (k+1)) (number k l) [] prev.outgoing
    [⟨b.rows,prev.outputs⟩, ⟨[],b.outputs⟩]
  | l :: r :: tail =>
    let b := Efficient.block (cut k) (cut (k+1)) (number k l) (number (k+1) r) prev.outgoing
    ⟨b.rows,prev.outputs⟩ :: layout cut (k+2) b tail

theorem layout_banks (cut : ℕ → A → Bool) (k : ℕ) (prev : Block A) (ps : List (Poly A)) :
    (layout cut k prev ps).map JunctionBank.bank = Efficient.emit cut k prev ps := by
  induction ps using List.twoStepInduction generalizing k prev with
  | nil => rfl
  | singleton l => rfl
  | cons_cons l r tail ih => simp only [layout,List.map_cons,Efficient.emit,ih,JunctionBank.bank]

def stages (cut : ℕ → A → Bool) (ps : List (Poly A)) := layout cut 0 ⟨[],[],[]⟩ ps

theorem stage_banks (cut : ℕ → A → Bool) (ps : List (Poly A)) :
    (stages cut ps).map JunctionBank.bank = Efficient.rewrite cut ps :=
  layout_banks cut 0 _ ps

private theorem widen {p : Poly Wire} {P Q : Wire → Prop} (h : From P p) (sub : ∀ w, P w → Q w) :
    From Q p := fun t ht => ⟨(h t ht).1,fun w hw => sub w ((h t ht).2 w hw)⟩

theorem right_nonterminal (cut : A → Bool) (ls : List (OldSite A)) (r : OldSite A) (i : Fin r.axes.length) :
    From nonterminal ((Efficient.frame r (right cut ls r) i).expand) := by
  let R := right cut ls r
  have selector (sub : List (Fin r.axes.length)) (idx : Fin (R.terms sub).length) :
      ∀ w ∈ (R.terms sub).get idx, nonterminal w := by
    intro w hw
    obtain ⟨q,_,h⟩ := List.mem_flatMap.mp (List.get_mem (R.terms sub) idx)
    rcases inherited_origin cut ls r q _ h with h|⟨_,_,origin⟩
    · rw [h] at hw; obtain rfl := List.mem_singleton.mp hw; trivial
    · have kind := origin w hw
      cases w <;> simp_all [AtReceiver,nonterminal]
  have correction sub (u : ℕ) (idx : Fin (R.terms sub).length) (rail : Bool) :
      From nonterminal ((Efficient.path r.id (sub.map Fin.val) u idx).correction ((R.terms sub).get idx) rail) := by
    let term := (R.terms sub).get idx
    have gate (q : ℕ) {ps : Poly Wire} (h : From nonterminal ps) :
        From nonterminal (Probe.gate term[q]? ps) := by
      cases eq : term[q]? with
      | none => simpa [Probe.gate,eq] using h
      | some w =>
        rw [Probe.gate]
        exact from_mul (from_lit (selector sub idx w (List.mem_of_getElem? eq))) h
    exact from_add (from_lit trivial) (gate _ (from_add (from_lit trivial) (gate _ (from_lit trivial))))
  have error sub rail x : From nonterminal (errorAt r R sub rail x) := by
    intro t ht
    obtain ⟨g,hg,ht⟩ := List.mem_flatten.mp ht
    obtain ⟨⟨j,_⟩,_,hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨idx,_,rfl⟩ := List.mem_map.mp hg
    exact correction sub j idx rail t ht
  have shift sub rail x y : From nonterminal (Efficient.shifted r R sub rail x y) :=
    from_add (from_add (from_lit trivial) (error sub rail x)) (error sub rail y)
  change From nonterminal (corrected r R i)
  apply from_add (from_add (from_lit trivial) (from_lit trivial))
  apply from_rows
  intro sub _
  simp only [singlet,quadratic,List.map_map]
  apply from_rows
  rintro ⟨x,y⟩ _
  exact from_mul (shift sub true x y) (shift sub false x y)

theorem optimized_outputs (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A) :
    (Efficient.block outer cut ls rs prev).outputs =
      recordList ls (fun s => (left s none).frame) ++ recordList rs (fun s => Efficient.frame s (right cut ls s)) := by
  simp [Efficient.block,assembleBlock,recordList,List.flatMap_map]

theorem optimized_targets (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A) :
    ((Efficient.block outer cut ls rs prev).rows.flatMap Row.targets) =
      ((makeBlock outer cut ls rs prev).rows.flatMap Row.targets) := by
  have equal : (Efficient.block outer cut ls rs prev).rows.map Row.targets =
      (makeBlock outer cut ls rs prev).rows.map Row.targets := by
    simp only [Efficient.block,makeBlock,assembleBlock,List.map_append,List.map_flatMap,List.map_map,
      Function.comp_def]
    rfl
  simpa only [List.flatMap_def] using congrArg List.flatten equal

private theorem block_support (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (z : FrameTerm Wire × Wire) (hz : z ∈ (Efficient.block outer cut ls rs prev).outputs) : IsOutput z := by
  rw [optimized_outputs] at hz
  rcases List.mem_append.mp hz with h|h
  · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨from_left (left s none) i nonterminal trivial trivial (fun _ => trivial) (fun _ _ => trivial),_,_,rfl⟩
  · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨right_nonterminal cut ls s i,_,_,rfl⟩

private theorem adjacent_valid (k : ℕ) (outer cut : A → Bool) (l r : Poly A) (prev : Frames A) :
    let out := Efficient.block outer cut (number (2*k) l) (number (2*k+1) r) prev
    Valid (k+1) out ∧ ∀ z ∈ out.outputs, terminalTime z.2 = some (k+1) := by
  intro out
  let ls := number (2*k) l
  let rs := number (2*k+1) r
  have hl := numbered_block k l (j := 2*k) (by omega)
  have hr := numbered_block k r (j := 2*k+1) (by omega)
  have ports := block_support outer cut ls rs prev
  have nd : (out.outputs.map Prod.snd).Nodup := by
    change (((Efficient.block outer cut ls rs prev).outputs).map Prod.snd).Nodup
    simp only [optimized_outputs,List.map_append,record_ports,← List.flatMap_append]
    exact addresses_unique _ (numbered_ids l r (2*k))
  have inj : Function.Injective (port out.outputs) := by
    intro i j eq
    have length : (out.outputs.map Prod.snd).length = out.outputs.length := List.length_map _
    have h : Fin.cast length.symm i = Fin.cast length.symm j :=
      (List.nodup_iff_injective_get.mp nd) (by simpa [port,List.get_eq_getElem] using eq)
    exact Fin.ext (congrArg (@Fin.val (out.outputs.map Prod.snd).length) h)
  refine ⟨⟨ProbeSix.block_at outer cut ls rs prev k hl hr,?_,ports,inj,?_⟩,?_⟩
  · intro z hz i
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz
    exact right_nonterminal cut ls s i
  · intro z hz m hm w hw u hu eq
    obtain ⟨id,i,h⟩ := (ports u hu).2
    have t := ((ports z hz).1 m hm).2 w hw
    rw [← eq,h] at t
    exact t
  · intro z hz
    change z ∈ (Efficient.block outer cut ls rs prev).outputs at hz
    rw [optimized_outputs] at hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      simp only [terminalTime,hl s hs]
    · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      simp only [terminalTime,hr s hs]

def Visible (k : ℕ) (w : Wire) := nonterminal w ∧ ∀ j, nextCut j w → j = k

def GraphWire (k : ℕ) (w : Wire) := Pairing.Fourier.fixed w ∧ (owner w).bank/2 = k

/-- Labels read the prior transcript, while graph factors use the raw
endpoints of the current numbered block. -/
structure ReadsAt (k : ℕ) (b : JunctionBank) : Prop where
  labels : ∀ r ∈ b.rows, From (Visible k) r.label
  frames : ∀ z ∈ b.outputs, From (Visible k) z.1.expand
  graph : ∀ r ∈ b.rows, From (GraphWire k) r.graphPhase

private theorem graph_nonterminal {k : ℕ} {w : Wire} (h : GraphWire k w) : nonterminal w := by
  cases w <;> simp_all [GraphWire,Pairing.Fourier.fixed,nonterminal]

omit [DecidableEq A] in
private theorem edge_graph (r : OldSite A) (R : Right Wire r.axes.length) {sw : Switch}
    (h : sw ∈ switchedEdges (probeEdges r R)) {e : Wire × Wire} (he : e ∈ sw.difference)
    (k : ℕ) (owned : r.id.bank/2 = k) : GraphWire k e.1 ∧ GraphWire k e.2 := by
  obtain ⟨q,hq,mapped⟩ := List.mem_filterMap.mp h
  obtain ⟨sub,_,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨⟨j,_⟩,_,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i,_,hq⟩ := List.mem_flatMap.mp hq
  have both : GraphWire k q.2.1 ∧ GraphWire k q.2.2 := by
    simp only [Probe.edges,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> exact ⟨⟨trivial,owned⟩,⟨trivial,owned⟩⟩
  rcases q with ⟨selector,u,v⟩
  cases selector with
  | none => simp at mapped
  | some q =>
    simp only [Option.map_some,Option.some.injEq] at mapped
    subst sw
    obtain rfl := List.mem_singleton.mp he
    exact both

private theorem row_graph (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (k : ℕ) (same : ∀ s ∈ ls++rs, s.id.bank/2 = k) (r : Row Wire)
    (mem : r ∈ (Efficient.block outer cut ls rs prev).rows) : From (GraphWire k) r.graphPhase := by
  let all := rs.flatMap (fun r => switchedEdges (probeEdges r (right cut ls r)))
  have edges (test : Wire → Bool) (e : Wire × Wire) (he : e ∈ selected all test) :
      GraphWire k e.1 ∧ GraphWire k e.2 := by
    obtain ⟨sw,hs,he⟩ := List.mem_flatMap.mp he
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp (List.mem_filter.mp hs).1
    exact edge_graph r _ h he k (same r (List.mem_append_right _ hr))
  have taps (test : Wire → Bool) (e : Endpoint Wire × Endpoint Wire)
      (he : e ∈ (selected all test).map fun (u,v) => (literal u,literal v)) :
      From (GraphWire k) e.1.expand ∧ From (GraphWire k) e.2.expand := by
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := List.mem_map.mp he
    have h := edges test (u,v) hm
    exact ⟨from_literal _ h.1,from_literal _ h.2⟩
  simp only [Efficient.block,assembleBlock,List.mem_append] at mem
  rcases mem with (h|h)|h
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have early (sub j) : From (GraphWire k) (earlyEndpoint s all (destinations cut s rs) sub j).expand := by
      apply from_endpoint
      · intro w hw
        obtain ⟨dst,_,rfl⟩ := List.mem_map.mp hw
        exact ⟨trivial,same s (List.mem_append_left _ hs)⟩
      · intro e he
        simp only [earlyEndpoint,all] at he
        exact edges _ _ he
    apply from_phasePairs
    intro e he
    rcases List.mem_append.mp he with h|h
    · obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp h
      exact ⟨early _ _,early _ _⟩
    · exact taps _ e h
  · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact from_phasePairs _ _ (taps _)
  · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact from_phasePairs _ _ (taps _)

private theorem visible_frame {j : ℕ} {p : Poly Wire} (h : From nonterminal p)
    (t : From (fun w => ∀ k, nextCut k w → k = j) p) : From (Visible j) p :=
  fun m hm => ⟨(h m hm).1,fun w hw => ⟨(h m hm).2 w hw,(t m hm).2 w hw⟩⟩

private theorem block_reads (j : ℕ) (prev : Block A) (valid : Valid j prev) (outer cut : A → Bool)
    (ls rs : List (OldSite A)) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j) :
    ReadsAt j ⟨(Efficient.block outer cut ls rs prev.outgoing).rows,prev.outputs⟩ := by
  refine ⟨?_,?_,row_graph outer cut ls rs prev.outgoing j same⟩
  · intro r hr
    apply from_add
    · apply from_lit
      simp only [Efficient.block,assembleBlock,List.mem_append] at hr
      rcases hr with (h|h)|h <;> obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h <;>
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp h <;>
        simp [Visible,leftRow,rightRow,nativeRow,nonterminal,nextCut]
    · apply from_rows
      intro f hf
      simp only [Efficient.block,assembleBlock,List.mem_append] at hr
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
    have written : m ++ [z.2] ∈ writes prev.outputs := List.mem_flatten.mpr
      ⟨mul z.1.expand (lit z.2),List.mem_map.mpr ⟨z,hz,rfl⟩,List.mem_flatMap.mpr
        ⟨m,hm,List.mem_map.mpr ⟨_,List.mem_singleton_self _,rfl⟩⟩⟩
    exact ⟨((valid.ports z hz).1 m hm).1,fun w hw => (valid.stage.2 _ written).2 w (List.mem_append_left _ hw)⟩

private theorem terminal_support {j : ℕ} {b : JunctionBank} (reads : ReadsAt j b)
    (targets : ∀ w ∈ Pairing.Fourier.targetNames b.rows, privateTime w = some j) :
    ∀ t ∈ b.bank, ∀ w ∈ t, terminalTime w ≠ none → w ∈ b.outputs.map Prod.snd := by
  let P (w : Wire) := terminalTime w ≠ none → w ∈ b.outputs.map Prod.snd
  have non (w : Wire) (h : nonterminal w) : P w := by cases w <;> simp_all [P,nonterminal,terminalTime]
  have combined : From P b.bank := by
    apply from_add
    · apply from_rows
      intro r hr
      apply from_mul (widen (reads.labels r hr) (fun w h => non w h.1))
      apply from_add (widen (reads.graph r hr) (fun w h => non w (graph_nonterminal h)))
      apply from_rows
      intro w hw
      have own := targets w (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,hw⟩))
      exact from_lit (by cases w <;> simp_all [P,privateTime,terminalTime])
    · apply from_rows
      intro z hz
      exact from_mul (widen (reads.frames z hz) (fun w h => non w h.1))
        (from_lit (fun _ => List.mem_map.mpr ⟨_,hz,rfl⟩))
  exact fun t ht w hw => (combined t ht).2 w hw

private theorem separated {j : ℕ} {b : JunctionBank} (reads : ReadsAt j b) (scope : TargetScope j b) :
    WriteSeparated b := by
  have avoidsTerminal (w : Wire) (h : nonterminal w) : w ∉ b.outputs.map Prod.snd := by
    intro hw
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hw
    have own := scope.2.1 z hz
    rw [eq] at own
    cases w <;> simp_all [nonterminal,terminalTime]
  have visible (w : Wire) (h : Visible j w) : ReadsOnly b w := by
    refine ⟨?_,avoidsTerminal w h.1⟩
    intro hw
    have time := scope.1 w hw
    have atCut : nextCut (j+1) w := by cases w <;> simp_all [privateTime,nextCut]
    have eq := h.2 _ atCut
    omega
  have graph (w : Wire) (h : GraphWire j w) : ReadsOnly b w := by
    refine ⟨?_,avoidsTerminal w (graph_nonterminal h)⟩
    intro hw
    have time := scope.1 w hw
    cases w <;> simp_all [GraphWire,Pairing.Fourier.fixed,privateTime]
  refine ⟨fun r hr => ⟨widen (reads.labels r hr) visible,widen (reads.graph r hr) graph⟩,
    fun z hz => widen (reads.frames z hz) visible,scope.2.2.1,?_⟩
  intro z hz hw
  have terminal := scope.2.1 z hz
  have privateWrite := scope.1 z.2 hw
  generalize z.2 = w at terminal privateWrite
  cases w <;> simp_all [terminalTime,privateTime]

structure Certified (j : ℕ) (b : JunctionBank) : Prop where
  address : TargetScope j b
  reads : ReadsAt j b
  targetsUnique : (b.rows.flatMap Row.targets).Nodup
  localFourier : Observed b

private theorem certify_block (j : ℕ) (prev : Block A) (valid : Valid j prev)
    (terminal : ∀ z ∈ prev.outputs, terminalTime z.2 = some j) (outer cut : A → Bool)
    (ls rs : List (OldSite A)) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j)
    (unique : ((ls++rs).map OldSite.id).Nodup) :
    Certified j ⟨(Efficient.block outer cut ls rs prev.outgoing).rows,prev.outputs⟩ := by
  let b : JunctionBank := ⟨(Efficient.block outer cut ls rs prev.outgoing).rows,prev.outputs⟩
  have targets (w : Wire) (hw : w ∈ Pairing.Fourier.targetNames b.rows) : privateTime w = some j := by
    change w ∈ ((Efficient.block outer cut ls rs prev.outgoing).rows.flatMap Row.targets).toFinset at hw
    rw [optimized_targets] at hw
    obtain ⟨s,hs,i,d,rfl⟩ := Pairing.Fourier.target_origin outer cut ls rs prev.outgoing hw
    simp [privateTime,same s hs]
  have reads : ReadsAt j b := block_reads j prev valid outer cut ls rs same
  have addresses : TargetScope j b := ⟨targets,terminal,valid.distinct,terminal_support reads targets⟩
  have distinct : (b.rows.flatMap Row.targets).Nodup := by
    change ((Efficient.block outer cut ls rs prev.outgoing).rows.flatMap Row.targets).Nodup
    rw [optimized_targets]
    exact Pairing.Fourier.distinct_targets outer cut ls rs prev.outgoing unique
  exact ⟨addresses,reads,distinct,
    observed_of_correct b (correct_of_separated b (separated reads addresses)) distinct⟩

private theorem layout_certified (cut : ℕ → A → Bool) (j : ℕ) (prev : Block A) (ps : List (Poly A))
    (valid : Valid j prev) (old : ∀ z ∈ prev.outputs, terminalTime z.2 = some j) :
    ∀ i b, (layout cut (2*j) prev ps)[i]? = some b → Certified (j+i) b := by
  have final (k : ℕ) (p : Block A) (h : Valid k p) (fresh : ∀ z ∈ p.outputs, terminalTime z.2 = some k) :
      Certified k ⟨[],p.outputs⟩ :=
    certify_block k p h fresh (fun _ => false) (fun _ => false) [] [] (by simp) (by simp)
  have full (k : ℕ) (p : Block A) (h : Valid k p) (fresh : ∀ z ∈ p.outputs, terminalTime z.2 = some k)
      (l r : Poly A) :
      Certified k ⟨(Efficient.block (cut (2*k)) (cut (2*k+1)) (number (2*k) l) (number (2*k+1) r) p.outgoing).rows,
        p.outputs⟩ :=
    certify_block k p h fresh _ _ _ _
      (fun s hs => (List.mem_append.mp hs).elim (numbered_block k l (by omega) s)
        (numbered_block k r (by omega) s)) (numbered_ids l r (2*k))
  induction ps using List.twoStepInduction generalizing j prev with
  | nil =>
    rintro (_|i) b h
    · obtain rfl := Option.some.inj h
      exact final j prev valid old
    · simp [layout] at h
  | singleton l =>
    rintro (_|(_|i)) b h
    · obtain rfl := Option.some.inj h
      exact full j prev valid old l []
    · obtain rfl := Option.some.inj h
      have next := adjacent_valid j (cut (2*j)) (cut (2*j+1)) l [] prev.outgoing
      exact final (j+1) _ next.1 next.2
    · simp [layout] at h
  | cons_cons l r tail ih =>
    rintro (_|i) b h
    · obtain rfl := Option.some.inj h
      exact full j prev valid old l r
    · let p := Efficient.block (cut (2*j)) (cut (2*j+1)) (number (2*j) l) (number (2*j+1) r) prev.outgoing
      have ready := adjacent_valid j (cut (2*j)) (cut (2*j+1)) l r prev.outgoing
      have elem : (layout cut (2*(j+1)) p tail)[i]? = some b := by
        simpa only [layout,p,List.getElem?_cons_succ,Nat.mul_add,Nat.mul_one] using h
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (j+1) p ready.1 ready.2 i b elem

theorem stage_certified (cut : ℕ → A → Bool) (ps : List (Poly A)) (i : Clock (stages cut ps)) :
    Certified i.val ((stages cut ps).get i) := by
  simpa only [Nat.zero_add,List.get_eq_getElem] using
    layout_certified cut 0 _ ps empty_valid (by simp) i.val _ (List.getElem?_eq_getElem i.isLt)

theorem address_scope (cut : ℕ → A → Bool) (ps : List (Poly A)) (i : Clock (stages cut ps)) :
    TargetScope i.val ((stages cut ps).get i) := (stage_certified cut ps i).address

open scoped Classical in
theorem contracted (cut : ℕ → A → Bool) (ps : List (Poly A)) (base out : Basis) :
    let bs := stages cut ps
    (∑ a : (i : Clock bs) → Choices (bs.get i),
      ∏ i : Clock bs, writeWeight (bs.get i) out (a i) *
        phase (eval (bs.get i).bank (mixed i.val (input bs a base) out))) =
      if ∀ i : Clock bs, Supported (bs.get i) (mixed i.val base out) out then
        ∏ i : Clock bs, phase (Junction.Fourier.graph (bs.get i).rows (mixed i.val base out)) else 0 := by
  apply contracted_of_stages _ (address_scope cut ps)
  · rw [stage_banks]
    exact (ProbeSix.rewrite_local_positive cut ps).1
  · intro b h
    obtain ⟨i,rfl⟩ := List.get_of_mem h
    exact (stage_certified cut ps i).localFourier

open Circuit Circuit.CutKernel Circuit.TerminalChain in
theorem scheduled_matrix (cut : ℕ → A → Bool) (ps : List (Poly A)) (x y : Basis) :
    let bs := stages cut ps
    let c := active bs
    execute c.steps (NativeBank.basis (x ∘ Subtype.val)) (y ∘ Subtype.val) =
      (∏ i : Clock bs, phase (eval (bs.get i).bank (mixed i.val x y))) *
        entries (before bs bs.length) (x ∘ Subtype.val) (y ∘ Subtype.val) :=
  scheduled_matrix_of_stages (stages cut ps) x y

end DepthReduction.Efficient.ProbeSix.WriteKernel
