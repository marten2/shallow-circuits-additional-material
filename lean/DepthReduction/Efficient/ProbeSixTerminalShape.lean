module

public import DepthReduction.Efficient.ProbeSixTerminalDegree
public import DepthReduction.Efficient.ProbeSixIterations

/-! # Degrees of the three banks after an odd terminal pass -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Pairing Junction Paper.Composition Paper.Restoration SiteCompiler

variable {A : Type} [DecidableEq A]

private theorem label_degree (r : Row Wire) (d : ℕ) (positive : 1 ≤ d)
    (hin : ∀ f ∈ r.incoming, degreeLE f.expand d) : degreeLE r.label d := by
  apply degree_add (degree_mono (degree_lit _) positive)
  apply degree_sum
  intro p hp
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  exact hin f hf

private theorem body_degree (r : Row Wire) (d : ℕ) (positive : 1 ≤ d)
    (graph : degreeLE r.graphPhase d) : degreeLE (r.graphPhase ++ Bank.sum (r.targets.map lit)) d := by
  apply degree_add graph
  apply degree_sum
  intro p hp
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
  exact degree_mono (degree_lit w) positive

private theorem degree_graph (r : Row Wire) : degreeLE r.graphPhase 4 := by
  apply degree_quadratic (d := 2)
  intro p hp
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨u.degree,v.degree⟩

private theorem empty_previous_degree (outer inner : A → Bool) (ls rs : List (OldSite A)) :
    degreeLE (Junction.compile (Efficient.block outer inner ls rs []).rows) 5 := by
  apply degree_sum
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have empty : r.incoming = [] := by
    simp only [Efficient.block, assembleBlock, List.mem_append] at hr
    rcases hr with (h|h)|h
    all_goals
      obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
      rfl
  exact degree_mul (label_degree r 1 le_rfl (fun f hf => by simp [empty] at hf))
    (body_degree r 4 (by decide) (degree_graph r))

private theorem block_writes_degree (outer inner : A → Bool) (ls rs : List (OldSite A))
    (prior : Frames A) : degreeLE (writes (Efficient.block outer inner ls rs prior).outputs) 7 := by
  apply degree_sum
  intro p hp
  obtain ⟨⟨f,w⟩,hf,rfl⟩ := List.mem_map.mp hp
  apply degree_mul (a := 6) (b := 1) _ (degree_lit w)
  simp only [Efficient.block, assembleBlock, List.mem_append] at hf
  rcases hf with h|h
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hi
    cases eq
    exact degree_mono ((left s none).degree_corrected i) (by decide)
  · obtain ⟨⟨s,z⟩,hz,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨r,_,eq⟩ := List.mem_map.mp hz
    cases eq
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hi
    cases eq
    exact Efficient.corrected_degree s (right inner ls s) i

omit [DecidableEq A] in
private theorem left_only_graph_degree (s : OldSite A) (i : Fin s.axes.length) (fs : List (FrameTerm Wire)) :
    degreeLE (leftRow s [none] [] i fs).graphPhase 2 := by
  apply degree_quadratic (d := 1)
  intro p hp
  obtain ⟨⟨u,v⟩,h,rfl⟩ := List.mem_map.mp hp
  simp only [leftRow, leftPhase, direct, selected, List.filter_nil, List.flatMap_nil, List.map_nil,
    List.append_nil, earlyPairs] at h
  obtain ⟨sub,_,hsub⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨a,b⟩,_,eq⟩ := List.mem_map.mp hsub
  cases eq
  constructor <;> simpa [earlyEndpoint, selected, Endpoint.expand, Bank.sum, Bank.quadratic] using degree_lit _

private theorem one_right_previous_degree (outer inner next nextInner : A → Bool)
    (ls rs last : List (OldSite A)) :
    degreeLE (Junction.compile (Efficient.block next nextInner last []
      (Efficient.block outer inner ls rs []).outgoing).rows) 8 := by
  apply degree_sum
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  simp only [Efficient.block, assembleBlock, List.flatMap_nil, List.append_nil,
    List.mem_append] at hr
  rcases hr with h|h
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    have incoming : ∀ f ∈ (leftRow s (destinations nextInner s []) [] i
        (Pairing.incoming next (Efficient.block outer inner ls rs []).outgoing s.axes[i])).incoming,
        degreeLE f.expand 6 := by
      intro f hf
      obtain ⟨⟨v,frame⟩,hv,hit⟩ := List.mem_flatMap.mp hf
      obtain ⟨w,_,eq⟩ := List.mem_map.mp hv
      cases eq
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
      exact Efficient.corrected_degree v (right inner ls v) j
    apply degree_mul (a := 6) (b := 2) (label_degree _ _ (by decide) incoming)
    apply body_degree _ _ (by decide)
    exact left_only_graph_degree s i _
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    simp [nativeRow, selected, Row.compile, Row.graphPhase, Bank.sum, Bank.quadratic, Bank.mul, degreeLE]

/-- An odd pass on three banks has head arity five, middle arity eight,
and a final arity-four write. -/
theorem rewrite_three_degrees (cut : ℕ → A → Bool) (ps : List (Poly A)) (h : ps.length = 3) :
    ∀ j p, (Efficient.rewrite cut ps)[j]? = some p → degreeLE p (if j = 0 then 5 else if j = 1 then 8 else 4) := by
  obtain ⟨l, r, m, rfl⟩ : ∃ l r m, ps = [l,r,m] := by
    rcases ps with _|⟨l,r|⟨r,m|⟨m,tail⟩⟩⟩ <;> simp_all
  intro j p hp
  rcases j with _|(_|(_|j))
  · simp only [Efficient.rewrite, Efficient.emit, List.getElem?_cons_zero, Option.some.injEq] at hp
    subst p
    exact degree_add (empty_previous_degree _ _ _ _) (by simp [writes, Bank.sum, degreeLE])
  · simp only [Efficient.rewrite, Efficient.emit, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hp
    subst p
    exact degree_add (one_right_previous_degree _ _ _ _ _ _ _)
      (degree_mono (block_writes_degree _ _ _ _ _) (by decide))
  · have last : (Efficient.rewrite cut [l,r,m]).getLast? = some p := by
      simpa [Efficient.rewrite, Efficient.emit] using hp
    exact odd_rewrite_last_degree _ _ (by simp) _ last
  · simp [Efficient.rewrite, Efficient.emit] at hp

/-- Indexed degree bounds transfer through restriction and spectator insertion. -/
theorem physical_degree_of_index (s : RoundState) (d : ℕ → ℕ)
    (degree : ∀ j p, s.chain.banks[j]? = some p → degreeLE p (d j)) :
    ∀ j st, s.steps[j]? = some st → degreeLE st.bank (d j) := by
  intro j last found
  rw [RoundState.steps, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨st,hst,rfl⟩ := found
  rw [ActiveChain.steps, List.getElem?_map, Option.map_eq_some_iff] at hst
  obtain ⟨⟨p,i⟩,hp,rfl⟩ := hst
  have source : s.chain.banks[j]? = some p.val := by
    calc
      s.chain.banks[j]? = ((s.chain.banks.attach.zipIdx.map Prod.fst).map Subtype.val)[j]? := by
        rw [List.zipIdx_map_fst, List.attach_map_subtype_val]
      _ = some p.val := by rw [List.map_map, List.getElem?_map, hp]; rfl
  have small := s.chain.restrict_degree p (d j) (degree j p.val source)
  intro t ht
  obtain ⟨term, mem, rfl⟩ := List.mem_map.mp ht
  simpa only [List.length_map] using small term mem

/-- Every physical bank of the added three-to-three pass has degree at
most eight, with sharper bounds at the two ends. -/
theorem physical_next_three_degrees (s : RoundState) (h : s.chain.banks.length = 3) :
    ∀ j st, (nextRound s (physicalExtra s)).steps[j]? = some st →
      degreeLE st.bank (if j = 0 then 5 else if j = 1 then 8 else 4) := by
  apply physical_degree_of_index
  exact rewrite_three_degrees s.chain.cut s.chain.banks h

theorem physical_next_three_degree_eight (s : RoundState) (h : s.chain.banks.length = 3) :
    ∀ st ∈ (nextRound s (physicalExtra s)).steps, degreeLE st.bank 8 := by
  intro st hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem.mp hs
  exact degree_mono (physical_next_three_degrees s h j st (List.getElem?_eq_some_iff.mpr hj))
    (by by_cases a : j = 0 <;> by_cases b : j = 1 <;> simp [a,b])

private theorem short_rewrite_degree (cut : ℕ → A → Bool) (ps : List (Poly A))
    (h : ps.length ≤ 2) : ∀ p ∈ Efficient.rewrite cut ps, degreeLE p 8 := by
  intro p hp
  rcases ps with _|⟨l,r|⟨r,tail⟩⟩
  · have eq : p = [] := by simpa [Efficient.rewrite, Efficient.emit, writes, Bank.sum] using hp
    subst p
    simp [degreeLE]
  · simp only [Efficient.rewrite, Efficient.emit, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl
    · exact degree_add (degree_mono (empty_previous_degree _ _ _ _) (by decide)) (by simp [writes, Bank.sum, degreeLE])
    · exact degree_mono (block_writes_degree _ _ _ _ _) (by decide)
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
    subst tail
    simp only [Efficient.rewrite, Efficient.emit, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl
    · exact degree_add (degree_mono (empty_previous_degree _ _ _ _) (by decide)) (by simp [writes, Bank.sum, degreeLE])
    · exact degree_mono (block_writes_degree _ _ _ _ _) (by decide)

/-- A small terminal chain either retains the low seed arity or has at
most one numbered block and its terminal write. -/
theorem RoundOf.small_degree_eight {seed c : ActiveChain} (reachable : RoundOf seed c)
    (seedDegree : ∀ p ∈ seed.banks, degreeLE p 8) (small : c.banks.length ≤ 2) :
    ∀ p ∈ c.banks, degreeLE p 8 := by
  cases reachable with
  | first => exact seedDegree
  | @next prior _ =>
    rw [Placement.next_count] at small
    unfold pairCount at small
    exact short_rewrite_degree prior.cut prior.banks (by omega)

/-- The physical step list preserves a uniform degree bound from its chain. -/
theorem physical_degree_of_chain (s : RoundState) (d : ℕ)
    (h : ∀ p ∈ s.chain.banks, degreeLE p d) : ∀ st ∈ s.steps, degreeLE st.bank d := by
  intro st hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem.mp hs
  exact physical_degree_of_index s (fun _ => d) (fun _ p hp => h p (List.mem_of_getElem? hp))
    j st (List.getElem?_eq_some_iff.mpr hj)

end DepthReduction.Efficient.ProbeSix
