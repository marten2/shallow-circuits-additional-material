module

public import DepthReduction.Efficient.ProbeSixTerminalShape

/-! # Degrees of the three banks after prepending an empty bank -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Pairing Junction Paper.Composition Paper.Restoration SiteCompiler

variable {A : Type} [DecidableEq A]

private theorem label_degree (r : Row Wire) (d : ℕ) (positive : 1 ≤ d)
    (hin : ∀ f ∈ r.incoming, degreeLE f.expand d) : degreeLE r.label d := by
  apply degree_add (degree_mono (degree_lit _) positive)
  apply degree_sum
  intro p hp
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
  exact hin f hf

private theorem body_degree (r : Row Wire) (d : ℕ) (positive : 1 ≤ d)
    (graph : degreeLE r.graphPhase d) :
    degreeLE (r.graphPhase ++ Bank.sum (r.targets.map lit)) d := by
  apply degree_add graph
  apply degree_sum
  intro p hp
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
  exact degree_mono (degree_lit w) positive

private theorem degree_graph (r : Row Wire) : degreeLE r.graphPhase 4 := by
  apply degree_quadratic (d := 2)
  intro p hp
  obtain ⟨⟨u, v⟩, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨u.degree, v.degree⟩

private theorem literal_degree (w : Wire) : degreeLE (literal w).expand 1 := by
  simp [literal, Endpoint.expand, Bank.sum, Bank.quadratic, lit, degreeLE]

/-- A predicate of length at most one leaves the second and third probe
selectors absent, giving asymmetric rail degrees (1 on the true rail and
at most 2 on the false rail). -/
theorem probe_correction_len_one {α : Type*} (p : Probe α) (t : List α) (ht : t.length ≤ 1) :
    degreeLE (p.correction t true) 1 ∧ degreeLE (p.correction t false) 2 := by
  have h1 : t[1]? = none := List.getElem?_eq_none (by omega)
  have h2 : t[2]? = none := List.getElem?_eq_none (by omega)
  constructor
  · change degreeLE (lit (p.e true) ++ Probe.gate t[1]? (lit (p.s true) ++ Probe.gate t[2]? (lit (p.f false)))) 1
    simp only [h1, h2, Probe.gate, Option.elim_none]
    exact degree_add (degree_lit _) (degree_add (degree_lit _) (degree_lit _))
  · change degreeLE (lit (p.e false) ++ Probe.gate t[0]? (lit (p.s false) ++ Probe.gate t[2]? (lit (p.f true)))) 2
    simp only [h2, Probe.gate, Option.elim_none]
    apply degree_add (degree_mono (degree_lit _) (by decide))
    exact Probe.gate_degree _ _ (degree_add (degree_lit _) (degree_lit _))

/-- With an empty left bank and no incoming frames, only right rows appear,
and each right row has linear label and quadratic graph phase. -/
theorem empty_left_rows_degree (outer inner : A → Bool) (rs : List (OldSite A)) :
    degreeLE (Junction.compile (Efficient.block outer inner [] rs []).rows) 3 := by
  apply degree_sum
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  simp only [Efficient.block, assembleBlock, List.flatMap_nil, List.nil_append,
    List.append_nil] at hr
  obtain ⟨s, _, hi⟩ := List.mem_flatMap.mp hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
  apply degree_mul (a := 1) (b := 2)
  · exact label_degree _ 1 le_rfl (fun f hf => by simp [rightRow] at hf)
  · apply body_degree _ 2 (by decide)
    apply degree_quadratic (d := 1)
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨a, b⟩, _, eq⟩ := List.mem_map.mp huv
    cases eq
    exact ⟨literal_degree a, literal_degree b⟩

private theorem empty_left_term_len (inner : A → Bool) (r : OldSite A)
    (sub : List (Fin r.axes.length)) (idx : Fin ((right inner [] r).terms sub).length) :
    (((right inner [] r).terms sub).get idx).length ≤ 1 := by
  have hmem : ((right inner [] r).terms sub).get idx ∈ (right inner [] r).terms sub :=
    List.get_mem ..
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hmem
  change ((right inner [] r).terms sub).get idx ∈ inherited inner [] r j at hj
  simp only [inherited, predecessors, List.flatMap_nil, List.map_nil, Bank.sum,
    List.flatten_nil, List.append_nil, lit, List.mem_singleton] at hj
  rw [hj]
  simp

/-- With an empty left bank, every inherited predicate is a single literal,
so the two shifted rails have degrees 1 and 2 and every singlet is cubic. -/
theorem empty_left_corrected_degree (inner : A → Bool) (r : OldSite A) (i : Fin r.axes.length) :
    degreeLE (Efficient.corrected r (right inner [] r) i) 3 := by
  let R := right inner [] r
  have herr_true sub v : degreeLE (Efficient.errorAt r R sub true v) 1 := by
    apply degree_sum
    intro p hp
    obtain ⟨⟨j, k⟩, _, hh⟩ := List.mem_flatMap.mp hp
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hh
    exact (probe_correction_len_one _ _ (empty_left_term_len inner r sub idx)).1
  have herr_false sub v : degreeLE (Efficient.errorAt r R sub false v) 2 := by
    apply degree_sum
    intro p hp
    obtain ⟨⟨j, k⟩, _, hh⟩ := List.mem_flatMap.mp hp
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hh
    exact (probe_correction_len_one _ _ (empty_left_term_len inner r sub idx)).2
  have hshift_true sub e o : degreeLE (Efficient.shifted r R sub true e o) 1 :=
    degree_add (degree_add (degree_lit _) (herr_true sub e)) (herr_true sub o)
  have hshift_false sub e o : degreeLE (Efficient.shifted r R sub false e o) 2 :=
    degree_add (degree_add (degree_mono (degree_lit _) (by decide)) (herr_false sub e))
      (herr_false sub o)
  apply degree_add (degree_add (degree_mono (degree_lit _) (by decide))
    (degree_mono (degree_lit _) (by decide)))
  apply degree_sum
  intro p hp
  obtain ⟨sub, _, rfl⟩ := List.mem_map.mp hp
  apply degree_sum
  intro q hq
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨e, o⟩, _, eq⟩ := List.mem_map.mp hab
  cases eq
  exact degree_mul (hshift_true sub e o) (hshift_false sub e o)

/-- The terminal writes emitted by a block with empty left bank have degree at most four. -/
theorem empty_left_outputs_degree (outer inner : A → Bool) (rs : List (OldSite A)) :
    degreeLE (writes (Efficient.block outer inner [] rs []).outputs) 4 := by
  apply degree_sum
  intro p hp
  obtain ⟨⟨f, w⟩, hf, rfl⟩ := List.mem_map.mp hp
  apply degree_mul (a := 3) (b := 1) _ (degree_lit w)
  simp only [Efficient.block, assembleBlock, List.flatMap_nil, List.nil_append] at hf
  obtain ⟨⟨s, z⟩, hz, hi⟩ := List.mem_flatMap.mp hf
  obtain ⟨r, _, eq⟩ := List.mem_map.mp hz
  cases eq
  obtain ⟨i, _, eq⟩ := List.mem_map.mp hi
  cases eq
  exact empty_left_corrected_degree inner s i

/-- The second block receives only cubic outgoing frames from an empty-left
first block, so its compiled rows have degree at most 3 + 4 = 7. -/
theorem padded_second_rows_degree (outer inner next nextInner : A → Bool)
    (b0 ls rs : List (OldSite A)) :
    degreeLE (Junction.compile (Efficient.block next nextInner ls rs
      (Efficient.block outer inner [] b0 []).outgoing).rows) 7 := by
  apply degree_sum
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  apply degree_mul (a := 3) (b := 4)
  · apply label_degree r 3 (by decide)
    intro f hf
    simp only [Efficient.block, assembleBlock, List.mem_append] at hr
    rcases hr with (hL | hR) | hN
    · obtain ⟨s, _, hi⟩ := List.mem_flatMap.mp hL
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
      obtain ⟨⟨v, frame⟩, hv, hit⟩ := List.mem_flatMap.mp hf
      obtain ⟨w, _, eq⟩ := List.mem_map.mp hv
      cases eq
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hit
      exact empty_left_corrected_degree inner v j
    · obtain ⟨s, _, hi⟩ := List.mem_flatMap.mp hR
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
      simp [rightRow] at hf
    · obtain ⟨s, _, hi⟩ := List.mem_flatMap.mp hN
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
      simp [nativeRow] at hf
  · exact body_degree r 4 (by decide) (degree_graph r)

private theorem block_writes_degree_seven (outer inner : A → Bool) (ls rs : List (OldSite A))
    (prior : Frames A) : degreeLE (writes (Efficient.block outer inner ls rs prior).outputs) 7 := by
  apply degree_sum
  intro p hp
  obtain ⟨⟨f, w⟩, hf, rfl⟩ := List.mem_map.mp hp
  apply degree_mul (a := 6) (b := 1) _ (degree_lit w)
  simp only [Efficient.block, assembleBlock, List.mem_append] at hf
  rcases hf with h | h
  · obtain ⟨s, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i, _, eq⟩ := List.mem_map.mp hi
    cases eq
    exact degree_mono ((left s none).degree_corrected i) (by decide)
  · obtain ⟨⟨s, z⟩, hz, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨r, _, eq⟩ := List.mem_map.mp hz
    cases eq
    obtain ⟨i, _, eq⟩ := List.mem_map.mp hi
    cases eq
    exact Efficient.corrected_degree s (right inner ls s) i

/-- Prepending an empty bank to a three-bank chain emits three banks whose
head is cubic and whose remaining two banks have degree at most seven. -/
theorem rewrite_padded_three_degrees (cut : ℕ → A → Bool) (ps : List (Poly A))
    (h : ps.length = 3) :
    ∀ j p, (Efficient.rewrite cut ([] :: ps))[j]? = some p →
      degreeLE p (if j = 0 then 3 else 7) := by
  obtain ⟨b0, b1, b2, rfl⟩ : ∃ b0 b1 b2, ps = [b0, b1, b2] := by
    rcases ps with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, tail⟩⟩⟩ <;> simp_all
  have hnum0 : number 0 ([] : Poly A) = [] := rfl
  intro j p hp
  rcases j with _ | (_ | (_ | j))
  · simp only [Efficient.rewrite, Efficient.emit, hnum0, List.getElem?_cons_zero,
      Option.some.injEq] at hp
    subst p
    exact degree_add (empty_left_rows_degree _ _ _) (by simp [writes, Bank.sum, degreeLE])
  · simp only [Efficient.rewrite, Efficient.emit, hnum0, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hp
    subst p
    exact degree_add (padded_second_rows_degree _ _ _ _ _ _ _)
      (degree_mono (empty_left_outputs_degree _ _ _) (by decide))
  · simp only [Efficient.rewrite, Efficient.emit, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hp
    subst p
    exact block_writes_degree_seven _ _ _ _ _
  · simp [Efficient.rewrite, Efficient.emit] at hp

/-- Transfer the padded three-bank degree profile to the physical steps. -/
theorem physical_padded_three_degrees (s : RoundState) (ps : List (Poly s.chain.Name))
    (hbanks : s.chain.banks = [] :: ps) (hlen : ps.length = 3) :
    ∀ j st, (nextRound s (physicalExtra s)).steps[j]? = some st →
      degreeLE st.bank (if j = 0 then 3 else 7) := by
  apply physical_degree_of_index
  change ∀ j p, (Efficient.rewrite s.chain.cut s.chain.banks)[j]? = some p → _
  rw [hbanks]
  exact rewrite_padded_three_degrees s.chain.cut ps hlen

/-- Every physical bank after a padded three-bank pass has degree at most eight. -/
theorem physical_padded_three_degree_eight (s : RoundState) (ps : List (Poly s.chain.Name))
    (hbanks : s.chain.banks = [] :: ps) (hlen : ps.length = 3) :
    ∀ st ∈ (nextRound s (physicalExtra s)).steps, degreeLE st.bank 8 := by
  intro st hs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp hs
  exact degree_mono (physical_padded_three_degrees s ps hbanks hlen j st
    (List.getElem?_eq_some_iff.mpr hj))
    (by by_cases a : j = 0 <;> simp [a])

/-- The first physical bank after a padded three-bank pass is cubic. -/
theorem physical_padded_three_head_cubic (s : RoundState) (ps : List (Poly s.chain.Name))
    (hbanks : s.chain.banks = [] :: ps) (hlen : ps.length = 3) :
    ∀ st, (nextRound s (physicalExtra s)).steps.head? = some st → degreeLE st.bank 3 := by
  intro st hst
  have h0 : (nextRound s (physicalExtra s)).steps[0]? = some st := by
    rwa [← List.head?_eq_getElem?]
  simpa using physical_padded_three_degrees s ps hbanks hlen 0 st h0

end DepthReduction.Efficient.ProbeSix
