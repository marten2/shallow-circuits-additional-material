module

public import DepthReduction.WriteIncidence

/-! # Addresses introduced by the junction itself

All factors to the right of a row label are allocated in the current block.
Only the incoming part of the label can read a changing wire of its predecessor.
-/

@[expose] public section

namespace DepthReduction.Pairing
open Bank Junction SiteCompiler

private theorem switch_owners [DecidableEq α] (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    {sw : Switch} (hsw : sw ∈ switches (right cut ls r)) {e : Wire × Wire} (he : e ∈ sw.difference) :
    owner e.1 = r.id ∧ owner e.2 = r.id := by
  obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp hsw
  obtain ⟨⟨j,_⟩,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨v,hop⟩,hh,rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨u,k⟩,_,eq⟩ := List.mem_map.mp hh
  cases eq
  obtain ⟨rail,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem from_endpoint (p : Endpoint Wire) (P : Wire → Prop)
    (litOk : ∀ w ∈ p.literals, P w) (pairOk : ∀ e ∈ p.products, P e.1 ∧ P e.2) :
    From P p.expand := by
  apply from_add (from_rows _ _ fun w h => from_lit (litOk w h))
  simp only [quadratic,List.map_map]
  apply from_rows
  intro e he
  exact from_mul (from_lit (pairOk e he).1) (from_lit (pairOk e he).2)

theorem from_literal (w : Wire) (h : P w) : From P (literal w).expand := by
  apply from_endpoint <;> simp [literal,h]

theorem from_phasePairs (es : List (Endpoint Wire × Endpoint Wire))
    (P : Wire → Prop) (h : ∀ e ∈ es, From P e.1.expand ∧ From P e.2.expand) : From P (phasePairs es) := by
  simp only [phasePairs,quadratic,List.map_map]
  apply from_rows
  intro e he
  exact from_mul (h e he).1 (h e he).2

def rowBody (row : Row Wire) := row.graphPhase ++ sum (row.targets.map lit)

def FreshRow (w : Wire) (row : Row Wire) := row.native ≠ w ∧ From (· ≠ w) (rowBody row)

/-- The non-inherited part of each row uses only its block's site names and
the supplied switch endpoints. -/
theorem assembled_scope [DecidableEq α] {outer cut : α → Bool} {ls rs : List (OldSite α)}
    (previous : Frames α) (all : List Switch) (frame : (s : OldSite α) → Fin s.axes.length → FrameTerm Wire)
    (P : Wire → Prop) (leftOK : ∀ s ∈ ls, ∀ v, owner v = s.id → P v)
    (rightOK : ∀ s ∈ rs, ∀ v, owner v = s.id → P v)
    (edges : ∀ sw ∈ all, ∀ e ∈ sw.difference, P e.1 ∧ P e.2)
    {row : Row Wire} (hrow : row ∈ (assembleBlock outer cut ls rs previous all frame).rows) :
    P row.native ∧ From P (rowBody row) := by
  have taps (test : Wire → Bool) (e : Wire × Wire) (he : e ∈ selected all test) :
      P e.1 ∧ P e.2 := by
    obtain ⟨sw,hs,he⟩ := List.mem_flatMap.mp he
    exact edges sw (List.mem_filter.mp hs).1 e he
  have literalTaps (test : Wire → Bool) (e : Endpoint Wire × Endpoint Wire)
      (he : e ∈ (selected all test).map fun (u,v) => (literal u,literal v)) :
      From P e.1.expand ∧ From P e.2.expand := by
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := List.mem_map.mp he
    exact ⟨from_literal _ (taps _ _ hm).1,from_literal _ (taps _ _ hm).2⟩
  simp only [assembleBlock,List.mem_append] at hrow
  rcases hrow with (h|h)|h
  · obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    let dest := destinations cut s rs
    have early (sub j) : From P (earlyEndpoint s all dest sub j).expand := by
      apply from_endpoint
      · intro v hv
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
        exact leftOK s hs _ rfl
      · intro e he; simp only [earlyEndpoint] at he; exact taps _ e he
    refine ⟨leftOK s hs _ rfl,from_add (from_phasePairs _ _ ?_) (from_rows _ _ ?_)⟩
    · intro e he
      rcases List.mem_append.mp he with h | h
      · obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp h
        exact ⟨early _ _,early _ _⟩
      · exact literalTaps _ _ h
    · intro v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact from_lit (leftOK s hs _ rfl)
  · obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    refine ⟨rightOK s hs _ rfl,from_add (from_phasePairs _ _ (literalTaps _)) (from_rows _ _ ?_)⟩
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact from_lit (rightOK s hs _ rfl)
  · obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨leftOK s hs _ rfl,from_add (from_phasePairs _ _ (literalTaps _)) (by change From P []; simp [From])⟩

theorem junction_fresh [DecidableEq α] {outer cut : α → Bool} {ls rs : List (OldSite α)}
    (previous : Frames α) (w : Wire) (hl : ∀ s ∈ ls, s.id ≠ owner w) (hr : ∀ s ∈ rs, s.id ≠ owner w)
    {row : Row Wire} (hrow : row ∈ (makeBlock outer cut ls rs previous).rows) : FreshRow w row := by
  have fresh {v : Wire} {s : OldSite α} (hs : s.id ≠ owner w) (hv : owner v = s.id) : v ≠ w := by
    rintro rfl
    exact hs hv.symm
  apply assembled_scope previous _ _ (· ≠ w)
    (fun s hs _ => fresh (hl s hs)) (fun s hs _ => fresh (hr s hs)) _ hrow
  intro sw hsw e he
  obtain ⟨s,hs,swIn⟩ := List.mem_flatMap.mp hsw
  obtain ⟨h1,h2⟩ := switch_owners cut ls s swIn he
  exact ⟨fresh (hr s hs) h1,fresh (hr s hs) h2⟩

end DepthReduction.Pairing
