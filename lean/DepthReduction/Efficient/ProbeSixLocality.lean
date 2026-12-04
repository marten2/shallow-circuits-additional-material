module

public import DepthReduction.BankLocality
public import DepthReduction.Efficient.Pairing

/-! # Cut locality of the emitted six-qubit rewrite -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Junction Pairing SiteCompiler

variable {A : Type}

private theorem from_mono {P Q : A → Prop} (h : From P p) (sub : ∀ a, P a → Q a) : From Q p :=
  fun t ht => ⟨(h t ht).1, fun a ha => sub a ((h t ht).2 a ha)⟩

private theorem correction_scope (r : OldSite A) (sub : List (Fin r.axes.length)) (j i : ℕ)
    (t : List Wire) (rail : Bool) (P : Wire → Prop)
    (control : ∀ w ∈ t, P w) (record : ∀ w, owner w = r.id → P w) :
    From P ((path r.id (sub.map Fin.val) j i).correction t rail) := by
  have gate (o : ℕ) {g : Poly Wire} (hg : From P g) : From P (Probe.gate t[o]? g) := by
    cases eq : t[o]? with
    | none => simpa [Probe.gate, eq] using hg
    | some w =>
      rw [Probe.gate]
      exact from_mul (from_lit (control w (List.mem_of_getElem? eq))) hg
  exact from_add (from_lit (record _ rfl))
    (gate _ (from_add (from_lit (record _ rfl)) (gate _ (from_lit (record _ rfl)))))

variable [DecidableEq A]

private theorem right_scope (cut : A → Bool) (ls : List (OldSite A)) (r : OldSite A)
    (P : Wire → Prop) (leftOK : ∀ l ∈ ls, ∀ w, owner w = l.id → P w)
    (rightOK : ∀ w, owner w = r.id → P w) (i : Fin r.axes.length) :
    From P ((Efficient.frame r (right cut ls r) i).expand) := by
  let R := right cut ls r
  have error sub rail x : From P (errorAt r R sub rail x) := by
    intro t ht
    obtain ⟨g,hg,h⟩ := List.mem_flatten.mp ht
    obtain ⟨⟨j,_⟩,_,hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨idx,_,rfl⟩ := List.mem_map.mp hg
    apply correction_scope r sub j idx _ rail P _ rightOK t h
    intro w hw
    obtain ⟨_,owners,origin⟩ := predicate_origin cut ls r sub idx
    rcases origin with same | ⟨l,hl,same,_⟩
    · exact rightOK _ ((owners w hw).trans same)
    · exact leftOK l hl _ ((owners w hw).trans same.symm)
  have shift sub rail x y : From P (Efficient.shifted r R sub rail x y) :=
    from_add (from_add (from_lit (rightOK _ rfl)) (error sub rail x)) (error sub rail y)
  change From P (corrected r R i)
  apply from_add (from_add (from_lit (rightOK _ rfl)) (from_lit (rightOK _ rfl)))
  apply from_rows
  intro sub _
  simp only [singlet,quadratic,List.map_map]
  apply from_rows
  rintro ⟨x,y⟩ _
  exact from_mul (shift sub true x y) (shift sub false x y)

omit [DecidableEq A] in
private theorem edge_owners (r : OldSite A) (R : Right Wire r.axes.length) {sw : Switch}
    (h : sw ∈ switchedEdges (probeEdges r R)) {e : Wire × Wire} (he : e ∈ sw.difference) :
    owner e.1 = r.id ∧ owner e.2 = r.id := by
  obtain ⟨q,hq,mapped⟩ := List.mem_filterMap.mp h
  obtain ⟨sub,_,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨⟨j,_⟩,_,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i,_,hq⟩ := List.mem_flatMap.mp hq
  have own : owner q.2.1 = r.id ∧ owner q.2.2 = r.id := by
    simp only [Probe.edges,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  rcases q with ⟨selector,u,v⟩
  cases selector with
  | none => simp at mapped
  | some s =>
    simp only [Option.map_some,Option.some.injEq] at mapped
    subst sw
    obtain rfl := List.mem_singleton.mp he
    exact own

private def scopeAt (j : ℕ) (w : Wire) := ∀ k, nextCut k w → k = j

private theorem of_owner {w : Wire} (h : (owner w).bank / 2 = j) : scopeAt (j+1) w :=
  fun _ hk => (nextCut_owner hk).trans (congrArg (· + 1) h)

theorem block_at (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A) (j : ℕ)
    (leftOK : ∀ l ∈ ls, l.id.bank / 2 = j) (rightOK : ∀ r ∈ rs, r.id.bank / 2 = j) :
    PrevAt (j+1) (Efficient.block outer cut ls rs prev) := by
  have scope (r : OldSite A) (hr : r ∈ rs) (i : Fin r.axes.length) :
      From (scopeAt (j+1)) ((Efficient.frame r (right cut ls r) i).expand) :=
    right_scope cut ls r _ (fun l hl _ h => of_owner (h ▸ leftOK l hl))
      (fun _ h => of_owner (h ▸ rightOK r hr)) i
  constructor
  · intro z hz i
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    exact scope r hr i
  · apply from_rows
    rintro ⟨f,w⟩ h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨l,hl,hi⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp hi
      cases eq
      exact from_mul (from_mono (left_local_origin l i) (fun _ eq => of_owner (eq ▸ leftOK l hl)))
        (from_lit (by simp [nextCut]))
    · obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
      obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      cases eq
      exact from_mul (scope r hr i) (from_lit (by simp [nextCut]))

private def nearCut (j : ℕ) (w : Wire) := ∀ k, nextCut k w → k = j ∨ k = j+1

private theorem junction_at (outer cut : A → Bool) (ls rs : List (OldSite A))
    (prev : Block A) (j : ℕ) (prior : PrevAt j prev)
    (leftOK : ∀ l ∈ ls, l.id.bank / 2 = j) (rightOK : ∀ r ∈ rs, r.id.bank / 2 = j) :
    From (nearCut j) (compile (Efficient.block outer cut ls rs prev.outgoing).rows ++ writes prev.outputs) := by
  have priorScope (w : Wire) (h : scopeAt j w) : nearCut j w := fun k hk => Or.inl (h k hk)
  have hereScope (w : Wire) (h : (owner w).bank / 2 = j) : nearCut j w :=
    fun k hk => Or.inr (of_owner h k hk)
  have edgeScope (sw : Switch)
      (hsw : sw ∈ rs.flatMap (fun r => switchedEdges (probeEdges r (right cut ls r))))
      (e : Wire × Wire) (he : e ∈ sw.difference) : nearCut j e.1 ∧ nearCut j e.2 := by
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hsw
    have own := edge_owners r _ h he
    exact ⟨hereScope _ (own.1 ▸ rightOK r hr),hereScope _ (own.2 ▸ rightOK r hr)⟩
  apply from_add _ (from_mono prior.2 priorScope)
  apply from_rows
  intro row hrow
  have hold := assembled_scope prev.outgoing _ _ (nearCut j)
    (fun l hl w h => hereScope w (h ▸ leftOK l hl))
    (fun r hr w h => hereScope w (h ▸ rightOK r hr)) edgeScope hrow
  apply from_mul (from_add (from_lit hold.1) _) hold.2
  apply from_rows
  intro f hf
  simp only [Efficient.block,assembleBlock,List.mem_append] at hrow
  rcases hrow with (h|h)|h
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hf
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    exact from_mono (prior.1 z hz q) priorScope
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    simp [rightRow] at hf
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    simp [nativeRow] at hf

private theorem emit_scope (cut : ℕ → A → Bool) (ps : List (Poly A))
    (b : ℕ) (prev : Block A) (prior : PrevAt b prev) :
    ∀ k p, (Efficient.emit cut (2*b) prev ps)[k]? = some p → From (nearCut (b+k)) p := by
  induction ps using List.twoStepInduction generalizing b prev with
  | nil =>
    intro k p h
    cases k with
    | zero =>
      simp only [Efficient.emit,List.getElem?_cons_zero,Option.some.injEq] at h
      subst p
      exact from_mono prior.2 (fun _ h _ hk => Or.inl (h _ hk))
    | succ k => simp [Efficient.emit] at h
  | singleton l =>
    let hl := numbered_block b l (j := 2*b) (by omega)
    intro k p h
    cases k with
    | zero =>
      simp only [Efficient.emit,List.getElem?_cons_zero,Option.some.injEq] at h
      subst p
      exact junction_at (cut (2*b)) (cut (2*b+1)) _ [] prev b prior hl (by simp)
    | succ k =>
      cases k with
      | zero =>
        simp only [Efficient.emit,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at h
        subst p
        exact from_mono (block_at (cut (2*b)) (cut (2*b+1)) _ [] prev.outgoing b hl (by simp)).2
          (fun _ h _ hk => Or.inl (h _ hk))
      | succ k => simp [Efficient.emit] at h
  | cons_cons l r tail ih =>
    let hl := numbered_block b l (j := 2*b) (by omega)
    let hr := numbered_block b r (j := 2*b+1) (by omega)
    intro k p h
    cases k with
    | zero =>
      simp only [Efficient.emit,List.getElem?_cons_zero,Option.some.injEq] at h
      subst p
      exact junction_at (cut (2*b)) (cut (2*b+1)) _ _ prev b prior hl hr
    | succ k =>
      have next := block_at (cut (2*b)) (cut (2*b+1)) _ _ prev.outgoing b hl hr
      have tailScope := ih (b+1) _ next k p
        (by simpa only [Efficient.emit,Nat.mul_add,Nat.mul_one,List.getElem?_cons_succ] using h)
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tailScope

/-- All emitted monomials are positive and every changing wire lies in one
of the two banks adjoining its Hadamard cut. -/
theorem rewrite_local_positive (cut : ℕ → A → Bool) (ps : List (Poly A)) :
    CutLocal (Efficient.rewrite cut ps) nextCut ∧ ∀ p ∈ Efficient.rewrite cut ps, [] ∉ p := by
  have start : PrevAt 0 (⟨[],[],[]⟩ : Block A) := by simp [PrevAt,writes,From,sum]
  have scope (k : ℕ) (p : Poly Wire) (hp : (Efficient.rewrite cut ps)[k]? = some p) :
      From (nearCut k) p := by
    simpa [Efficient.rewrite] using emit_scope cut ps 0 _ start k p hp
  constructor
  · intro j p hp t ht w hw b hb
    exact (scope j p hp t ht).2 w hw b hb
  · intro p hp h
    obtain ⟨i,rfl⟩ := List.get_of_mem hp
    exact (scope i.val _ (List.getElem?_eq_getElem i.isLt) [] h).1 rfl

end DepthReduction.Efficient.ProbeSix
