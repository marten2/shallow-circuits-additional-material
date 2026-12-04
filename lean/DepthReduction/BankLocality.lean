module

public import DepthReduction.JunctionOrigin
public import DepthReduction.SeedSize

/-! # Support on the two banks adjoining a Hadamard

The support property quantifies over every occurrence and every output bank,
including the terminal frame writes. It is independent of the number of
times the same literal occurs within a bank.
-/

@[expose] public section
namespace DepthReduction
open Bank Pairing

def CutLocal (ps : List (Poly α)) (cut : ℕ → α → Bool) :=
  ∀ j p, ps[j]? = some p → ∀ t ∈ p, ∀ w ∈ t, ∀ b, cut b w → b = j ∨ b = j+1

/-- A monomial occurrence containing a changing wire belongs to one of
the two adjoining banks of its cut. -/
theorem CutLocal.occurrence [DecidableEq α] {ps : List (Poly α)} {cut : ℕ → α → Bool}
    (h : CutLocal ps cut) (v : OccurrenceGraph.Site ps) {w : α} {b : ℕ}
    (hb : cut b w) (hw : w ∈ OccurrenceGraph.term ps v) :
    b = v.1.val ∨ b = v.1.val+1 :=
  h _ _ (List.getElem?_eq_getElem v.1.isLt) _ (List.get_mem _ v.2) w hw b hb

/-- Searching all intervening Hadamards between two monomial occurrences
returns exactly the directed neighboring-bank relation used by the compiler. -/
theorem CutLocal.forward_iff [DecidableEq α] {ps : List (Poly α)} {cut : ℕ → α → Bool}
    (h : CutLocal ps cut) (u v : OccurrenceGraph.Site ps) :
    OccurrenceGraph.forward ps cut u v ↔
      ∃ w ∈ OccurrenceGraph.term ps u, w ∈ OccurrenceGraph.term ps v ∧
        ∃ b, u.1.val < b ∧ b ≤ v.1.val ∧ cut b w := by
  constructor
  · rintro ⟨adj,w,hu,hw,hv⟩
    exact ⟨w,hu,hv,v.1.val,by omega,le_rfl,hw⟩
  · rintro ⟨w,hu,hv,b,lo,hi,ht⟩
    have left := h.occurrence u ht hu
    have right := h.occurrence v ht hv
    obtain rfl : b = v.1.val := by omega
    exact ⟨by omega,w,hu,ht,hv⟩

private theorem from_mono {P Q : α → Prop} (h : From P p) (sub : ∀ x, P x → Q x) : From Q p := by
  intro t ht; exact ⟨(h t ht).1,fun x hx => sub x ((h t ht).2 x hx)⟩

namespace Seed
private theorem frame_scope (l : Layer n) (j : ℕ) (i : Coord n) :
    From (fun w => ∀ b, cut b w → b = j+1) (frame l j i) := by
  rcases i with ⟨q,ax⟩
  cases hr : l.rotation q <;> cases ax <;>
    simp [From,frame,hr,seedFrame,lit,select,mul,cut]

private theorem phase_scope (l : Layer n) (j : ℕ) (i : Coord n) :
    From (fun w => ∀ b, cut b w → b = j+1) (phase l j i) := by
  apply from_add (from_lit (by simp [cut]))
  split
  · simp only [switchPhase,quadratic,List.flatMap_cons,List.map_cons,List.flatMap_nil,
      List.map_nil,List.append_nil,List.cons_append]
    simp [From,sum,mul,lit,cut]
  · simp [From]

private theorem local_emit (ls : List (Layer n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (hp : ∀ i, From (fun w => ∀ b, cut b w → b = j) (prev i)) :
    ∀ k p, (emit j prev ls)[k]? = some p → From (fun w => ∀ b, cut b w → b = j+k ∨ b = j+k+1) p := by
  induction ls generalizing j prev with
  | nil =>
    intro k p h
    cases k with
    | zero =>
      simp only [emit,List.getElem?_cons_zero,Option.some.injEq] at h; subst p
      apply from_rows; intro i _
      exact from_mul (from_mono (hp i) (fun w h b c => Or.inl (h b c))) (from_lit (by simp [cut]))
    | succ k => simp [emit] at h
  | cons l ls ih =>
    intro k p h
    cases k with
    | zero =>
      simp only [emit,List.getElem?_cons_zero,Option.some.injEq] at h; subst p
      apply from_rows; intro i _
      apply from_mul (from_add (from_lit (by simp [cut])) (from_rows _ _ ?_))
      · exact from_mono (phase_scope l j i) (fun w h b c => Or.inr (h b c))
      · intro q _; exact from_mono (hp q) (fun w h b c => Or.inl (h b c))
    | succ k =>
      have tail := ih (j+1) _ (frame_scope l j) k p (by simpa [emit] using h)
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail

theorem cut_unique (w : Wire n) {i j : ℕ} (hi : cut i w) (hj : cut j w) : i = j := by
  cases w <;> simp_all [cut]

theorem emit_local (ls : List (Layer n)) : CutLocal (emit 0 (fun _ => []) ls) cut := by
  intro j p hp t ht w hw b hb
  exact (by simpa using ((local_emit ls 0 _ (by simp [From]) j p hp) t ht).2 w hw b hb)

end Seed

namespace Pairing
open SiteCompiler Junction

theorem nextCut_owner {w : Wire} {b : ℕ} (h : nextCut b w) : b = (owner w).bank/2+1 := by
  cases w <;> simp_all [nextCut,owner]

theorem nextCut_unique {w : Wire} {i j : ℕ} (hi : nextCut i w) (hj : nextCut j w) : i = j :=
  (nextCut_owner hi).trans (nextCut_owner hj).symm

private theorem right_scope [DecidableEq α] (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    (P : SiteId → Prop) (leftOK : ∀ l ∈ ls, P l.id) (rightOK : P r.id) (i : Fin r.axes.length) :
    From (fun w => P (owner w)) (((right cut ls r).frame i).expand) := by
  let R := right cut ls r
  let ok (w : Wire) := P (owner w)
  have err s rail x : From ok (R.errorAt s rail x) := by
    intro t ht
    obtain ⟨f,hf,ht⟩ := List.mem_flatten.mp ht
    obtain ⟨⟨j,_⟩,_,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨idx,_,rfl⟩ := List.mem_map.mp hf
    apply route_from cut ls r s j idx rail ok _ (fun _ _ _ _ => rightOK) (fun _ _ => rightOK) t ht
    intro w hw
    obtain ⟨_,owners,origin⟩ := predicate_origin cut ls r s idx
    change P (owner w)
    rw [owners w hw]
    rcases origin with eq|⟨l,hl,eq,_⟩
    · rw [eq]; exact rightOK
    · exact eq ▸ leftOK l hl
  have shift s rail x y : From ok (R.shifted s rail x y) :=
    from_add (from_add (from_lit rightOK) (err s rail x)) (err s rail y)
  apply from_add (from_add (from_lit (P := ok) (a := R.z i) rightOK) (from_lit (P := ok) (a := R.exit i) rightOK))
  apply from_rows; intro s _
  simp only [Right.singlet,quadratic,List.map_map]
  apply from_rows; rintro ⟨x,y⟩ _
  exact from_mul (shift s true x y) (shift s false x y)

def PrevAt (j : ℕ) (b : Block α) :=
  (∀ z ∈ b.outgoing, ∀ i, From (fun w => ∀ k, nextCut k w → k = j) (z.2 i).expand) ∧
    From (fun w => ∀ k, nextCut k w → k = j) (writes b.outputs)

theorem block_at [DecidableEq α] (outer inner : α → Bool) (ls rs : List (OldSite α))
    (prev : Frames α) (j : ℕ) (hl : ∀ l ∈ ls, l.id.bank/2 = j) (hr : ∀ r ∈ rs, r.id.bank/2 = j) :
    PrevAt (j+1) (makeBlock outer inner ls rs prev) := by
  let scope (w : Wire) := ∀ k, nextCut k w → k = j+1
  have atStage (w : Wire) (ok : (owner w).bank/2 = j) : scope w := fun k hk => by rw [nextCut_owner hk,ok]
  have rightOK (r : OldSite α) (h : r ∈ rs) (i : Fin r.axes.length) :
      From scope ((right inner ls r).frame i).expand :=
    from_mono (right_scope inner ls r (fun id => id.bank/2 = j) hl (hr r h) i) atStage
  constructor
  · intro z hz i; obtain ⟨r,h,rfl⟩ := List.mem_map.mp hz; exact rightOK r h i
  · apply from_rows
    rintro ⟨f,w⟩ h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨l,hm,hi⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp hi
      cases eq
      exact from_mul (from_mono (left_local_origin l i) (fun z hz => atStage z (hz ▸ hl l hm)))
        (from_lit (by simp [nextCut]))
    · obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
      obtain ⟨r,hrm,rfl⟩ := List.mem_map.mp hz
      obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      cases eq; exact from_mul (rightOK r hrm i) (from_lit (by simp [nextCut]))

private theorem junction_at [DecidableEq α] (outer inner : α → Bool) (ls rs : List (OldSite α))
    (prev : Block α) (j : ℕ) (hp : PrevAt j prev)
    (hl : ∀ l ∈ ls, l.id.bank/2 = j) (hr : ∀ r ∈ rs, r.id.bank/2 = j)
    (w : Wire) (b : ℕ) (hb : nextCut b w) (bad : ¬(b = j ∨ b = j+1)) :
    From (· ≠ w) (compile (makeBlock outer inner ls rs prev.outgoing).rows ++ writes prev.outputs) := by
  have ne (v : Wire) (h : ∀ b, nextCut b v → b = j) : v ≠ w := by rintro rfl; exact bad (Or.inl (h _ hb))
  have other {s : OldSite α} (h : s.id.bank/2 = j) : s.id ≠ owner w := by
    intro eq; exact bad (Or.inr (by rw [nextCut_owner hb,← eq,h]))
  apply from_add _ (from_mono hp.2 ne)
  apply from_rows; intro row hrow
  obtain ⟨native,body⟩ := junction_fresh prev.outgoing w (fun l h => other (hl l h)) (fun r h => other (hr r h)) hrow
  apply from_mul (from_add (from_lit (P := (· ≠ w)) native) _) body
  apply from_rows; intro f hf
  simp only [makeBlock,assembleBlock,List.mem_append] at hrow
  rcases hrow with (h|h)|h
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨z,hz,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
    exact from_mono (hp.1 z hz k) ne
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    simp [rightRow] at hf
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    simp [nativeRow] at hf

theorem numbered_block (b : ℕ) (p : Poly α) {j} (hj : j/2 = b) (s : OldSite α) (hs : s ∈ number j p) :
    s.id.bank/2 = b := by obtain ⟨i,rfl⟩ := numbered_site p j hs; exact hj

private theorem local_emit [DecidableEq α] (cut : ℕ → α → Bool) (ps : List (Poly α))
    (b : ℕ) (prev : Block α) (prior : PrevAt b prev) :
    ∀ k p, (emit cut (2*b) prev ps)[k]? = some p → ∀ t ∈ p, ∀ w ∈ t,
      ∀ c, nextCut c w → c = b+k ∨ c = b+k+1 := by
  induction ps using List.twoStepInduction generalizing b prev with
  | nil =>
    intro k p h
    cases k with
    | zero => simp only [emit,List.getElem?_cons_zero,Option.some.injEq] at h; subst p
              exact fun t ht w hw c hc => Or.inl ((prior.2 t ht).2 w hw c hc)
    | succ k => simp [emit] at h
  | singleton l =>
    let hl := numbered_block b l (j := 2*b) (by omega)
    intro k p hp
    cases k with
    | zero =>
      simp only [emit,List.getElem?_cons_zero,Option.some.injEq] at hp; subst p
      intro t ht w hw c hc; by_contra bad
      exact ((junction_at (cut (2*b)) (cut (2*b+1)) _ [] prev b prior hl (by simp) w c hc bad _ ht).2 w hw) rfl
    | succ k =>
      cases k with
      | zero =>
        simp only [emit,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hp; subst p
        have h := block_at (cut (2*b)) (cut (2*b+1)) _ [] prev.outgoing b hl (by simp)
        exact fun t ht w hw c hc => Or.inl ((h.2 t ht).2 w hw c hc)
      | succ k => simp [emit] at hp
  | cons_cons l r tail ih =>
    let hl := numbered_block b l (j := 2*b) (by omega)
    let hr := numbered_block b r (j := 2*b+1) (by omega)
    intro k p hp
    cases k with
    | zero =>
      simp only [emit,List.getElem?_cons_zero,Option.some.injEq] at hp; subst p
      intro t ht w hw c hc; by_contra bad
      exact ((junction_at (cut (2*b)) (cut (2*b+1)) _ _ prev b prior hl hr w c hc bad _ ht).2 w hw) rfl
    | succ k =>
      have h := block_at (cut (2*b)) (cut (2*b+1)) _ _ prev.outgoing b hl hr
      have tailOK := ih (b+1) _ h k p (by simpa only [emit,Nat.mul_add,Nat.mul_one,List.getElem?_cons_succ] using hp)
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tailOK

theorem rewrite_local [DecidableEq α] (cut : ℕ → α → Bool) (ps : List (Poly α)) :
    CutLocal (rewrite cut ps) nextCut := by
  intro j p h t ht w hw b hb
  have start : PrevAt 0 (⟨[],[],[]⟩ : Block α) := by simp [PrevAt,writes,From,sum]
  simpa using local_emit cut ps 0 _ start j p h t ht w hw b hb

theorem rounds_local (j : ℕ) (ps : List (Poly Wire)) (hl : CutLocal ps nextCut) :
    CutLocal (rounds j ps) nextCut := by
  induction j generalizing ps with
  | zero => exact hl
  | succ j ih => exact ih _ (rewrite_local nextCut ps)

end Pairing

/-- The seed, the first pass, and every subsequent pass satisfy the crossing
discipline on the names actually returned by the paper compiler. -/
theorem Seed.reduce_local (ls : List (Seed.Layer n)) :
    match Seed.reduce ls with
    | .inl ps => CutLocal ps Seed.cut
    | .inr ps => CutLocal ps Pairing.nextCut := by
  by_cases short : (Seed.emit 0 (fun _ => []) ls).length ≤ 4
  · simpa only [Seed.reduce,ite_eq_left short] using Seed.emit_local ls
  · simp only [Seed.reduce,ite_eq_right short]
    exact Pairing.rounds_local _ _ (Pairing.rewrite_local Seed.cut _)

end DepthReduction
