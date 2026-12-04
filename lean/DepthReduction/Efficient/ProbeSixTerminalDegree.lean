module

public import DepthReduction.Efficient.ProbeSixPhysicalWiring

/-! # The degree of the last terminal bank -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Pairing Junction Paper.Composition Paper.Restoration

variable {A : Type} [DecidableEq A]

private theorem left_only_writes_degree (outer inner : A → Bool) (ls : List (OldSite A))
    (prev : Frames A) : degreeLE (writes (Efficient.block outer inner ls [] prev).outputs) 4 := by
  simp only [Efficient.block, assembleBlock, List.map_nil, List.flatMap_nil, List.append_nil]
  apply degree_sum
  intro p hp
  obtain ⟨⟨f,w⟩, h, rfl⟩ := List.mem_map.mp hp
  obtain ⟨s, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨i, _, eq⟩ := List.mem_map.mp h
  cases eq
  exact degree_mul ((left s none).degree_corrected i) (degree_lit _)

private theorem odd_emit_last_degree (cut : ℕ → A → Bool) (ps : List (Poly A))
    (odd : ps.length % 2 = 1) (j : ℕ) (previous : Block A) :
    ∀ p, (Efficient.emit cut j previous ps).getLast? = some p → degreeLE p 4 := by
  induction ps using List.twoStepInduction generalizing j previous with
  | nil => simp at odd
  | singleton l =>
    intro p hp
    simp only [Efficient.emit, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hp
    subst p
    exact left_only_writes_degree _ _ _ _
  | cons_cons l r rest ih =>
    intro p hp
    let current := Efficient.block (cut j) (cut (j+1)) (number j l) (number (j+1) r) previous.outgoing
    have oddRest : rest.length % 2 = 1 := by simp only [List.length_cons] at odd; omega
    have nonempty : Efficient.emit cut (j+2) current rest ≠ [] := by
      cases rest with
      | nil => simp [Efficient.emit]
      | cons u us => cases us <;> simp [Efficient.emit]
    change ((Junction.compile current.rows ++ writes previous.outputs) ::
      Efficient.emit cut (j+2) current rest).getLast? = some p at hp
    rw [List.getLast?_cons_of_ne_nil nonempty] at hp
    exact ih oddRest (j+2) current p hp

/-- The last pair has no right frame when the input bank count is odd. -/
theorem odd_rewrite_last_degree (cut : ℕ → A → Bool) (ps : List (Poly A))
    (odd : ps.length % 2 = 1) (p : Poly Wire)
    (hp : (Efficient.rewrite cut ps).getLast? = some p) : degreeLE p 4 :=
  odd_emit_last_degree cut ps odd 0 _ p hp

/-- Restriction to the physical names and spectator insertion preserve
the last bank's degree. -/
theorem physical_last_degree (s : RoundState) (d : ℕ)
    (degree : ∀ p, s.chain.banks.getLast? = some p → degreeLE p d)
    (last : Circuit.TerminalChain.Step s.old.Wire) (found : s.steps.getLast? = some last) :
    degreeLE last.bank d := by
  rw [RoundState.steps, List.getLast?_map, Option.map_eq_some_iff] at found
  obtain ⟨st,hst,rfl⟩ := found
  rw [ActiveChain.steps, List.getLast?_map, Option.map_eq_some_iff] at hst
  obtain ⟨⟨p,i⟩,hp,rfl⟩ := hst
  have lastBank : s.chain.banks.getLast? = some p.val := by
    calc
      s.chain.banks.getLast? =
          ((s.chain.banks.attach.zipIdx.map Prod.fst).map Subtype.val).getLast? := by
        rw [List.zipIdx_map_fst, List.attach_map_subtype_val]
      _ = some p.val := by rw [List.map_map, List.getLast?_map, hp]; rfl
  have small := s.chain.restrict_degree p d (degree p.val lastBank)
  intro t ht
  obtain ⟨term, mem, rfl⟩ := List.mem_map.mp ht
  simpa only [List.length_map] using small term mem

theorem odd_next_bank_last_degree (s : RoundState) (odd : s.chain.banks.length % 2 = 1)
    (p : Poly Wire) (hp : (nextRound s (physicalExtra s)).chain.banks.getLast? = some p) :
    degreeLE p 4 :=
  odd_rewrite_last_degree s.chain.cut s.chain.banks odd p hp

/-- A physical odd pass keeps the singleton-pair degree bound on the
actual named terminal schedule. -/
theorem odd_next_physical_last_degree (s : RoundState) (odd : s.chain.banks.length % 2 = 1)
    (last : Circuit.TerminalChain.Step (nextRound s (physicalExtra s)).old.Wire)
    (found : (nextRound s (physicalExtra s)).steps.getLast? = some last) :
    degreeLE last.bank 4 :=
  physical_last_degree (nextRound s (physicalExtra s)) 4 (odd_next_bank_last_degree s odd)
    last found


end DepthReduction.Efficient.ProbeSix
