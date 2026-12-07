module

public import DepthReduction.Uniform.TerminalMergeWidthEmit

/-! # Reuse an initialized clean suffix across consecutive source stages -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript

noncomputable section

/-- The state embedding into a numerical prefix. -/
abbrev cleanPrefix {n N : ℕ} (h : n ≤ N) (ψ : Ket (Fin n)) : Ket (Fin N) :=
  relabel (writePrefixLayout n N h) (cleanInput ψ)

/-- Adding another zero suffix is the same embedding as adding both at once. -/
theorem cleanPrefix_trans {n m N : ℕ} (small : n ≤ m) (large : m ≤ N) (ψ : Ket (Fin n)) :
    cleanPrefix large (cleanPrefix small ψ) = cleanPrefix (small.trans large) ψ := by
  let E := writePrefixLayout m N large
  let L := writePrefixLayout n m small
  let T := writePrefixLayout n N (small.trans large)
  funext x
  let outside := ∀ j : Fin (N-m), x (E (.inr j)) = false
  let inside := ∀ j : Fin (m-n), x (E (.inl (L (.inr j)))) = false
  let total := ∀ j : Fin (N-n), x (T (.inr j)) = false
  have split : total ↔ outside ∧ inside := by
    constructor
    · intro clean
      have all := (writePrefixClean_iff (small.trans large) x).mp clean
      constructor
      · intro j
        apply all
        change n ≤ m+j.val
        omega
      · intro j
        exact all _ (Nat.le_add_right n j.val)
    · rintro ⟨ho,hi⟩
      apply (writePrefixClean_iff (small.trans large) x).mpr
      intro j late
      by_cases last : m ≤ j.val
      · exact (writePrefixClean_iff large x).mp ho j last
      · let k : Fin (m-n) := ⟨j.val-n,by omega⟩
        have loc : E (.inl (L (.inr k))) = j := by
          apply Fin.ext
          change n+(j.val-n) = j.val
          omega
        exact loc ▸ hi k
  simp only [cleanPrefix,relabel,cleanInput,Function.comp_apply]
  by_cases ho : outside
  · rw [if_pos ho]
    by_cases hi : inside
    · rw [if_pos hi,if_pos (split.mpr ⟨ho,hi⟩)]
      rfl
    · rw [if_neg hi,if_neg (fun ht => hi (split.mp ht).2)]
  · rw [if_neg ho,if_neg (fun ht => ho (split.mp ht).1)]

/-- Lift a pair of exact clean-boundary statements to any larger shareable width. -/
theorem cleanPrefix_lift {n m N : ℕ} (small : n ≤ m) (large : m ≤ N)
    (P : Program (Fin m)) (ψ φ : Ket (Fin n))
    (act : run P (cleanPrefix small ψ) = cleanPrefix small φ) :
    run (P.map (Layer.rename (Fin.castLEEmb large))) (cleanPrefix (small.trans large) ψ) =
      cleanPrefix (small.trans large) φ := by
  rw [← cleanPrefix_trans small large ψ,prefixCircuit_logical,act]
  exact cleanPrefix_trans small large φ

end

end DepthReduction.Uniform.TerminalMergeReceiver
