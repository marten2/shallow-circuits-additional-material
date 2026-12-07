module

public import DepthReduction.Uniform.TerminalMergeSuccessorAction

/-! # Place a clean compiled child without serializing its spectators -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem retainedPlacement_clean {A : Type} [DecidableEq A] [Fintype A]
    (v : Register) (d : ℕ) (ss : List (Step A)) (P : Program (A ⊕ Fin d))
    (action : ∀ ψ, run P (cleanInput ψ) = cleanInput (execute ss ψ))
    (ξ : Ket (A ⊕ v.Wire)) :
    let inl : A ↪ A ⊕ v.Wire := Function.Embedding.inl
    let place := inl.sumMap (Function.Embedding.refl (Fin d))
    run (P.map (Layer.rename place)) (cleanInput ξ) = cleanInput (execute (ss.map (retain v)) ξ) := by
  let inl : A ↪ A ⊕ v.Wire := Function.Embedding.inl
  let idle := Function.Embedding.refl (Fin d)
  let place := inl.sumMap idle
  have isolate := placeProg_clean place inl idle (fun _ => rfl) P (execute ss) action ξ
  rw [placeProg_eq] at isolate
  change run (P.map (Layer.rename place)) (cleanInput ξ) = _
  refine isolate.trans (congrArg (cleanInput (A := Fin d)) ?_)
  funext y
  let a := y ∘ Sum.inl
  let b := y ∘ Sum.inr
  have glueWord (z : A → Bool) : glue inl z y = Sum.elim z b := by
    funext w
    cases w with
    | inl x => exact glue_e inl z y x
    | inr x =>
      apply glue_out
      rintro ⟨q,h⟩
      cases h
  have split : Sum.elim a b = y := by funext w; cases w <;> rfl
  have eq := congrFun (retained_slices v ss ξ b) a
  rw [split] at eq
  change execute ss (fun z => ξ (glue inl z y)) a = execute (ss.map (retain v)) ξ y
  simp only [glueWord]
  exact eq.symm

/-- The gate-address map sends each active logical rank to its physical
wire and shifts only compiler scratch into the final suffix. -/
def activeChildPlacement (s : RoundState) {n : ℕ} (e : s.old.Wire ≃ Fin n) (d : ℕ) :
    Fin ((activeNames s.chain).length+d) ↪ Fin (n+d) :=
  let small := (Equiv.sumCongr (activeDepthLayout s.chain) (Equiv.refl (Fin d))).trans finSumFinEquiv
  let large := (Equiv.sumCongr e (Equiv.refl (Fin d))).trans finSumFinEquiv
  let inl : s.chain.Register ↪ s.old.Wire := Function.Embedding.inl
  small.symm.toEmbedding.trans ((inl.sumMap (Function.Embedding.refl (Fin d))).trans large.toEmbedding)

theorem activeChildPlacement_active (s : RoundState) {n : ℕ} (e : s.old.Wire ≃ Fin n) (d : ℕ)
    (j : Fin (activeNames s.chain).length) :
    (activeChildPlacement s e d (finSumFinEquiv (.inl j))).val =
      (e (.inl ((activeDepthLayout s.chain).symm j))).val := by
  simp [activeChildPlacement]

theorem activeChildPlacement_work (s : RoundState) {n : ℕ} (e : s.old.Wire ≃ Fin n) (d : ℕ)
    (j : Fin d) : (activeChildPlacement s e d (finSumFinEquiv (.inr j))).val = n+j.val := by
  simp [activeChildPlacement]

/-- A clean active-only child can replace execution in the full successor
chart. There is no need to serialize the arbitrary spectator wires. -/
theorem activeChildPlacement_clean (s : RoundState) {n d : ℕ} (e : s.old.Wire ≃ Fin n)
    (P : Program (Fin ((activeNames s.chain).length+d)))
    (action : ∀ ψ : Ket s.chain.Register,
      let fits := Nat.le_add_right (activeNames s.chain).length d
      run P (cleanPrefix fits (relabel (activeDepthLayout s.chain) ψ)) =
        cleanPrefix fits (relabel (activeDepthLayout s.chain) (execute s.chain.steps ψ)))
    (ξ : Ket s.old.Wire) :
    let room := Nat.le_add_right n d
    run (P.map (Layer.rename (activeChildPlacement s e d))) (cleanPrefix room (relabel e ξ)) =
      cleanPrefix room (relabel e (execute s.steps ξ)) := by
  let m := (activeNames s.chain).length
  let small := (Equiv.sumCongr (activeDepthLayout s.chain) (Equiv.refl (Fin d))).trans finSumFinEquiv
  let large := (Equiv.sumCongr e (Equiv.refl (Fin d))).trans finSumFinEquiv
  let localP := P.map (Layer.rename small.symm.toEmbedding)
  let inl : s.chain.Register ↪ s.old.Wire := Function.Embedding.inl
  let place := inl.sumMap (Function.Embedding.refl (Fin d))
  let placed := localP.map (Layer.rename place)
  have prefix_eq {A : Type} {q : ℕ} (f : A ≃ Fin q) (ψ : Ket A) :
      relabel ((Equiv.sumCongr f (Equiv.refl (Fin d))).trans finSumFinEquiv) (cleanInput ψ) =
        cleanPrefix (Nat.le_add_right q d) (relabel f ψ) := by
    unfold cleanPrefix
    rw [writePrefixLayout_numbered_clean (Equiv.refl (Fin d))]
    rfl
  have localClean (ψ : Ket s.chain.Register) :
      run localP (cleanInput ψ) = cleanInput (execute s.chain.steps ψ) := by
    have sim := rename_run small.symm P (relabel small (cleanInput ψ))
    rw [Kernels.relabel_symm_relabel,prefix_eq] at sim
    rw [action,← prefix_eq,Kernels.relabel_symm_relabel] at sim
    exact sim
  have physical : run placed (cleanInput ξ) = cleanInput (execute s.steps ξ) :=
    retainedPlacement_clean s.spectators d s.chain.steps localP localClean ξ
  have order : placed.map (Layer.rename large.toEmbedding) =
      P.map (Layer.rename (activeChildPlacement s e d)) := by
    change ((P.map (Layer.rename small.symm.toEmbedding)).map (Layer.rename place)).map
      (Layer.rename large.toEmbedding) = _
    rw [Pair.map_rename_rename,Pair.map_rename_rename]
    rfl
  have result := rename_run large placed (cleanInput ξ)
  rw [order,physical,prefix_eq,prefix_eq] at result
  exact result

/-- The active-only implementation can be routed directly to the parent
middle, preserving even jointly entangled idle coordinates of the parent. -/
theorem factorSuccessorActiveMiddle_clean (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    {k d : ℕ} (copies : Elim.roCopies (factorChildChain rows) ≃ Fin k)
    (P : Program (Fin ((activeNames (Elim.elimChain (factorChildChain rows))).length+d)))
    (action : ∀ ψ : Ket (Elim.elimChain (factorChildChain rows)).Register,
      let c := Elim.elimChain (factorChildChain rows)
      let fits := Nat.le_add_right (activeNames c).length d
      run P (cleanPrefix fits (relabel (activeDepthLayout c) ψ)) =
        cleanPrefix fits (relabel (activeDepthLayout c) (execute c.steps ψ)))
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let a := factorChildState s rows
    let b := Elim.elimEmitter.advance a
    let n := CanonicalMergeOldWidth s
    let e := factorMiddleLayout s h rows order old inj
    let ext := extractionAmbient s h rows order old inj
    let w := n+k
    let lift := Fin.castLEEmb (Nat.le_add_right w d)
    let middle := P.map (Layer.rename (activeChildPlacement b (successorLayout (a := a) e copies) d))
    let framed := (successorEnter (a := a) e copies).map (Layer.rename lift) ++ middle ++
      (successorLeave (a := a) e copies).map (Layer.rename lift)
    let room := (Nat.le_add_right n k).trans (Nat.le_add_right w d)
    run framed (cleanPrefix room (relabel ext ψ)) = cleanPrefix room
      (relabel ext (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ψ)) := by
  let a := factorChildState s rows
  let b := Elim.elimEmitter.advance a
  let e : a.old.Wire ≃ Fin (CanonicalMergeOldWidth s) := factorMiddleLayout s h rows order old inj
  let chart := successorLayout (a := a) e copies
  let placed := P.map (Layer.rename (activeChildPlacement b chart d))
  have exactChild (ξ : Ket b.old.Wire) := activeChildPlacement_clean b chart P action ξ
  exact factorSuccessorMiddle_clean s h rows order old inj copies
    (Nat.le_add_right (CanonicalMergeOldWidth s+k) d) placed exactChild ψ

/-- The cardinality on the child raw frame is determined by the parent chart
and the independently numbered copies. -/
theorem successorOldWidth_eq {a : RoundState} {n k : ℕ} (e : a.old.Wire ≃ Fin n)
    (copies : Elim.roCopies a.chain ≃ Fin k) :
    let b := Elim.elimEmitter.advance a
    (activeNames b.chain).length + Fintype.card b.spectators.Wire = n+k := by
  let b := Elim.elimEmitter.advance a
  have size := Fintype.card_congr (successorLayout e copies)
  have active : Fintype.card b.chain.Register = (activeNames b.chain).length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (activeDepthLayout b.chain)
  change Fintype.card (b.chain.Register ⊕ b.spectators.Wire) = Fintype.card (Fin (n+k)) at size
  rw [Fintype.card_sum,active,Fintype.card_fin] at size
  exact size

end

end DepthReduction.Uniform.TerminalMergeReceiver
