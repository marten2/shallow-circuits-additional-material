module

public import DepthReduction.Uniform.TerminalMergeSuccessorActive
public import DepthReduction.Uniform.TerminalMergeSuccessorRecords

/-! # Place a transcript-retaining active child among parent spectators -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- An operation with a fixed input and output auxiliary ket also acts on
the active factor of every ket entangled with idle spectators. -/
theorem retainedPlacement_product {A W : Type} [DecidableEq A] [DecidableEq W] [Fintype A]
    [Fintype W] (v : Register) (ss : List (Step A)) (P : Program (A ⊕ W))
    (init records : Ket W) (action : ∀ ψ, run P (tensor ψ init) = tensor (execute ss ψ) records)
    (ξ : Ket (A ⊕ v.Wire)) :
    let place := (Function.Embedding.inl : A ↪ A ⊕ v.Wire).sumMap (Function.Embedding.refl W)
    run (P.map (Layer.rename place)) (tensor ξ init) =
      tensor (execute (ss.map (retain v)) ξ) records := by
  let place := (Function.Embedding.inl : A ↪ A ⊕ v.Wire).sumMap (Function.Embedding.refl W)
  funext y
  rw [← Pair.placeProg_eq,Pair.placeProg_apply]
  let a := (y ∘ Sum.inl) ∘ Sum.inl
  let b := (y ∘ Sum.inl) ∘ Sum.inr
  let z := y ∘ Sum.inr
  let slice : Ket A := fun u => ξ (Sum.elim u b)
  have glued (x : A ⊕ W → Bool) : glue place x y ∘ Sum.inl = Sum.elim (x ∘ Sum.inl) b := by
    funext w
    rcases w with q | q
    · exact glue_e place x y (.inl q)
    · apply glue_out
      rintro ⟨q',eq⟩
      rcases q' with q' | q' <;> cases eq
  have work (x : A ⊕ W → Bool) : glue place x y ∘ Sum.inr = x ∘ Sum.inr := by
    funext w
    exact glue_e place x y (.inr w)
  have input : (fun x => tensor ξ init (glue place x y)) = tensor slice init := by
    funext x
    simp only [tensor,glued,work,slice]
  rw [input,action]
  change execute ss slice a * records z = execute (ss.map (retain v)) ξ (y ∘ Sum.inl) * records z
  have split : Sum.elim a b = y ∘ Sum.inl := by funext w; cases w <;> rfl
  have eq := congrFun (retained_slices v ss ξ b) a
  rw [split] at eq
  rw [eq]

private def activeRecordChart {A : Type} {n : ℕ} (e : A ≃ Fin n) (d r : ℕ) :
    A ⊕ (Fin d ⊕ Fin r) ≃ Fin ((n+d)+r) :=
  (Equiv.sumAssoc A (Fin d) (Fin r)).symm.trans
    ((Equiv.sumCongr ((Equiv.sumCongr e (Equiv.refl (Fin d))).trans finSumFinEquiv)
      (Equiv.refl (Fin r))).trans finSumFinEquiv)

private theorem activeRecordChart_ket {A : Type} {n d r : ℕ} (e : A ≃ Fin n)
    (ψ : Ket A) (η : Ket (Fin r)) :
    relabel (activeRecordChart e d r)
      (tensor ψ (tensor (NativeBank.basis fun _ : Fin d => false) η)) =
        withTranscript (cleanPrefix (Nat.le_add_right n d) (relabel e ψ)) η := by
  unfold withTranscript cleanPrefix
  rw [writePrefixLayout_numbered_clean (Equiv.refl (Fin d)),Pair.cleanInput_eq_tensor]
  funext x
  simp only [tensor,relabel,activeRecordChart,Equiv.trans_apply,Function.comp_def,← mul_assoc]
  rfl

/-- Keep the active ranks and rebase work as before. The independent
transcript remains the last contiguous interval of the enlarged frame. -/
def activeChildPlacementRecords (s : RoundState) {n : ℕ} (e : s.old.Wire ≃ Fin n) (d r : ℕ) :
    Fin (((activeNames s.chain).length+d)+r) ↪ Fin ((n+d)+r) :=
  finSumFinEquiv.symm.toEmbedding.trans
    (((activeChildPlacement s e d).sumMap (Function.Embedding.refl (Fin r))).trans finSumFinEquiv.toEmbedding)

theorem activeChildPlacementRecords_prefix (s : RoundState) {n : ℕ} (e : s.old.Wire ≃ Fin n) (d r : ℕ)
    (j : Fin ((activeNames s.chain).length+d)) :
    activeChildPlacementRecords s e d r (finSumFinEquiv (.inl j)) =
      finSumFinEquiv (.inl (activeChildPlacement s e d j)) := by
  change finSumFinEquiv (((activeChildPlacement s e d).sumMap (Function.Embedding.refl (Fin r)))
    (finSumFinEquiv.symm (finSumFinEquiv (.inl j)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem activeChildPlacementRecords_transcript (s : RoundState) {n : ℕ} (e : s.old.Wire ≃ Fin n)
    (d r : ℕ) (j : Fin r) :
    activeChildPlacementRecords s e d r (finSumFinEquiv (.inr j)) = finSumFinEquiv (.inr j) := by
  change finSumFinEquiv (((activeChildPlacement s e d).sumMap (Function.Embedding.refl (Fin r)))
    (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Source address remapping needs only the logical cutoff. Private and
transcript addresses use the same shift to the end of the parent frame. -/
theorem activeChildPlacementRecords_value (s : RoundState) {n : ℕ} (e : s.old.Wire ≃ Fin n) (d r : ℕ)
    (j : Fin (((activeNames s.chain).length+d)+r)) :
    let m := (activeNames s.chain).length
    (activeChildPlacementRecords s e d r j).val =
      if h : j.val < m then (e (.inl ((activeDepthLayout s.chain).symm ⟨j.val,h⟩))).val
      else n+(j.val-m) := by
  let m := (activeNames s.chain).length
  obtain ⟨j | q,rfl⟩ := (finSumFinEquiv : Fin (m+d) ⊕ Fin r ≃ Fin (m+d+r)).surjective j
  · rw [activeChildPlacementRecords_prefix]
    obtain ⟨j | q,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin d ≃ Fin (m+d)).surjective j
    · change (activeChildPlacement s e d (finSumFinEquiv (.inl j))).val =
        if h : j.val < m then (e (.inl ((activeDepthLayout s.chain).symm ⟨j.val,h⟩))).val
        else n+(j.val-m)
      rw [activeChildPlacement_active,dite_eq_left j.isLt]
    · change (activeChildPlacement s e d (finSumFinEquiv (.inr q))).val =
        if h : m+q.val < m then (e (.inl ((activeDepthLayout s.chain).symm ⟨m+q.val,h⟩))).val
        else n+(m+q.val-m)
      rw [activeChildPlacement_work,dite_eq_right (by omega)]
      omega
  · rw [activeChildPlacementRecords_transcript]
    change n+d+q.val =
      if h : m+d+q.val < m then (e (.inl ((activeDepthLayout s.chain).symm ⟨m+d+q.val,h⟩))).val
      else n+(m+d+q.val-m)
    rw [dite_eq_right (by omega)]
    omega

/-- Exact active placement with a compiled child's retained transcript.
The contract extends to arbitrary active/spectator entanglement. -/
theorem activeChildPlacement_records (s : RoundState) {n d r : ℕ} (e : s.old.Wire ≃ Fin n)
    (P : Program (Fin (((activeNames s.chain).length+d)+r))) (init records : Ket (Fin r))
    (action : ∀ ψ : Ket s.chain.Register,
      let m := (activeNames s.chain).length
      let fits := Nat.le_add_right m d
      run P (withTranscript (cleanPrefix fits (relabel (activeDepthLayout s.chain) ψ)) init) =
        withTranscript (cleanPrefix fits (relabel (activeDepthLayout s.chain) (execute s.chain.steps ψ))) records)
    (ξ : Ket s.old.Wire) :
    let room := Nat.le_add_right n d
    run (P.map (Layer.rename (activeChildPlacementRecords s e d r)))
      (withTranscript (cleanPrefix room (relabel e ξ)) init) =
        withTranscript (cleanPrefix room (relabel e (execute s.steps ξ))) records := by
  let small := activeRecordChart (activeDepthLayout s.chain) d r
  let large := activeRecordChart e d r
  let p := P.map (Layer.rename small.symm.toEmbedding)
  let inl : s.chain.Register ↪ s.old.Wire := Function.Embedding.inl
  let place := inl.sumMap (Function.Embedding.refl (Fin d ⊕ Fin r))
  let placed := p.map (Layer.rename place)
  let W := Fin d ⊕ Fin r
  let zero := NativeBank.basis (fun _ : Fin d => false)
  let init' : Ket W := tensor zero init
  let records' : Ket W := tensor zero records
  have localAct (ψ : Ket s.chain.Register) : run p (tensor ψ init') =
      tensor (execute s.chain.steps ψ) records' := by
    have sim := rename_run small.symm P (relabel small (tensor ψ init'))
    rw [Kernels.relabel_symm_relabel,activeRecordChart_ket,action,← activeRecordChart_ket,
      Kernels.relabel_symm_relabel] at sim
    exact sim
  have physical : run placed (tensor ξ init') = tensor (execute s.steps ξ) records' :=
    retainedPlacement_product s.spectators s.chain.steps p init' records' localAct ξ
  have numbering : small.symm.toEmbedding.trans (place.trans large.toEmbedding) =
      activeChildPlacementRecords s e d r := by
    apply Function.Embedding.ext
    intro x
    obtain ⟨x,rfl⟩ := small.surjective x
    change large (place (small.symm (small x))) = _
    rw [Equiv.symm_apply_apply]
    rcases x with (a | b | q)
    · change large (.inl (.inl a)) = activeChildPlacementRecords s e d r (small (.inl a))
      rw [show small (.inl a) = finSumFinEquiv (.inl (finSumFinEquiv (.inl (activeDepthLayout s.chain a))))
        from rfl,activeChildPlacementRecords_prefix]
      apply Fin.ext
      change (e (.inl a)).val =
        (activeChildPlacement s e d (finSumFinEquiv (.inl (activeDepthLayout s.chain a)))).val
      rw [activeChildPlacement_active,Equiv.symm_apply_apply]
    · change large (.inr (.inl b)) = activeChildPlacementRecords s e d r (small (.inr (.inl b)))
      rw [show small (.inr (.inl b)) = finSumFinEquiv (.inl (finSumFinEquiv (.inr b)))
        from rfl,activeChildPlacementRecords_prefix]
      apply Fin.ext
      change n+b.val = (activeChildPlacement s e d (finSumFinEquiv (.inr b))).val
      rw [activeChildPlacement_work]
    · change large (.inr (.inr q)) = activeChildPlacementRecords s e d r (small (.inr (.inr q)))
      rw [show small (.inr (.inr q)) = finSumFinEquiv (.inr q) from rfl,activeChildPlacementRecords_transcript]
      rfl
  have order : placed.map (Layer.rename large.toEmbedding) =
      P.map (Layer.rename (activeChildPlacementRecords s e d r)) := by
    change ((P.map (Layer.rename small.symm.toEmbedding)).map (Layer.rename place)).map
      (Layer.rename large.toEmbedding) = _
    rw [Pair.map_rename_rename,Pair.map_rename_rename]
    exact congrArg (fun e => P.map (Layer.rename e)) numbering
  have result := rename_run large placed (tensor ξ init')
  rw [order,physical,activeRecordChart_ket,activeRecordChart_ket] at result
  exact result

/-- Route an active-only recursive child into the concrete eliminated middle,
then erase the copy and private regions while retaining its transcript. -/
theorem factorSuccessorActiveMiddle_records (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    {k d r : ℕ} (copies : Elim.roCopies (factorChildChain rows) ≃ Fin k)
    (P : Program (Fin (((activeNames (Elim.elimChain (factorChildChain rows))).length+d)+r)))
    (init records : Ket (Fin r))
    (action : ∀ ψ : Ket (Elim.elimChain (factorChildChain rows)).Register,
      let c := Elim.elimChain (factorChildChain rows)
      let fits := Nat.le_add_right (activeNames c).length d
      run P (withTranscript (cleanPrefix fits (relabel (activeDepthLayout c) ψ)) init) =
        withTranscript (cleanPrefix fits (relabel (activeDepthLayout c) (execute c.steps ψ))) records)
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let a := factorChildState s rows
    let b := Elim.elimEmitter.advance a
    let n := CanonicalMergeOldWidth s
    let e := factorMiddleLayout s h rows order old inj
    let ext := extractionAmbient s h rows order old inj
    let w := n+k
    let fit := Nat.le_add_right w d
    let lift := Fin.castLEEmb (fit.trans (Nat.le_add_right (w+d) r))
    let middle := P.map (Layer.rename (activeChildPlacementRecords b (successorLayout (a := a) e copies) d r))
    let framed := (successorEnter (a := a) e copies).map (Layer.rename lift) ++ middle ++
      (successorLeave (a := a) e copies).map (Layer.rename lift)
    let room := (Nat.le_add_right n k).trans fit
    run framed (withTranscript (cleanPrefix room (relabel ext ψ)) init) =
      withTranscript (cleanPrefix room
        (relabel ext (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ψ))) records := by
  let a := factorChildState s rows
  let b := Elim.elimEmitter.advance a
  let e : a.old.Wire ≃ Fin (CanonicalMergeOldWidth s) := factorMiddleLayout s h rows order old inj
  let chart := successorLayout (a := a) e copies
  let placed := P.map (Layer.rename (activeChildPlacementRecords b chart d r))
  have exactChild (ξ : Ket b.old.Wire) := activeChildPlacement_records b chart P init records action ξ
  exact factorSuccessorMiddle_records s h rows order old inj copies
    (Nat.le_add_right (CanonicalMergeOldWidth s+k) d) placed init records exactChild ψ

end

end DepthReduction.Uniform.TerminalMergeReceiver
